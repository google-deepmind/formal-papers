module

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# B-Series Taylor Expansions and Butcher's Fundamental Order Theorem

Truncated B-series expansions for Runge–Kutta steps and exact ODE flows, Fréchet Taylor bounds,
Picard-integral B-series expansion of `TauCeti.flowOfLipschitz`, forward order theorem, and
converse Butcher theorem (`ButcherTableau.isAnalyticLocalOrder_iff_isOrder`).

## Main declarations

- `ButcherTree.exactBSeriesSum`, `ButcherTableau.bSeriesStepSum`,
  `ButcherTableau.bSeriesStepSum_eq_exactBSeriesSum_of_isOrder`,
  `ButcherTree.norm_sub_taylorSum_fderiv_le`,
  `ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound`,
  `ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_at`,
  `ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le`,
  `ButcherTableau.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution_of_bound`,
  `ButcherTableau.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution`,
  `ButcherTableau.exists_norm_rkStep_sub_bSeriesStepSum_le`,
  `ButcherTableau.exists_norm_explicitStep_sub_bSeriesStepSum_le_of_bound`,
  `ButcherTableau.exists_norm_explicitStep_sub_bSeriesStepSum_le_at`,
  `ButcherTableau.exists_norm_explicitStep_sub_bSeriesStepSum_le`,
  `ButcherTableau.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at`,
  `ButcherTableau.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder`,
  `ButcherTableau.IsAnalyticLocalOrder`, `ButcherTableau.IsOrder.isAnalyticLocalOrder`,
  `ButcherTableau.IsAnalyticLocalOrder.isOrder`, `ButcherTableau.isAnalyticLocalOrder_iff_isOrder`,
  `heunTableau_isAnalyticLocalOrder_two`, `not_heunTableau_isAnalyticLocalOrder_three`,
  `shuOsherRK3Tableau_isAnalyticLocalOrder_three`,
  `not_shuOsherRK3Tableau_isAnalyticLocalOrder_four`, `classicRK4Tableau_isAnalyticLocalOrder_four`,
  `not_classicRK4Tableau_isAnalyticLocalOrder_five`.

## References

* Manuel Calvo, Juan I. Montijano, Luis Rández, *On the order of Runge Kutta methods reusing
  last stage*, arXiv:2607.06788 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
open scoped Nat Topology ContDiff
/-! ### Truncated B-Series Sums -/
namespace ButcherTree
section ExactBSeriesSum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Truncated B-series expansion of the exact ODE flow `φ_h(y)` up to tree order `p`. -/
noncomputable def exactBSeriesSum (f : E → E) (p : ℕ) (h : ℝ) (y : E) : E :=
  y + ∑ τ ∈ treesUpToOrder p, (τ.ordCoeff / (τ.density : ℝ) * h ^ τ.order) • elemDiff f τ y

/-- Definitional unfolding of `ButcherTree.exactBSeriesSum`. -/
lemma exactBSeriesSum_def (f : E → E) (p : ℕ) (h : ℝ) (y : E) : exactBSeriesSum f p h y =
    y + ∑ τ ∈ treesUpToOrder p, (τ.ordCoeff / (τ.density : ℝ) * h ^ τ.order) • elemDiff f τ y := rfl

/-- Evaluation formula for `ButcherTree.exactBSeriesSum`. -/
@[grind =] lemma exactBSeriesSum_apply (f : E → E) (p : ℕ) (h : ℝ) (y : E) :
    exactBSeriesSum f p h y = y + ∑ τ ∈ treesUpToOrder p,
      (τ.ordCoeff / (τ.density : ℝ) * h ^ τ.order) • elemDiff f τ y := rfl

/-- At zero step size `h = 0`, `ButcherTree.exactBSeriesSum` reduces to `y`. -/
@[simp, grind =] lemma exactBSeriesSum_zero_step (f : E → E) (p : ℕ) (y : E) :
    exactBSeriesSum f p 0 y = y := by
  rw [exactBSeriesSum_apply, Finset.sum_eq_zero (fun τ _ ↦ by
    simp [zero_pow (Nat.ne_of_gt (order_pos τ))]), add_zero]
/-- At truncation order `p = 0`, `ButcherTree.exactBSeriesSum` reduces to `y`. -/
@[simp, grind =] lemma exactBSeriesSum_zero_order (f : E → E) (h : ℝ) (y : E) :
    exactBSeriesSum f 0 h y = y := by
  have he : treesUpToOrder 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
    have := mem_treesUpToOrder_iff.mp hτ; have := order_pos τ; omega
  simp [exactBSeriesSum_apply, he]
end ExactBSeriesSum
end ButcherTree

namespace ButcherTableau
section BSeriesStepSum
open ButcherTree
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Truncated B-series expansion of a Runge–Kutta step for tableau `T` up to tree order `p`. -/
noncomputable def bSeriesStepSum (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ) (y : E) : E :=
  y + ∑ τ ∈ treesUpToOrder p, (τ.ordCoeff * T.treeWeight τ * h ^ τ.order) • elemDiff f τ y
/-- Definitional unfolding of `ButcherTableau.bSeriesStepSum`. -/
lemma bSeriesStepSum_def (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ) (y : E) :
    T.bSeriesStepSum f p h y = y + ∑ τ ∈ treesUpToOrder p,
      (τ.ordCoeff * T.treeWeight τ * h ^ τ.order) • elemDiff f τ y := rfl
/-- Evaluation formula for `ButcherTableau.bSeriesStepSum`. -/
@[grind =] lemma bSeriesStepSum_apply (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ)
    (y : E) : T.bSeriesStepSum f p h y = y + ∑ τ ∈ treesUpToOrder p,
      (τ.ordCoeff * T.treeWeight τ * h ^ τ.order) • elemDiff f τ y := rfl
/-- At zero step size `h = 0`, `ButcherTableau.bSeriesStepSum` reduces to `y`. -/
@[simp, grind =] lemma bSeriesStepSum_zero_step (T : ButcherTableau s) (f : E → E) (p : ℕ)
    (y : E) : T.bSeriesStepSum f p 0 y = y := by
  rw [bSeriesStepSum_apply, Finset.sum_eq_zero (fun τ _ ↦ by
    simp [zero_pow (Nat.ne_of_gt (order_pos τ))]), add_zero]
/-- At truncation order `p = 0`, `ButcherTableau.bSeriesStepSum` reduces to `y`. -/
@[simp, grind =] lemma bSeriesStepSum_zero_order (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y : E) : T.bSeriesStepSum f 0 h y = y := by
  have he : treesUpToOrder 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
    have := mem_treesUpToOrder_iff.mp hτ; have := order_pos τ; omega
  simp [bSeriesStepSum_apply, he]
/-- When `T` satisfies `T.IsOrder p`, `T.bSeriesStepSum` coincides with `exactBSeriesSum`. -/
theorem bSeriesStepSum_eq_exactBSeriesSum_of_isOrder {T : ButcherTableau s} {p : ℕ}
    (hT : T.IsOrder p) (f : E → E) (h : ℝ) (y : E) :
    T.bSeriesStepSum f p h y = exactBSeriesSum f p h y :=
  congrArg (y + ·) (Finset.sum_congr rfl fun τ hτ ↦ by
    rw [hT.treeWeight_eq (mem_treesUpToOrder_iff.mp hτ), mul_one_div])
end BSeriesStepSum
end ButcherTableau

namespace ButcherTree

/-! ### Multilinear Taylor Remainder and Tree-Polynomial Composition Algebra -/
section TaylorRemainder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma iteratedFDeriv_comp_line {f : E → E} {p m : ℕ} (hm : m ≤ p + 1)
    (hf : ContDiff ℝ (p + 1) f) (y₀ δ : E) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ f (y₀ + s • δ)) t =
      iteratedFDeriv ℝ m f (y₀ + t • δ) (fun _ ↦ δ) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight δ
  have hcomp : (fun s : ℝ ↦ f (y₀ + s • δ)) = (fun z : E ↦ f (y₀ + z)) ∘ L := by ext s; simp [L]
  have hf_shift : ContDiff ℝ (p + 1) (fun z : E ↦ f (y₀ + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hf_shift t (by exact_mod_cast hm)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  congr 1; ext i; simp [L]
/-- Fréchet multilinear Taylor remainder bound along the segment `[y₀, y₀ + δ]`. -/
theorem norm_sub_taylorSum_fderiv_le {f : E → E} {p : ℕ} (hf : ContDiff ℝ (p + 1) f)
    {y₀ δ : E} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (p + 1) f (y₀ + t • δ)‖ ≤ M) :
    ‖f (y₀ + δ) -
        ∑ m ∈ Finset.range (p + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y₀ (fun _ ↦ δ)‖ ≤
      M / (p ! : ℝ) * ‖δ‖ ^ (p + 1) := by
  let g : ℝ → E := fun t ↦ f (y₀ + t • δ)
  have hg : ContDiff ℝ (p + 1) g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hdw : ∀ m ≤ p + 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin m g (Set.Icc 0 1) t = iteratedFDeriv ℝ m f (y₀ + t • δ) (fun _ ↦ δ) :=
    fun m hm t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le (by exact_mod_cast hm)) ht).trans (iteratedFDeriv_comp_line hm hf y₀ δ t)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (p + 1) g (Set.Icc 0 1) t‖ ≤ M * ‖δ‖ ^ (p + 1) := fun t ht ↦ by
    rw [hdw (p + 1) le_rfl t ht]; refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM t ht) (pow_nonneg (norm_nonneg δ) _)
  have htay := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := p)
    hg.contDiffOn ⟨zero_le_one, le_rfl⟩ hbd
  have htay_eq : taylorWithinEval g p (Set.Icc 0 1) 0 1 =
      ∑ m ∈ Finset.range (p + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y₀ (fun _ ↦ δ) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hdw m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ p)) 0
      ⟨le_rfl, zero_le_one⟩]; simp
  rw [show g 1 = f (y₀ + δ) by simp [g], htay_eq] at htay
  exact htay.trans_eq (by simp only [sub_zero, one_pow, mul_one]; ring)
end TaylorRemainder

section TreeTaylorDecomp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma elemDiff_node_ofFn {m : ℕ} (r : Fin m → ButcherTree) (f : E → E) (y : E) :
    elemDiff f (.node (List.ofFn r)) y =
      iteratedFDeriv ℝ m f y (fun j : Fin m ↦ elemDiff f (r j) y) := by
  rw [elemDiff_node]
  have aux : ∀ (k : ℕ) (hk : k = m) (g : Fin k → E),
      (∀ i : Fin k, g i = elemDiff f (r (i.cast hk)) y) →
      iteratedFDeriv ℝ k f y g = iteratedFDeriv ℝ m f y (fun j : Fin m ↦ elemDiff f (r j) y) := by
    rintro _ rfl g hg; congr 1; ext j; exact hg j
  exact aux (List.ofFn r).length List.length_ofFn _ fun i ↦ by simp [List.getElem_ofFn]; rfl
private lemma length_le_sum_map_order : ∀ cs : List ButcherTree, cs.length ≤ (cs.map order).sum
  | [] => by simp
  | c :: cs => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := order_pos c; have := length_le_sum_map_order cs; omega
private lemma norm_elemDiff_le_of_bound {f : E → E} {y : E} {N : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ N, ‖iteratedFDeriv ℝ m f y‖ ≤ M) :
    ∀ τ : ButcherTree, τ.order ≤ N + 1 → ‖elemDiff f τ y‖ ≤ M ^ τ.order
  | .node cs, hord => by
    rw [elemDiff_node, order_node]
    have hsum_le : (cs.map order).sum ≤ N := by rw [order_node] at hord; omega
    refine ((iteratedFDeriv ℝ cs.length f y).le_opNorm _).trans ?_
    have hprod : (∏ i : Fin cs.length, ‖elemDiff f cs[i] y‖) ≤
        ∏ i : Fin cs.length, M ^ cs[i].order :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_elemDiff_le_of_bound hM_nn hM
        cs[i] (((List.le_sum_of_mem (List.mem_map_of_mem
          (List.getElem_mem i.isLt))).trans hsum_le).trans (Nat.le_succ N))
    have hpow : (∏ i : Fin cs.length, M ^ cs[i].order) = M ^ (cs.map order).sum := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1; rw [← List.sum_ofFn]
      simp [List.ofFn_getElem_eq_map]
    exact (mul_le_mul (hM cs.length ((length_le_sum_map_order cs).trans hsum_le)) hprod
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM_nn).trans_eq (by rw [hpow, pow_add, pow_one])
termination_by τ => sizeOf τ
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  have hspec : sizeOf (ButcherTree.node cs) = 1 + sizeOf cs := by simp
  simp only [Fin.getElem_fin] at *; omega
private lemma norm_elemDiff_node_ofFn_le {f : E → E} {y : E} {k m : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f y‖ ≤ M) (hm : m ≤ k) (r : Fin m → ButcherTree)
    (hr : ∀ j : Fin m, (r j).order ≤ k) :
    ‖elemDiff f (.node (List.ofFn r)) y‖ ≤ M ^ (1 + ∑ j : Fin m, (r j).order) := by
  rw [elemDiff_node_ofFn]; refine ((iteratedFDeriv ℝ m f y).le_opNorm _).trans ?_
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
    (fun _ _ ↦ norm_nonneg _) fun j _ ↦
      norm_elemDiff_le_of_bound hM_nn hM (r j) ((hr j).trans (Nat.le_succ k))
  exact (mul_le_mul (hM m hm) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM_nn).trans_eq
    (by rw [Finset.prod_pow_eq_pow_sum, pow_add, pow_one])
private noncomputable def treePoly (w : ButcherTree → ℝ) (f : E → E) (k : ℕ) (h : ℝ) (y : E) :
    E := ∑ τ ∈ treesUpToOrder k, (w τ * h ^ τ.order) • elemDiff f τ y
private noncomputable def nodeProdWeight (w : ButcherTree → ℝ) : ButcherTree → ℝ
  | .node cs => (cs.length.factorial : ℝ)⁻¹ * (cs.map w).prod
private lemma nodeProdWeight_ofFn (w : ButcherTree → ℝ) {m : ℕ} (r : Fin m → ButcherTree) :
    nodeProdWeight w (.node (List.ofFn r)) = (m ! : ℝ)⁻¹ * ∏ j : Fin m, w (r j) := by
  simp only [nodeProdWeight, List.length_ofFn, List.map_ofFn, List.prod_ofFn]; rfl
private noncomputable def taylorHighTail (w : ButcherTree → ℝ) (f : E → E) (k : ℕ) (h : ℝ)
    (y : E) : E :=
  ∑ m ∈ Finset.range (k + 1), ∑ r ∈ (Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k)).filter
    (fun r ↦ k < ∑ j : Fin m, (r j).order),
    (nodeProdWeight w (.node (List.ofFn r)) * h ^ (∑ j : Fin m, (r j).order)) •
      elemDiff f (.node (List.ofFn r)) y

private lemma taylorSum_treePoly_eq (w : ButcherTree → ℝ) (f : E → E) (k : ℕ) (h : ℝ) (y : E) :
    (∑ m ∈ Finset.range (k + 1),
        (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ treePoly w f k h y)) =
      (∑ τ ∈ treesUpToOrder (k + 1),
          (nodeProdWeight w τ * h ^ (τ.order - 1)) • elemDiff f τ y) +
        taylorHighTail w f k h y := by
  classical
  let F : (m : ℕ) → (Fin m → ButcherTree) → E := fun m r ↦
    (nodeProdWeight w (.node (List.ofFn r)) * h ^ (∑ j : Fin m, (r j).order)) •
      elemDiff f (.node (List.ofFn r)) y
  have hterm : ∀ m, (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ treePoly w f k h y) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k), F m r := fun m ↦ by
    dsimp only [treePoly]
    change (m ! : ℝ)⁻¹ • (iteratedFDeriv ℝ m f y).toMultilinearMap
        (fun _ ↦ ∑ τ ∈ treesUpToOrder k, (w τ * h ^ τ.order) • elemDiff f τ y) = _
    rw [MultilinearMap.map_sum_finset, Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y
        (fun j ↦ (w (r j) * h ^ (r j).order) • elemDiff f (r j) y) = _
    dsimp only [F]
    rw [ContinuousMultilinearMap.map_smul_univ, smul_smul, ← elemDiff_node_ofFn r f y,
      nodeProdWeight_ofFn, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  have hsp : ∀ m ∈ Finset.range (k + 1),
      (∑ r ∈ Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k), F m r) =
        (∑ r ∈ (Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k)).filter
            (fun r ↦ ∑ j : Fin m, (r j).order ≤ k), F m r) +
        (∑ r ∈ (Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k)).filter
            (fun r ↦ k < ∑ j : Fin m, (r j).order), F m r) := fun m _ ↦ by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not
      (Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k))
      (fun r ↦ ∑ j : Fin m, (r j).order ≤ k) (F m)).symm
  simp_rw [hterm]; rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]; congr 1
  let P := fun m : ℕ ↦ (Fintype.piFinset (fun _ : Fin m ↦ treesUpToOrder k)).filter
    (fun r ↦ ∑ j : Fin m, (r j).order ≤ k)
  change (∑ m ∈ Finset.range (k + 1), ∑ r ∈ P m, F m r) = _
  rw [Finset.sum_sigma' (Finset.range (k + 1)) P F]
  refine Finset.sum_nbij' (fun a ↦ .node (List.ofFn a.2))
    (fun | .node cs => ⟨cs.length, fun l ↦ cs[l]⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, r⟩ ha; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, P] at ha
    rw [mem_treesUpToOrder_iff, order_node, List.map_ofFn, List.sum_ofFn]
    have hs : ∑ j : Fin m, (r j).order ≤ k := ha.2.2; simp only [Function.comp_apply]; omega
  · intro τ hτ; cases τ with | node cs =>
    rw [mem_treesUpToOrder_iff, order_node] at hτ; have hs : (cs.map order).sum ≤ k := by omega
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset, P]
    refine ⟨Nat.lt_succ_of_le ((length_le_sum_map_order cs).trans hs), fun l ↦
      mem_treesUpToOrder_iff.mpr ((List.le_sum_of_mem
        (List.mem_map_of_mem (List.getElem_mem l.isLt))).trans hs), ?_⟩
    have hfn : (∑ l : Fin cs.length, cs[l].order) = (cs.map order).sum := by
      rw [← List.sum_ofFn]; simp [List.ofFn_getElem_eq_map]
    simp only [Fin.getElem_fin] at hfn ⊢; rw [hfn]; exact hs
  · intro ⟨_, _⟩ _; exact Sigma.ext List.length_ofFn ((Fin.heq_fun_iff List.length_ofFn).mpr
      fun l ↦ by simp [List.getElem_ofFn])
  · intro τ _; cases τ with | node cs => simp [List.ofFn_getElem]
  · intro ⟨_, _⟩ _; simp only [F, order_node, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      Nat.add_sub_cancel_left]
private lemma norm_taylorHighTail_le (w : ButcherTree → ℝ) (f : E → E) (k : ℕ) {h₀ M : ℝ}
    (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M) :
    ∃ C ≥ 0, ∀ y : E, (∀ j ≤ k, ‖iteratedFDeriv ℝ j f y‖ ≤ M) →
      ∀ h : ℝ, |h| ≤ h₀ → ‖taylorHighTail w f k h y‖ ≤ C * |h| ^ (k + 1) := by
  classical
  let tb : (m : ℕ) → (Fin m → ButcherTree) → ℝ := fun m r ↦ |nodeProdWeight w (.node
    (List.ofFn r))| * h₀ ^ ((∑ j : Fin m, (r j).order) - (k + 1)) *
      M ^ (1 + ∑ j : Fin m, (r j).order)
  refine ⟨∑ m ∈ Finset.range (k + 1), ∑ r ∈ (Fintype.piFinset (fun _ : Fin m ↦
      treesUpToOrder k)).filter (fun r ↦ k < ∑ j : Fin m, (r j).order), tb m r,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun y hM h hh ↦ ?_⟩
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_treesUpToOrder_iff] at hr
  have hpow : |h| ^ (∑ j : Fin m, (r j).order) ≤
      h₀ ^ ((∑ j : Fin m, (r j).order) - (k + 1)) * |h| ^ (k + 1) := by
    conv_lhs => rw [show ∑ j : Fin m, (r j).order =
      ((∑ j : Fin m, (r j).order) - (k + 1)) + (k + 1) from (Nat.sub_add_cancel hr.2).symm, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh _)
      (pow_nonneg (abs_nonneg h) _)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (norm_elemDiff_node_ofFn_le
    hM_nn hM (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r hr.1) (norm_nonneg _)
    (by positivity)).trans_eq (by dsimp only [tb]; ring)

private lemma norm_treePoly_le (w : ButcherTree → ℝ) (f : E → E) (k : ℕ) {h₀ M : ℝ}
    (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M) :
    ∃ C ≥ 0, ∀ y : E, (∀ j ≤ k, ‖iteratedFDeriv ℝ j f y‖ ≤ M) →
      ∀ h : ℝ, |h| ≤ h₀ → ‖treePoly w f k h y‖ ≤ C * |h| := by
  refine ⟨∑ τ ∈ treesUpToOrder k, |w τ| * h₀ ^ (τ.order - 1) * M ^ τ.order,
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun y hM h hh ↦ ?_⟩
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
  have hord := order_pos τ
  have hpow : |h| ^ τ.order ≤ h₀ ^ (τ.order - 1) * |h| := by
    conv_lhs => rw [show τ.order = (τ.order - 1) + 1 by omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh _) (abs_nonneg h)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (norm_elemDiff_le_of_bound
    hM_nn hM τ ((mem_treesUpToOrder_iff.mp hτ).trans (Nat.le_succ k))) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma norm_taylorSum_sub_treePoly_le {f : E → E} {y : E} {k : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f y‖ ≤ M) {δ S : E} {rB err : ℝ} (hrB : 0 ≤ rB)
    (hδ : ‖δ‖ ≤ rB) (hS : ‖S‖ ≤ rB) (herr : ‖δ - S‖ ≤ err) :
    ‖(∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ δ)) -
        (∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ S))‖ ≤
      (∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ * M * m * rB ^ (m - 1)) * err := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp [show (fun _ : Fin 0 ↦ δ) = (fun _ : Fin 0 ↦ S) from funext fun i ↦ Fin.elim0 i]
  · have hmax : max ‖(fun _ : Fin m ↦ δ)‖ ‖(fun _ : Fin m ↦ S)‖ ≤ rB := max_le
      ((pi_norm_le_iff_of_nonneg hrB).mpr fun _ ↦ hδ)
      ((pi_norm_le_iff_of_nonneg hrB).mpr fun _ ↦ hS)
    have hdiff : ‖(fun _ : Fin m ↦ δ) - (fun _ : Fin m ↦ S)‖ ≤ err :=
      (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans herr)).mpr fun _ ↦ herr
    have hsub : ‖iteratedFDeriv ℝ m f y (fun _ ↦ δ) - iteratedFDeriv ℝ m f y (fun _ ↦ S)‖ ≤
        M * m * rB ^ (m - 1) * err := by
      refine ((iteratedFDeriv ℝ m f y).norm_image_sub_le (fun _ ↦ δ) (fun _ ↦ S)).trans ?_
      simp only [Fintype.card_fin]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hM m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _) (by positivity)
        (by positivity)) hdiff (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma f_sub_taylorTreePoly_le (w : ButcherTree → ℝ) {f : E → E} {p k : ℕ}
    (hf_cd : ContDiff ℝ (p + 1) f) (hk : k + 1 ≤ p + 1) (x₀ : E) {R' h₀ M C₀ C_k : ℝ}
    (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hC_k_nn : 0 ≤ C_k)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀ R', ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ y y' : E, y ∈ Metric.closedBall x₀ R' → y' ∈ Metric.closedBall x₀ R' →
      ∀ s : ℝ, |s| ≤ h₀ → ‖y' - y‖ ≤ C₀ * |s| →
      ‖y' - (y + treePoly w f k s y)‖ ≤ C_k * |s| ^ (k + 1) →
      ‖f y' - ∑ τ ∈ treesUpToOrder (k + 1),
          (nodeProdWeight w τ * s ^ (τ.order - 1)) • elemDiff f τ y‖ ≤ C * |s| ^ (k + 1) := by
  obtain ⟨C_S, _, hC_S⟩ := norm_treePoly_le w f k hh₀ hM_nn
  obtain ⟨C_tail, hC_tail_nn, hC_tail⟩ := norm_taylorHighTail_le w f k hh₀ hM_nn
  let rB : ℝ := max C₀ C_S * h₀
  let C_lip : ℝ := ∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ * M * m * rB ^ (m - 1)
  have hrB_nn : 0 ≤ rB := mul_nonneg (le_max_of_le_left hC₀) hh₀
  have hC_lip_nn : 0 ≤ C_lip := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨M / (k ! : ℝ) * C₀ ^ (k + 1) + C_lip * C_k + C_tail, by positivity,
    fun y y' hy hy' s hs hδ_le hdiff_le ↦ ?_⟩
  have hMy : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f y‖ ≤ M :=
    fun m hm ↦ hM m (hm.trans (Nat.le_trans (Nat.le_succ k) hk)) y hy
  let δ : E := y' - y; let S : E := treePoly w f k s y
  have htay : ‖f (y + δ) - ∑ m ∈ Finset.range (k + 1),
        (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ δ)‖ ≤ M / (k ! : ℝ) * (C₀ * |s|) ^ (k + 1) :=
    (norm_sub_taylorSum_fderiv_le (hf_cd.of_le (by exact_mod_cast hk)) fun t ht ↦
      hM (k + 1) hk _ ((convex_closedBall x₀ R').segment_subset hy hy' ⟨1 - t, t,
        sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by dsimp only [δ]; module⟩)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ_le _)
        (div_nonneg hM_nn (Nat.cast_nonneg _)))
  have hpd := norm_taylorSum_sub_treePoly_le hM_nn hMy hrB_nn
    (hδ_le.trans (mul_le_mul (le_max_left C₀ C_S) hs (abs_nonneg s) (le_max_of_le_left hC₀)))
    ((hC_S y hMy s hs).trans (mul_le_mul (le_max_right C₀ C_S) hs (abs_nonneg s)
      (le_max_of_le_left hC₀)))
    (by dsimp only [δ, S]; rwa [show y' - y - treePoly w f k s y =
      y' - (y + treePoly w f k s y) by abel] : ‖δ - S‖ ≤ C_k * |s| ^ (k + 1))
  have hsp : f y' - ∑ τ ∈ treesUpToOrder (k + 1),
        (nodeProdWeight w τ * s ^ (τ.order - 1)) • elemDiff f τ y =
      (f (y + δ) - ∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ δ)) +
      ((∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ δ)) -
        (∑ m ∈ Finset.range (k + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ S))) +
      taylorHighTail w f k s y := by rw [show y + δ = y' by simp [δ], taylorSum_treePoly_eq]; abel
  exact ((hsp ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add htay hpd) (hC_tail y hMy s hs))).trans_eq (by rw [mul_pow]; ring)

private lemma exists_bound_iteratedFDeriv_on_closedBall [FiniteDimensional ℝ E] {f : E → E}
    {n : ℕ} (hf : ContDiff ℝ n f) (x₀ : E) (r : ℝ) :
    ∃ M ≥ 0, ∀ m ≤ n, ∀ z ∈ Metric.closedBall x₀ r, ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  have hs : ∀ m : ℕ, m ≤ n → ∃ M ≥ 0, ∀ z ∈ Metric.closedBall x₀ r,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := fun m hm ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
      ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).norm).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦
      (by simpa only [Real.norm_eq_abs, abs_norm] using hM z hz : ‖_‖ ≤ M).trans (le_max_left M 0)⟩
  choose Ms hMs_nn hMs_bd using fun m : Fin (n + 1) ↦ hs m.val (Nat.lt_succ_iff.mp m.isLt)
  exact ⟨∑ m : Fin (n + 1), Ms m, Finset.sum_nonneg fun m _ ↦ hMs_nn m, fun m hm z hz ↦
    (hMs_bd ⟨m, Nat.lt_succ_of_le hm⟩ z hz).trans
      (Finset.single_le_sum (fun i _ ↦ hMs_nn i) (Finset.mem_univ _))⟩
private lemma exists_local_bound_iteratedFDeriv {f : E → E} {n : ℕ} (hf : ContDiff ℝ n f)
    (y₀ : E) : ∃ δ > 0, ∃ M ≥ 0, ∀ m ≤ n, ∀ z ∈ Metric.closedBall y₀ δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  have hs : ∀ m : ℕ, m ≤ n → ∃ δ > 0, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall y₀ δ,
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := fun m hm ↦ by
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousAt_iff.mp
      ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousAt.norm) 1 zero_lt_one
    refine ⟨δ / 2, half_pos hδ, ‖iteratedFDeriv ℝ m f y₀‖ + 1, by positivity, fun z hz ↦ ?_⟩
    have hd := hδ_le ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  choose δs hδs Ms hMs_nn hMs_bd using fun m : Fin (n + 1) ↦ hs m.val (Nat.lt_succ_iff.mp m.isLt)
  let δ : ℝ := (Finset.univ.image δs).min' ⟨δs 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨δ, (Finset.lt_min'_iff _ _).mpr fun r hr ↦
      by rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩; exact hδs m,
    ∑ m : Fin (n + 1), Ms m, Finset.sum_nonneg fun m _ ↦ hMs_nn m, fun m hm z hz ↦ ?_⟩
  let mf : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact (hMs_bd mf z (Metric.closedBall_subset_closedBall
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ mf))) hz)).trans
    (Finset.single_le_sum (fun i _ ↦ hMs_nn i) (Finset.mem_univ mf))
end TreeTaylorDecomp
end ButcherTree

/-! ### Exact B-Series Expansion of `TauCeti.flowOfLipschitz` -/
namespace ButcherTree
section FlowBSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma abs_le_abs_of_mem_uIcc {s h : ℝ} (hs : s ∈ Set.uIcc 0 h) : |s| ≤ |h| := by
  rcases le_total 0 h with hh | hh
  · rw [Set.uIcc_of_le hh] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hh]; exact hs.2
  · rw [Set.uIcc_of_ge hh] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hh]; exact neg_le_neg hs.1
private lemma norm_flowOfLipschitz_sub_self_le {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    (y : E) (t : ℝ) :
    ‖TauCeti.flowOfLipschitz f hf t y - y‖ ≤ ‖f y‖ * |t| * Real.exp (K * |t|) := by
  have hbn : ∀ (v : E → E) (hv : LipschitzWith K v) (s : ℝ), 0 ≤ s →
      ‖TauCeti.flowOfLipschitz v hv s y - y‖ ≤ ‖v y‖ * s * Real.exp (K * s) := fun v hv s hs ↦ by
    have hgr := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ v z)
      (f := fun r ↦ TauCeti.flowOfLipschitz v hv r y)
      (f' := fun r ↦ v (TauCeti.flowOfLipschitz v hv r y))
      (g := fun _ ↦ y) (g' := fun _ ↦ 0) (εf := 0) (εg := ‖v y‖) (δ := 0) (a := 0) (b := s)
      (fun _ ↦ hv) ((TauCeti.flowOfLipschitz v hv).continuous continuous_id
        continuous_const).continuousOn
      (fun r _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv y r).hasDerivWithinAt) (fun _ _ ↦ by simp)
      continuousOn_const (fun r _ ↦ (hasDerivAt_const r y).hasDerivWithinAt)
      (fun _ _ ↦ by simp [dist_eq_norm]) (by simp) s ⟨hs, le_rfl⟩
    rw [dist_eq_norm, zero_add] at hgr; refine hgr.trans ?_
    by_cases hK0 : (K : ℝ) = 0
    · simp [gronwallBound_K0, hK0, mul_comm]
    · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
      rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; simp only [sub_zero, zero_mul, zero_add]
      have hinc := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.exp) (f' := Real.exp)
        (C := Real.exp ((K : ℝ) * s)) (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]; exact Real.exp_le_exp.mpr hu.2.le)
        ((K : ℝ) * s) ⟨mul_nonneg hKp.le hs, le_rfl⟩
      rw [Real.exp_zero, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hKp.le hs))), sub_zero] at hinc
      calc ‖v y‖ / (K : ℝ) * (Real.exp ((K : ℝ) * s) - 1)
          ≤ ‖v y‖ / (K : ℝ) * ((K : ℝ) * s * Real.exp ((K : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (norm_nonneg _) hKp.le)
        _ = ‖v y‖ * s * Real.exp ((K : ℝ) * s) := by field_simp
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hbn f hf t ht
  · rw [abs_of_nonpos ht]
    have hneg : TauCeti.flowOfLipschitz f hf t y = TauCeti.flowOfLipschitz (-f) hf.neg (-t) y := by
      have hγ : ∀ r : ℝ, HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz f hf (-s) y)
          ((-f) (TauCeti.flowOfLipschitz f hf (-r) y)) r := fun r ↦ by
        simpa [Function.comp_def, Pi.neg_apply, neg_one_smul] using
          (TauCeti.hasDerivAt_flowOfLipschitz hf y (-r)).scomp r (hasDerivAt_neg r)
      simpa [Flow.map_zero_apply] using TauCeti.eq_flowOfLipschitz hf.neg hγ (-t)
    rw [hneg]; simpa [norm_neg] using hbn (-f) hf.neg (-t) (neg_nonneg.mpr ht)
private lemma flowOfLipschitz_mem_closedBall {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    {x₀ y : E} {R M₀ h₀ t : ℝ} (hM₀ : ‖f x₀‖ ≤ M₀) (hy : y ∈ Metric.closedBall x₀ R)
    (ht : |t| ≤ h₀) (hh₀ : 0 ≤ h₀) :
    TauCeti.flowOfLipschitz f hf t y ∈
      Metric.closedBall x₀ (R + (M₀ + K * R) * h₀ * Real.exp (K * h₀)) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans hM₀
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hy
  have hfy : ‖f y‖ ≤ M₀ + K * R := by
    have h1 := (norm_add_le (f x₀) (f y - f x₀)).trans' (by abel_nf; exact le_rfl)
    have h2 : ‖f y - f x₀‖ ≤ (K : ℝ) * ‖y - x₀‖ := by simpa [dist_eq_norm] using hf.dist_le_mul y x₀
    linarith [mul_le_mul_of_nonneg_left hy K.coe_nonneg]
  have hstep := (norm_flowOfLipschitz_sub_self_le hf y t).trans (mul_le_mul (mul_le_mul hfy ht
    (abs_nonneg t) (by positivity)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht
      K.coe_nonneg)) (Real.exp_pos _).le (by positivity))
  calc ‖TauCeti.flowOfLipschitz f hf t y - x₀‖
      = ‖(y - x₀) + (TauCeti.flowOfLipschitz f hf t y - y)‖ := by abel_nf
    _ ≤ ‖y - x₀‖ + ‖TauCeti.flowOfLipschitz f hf t y - y‖ := norm_add_le _ _
    _ ≤ R + (M₀ + K * R) * h₀ * Real.exp (K * h₀) := add_le_add hy hstep
private lemma nodeProdWeight_exact : ∀ c : ButcherTree,
    nodeProdWeight (fun τ ↦ τ.ordCoeff / (τ.density : ℝ)) c =
      c.ordCoeff * (c.order : ℝ) / (c.density : ℝ)
  | .node cs => by
    have hd : ∀ l : List ButcherTree, (l.map fun τ ↦ τ.ordCoeff / (τ.density : ℝ)).prod =
        (l.map ordCoeff).prod / (l.map fun τ ↦ (τ.density : ℝ)).prod := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [ih, div_mul_div_comm]
    have hn : ∀ l : List ButcherTree, ((l.map density).prod : ℝ) =
        (l.map fun τ ↦ (τ.density : ℝ)).prod := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [ih]
    rw [nodeProdWeight, ordCoeff_node, density_node, hd, ← hn]
    have hne : ((node cs).order : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (order_pos _))
    push_cast; field_simp
/-- Uniform exact-flow B-series expansion on `Metric.closedBall x₀ R` in a real Banach space. -/
theorem exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R h₀ M : ℝ}
    (hR : 0 ≤ R) (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ p + 1,
      ∀ z ∈ Metric.closedBall x₀ (R + (‖f x₀‖ + K * R) * h₀ * Real.exp (K * h₀)),
        ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  let R' : ℝ := R + (‖f x₀‖ + K * R) * h₀ * Real.exp (K * h₀)
  have hfm : ∀ y ∈ Metric.closedBall x₀ R, ∀ t, |t| ≤ h₀ →
      TauCeti.flowOfLipschitz f hf t y ∈ Metric.closedBall x₀ R' := fun y hy t ht ↦
    flowOfLipschitz_mem_closedBall hf le_rfl hy ht hh₀
  let w : ButcherTree → ℝ := fun τ ↦ τ.ordCoeff / (τ.density : ℝ)
  have hex : ∀ k h y, exactBSeriesSum f k h y = y + treePoly w f k h y := fun _ _ _ ↦ rfl
  suffices hind : ∀ k ≤ p, ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f k h y‖ ≤ C * |h| ^ (k + 1) from
    hind p le_rfl
  intro k; induction k with
  | zero =>
    refine fun _ ↦ ⟨M, hM_nn, fun y hy h hh ↦ ?_⟩
    rw [exactBSeriesSum_zero_order, TauCeti.flowOfLipschitz_eq_add_integral hf y h,
      add_sub_cancel_left, pow_one]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) _
        (hfm y hy s ((abs_le_abs_of_mem_uIcc (Set.uIoc_subset_uIcc hs)).trans hh))).trans_eq
      (by rw [sub_zero, mul_comm])
  | succ k ih =>
    intro hkp; obtain ⟨C_k, hCk_nn, hCk⟩ := ih (Nat.le_of_succ_le hkp)
    obtain ⟨C_rem, hCr_nn, hCr⟩ := f_sub_taylorTreePoly_le w hf_cd
      (Nat.succ_le_succ (Nat.le_of_succ_le hkp)) x₀ (R' := R') (M := M) (C₀ := M) (C_k := C_k)
      hh₀ hM_nn hM_nn hCk_nn hM
    refine ⟨C_rem, hCr_nn, fun y hy h hh ↦ ?_⟩
    have hfl0 : ∀ s, |s| ≤ h₀ → ‖TauCeti.flowOfLipschitz f hf s y - y‖ ≤ M * |s| := fun s hs ↦ by
      rw [TauCeti.flowOfLipschitz_eq_add_integral hf y s, add_sub_cancel_left]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) _
          (hfm y hy r ((abs_le_abs_of_mem_uIcc (Set.uIoc_subset_uIcc hr)).trans hs))).trans_eq
        (by rw [sub_zero, mul_comm])
    let ip : ℝ → E := fun s ↦ ∑ τ ∈ treesUpToOrder (k + 1),
      (nodeProdWeight w τ * s ^ (τ.order - 1)) • elemDiff f τ y
    have hint : (∫ s in (0 : ℝ)..h, ip s) = treePoly w f (k + 1) h y := by
      dsimp only [ip, treePoly]
      rw [intervalIntegral.integral_finsetSum (f := fun τ s ↦ (nodeProdWeight w τ *
        s ^ (τ.order - 1)) • elemDiff f τ y) fun τ _ ↦ (Continuous.smul (continuous_const.mul
          (continuous_pow _)) continuous_const).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow]
      have hp := order_pos τ
      have hc : ((τ.order - 1 : ℕ) : ℝ) + 1 = τ.order := by exact_mod_cast Nat.sub_add_cancel hp
      rw [Nat.sub_add_cancel hp, zero_pow (Nat.ne_of_gt hp), sub_zero, nodeProdWeight_exact, hc]
      have hne : (τ.order : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
      congr 1; dsimp only [w]; field_simp
    have hrem : ∀ s ∈ Set.uIcc (0 : ℝ) h,
        ‖f (TauCeti.flowOfLipschitz f hf s y) - ip s‖ ≤ C_rem * |h| ^ (k + 1) := fun s hs ↦ by
      have hsl := abs_le_abs_of_mem_uIcc hs; have hsa := hsl.trans hh
      have hdk := hCk y hy s hsa; rw [hex] at hdk
      exact (hCr y (TauCeti.flowOfLipschitz f hf s y) (Metric.closedBall_subset_closedBall
        (le_add_of_nonneg_right (by positivity)) hy) (hfm y hy s hsa) s hsa (hfl0 s hsa)
        hdk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hsl _) hCr_nn)
    have hcf : Continuous fun s ↦ f (TauCeti.flowOfLipschitz f hf s y) :=
      hf.continuous.comp ((TauCeti.flowOfLipschitz f hf).continuous continuous_id continuous_const)
    have hcp : Continuous ip := continuous_finsetSum _ fun _ _ ↦
      (continuous_const.mul (continuous_pow _)).smul continuous_const
    rw [TauCeti.flowOfLipschitz_eq_add_integral hf y h, hex, add_sub_add_left_eq_sub, ← hint,
      ← intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcp.intervalIntegrable _ _)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hrem s (Set.uIoc_subset_uIcc hs)).trans_eq (by rw [sub_zero, pow_succ]; ring)
/-- Pointwise exact-flow B-series expansion around `y₀` in an arbitrary real Banach space `E`. -/
theorem exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_at {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f) (y₀ : E) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖TauCeti.flowOfLipschitz f hf h y₀ - exactBSeriesSum f p h y₀‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨δ, hδ_pos, M, hM_nn, hM⟩ := exists_local_bound_iteratedFDeriv hf_cd y₀
  let B : ℝ := (‖f y₀‖ + 1) * Real.exp (K * 1); let h₀ : ℝ := min 1 (δ / B)
  have hBp : 0 < B := by positivity
  have hh₀ : 0 < h₀ := lt_min zero_lt_one (div_pos hδ_pos hBp)
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound hf hf_cd y₀
    le_rfl hh₀.le hM_nn fun m hm z hz ↦ hM m hm z (Metric.closedBall_subset_closedBall (by
      calc 0 + (‖f y₀‖ + K * 0) * h₀ * Real.exp (K * h₀)
          = ‖f y₀‖ * Real.exp (K * h₀) * h₀ := by ring
        _ ≤ B * h₀ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (min_le_left _ _) K.coe_nonneg)) (Real.exp_pos _).le
            (by positivity)) hh₀.le
        _ ≤ δ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hBp.le).trans_eq
            (mul_div_cancel₀ δ hBp.ne')) hz)
  exact ⟨C, hC_nn, h₀, hh₀, fun h hh ↦ hC y₀ (Metric.mem_closedBall_self le_rfl) h hh⟩
/-- Uniform exact-flow B-series expansion on closed balls in finite-dimensional `E`. -/
theorem exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le [FiniteDimensional ℝ E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f)
    (x₀ : E) {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_on_closedBall hf_cd x₀
    (R + (‖f x₀‖ + K * R) * h₀ * Real.exp (K * h₀))
  exact exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound hf hf_cd x₀ hR hh₀.le hM_nn hM
end FlowBSeries
end ButcherTree

/-! ### B-Series Expansion of Runge–Kutta Stages and Forward Butcher Order Theorem -/
namespace ButcherTableau
section RKStageBSeries
open ButcherTree
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def stageWeight (T : ButcherTableau s) (i : Fin s) (c : ButcherTree) : ℝ :=
  c.ordCoeff * ∑ j : Fin s, T.matrix i j * T.elemWeight c j
private lemma nodeProdWeight_stageWeight (T : ButcherTableau s) (i : Fin s) :
    ∀ τ : ButcherTree, nodeProdWeight (stageWeight T i) τ = τ.ordCoeff * T.elemWeight τ i
  | .node cs => by
    have hsp : (cs.map (stageWeight T i)).prod = (cs.map ordCoeff).prod *
        (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod := by
      induction cs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.prod_cons, stageWeight, ih]; ring
    rw [nodeProdWeight, ordCoeff_node, elemWeight_node, hsp, mul_assoc]

private lemma norm_stage_weighted_diff_le (T : ButcherTableau s) {f : E → E} {k : ℕ}
    {h C' W : ℝ} {w : Fin s → ℝ} (hw : (∑ j : Fin s, |w j|) ≤ W) (hC' : 0 ≤ C')
    (Y : Fin s → E) (y : E)
    (hbd : ∀ j : Fin s, ‖f (Y j) - ∑ τ ∈ treesUpToOrder (k + 1),
        (τ.ordCoeff * T.elemWeight τ j * h ^ (τ.order - 1)) • elemDiff f τ y‖ ≤
      C' * |h| ^ (k + 1)) :
    ‖(y + h • ∑ j : Fin s, w j • f (Y j)) - (y + ∑ τ ∈ treesUpToOrder (k + 1),
        (τ.ordCoeff * (∑ j : Fin s, w j * T.elemWeight τ j) * h ^ τ.order) •
          elemDiff f τ y)‖ ≤ W * C' * |h| ^ (k + 2) := by
  have hp : (∑ τ ∈ treesUpToOrder (k + 1), (τ.ordCoeff * (∑ j : Fin s, w j * T.elemWeight τ j) *
        h ^ τ.order) • elemDiff f τ y) = h • ∑ j : Fin s, w j • ∑ τ ∈ treesUpToOrder (k + 1),
      (τ.ordCoeff * T.elemWeight τ j * h ^ (τ.order - 1)) • elemDiff f τ y := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpw : h * h ^ (τ.order - 1) = h ^ τ.order := by
      conv_rhs => rw [← Nat.sub_add_cancel (order_pos τ), pow_add, pow_one, mul_comm]
    rw [← hpw]; ring
  rw [hp, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_eq_abs]
  have hs : ‖∑ j : Fin s, (w j • f (Y j) - w j • ∑ τ ∈ treesUpToOrder (k + 1),
      (τ.ordCoeff * T.elemWeight τ j * h ^ (τ.order - 1)) • elemDiff f τ y)‖ ≤
      W * (C' * |h| ^ (k + 1)) := (norm_sum_le _ _).trans (by
    simp_rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc ∑ j : Fin s, |w j| * ‖f (Y j) - ∑ τ ∈ treesUpToOrder (k + 1),
            (τ.ordCoeff * T.elemWeight τ j * h ^ (τ.order - 1)) • elemDiff f τ y‖
        ≤ ∑ j : Fin s, |w j| * (C' * |h| ^ (k + 1)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbd j) (abs_nonneg _)
      _ ≤ W * (C' * |h| ^ (k + 1)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hw (mul_nonneg hC' (pow_nonneg (abs_nonneg h) _)))
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg h)).trans_eq (by rw [pow_succ']; ring)

private lemma exists_norm_stageOut_sub_bSeriesStepSum_le_of_stage_bound (T : ButcherTableau s)
    {f : E → E} {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R R' h₀ M C₀ : ℝ}
    (hR : R ≤ R') (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M) (hC₀ : 0 ≤ C₀)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀ R', ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ Y : Fin s → E,
      T.IsStageSolution f h y Y → (∀ i : Fin s, Y i ∈ Metric.closedBall x₀ R') →
    (∀ i : Fin s, ‖Y i - y‖ ≤ C₀ * |h|) → ‖T.stageOut f h y Y - T.bSeriesStepSum f p h y‖ ≤
      C * |h| ^ (p + 1) := by
  have hexp : ∀ {k : ℕ} {Ck : ℝ}, k + 1 ≤ p + 1 → 0 ≤ Ck →
      (∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ Y : Fin s → E,
        T.IsStageSolution f h y Y → (∀ i, Y i ∈ Metric.closedBall x₀ R') →
        (∀ i, ‖Y i - y‖ ≤ C₀ * |h|) →
        ∀ i, ‖Y i - (y + treePoly (stageWeight T i) f k h y)‖ ≤ Ck * |h| ^ (k + 1)) →
      ∃ C' ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ Y : Fin s → E,
        T.IsStageSolution f h y Y → (∀ j, Y j ∈ Metric.closedBall x₀ R') →
        (∀ j, ‖Y j - y‖ ≤ C₀ * |h|) → ∀ i, ‖f (Y i) - ∑ τ ∈ treesUpToOrder (k + 1),
          (τ.ordCoeff * T.elemWeight τ i * h ^ (τ.order - 1)) • elemDiff f τ y‖ ≤
          C' * |h| ^ (k + 1) := by
    intro k Ck hk hCkn hCk
    choose Ci hCin hCi using fun i : Fin s ↦
      f_sub_taylorTreePoly_le (stageWeight T i) hf_cd hk x₀ hh₀ hM_nn hC₀ hCkn hM
    refine ⟨∑ j, Ci j, Finset.sum_nonneg fun j _ ↦ hCin j, fun y hy h hh Y hYs hYm hYd i ↦ ?_⟩
    have hsq : (∑ τ ∈ treesUpToOrder (k + 1), (nodeProdWeight (stageWeight T i) τ *
          h ^ (τ.order - 1)) • elemDiff f τ y) = ∑ τ ∈ treesUpToOrder (k + 1),
        (τ.ordCoeff * T.elemWeight τ i * h ^ (τ.order - 1)) • elemDiff f τ y :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [nodeProdWeight_stageWeight]
    have hbd := hCi i y (Y i) (Metric.closedBall_subset_closedBall hR hy) (hYm i) h hh (hYd i)
      (hCk y hy h hh Y hYs hYm hYd i)
    rw [hsq] at hbd; exact hbd.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hCin j) (Finset.mem_univ i)) (pow_nonneg (abs_nonneg h) _))
  have hind : ∀ k ≤ p, ∃ Ck ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ∀ Y : Fin s → E, T.IsStageSolution f h y Y → (∀ i, Y i ∈ Metric.closedBall x₀ R') →
      (∀ i, ‖Y i - y‖ ≤ C₀ * |h|) →
      ∀ i, ‖Y i - (y + treePoly (stageWeight T i) f k h y)‖ ≤ Ck * |h| ^ (k + 1) := by
    intro k; induction k with
    | zero =>
      refine fun _ ↦ ⟨C₀, hC₀, fun y _ h _ Y _ _ hYd i ↦ ?_⟩
      have he : treesUpToOrder 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
        have := mem_treesUpToOrder_iff.mp hτ; have := order_pos τ; omega
      simp [treePoly, he, hYd i]
    | succ k ih =>
      intro hkp; obtain ⟨Ck, hCkn, hCk⟩ := ih (Nat.le_of_succ_le hkp)
      obtain ⟨C', hC'n, hC'⟩ := hexp (hkp.trans (Nat.le_succ p)) hCkn hCk
      refine ⟨T.rowSumNorm * C', mul_nonneg T.rowSumNorm_nonneg hC'n,
        fun y hy h hh Y hYs hYm hYd i ↦ ?_⟩
      rw [(isStageSolution_iff_forall.mp hYs i).symm]
      exact norm_stage_weighted_diff_le T (T.sum_abs_matrix_le_rowSumNorm i) hC'n Y y
        (hC' y hy h hh Y hYs hYm hYd)
  cases p with
  | zero =>
    refine ⟨T.weightNorm * M, mul_nonneg T.weightNorm_nonneg hM_nn, fun y _ h _ Y _ hYm _ ↦ ?_⟩
    rw [bSeriesStepSum_zero_order, stageOut_apply, add_sub_cancel_left, pow_one, norm_smul,
      Real.norm_eq_abs]
    have hsum : ‖∑ i : Fin s, T.weights i • f (Y i)‖ ≤ M * T.weightNorm := (norm_sum_le _ _).trans
      (by simp_rw [norm_smul, Real.norm_eq_abs]
          calc ∑ i : Fin s, |T.weights i| * ‖f (Y i)‖ ≤ ∑ i : Fin s, |T.weights i| * M :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
                  simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) _ (hYm i))
                  (abs_nonneg _)
            _ = M * T.weightNorm := by rw [← Finset.sum_mul, weightNorm_def, mul_comm])
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)
  | succ k =>
    obtain ⟨Ck, hCkn, hCk⟩ := hind k (Nat.le_succ k)
    obtain ⟨C', hC'n, hC'⟩ := hexp (Nat.le_succ (k + 1)) hCkn hCk
    refine ⟨T.weightNorm * C', mul_nonneg T.weightNorm_nonneg hC'n,
      fun y hy h hh Y hYs hYm hYd ↦ ?_⟩
    rw [stageOut_apply, bSeriesStepSum_apply]; simp_rw [treeWeight_apply]
    exact norm_stage_weighted_diff_le T (le_of_eq T.weightNorm_def.symm) hC'n Y y
      (hC' y hy h hh Y hYs hYm hYd)

private lemma norm_stageSolution_sub_self_le (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) {y : E} {Y : Fin s → E}
    (hY : T.IsStageSolution f h y Y) (i : Fin s) :
    ‖Y i - y‖ ≤ (1 - θ)⁻¹ * T.rowSumNorm * ‖f y‖ * |h| := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hcomp : ∀ j : Fin s, ‖Y j - y‖ ≤ θ * ‖fun k ↦ Y k - y‖ + |h| * T.rowSumNorm * ‖f y‖ :=
    fun j ↦ by
      have hYj : Y j - y = h • ∑ l : Fin s, T.matrix j l • ((f (Y l) - f y) + f y) := by
        rw [(isStageSolution_iff_forall.mp hY j).symm, add_sub_cancel_left]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hYj, norm_smul, Real.norm_eq_abs]
      have hsum : ‖∑ l : Fin s, T.matrix j l • ((f (Y l) - f y) + f y)‖ ≤
          T.rowSumNorm * (L * ‖fun k ↦ Y k - y‖ + ‖f y‖) := (norm_sum_le _ _).trans (by
        simp_rw [norm_smul, Real.norm_eq_abs]
        refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add ((hf (Y l) y).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm
            (fun k ↦ Y k - y) l) hL)) le_rfl)) (abs_nonneg _)).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j) (by positivity)))
      exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans (by
        have := mul_le_mul_of_nonneg_right hh (norm_nonneg (fun k ↦ Y k - y)); linarith)
  have hpi := (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hθ.1 (norm_nonneg _))
    (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) (norm_nonneg _)))).mpr hcomp
  exact (norm_le_pi_norm (fun k ↦ Y k - y) i).trans (by
    rw [mul_assoc ((1 - θ)⁻¹), mul_assoc ((1 - θ)⁻¹), inv_mul_eq_div, le_div_iff₀ h1θ]; linarith)

private lemma norm_stageOut_sub_bSeriesStepSum_degenerate (T : ButcherTableau s) {f : E → E}
    (p : ℕ) (h : ℝ) (y : E) (Y : Fin s → E) {c : E} (hc : ∀ i : Fin s, f (Y i) = c)
    (hfc : f y = c) (hkill : ∀ τ : ButcherTree, τ ≠ leaf → T.treeWeight τ • elemDiff f τ y = 0) :
    ‖T.stageOut f h y Y - T.bSeriesStepSum f p h y‖ ≤ T.weightNorm * ‖c‖ * |h| ^ (p + 1) := by
  cases p with
  | zero =>
    rw [bSeriesStepSum_zero_order, stageOut_apply, add_sub_cancel_left, pow_one, norm_smul,
      Real.norm_eq_abs]
    have hsum : ‖∑ i : Fin s, T.weights i • f (Y i)‖ ≤ T.weightNorm * ‖c‖ :=
      (norm_sum_le _ _).trans (by simp [hc, norm_smul, ← Finset.sum_mul, weightNorm_def])
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)
  | succ k =>
    have hlm : leaf ∈ treesUpToOrder (k + 1) :=
      mem_treesUpToOrder_iff.mpr (by rw [order_leaf]; exact Nat.succ_pos k)
    have hsum_eq : (∑ τ ∈ treesUpToOrder (k + 1),
          (τ.ordCoeff * T.treeWeight τ * h ^ τ.order) • elemDiff f τ y) =
        h • ∑ i : Fin s, T.weights i • f (Y i) := by
      rw [Finset.sum_eq_single_of_mem leaf hlm fun τ _ hne ↦ by
        rw [mul_assoc, mul_comm (T.treeWeight τ), ← mul_assoc, mul_smul, hkill τ hne, smul_zero]]
      simp only [ordCoeff_leaf, one_mul, treeWeight_apply, elemWeight_leaf, mul_one, order_leaf,
        pow_one, elemDiff_leaf, smul_smul, Finset.smul_sum, hc, hfc]
      rw [← Finset.sum_smul]; congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [stageOut_apply, bSeriesStepSum_apply, hsum_eq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg T.weightNorm_nonneg (norm_nonneg _)) (pow_nonneg (abs_nonneg h) _)

/-- General B-series expansion of `T.stageOut f h y Y` for any tableau `T` under contraction. -/
theorem exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution_of_bound
    (T : ButcherTableau s) {f : E → E} {L θ : ℝ} {p : ℕ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R M : ℝ} (hR : 0 ≤ R) (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀
        (R + if T.rowSumNorm * L = 0 then 0 else (1 - θ)⁻¹ * (θ / L) * (‖f x₀‖ + L * R)),
      ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| * T.rowSumNorm * L ≤ θ →
      ∀ Y : Fin s → E, T.IsStageSolution f h y Y →
      ‖T.stageOut f h y Y - T.bSeriesStepSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  by_cases hTL : T.rowSumNorm * L = 0
  · rcases mul_eq_zero.mp hTL with hT0 | hL0
    · have hmat : ∀ i j : Fin s, T.matrix i j = 0 := fun i j ↦ abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
          (le_antisymm ((T.sum_abs_matrix_le_rowSumNorm i).trans_eq hT0)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) j (Finset.mem_univ j))
      have htw : ∀ τ, τ ≠ leaf → T.treeWeight τ = 0 := fun τ hne ↦ by
        cases τ with | node cs => cases cs with
        | nil => exact (hne leaf_def.symm).elim
        | cons _ _ => simp [treeWeight_apply, elemWeight_node, hmat]
      refine ⟨T.weightNorm * M, mul_nonneg T.weightNorm_nonneg hM_nn, fun y hy h _ Y hY ↦ ?_⟩
      have hYi : ∀ i, Y i = y := fun i ↦ by
        simpa [hmat] using (isStageSolution_iff_forall.mp hY i).symm
      have hfy : ‖f y‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero, hTL, ↓reduceIte, add_zero] using
          hM 0 (Nat.zero_le _) y (by simpa [hTL] using hy)
      exact (norm_stageOut_sub_bSeriesStepSum_degenerate T p h y Y (fun i ↦ by rw [hYi i]) rfl
        (fun τ hne ↦ by rw [htw τ hne, zero_smul])).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfy T.weightNorm_nonneg) (pow_nonneg (abs_nonneg h) _))
    · have hc : ∀ z, f z = f x₀ := fun z ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
        (by simpa [hL0] using hf z x₀))
      have hed : ∀ y τ, τ ≠ leaf → elemDiff f τ y = 0 := fun y τ hne ↦ by
        cases τ with | node cs => cases cs with
        | nil => exact (hne leaf_def.symm).elim
        | cons _ _ => rw [elemDiff_node, show f = fun _ ↦ f x₀ from funext hc,
            iteratedFDeriv_const_of_ne (by simp)]; simp
      exact ⟨T.weightNorm * ‖f x₀‖, mul_nonneg T.weightNorm_nonneg (norm_nonneg _),
        fun y _ h _ Y _ ↦ norm_stageOut_sub_bSeriesStepSum_degenerate T p h y Y (fun _ ↦ hc _)
          (hc y) (fun τ hne ↦ by rw [hed y τ hne, smul_zero])⟩
  · have hTp : 0 < T.rowSumNorm :=
      lt_of_le_of_ne T.rowSumNorm_nonneg (fun h0 ↦ hTL (by simp [← h0]))
    have hLp : 0 < L := lt_of_le_of_ne hL (fun h0 ↦ hTL (by simp [← h0]))
    let h₀ : ℝ := θ / (T.rowSumNorm * L); let M₀ : ℝ := ‖f x₀‖ + L * R
    let R' : ℝ := R + (1 - θ)⁻¹ * (θ / L) * M₀; let C₀ : ℝ := (1 - θ)⁻¹ * T.rowSumNorm * M₀
    have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hθ.2).le)
      T.rowSumNorm_nonneg) (add_nonneg (norm_nonneg _) (mul_nonneg hLp.le hR))
    obtain ⟨C, hC_nn, hC⟩ := exists_norm_stageOut_sub_bSeriesStepSum_le_of_stage_bound T hf_cd x₀
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hθ.2).le)
        (div_nonneg hθ.1 hLp.le)) (add_nonneg (norm_nonneg _) (mul_nonneg hLp.le hR))))
      (div_nonneg hθ.1 (mul_pos hTp hLp).le) hM_nn hC₀ (by simpa [hTL, R', M₀] using hM)
    refine ⟨C, hC_nn, fun y hy h hh Y hY_sol ↦ ?_⟩
    have hh_le : |h| ≤ h₀ := (le_div_iff₀ (mul_pos hTp hLp)).mpr (by linarith)
    have hyn : ‖y - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    have hfy : ‖f y‖ ≤ M₀ := by
      have h1 := (norm_add_le (f x₀) (f y - f x₀)).trans' (by abel_nf; exact le_rfl)
      linarith [hf y x₀, mul_le_mul_of_nonneg_left hyn hL]
    have hYd : ∀ i, ‖Y i - y‖ ≤ C₀ * |h| := fun i ↦
      (norm_stageSolution_sub_self_le T hf hL hθ hh hY_sol i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfy (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hθ.2).le)
          T.rowSumNorm_nonneg)) (abs_nonneg h))
    exact hC y hy h hh_le Y hY_sol (fun i ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hst : ‖Y i - y‖ ≤ (1 - θ)⁻¹ * (θ / L) * M₀ := (hYd i).trans
        ((mul_le_mul_of_nonneg_left hh_le hC₀).trans_eq (by
          have hT0 := hTp.ne'; have hL0 := hLp.ne'; dsimp only [C₀, h₀]; field_simp))
      exact (show ‖Y i - x₀‖ ≤ ‖y - x₀‖ + ‖Y i - y‖ from by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x₀) (Y i - y)).trans (add_le_add hyn hst))
      hYd

/-- Uniform B-series expansion of `T.stageOut f h y Y` on closed balls in finite-dimensional `E`. -/
theorem exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution [FiniteDimensional ℝ E]
    (T : ButcherTableau s) {f : E → E} {L θ : ℝ} {p : ℕ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| * T.rowSumNorm * L ≤ θ →
      ∀ Y : Fin s → E, T.IsStageSolution f h y Y →
      ‖T.stageOut f h y Y - T.bSeriesStepSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_on_closedBall hf_cd x₀
    (R + if T.rowSumNorm * L = 0 then 0 else (1 - θ)⁻¹ * (θ / L) * (‖f x₀‖ + L * R))
  exact T.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution_of_bound hf hL hθ hf_cd
    x₀ hR hM_nn hM
/-- Uniform B-series expansion of `T.rkStep` on closed balls in finite-dimensional `E`. -/
theorem exists_norm_rkStep_sub_bSeriesStepSum_le [CompleteSpace E] [FiniteDimensional ℝ E]
    (T : ButcherTableau s) {f : E → E} {L θ : ℝ} {p : ℕ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, ∀ (hh : |h| * T.rowSumNorm * L ≤ θ),
      ‖T.rkStep hf hL hθ hh y - T.bSeriesStepSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨C, hC_nn, hC⟩ := T.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution
    hf hL hθ hf_cd x₀ hR
  exact ⟨C, hC_nn, fun y hy h hh ↦
    hC y hy h hh (T.stages hf hL hθ hh y) (T.isStageSolution_stages hf hL hθ hh y)⟩
private lemma norm_explicitStages_sub_self_of_bound (T : ButcherTableau s) {f : E → E}
    {h M : ℝ} {y : E} (i : Fin s) (hM : 0 ≤ M)
    (hbd : ∀ j : Fin s, j.val < i.val → ‖f (T.explicitStages f h y j)‖ ≤ M) :
    ‖T.explicitStages f h y i - y‖ ≤ (T.rowSumNorm * M) * |h| := by
  rw [explicitStages_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hsum : ‖∑ j : Fin s, if j.val < i.val then T.matrix i j • f (T.explicitStages f h y j) else
      0‖ ≤ T.rowSumNorm * M := (norm_sum_le _ _).trans (by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) hM)
    by_cases hj : j.val < i.val
    · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbd j hj) (abs_nonneg _)
    · rw [ite_eq_right hj, norm_zero]; exact mul_nonneg (abs_nonneg _) hM)
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)
private lemma explicitStages_mem_closedBall_and_diff (T : ButcherTableau s) {f : E → E}
    (x₀ : E) {R h₀ M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbd : ∀ z ∈ Metric.closedBall x₀ (R + h₀ * T.rowSumNorm * M₀), ‖f z‖ ≤ M₀) :
    ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ i : Fin s,
      T.explicitStages f h y i ∈ Metric.closedBall x₀ (R + h₀ * T.rowSumNorm * M₀) ∧
        ‖T.explicitStages f h y i - y‖ ≤ (T.rowSumNorm * M₀) * |h| := by
  intro y hy h hh i; have hyn : ‖y - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → T.explicitStages f h y m ∈ Metric.closedBall x₀
      (R + h₀ * T.rowSumNorm * M₀) ∧ ‖T.explicitStages f h y m - y‖ ≤ (T.rowSumNorm * M₀) * |h|
    from hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hn := norm_explicitStages_sub_self_of_bound T m hM₀ fun j hj ↦
      hbd _ (ih j.val (hm ▸ hj) j rfl).1
    refine ⟨?_, hn⟩; rw [Metric.mem_closedBall, dist_eq_norm]
    exact (show ‖T.explicitStages f h y m - x₀‖ ≤ ‖y - x₀‖ + ‖T.explicitStages f h y m - y‖ from by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x₀) (T.explicitStages f h y m - y)).trans
      (by linarith [hn.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg T.rowSumNorm_nonneg hM₀))])
/-- Uniform B-series expansion of `T.explicitStep` on closed balls in an arbitrary normed space. -/
theorem exists_norm_explicitStep_sub_bSeriesStepSum_le_of_bound {T : ButcherTableau s}
    (hT : T.IsExplicit) {f : E → E} {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E)
    {R h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM_nn : 0 ≤ M)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀ (R + h₀ * T.rowSumNorm * M),
      ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y - T.bSeriesStepSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  let R' : ℝ := R + h₀ * T.rowSumNorm * M
  have hR' : R ≤ R' :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hh₀ T.rowSumNorm_nonneg) hM_nn)
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_stageOut_sub_bSeriesStepSum_le_of_stage_bound T hf_cd x₀
    hR' hh₀ hM_nn (mul_nonneg T.rowSumNorm_nonneg hM_nn) hM
  refine ⟨C, hC_nn, fun y hy h hh ↦ ?_⟩
  have hY := explicitStages_mem_closedBall_and_diff T x₀ hM_nn (fun z hz ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) z hz) y hy h hh
  exact hC y hy h hh (T.explicitStages f h y) (T.isStageSolution_explicitStages hT f h y)
    (fun i ↦ (hY i).1) (fun i ↦ (hY i).2)
/-- Pointwise B-series expansion of `T.explicitStep` around `y₀` in any real normed space `E`. -/
theorem exists_norm_explicitStep_sub_bSeriesStepSum_le_at {T : ButcherTableau s}
    (hT : T.IsExplicit) {f : E → E} {p : ℕ} (hf_cd : ContDiff ℝ (p + 1) f) (y₀ : E) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y₀ - T.bSeriesStepSum f p h y₀‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨δ, hδ_pos, M, hM_nn, hM⟩ := exists_local_bound_iteratedFDeriv hf_cd y₀
  let D : ℝ := T.rowSumNorm * M + 1; let h₀ : ℝ := δ / D
  have hDp : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg T.rowSumNorm_nonneg hM_nn) zero_lt_one
  have hh₀ : 0 < h₀ := div_pos hδ_pos hDp
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_explicitStep_sub_bSeriesStepSum_le_of_bound hT hf_cd y₀
    hh₀.le hM_nn fun m hm z hz ↦ hM m hm z (Metric.closedBall_subset_closedBall (by
      calc 0 + h₀ * T.rowSumNorm * M = h₀ * (T.rowSumNorm * M) := by ring
        _ ≤ δ := (mul_le_mul_of_nonneg_left (by linarith) hh₀.le).trans_eq
            (div_mul_cancel₀ δ hDp.ne')) hz)
  exact ⟨C, hC_nn, h₀, hh₀, fun h hh ↦ hC y₀ (Metric.mem_closedBall_self le_rfl) h hh⟩
private lemma explicitStages_closedBall_radius [FiniteDimensional ℝ E] (T : ButcherTableau s)
    {f : E → E} (hf_cont : Continuous f) (x₀ : E) {R h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ R_st ≥ R, ∃ M_s ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ i : Fin s,
      T.explicitStages f h y i ∈ Metric.closedBall x₀ R_st ∧
        ‖T.explicitStages f h y i - y‖ ≤ (T.rowSumNorm * M_s) * |h| := by
  have hex : ∀ k : ℕ, ∃ R_k ≥ R, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ∀ i : Fin s, i.val < k → T.explicitStages f h y i ∈ Metric.closedBall x₀ R_k := by
    intro k; induction k with
    | zero => exact ⟨R, le_rfl, fun _ _ _ _ i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨R_k, hR_k, hk⟩ := ih
      obtain ⟨M_k, hM_k⟩ := (isCompact_closedBall x₀ R_k).exists_bound_of_continuousOn
        hf_cont.norm.continuousOn
      refine ⟨R_k + h₀ * T.rowSumNorm * max M_k 0, hR_k.trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hh₀ T.rowSumNorm_nonneg) (le_max_right _ _))),
        fun y hy h hh i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Metric.closedBall_subset_closedBall (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hh₀ T.rowSumNorm_nonneg) (le_max_right _ _))) (hk y hy h hh i hlt)
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hy_n : ‖y - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
        have hd := norm_explicitStages_sub_self_of_bound T (f := f) (h := h) (y := y) i
          (le_max_right _ _) fun j hj ↦ by
            have h1 : ‖f (T.explicitStages f h y j)‖ ≤ M_k := by
              simpa only [Real.norm_eq_abs, abs_norm] using hM_k _ (hk y hy h hh j (heq ▸ hj))
            exact h1.trans (le_max_left _ _)
        calc ‖T.explicitStages f h y i - x₀‖
            = ‖(y - x₀) + (T.explicitStages f h y i - y)‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖T.explicitStages f h y i - y‖ := norm_add_le _ _
          _ ≤ R_k + h₀ * T.rowSumNorm * max M_k 0 := by
              linarith [hd.trans (mul_le_mul_of_nonneg_left hh
                (mul_nonneg T.rowSumNorm_nonneg (le_max_right _ _))), hR_k]
  obtain ⟨R_st, hR_st, hk⟩ := hex s
  have hsm : ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ → ∀ i : Fin s,
      T.explicitStages f h y i ∈ Metric.closedBall x₀ R_st :=
    fun y hy h hh i ↦ hk y hy h hh i i.isLt
  obtain ⟨M_st, hM_st⟩ := (isCompact_closedBall x₀ R_st).exists_bound_of_continuousOn
    hf_cont.norm.continuousOn
  refine ⟨R_st, hR_st, max M_st 0, le_max_right _ _, fun y hy h hh i ↦ ⟨hsm y hy h hh i,
    norm_explicitStages_sub_self_of_bound T i (le_max_right _ _) fun j _ ↦ ?_⟩⟩
  have h1 : ‖f (T.explicitStages f h y j)‖ ≤ M_st := by
    simpa only [Real.norm_eq_abs, abs_norm] using hM_st _ (hsm y hy h hh j)
  exact h1.trans (le_max_left _ _)

/-- Uniform B-series expansion of `T.explicitStep` on closed balls in finite-dimensional `E`. -/
theorem exists_norm_explicitStep_sub_bSeriesStepSum_le [FiniteDimensional ℝ E]
    {T : ButcherTableau s} (hT : T.IsExplicit) {f : E → E} {p : ℕ}
    (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y - T.bSeriesStepSum f p h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨R_st, hR_st, M_s, hM_s_nn, hst⟩ :=
    explicitStages_closedBall_radius T hf_cd.continuous x₀ hh₀
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_on_closedBall hf_cd x₀ R_st
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_stageOut_sub_bSeriesStepSum_le_of_stage_bound T hf_cd x₀
    hR_st hh₀ hM_nn (mul_nonneg T.rowSumNorm_nonneg hM_s_nn) hM
  exact ⟨C, hC_nn, fun y hy h hh ↦ hC y hy h hh (T.explicitStages f h y)
    (T.isStageSolution_explicitStages hT f h y) (fun i ↦ (hst y hy h hh i).1)
    (fun i ↦ (hst y hy h hh i).2)⟩

private lemma explicit_sub_flow_triangle [CompleteSpace E] {T : ButcherTableau s} {p : ℕ}
    (hord : T.IsOrder p) {f : E → E} {K : NNReal} (hf : LipschitzWith K f) {C₁ C₂ h : ℝ} {y : E}
    (h1 : ‖T.explicitStep f h y - T.bSeriesStepSum f p h y‖ ≤ C₁ * |h| ^ (p + 1))
    (h2 : ‖TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f p h y‖ ≤ C₂ * |h| ^ (p + 1)) :
    ‖T.explicitStep f h y - TauCeti.flowOfLipschitz f hf h y‖ ≤ (C₁ + C₂) * |h| ^ (p + 1) := by
  have hsp : T.explicitStep f h y - TauCeti.flowOfLipschitz f hf h y = (T.explicitStep f h y -
      T.bSeriesStepSum f p h y) - (TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f p h y) := by
    rw [bSeriesStepSum_eq_exactBSeriesSum_of_isOrder hord f h y]; abel
  calc ‖T.explicitStep f h y - TauCeti.flowOfLipschitz f hf h y‖
      ≤ ‖T.explicitStep f h y - T.bSeriesStepSum f p h y‖ +
          ‖TauCeti.flowOfLipschitz f hf h y - exactBSeriesSum f p h y‖ := hsp ▸ norm_sub_le _ _
    _ ≤ (C₁ + C₂) * |h| ^ (p + 1) := by linarith

/-- **Pointwise Forward Butcher Order Theorem** in an arbitrary real Banach space `E`. -/
theorem exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at [CompleteSpace E]
    {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ} (hord : T.IsOrder p) {f : E → E}
    {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f) (y₀ : E) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y₀ - TauCeti.flowOfLipschitz f hf h y₀‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨C₁, _, h₁, hh₁, hC₁⟩ := T.exists_norm_explicitStep_sub_bSeriesStepSum_le_at hT hf_cd y₀
  obtain ⟨C₂, _, h₂, hh₂, hC₂⟩ := exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_at hf hf_cd y₀
  exact ⟨C₁ + C₂, by positivity, min h₁ h₂, lt_min hh₁ hh₂, fun h hh ↦ explicit_sub_flow_triangle
    hord hf (hC₁ h (hh.trans (min_le_left _ _))) (hC₂ h (hh.trans (min_le_right _ _)))⟩

/-- **Forward Butcher Order Theorem** on closed balls in any finite-dimensional real Banach space
`E`. -/
theorem exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder [CompleteSpace E]
    [FiniteDimensional ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ}
    (hord : T.IsOrder p) {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    (hf_cd : ContDiff ℝ (p + 1) f) (x₀ : E) {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y - TauCeti.flowOfLipschitz f hf h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨C₁, _, hC₁⟩ :=
    T.exists_norm_explicitStep_sub_bSeriesStepSum_le hT hf_cd x₀ (R := R) hh₀.le
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le hf hf_cd x₀ hR hh₀
  exact ⟨C₁ + C₂, by positivity, fun y hy h hh ↦
    explicit_sub_flow_triangle hord hf (hC₁ y hy h hh) (hC₂ y hy h hh)⟩

end RKStageBSeries
end ButcherTableau

/-! ### Analytic Local Order and Converse Butcher Theorem -/
namespace ButcherTableau
section AnalyticLocalOrderDefs
variable {s : ℕ}

/-- Analytic local order `p` for `T` on Euclidean spaces and globally Lipschitz `C^∞` fields. -/
def IsAnalyticLocalOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : NNReal)
    (hf : LipschitzWith K f), ContDiff ℝ ∞ f → ∀ y₀, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStep f h y₀ - TauCeti.flowOfLipschitz f hf h y₀‖ ≤ C * |h| ^ (p + 1)

/-- Definitional unfolding of `ButcherTableau.IsAnalyticLocalOrder`. -/
lemma isAnalyticLocalOrder_def (T : ButcherTableau s) (p : ℕ) : T.IsAnalyticLocalOrder p =
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : NNReal)
      (hf : LipschitzWith K f), ContDiff ℝ ∞ f → ∀ y₀, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
        ‖T.explicitStep f h y₀ - TauCeti.flowOfLipschitz f hf h y₀‖ ≤ C * |h| ^ (p + 1)) := rfl

/-- Characterization of `ButcherTableau.IsAnalyticLocalOrder`. -/
@[simp, grind =] lemma isAnalyticLocalOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.IsAnalyticLocalOrder p ↔
      ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : NNReal)
        (hf : LipschitzWith K f), ContDiff ℝ ∞ f → ∀ y₀, ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ →
          ‖T.explicitStep f h y₀ - TauCeti.flowOfLipschitz f hf h y₀‖ ≤ C * |h| ^ (p + 1) := Iff.rfl

/-- Downward monotonicity of `ButcherTableau.IsAnalyticLocalOrder`. -/
theorem IsAnalyticLocalOrder.mono {T : ButcherTableau s} {p q : ℕ}
    (h : T.IsAnalyticLocalOrder q) (hpq : p ≤ q) : T.IsAnalyticLocalOrder p := by
  intro d f K hf hf_cd y₀; obtain ⟨C, hC_nn, h₀, hh₀_pos, hbd⟩ := h d f K hf hf_cd y₀
  refine ⟨C, hC_nn, min h₀ 1, lt_min hh₀_pos zero_lt_one, fun h hh ↦
    (hbd h (hh.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg h) (hh.trans (min_le_right _ _))
        (Nat.succ_le_succ hpq)) hC_nn)⟩

/-- **Forward Direction**: if `T` is explicit and `T.IsOrder p`, then `T.IsAnalyticLocalOrder p`. -/
theorem IsOrder.isAnalyticLocalOrder {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ}
    (hord : T.IsOrder p) : T.IsAnalyticLocalOrder p := fun _ _ _ hf hf_cd y₀ ↦
  T.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at hT hord hf
    (hf_cd.of_le (by exact_mod_cast le_top)) y₀

end AnalyticLocalOrderDefs

section ConverseButcherProof
open ButcherTree
variable {s : ℕ}

private inductive TreeVertex : ButcherTree → Type
  | root (cs : List ButcherTree) : TreeVertex (.node cs)
  | child {cs : List ButcherTree} (k : Fin cs.length) (v : TreeVertex cs[k]) :
      TreeVertex (.node cs)
private def rootOf : (τ : ButcherTree) → TreeVertex τ | .node cs => .root cs
private def subtreeAt : {τ : ButcherTree} → TreeVertex τ → ButcherTree
  | _, .root cs => .node cs
  | _, .child _ v => subtreeAt v
private lemma subtreeAt_rootOf (τ : ButcherTree) : subtreeAt (rootOf τ) = τ := by cases τ; rfl
private def childrenList : {τ : ButcherTree} → TreeVertex τ → List (TreeVertex τ)
  | _, .root cs => List.ofFn fun k : Fin cs.length ↦ .child k (rootOf cs[k])
  | _, .child k v => (childrenList v).map (.child k)
private lemma childrenList_map_subtreeAt :
    ∀ {τ : ButcherTree} (v : TreeVertex τ), subtreeAt v = .node ((childrenList v).map subtreeAt)
  | _, .root cs => by
    simp only [subtreeAt, childrenList, List.map_ofFn]; congr 1
    exact (List.ofFn_getElem (xs := cs)).symm.trans (congrArg List.ofFn (funext fun k ↦
      (subtreeAt_rootOf cs[k]).symm))
  | _, .child k v => by
    simp only [subtreeAt, childrenList, List.map_map]; exact childrenList_map_subtreeAt v
private noncomputable def treeVertexFin : (τ : ButcherTree) → Σ d : ℕ, TreeVertex τ ≃ Fin d
  | .node cs =>
    have subs : ∀ k : Fin cs.length, Σ d : ℕ, TreeVertex cs[k] ≃ Fin d := fun k ↦
      have : sizeOf cs[k] < 1 + sizeOf cs := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem k.isLt)
        simp only [Fin.getElem_fin] at *; omega
      treeVertexFin cs[k]
    let e₁ : TreeVertex (.node cs) ≃ Unit ⊕ (Σ k : Fin cs.length, Fin (subs k).1) :=
      ⟨fun | .root _ => .inl () | .child k v => .inr ⟨k, (subs k).2 v⟩,
        fun | .inl () => .root cs | .inr ⟨k, i⟩ => .child k ((subs k).2.symm i),
        fun v ↦ by cases v <;> simp, fun x ↦ by rcases x with ⟨⟩ | ⟨k, i⟩ <;> simp⟩
    ⟨_, e₁.trans (Fintype.equivFin _)⟩
termination_by τ => sizeOf τ
private def finCastEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
private noncomputable def treeMonomialField (τ : ButcherTree) {d : ℕ}
    (e : TreeVertex τ ≃ Fin d) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ((childrenList (e.symm i)).map fun w ↦ y (e w)).prod
private lemma treeMonomialField_apply (τ : ButcherTree) {d : ℕ} (e : TreeVertex τ ≃ Fin d)
    (y : EuclideanSpace ℝ (Fin d)) (v : TreeVertex τ) :
    treeMonomialField τ e y (e v) = ((childrenList v).map fun w ↦ y (e w)).prod := by
  simp [treeMonomialField]
private lemma contDiff_treeMonomialField (τ : ButcherTree) {d : ℕ} (e : TreeVertex τ ≃ Fin d) :
    ContDiff ℝ ⊤ (treeMonomialField τ e) := by
  let π := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  refine π.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hl : ∀ l : List (TreeVertex τ), ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin d) ↦
      (l.map fun w ↦ y (e w)).prod := fun l ↦ by
    induction l with
    | nil => simpa using contDiff_const
    | cons w _ ih => simpa using (EuclideanSpace.proj (e w)).contDiff.mul ih
  exact hl (childrenList (e.symm i))

private lemma iteratedFDeriv_treeMonomialField_zero (τ : ButcherTree) {d : ℕ}
    (e : TreeVertex τ ≃ Fin d) (k : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin d)) (v : TreeVertex τ) :
    iteratedFDeriv ℝ k (treeMonomialField τ e) 0 u (e v) =
      if h : k = (childrenList v).length then
        ∑ σ : Equiv.Perm (Fin (childrenList v).length),
          ∏ a : Fin (childrenList v).length, u (Fin.cast h.symm (σ a)) (e ((childrenList v)[a]))
      else 0 := by
  have hproj : (iteratedFDeriv ℝ k (treeMonomialField τ e) 0 u) (e v) =
      iteratedFDeriv ℝ k (fun y ↦ treeMonomialField τ e y (e v)) 0 u := by
    have hc := (EuclideanSpace.proj (e v)).iteratedFDeriv_comp_left
      (f := treeMonomialField τ e) (x := (0 : EuclideanSpace ℝ (Fin d)))
      ((contDiff_treeMonomialField τ e).contDiffAt) (i := k) (by simp)
    exact (DFunLike.congr_fun hc u).symm
  rw [hproj]; let m₀ : ℕ := (childrenList v).length
  have hsplit : ∀ [DecidableEq (Fin m₀)] (z : Fin m₀ → EuclideanSpace ℝ (Fin d)) (a : Fin m₀)
      (w : EuclideanSpace ℝ (Fin d)), (∏ b : Fin m₀, Function.update z a w b
        (e ((childrenList v)[b]))) = w (e ((childrenList v)[a])) *
          ∏ b ∈ Finset.univ \ {a}, z b (e ((childrenList v)[b])) := fun z a w ↦ by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun b hb ↦ by
      simp [Function.update_of_ne (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2)])
  let M_v_ml : (Fin m₀ → EuclideanSpace ℝ (Fin d)) →ₘₗ[ℝ] ℝ := {
    toFun := fun z ↦ ∏ a : Fin m₀, z a (e ((childrenList v)[a]))
    map_update_add' := fun z a x y ↦ by
      rw [hsplit z a (x + y), hsplit z a x, hsplit z a y, PiLp.add_apply, add_mul]
    map_update_smul' := fun z a c x ↦ by
      rw [hsplit z a (c • x), hsplit z a x, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
        smul_eq_mul, mul_assoc] }
  let M_v : (EuclideanSpace ℝ (Fin d)) [×m₀]→L[ℝ] ℝ := M_v_ml.mkContinuous 1 fun z ↦ by
    rw [one_mul]; change |∏ a : Fin m₀, z a (e ((childrenList v)[a]))| ≤ ∏ a : Fin m₀, ‖z a‖
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z a) (e ((childrenList v)[a]))
  let p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℝ :=
    fun j ↦ if hj : j = m₀ then hj ▸ M_v else 0
  have hfps : HasFiniteFPowerSeriesOnBall (fun y ↦ treeMonomialField τ e y (e v)) p 0 (m₀ + 1) ⊤ :=
    HasFiniteFPowerSeriesOnBall.mk'
      (fun j hj ↦ by dsimp only [p]; split_ifs with h <;> [omega; rfl])
      ENNReal.coe_lt_top fun y _ ↦ by
        rw [zero_add, Finset.sum_eq_single_of_mem m₀ (Finset.mem_range.mpr (Nat.lt_succ_self m₀))
          fun j _ hj ↦ by simp [p, hj]]
        simp only [p, ↓reduceDIte, M_v, MultilinearMap.coe_mkContinuous, M_v_ml]
        rw [treeMonomialField_apply, ← List.ofFn_getElem_eq_map, List.prod_ofFn]; rfl
  rw [hfps.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace u (n := k)]
  by_cases hkm : k = m₀
  · subst hkm; rw [dite_eq_left rfl]
    simp only [p, ↓reduceDIte, M_v, MultilinearMap.coe_mkContinuous, M_v_ml, Fin.cast_refl]; rfl
  · rw [dite_eq_right hkm]; exact Finset.sum_eq_zero fun σ _ ↦ by simp [p, hkm]

private lemma exists_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ σ : Fin l₂.length ≃ Fin l₁.length, ∀ i : Fin l₂.length, l₁[σ i] = l₂[i]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | x :: l₁, _ :: l₂, .cons _ hp => by
    obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hp
    let f : Fin (l₂.length + 1) → Fin (l₁.length + 1) := Fin.cases 0 (fun j ↦ (σ j).succ)
    refine ⟨Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩, fun i ↦ ?_⟩
    · cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => rfl | succ => exact absurd hab.symm (Fin.succ_ne_zero _)
      | succ a => cases b using Fin.cases with
        | zero => exact absurd hab (Fin.succ_ne_zero _)
        | succ b => simp only [f, Fin.cases_succ, Fin.succ_inj] at hab; rw [σ.injective hab]
    · cases b using Fin.cases with
      | zero => exact ⟨0, rfl⟩ | succ b => exact ⟨(σ.symm b).succ, by simp [f]⟩
    · cases i using Fin.cases with
      | zero => change (x :: l₁)[(f 0).val] = _; simp [f]
      | succ j =>
        change (x :: l₁)[(f j.succ).val] = _
        rw [show f j.succ = (σ j).succ by simp [f]]; exact hσ j
  | _, _, .swap x y l => ⟨Equiv.swap 0 1, fun i ↦ by
      cases i using Fin.cases with | zero => simp | succ i => cases i using Fin.cases with
      | zero => simp | succ j =>
        have h0 : j.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have h1 : j.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
          Fin.succ_ne_zero j (Fin.succ_inj.mp h)
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]⟩
  | _, _, .trans hp₁ hp₂ => by
    obtain ⟨σ₁, hσ₁⟩ := exists_equiv_of_perm hp₁; obtain ⟨σ₂, hσ₂⟩ := exists_equiv_of_perm hp₂
    exact ⟨σ₂.trans σ₁, fun i ↦ by simp [hσ₁, hσ₂]⟩

private lemma elemDiff_treeMonomialField_zero_nonneg (τ : ButcherTree) {d : ℕ}
    (e : TreeVertex τ ≃ Fin d) :
    ∀ (τ' : ButcherTree) (v : TreeVertex τ), 0 ≤ elemDiff (treeMonomialField τ e) τ' 0 (e v)
  | .node cs', v => by
    rw [elemDiff_node, iteratedFDeriv_treeMonomialField_zero]
    split_ifs with hlen
    · exact Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun a _ ↦
        elemDiff_treeMonomialField_zero_nonneg τ e cs'[Fin.cast hlen.symm (σ a)]
          ((childrenList v)[a])
    · exact le_rfl
termination_by τ' => sizeOf τ'
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem (Fin.isLt _)))
    (by simp [ButcherTree.node.sizeOf_spec])

private lemma isTreeIso_subtreeAt_iff_pos_elemDiff (τ : ButcherTree) {d : ℕ}
    (e : TreeVertex τ ≃ Fin d) :
    ∀ (τ' : ButcherTree) (v : TreeVertex τ),
      τ'.IsTreeIso (subtreeAt v) ↔ 0 < elemDiff (treeMonomialField τ e) τ' 0 (e v)
  | .node cs', v => by
    rw [elemDiff_node, iteratedFDeriv_treeMonomialField_zero, childrenList_map_subtreeAt v]
    constructor
    · intro hiso; cases hiso with | node hp hf =>
      rename_i cs_mid
      have hlm : cs_mid.length = (childrenList v).length := by
        simpa [List.length_map] using hf.length_eq
      have hlen : cs'.length = (childrenList v).length := hp.length_eq.trans hlm
      rw [dite_eq_left hlen]; obtain ⟨σ₀, hσ₀⟩ := exists_equiv_of_perm hp
      let σ : Equiv.Perm (Fin (childrenList v).length) :=
        ((finCastEquiv hlm.symm).trans σ₀).trans (finCastEquiv hlen)
      have htp : (0 : ℝ) < ∏ a : Fin (childrenList v).length, elemDiff (treeMonomialField τ e)
          cs'[Fin.cast hlen.symm (σ a)] 0 (e ((childrenList v)[a])) := Finset.prod_pos fun a _ ↦ by
        have ha_eq : cs'[Fin.cast hlen.symm (σ a)] = cs_mid[Fin.cast hlm.symm a] := by
          have h' := hσ₀ (Fin.cast hlm.symm a)
          simpa only [Fin.getElem_fin, show (Fin.cast hlen.symm (σ a)).val =
            (σ₀ (Fin.cast hlm.symm a)).val from rfl] using h'
        exact (isTreeIso_subtreeAt_iff_pos_elemDiff τ e (cs'[Fin.cast hlen.symm (σ a)])
          ((childrenList v)[a])).mp (by
          rw [ha_eq]; simpa using (List.forall₂_iff_get.mp hf).2 a.val (hlm.symm ▸ a.isLt)
              (by simp))
      exact lt_of_lt_of_le htp (Finset.single_le_sum (f := fun σ' ↦
        ∏ a : Fin (childrenList v).length, elemDiff (treeMonomialField τ e)
          cs'[Fin.cast hlen.symm (σ' a)] 0 (e ((childrenList v)[a])))
        (fun σ' _ ↦ Finset.prod_nonneg fun a _ ↦ elemDiff_treeMonomialField_zero_nonneg τ e
          cs'[Fin.cast hlen.symm (σ' a)] ((childrenList v)[a])) (Finset.mem_univ σ))
    · intro hpos; by_cases hlen : cs'.length = (childrenList v).length
      · rw [dite_eq_left hlen] at hpos
        obtain ⟨σ, hσ_pos⟩ : ∃ σ : Equiv.Perm (Fin (childrenList v).length), (0 : ℝ) <
            ∏ a, elemDiff (treeMonomialField τ e) cs'[Fin.cast hlen.symm (σ a)] 0
              (e ((childrenList v)[a])) := by
          by_contra! hle
          have := Finset.sum_nonpos (s := (Finset.univ : Finset (Equiv.Perm _))) fun σ _ ↦ hle σ
          linarith
        have hfp : ∀ a : Fin (childrenList v).length, (0 : ℝ) < elemDiff (treeMonomialField τ e)
            cs'[Fin.cast hlen.symm (σ a)] 0 (e ((childrenList v)[a])) := fun a ↦
          lt_of_le_of_ne (elemDiff_treeMonomialField_zero_nonneg τ e
            cs'[Fin.cast hlen.symm (σ a)] ((childrenList v)[a])) fun h0 ↦ by
              have : (∏ b : Fin (childrenList v).length, elemDiff (treeMonomialField τ e)
                  cs'[Fin.cast hlen.symm (σ b)] 0 (e ((childrenList v)[b]))) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ a) h0.symm
              linarith
        let cs_mid : List ButcherTree :=
          List.ofFn fun a : Fin (childrenList v).length ↦ cs'[Fin.cast hlen.symm (σ a)]
        have hperm : cs'.Perm cs_mid := by
          classical
          rw [List.perm_iff_count]; intro t
          have hc1 : cs'.count t = Fintype.card {i : Fin cs'.length // cs'[i] = t} := by
            conv_lhs => rw [← List.ofFn_getElem (xs := cs')]
            rw [List.count_ofFn]; simp [Fintype.card_subtype]
          have hc2 : cs_mid.count t = Fintype.card {a : Fin (childrenList v).length //
              cs'[Fin.cast hlen.symm (σ a)] = t} := by
            dsimp only [cs_mid]; rw [List.count_ofFn]; simp [Fintype.card_subtype]
          rw [hc1, hc2]; exact Fintype.card_congr
            ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm (Fin.cast hlen i), by simpa using hi⟩,
              fun ⟨a, ha⟩ ↦ ⟨Fin.cast hlen.symm (σ a), ha⟩,
              fun ⟨_, _⟩ ↦ by ext; simp, fun ⟨_, _⟩ ↦ by ext; simp⟩
        have hf2 : List.Forall₂ IsTreeIso cs_mid ((childrenList v).map subtreeAt) := by
          rw [List.forall₂_iff_get]; refine ⟨by simp [cs_mid], fun a _ ha₂ ↦ ?_⟩
          simp only [cs_mid, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
          have ha' : a < (childrenList v).length := by simpa using ha₂
          exact (isTreeIso_subtreeAt_iff_pos_elemDiff τ e cs'[Fin.cast hlen.symm (σ ⟨a, ha'⟩)]
            ((childrenList v)[a])).mpr (hfp ⟨a, ha'⟩)
        exact .node hperm hf2
      · rw [dite_eq_right hlen] at hpos; exact absurd hpos (lt_irrefl 0)
termination_by τ' => sizeOf τ'
decreasing_by
  all_goals
    exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem (Fin.isLt _)))
      (by simp [ButcherTree.node.sizeOf_spec])

private lemma vanishing_poly_coeff {a : ℕ → ℝ} {p : ℕ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbd : ∀ h : ℝ, |h| ≤ δ → |∑ k ∈ Finset.Icc 1 p, a k * h ^ k| ≤ C * |h| ^ (p + 1)) :
    ∀ k ∈ Finset.Icc 1 p, a k = 0 := by
  suffices hs : ∀ k ≤ p, 1 ≤ k → a k = 0 from
    fun k hk ↦ hs k (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkp hk1; by_contra hak
    let B : ℝ := C + ∑ j ∈ Finset.Icc (k + 1) p, |a j|
    have hB : 0 ≤ B := add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let h : ℝ := min (min δ 1) (|a k| / (2 * (B + 1)))
    have hhp : 0 < h := lt_min (lt_min hδ zero_lt_one) (div_pos (abs_pos.mpr hak) (by positivity))
    have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hbdh := hbd h (by rw [abs_of_pos hhp]; exact (min_le_left _ _).trans (min_le_left _ _))
    rw [abs_of_pos hhp] at hbdh
    have hsp : (∑ j ∈ Finset.Icc 1 p, a j * h ^ j) =
        a k * h ^ k + ∑ j ∈ Finset.Icc (k + 1) p, a j * h ^ j := by
      have h1 : Finset.Icc 1 p = Finset.Icc 1 (k - 1) ∪ insert k (Finset.Icc (k + 1) p) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
      rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert] at hj₁ hj₂; omega),
        Finset.sum_eq_zero (fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj; rw [ih j (by omega) (by omega) hj'.1, zero_mul]),
        zero_add, Finset.sum_insert (by simp)]
    rw [hsp] at hbdh
    have htri : |a k| * h ^ k - |∑ j ∈ Finset.Icc (k + 1) p, a j * h ^ j| ≤
        |a k * h ^ k + ∑ j ∈ Finset.Icc (k + 1) p, a j * h ^ j| := by
      simpa [abs_mul, abs_pow, abs_of_pos hhp] using
        abs_sub_abs_le_abs_sub (a k * h ^ k) (-(∑ j ∈ Finset.Icc (k + 1) p, a j * h ^ j))
    have htl : |∑ j ∈ Finset.Icc (k + 1) p, a j * h ^ j| ≤
        (∑ j ∈ Finset.Icc (k + 1) p, |a j|) * h ^ (k + 1) := (Finset.abs_sum_le_sum_abs _ _).trans
      (by rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_pow, abs_of_pos hhp]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hhp.le hh1 (Finset.mem_Icc.mp hj).1) (abs_nonneg _))
    have hCl : C * h ^ (p + 1) ≤ C * h ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hhp.le hh1 (Nat.succ_le_succ hkp)) hC
    have hkey : |a k| ≤ B * h := le_of_mul_le_mul_right (by
      have hkl : |a k| * h ^ k ≤ B * h ^ (k + 1) := by dsimp only [B]; linarith
      rw [pow_succ] at hkl; linarith) (pow_pos hhp k)
    have hB1 : B + 1 ≠ 0 := by linarith
    have hfin : B * h ≤ |a k| / 2 := calc
      B * h ≤ B * (|a k| / (2 * (B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
      _ ≤ (B + 1) * (|a k| / (2 * (B + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) (by positivity))
      _ = |a k| / 2 := by field_simp
    have : 0 < |a k| := abs_pos.mpr hak; linarith

private lemma elemDiff_eq_of_eventuallyEq_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {y : E} (h : f =ᶠ[𝓝 y] g) :
    ∀ τ : ButcherTree, elemDiff f τ y = elemDiff g τ y
  | .node cs => by
    rw [elemDiff_node, elemDiff_node, (h.iteratedFDeriv ℝ cs.length).eq_of_nhds]
    congr 1; ext j; exact elemDiff_eq_of_eventuallyEq_nhds h cs[j]
termination_by τ => sizeOf τ
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem (Fin.isLt _)))
    (by simp [ButcherTree.node.sizeOf_spec])

/-- **Converse Butcher Theorem**: if an explicit Butcher tableau `T` has analytic local order `p`
on all Euclidean spaces, then `T` satisfies all Butcher-tree order conditions `T.IsOrder p`. -/
theorem IsAnalyticLocalOrder.isOrder {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ}
    (hord : T.IsAnalyticLocalOrder p) : T.IsOrder p := by
  intro τ hτ
  let d : ℕ := (treeVertexFin τ).1; let e : TreeVertex τ ≃ Fin d := (treeVertexFin τ).2
  let P := treeMonomialField τ e
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ χ y • P y
  have hf_cd : ContDiff ℝ ∞ f :=
    (χ.contDiff (n := (⊤ : ℕ∞))).smul ((contDiff_treeMonomialField τ e).of_le le_top)
  obtain ⟨K, hf_lip⟩ := hf_cd.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport.smul_right
    (by simp)
  change LipschitzWith K f at hf_lip
  have helem : ∀ τ' : ButcherTree, elemDiff f τ' 0 = elemDiff P τ' 0 :=
    elemDiff_eq_of_eventuallyEq_nhds (χ.eventuallyEq_one.mono fun y hy ↦ by simp [f, hy])
  obtain ⟨C₁, _, h₁, hh₁, hbd₁⟩ := hord d f K hf_lip hf_cd 0
  obtain ⟨C₂, _, h₂, hh₂, hbd₂⟩ := T.exists_norm_explicitStep_sub_bSeriesStepSum_le_at
    hT (p := p) (hf_cd.of_le (by exact_mod_cast le_top)) 0
  obtain ⟨C₃, _, h₃, hh₃, hbd₃⟩ := exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_at
    hf_lip (p := p) (hf_cd.of_le (by exact_mod_cast le_top)) 0
  let v₀ : Fin d := e (rootOf τ)
  let a : ℕ → ℝ := fun k ↦ ∑ τ' ∈ (treesUpToOrder p).filter (fun τ' ↦ τ'.order = k),
    τ'.ordCoeff * (T.treeWeight τ' - 1 / (τ'.density : ℝ)) * (elemDiff P τ' 0 v₀)
  have hpoly : ∀ h : ℝ, |h| ≤ min h₁ (min h₂ h₃) →
      |∑ k ∈ Finset.Icc 1 p, a k * h ^ k| ≤ (C₁ + C₂ + C₃) * |h| ^ (p + 1) := fun h hh ↦ by
    have hdiff : ‖T.bSeriesStepSum f p h 0 - exactBSeriesSum f p h 0‖ ≤
        (C₁ + C₂ + C₃) * |h| ^ (p + 1) := by
      have h1 := hbd₁ h (hh.trans (min_le_left _ _))
      have h2 := hbd₂ h (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 := hbd₃ h (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsp : T.bSeriesStepSum f p h 0 - exactBSeriesSum f p h 0 =
          -(T.explicitStep f h 0 - T.bSeriesStepSum f p h 0) +
            (T.explicitStep f h 0 - TauCeti.flowOfLipschitz f hf_lip h 0) +
            (TauCeti.flowOfLipschitz f hf_lip h 0 - exactBSeriesSum f p h 0) := by abel
      exact (hsp ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by rw [norm_neg]; linarith)
    have hceq : (T.bSeriesStepSum f p h 0 - exactBSeriesSum f p h 0) v₀ =
        ∑ k ∈ Finset.Icc 1 p, a k * h ^ k := by
      rw [bSeriesStepSum_apply, exactBSeriesSum_apply, add_sub_add_left_eq_sub]
      change (EuclideanSpace.proj v₀) ((∑ τ' ∈ treesUpToOrder p, (τ'.ordCoeff * T.treeWeight τ' *
          h ^ τ'.order) • elemDiff f τ' 0) - (∑ τ' ∈ treesUpToOrder p,
          (τ'.ordCoeff / (τ'.density : ℝ) * h ^ τ'.order) • elemDiff f τ' 0)) = _
      rw [map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := treesUpToOrder p) (t := Finset.Icc 1 p)
        (g := fun τ' ↦ τ'.order)
        (fun τ' hτ' ↦ Finset.mem_Icc.mpr ⟨order_pos τ', mem_treesUpToOrder_iff.mp hτ'⟩)
        (fun τ' ↦ τ'.ordCoeff * (T.treeWeight τ' - 1 / (τ'.density : ℝ)) *
          (elemDiff P τ' 0 v₀) * h ^ τ'.order)).symm
      calc ∑ τ' ∈ treesUpToOrder p, ((EuclideanSpace.proj v₀) ((τ'.ordCoeff * T.treeWeight τ' *
            h ^ τ'.order) • elemDiff f τ' 0) - (EuclideanSpace.proj v₀) ((τ'.ordCoeff /
            (τ'.density : ℝ) * h ^ τ'.order) • elemDiff f τ' 0))
          = ∑ τ' ∈ treesUpToOrder p, τ'.ordCoeff * (T.treeWeight τ' - 1 / (τ'.density : ℝ)) *
              (elemDiff P τ' 0 v₀) * h ^ τ'.order := Finset.sum_congr rfl fun τ' _ ↦ by
            simp only [PiLp.proj_apply, map_smul, smul_eq_mul, helem]; ring
        _ = ∑ k ∈ Finset.Icc 1 p, a k * h ^ k := by
            rw [hfib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [a]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ' hτ' ↦ by rw [(Finset.mem_filter.mp hτ').2]
    rw [← hceq]
    exact (by simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (T.bSeriesStepSum f p h 0 - exactBSeriesSum f p h 0) v₀ : |_| ≤ _).trans
      hdiff
  have ha0 : a τ.order = 0 := vanishing_poly_coeff (by positivity)
    (lt_min hh₁ (lt_min hh₂ hh₃)) hpoly τ.order (Finset.mem_Icc.mpr ⟨order_pos τ, hτ⟩)
  let S_pos : ℝ := ∑ τ' ∈ (treesUpToOrder p).filter (fun τ' ↦ τ'.order = τ.order),
    τ'.ordCoeff * elemDiff P τ' 0 v₀
  have ha_fac : a τ.order = (T.treeWeight τ - 1 / (τ.density : ℝ)) * S_pos := by
    dsimp only [a, S_pos]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    by_cases hiso : τ'.IsTreeIso τ
    · rw [hiso.treeWeight_eq T, hiso.density_eq]; ring
    · have h0 : elemDiff P τ' 0 v₀ = 0 := by
        have hle := elemDiff_treeMonomialField_zero_nonneg τ e τ' (rootOf τ)
        have hnp : ¬ 0 < elemDiff P τ' 0 v₀ := fun hp ↦ hiso (by simpa only [subtreeAt_rootOf] using
          (isTreeIso_subtreeAt_iff_pos_elemDiff τ e τ' (rootOf τ)).mpr hp)
        linarith
      rw [h0]; ring
  have hS_pos : 0 < S_pos := lt_of_lt_of_le (mul_pos (ordCoeff_pos τ)
    ((isTreeIso_subtreeAt_iff_pos_elemDiff τ e τ (rootOf τ)).mp (by
      rw [subtreeAt_rootOf]; exact IsTreeIso.refl τ)))
    (Finset.single_le_sum (f := fun τ' ↦ τ'.ordCoeff * elemDiff P τ' 0 v₀) (fun τ' _ ↦ mul_nonneg
      (ordCoeff_pos τ').le (elemDiff_treeMonomialField_zero_nonneg τ e τ' (rootOf τ)))
      (Finset.mem_filter.mpr ⟨mem_treesUpToOrder_iff.mpr hτ, rfl⟩))
  rw [ha_fac] at ha0; exact sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_right hS_pos.ne')

/-- **Butcher's Fundamental Order Theorem**: `T` has analytic local order `p` iff `T.IsOrder p`. -/
theorem isAnalyticLocalOrder_iff_isOrder {T : ButcherTableau s} (hT : T.IsExplicit) (p : ℕ) :
    T.IsAnalyticLocalOrder p ↔ T.IsOrder p :=
  ⟨fun h ↦ h.isOrder hT, fun h ↦ h.isAnalyticLocalOrder hT⟩
end ConverseButcherProof
end ButcherTableau

/-! ### Analytic Order Witnesses for Canonical Explicit Runge–Kutta Schemes -/
section AnalyticOrderWitnesses
/-- The 2-stage explicit Heun tableau has analytic local order `2`. -/
theorem heunTableau_isAnalyticLocalOrder_two : heunTableau.IsAnalyticLocalOrder 2 :=
  ((ButcherTableau.isOrder_two_iff_isOrderTwo heunTableau_isNodeConsistent).mpr
    heunTableau_isOrderTwo).isAnalyticLocalOrder heunTableau_isExplicit
/-- The 2-stage explicit Heun tableau does not have analytic local order `3`. -/
theorem not_heunTableau_isAnalyticLocalOrder_three : ¬ heunTableau.IsAnalyticLocalOrder 3 := by
  rw [ButcherTableau.isAnalyticLocalOrder_iff_isOrder heunTableau_isExplicit,
    ButcherTableau.isOrder_three_iff_isOrderThree heunTableau_isNodeConsistent]
  exact not_heunTableau_isOrderThree
/-- The 3-stage explicit Shu–Osher RK3 tableau has analytic local order `3`. -/
theorem shuOsherRK3Tableau_isAnalyticLocalOrder_three :
    shuOsherRK3Tableau.IsAnalyticLocalOrder 3 :=
  shuOsherRK3Tableau_isOrder_three.isAnalyticLocalOrder shuOsherRK3Tableau_isExplicit
/-- The 3-stage explicit Shu–Osher RK3 tableau does not have analytic local order `4`. -/
theorem not_shuOsherRK3Tableau_isAnalyticLocalOrder_four :
    ¬ shuOsherRK3Tableau.IsAnalyticLocalOrder 4 := by
  rw [ButcherTableau.isAnalyticLocalOrder_iff_isOrder shuOsherRK3Tableau_isExplicit]
  exact not_shuOsherRK3Tableau_isOrder_four
/-- The classical 4-stage explicit RK4 tableau has analytic local order `4`. -/
theorem classicRK4Tableau_isAnalyticLocalOrder_four : classicRK4Tableau.IsAnalyticLocalOrder 4 :=
  classicRK4Tableau_isOrder_four.isAnalyticLocalOrder classicRK4Tableau_isExplicit
/-- The classical 4-stage explicit RK4 tableau does not have analytic local order `5`. -/
theorem not_classicRK4Tableau_isAnalyticLocalOrder_five :
    ¬ classicRK4Tableau.IsAnalyticLocalOrder 5 := by
  rw [ButcherTableau.isAnalyticLocalOrder_iff_isOrder classicRK4Tableau_isExplicit]
  exact not_classicRK4Tableau_isOrder_five
end AnalyticOrderWitnesses
