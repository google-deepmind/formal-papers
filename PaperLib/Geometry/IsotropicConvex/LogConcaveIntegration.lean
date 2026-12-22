module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Geometry.IsotropicConvex.GaussianSandwiched
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Geometry.Convex.AnnealedGridIntegration
import Mathlib.Data.List.Sort
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Lovász–Vempala Randomized Log-Concave Integration and Confidence Amplification

This module proves the randomized polynomial-query integration theorem
`MeasureTheory.lovasz_vempala_logConcave_integration` (Lovász and Vempala, *Random Structures &
Algorithms* 30(3), 307–358, 2007, Theorem 1.1 and Section 5; building on Applegate and Kannan,
*STOC '91*, 156–163, 1991, and Frieze and Kannan, *Ann. Appl. Probab.* 9(1), 14–26, 1999) for
functions satisfying `MeasureTheory.IsGaussianSandwichedLogConcave` unconditionally under standard
Lean axioms, together with its coordinate-free inner-product transfer
(`MeasureTheory.exists_logConcave_integration`) and median-of-$(2r+1)$ confidence amplification
(`MeasureTheory.exists_amplified_logConcave_integration`).

## Main declarations

- `MeasureTheory.lovasz_vempala_logConcave_integration`: unconditional randomized polynomial-query
  integration on `EuclideanSpace ℝ (Fin m)` for all dimensions `m : ℕ`.
- `MeasureTheory.exists_logConcave_integration`: coordinate-free transfer to arbitrary
  finite-dimensional Borel real inner product spaces.
- `MeasureTheory.exists_amplified_logConcave_integration`: confidence-amplified randomized
  integration with arbitrary failure tolerance `0 < δ ≤ 1` via median-of-`(2r + 1)` boosting.

## References

* Alexander Barvinok, *Computing the theta function*, arXiv:2208.05405 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Lovász–Vempala Randomized Log-Concave Integration Theorem -/

/-- **Lovász–Vempala Randomized Log-Concave Integration Theorem** (L. Lovász and S. Vempala,
*Random Structures & Algorithms* 30(3), 307–358, 2007, Theorem 1.1 and Section 5; building on
D. Applegate and R. Kannan, *STOC '91*, 156–163, 1991, and A. Frieze and R. Kannan, *Ann. Appl.
Probab.* 9(1), 14–26, 1999): there exist universal polynomial constants $C, d \in \mathbb{N}$ such
that for every dimension $m \in \mathbb{N}$, Gaussian-envelope bound $R \ge 0$, and relative
tolerance $0 < \varepsilon \le 1$, there exists a randomized adaptive evaluation-oracle algorithm
on $\mathbb{R}^m$ which, for every positive log-concave function $g : \mathbb{R}^m \to \mathbb{R}$
satisfying $|\ln g(t) + \lVert t \rVert^2 / 2| \le R$, makes at most
$(C + 1) (m + R + \varepsilon^{-1} + 1)^d$ point-evaluation queries on $g$ and approximates
$\int_{\mathbb{R}^m} g$ within relative error $\varepsilon$ with probability at least $3/4$. -/
theorem lovasz_vempala_logConcave_integration :
    ∃ (C d : ℕ),
      ∀ (m : ℕ) (R ε : ℝ), 0 ≤ R → 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ),
          ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
            IsGaussianSandwichedLogConcave R g →
            (3 / 4 : ℝ≥0∞) ≤
              M.toOuterMeasure
                {T | (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * ((m : ℝ) + R + ε⁻¹ + 1) ^ d ∧
                  |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
  obtain ⟨C, d, hpos⟩ := lovasz_vempala_logConcave_integration_pos
  refine ⟨C, d, fun m R ε hR hε hε1 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨M, hcost, hacc⟩ := lovasz_vempala_logConcave_integration_zero R ε hR hε hε1
    refine ⟨M, fun g hg ↦ ?_⟩
    have h1 : M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} = 1 := hacc g hg
    have hbase : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + R + ε⁻¹ + 1 := by
      have hε_inv : (0 : ℝ) ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      simp only [Nat.cast_zero, zero_add]
      linarith
    have hpow : (1 : ℝ) ≤ (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d := one_le_pow₀ hbase
    have hC1 : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le C)
    have hbound : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d := by
      nlinarith
    have hle : M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} ≤
        M.toOuterMeasure
          {T | (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d ∧
            |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
      classical
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun T ↦ ?_
      by_cases hT : T ∈ M.support
      · by_cases herr : |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t
        · have hc : (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d :=
            (show (T.cost g : ℝ) ≤ 1 by exact_mod_cast hcost T hT g).trans hbound
          have hmem₁ : T ∈ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ |
              |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := herr
          have hmem₂ : T ∈ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ |
              (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d ∧
                |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := ⟨hc, herr⟩
          rw [Set.indicator_of_mem hmem₁, Set.indicator_of_mem hmem₂]
        · have hn₁ : T ∉ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ |
              |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := herr
          have hn₂ : T ∉ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ |
              (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + R + ε⁻¹ + 1) ^ d ∧
                |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := fun h ↦ herr h.2
          rw [Set.indicator_of_notMem hn₁, Set.indicator_of_notMem hn₂]
      · have hzero : M T = 0 := by simpa [PMF.mem_support_iff] using hT
        simp [Set.indicator, hzero]
    have h34 : (3 / 4 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
    exact h34.trans (h1 ▸ hle)
  · exact hpos m R ε hm hR hε hε1

/-! ### 2. Coordinate-Free Transfer and Median-of-$(2r+1)$ Confidence Amplification -/

section Corollaries

universe u

private def mapInputDTree {I I' A O : Type*} (f : I → I') :
    QueryComplexity.DTree I A O → QueryComplexity.DTree I' A O
  | .leaf o => .leaf o
  | .node i k => .node (f i) fun a ↦ mapInputDTree f (k a)

private theorem eval_mapInputDTree {I I' A O : Type*} (f : I → I')
    (T : QueryComplexity.DTree I A O) (h : I' → A) :
    (mapInputDTree f T).eval h = T.eval (h ∘ f) := by
  induction T with
  | leaf o => rfl
  | node i k ih => exact ih (h (f i))

private theorem cost_mapInputDTree {I I' A O : Type*} (f : I → I')
    (T : QueryComplexity.DTree I A O) (h : I' → A) :
    (mapInputDTree f T).cost h = T.cost (h ∘ f) := by
  induction T with
  | leaf o => rfl
  | node i k ih =>
    simp only [mapInputDTree, QueryComplexity.DTree.cost_node, Function.comp_apply, ih]

private def truncateDTree {I A : Type*} :
    ℕ → QueryComplexity.DTree I A ℝ → QueryComplexity.DTree I A ℝ
  | _, .leaf o => .leaf o
  | 0, .node _ _ => .leaf 0
  | k + 1, .node i next => .node i fun a ↦ truncateDTree k (next a)

private theorem cost_truncateDTree_le {I A : Type*} :
    ∀ (k : ℕ) (T : QueryComplexity.DTree I A ℝ) (h : I → A),
      (truncateDTree k T).cost h ≤ k
  | k, .leaf _, _ => by cases k <;> exact Nat.zero_le _
  | 0, .node _ _, _ => le_rfl
  | k + 1, .node i next, h => by
    simp only [truncateDTree, QueryComplexity.DTree.cost_node]
    have ih := cost_truncateDTree_le k (next (h i)) h
    omega

private theorem eval_truncateDTree_eq_of_cost_le {I A : Type*} :
    ∀ (k : ℕ) (T : QueryComplexity.DTree I A ℝ) (g : I → A),
      T.cost g ≤ k → (truncateDTree k T).eval g = T.eval g
  | k, .leaf _, _, _ => by cases k <;> rfl
  | 0, .node _ _, _, hcost => by
    simp only [QueryComplexity.DTree.cost_node] at hcost
    omega
  | k + 1, .node i next, g, hcost => by
    simp only [QueryComplexity.DTree.cost_node] at hcost
    simp only [truncateDTree, QueryComplexity.DTree.eval_node]
    exact eval_truncateDTree_eq_of_cost_le k (next (g i)) g (by omega)

/-- Coordinate-free randomized log-concave integration on any finite-dimensional Borel real inner
product space $E$: there exist universal constants $C > 0$ and $d \in \mathbb{N}$ such that for
every finite-dimensional Borel real inner product space $E$, Gaussian-envelope bound $R \ge 0$, and
relative tolerance $0 < \varepsilon \le 1$, there exists a randomized adaptive evaluation-oracle
algorithm on $E$ making at most $C (\dim_{\mathbb{R}} E + R + \varepsilon^{-1} + 1)^d$ queries and
approximating $\int_E g$ within relative error $\varepsilon$ with probability at least $3/4$ for
every `IsGaussianSandwichedLogConcave R g`. -/
theorem exists_logConcave_integration :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (R ε : ℝ),
        0 ≤ R → 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree E ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : E → ℝ,
            (T.cost h : ℝ) ≤ C * ((Module.finrank ℝ E : ℝ) + R + ε⁻¹ + 1) ^ d) ∧
          ∀ g : E → ℝ,
            IsGaussianSandwichedLogConcave R g →
            (3 / 4 : ℝ≥0∞) ≤
              M.toOuterMeasure
                {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
  obtain ⟨C, d, hLV⟩ := lovasz_vempala_logConcave_integration
  refine ⟨((C + 2 : ℕ) : ℝ), d, by positivity, ?_⟩
  intro E _ _ _ _ _ R ε hR hε hε1
  let m : ℕ := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  obtain ⟨M₀, hacc₀⟩ := hLV m R ε hR hε hε1
  let B_real : ℝ := ((C + 1 : ℕ) : ℝ) * ((m : ℝ) + R + ε⁻¹ + 1) ^ d
  let k : ℕ := Nat.ceil B_real
  refine ⟨M₀.map (fun T ↦ mapInputDTree e (truncateDTree k T)), ?_, ?_⟩
  · intro T' hT' h
    rcases (PMF.mem_support_map_iff _ _ _).mp hT' with ⟨T, _, rfl⟩
    rw [cost_mapInputDTree]
    have hk_cost : ((truncateDTree k T).cost (h ∘ e) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast cost_truncateDTree_le k T (h ∘ e)
    have hbase_ge_one : 1 ≤ (m : ℝ) + R + ε⁻¹ + 1 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hε_inv : (0 : ℝ) ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      linarith only [hm0, hR, hε_inv]
    have hpow_ge_one : 1 ≤ ((m : ℝ) + R + ε⁻¹ + 1) ^ d :=
      one_le_pow₀ hbase_ge_one
    have hB_nonneg : 0 ≤ B_real := by
      dsimp only [B_real]
      have : 0 ≤ (m : ℝ) + R + ε⁻¹ + 1 := by linarith only [hbase_ge_one]
      positivity
    have hk_le : (k : ℝ) ≤ B_real + 1 :=
      (Nat.ceil_lt_add_one hB_nonneg).le
    have hC_cast : ((C + 2 : ℕ) : ℝ) = ((C + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    calc ((truncateDTree k T).cost (h ∘ e) : ℝ)
        ≤ (k : ℝ) := hk_cost
      _ ≤ B_real + 1 := hk_le
      _ ≤ B_real + ((m : ℝ) + R + ε⁻¹ + 1) ^ d := by linarith only [hpow_ge_one]
      _ = ((C + 2 : ℕ) : ℝ) * ((m : ℝ) + R + ε⁻¹ + 1) ^ d := by
          dsimp only [B_real]; rw [hC_cast]; ring
  · intro g hg
    have hg_comp : IsGaussianSandwichedLogConcave R (g ∘ e) :=
      hg.comp_linearIsometryEquiv e
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hint_eq : (∫ x, g (e x)) = ∫ t, g t :=
      hmp.integral_comp hemb g
    rw [PMF.toOuterMeasure_map_apply]
    refine (hacc₀ (g ∘ e) hg_comp).trans (M₀.toOuterMeasure.mono fun T hT ↦ ?_)
    rcases hT with ⟨hT_cost, hT_err⟩
    have hcost_nat : T.cost (g ∘ e) ≤ k :=
      Nat.cast_le.mp (hT_cost.trans (Nat.le_ceil B_real))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_mapInputDTree,
      eval_truncateDTree_eq_of_cost_le k T (g ∘ e) hcost_nat]
    simpa [Function.comp_def, hint_eq] using hT_err

private def mapOutputDTree {I A O₁ O₂ : Type*} (f : O₁ → O₂) :
    QueryComplexity.DTree I A O₁ → QueryComplexity.DTree I A O₂
  | .leaf o => .leaf (f o)
  | .node i k => .node i fun a ↦ mapOutputDTree f (k a)

private theorem eval_mapOutputDTree {I A O₁ O₂ : Type*} (f : O₁ → O₂)
    (T : QueryComplexity.DTree I A O₁) (h : I → A) :
    (mapOutputDTree f T).eval h = f (T.eval h) := by
  induction T with
  | leaf o => rfl
  | node i k ih => exact ih (h i)

private theorem cost_mapOutputDTree {I A O₁ O₂ : Type*} (f : O₁ → O₂)
    (T : QueryComplexity.DTree I A O₁) (h : I → A) :
    (mapOutputDTree f T).cost h = T.cost h := by
  induction T with
  | leaf o => rfl
  | node i k ih =>
    simp only [mapOutputDTree, QueryComplexity.DTree.cost_node, ih]

private def seqDTree {I A O₁ O₂ O₃ : Type*} (comb : O₁ → O₂ → O₃) :
    QueryComplexity.DTree I A O₁ → QueryComplexity.DTree I A O₂ →
      QueryComplexity.DTree I A O₃
  | .leaf o₁, T₂ => mapOutputDTree (comb o₁) T₂
  | .node i k, T₂ => .node i fun a ↦ seqDTree comb (k a) T₂

private theorem eval_seqDTree {I A O₁ O₂ O₃ : Type*} (comb : O₁ → O₂ → O₃)
    (T₁ : QueryComplexity.DTree I A O₁) (T₂ : QueryComplexity.DTree I A O₂) (h : I → A) :
    (seqDTree comb T₁ T₂).eval h = comb (T₁.eval h) (T₂.eval h) := by
  induction T₁ with
  | leaf o₁ => exact eval_mapOutputDTree (comb o₁) T₂ h
  | node i k ih => exact ih (h i)

private theorem cost_seqDTree {I A O₁ O₂ O₃ : Type*} (comb : O₁ → O₂ → O₃)
    (T₁ : QueryComplexity.DTree I A O₁) (T₂ : QueryComplexity.DTree I A O₂) (h : I → A) :
    (seqDTree comb T₁ T₂).cost h = T₁.cost h + T₂.cost h := by
  induction T₁ with
  | leaf o₁ =>
    simp [seqDTree, cost_mapOutputDTree]
  | node i k ih =>
    simp only [seqDTree, QueryComplexity.DTree.cost_node, ih]
    omega

private def seqDTreeList {I A O : Type*} :
    List (QueryComplexity.DTree I A O) → QueryComplexity.DTree I A (List O)
  | [] => .leaf []
  | T :: Ts => seqDTree List.cons T (seqDTreeList Ts)

private theorem eval_seqDTreeList {I A O : Type*} (Ts : List (QueryComplexity.DTree I A O))
    (h : I → A) :
    (seqDTreeList Ts).eval h = Ts.map (fun T ↦ T.eval h) := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp [seqDTreeList, eval_seqDTree, ih]

private theorem cost_seqDTreeList {I A O : Type*} (Ts : List (QueryComplexity.DTree I A O))
    (h : I → A) :
    (seqDTreeList Ts).cost h = (Ts.map (fun T ↦ T.cost h)).sum := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp [seqDTreeList, cost_seqDTree, ih]

private def pmfReplicate {α : Type*} : ℕ → PMF α → PMF (List α)
  | 0, _ => PMF.pure []
  | n + 1, M => M.bind fun x ↦ (pmfReplicate n M).bind fun xs ↦ PMF.pure (x :: xs)

private theorem mem_support_pmfReplicate {α : Type*} {n : ℕ} {M : PMF α} {xs : List α}
    (hxs : xs ∈ (pmfReplicate n M).support) :
    xs.length = n ∧ ∀ x ∈ xs, x ∈ M.support := by
  induction n generalizing xs with
  | zero =>
    rw [pmfReplicate, PMF.mem_support_pure_iff] at hxs
    subst hxs
    simp
  | succ n ih =>
    rw [pmfReplicate, PMF.mem_support_bind_iff] at hxs
    rcases hxs with ⟨x, hx, hxs'⟩
    rw [PMF.mem_support_bind_iff] at hxs'
    rcases hxs' with ⟨ys, hys, hpure⟩
    rw [PMF.mem_support_pure_iff] at hpure
    subst hpure
    obtain ⟨hlen, hall⟩ := ih hys
    refine ⟨by simp [hlen], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hx
    · exact hall z hmem

private def pmfExpect {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

private theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    pmfExpect (PMF.pure a) f = f a := by
  unfold pmfExpect
  rw [tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro b hb
    simp [PMF.pure_apply, hb]

private theorem pmfExpect_bind {α β : Type*} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    pmfExpect (p.bind g) f = ∑' a, p a * pmfExpect (g a) f := by
  unfold pmfExpect
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private noncomputable def listTilt {α : Type*} (A : Set α) : List α → ℝ≥0∞
  | [] => 1
  | x :: xs => by
    classical
    exact (if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) * listTilt A xs

private noncomputable def goodCount {α : Type*} (A : Set α) : List α → ℕ
  | [] => 0
  | x :: xs => by
    classical
    exact (if x ∈ A then 1 else 0) + goodCount A xs

private theorem two_pow_length_le_mul_listTilt {α : Type*} (A : Set α) (xs : List α) :
    (2 : ℝ≥0∞) ^ xs.length ≤ (2 : ℝ≥0∞) ^ (2 * goodCount A xs) * listTilt A xs := by
  classical
  induction xs with
  | nil => simp [listTilt, goodCount]
  | cons x xs ih =>
    simp only [List.length_cons, listTilt, goodCount]
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      have hpow :
          (2 : ℝ≥0∞) ^ (2 * (1 + goodCount A xs)) * (1 / 2 : ℝ≥0∞) =
            2 * (2 : ℝ≥0∞) ^ (2 * goodCount A xs) := by
        have h2 : 2 * (1 + goodCount A xs) = 2 * goodCount A xs + 1 + 1 := by omega
        rw [h2, pow_succ, pow_succ, mul_assoc, mul_assoc]
        have h2half : (2 : ℝ≥0∞) * (2 * (1 / 2 : ℝ≥0∞)) = 2 := by
          rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat 2,
            ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_mul, ← ENNReal.coe_mul]
          congr 1
          norm_num
        rw [h2half, mul_comm _ 2]
      calc (2 : ℝ≥0∞) ^ (xs.length + 1)
          = 2 * (2 : ℝ≥0∞) ^ xs.length := by rw [pow_succ, mul_comm]
        _ ≤ 2 * ((2 : ℝ≥0∞) ^ (2 * goodCount A xs) * listTilt A xs) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = (2 : ℝ≥0∞) ^ (2 * (1 + goodCount A xs)) * ((1 / 2 : ℝ≥0∞) * listTilt A xs) := by
          rw [← mul_assoc, ← hpow, mul_assoc]
    · simp only [hx, ↓reduceIte, zero_add]
      calc (2 : ℝ≥0∞) ^ (xs.length + 1)
          = 2 * (2 : ℝ≥0∞) ^ xs.length := by rw [pow_succ, mul_comm]
        _ ≤ 2 * ((2 : ℝ≥0∞) ^ (2 * goodCount A xs) * listTilt A xs) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = (2 : ℝ≥0∞) ^ (2 * goodCount A xs) * (2 * listTilt A xs) := by ring

private theorem toOuterMeasure_add_compl {α : Type*} (M : PMF α) (A : Set α) :
    M.toOuterMeasure A + M.toOuterMeasure Aᶜ = 1 := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hpt : ∀ x, A.indicator M x + Aᶜ.indicator M x = M x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  simp_rw [hpt]
  exact M.tsum_coe

private theorem pmfExpect_pmfReplicate_listTilt_le {α : Type*} (M : PMF α) {A : Set α}
    (hA : (3 / 4 : ℝ≥0∞) ≤ M.toOuterMeasure A) (n : ℕ) :
    pmfExpect (pmfReplicate n M) (listTilt A) ≤ (7 / 8 : ℝ≥0∞) ^ n := by
  classical
  have hcompl_le : M.toOuterMeasure Aᶜ ≤ 1 / 4 := by
    have hsum := toOuterMeasure_add_compl M A
    have hone : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
      rw [← ENNReal.coe_ofNat 3, ← ENNReal.coe_ofNat 4, ← ENNReal.coe_one,
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num),
        ← ENNReal.coe_add]
      congr 1
      norm_num
    have h1 : (3 / 4 : ℝ≥0∞) + M.toOuterMeasure Aᶜ ≤ 3 / 4 + 1 / 4 := by
      calc (3 / 4 : ℝ≥0∞) + M.toOuterMeasure Aᶜ
          ≤ M.toOuterMeasure A + M.toOuterMeasure Aᶜ := add_le_add_left hA _
        _ = 1 := hsum
        _ = 3 / 4 + 1 / 4 := hone.symm
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp h1
  have hstep1 :
      (∑' x, M x * (if x ∈ A then (1 / 2 : ℝ≥0∞) else 2)) ≤ 7 / 8 := by
    have hpt : ∀ x, M x * (if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) =
        (1 / 2 : ℝ≥0∞) * A.indicator M x + 2 * Aᶜ.indicator M x := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx, mul_comm]
    simp_rw [hpt]
    rw [tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply]
    have h2 : (2 : ℝ≥0∞) = 1 / 2 + 3 / 2 := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 3,
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num),
        ← ENNReal.coe_add]
      congr 1
      norm_num
    have hsplit : (1 / 2 : ℝ≥0∞) * M.toOuterMeasure A + 2 * M.toOuterMeasure Aᶜ =
        (1 / 2 : ℝ≥0∞) * (M.toOuterMeasure A + M.toOuterMeasure Aᶜ) +
          (3 / 2 : ℝ≥0∞) * M.toOuterMeasure Aᶜ := by
      calc (1 / 2 : ℝ≥0∞) * M.toOuterMeasure A + 2 * M.toOuterMeasure Aᶜ
          = (1 / 2 : ℝ≥0∞) * M.toOuterMeasure A +
              ((1 / 2 : ℝ≥0∞) + 3 / 2) * M.toOuterMeasure Aᶜ := by rw [← h2]
        _ = (1 / 2 : ℝ≥0∞) * (M.toOuterMeasure A + M.toOuterMeasure Aᶜ) +
              (3 / 2 : ℝ≥0∞) * M.toOuterMeasure Aᶜ := by ring
    rw [hsplit, toOuterMeasure_add_compl, mul_one]
    have h78 : (1 / 2 : ℝ≥0∞) + (3 / 2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 7 / 8 := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 3,
        ← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 7, ← ENNReal.coe_ofNat 8,
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num),
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num),
        ← ENNReal.coe_mul, ← ENNReal.coe_add]
      congr 1
      norm_num
    calc (1 / 2 : ℝ≥0∞) + (3 / 2 : ℝ≥0∞) * M.toOuterMeasure Aᶜ
        ≤ 1 / 2 + (3 / 2 : ℝ≥0∞) * (1 / 4) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hcompl_le zero_le) _
      _ = 7 / 8 := h78
  induction n with
  | zero =>
    simp [pmfReplicate, pmfExpect_pure, listTilt]
  | succ n ih =>
    rw [pmfReplicate, pmfExpect_bind]
    simp_rw [pmfExpect_bind, pmfExpect_pure, listTilt]
    have hpull : ∀ x,
        (∑' xs, pmfReplicate n M xs * ((if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) * listTilt A xs)) =
          (if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) * pmfExpect (pmfReplicate n M) (listTilt A) := by
      intro x
      unfold pmfExpect
      have hcomm : (fun xs ↦ pmfReplicate n M xs *
          ((if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) * listTilt A xs)) =
          fun xs ↦ (if x ∈ A then (1 / 2 : ℝ≥0∞) else 2) *
            (pmfReplicate n M xs * listTilt A xs) := by
        ext xs; ring
      rw [hcomm, ENNReal.tsum_mul_left]
    simp_rw [hpull, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, pow_succ']
    exact mul_le_mul' hstep1 ih

private def listMedian (r : ℕ) (xs : List ℝ) : ℝ :=
  (xs.mergeSort (· ≤ ·)).getD r 0

private theorem countP_perm {α : Type*} (p : α → Bool) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    l₁.countP p = l₂.countP p :=
  h.countP_eq p

private theorem listMedian_mem_Icc {r : ℕ} {xs : List ℝ} (hlen : xs.length = 2 * r + 1)
    {lo hi : ℝ} (hgood : r + 1 ≤ goodCount (Set.Icc lo hi) xs) :
    listMedian r xs ∈ Set.Icc lo hi := by
  classical
  let ys : List ℝ := xs.mergeSort (· ≤ ·)
  have hperm : ys.Perm xs := List.mergeSort_perm xs (· ≤ ·)
  have hylen : ys.length = 2 * r + 1 := hperm.length_eq.trans hlen
  have hsorted : ys.Pairwise (· ≤ ·) := by
    simpa [ys] using List.pairwise_mergeSort' (r := (· ≤ ·)) xs
  have hr_lt : r < ys.length := by omega
  have hmed_eq : listMedian r xs = ys[r] := by
    rw [listMedian, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt]
    rfl
  rw [hmed_eq]
  have hgc_eq : ∀ l : List ℝ,
      goodCount (Set.Icc lo hi) l = l.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) := by
    intro l
    induction l with
    | nil => simp [goodCount]
    | cons z zs ih =>
      simp only [goodCount, List.countP_cons, ih]
      by_cases hz : z ∈ Set.Icc lo hi <;> simp [hz, Nat.add_comm]
  have hys_good : r + 1 ≤ ys.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) := by
    rw [← countP_perm _ hperm.symm, ← hgc_eq]
    exact hgood
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let ysLeft := ys.take (r + 1)
    let ysRight := ys.drop (r + 1)
    have hsplit : ys = ysLeft ++ ysRight := (List.take_append_drop (r + 1) ys).symm
    have hleft_zero : ysLeft.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) = 0 := by
      rw [List.countP_eq_zero]
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨i, hi_lt, rfl⟩
      have hi_le_r : i ≤ r := by
        simp only [ysLeft, List.length_take] at hi_lt
        omega
      have hget_eq : ysLeft[i] = ys[i]'(by omega) := List.getElem_take
      rw [hget_eq]
      have hle_med : ys[i]'(by omega) ≤ ys[r] := by
        rcases eq_or_lt_of_le hi_le_r with rfl | hlt_i
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsorted i r (by omega) hr_lt hlt_i
      simp only [decide_eq_true_eq, Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (hle_med.trans_lt hlt)
    have hright_len : ysRight.length = r := by
      simp only [ysRight, List.length_drop, hylen]
      omega
    have htot : ys.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) ≤ r := by
      rw [hsplit, List.countP_append, hleft_zero, zero_add]
      exact (List.countP_le_length).trans_eq hright_len
    omega
  · by_contra hgt
    push Not at hgt
    let ysLeft := ys.take r
    let ysRight := ys.drop r
    have hsplit : ys = ysLeft ++ ysRight := (List.take_append_drop r ys).symm
    have hright_zero : ysRight.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) = 0 := by
      rw [List.countP_eq_zero]
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨i, hi_lt, rfl⟩
      have hget_eq : ysRight[i] = ys[r + i]'(by simp [ysRight, hylen] at hi_lt; omega) :=
        List.getElem_drop
      rw [hget_eq]
      have hge_med : ys[r] ≤ ys[r + i]'(by simp [ysRight, hylen] at hi_lt; omega) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · simp
        · exact List.pairwise_iff_getElem.mp hsorted r (r + i) hr_lt
            (by simp [ysRight, hylen] at hi_lt; omega) (by omega)
      simp only [decide_eq_true_eq, Set.mem_Icc, not_and_or, not_le]
      exact Or.inr (hgt.trans_le hge_med)
    have hleft_len : ysLeft.length = r := by
      simp only [ysLeft, List.length_take, hylen]
      omega
    have htot : ys.countP (fun z ↦ decide (z ∈ Set.Icc lo hi)) ≤ r := by
      rw [hsplit, List.countP_append, hright_zero, add_zero]
      exact (List.countP_le_length).trans_eq hleft_len
    omega

/-- **Confidence-amplified randomized log-concave integration**: via median-of-$(2r+1)$ boosting of
independent runs of the Lovász–Vempala integration algorithm, there exist universal constants
$C > 0$ and $d \in \mathbb{N}$ such that for every finite-dimensional Borel real inner product
space $E$, Gaussian-envelope bound $R \ge 0$, relative tolerance $0 < \varepsilon \le 1$, and
failure probability $0 < \delta \le 1$, there exists a randomized adaptive evaluation-oracle
algorithm on $E$ making at most
$C (\dim_{\mathbb{R}} E + R + \varepsilon^{-1} + 1)^d (\ln \delta^{-1} + 1)$ queries and
approximating $\int_E g$ within relative error $\varepsilon$ with probability at least $1 - \delta$
(and failure probability at most $\delta$) for every `IsGaussianSandwichedLogConcave R g`. -/
theorem exists_amplified_logConcave_integration :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (R ε δ : ℝ),
        0 ≤ R → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree E ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : E → ℝ,
            (T.cost h : ℝ) ≤
              C * ((Module.finrank ℝ E : ℝ) + R + ε⁻¹ + 1) ^ d * (Real.log δ⁻¹ + 1)) ∧
          ∀ g : E → ℝ,
            IsGaussianSandwichedLogConcave R g →
            ENNReal.ofReal (1 - δ) ≤
              M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} ∧
            M.toOuterMeasure {T | ε * ∫ t, g t < |T.eval g - ∫ t, g t|} ≤
              ENNReal.ofReal δ := by
  obtain ⟨C₀, d, hC₀, hbase⟩ := exists_logConcave_integration.{u}
  refine ⟨8 * C₀, d, by positivity, ?_⟩
  intro E _ _ _ _ _ R ε δ hR hε hε1 hδ hδ1
  obtain ⟨M₀, hcost₀, hacc₀⟩ := hbase (E := E) R ε hR hε hε1
  have hδ_inv_ge : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ1
  have hlog_nn : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg hδ_inv_ge
  let r : ℕ := Nat.ceil (4 * Real.log δ⁻¹) + 1
  let combine : List (QueryComplexity.DTree E ℝ ℝ) → QueryComplexity.DTree E ℝ ℝ :=
    fun Ts ↦ mapOutputDTree (listMedian r) (seqDTreeList Ts)
  let M : PMF (QueryComplexity.DTree E ℝ ℝ) := (pmfReplicate (2 * r + 1) M₀).map combine
  refine ⟨M, ?_, ?_⟩
  · intro T' hT' h
    rcases (PMF.mem_support_map_iff _ _ _).mp hT' with ⟨Ts, hTs, rfl⟩
    obtain ⟨hlen, hall⟩ := mem_support_pmfReplicate hTs
    simp only [combine, cost_mapOutputDTree, cost_seqDTreeList]
    let Q : ℝ := C₀ * ((Module.finrank ℝ E : ℝ) + R + ε⁻¹ + 1) ^ d
    have hsum_le :
        ∀ l : List (QueryComplexity.DTree E ℝ ℝ),
          (∀ S ∈ l, S ∈ M₀.support) →
          (((l.map fun S ↦ S.cost h).sum : ℕ) : ℝ) ≤ (l.length : ℝ) * Q := by
      intro l hl
      induction l with
      | nil => simp
      | cons S Ss ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hS : (S.cost h : ℝ) ≤ Q := hcost₀ S (hl S (List.mem_cons_self ..)) h
        have hSs := ih fun U hU ↦ hl U (List.mem_cons_of_mem _ hU)
        linarith
    have h1 := hsum_le Ts hall
    rw [hlen] at h1
    have hceil_lt : (Nat.ceil (4 * Real.log δ⁻¹) : ℝ) < 4 * Real.log δ⁻¹ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hr_le : ((2 * r + 1 : ℕ) : ℝ) ≤ 8 * (Real.log δ⁻¹ + 1) := by
      dsimp only [r]
      push_cast
      linarith
    have hQ_nn : 0 ≤ Q := by
      dsimp only [Q]
      have : 0 ≤ (Module.finrank ℝ E : ℝ) + R + ε⁻¹ + 1 := by
        have := inv_pos.mpr hε
        positivity
      positivity
    calc (((Ts.map fun S ↦ S.cost h).sum : ℕ) : ℝ)
        ≤ ((2 * r + 1 : ℕ) : ℝ) * Q := h1
      _ ≤ (8 * (Real.log δ⁻¹ + 1)) * Q := mul_le_mul_of_nonneg_right hr_le hQ_nn
      _ = 8 * C₀ * ((Module.finrank ℝ E : ℝ) + R + ε⁻¹ + 1) ^ d * (Real.log δ⁻¹ + 1) := by
        dsimp only [Q]; ring
  · intro g hg
    classical
    let I : ℝ := ∫ t, g t
    let lo : ℝ := I - ε * I
    let hi : ℝ := I + ε * I
    let A₀ : Set (QueryComplexity.DTree E ℝ ℝ) := {T | |T.eval g - I| ≤ ε * I}
    have hA₀ : (3 / 4 : ℝ≥0∞) ≤ M₀.toOuterMeasure A₀ := hacc₀ g hg
    let GoodT : Set (QueryComplexity.DTree E ℝ ℝ) := {T | |T.eval g - I| ≤ ε * I}
    let BadT : Set (QueryComplexity.DTree E ℝ ℝ) := {T | ε * I < |T.eval g - I|}
    have hBad_eq_compl : BadT = GoodTᶜ := by
      ext T
      simp [GoodT, BadT]
    have hfail_le :
        M.toOuterMeasure BadT ≤ (7 / 8 : ℝ≥0∞) ^ (2 * r + 1) := by
      rw [PMF.toOuterMeasure_map_apply]
      have hsub :
          (combine ⁻¹' BadT) ∩ (pmfReplicate (2 * r + 1) M₀).support ⊆
            {Ts | Ts.length = 2 * r + 1 ∧ goodCount A₀ Ts ≤ r} := by
        intro Ts ⟨hbad, hsupp⟩
        obtain ⟨hlen, hsupp_mem⟩ := mem_support_pmfReplicate hsupp
        refine ⟨hlen, ?_⟩
        by_contra hgt
        have hge : r + 1 ≤ goodCount A₀ Ts := by omega
        have hgc_map : ∀ l : List (QueryComplexity.DTree E ℝ ℝ),
            goodCount (Set.Icc lo hi) (l.map fun S ↦ S.eval g) = goodCount A₀ l := by
          intro l
          induction l with
          | nil => rfl
          | cons S Ss ih =>
            simp only [List.map_cons, goodCount, ih]
            have hmem_iff : S.eval g ∈ Set.Icc lo hi ↔ S ∈ A₀ := by
              simp only [Set.mem_Icc, A₀, Set.mem_ofPred_eq, lo, hi, abs_le]
              constructor <;> intro h <;> constructor <;> linarith
            by_cases hS : S ∈ A₀
            · simp only [hS, hmem_iff.mpr hS, ↓reduceIte]
            · simp only [hS, mt hmem_iff.mp hS, ↓reduceIte]
        have hmed_in :
            listMedian r (Ts.map fun S ↦ S.eval g) ∈ Set.Icc lo hi := by
          refine listMedian_mem_Icc (by simp [hlen]) ?_
          rw [hgc_map Ts]
          exact hge
        simp only [Set.mem_preimage, BadT, Set.mem_ofPred_eq, combine, eval_mapOutputDTree,
          eval_seqDTreeList] at hbad
        simp only [Set.mem_Icc, lo, hi] at hmed_in
        have habs_le : |listMedian r (Ts.map fun S ↦ S.eval g) - I| ≤ ε * I :=
          abs_le.mpr ⟨by linarith [hmed_in.1], by linarith [hmed_in.2]⟩
        linarith
      have hmono := PMF.toOuterMeasure_mono _ hsub
      refine hmono.trans ?_
      rw [PMF.toOuterMeasure_apply]
      have hpt_markov : ∀ Ts,
          {Ts : List (QueryComplexity.DTree E ℝ ℝ) |
              Ts.length = 2 * r + 1 ∧ goodCount A₀ Ts ≤ r}.indicator
            (pmfReplicate (2 * r + 1) M₀) Ts ≤
            pmfReplicate (2 * r + 1) M₀ Ts * listTilt A₀ Ts := by
        intro Ts
        by_cases hTs : Ts.length = 2 * r + 1 ∧ goodCount A₀ Ts ≤ r
        · rw [Set.indicator_of_mem hTs]
          have hpow := two_pow_length_le_mul_listTilt A₀ Ts
          rw [hTs.1] at hpow
          have hle_pow :
              (2 : ℝ≥0∞) ^ (2 * goodCount A₀ Ts) ≤ (2 : ℝ≥0∞) ^ (2 * r) :=
            pow_le_pow_right (by norm_num) (by omega)
          have h1 :
              (2 : ℝ≥0∞) ^ (2 * r) * 2 ≤ (2 : ℝ≥0∞) ^ (2 * r) * listTilt A₀ Ts := by
            calc (2 : ℝ≥0∞) ^ (2 * r) * 2
                = (2 : ℝ≥0∞) ^ (2 * r + 1) := (pow_succ 2 (2 * r)).symm
              _ ≤ (2 : ℝ≥0∞) ^ (2 * goodCount A₀ Ts) * listTilt A₀ Ts := hpow
              _ ≤ (2 : ℝ≥0∞) ^ (2 * r) * listTilt A₀ Ts :=
                mul_le_mul_of_nonneg_right hle_pow zero_le
          have hpow_ne_zero : (2 : ℝ≥0∞) ^ (2 * r) ≠ 0 :=
            pow_ne_zero _ (by norm_num)
          have hpow_ne_top : (2 : ℝ≥0∞) ^ (2 * r) ≠ ⊤ :=
            ENNReal.pow_ne_top (by norm_num)
          have h2_le : (2 : ℝ≥0∞) ≤ listTilt A₀ Ts :=
            (ENNReal.mul_le_mul_iff_right hpow_ne_zero hpow_ne_top).mp h1
          have h1_le : (1 : ℝ≥0∞) ≤ listTilt A₀ Ts :=
            (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2_le
          simpa using mul_le_mul_of_nonneg_left h1_le zero_le
        · rw [Set.indicator_of_notMem hTs]
          exact zero_le
      exact (tsum_le_tsum hpt_markov).trans (pmfExpect_pmfReplicate_listTilt_le M₀ hA₀ _)
    have hpow_le_δ : (7 / 8 : ℝ≥0∞) ^ (2 * r + 1) ≤ ENNReal.ofReal δ := by
      have h78 : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      rw [h78, ← ENNReal.ofReal_pow (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase_exp : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
        linarith [Real.add_one_le_exp (-1 / 8)]
      have hpow_exp : ((7 / 8 : ℝ) ^ (2 * r + 1)) ≤ Real.exp (-((2 * r + 1 : ℕ) : ℝ) / 8) := by
        calc (7 / 8 : ℝ) ^ (2 * r + 1)
            ≤ (Real.exp (-1 / 8)) ^ (2 * r + 1) :=
              pow_le_pow_left₀ (by norm_num) hbase_exp _
          _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (-1 / 8)) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp (-((2 * r + 1 : ℕ) : ℝ) / 8) := by ring_nf
      have hr_ge : 4 * Real.log δ⁻¹ ≤ (r : ℝ) := by
        dsimp only [r]
        calc 4 * Real.log δ⁻¹
            ≤ (Nat.ceil (4 * Real.log δ⁻¹) : ℝ) := Nat.le_ceil _
          _ ≤ (Nat.ceil (4 * Real.log δ⁻¹) : ℝ) + 1 := by linarith
          _ = ((Nat.ceil (4 * Real.log δ⁻¹) + 1 : ℕ) : ℝ) := by push_cast; ring
      have hexp_le : -((2 * r + 1 : ℕ) : ℝ) / 8 ≤ Real.log δ := by
        rw [Real.log_inv] at hr_ge
        push_cast
        linarith
      calc (7 / 8 : ℝ) ^ (2 * r + 1)
          ≤ Real.exp (-((2 * r + 1 : ℕ) : ℝ) / 8) := hpow_exp
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
        _ = δ := Real.exp_log hδ
    have hBad_δ : M.toOuterMeasure BadT ≤ ENNReal.ofReal δ := hfail_le.trans hpow_le_δ
    refine ⟨?_, hBad_δ⟩
    have hsum_one : M.toOuterMeasure GoodT + M.toOuterMeasure BadT = 1 := by
      rw [hBad_eq_compl]
      exact toOuterMeasure_add_compl M GoodT
    have hofReal_sum : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ.le, sub_add_cancel, ENNReal.ofReal_one]
    have hineq :
        ENNReal.ofReal (1 - δ) + M.toOuterMeasure BadT ≤
          M.toOuterMeasure GoodT + M.toOuterMeasure BadT := by
      calc ENNReal.ofReal (1 - δ) + M.toOuterMeasure BadT
          ≤ ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := add_le_add_right hBad_δ _
        _ = 1 := hofReal_sum
        _ = M.toOuterMeasure GoodT + M.toOuterMeasure BadT := hsum_one.symm
    have hBad_ne_top : M.toOuterMeasure BadT ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBad_δ
    exact (ENNReal.add_le_add_iff_right hBad_ne_top).mp hineq

end Corollaries

end MeasureTheory

end
