module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Caro–Wei, Turán, and Alteration Independence Bounds

Probabilistic proofs of deterministic extremal independence and clique inequalities on finite
simple graphs (`SimpleGraph V`):

1. **Caro–Wei and Turán bounds** via `Equiv.Perm.uniformMeasure V`: reciprocal degree-sum bounds
   for `SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`, Cauchy–Schwarz average-degree
   corollaries, and the quadratic Turán edge bound for `SimpleGraph.CliqueFree (r + 1)` graphs.
2. **Alteration lower bound for $\alpha(G)$** via `setBer(Set.univ, p)`: the parametric
   $p |V| - p^2 |E(G)| \le \alpha(G)$ bound and its dense-graph optimization
   $\frac{|V|^2}{4 |E(G)|} \le \alpha(G)$.

## Main declarations
- `SimpleGraph.sum_inv_ncard_neighborSet_add_one_le_indepNum`,
  `SimpleGraph.sum_inv_degree_add_one_le_indepNum`,
  `SimpleGraph.sum_inv_card_sub_ncard_neighborSet_le_cliqueNum`,
  `SimpleGraph.sum_inv_card_sub_degree_le_cliqueNum`,
  `SimpleGraph.sq_card_div_two_mul_ncard_edgeSet_add_card_le_indepNum`,
  `SimpleGraph.sq_card_div_two_mul_card_edgeFinset_add_card_le_indepNum`,
  `SimpleGraph.sq_card_div_two_mul_ncard_edgeSet_compl_add_card_le_cliqueNum`,
  `SimpleGraph.sq_card_div_two_mul_card_edgeFinset_compl_add_card_le_cliqueNum`,
  `SimpleGraph.two_mul_ncard_edgeSet_le_pred_mul_sq_card_of_cliqueNum_le`,
  `SimpleGraph.two_mul_card_edgeFinset_le_pred_mul_sq_card_of_cliqueFree`
- `SimpleGraph.mul_card_sub_sq_mul_ncard_edgeSet_le_indepNum`,
  `SimpleGraph.mul_card_sub_sq_mul_card_edgeFinset_le_indepNum`,
  `SimpleGraph.sq_card_div_four_mul_ncard_edgeSet_le_indepNum`,
  `SimpleGraph.sq_card_div_four_mul_card_edgeFinset_le_indepNum`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace SimpleGraph

/-! ### 1. Caro–Wei Theorem and Turán Degree-Sequence Corollaries -/
section CaroWeiAndTuran

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  have h := Set.ncard_coe_finset G.edgeFinset; rwa [G.coe_edgeFinset] at h

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  have h := Set.ncard_coe_finset (G.neighborFinset v)
  rwa [G.coe_neighborFinset v, G.card_neighborFinset_eq_degree v] at h

private lemma ncard_neighborSet_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (Gᶜ.neighborSet v).ncard = Fintype.card V - 1 - (G.neighborSet v).ncard := by
  classical
  rw [Gᶜ.ncard_neighborSet_eq_degree v, G.ncard_neighborSet_eq_degree v, G.degree_compl v]

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical simpa only [G.ncard_neighborSet_eq_degree, G.ncard_edgeSet_eq_card_edgeFinset] using
    G.sum_degrees_eq_twice_card_edges

private lemma ncard_edgeSet_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [G.ncard_edgeSet_eq_card_edgeFinset, Gᶜ.ncard_edgeSet_eq_card_edgeFinset]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e with | _ u w =>
      exact (Gᶜ.mem_edgeSet.mp (Gᶜ.mem_edgeFinset.mp h2)).2
        (G.mem_edgeSet.mp (G.mem_edgeFinset.mp h1))
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp only [Finset.mem_union, mem_edgeFinset]
    induction e with | _ u w =>
      simp only [mem_edgeSet, top_adj, compl_adj]
      exact ⟨fun h ↦ h.elim G.ne_of_adj (·.1),
        fun hne ↦ if hadj : G.Adj u w then .inl hadj else .inr ⟨hne, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

private lemma uniformMeasure_real_locMin_eq {V : Type*} [Fintype V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (β : V ≃ Fin (Fintype.card V)) (s : Finset V) (v : V) (hvs : v ∉ s) :
    (Equiv.Perm.uniformMeasure V).real
        {σ : Equiv.Perm V | ∀ u ∈ s, β (σ v) < β (σ u)} = 1 / ((#s : ℝ) + 1) := by
  classical
  let S : Finset V := insert v s; have hS_card : #S = #s + 1 := Finset.card_insert_of_notMem hvs
  let liftPerm (τ : Equiv.Perm S) : Equiv.Perm V := Equiv.Perm.extendDomain τ (Equiv.refl S)
  let A : Set (Equiv.Perm V) := {σ : Equiv.Perm V | ∀ u ∈ s, β (σ v) < β (σ u)}
  have hA_meas : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite _)
  have hterm (τ : Equiv.Perm S) :
      (∫ σ, A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ)
        ∂Equiv.Perm.uniformMeasure V) = (Equiv.Perm.uniformMeasure V).real A := by
    rw [show (fun σ : Equiv.Perm V ↦ A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ)) =
        ((· * liftPerm τ) ⁻¹' A).indicator (1 : Equiv.Perm V → ℝ) from rfl,
      integral_indicator_one (hA_meas.preimage Measurable.of_discrete),
      ← congrArg (·.real A) (Equiv.Perm.map_mulRight_uniformMeasure (liftPerm τ)),
      measureReal_def, measureReal_def, Measure.map_apply Measurable.of_discrete hA_meas]
  have hsum_prob : ((Fintype.card (Equiv.Perm S) : ℝ)) * (Equiv.Perm.uniformMeasure V).real A =
      ∫ σ, (∑ τ : Equiv.Perm S, A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ))
        ∂Equiv.Perm.uniformMeasure V := by
    rw [integral_finsetSum Finset.univ
      (f := fun (τ : Equiv.Perm S) (σ : Equiv.Perm V) ↦
        A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ))
      (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinner (σ : Equiv.Perm V) :
      (∑ τ : Equiv.Perm S, A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ)) =
        ((#s).factorial : ℝ) := by
    let vS : S := ⟨v, Finset.mem_insert_self v s⟩; have _ : Nonempty S := ⟨vS⟩
    obtain ⟨w₀, hw₀_min⟩ := Finite.exists_min (fun w : S ↦ β (σ w.val))
    have hmem_iff (τ : Equiv.Perm S) : σ * liftPerm τ ∈ A ↔ τ vS = w₀ := by
      simp only [A, Set.mem_ofPred_eq, Equiv.Perm.mul_apply, liftPerm]
      have hv_app : (Equiv.Perm.extendDomain τ (Equiv.refl S)) v = (τ vS).val :=
        Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl S) vS.property
      rw [hv_app]; refine ⟨fun hlt ↦ ?_, fun hτv u hus ↦ ?_⟩
      · by_contra hne
        have hw₀_ne : τ.symm w₀ ≠ vS := fun heq ↦ hne (by simpa using congrArg τ heq.symm)
        have hlt_w₀ := hlt (τ.symm w₀).val
          ((Finset.mem_insert.mp (τ.symm w₀).property).resolve_left fun heq ↦
            hw₀_ne (Subtype.ext heq))
        have hu_app : (Equiv.Perm.extendDomain τ (Equiv.refl S)) (τ.symm w₀).val = w₀.val := by
          simpa using Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl S) (τ.symm w₀).property
        rw [hu_app] at hlt_w₀; exact not_lt_of_ge (hw₀_min (τ vS)) hlt_w₀
      · have huS : u ∈ S := Finset.mem_insert_of_mem hus
        have hu_app : (Equiv.Perm.extendDomain τ (Equiv.refl S)) u = (τ ⟨u, huS⟩).val :=
          Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl S) huS
        rw [hu_app, hτv]
        have hne_img : (τ ⟨u, huS⟩).val ≠ w₀.val := by
          rw [← hτv]
          exact Subtype.coe_ne_coe.mpr
            (τ.injective.ne fun heq ↦ hvs (Subtype.mk.inj heq ▸ hus))
        exact lt_of_le_of_ne (hw₀_min (τ ⟨u, huS⟩))
          (Ne.symm ((β.injective.comp σ.injective).ne hne_img))
    have hsum_eq :
        (∑ τ : Equiv.Perm S, A.indicator (1 : Equiv.Perm V → ℝ) (σ * liftPerm τ)) =
          (#(Finset.univ.filter (fun τ : Equiv.Perm S ↦ τ vS = w₀)) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        by_cases h : τ vS = w₀
        · rw [Set.indicator_of_mem ((hmem_iff τ).mpr h), ite_eq_left h]; simp
        · rw [Set.indicator_of_notMem (mt (hmem_iff τ).mp h), ite_eq_right h]; simp
    have hcard_fib := Equiv.Perm.card_filter_eqOn_finset ({vS} : Finset S) (fun _ : S ↦ w₀)
      (by simp : Set.InjOn (fun _ : S ↦ w₀) (({vS} : Finset S) : Set S))
    rw [hsum_eq,
      show (Finset.univ.filter (fun τ : Equiv.Perm S ↦ τ vS = w₀)) =
          Finset.univ.filter (fun τ : Equiv.Perm S ↦ ∀ x ∈ ({vS} : Finset S), τ x = w₀) by
        ext; simp,
      hcard_fib, Finset.card_singleton, Fintype.card_coe, hS_card, Nat.add_sub_cancel]
  simp_rw [hinner] at hsum_prob
  rw [integral_const, probReal_univ, one_smul, Fintype.card_perm, Fintype.card_coe, hS_card,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hsum_prob
  rw [eq_div_iff (by positivity : (0 : ℝ) < (#s : ℝ) + 1).ne']
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by linarith)

/-- **Caro–Wei theorem** (`ncard` form): for every simple graph $G$ on a finite vertex type $V$
(including empty $V$), $\sum_{v \in V} \frac{1}{|N_G(v)| + 1} \le \alpha(G)$. -/
theorem sum_inv_ncard_neighborSet_add_one_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (1 : ℝ) / (((G.neighborSet v).ncard : ℝ) + 1) ≤ (G.indepNum : ℝ) := by
  classical
  let β := Fintype.equivFin V; let _ : MeasurableSpace (Equiv.Perm V) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  let A (v : V) : Set (Equiv.Perm V) :=
    {σ : Equiv.Perm V | ∀ u ∈ G.neighborFinset v, β (σ v) < β (σ u)}
  let I (σ : Equiv.Perm V) : Finset V := Finset.univ.filter (fun v ↦ σ ∈ A v)
  have hI_le (σ : Equiv.Perm V) : (#(I σ) : ℝ) ≤ (G.indepNum : ℝ) := by
    have hindep : G.IsIndepSet (I σ : Set V) := fun u hu w hw _ hadj ↦
      lt_asymm ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2 w
          ((G.mem_neighborFinset u w).mpr hadj))
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2 u
          ((G.mem_neighborFinset w u).mpr hadj.symm))
    exact_mod_cast hindep.card_le_indepNum
  have hint_le : (∫ σ, (#(I σ) : ℝ) ∂Equiv.Perm.uniformMeasure V) ≤ (G.indepNum : ℝ) :=
    (integral_mono (Equiv.Perm.integrable_uniformMeasure _) (integrable_const _) hI_le).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hcard_eq (σ : Equiv.Perm V) :
      (#(I σ) : ℝ) = ∑ v : V, (A v).indicator (1 : Equiv.Perm V → ℝ) σ := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : σ ∈ A v <;> simp [Set.indicator, h]
  have hint_eq : (∫ σ, (#(I σ) : ℝ) ∂Equiv.Perm.uniformMeasure V) =
      ∑ v : V, (1 : ℝ) / (((G.neighborSet v).ncard : ℝ) + 1) := by
    simp_rw [hcard_eq]
    rw [integral_finsetSum Finset.univ
      (f := fun (v : V) (σ : Equiv.Perm V) ↦ (A v).indicator (1 : Equiv.Perm V → ℝ) σ)
      (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _)),
      uniformMeasure_real_locMin_eq β (G.neighborFinset v) v (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, ← G.ncard_neighborSet_eq_degree]
  linarith

/-- **Caro–Wei theorem** (`degree` form): for every finite simple graph $G$ with decidable
adjacency, $\sum_{v \in V} \frac{1}{d_G(v) + 1} \le \alpha(G)$. -/
theorem sum_inv_degree_add_one_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (G.indepNum : ℝ) := by
  simpa only [G.ncard_neighborSet_eq_degree] using G.sum_inv_ncard_neighborSet_add_one_le_indepNum

/-- **Dual Caro–Wei clique bound** (`ncard` form): for every finite simple graph $G$,
$\sum_{v \in V} \frac{1}{|V| - |N_G(v)|} \le \omega(G)$. -/
theorem sum_inv_card_sub_ncard_neighborSet_le_cliqueNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∑ v : V, (1 : ℝ) / ((Fintype.card V : ℝ) - ((G.neighborSet v).ncard : ℝ)) ≤
      (G.cliqueNum : ℝ) := by
  have h := Gᶜ.sum_inv_ncard_neighborSet_add_one_le_indepNum; rw [indepNum_compl] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦ ?_)) h
  have hsub : G.neighborSet v ⊆ {v}ᶜ := fun u hu heq ↦
    G.loopless.irrefl v ((Set.mem_singleton_iff.mp heq) ▸ hu)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton, Nat.card_eq_fintype_card] at hle
  have hv : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [G.ncard_neighborSet_compl v, ← Nat.cast_add_one,
    show Fintype.card V - 1 - (G.neighborSet v).ncard + 1 =
      Fintype.card V - (G.neighborSet v).ncard by omega, Nat.cast_sub (by omega)]

/-- **Dual Caro–Wei clique bound** (`degree` form): for every finite simple graph $G$ with
decidable adjacency, $\sum_{v \in V} \frac{1}{|V| - d_G(v)} \le \omega(G)$. -/
theorem sum_inv_card_sub_degree_le_cliqueNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (1 : ℝ) / ((Fintype.card V : ℝ) - (G.degree v : ℝ)) ≤ (G.cliqueNum : ℝ) := by
  simpa only [G.ncard_neighborSet_eq_degree] using G.sum_inv_card_sub_ncard_neighborSet_le_cliqueNum

/-- **Average-degree Cauchy–Schwarz independence bound** (`ncard` form): on any nonempty finite
vertex type $V$, $\frac{|V|^2}{2 |E(G)| + |V|} \le \alpha(G)$. -/
theorem sq_card_div_two_mul_ncard_edgeSet_add_card_le_indepNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ((Fintype.card V : ℝ) ^ 2) / (2 * (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ)) ≤
      (G.indepNum : ℝ) := by
  let a (v : V) : ℝ := Real.sqrt (((G.neighborSet v).ncard : ℝ) + 1)
  let b (v : V) : ℝ := 1 / Real.sqrt (((G.neighborSet v).ncard : ℝ) + 1)
  have hpos (v : V) : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) + 1 := by positivity
  have hab (v : V) : a v * b v = 1 := mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (hpos v))
  have ha2 (v : V) : a v ^ 2 = ((G.neighborSet v).ncard : ℝ) + 1 := Real.sq_sqrt (hpos v).le
  have hb2 (v : V) : b v ^ 2 = 1 / (((G.neighborSet v).ncard : ℝ) + 1) := by
    dsimp only [b]; rw [div_pow, one_pow, Real.sq_sqrt (hpos v).le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) a b
  simp_rw [hab, ha2, hb2] at hcs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    G.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, Nat.cast_mul, Nat.cast_ofNat] at hcs
  have hden : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) := by
    have hVp : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity
  rw [div_le_iff₀ hden, mul_comm (G.indepNum : ℝ)]
  exact hcs.trans (mul_le_mul_of_nonneg_left G.sum_inv_ncard_neighborSet_add_one_le_indepNum
    hden.le)

/-- **Average-degree Cauchy–Schwarz independence bound** (`edgeFinset` form): on any nonempty
finite vertex type $V$, $\frac{|V|^2}{2 |E(G)| + |V|} \le \alpha(G)$. -/
theorem sq_card_div_two_mul_card_edgeFinset_add_card_le_indepNum {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) ^ 2) / (2 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) ≤
      (G.indepNum : ℝ) := by
  simpa only [G.ncard_edgeSet_eq_card_edgeFinset] using
    G.sq_card_div_two_mul_ncard_edgeSet_add_card_le_indepNum

/-- **Average-degree Cauchy–Schwarz clique bound** (`ncard` form): on any nonempty finite vertex
type $V$, $\frac{|V|^2}{2 |E(\overline{G})| + |V|} \le \omega(G)$. -/
theorem sq_card_div_two_mul_ncard_edgeSet_compl_add_card_le_cliqueNum {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    ((Fintype.card V : ℝ) ^ 2) / (2 * (Gᶜ.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ)) ≤
      (G.cliqueNum : ℝ) := by
  simpa only [indepNum_compl] using Gᶜ.sq_card_div_two_mul_ncard_edgeSet_add_card_le_indepNum

/-- **Average-degree Cauchy–Schwarz clique bound** (`edgeFinset` form): on any nonempty finite
vertex type $V$, $\frac{|V|^2}{2 |E(\overline{G})| + |V|} \le \omega(G)$. -/
theorem sq_card_div_two_mul_card_edgeFinset_compl_add_card_le_cliqueNum {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] :
    ((Fintype.card V : ℝ) ^ 2) / (2 * (#Gᶜ.edgeFinset : ℝ) + (Fintype.card V : ℝ)) ≤
      (G.cliqueNum : ℝ) := by
  simpa only [Gᶜ.ncard_edgeSet_eq_card_edgeFinset] using
    G.sq_card_div_two_mul_ncard_edgeSet_compl_add_card_le_cliqueNum

/-- **Quadratic Turán edge bound** (`cliqueNum` / `ncard` form): for every $r \ge 1$ and finite
simple graph $G$ satisfying $\omega(G) \le r$, $2 r |E(G)| \le (r - 1) |V|^2$. -/
theorem two_mul_ncard_edgeSet_le_pred_mul_sq_card_of_cliqueNum_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (hω : G.cliqueNum ≤ r) :
    2 * r * G.edgeSet.ncard ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  by_cases hV : Nonempty V
  · have hbound :
        ((Fintype.card V : ℝ) ^ 2) / (2 * (Gᶜ.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ)) ≤
          (r : ℝ) :=
      G.sq_card_div_two_mul_ncard_edgeSet_compl_add_card_le_cliqueNum.trans (by exact_mod_cast hω)
    have hden_pos : (0 : ℝ) < 2 * (Gᶜ.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) := by
      have hVp : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity
    rw [div_le_iff₀ hden_pos] at hbound
    have hmul : 2 * (G.edgeSet.ncard + Gᶜ.edgeSet.ncard) =
        Fintype.card V * (Fintype.card V - 1) := by
      rw [G.ncard_edgeSet_add_compl, Nat.choose_two_right, mul_comm 2,
        Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (Fintype.card V))]
    have hcast : ((2 * (G.edgeSet.ncard + Gᶜ.edgeSet.ncard) : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    have hreal : 2 * ((G.edgeSet.ncard : ℝ) + (Gᶜ.edgeSet.ncard : ℝ)) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      simpa [Nat.cast_sub Fintype.card_pos] using hcast
    have hgoal : (2 : ℝ) * (r : ℝ) * (G.edgeSet.ncard : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
      rw [Nat.cast_sub hr, Nat.cast_one]; nlinarith
    exact_mod_cast hgoal
  · have _ : IsEmpty V := not_nonempty_iff.mp hV
    simp [Set.eq_empty_of_forall_notMem fun e (_ : e ∈ G.edgeSet) ↦
      Sym2.ind (fun u _ ↦ isEmptyElim u) e]

/-- **Quadratic Turán edge bound** (`CliqueFree` / `edgeFinset` form): for every $r \ge 1$ and
finite $(r + 1)$-clique-free simple graph $G$, $2 r |E(G)| \le (r - 1) |V|^2$. -/
theorem two_mul_card_edgeFinset_le_pred_mul_sq_card_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  have hω : G.cliqueNum ≤ r := by
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum; by_contra hgt
    obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq (n := r + 1)
      (by rw [hs.card_eq]; omega)
    exact hcf t ⟨hs.isClique.subset hts, ht_card⟩
  simpa only [G.ncard_edgeSet_eq_card_edgeFinset] using
    G.two_mul_ncard_edgeSet_le_pred_mul_sq_card_of_cliqueNum_le hr hω

end CaroWeiAndTuran

/-! ### 2. Alteration Lower Bound for the Independence Number -/
section AlterationBound

/-- **Alteration lower bound for the independence number** (parametric `ncard` form): for every
simple graph $G$ on a finite vertex type $V$ and every $p \in [0, 1]$,
$p |V| - p^2 |E(G)| \le \alpha(G)$. -/
theorem mul_card_sub_sq_mul_ncard_edgeSet_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (Fintype.card V : ℝ) - p ^ 2 * (G.edgeSet.ncard : ℝ) ≤ (G.indepNum : ℝ) := by
  classical
  let q : unitInterval := ⟨p, hp0, hp1⟩
  let P : Measure (Set V) := setBer((Set.univ : Set V), q)
  let minEnd (e : Sym2 V) : V := (Quot.out e).1
  have hminEnd_mem (e : Sym2 V) : minEnd e ∈ e := by
    let p_out := Quot.out e; have hmk : s(p_out.1, p_out.2) = e := Quot.out_eq e
    change p_out.1 ∈ e; rw [← hmk]; exact Sym2.mem_mk_left p_out.1 p_out.2
  let edgeIn (e : Sym2 V) : Set (Set V) := {S : Set V | ∀ x ∈ e, x ∈ S}
  have hpointwise (S : Set V) :
      (∑ v : V, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S) -
        (∑ e ∈ G.edgeFinset, (edgeIn e).indicator (1 : Set V → ℝ) S) ≤
        (G.indepNum : ℝ) := by
    let SF : Finset V := S.toFinset
    let EF : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ SF)
    let delF : Finset V := EF.image minEnd; let IF : Finset V := SF \ delF
    have hIF_indep : G.IsIndepSet (IF : Set V) := fun u hu w hw _ hadj ↦ by
      have he_EF : s(u, w) ∈ EF := Finset.mem_filter.mpr
        ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), fun x hx ↦
          (Sym2.mem_iff.mp hx).elim
            (fun h ↦ h ▸ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).1)
            (fun h ↦ h ▸ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)).1)⟩
      rcases Sym2.mem_iff.mp (hminEnd_mem s(u, w)) with hmin_u | hmin_w
      · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2
          (hmin_u ▸ Finset.mem_image_of_mem minEnd he_EF)
      · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)).2
          (hmin_w ▸ Finset.mem_image_of_mem minEnd he_EF)
    have hIF_le : (#IF : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hIF_indep.card_le_indepNum
    have hsub_u : SF ⊆ IF ∪ delF := fun x hx ↦
      if hxd : x ∈ delF then Finset.mem_union_right _ hxd
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxd⟩)
    have h1 : (#SF : ℝ) ≤ (#IF : ℝ) + (#delF : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have h2 : (#delF : ℝ) ≤ (#EF : ℝ) := by exact_mod_cast Finset.card_image_le
    have hsum_V :
        (∑ v : V, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S) = (#SF : ℝ) := by
      rw [show #SF = #(Finset.univ.filter (fun v : V ↦ v ∈ S)) by congr 1; ext; simp [SF],
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ S <;> simp [Set.indicator, hv]
    have hsum_E :
        (∑ e ∈ G.edgeFinset, (edgeIn e).indicator (1 : Set V → ℝ) S) = (#EF : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        by_cases he : ∀ x ∈ e, x ∈ SF <;> simp [Set.indicator, edgeIn, SF]
    linarith
  have hint_V_int : Integrable
      (fun S : Set V ↦ ∑ v : V, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S) P :=
    Integrable.of_finite
  have hint_E_int : Integrable
      (fun S : Set V ↦ ∑ e ∈ G.edgeFinset, (edgeIn e).indicator (1 : Set V → ℝ) S) P :=
    Integrable.of_finite
  have hint_le : (∫ S, ((∑ v : V, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S) -
      (∑ e ∈ G.edgeFinset, (edgeIn e).indicator (1 : Set V → ℝ) S)) ∂P) ≤
      (G.indepNum : ℝ) :=
    (integral_mono (hint_V_int.sub hint_E_int) (integrable_const _) hpointwise).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hint_V : (∫ S, (∑ v : V, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S) ∂P) =
      p * (Fintype.card V : ℝ) := by
    rw [integral_finsetSum Finset.univ
      (f := fun (v : V) (S : Set V) ↦ {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S)
      (fun _ _ ↦ Integrable.of_finite)]
    have hv_eq (v : V) :
        (∫ S, {T : Set V | v ∈ T}.indicator (1 : Set V → ℝ) S ∂P) = p := by
      rw [integral_indicator_one (measurableSet_mem v),
        show {T : Set V | v ∈ T} = {T : Set V | (({v} : Finset V) : Set V) ⊆ T} by ext; simp]
      simpa [P, q] using setBernoulli_real_subset_finset q (B := ({v} : Finset V))
        (Set.subset_univ _)
    simp_rw [hv_eq]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hint_E : (∫ S, (∑ e ∈ G.edgeFinset, (edgeIn e).indicator (1 : Set V → ℝ) S) ∂P) =
      p ^ 2 * (G.edgeSet.ncard : ℝ) := by
    rw [integral_finsetSum G.edgeFinset
      (f := fun (e : Sym2 V) (S : Set V) ↦ (edgeIn e).indicator (1 : Set V → ℝ) S)
      (fun _ _ ↦ Integrable.of_finite)]
    have he_eq : ∀ e ∈ G.edgeFinset,
        (∫ S, (edgeIn e).indicator (1 : Set V → ℝ) S ∂P) = p ^ 2 := fun e he ↦ by
      rw [show edgeIn e = {S : Set V | (e.toFinset : Set V) ⊆ S} by ext; simp [edgeIn,
        Set.subset_def], integral_indicator_one (measurableSet_subset_finset e.toFinset)]
      simp [P, q, Sym2.card_toFinset_of_not_isDiag e
        (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))]
    rw [Finset.sum_congr rfl he_eq, Finset.sum_const, nsmul_eq_mul,
      ← G.ncard_edgeSet_eq_card_edgeFinset, mul_comm]
  linarith [integral_sub hint_V_int hint_E_int]

/-- **Alteration lower bound** (`edgeFinset` form): for every finite simple graph $G$ with
decidable adjacency and $p \in [0, 1]$, $p |V| - p^2 |E(G)| \le \alpha(G)$. -/
theorem mul_card_sub_sq_mul_card_edgeFinset_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (Fintype.card V : ℝ) - p ^ 2 * (#G.edgeFinset : ℝ) ≤ (G.indepNum : ℝ) := by
  simpa only [G.ncard_edgeSet_eq_card_edgeFinset] using
    G.mul_card_sub_sq_mul_ncard_edgeSet_le_indepNum hp0 hp1

/-- **Optimized dense-graph alteration bound** (`ncard` form): if $|E(G)| > 0$ and
$|V| \le 2 |E(G)|$, then $\frac{|V|^2}{4 |E(G)|} \le \alpha(G)$. -/
theorem sq_card_div_four_mul_ncard_edgeSet_le_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm_pos : 0 < G.edgeSet.ncard) (hdense : Fintype.card V ≤ 2 * G.edgeSet.ncard) :
    ((Fintype.card V : ℝ) ^ 2) / (4 * (G.edgeSet.ncard : ℝ)) ≤ (G.indepNum : ℝ) := by
  have hm_real : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_real : (Fintype.card V : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast hdense
  let p : ℝ := (Fintype.card V : ℝ) / (2 * (G.edgeSet.ncard : ℝ))
  have h := G.mul_card_sub_sq_mul_ncard_edgeSet_le_indepNum (by positivity : 0 ≤ p)
    ((div_le_one (by positivity)).mpr hd_real)
  have halg : p * (Fintype.card V : ℝ) - p ^ 2 * (G.edgeSet.ncard : ℝ) =
      ((Fintype.card V : ℝ) ^ 2) / (4 * (G.edgeSet.ncard : ℝ)) := by
    dsimp only [p]; field_simp [hm_real.ne']; ring
  rwa [halg] at h

/-- **Optimized dense-graph alteration bound** (`edgeFinset` form): if $|E(G)| > 0$ and
$|V| \le 2 |E(G)|$, then $\frac{|V|^2}{4 |E(G)|} \le \alpha(G)$. -/
theorem sq_card_div_four_mul_card_edgeFinset_le_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm_pos : 0 < #G.edgeFinset)
    (hdense : Fintype.card V ≤ 2 * #G.edgeFinset) :
    ((Fintype.card V : ℝ) ^ 2) / (4 * (#G.edgeFinset : ℝ)) ≤ (G.indepNum : ℝ) := by
  rw [← G.ncard_edgeSet_eq_card_edgeFinset] at hm_pos hdense ⊢
  exact G.sq_card_div_four_mul_ncard_edgeSet_le_indepNum hm_pos hdense

end AlterationBound

end SimpleGraph
