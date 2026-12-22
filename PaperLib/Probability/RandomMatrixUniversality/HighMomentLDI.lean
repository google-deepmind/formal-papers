module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# High-Moment Large-Deviation Inequalities and Conditional Disintegration

Under standard Lean axioms, high-moment large-deviation bounds for linear, off-diagonal quadratic,
and bilinear forms
in mutually independent centered random variables, via a universal multigraph Frobenius contraction
inequality, Tonelli--Fubini conditional disintegration tail bounds, and moment-to-stochastic-
domination transfers.

## Main declarations

* `graph_frobenius_sum_le`, `integral_finset_prod_of_iIndepFun`,
  `integral_norm_sum_mul_pow_two_mul_le`, `integral_norm_offDiagQuadForm_pow_two_mul_le`,
  `integral_norm_bilinearForm_pow_two_mul_le`, `measureReal_indepFun_le`,
  `measureReal_norm_sum_mul_gt_le_of_indepFun`,
  `measureReal_norm_offDiagQuadForm_gt_le_of_indepFun`,
  `measureReal_norm_bilinearForm_gt_le_of_indepFun`, `iso_measureReal_biUnion_le`,
  `isAsymptoticallyDominated_of_const_mul`, `isAsymptoticallyDominated_of_moment_bound`,
  `hasUniformMoments_le_pow`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Universal multigraph Frobenius contraction inequality -/

section GraphFrobenius

private lemma sum_sq_le_one_imp_le_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hsum : ∑ i, f i ^ 2 ≤ 1) (i : ι) : f i ≤ 1 := by
  have h1 : f i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ i)).trans hsum
  nlinarith

private lemma entry_le_sqrt_col_sum {ι : Type*} [Fintype ι] {B : ι → ι → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (i j : ι) : B i j ≤ Real.sqrt (∑ i', B i' j ^ 2) := by
  have hsq : B i j ^ 2 ≤ ∑ i', B i' j ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ sq_nonneg (B i' j)) (Finset.mem_univ i)
  exact (Real.sqrt_sq (hB i j)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, f i * g i ≤ Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i, f i * g i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg i)
  have hsq : (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma vertex_sum_contraction {ι β : Type*} [Fintype ι]
    (E₀ : Finset β) (wt : ι → ℝ) (t : ℕ) (B : β → ι → ι → ℝ) (tgt : β → ι)
    (hwt_nn : ∀ i, 0 ≤ wt i) (hB_nn : ∀ e ∈ E₀, ∀ i j, 0 ≤ B e i j) (ht_le : t ≤ E₀.card)
    (ht_inv : (t = 0 ∧ ∑ i, wt i ≤ 1) ∨ (t = 1 ∧ ∑ i, wt i ^ 2 ≤ 1) ∨
      (t = 2 ∧ ∀ i, wt i ≤ 1)) :
    ∑ i : ι, wt i * ∏ e ∈ E₀, B e i (tgt e) ≤
      ∏ e ∈ E₀, Real.sqrt (∑ i : ι, B e i (tgt e) ^ 2) := by
  classical
  let c : β → ℝ := fun e ↦ Real.sqrt (∑ i : ι, B e i (tgt e) ^ 2)
  have hc_nn (e : β) : 0 ≤ c e := Real.sqrt_nonneg _
  have hBc (e : β) (he : e ∈ E₀) (i : ι) : B e i (tgt e) ≤ c e :=
    entry_le_sqrt_col_sum (hB_nn e he) i (tgt e)
  rcases ht_inv with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · calc ∑ i : ι, wt i * ∏ e ∈ E₀, B e i (tgt e)
        ≤ (∑ i : ι, wt i) * ∏ e ∈ E₀, c e := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun e he ↦ hB_nn e he i (tgt e)) fun e he ↦ hBc e he i)
            (hwt_nn i)
      _ ≤ ∏ e ∈ E₀, c e := mul_le_of_le_one_left (Finset.prod_nonneg fun e _ ↦ hc_nn e) h0
  · obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < E₀.card)
    have hcs : ∑ i : ι, wt i * B e₁ i (tgt e₁) ≤ c e₁ := by
      calc ∑ i : ι, wt i * B e₁ i (tgt e₁)
          ≤ Real.sqrt (∑ i, wt i ^ 2) * c e₁ :=
            sum_mul_le_sqrt_mul_sqrt hwt_nn fun i ↦ hB_nn e₁ he₁ i (tgt e₁)
        _ ≤ Real.sqrt 1 * c e₁ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (hc_nn e₁)
        _ = c e₁ := by rw [Real.sqrt_one, one_mul]
    calc ∑ i : ι, wt i * ∏ e ∈ E₀, B e i (tgt e)
        ≤ (∑ i : ι, wt i * B e₁ i (tgt e₁)) * ∏ e ∈ E₀.erase e₁, c e := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.mul_prod_erase E₀ _ he₁, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun e he ↦ hB_nn e (Finset.mem_of_mem_erase he) i (tgt e))
              fun e he ↦ hBc e (Finset.mem_of_mem_erase he) i)
            (mul_nonneg (hwt_nn i) (hB_nn e₁ he₁ i (tgt e₁)))
      _ ≤ c e₁ * ∏ e ∈ E₀.erase e₁, c e :=
          mul_le_mul_of_nonneg_right hcs (Finset.prod_nonneg fun e _ ↦ hc_nn e)
      _ = ∏ e ∈ E₀, c e := Finset.mul_prod_erase E₀ c he₁
  · obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < E₀.card)
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp
      (show 0 < (E₀.erase e₁).card by rw [Finset.card_erase_of_mem he₁]; omega)
    have he₂_mem : e₂ ∈ E₀ := Finset.mem_of_mem_erase he₂
    have hcs : ∑ i : ι, B e₁ i (tgt e₁) * B e₂ i (tgt e₂) ≤ c e₁ * c e₂ :=
      sum_mul_le_sqrt_mul_sqrt (fun i ↦ hB_nn e₁ he₁ i (tgt e₁))
        fun i ↦ hB_nn e₂ he₂_mem i (tgt e₂)
    calc ∑ i : ι, wt i * ∏ e ∈ E₀, B e i (tgt e)
        ≤ (∑ i : ι, B e₁ i (tgt e₁) * B e₂ i (tgt e₂)) *
            ∏ e ∈ (E₀.erase e₁).erase e₂, c e := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.mul_prod_erase E₀ _ he₁, ← Finset.mul_prod_erase (E₀.erase e₁) _ he₂]
          have h12 : 0 ≤ B e₁ i (tgt e₁) * B e₂ i (tgt e₂) :=
            mul_nonneg (hB_nn e₁ he₁ i (tgt e₁)) (hB_nn e₂ he₂_mem i (tgt e₂))
          have hrem : 0 ≤ ∏ e ∈ (E₀.erase e₁).erase e₂, B e i (tgt e) :=
            Finset.prod_nonneg fun e he ↦
              hB_nn e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)) i (tgt e)
          calc wt i * (B e₁ i (tgt e₁) *
                (B e₂ i (tgt e₂) * ∏ e ∈ (E₀.erase e₁).erase e₂, B e i (tgt e)))
              ≤ (B e₁ i (tgt e₁) * B e₂ i (tgt e₂)) *
                  ∏ e ∈ (E₀.erase e₁).erase e₂, B e i (tgt e) := by
                have := mul_le_of_le_one_left (mul_nonneg h12 hrem) (h2 i); linarith
            _ ≤ (B e₁ i (tgt e₁) * B e₂ i (tgt e₂)) * ∏ e ∈ (E₀.erase e₁).erase e₂, c e :=
                mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
                  (fun e he ↦ hB_nn e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
                    i (tgt e))
                  fun e he ↦ hBc e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)) i) h12
      _ ≤ (c e₁ * c e₂) * ∏ e ∈ (E₀.erase e₁).erase e₂, c e :=
          mul_le_mul_of_nonneg_right hcs (Finset.prod_nonneg fun e _ ↦ hc_nn e)
      _ = ∏ e ∈ E₀, c e := by
          rw [mul_assoc, Finset.mul_prod_erase (E₀.erase e₁) c he₂, Finset.mul_prod_erase E₀ c he₁]

private lemma vertex_weight_mul_one_step {ι : Type*} [Fintype ι] {wt c : ι → ℝ} {t : ℕ}
    (hwt_nn : ∀ i, 0 ≤ wt i) (hc_nn : ∀ i, 0 ≤ c i) (hc_sq : ∑ i, c i ^ 2 ≤ 1)
    (ht_inv : (t = 0 ∧ ∑ i, wt i ≤ 1) ∨ (t = 1 ∧ ∑ i, wt i ^ 2 ≤ 1) ∨
      (t = 2 ∧ ∀ i, wt i ≤ 1)) :
    (t - 1 = 0 ∧ ∑ i, wt i * c i ≤ 1) ∨ (t - 1 = 1 ∧ ∑ i, (wt i * c i) ^ 2 ≤ 1) ∨
      (t - 1 = 2 ∧ ∀ i, wt i * c i ≤ 1) := by
  have hc_le1 : ∀ i, c i ≤ 1 := sum_sq_le_one_imp_le_one hc_sq
  rcases ht_inv with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · exact Or.inl ⟨rfl, (Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hwt_nn i) (hc_le1 i)).trans h0⟩
  · refine Or.inl ⟨rfl, (sum_mul_le_sqrt_mul_sqrt hwt_nn hc_nn).trans ?_⟩
    simpa using mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt hc_sq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    calc ∑ i, (wt i * c i) ^ 2
        ≤ ∑ i, 1 ^ 2 * c i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hwt_nn i) (h2 i) 2)
            (sq_nonneg _)
      _ ≤ 1 := by simpa using hc_sq

private lemma vertex_weight_mul_finset {ι β : Type*} [Fintype ι]
    (S : Finset β) (wt : ι → ℝ) (c : β → ι → ℝ) (t : ℕ)
    (hwt_nn : ∀ i, 0 ≤ wt i)
    (hc_nn : ∀ e ∈ S, ∀ i, 0 ≤ c e i) (hc_sq : ∀ e ∈ S, ∑ i, c e i ^ 2 ≤ 1)
    (ht_inv : (t = 0 ∧ ∑ i, wt i ≤ 1) ∨ (t = 1 ∧ ∑ i, wt i ^ 2 ≤ 1) ∨
      (t = 2 ∧ ∀ i, wt i ≤ 1)) :
    (t - S.card = 0 ∧ ∑ i, wt i * ∏ e ∈ S, c e i ≤ 1) ∨
      (t - S.card = 1 ∧ ∑ i, (wt i * ∏ e ∈ S, c e i) ^ 2 ≤ 1) ∨
      (t - S.card = 2 ∧ ∀ i, wt i * ∏ e ∈ S, c e i ≤ 1) := by
  classical
  induction S using Finset.induction_on generalizing wt t with
  | empty => simpa using ht_inv
  | @insert e₀ S' he₀ ih =>
    have hc₀_nn : ∀ i, 0 ≤ c e₀ i := hc_nn e₀ (Finset.mem_insert_self _ _)
    have hc₀_sq : ∑ i, c e₀ i ^ 2 ≤ 1 := hc_sq e₀ (Finset.mem_insert_self _ _)
    have hstep := vertex_weight_mul_one_step hwt_nn hc₀_nn hc₀_sq ht_inv
    have hih := ih (fun i ↦ wt i * c e₀ i) (t - 1)
      (fun i ↦ mul_nonneg (hwt_nn i) (hc₀_nn i))
      (fun e he ↦ hc_nn e (Finset.mem_insert_of_mem he))
      (fun e he ↦ hc_sq e (Finset.mem_insert_of_mem he)) hstep
    have hcard : t - (insert e₀ S').card = t - 1 - S'.card := by
      rw [Finset.card_insert_of_notMem he₀]; omega
    have hprod (i : ι) : wt i * ∏ e ∈ insert e₀ S', c e i = (wt i * c e₀ i) * ∏ e ∈ S', c e i := by
      rw [Finset.prod_insert he₀, mul_assoc]
    simpa only [hcard, hprod] using hih

/-- **Universal multigraph Frobenius contraction inequality.** For a finite loopless multigraph on
`Fin n` with edge kernels `A e : ι → ι → ℝ` of Frobenius norm `≤ 1` and vertex weights `(wt v, t v)`
satisfying `t v ≤ deg(v)` and the `L¹`/`L²`/`L∞` unit invariant, the graph sum is `≤ 1`. -/
theorem graph_frobenius_sum_le {ι β : Type*} [Fintype ι]
    (n : ℕ) (E : Finset β) (u w : β → Fin n) (A : β → ι → ι → ℝ)
    (wt : Fin n → ι → ℝ) (t : Fin n → ℕ)
    (hloopless : ∀ e ∈ E, u e ≠ w e)
    (hA_nn : ∀ e ∈ E, ∀ i j, 0 ≤ A e i j)
    (hA_frob : ∀ e ∈ E, ∑ i : ι, ∑ j : ι, A e i j ^ 2 ≤ 1)
    (hwt_nn : ∀ v i, 0 ≤ wt v i)
    (ht_le : ∀ v : Fin n,
      t v ≤ (E.filter fun e ↦ u e = v).card + (E.filter fun e ↦ w e = v).card)
    (ht_inv : ∀ v : Fin n,
      (t v = 0 ∧ ∑ i, wt v i ≤ 1) ∨ (t v = 1 ∧ ∑ i, wt v i ^ 2 ≤ 1) ∨
        (t v = 2 ∧ ∀ i, wt v i ≤ 1)) :
    ∑ g : Fin n → ι, (∏ v : Fin n, wt v (g v)) * (∏ e ∈ E, A e (g (u e)) (g (w e))) ≤ 1 := by
  classical
  induction n generalizing E with
  | zero =>
    have hE_empty : E = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 (u e)
    subst hE_empty; simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hE_empty : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦
        hloopless e he (Fin.ext (by omega))
      subst hE_empty
      have ht0 : t 0 = 0 := by have := ht_le 0; simp at this; omega
      have hsum0 : ∑ i : ι, wt 0 i ≤ 1 := by
        rcases ht_inv 0 with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h0
        · omega
        · omega
      have heq : (∑ g : Fin 1 → ι, (∏ v : Fin 1, wt v (g v)) *
          (∏ e ∈ (∅ : Finset β), A e (g (u e)) (g (w e)))) = ∑ i : ι, wt 0 i := by
        simpa [Fin.prod_univ_one] using
          (Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm (fun g : Fin 1 → ι ↦ wt 0 (g 0))).symm
      rw [heq]; exact hsum0
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let v0 : Fin m := ⟨0, hm_pos⟩
      let E₀ : Finset β := E.filter fun e ↦ u e = 0 ∨ w e = 0
      let E' : Finset β := E.filter fun e ↦ u e ≠ 0 ∧ w e ≠ 0
      have hdisj : Disjoint E₀ E' := Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ by
        rcases h1 with h | h <;> [exact h2.1 h; exact h2.2 h]
      have hunion : E₀ ∪ E' = E := by
        ext e; simp only [E₀, E', Finset.mem_union, Finset.mem_filter]; tauto
      have hE₀_sub : E₀ ⊆ E := Finset.filter_subset _ E
      have hE'_sub : E' ⊆ E := Finset.filter_subset _ E
      have hE₀_card : E₀.card =
          (E.filter fun e ↦ u e = 0).card + (E.filter fun e ↦ w e = 0).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun e he h1 h2 ↦
          hloopless e he (h1.trans h2.symm))]
        congr 1; ext e; simp [E₀, and_or_left]
      let other : β → Fin m := fun e ↦
        if hu : u e = 0 then
          if hw : w e = 0 then v0 else (w e).pred hw
        else (u e).pred hu
      let u' : β → Fin m := fun e ↦ if hu : u e = 0 then v0 else (u e).pred hu
      let w' : β → Fin m := fun e ↦ if hw : w e = 0 then v0 else (w e).pred hw
      let B : β → ι → ι → ℝ := fun e i j ↦ if u e = 0 then A e i j else A e j i
      let c : β → ι → ℝ := fun e j ↦ Real.sqrt (∑ i : ι, B e i j ^ 2)
      have hB_nn : ∀ e ∈ E₀, ∀ i j, 0 ≤ B e i j := fun e he i j ↦ by
        dsimp [B]; split_ifs <;> exact hA_nn e (hE₀_sub he) _ _
      have hc_nn : ∀ e, ∀ j, 0 ≤ c e j := fun e j ↦ Real.sqrt_nonneg _
      have hc_sq : ∀ e ∈ E₀, ∑ j : ι, c e j ^ 2 ≤ 1 := fun e he ↦ by
        have hsq (j : ι) : c e j ^ 2 = ∑ i : ι, B e i j ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        simp_rw [hsq]; dsimp [B]; split_ifs
        · rw [Finset.sum_comm]; exact hA_frob e (hE₀_sub he)
        · exact hA_frob e (hE₀_sub he)
      have hE₀_other_eq : ∀ e ∈ E₀, ∀ (i : ι) (g' : Fin m → ι),
          A e ((Fin.cons i g' : Fin (m + 1) → ι) (u e))
            ((Fin.cons i g' : Fin (m + 1) → ι) (w e)) = B e i (g' (other e)) := by
        intro e he i g'
        have hmem : u e = 0 ∨ w e = 0 := (Finset.mem_filter.mp he).2
        by_cases hu : u e = 0
        · have hw : w e ≠ 0 := fun h ↦ hloopless e (hE₀_sub he) (hu.trans h.symm)
          have hoth : other e = (w e).pred hw := by simp [other, hu, hw]
          have hcons : (Fin.cons i g' : Fin (m + 1) → ι) (w e) = g' ((w e).pred hw) := by
            have h := Fin.cons_succ (α := fun _ ↦ ι) i g' ((w e).pred hw); rwa [Fin.succ_pred] at h
          rw [hoth, hu, Fin.cons_zero, hcons]; simp [B, hu]
        · have hw : w e = 0 := hmem.resolve_left hu
          have hoth : other e = (u e).pred hu := by simp [other, hu]
          have hcons : (Fin.cons i g' : Fin (m + 1) → ι) (u e) = g' ((u e).pred hu) := by
            have h := Fin.cons_succ (α := fun _ ↦ ι) i g' ((u e).pred hu); rwa [Fin.succ_pred] at h
          rw [hoth, hw, Fin.cons_zero, hcons]; simp [B, hu]
      have hE'_eq : ∀ e ∈ E', ∀ (i : ι) (g' : Fin m → ι),
          A e ((Fin.cons i g' : Fin (m + 1) → ι) (u e))
            ((Fin.cons i g' : Fin (m + 1) → ι) (w e)) = A e (g' (u' e)) (g' (w' e)) := by
        intro e he i g'
        have ⟨hu, hw⟩ := (Finset.mem_filter.mp he).2
        have hu' : (u' e).succ = u e := by simp [u', hu]
        have hw' : (w' e).succ = w e := by simp [w', hw]
        rw [← hu', ← hw', Fin.cons_succ, Fin.cons_succ]
      let S : Fin m → Finset β := fun v ↦ E₀.filter fun e ↦ other e = v
      let wt' : Fin m → ι → ℝ := fun v j ↦ wt v.succ j * ∏ e ∈ S v, c e j
      let t' : Fin m → ℕ := fun v ↦ t v.succ - (S v).card
      have hinner (g' : Fin m → ι) :
          ∑ i : ι, (∏ v : Fin (m + 1), wt v ((Fin.cons i g' : Fin (m + 1) → ι) v)) *
              (∏ e ∈ E, A e ((Fin.cons i g' : Fin (m + 1) → ι) (u e))
                ((Fin.cons i g' : Fin (m + 1) → ι) (w e))) ≤
            (∏ v : Fin m, wt' v (g' v)) * (∏ e ∈ E', A e (g' (u' e)) (g' (w' e))) := by
        have hrew (i : ι) :
            (∏ v : Fin (m + 1), wt v ((Fin.cons i g' : Fin (m + 1) → ι) v)) *
                (∏ e ∈ E, A e ((Fin.cons i g' : Fin (m + 1) → ι) (u e))
                  ((Fin.cons i g' : Fin (m + 1) → ι) (w e))) =
              (wt 0 i * ∏ e ∈ E₀, B e i (g' (other e))) *
                ((∏ v : Fin m, wt v.succ (g' v)) * (∏ e ∈ E', A e (g' (u' e)) (g' (w' e)))) := by
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp_rw [Fin.cons_succ]
          rw [← hunion, Finset.prod_union hdisj,
            Finset.prod_congr rfl fun e he ↦ hE₀_other_eq e he i g',
            Finset.prod_congr rfl fun e he ↦ hE'_eq e he i g']
          ring
        simp_rw [hrew, ← Finset.sum_mul]
        have hrest_nn : 0 ≤ (∏ v : Fin m, wt v.succ (g' v)) *
            (∏ e ∈ E', A e (g' (u' e)) (g' (w' e))) :=
          mul_nonneg (Finset.prod_nonneg fun v _ ↦ hwt_nn v.succ _)
            (Finset.prod_nonneg fun e he ↦ hA_nn e (hE'_sub he) _ _)
        have hcontr : ∑ i : ι, wt 0 i * ∏ e ∈ E₀, B e i (g' (other e)) ≤
            ∏ e ∈ E₀, c e (g' (other e)) :=
          vertex_sum_contraction E₀ (wt 0) (t 0) B (fun e ↦ g' (other e))
            (hwt_nn 0) hB_nn (by rw [hE₀_card]; exact ht_le 0) (ht_inv 0)
        have hgroup : (∏ e ∈ E₀, c e (g' (other e))) * (∏ v : Fin m, wt v.succ (g' v)) =
            ∏ v : Fin m, wt' v (g' v) := by
          rw [← Finset.prod_fiberwise_of_maps_to (g := other) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _), mul_comm, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          dsimp [wt', S]; congr 1
          exact Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
        calc (∑ i : ι, wt 0 i * ∏ e ∈ E₀, B e i (g' (other e))) *
              ((∏ v : Fin m, wt v.succ (g' v)) * (∏ e ∈ E', A e (g' (u' e)) (g' (w' e))))
            ≤ (∏ e ∈ E₀, c e (g' (other e))) *
              ((∏ v : Fin m, wt v.succ (g' v)) * (∏ e ∈ E', A e (g' (u' e)) (g' (w' e)))) :=
              mul_le_mul_of_nonneg_right hcontr hrest_nn
          _ = ((∏ e ∈ E₀, c e (g' (other e))) * (∏ v : Fin m, wt v.succ (g' v))) *
              (∏ e ∈ E', A e (g' (u' e)) (g' (w' e))) := by ring
          _ = (∏ v : Fin m, wt' v (g' v)) * (∏ e ∈ E', A e (g' (u' e)) (g' (w' e))) := by
              rw [hgroup]
      have hsum_eq :
          ∑ g : Fin (m + 1) → ι, (∏ v : Fin (m + 1), wt v (g v)) *
              (∏ e ∈ E, A e (g (u e)) (g (w e))) =
            ∑ g' : Fin m → ι, ∑ i : ι,
              (∏ v : Fin (m + 1), wt v ((Fin.cons i g' : Fin (m + 1) → ι) v)) *
                (∏ e ∈ E, A e ((Fin.cons i g' : Fin (m + 1) → ι) (u e))
                  ((Fin.cons i g' : Fin (m + 1) → ι) (w e))) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)), Fintype.sum_prod_type_right]
        rfl
      rw [hsum_eq]
      refine (Finset.sum_le_sum fun g' _ ↦ hinner g').trans ?_
      refine ih E' u' w' wt' t' ?_ (fun e he ↦ hA_nn e (hE'_sub he))
        (fun e he ↦ hA_frob e (hE'_sub he))
        (fun v j ↦ mul_nonneg (hwt_nn v.succ j) (Finset.prod_nonneg fun e _ ↦ hc_nn e j)) ?_ ?_
      · intro e he hEq
        have ⟨hu, hw⟩ := (Finset.mem_filter.mp he).2
        have h1 : (u' e).succ = (w' e).succ := congrArg Fin.succ hEq
        simp only [u', w', hu, hw, ↓reduceDIte, Fin.succ_pred] at h1
        exact hloopless e (hE'_sub he) h1
      · intro v
        have hpart (f : β → Fin (m + 1)) (f' : β → Fin m)
            (hf' : ∀ e, f' e = if hf : f e = 0 then v0 else (f e).pred hf)
            (hf_ne0 : ∀ e ∈ E', f e ≠ 0) :
            (E.filter fun e ↦ f e = v.succ).card =
              (E'.filter fun e ↦ f' e = v).card + (E₀.filter fun e ↦ f e = v.succ).card := by
          have heq : E.filter (fun e ↦ f e = v.succ) =
              E'.filter (fun e ↦ f' e = v) ∪ E₀.filter (fun e ↦ f e = v.succ) := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨he, hfv⟩
              rcases Finset.mem_union.mp (hunion.symm ▸ he) with he0 | he'
              · exact Or.inr ⟨he0, hfv⟩
              · exact Or.inl ⟨he', by rw [hf']; simp [hfv]⟩
            · rintro (⟨he', hfv'⟩ | ⟨he0, hfv⟩)
              · have hf0 := hf_ne0 e he'
                rw [hf'] at hfv'; simp only [hf0, ↓reduceDIte] at hfv'
                exact ⟨hE'_sub he', by rw [← hfv', Fin.succ_pred]⟩
              · exact ⟨hE₀_sub he0, hfv⟩
          rw [heq, Finset.card_union_of_disjoint]
          exact Finset.disjoint_left.mpr fun e h1 h2 ↦
            (Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
        have hSv : S v = E₀.filter (fun e ↦ u e = v.succ) ∪ E₀.filter (fun e ↦ w e = v.succ) := by
          ext e; simp only [S, other, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨he0, hoth⟩
            by_cases hu0 : u e = 0
            · have hw0 : w e ≠ 0 := fun h ↦ hloopless e (hE₀_sub he0) (hu0.trans h.symm)
              simp only [hu0, hw0, ↓reduceDIte] at hoth
              exact Or.inr ⟨he0, by rw [← hoth, Fin.succ_pred]⟩
            · simp only [hu0, ↓reduceDIte] at hoth
              exact Or.inl ⟨he0, by rw [← hoth, Fin.succ_pred]⟩
          · rintro (⟨he0, huv⟩ | ⟨he0, hwv⟩)
            · exact ⟨he0, by simp [huv]⟩
            · have hw0 : w e ≠ 0 := by rw [hwv]; exact Fin.succ_ne_zero v
              exact ⟨he0, by simp [((Finset.mem_filter.mp he0).2).resolve_right hw0, hwv]⟩
        have hcard_u := hpart u u' (fun _ ↦ rfl) fun _ he' ↦ (Finset.mem_filter.mp he').2.1
        have hcard_w := hpart w w' (fun _ ↦ rfl) fun _ he' ↦ (Finset.mem_filter.mp he').2.2
        have hcard_S : (S v).card =
            (E₀.filter fun e ↦ u e = v.succ).card + (E₀.filter fun e ↦ w e = v.succ).card := by
          rw [hSv, Finset.card_union_of_disjoint]
          exact Finset.disjoint_filter.mpr fun e he0 h1 h2 ↦
            hloopless e (hE₀_sub he0) (h1.trans h2.symm)
        have hdeg := ht_le v.succ
        dsimp [t']; omega
      · intro v
        exact vertex_weight_mul_finset (S v) (wt v.succ) c (t v.succ) (hwt_nn v.succ)
          (fun e _ j ↦ hc_nn e j)
          (fun e he ↦ hc_sq e (Finset.filter_subset _ E₀ he)) (ht_inv v.succ)

end GraphFrobenius

/-! ### Independent product factorization and high-moment LDI -/

section HighMomentLDI

private def conjIf (b : Bool) (z : ℂ) : ℂ := if b then star z else z

@[simp] private lemma norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

private lemma measurable_conjIf (b : Bool) : Measurable (conjIf b) := by
  cases b
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

private lemma conjIf_mul (b : Bool) (z w : ℂ) : conjIf b (z * w) = conjIf b z * conjIf b w := by
  cases b <;> simp [conjIf]

private lemma conjIf_star (b : Bool) (z : ℂ) : conjIf b (star z) = conjIf (!b) z := by
  cases b <;> simp [conjIf]

private lemma conjIf_sum {ι : Type*} (b : Bool) (s : Finset ι) (f : ι → ℂ) :
    conjIf b (∑ i ∈ s, f i) = ∑ i ∈ s, conjIf b (f i) := by
  cases b <;> simp [conjIf]

private lemma integral_conjIf_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : ∫ ω, f ω ∂P = 0) (b : Bool) :
    ∫ ω, conjIf b (f ω) ∂P = 0 := by
  cases b
  · simpa [conjIf] using hf
  · simpa [conjIf, Complex.star_def, hf] using (integral_conj (f := f) (μ := P))

private lemma ofReal_norm_pow_two_mul (z : ℂ) (p : ℕ) :
    ((‖z‖ ^ (2 * p) : ℝ) : ℂ) = ∏ t : Fin (2 * p), conjIf (decide (t.val < p)) z := by
  have hnorm : ((‖z‖ ^ (2 * p) : ℝ) : ℂ) = (star z) ^ p * z ^ p := by
    rw [pow_mul, ← mul_pow, show star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.conj_mul']; simp]
    push_cast; rfl
  rw [hnorm]
  let s₁ : Finset (Fin (2 * p)) := Finset.univ.filter fun t ↦ t.val < p
  let s₂ : Finset (Fin (2 * p)) := Finset.univ.filter fun t ↦ ¬ t.val < p
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext t; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hc1 : s₁.card = p := by
    have heq : s₁ = (Finset.univ : Finset (Fin p)).map
        ⟨fun t : Fin p ↦ ⟨t.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext ⟨k, hk⟩
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨⟨k, h⟩, rfl⟩, fun ⟨⟨j, hj⟩, h⟩ ↦ by cases h; exact hj⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hc2 : s₂.card = p := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hc1] at hsum; omega
  rw [← hunion, Finset.prod_union hdisj]
  have hp1 : ∏ t ∈ s₁, conjIf (decide (t.val < p)) z = (star z) ^ p := by
    rw [Finset.prod_eq_pow_card (b := star z) fun t ht ↦ by
      simp [conjIf, (Finset.mem_filter.mp ht).2], hc1]
  have hp2 : ∏ t ∈ s₂, conjIf (decide (t.val < p)) z = z ^ p := by
    rw [Finset.prod_eq_pow_card (b := z) fun t ht ↦ by
      simp [conjIf, (Finset.mem_filter.mp ht).2], hc2]
  rw [hp1, hp2]

private lemma prod_le_sum_pow {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : ∀ t, 0 ≤ a t) :
    ∏ t : Fin n, a t ≤ ∑ t : Fin n, a t ^ n := by
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_max_image Finset.univ a ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc ∏ t : Fin n, a t
      ≤ ∏ _ : Fin n, a t₀ :=
        Finset.prod_le_prod₀ (fun t _ ↦ ha t) fun t _ ↦ ht₀ t (Finset.mem_univ t)
    _ = a t₀ ^ n := by simp
    _ ≤ ∑ t : Fin n, a t ^ n :=
        Finset.single_le_sum (fun t _ ↦ pow_nonneg (ha t) n) (Finset.mem_univ t₀)

private lemma integrable_fin_prod_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℂ} (hLp : ∀ t, MemLp (Y t) (n : ℝ≥0∞) P) :
    Integrable (fun ω ↦ ∏ t : Fin n, Y t ω) P := by
  refine (integrable_finsetSum _ fun t _ ↦ (hLp t).integrable_norm_pow (by positivity)).mono'
    (Finset.aestronglyMeasurable_fun_prod _ fun t _ ↦ (hLp t).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [norm_prod]; exact prod_le_sum_pow hn fun _ ↦ norm_nonneg _)

/-- Expectation of a finite `Finset`-indexed product of measurable functions of mutually independent
random variables factorizes. -/
theorem integral_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (S : Finset ι) (g : ι → ℂ → ℂ) (hg : ∀ i ∈ S, Measurable (g i)) :
    ∫ ω, ∏ i ∈ S, g i (X i ω) ∂P = ∏ i ∈ S, ∫ ω, g i (X i ω) ∂P := by
  have h := (hindep.precomp Subtype.val_injective).integral_fun_prod_comp (f := fun i : S ↦ g i.val)
    (fun i ↦ (hmeas i.val).aemeasurable) (fun i ↦ (hg i.val i.property).aestronglyMeasurable)
  have hl : (fun ω ↦ ∏ i : S, g i.val (X i.val ω)) = fun ω ↦ ∏ i ∈ S, g i (X i ω) :=
    funext fun ω ↦ Finset.prod_coe_sort S fun i ↦ g i (X i ω)
  have hr : (∏ i : S, ∫ ω, g i.val (X i.val ω) ∂P) = ∏ i ∈ S, ∫ ω, g i (X i ω) ∂P :=
    Finset.prod_coe_sort S fun i ↦ ∫ ω, g i (X i ω) ∂P
  rwa [hl, hr] at h

private lemma sum_pow_le_sqrt_sum_sq_pow {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {m : ℕ} (hm : 2 ≤ m) :
    ∑ i : ι, x i ^ m ≤ (Real.sqrt (∑ i : ι, x i ^ 2)) ^ m := by
  let s : ℝ := Real.sqrt (∑ i : ι, x i ^ 2)
  have hs_sq : s ^ 2 = ∑ i : ι, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hxi_le (i : ι) : x i ≤ s :=
    (Real.sqrt_sq (hx i)).symm.trans_le (Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)))
  have hm_split : m = 2 + (m - 2) := by omega
  calc ∑ i : ι, x i ^ m
      = ∑ i : ι, x i ^ 2 * x i ^ (m - 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, ← hm_split]
    _ ≤ ∑ i : ι, x i ^ 2 * s ^ (m - 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hx i) (hxi_le i) _) (sq_nonneg _)
    _ = (∑ i : ι, x i ^ 2) * s ^ (m - 2) := (Finset.sum_mul _ _ _).symm
    _ = s ^ 2 * s ^ (m - 2) := by rw [hs_sq]
    _ = s ^ m := by rw [← pow_add, ← hm_split]

private def canonMap {ι : Type*} [DecidableEq ι] {k : ℕ} (f : Fin k → ι) (t : Fin k) : Fin k :=
  (Finset.univ.filter fun s : Fin k ↦ f s = f t).min'
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma canonMap_apply_eq {ι : Type*} [DecidableEq ι] {k : ℕ} (f : Fin k → ι) (t : Fin k) :
    f (canonMap f t) = f t := by
  unfold canonMap
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun s : Fin k ↦ f s = f t) _)).2

private lemma canonMap_eq_iff {ι : Type*} [DecidableEq ι] {k : ℕ} (f : Fin k → ι) (s t : Fin k) :
    canonMap f s = canonMap f t ↔ f s = f t := by
  constructor
  · intro h; rw [← canonMap_apply_eq f s, ← canonMap_apply_eq f t, h]
  · intro h; dsimp [canonMap]; congr 1; ext r; simp [h]

private lemma norm_integral_prod_conjIf_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {k : ℕ} {X : ι → Ω → ℂ} {K : ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hmom : ∀ i, ∀ m, 2 ≤ m → m ≤ k → ∫ ω, ‖X i ω‖ ^ m ∂P ≤ K ^ m)
    (sgn : Fin k → Bool) (f : Fin k → ι) :
    ‖∫ ω, ∏ t : Fin k, conjIf (sgn t) (X (f t) ω) ∂P‖ ≤
      if ∀ t : Fin k, 2 ≤ (Finset.univ.filter fun s : Fin k ↦ canonMap f s = canonMap f t).card
      then K ^ k else 0 := by
  let S : Finset ι := Finset.univ.image f
  let F : ι → Finset (Fin k) := fun i ↦ Finset.univ.filter fun t : Fin k ↦ f t = i
  have hprod_eq (ω : Ω) :
      ∏ t : Fin k, conjIf (sgn t) (X (f t) ω) =
        ∏ i ∈ S, ∏ t ∈ F i, conjIf (sgn t) (X i ω) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := S)
      (fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t))]
    exact Finset.prod_congr rfl fun i _ ↦
      Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  simp_rw [hprod_eq]
  rw [integral_finset_prod_of_iIndepFun hindep hmeas S
    (fun i x ↦ ∏ t ∈ F i, conjIf (sgn t) x)
    (fun i _ ↦ Finset.measurable_prod _ fun t _ ↦ measurable_conjIf (sgn t))]
  have hcard_eq (t : Fin k) :
      (Finset.univ.filter fun s : Fin k ↦ canonMap f s = canonMap f t).card = (F (f t)).card := by
    congr 1; ext s; simp [F, canonMap_eq_iff]
  split_ifs with hgood
  · rw [norm_prod]
    have hsum_cards : ∑ i ∈ S, (F i).card = k := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S)
        (fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t))
      simpa [F] using h.symm
    calc ∏ i ∈ S, ‖∫ ω, ∏ t ∈ F i, conjIf (sgn t) (X i ω) ∂P‖
        ≤ ∏ i ∈ S, K ^ (F i).card := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
          have hge2 : 2 ≤ (F (f t)).card := by rw [← hcard_eq t]; exact hgood t
          have hle_k : (F (f t)).card ≤ k := by
            have := Finset.card_le_univ (F (f t)); simpa using this
          calc ‖∫ ω, ∏ s ∈ F (f t), conjIf (sgn s) (X (f t) ω) ∂P‖
              ≤ ∫ ω, ‖∏ s ∈ F (f t), conjIf (sgn s) (X (f t) ω)‖ ∂P :=
                norm_integral_le_integral_norm _
            _ = ∫ ω, ‖X (f t) ω‖ ^ (F (f t)).card ∂P :=
                integral_congr_ae (Eventually.of_forall fun ω ↦ by
                  dsimp only; rw [norm_prod]; simp [norm_conjIf])
            _ ≤ K ^ (F (f t)).card := hmom (f t) (F (f t)).card hge2 hle_k
      _ = K ^ (∑ i ∈ S, (F i).card) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = K ^ k := by rw [hsum_cards]
  · push Not at hgood
    obtain ⟨t₀, ht₀⟩ := hgood
    rw [hcard_eq t₀] at ht₀
    have hcard1 : (F (f t₀)).card = 1 := by
      have hpos : 0 < (F (f t₀)).card :=
        Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.mp hcard1
    have hzero : ∫ ω, ∏ t ∈ F (f t₀), conjIf (sgn t) (X (f t₀) ω) ∂P = 0 := by
      simp_rw [ht₁, Finset.prod_singleton]
      exact integral_conjIf_eq_zero (hmean (f t₀)) (sgn t₁)
    rw [Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ t₀)) hzero, norm_zero]

private lemma sum_canonMap_fiber_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (φ : Fin k → Fin k) (F : (Fin k → ι) → ℝ)
    (G : ((Finset.univ.image φ) → ι) → ℝ) (hG_nn : ∀ g, 0 ≤ G g)
    (hFG : ∀ f : Fin k → ι, canonMap f = φ → F f = G (fun r ↦ f r.val)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin k → ι ↦ canonMap f = φ), F f ≤
      ∑ g : (Finset.univ.image φ) → ι, G g := by
  let Sφ := Finset.univ.filter (fun f : Fin k → ι ↦ canonMap f = φ)
  let restrict : (Fin k → ι) → ((Finset.univ.image φ) → ι) := fun f r ↦ f r.val
  have hinj : Set.InjOn restrict Sφ := by
    intro f₁ hf₁ f₂ hf₂ hEq
    have hc₁ : canonMap f₁ = φ := (Finset.mem_filter.mp hf₁).2
    have hc₂ : canonMap f₂ = φ := (Finset.mem_filter.mp hf₂).2
    funext t
    have hmem : φ t ∈ Finset.univ.image φ := Finset.mem_image_of_mem φ (Finset.mem_univ t)
    have hval : f₁ (φ t) = f₂ (φ t) := congrFun hEq ⟨φ t, hmem⟩
    rw [← canonMap_apply_eq f₁ t, ← canonMap_apply_eq f₂ t, hc₁, hc₂, hval]
  calc ∑ f ∈ Sφ, F f
      = ∑ f ∈ Sφ, G (restrict f) :=
        Finset.sum_congr rfl fun f hf ↦ hFG f (Finset.mem_filter.mp hf).2
    _ = ∑ g ∈ Sφ.image restrict, G g := (Finset.sum_image hinj).symm
    _ ≤ ∑ g : (Finset.univ.image φ) → ι, G g := Finset.sum_le_univ_sum_of_nonneg hG_nn

private lemma sum_const_fin_fun (m : ℕ) (c : ℝ) :
    (∑ _ : Fin m → Fin m, c) = (m : ℝ) ^ m * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]

/-- **High-moment linear large-deviation inequality.** For mutually independent centered complex
random variables `X_i` with moments bounded by `K^m` (`2 ≤ m ≤ 2p`),
`E[|∑ a_i X_i|^{2p}] ≤ (2p K)^{2p} (∑ |a_i|^2)^p`. -/
theorem integral_norm_sum_mul_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {K : ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (p : ℕ) (hLp : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K)
    (hmom : ∀ i, ∀ m, 2 ≤ m → m ≤ 2 * p → ∫ ω, ‖X i ω‖ ^ m ∂P ≤ K ^ m)
    (a : ι → ℂ) :
    ∫ ω, ‖∑ i : ι, a i * X i ω‖ ^ (2 * p) ∂P ≤
      ((2 * p : ℝ) * K) ^ (2 * p) * (∑ i : ι, ‖a i‖ ^ 2) ^ p := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have h2p : 1 ≤ 2 * p := by omega
  let sgn : Fin (2 * p) → Bool := fun t ↦ decide (t.val < p)
  have hterm_int (f : Fin (2 * p) → ι) :
      Integrable (fun ω ↦ (∏ t : Fin (2 * p), conjIf (sgn t) (a (f t))) *
        (∏ t : Fin (2 * p), conjIf (sgn t) (X (f t) ω))) P := by
    refine Integrable.const_mul ?_ _
    refine integrable_fin_prod_of_memLp h2p fun t ↦ ?_
    exact (hLp (f t)).mono ((measurable_conjIf (sgn t)).comp (hmeas (f t))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp [norm_conjIf])
  have hexpand (ω : Ω) :
      ((‖∑ i : ι, a i * X i ω‖ ^ (2 * p) : ℝ) : ℂ) =
        ∑ f : Fin (2 * p) → ι, (∏ t : Fin (2 * p), conjIf (sgn t) (a (f t))) *
          (∏ t : Fin (2 * p), conjIf (sgn t) (X (f t) ω)) := by
    rw [ofReal_norm_pow_two_mul]
    simp_rw [conjIf_sum, conjIf_mul]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  have hint_eq :
      ∫ ω, ‖∑ i : ι, a i * X i ω‖ ^ (2 * p) ∂P =
        (∑ f : Fin (2 * p) → ι, (∏ t : Fin (2 * p), conjIf (sgn t) (a (f t))) *
          ∫ ω, ∏ t : Fin (2 * p), conjIf (sgn t) (X (f t) ω) ∂P).re := by
    have hre : ∫ ω, ‖∑ i : ι, a i * X i ω‖ ^ (2 * p) ∂P =
        (∫ ω, ((‖∑ i : ι, a i * X i ω‖ ^ (2 * p) : ℝ) : ℂ) ∂P).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [hre]; simp_rw [hexpand]
    rw [integral_finsetSum _ fun f _ ↦ hterm_int f]
    congr 1; exact Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
  rw [hint_eq]
  have hstep1 :
      (∑ f : Fin (2 * p) → ι, (∏ t : Fin (2 * p), conjIf (sgn t) (a (f t))) *
          ∫ ω, ∏ t : Fin (2 * p), conjIf (sgn t) (X (f t) ω) ∂P).re ≤
        ∑ f : Fin (2 * p) → ι, (∏ t : Fin (2 * p), ‖a (f t)‖) *
          if ∀ t : Fin (2 * p), 2 ≤ (Finset.univ.filter fun s ↦ canonMap f s = canonMap f t).card
          then K ^ (2 * p) else 0 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_))
    rw [norm_mul, norm_prod]; simp_rw [norm_conjIf]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_prod_conjIf_le hindep hmeas hmean hmom sgn f)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine hstep1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := canonMap) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber (φ : Fin (2 * p) → Fin (2 * p)) :
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
          (∏ t : Fin (2 * p), ‖a (f t)‖) *
            (if ∀ t : Fin (2 * p),
                2 ≤ (Finset.univ.filter fun s ↦ canonMap f s = canonMap f t).card
             then K ^ (2 * p) else 0) ≤
        K ^ (2 * p) * (∑ i : ι, ‖a i‖ ^ 2) ^ p := by
    by_cases hgood : ∀ t : Fin (2 * p), 2 ≤ (Finset.univ.filter fun s ↦ φ s = φ t).card
    · have hrew :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
              (∏ t : Fin (2 * p), ‖a (f t)‖) *
                (if ∀ t : Fin (2 * p),
                    2 ≤ (Finset.univ.filter fun s ↦ canonMap f s = canonMap f t).card
                 then K ^ (2 * p) else 0) =
            K ^ (2 * p) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
                ∏ t : Fin (2 * p), ‖a (f t)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hcf : canonMap f = φ := (Finset.mem_filter.mp hf).2
        simp [hcf, hgood, mul_comm]
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _)
      let R : Finset (Fin (2 * p)) := Finset.univ.image φ
      let mult : Fin (2 * p) → ℕ := fun r ↦ (Finset.univ.filter fun t ↦ φ t = r).card
      have hsum_mult : ∑ r ∈ R, mult r = 2 * p := by
        have h := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := R)
          (fun t _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ t))
        simpa [mult] using h.symm
      have hinj :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
              ∏ t : Fin (2 * p), ‖a (f t)‖ ≤
            ∑ g : R → ι, ∏ r : R, ‖a (g r)‖ ^ mult r.val := by
        refine sum_canonMap_fiber_le φ _ (fun g ↦ ∏ r : R, ‖a (g r)‖ ^ mult r.val)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) ?_
        intro f hcf
        rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := R)
          (fun t _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ t)), ← Finset.prod_coe_sort]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hcongr : ∏ t ∈ Finset.univ.filter (fun t ↦ φ t = r.val), ‖a (f t)‖ =
            ∏ _ ∈ Finset.univ.filter (fun t ↦ φ t = r.val), ‖a (f r.val)‖ := by
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          rw [← canonMap_apply_eq f t, hcf, (Finset.mem_filter.mp ht).2]
        rw [hcongr, Finset.prod_const]
      let s : ℝ := Real.sqrt (∑ i : ι, ‖a i‖ ^ 2)
      have hs_sq : s ^ (2 * p) = (∑ i : ι, ‖a i‖ ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
              ∏ t : Fin (2 * p), ‖a (f t)‖
          ≤ ∑ g : R → ι, ∏ r : R, ‖a (g r)‖ ^ mult r.val := hinj
        _ = ∏ r : R, ∑ i : ι, ‖a i‖ ^ mult r.val :=
            (Fintype.prod_sum (fun (r : R) (i : ι) ↦ ‖a i‖ ^ mult r.val)).symm
        _ = ∏ r ∈ R, ∑ i : ι, ‖a i‖ ^ mult r :=
            Finset.prod_coe_sort R (fun r ↦ ∑ i : ι, ‖a i‖ ^ mult r)
        _ ≤ ∏ r ∈ R, s ^ mult r := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              pow_nonneg (norm_nonneg _) _) fun r hr ↦ ?_
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
            exact sum_pow_le_sqrt_sum_sq_pow (fun _ ↦ norm_nonneg _) (hgood t)
        _ = s ^ (∑ r ∈ R, mult r) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = (∑ i : ι, ‖a i‖ ^ 2) ^ p := by rw [hsum_mult, hs_sq]
    · have hzero :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ canonMap f = φ),
              (∏ t : Fin (2 * p), ‖a (f t)‖) *
                (if ∀ t : Fin (2 * p),
                    2 ≤ (Finset.univ.filter fun s ↦ canonMap f s = canonMap f t).card
                 then K ^ (2 * p) else 0) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          have hcf : canonMap f = φ := (Finset.mem_filter.mp hf).2
          simp only [hcf, hgood, ↓reduceIte, mul_zero]
      rw [hzero]
      exact mul_nonneg (pow_nonneg hK _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  refine (Finset.sum_le_sum fun φ _ ↦ hfiber φ).trans_eq ?_
  rw [sum_const_fin_fun]
  push_cast; ring

private def pairToFinEquiv (p : ℕ) (ι : Type*) : (Fin (2 * p) → ι × ι) ≃ (Fin (4 * p) → ι) where
  toFun h s := if s.val % 2 = 0 then (h ⟨s.val / 2, by omega⟩).1 else (h ⟨s.val / 2, by omega⟩).2
  invFun f t := (f ⟨2 * t.val, by omega⟩, f ⟨2 * t.val + 1, by omega⟩)
  left_inv h := by
    funext t
    have h1 : (2 * t.val) % 2 = 0 := by omega
    have h3 : (2 * t.val) / 2 = t.val := by omega
    have h4 : (2 * t.val + 1) / 2 = t.val := by omega
    ext <;> simp [h1, h3, h4]
  right_inv f := by
    funext s
    by_cases hs : s.val % 2 = 0
    · simp only [hs, ↓reduceIte]; exact congrArg f (Fin.ext (by dsimp; omega))
    · simp only [hs, ↓reduceIte]; exact congrArg f (Fin.ext (by dsimp; omega))

private lemma prod_fin_four_mul_eq {p : ℕ} (F : Fin (4 * p) → ℂ) :
    ∏ s : Fin (4 * p), F s =
      ∏ t : Fin (2 * p), (F ⟨2 * t.val, by omega⟩ * F ⟨2 * t.val + 1, by omega⟩) := by
  let ev : Finset (Fin (4 * p)) := Finset.univ.filter fun s ↦ s.val % 2 = 0
  let od : Finset (Fin (4 * p)) := Finset.univ.filter fun s ↦ s.val % 2 ≠ 0
  have hdisj : Disjoint ev od := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : ev ∪ od = Finset.univ := by
    ext s; simp only [ev, od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  let eEven : Fin (2 * p) ↪ Fin (4 * p) :=
    ⟨fun t ↦ ⟨2 * t.val, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let eOdd : Fin (2 * p) ↪ Fin (4 * p) :=
    ⟨fun t ↦ ⟨2 * t.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hev : ev = Finset.univ.map eEven := by
    ext ⟨k, hk⟩
    simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨k / 2, by omega⟩, Fin.ext (show 2 * (k / 2) = k by omega)⟩,
      fun ⟨⟨j, hj⟩, h⟩ ↦ by have : 2 * j = k := Fin.mk.inj h; omega⟩
  have hod : od = Finset.univ.map eOdd := by
    ext ⟨k, hk⟩
    simp only [od, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨k / 2, by omega⟩, Fin.ext (show 2 * (k / 2) + 1 = k by omega)⟩,
      fun ⟨⟨j, hj⟩, h⟩ ↦ by have : 2 * j + 1 = k := Fin.mk.inj h; omega⟩
  rw [← hunion, Finset.prod_union hdisj, hev, hod, Finset.prod_map, Finset.prod_map,
    ← Finset.prod_mul_distrib]
  rfl

private lemma card_parity_filter_eq {p : ℕ} (P : Fin (4 * p) → Prop) [DecidablePred P]
    (b : ℕ) (hb : b < 2) :
    ((Finset.univ.filter P).filter fun s : Fin (4 * p) ↦ s.val % 2 = b).card =
      (Finset.univ.filter fun t : Fin (2 * p) ↦ P ⟨2 * t.val + b, by omega⟩).card := by
  refine Finset.card_bij (fun s _ ↦ ⟨s.val / 2, by omega⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have hEq : (⟨2 * (s.val / 2) + b, by omega⟩ : Fin (4 * p)) = s := Fin.ext (by dsimp; omega)
    rw [hEq]; exact hs.1
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [Finset.mem_filter] at hs₁ hs₂
    have hv := congrArg Fin.val hEq; dsimp at hv
    exact Fin.ext (by omega)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨⟨2 * t.val + b, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht, by omega⟩

/-- **High-moment off-diagonal quadratic large-deviation inequality.** For mutually independent
centered complex random variables `X_i` with moments bounded by `K^m` (`2 ≤ m ≤ 4p`),
`E[|offDiagQuadForm B X|^{2p}] ≤ (4p K)^{4p} (∑_{j ≠ k} |B_{jk}|^2)^p`. -/
theorem integral_norm_offDiagQuadForm_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {K : ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (p : ℕ) (hLp : ∀ i, MemLp (X i) ((4 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K)
    (hmom : ∀ i, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖X i ω‖ ^ m ∂P ≤ K ^ m)
    (B : Matrix ι ι ℂ) :
    ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P ≤
      ((4 * p : ℝ) * K) ^ (4 * p) *
        (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖B j k‖ ^ 2) ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  let F2 : ℝ := ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖B j k‖ ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hF2 : F2 = 0
  · have hB0 : ∀ j : ι, ∀ k ∈ Finset.univ.erase j, B j k = 0 := by
      intro j k hk
      have h1 : ∑ k' ∈ Finset.univ.erase j, ‖B j k'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hF2 j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 k hk))
    have hq0 (ω : Ω) : offDiagQuadForm B X ω = 0 := by
      rw [offDiagQuadForm_def]
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by simp [hB0 j k hk]
    simp_rw [hq0, norm_zero, zero_pow (by omega : 2 * p ≠ 0), integral_zero]
    exact mul_nonneg (pow_nonneg (mul_nonneg (by positivity) hK) _) (pow_nonneg hF2_nn _)
  have hF2_pos : 0 < F2 := lt_of_le_of_ne hF2_nn (Ne.symm hF2)
  let Fnorm : ℝ := Real.sqrt F2
  have hFnorm_pos : 0 < Fnorm := Real.sqrt_pos.mpr hF2_pos
  have hFnorm_pow : Fnorm ^ (2 * p) = F2 ^ p := by rw [pow_mul, Real.sq_sqrt hF2_nn]
  let B' : ι → ι → ℂ := fun j k ↦ if j = k then 0 else B j k
  have hF2_eq : ∑ j : ι, ∑ k : ι, ‖B' j k‖ ^ 2 = F2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖B' j k‖ ^ 2) (Finset.mem_univ j)]
    simp only [B', ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
  have hoff_eq (ω : Ω) :
      offDiagQuadForm B X ω = ∑ jk : ι × ι, B' jk.1 jk.2 * (star (X jk.1 ω) * X jk.2 ω) := by
    rw [offDiagQuadForm_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [B', ↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [(Finset.mem_erase.mp hk).1.symm, ↓reduceIte]; ring
  have h4p : 1 ≤ 4 * p := by omega
  let u₀ : Fin (2 * p) → Fin (4 * p) := fun t ↦ ⟨2 * t.val, by omega⟩
  let w₀ : Fin (2 * p) → Fin (4 * p) := fun t ↦ ⟨2 * t.val + 1, by omega⟩
  let sgnQ : Fin (4 * p) → Bool := fun s ↦
    if s.val % 2 = 0 then !(decide (s.val / 2 < p)) else decide (s.val / 2 < p)
  have hterm_int (f : Fin (4 * p) → ι) :
      Integrable (fun ω ↦
        (∏ t : Fin (2 * p), conjIf (decide (t.val < p)) (B' (f (u₀ t)) (f (w₀ t)))) *
        (∏ s : Fin (4 * p), conjIf (sgnQ s) (X (f s) ω))) P := by
    refine Integrable.const_mul ?_ _
    refine integrable_fin_prod_of_memLp h4p fun s ↦ ?_
    exact (hLp (f s)).mono ((measurable_conjIf (sgnQ s)).comp (hmeas (f s))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp [norm_conjIf])
  have hexpand (ω : Ω) :
      ((‖offDiagQuadForm B X ω‖ ^ (2 * p) : ℝ) : ℂ) =
        ∑ f : Fin (4 * p) → ι,
          (∏ t : Fin (2 * p), conjIf (decide (t.val < p)) (B' (f (u₀ t)) (f (w₀ t)))) *
            (∏ s : Fin (4 * p), conjIf (sgnQ s) (X (f s) ω)) := by
    rw [hoff_eq, ofReal_norm_pow_two_mul]
    simp_rw [conjIf_sum, conjIf_mul, conjIf_star]
    rw [Fintype.prod_sum, ← Equiv.sum_comp (pairToFinEquiv p ι).symm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_fin_four_mul_eq]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : (2 * t.val) % 2 = 0 := by omega
    have h3 : (2 * t.val) / 2 = t.val := by omega
    have h4 : (2 * t.val + 1) / 2 = t.val := by omega
    simp [pairToFinEquiv, sgnQ, h1, h3, h4]
  have hint_eq :
      ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P =
        (∑ f : Fin (4 * p) → ι,
          (∏ t : Fin (2 * p), conjIf (decide (t.val < p)) (B' (f (u₀ t)) (f (w₀ t)))) *
            ∫ ω, ∏ s : Fin (4 * p), conjIf (sgnQ s) (X (f s) ω) ∂P).re := by
    have hre : ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P =
        (∫ ω, ((‖offDiagQuadForm B X ω‖ ^ (2 * p) : ℝ) : ℂ) ∂P).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [hre]; simp_rw [hexpand]
    rw [integral_finsetSum _ fun f _ ↦ hterm_int f]
    congr 1; exact Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
  rw [hint_eq]
  have hstep1 :
      (∑ f : Fin (4 * p) → ι,
          (∏ t : Fin (2 * p), conjIf (decide (t.val < p)) (B' (f (u₀ t)) (f (w₀ t)))) *
            ∫ ω, ∏ s : Fin (4 * p), conjIf (sgnQ s) (X (f s) ω) ∂P).re ≤
        ∑ f : Fin (4 * p) → ι, (∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖) *
          if ∀ s : Fin (4 * p), 2 ≤ (Finset.univ.filter fun r ↦ canonMap f r = canonMap f s).card
          then K ^ (4 * p) else 0 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_))
    rw [norm_mul, norm_prod]; simp_rw [norm_conjIf]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_prod_conjIf_le hindep hmeas hmean hmom sgnQ f)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine hstep1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := canonMap) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber (φ : Fin (4 * p) → Fin (4 * p)) :
      ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
          (∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖) *
            (if ∀ s : Fin (4 * p),
                2 ≤ (Finset.univ.filter fun r ↦ canonMap f r = canonMap f s).card
             then K ^ (4 * p) else 0) ≤
        K ^ (4 * p) * F2 ^ p := by
    by_cases hgood :
        (∀ s : Fin (4 * p), 2 ≤ (Finset.univ.filter fun r ↦ φ r = φ s).card) ∧
          (∀ t : Fin (2 * p), φ (u₀ t) ≠ φ (w₀ t))
    · rcases hgood with ⟨hdeg2, hloop⟩
      have hrew :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
              (∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖) *
                (if ∀ s : Fin (4 * p),
                    2 ≤ (Finset.univ.filter fun r ↦ canonMap f r = canonMap f s).card
                 then K ^ (4 * p) else 0) =
            K ^ (4 * p) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
                ∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hcf : canonMap f = φ := (Finset.mem_filter.mp hf).2
        simp [hcf, hdeg2, mul_comm]
      rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _)
      let R : Finset (Fin (4 * p)) := Finset.univ.image φ
      let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
      let uG : Fin (2 * p) → Fin R.card := fun t ↦
        eR ⟨φ (u₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
      let wG : Fin (2 * p) → Fin R.card := fun t ↦
        eR ⟨φ (w₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
      let A₀ : ι → ι → ℝ := fun j k ↦ ‖B' j k‖ / Fnorm
      have hA₀_nn (j k : ι) : 0 ≤ A₀ j k := div_nonneg (norm_nonneg _) hFnorm_pos.le
      have hA₀_frob : ∑ j : ι, ∑ k : ι, A₀ j k ^ 2 ≤ 1 := by
        have hsum : ∑ j : ι, ∑ k : ι, A₀ j k ^ 2 = (∑ j : ι, ∑ k : ι, ‖B' j k‖ ^ 2) / F2 := by
          simp_rw [A₀, Fnorm, div_pow, Real.sq_sqrt hF2_nn, ← Finset.sum_div]
        rw [hsum, hF2_eq, div_self hF2]
      have hgraph :
          ∑ g : Fin R.card → ι,
              (∏ _ : Fin R.card, (1 : ℝ)) * (∏ t : Fin (2 * p), A₀ (g (uG t)) (g (wG t))) ≤ 1 := by
        refine graph_frobenius_sum_le R.card Finset.univ uG wG (fun _ ↦ A₀)
          (fun _ _ ↦ 1) (fun _ ↦ 2) ?_ (fun _ _ ↦ hA₀_nn) (fun _ _ ↦ hA₀_frob)
          (fun _ _ ↦ zero_le_one) ?_ (fun _ ↦ Or.inr (Or.inr ⟨rfl, fun _ ↦ le_rfl⟩))
        · intro t _ hEq; exact hloop t (congrArg Subtype.val (eR.injective hEq))
        · intro v
          let r : R := eR.symm v
          obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp r.property
          have hd : Disjoint
              ((Finset.univ.filter fun s : Fin (4 * p) ↦ φ s = r.val).filter fun s ↦ s.val % 2 = 0)
              ((Finset.univ.filter fun s : Fin (4 * p) ↦ φ s = r.val).filter fun s ↦ s.val % 2 =
                  1) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
          have hu :
              ((Finset.univ.filter fun s : Fin (4 * p) ↦ φ s = r.val).filter fun s ↦ s.val % 2 =
                  0) ∪
              ((Finset.univ.filter fun s : Fin (4 * p) ↦ φ s = r.val).filter fun s ↦ s.val % 2 =
                  1) =
                Finset.univ.filter fun s : Fin (4 * p) ↦ φ s = r.val := by
            ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hcard0 := card_parity_filter_eq (fun s : Fin (4 * p) ↦ φ s = r.val) 0 (by omega)
          have hcard1 := card_parity_filter_eq (fun s : Fin (4 * p) ↦ φ s = r.val) 1 (by omega)
          have hu_eq : (Finset.univ.filter fun t : Fin (2 * p) ↦ φ ⟨2 * t.val + 0, by omega⟩ =
              r.val) =
              Finset.univ.filter fun t : Fin (2 * p) ↦ uG t = v := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uG,
              ← eR.eq_symm_apply, Subtype.ext_iff]; rfl
          have hw_eq : (Finset.univ.filter fun t : Fin (2 * p) ↦ φ ⟨2 * t.val + 1, by omega⟩ =
              r.val) =
              Finset.univ.filter fun t : Fin (2 * p) ↦ wG t = v := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, wG,
              ← eR.eq_symm_apply, Subtype.ext_iff]; rfl
          rw [← hu_eq, ← hw_eq, ← hcard0, ← hcard1, ← Finset.card_union_of_disjoint hd, hu, ← hs₀]
          exact hdeg2 s₀
      have hinj :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
              ∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖ ≤
            ∑ g : R → ι, ∏ t : Fin (2 * p),
              ‖B' (g ⟨φ (u₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)
                (g ⟨φ (w₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)‖ := by
        refine sum_canonMap_fiber_le φ _ _
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun f hcf ↦
            Finset.prod_congr rfl fun t _ ↦ by
              rw [← canonMap_apply_eq f (u₀ t), ← canonMap_apply_eq f (w₀ t), hcf]
      have hscale :
          ∑ g : R → ι, ∏ t : Fin (2 * p),
              ‖B' (g ⟨φ (u₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)
                (g ⟨φ (w₀ t), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)‖ =
            Fnorm ^ (2 * p) * ∑ g : Fin R.card → ι,
              (∏ _ : Fin R.card, (1 : ℝ)) * (∏ t : Fin (2 * p), A₀ (g (uG t)) (g (wG t))) := by
        rw [Finset.mul_sum]
        let eFun : (Fin R.card → ι) ≃ (R → ι) := Equiv.arrowCongr eR.symm (Equiv.refl ι)
        rw [← Equiv.sum_comp eFun]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hcomp (r : R) : eFun g r = g (eR r) := rfl
        simp only [hcomp, Finset.prod_const_one, one_mul, uG, wG, A₀, Finset.prod_div_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        field_simp [hFnorm_pos.ne']
      calc ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
              ∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖
          ≤ Fnorm ^ (2 * p) * ∑ g : Fin R.card → ι,
              (∏ _ : Fin R.card, (1 : ℝ)) * (∏ t : Fin (2 * p), A₀ (g (uG t)) (g (wG t))) :=
            hinj.trans_eq hscale
        _ ≤ Fnorm ^ (2 * p) * 1 := mul_le_mul_of_nonneg_left hgraph (pow_nonneg hFnorm_pos.le _)
        _ = F2 ^ p := by rw [mul_one, hFnorm_pow]
    · have hzero :
          ∑ f ∈ Finset.univ.filter (fun f : Fin (4 * p) → ι ↦ canonMap f = φ),
              (∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖) *
                (if ∀ s : Fin (4 * p),
                    2 ≤ (Finset.univ.filter fun r ↦ canonMap f r = canonMap f s).card
                 then K ^ (4 * p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        have hcf : canonMap f = φ := (Finset.mem_filter.mp hf).2
        by_cases hdeg2 : ∀ s : Fin (4 * p), 2 ≤ (Finset.univ.filter fun r ↦ φ r = φ s).card
        · have hnotloop : ¬ ∀ t : Fin (2 * p), φ (u₀ t) ≠ φ (w₀ t) := fun h ↦ hgood ⟨hdeg2, h⟩
          push Not at hnotloop
          obtain ⟨t₀, ht₀⟩ := hnotloop
          have hfeq : f (u₀ t₀) = f (w₀ t₀) := (canonMap_eq_iff f _ _).mp (by rw [hcf]; exact ht₀)
          have hprod0 : ∏ t : Fin (2 * p), ‖B' (f (u₀ t)) (f (w₀ t))‖ = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [B', hfeq])
          rw [hprod0, zero_mul]
        · simp only [hcf, hdeg2, ↓reduceIte, mul_zero]
      rw [hzero]
      exact mul_nonneg (pow_nonneg hK _) (pow_nonneg hF2_nn _)
  refine (Finset.sum_le_sum fun φ _ ↦ hfiber φ).trans_eq ?_
  rw [sum_const_fin_fun]
  push_cast; ring

private def embedBilinear {ι₁ ι₂ : Type*} (B : ι₁ → ι₂ → ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl j, Sum.inr k => B j k
    | _, _ => 0

private lemma offDiagQuadForm_embedBilinear {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (B : ι₁ → ι₂ → ℂ) (X : ι₁ → Ω → ℂ) (Y : ι₂ → Ω → ℂ) (ω : Ω) :
    offDiagQuadForm (embedBilinear B) (Sum.elim X Y) ω =
      ∑ j : ι₁, ∑ k : ι₂, star (X j ω) * B j k * Y k ω := by
  rw [offDiagQuadForm_def, Fintype.sum_sum_type]
  have hr : ∑ k : ι₂, ∑ b ∈ Finset.univ.erase (Sum.inr k : ι₁ ⊕ ι₂),
      star (Sum.elim X Y (Sum.inr k) ω) * embedBilinear B (Sum.inr k) b *
        Sum.elim X Y b ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ by cases b <;> simp [embedBilinear]
  rw [hr, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd := Finset.add_sum_erase Finset.univ (fun b : ι₁ ⊕ ι₂ ↦
    star (Sum.elim X Y (Sum.inl j) ω) * embedBilinear B (Sum.inl j) b * Sum.elim X Y b ω)
    (Finset.mem_univ (Sum.inl j))
  rw [show star (Sum.elim X Y (Sum.inl j) ω) * embedBilinear B (Sum.inl j) (Sum.inl j) *
    Sum.elim X Y (Sum.inl j) ω = 0 by simp [embedBilinear], zero_add] at hadd
  rw [hadd, Fintype.sum_sum_type, Finset.sum_eq_zero fun _ _ ↦ by simp [embedBilinear], zero_add]
  rfl

private lemma sum_norm_sq_embedBilinear {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (B : ι₁ → ι₂ → ℂ) :
    ∑ a : ι₁ ⊕ ι₂, ∑ b ∈ Finset.univ.erase a, ‖embedBilinear B a b‖ ^ 2 =
      ∑ j : ι₁, ∑ k : ι₂, ‖B j k‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  have hr : ∑ k : ι₂, ∑ b ∈ Finset.univ.erase (Sum.inr k : ι₁ ⊕ ι₂),
      ‖embedBilinear B (Sum.inr k) b‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ by cases b <;> simp [embedBilinear]
  rw [hr, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd := Finset.add_sum_erase Finset.univ
    (fun b : ι₁ ⊕ ι₂ ↦ ‖embedBilinear B (Sum.inl j) b‖ ^ 2) (Finset.mem_univ (Sum.inl j))
  rw [show ‖embedBilinear B (Sum.inl j) (Sum.inl j)‖ ^ 2 = 0 by simp [embedBilinear], zero_add]
    at hadd
  rw [hadd, Fintype.sum_sum_type, Finset.sum_eq_zero fun _ _ ↦ by simp [embedBilinear], zero_add]
  rfl

/-- **High-moment bilinear large-deviation inequality.** For jointly mutually independent centered
complex vectors `X : ι₁ → Ω → ℂ` and `Y : ι₂ → Ω → ℂ` with moments bounded by `K^m`
(`2 ≤ m ≤ 4p`), `E[|∑_{j,k} star(X_j) B_{jk} Y_k|^{2p}] ≤ (4p K)^{4p} (∑_{j,k} |B_{jk}|^2)^p`. -/
theorem integral_norm_bilinearForm_pow_two_mul_le {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι₁ → Ω → ℂ} {Y : ι₂ → Ω → ℂ} {K : ℝ}
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hmeasX : ∀ j, Measurable (X j)) (hmeasY : ∀ k, Measurable (Y k))
    (hmeanX : ∀ j, ∫ ω, X j ω ∂P = 0) (hmeanY : ∀ k, ∫ ω, Y k ω ∂P = 0)
    (p : ℕ) (hLpX : ∀ j, MemLp (X j) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hLpY : ∀ k, MemLp (Y k) ((4 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K)
    (hmomX : ∀ j, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖X j ω‖ ^ m ∂P ≤ K ^ m)
    (hmomY : ∀ k, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖Y k ω‖ ^ m ∂P ≤ K ^ m)
    (B : ι₁ → ι₂ → ℂ) :
    ∫ ω, ‖∑ j : ι₁, ∑ k : ι₂, star (X j ω) * B j k * Y k ω‖ ^ (2 * p) ∂P ≤
      ((4 * p : ℝ) * K) ^ (4 * p) * (∑ j : ι₁, ∑ k : ι₂, ‖B j k‖ ^ 2) ^ p := by
  classical
  simpa only [offDiagQuadForm_embedBilinear, sum_norm_sq_embedBilinear] using
    integral_norm_offDiagQuadForm_pow_two_mul_le hindep
      (fun a ↦ by cases a <;> [exact hmeasX _; exact hmeasY _])
      (fun a ↦ by cases a <;> [exact hmeanX _; exact hmeanY _])
      p (fun a ↦ by cases a <;> [exact hLpX _; exact hLpY _]) hK
      (fun a ↦ by cases a <;> [exact hmomX _; exact hmomY _]) (embedBilinear B)

end HighMomentLDI

/-! ### Conditional disintegration Markov tail bounds -/

section Disintegration

/-- **Tonelli--Fubini disintegration bound for independent random variables.** If `X` and `Y` are
independent and every fiber `{ω | (X ω, y) ∈ S}` has probability at most `c`, then
`P.real {ω | (X ω, Y ω) ∈ S} ≤ c`. -/
theorem measureReal_indepFun_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) {S : Set (α × β)} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ y : β, P.real {ω | (X ω, y) ∈ S} ≤ c) :
    P.real {ω | (X ω, Y ω) ∈ S} ≤ c := by
  have hle_enn : P {ω | (X ω, Y ω) ∈ S} ≤ ENNReal.ofReal c := by
    have hpre : {ω | (X ω, Y ω) ∈ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS,
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prod_apply_symm hS]
    calc ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' S) ∂(P.map Y)
        ≤ ∫⁻ _, ENNReal.ofReal c ∂(P.map Y) := by
          refine lintegral_mono fun y ↦ ?_
          have hSy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S) :=
            hS.preimage (measurable_id.prodMk measurable_const)
          rw [Measure.map_apply hX hSy]
          have hpre' : X ⁻¹' ((fun x ↦ (x, y)) ⁻¹' S) = {ω | (X ω, y) ∈ S} := rfl
          rw [hpre', ← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (hslice y)
      _ = ENNReal.ofReal c := by simp
  calc P.real {ω | (X ω, Y ω) ∈ S}
      = (P {ω | (X ω, Y ω) ∈ S}).toReal := rfl
    _ ≤ (ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = c := ENNReal.toReal_ofReal hc

private lemma measureReal_gt_le_of_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} {p : ℕ}
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * p)) P)
    {t M : ℝ} (ht : 0 < t) (hM : ∫ ω, ‖f ω‖ ^ (2 * p) ∂P ≤ M) :
    P.real {ω | t < ‖f ω‖} ≤ M / t ^ (2 * p) := by
  have htp : 0 < t ^ (2 * p) := pow_pos ht _
  have hsub : {ω | t < ‖f ω‖} ⊆ {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} := fun ω hω ↦
    pow_le_pow_left₀ ht.le (le_of_lt hω) _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (f ω)) (2 * p)) hint (t ^ (2 * p))
  have hmeas_ge : P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} ≤ M / t ^ (2 * p) := by
    rw [le_div_iff₀' htp]; exact hmarkov.trans hM
  exact (measureReal_mono hsub).trans hmeas_ge

/-- **Conditional linear LDI tail bound.** For a measurable random coefficient vector `a`
independent of the centered noise vector `X`, the self-normalized linear form satisfies the
Markov `2p`-moment tail bound uniformly over all `t > 0`. -/
theorem measureReal_norm_sum_mul_gt_le_of_indepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {a : Ω → ι → ℂ}
    {K t : ℝ} (hindep : iIndepFun X P) (hmeasX : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeasA : Measurable a)
    (hXa : IndepFun (fun ω i ↦ X i ω) a P)
    (p : ℕ) (hp : 1 ≤ p) (hLp : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K) (ht : 0 < t)
    (hmom : ∀ i, ∀ m, 2 ≤ m → m ≤ 2 * p → ∫ ω, ‖X i ω‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t * Real.sqrt (∑ i : ι, ‖a ω i‖ ^ 2) < ‖∑ i : ι, a ω i * X i ω‖} ≤
      ((2 * p : ℝ) * K / t) ^ (2 * p) := by
  let S : Set ((ι → ℂ) × (ι → ℂ)) :=
    {xa | t * Real.sqrt (∑ i : ι, ‖xa.2 i‖ ^ 2) < ‖∑ i : ι, xa.2 i * xa.1 i‖}
  have hS : MeasurableSet S := by
    refine measurableSet_lt ?_ ?_
    · exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2))
    · exact (Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply i).comp measurable_fst)).norm
  refine measureReal_indepFun_le (Measurable.of_eval hmeasX) hmeasA hXa hS
    (pow_nonneg (div_nonneg (mul_nonneg (by positivity) hK) ht.le) _) fun y ↦ ?_
  let s : ℝ := Real.sqrt (∑ i : ι, ‖y i‖ ^ 2)
  by_cases hs : s = 0
  · have hy0 (i : ι) : y i = 0 := by
      have hsum0 : ∑ j : ι, ‖y j‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
    have hempty : {ω | ((fun i ↦ X i ω), y) ∈ S} = ∅ := by ext ω; simp [S, hy0]
    rw [hempty, measureReal_empty]
    exact pow_nonneg (div_nonneg (mul_nonneg (by positivity) hK) ht.le) _
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have hsum_Lp : MemLp (fun ω ↦ ∑ i : ι, y i * X i ω) ((2 * p : ℕ) : ℝ≥0∞) P :=
      memLp_finsetSum _ fun i _ ↦ (hLp i).const_mul (y i)
    have hsum_int : Integrable (fun ω ↦ ‖∑ i : ι, y i * X i ω‖ ^ (2 * p)) P :=
      hsum_Lp.integrable_norm_pow (by positivity)
    have hmom_bd := integral_norm_sum_mul_pow_two_mul_le hindep hmeasX hmean p hLp hK hmom y
    have hts_pow : (t * s) ^ (2 * p) = t ^ (2 * p) * (∑ i : ι, ‖y i‖ ^ 2) ^ p := by
      rw [mul_pow]; congr 1; dsimp [s]
      rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hmark := measureReal_gt_le_of_integral_pow_le hsum_int (mul_pos ht hs_pos) hmom_bd
    refine hmark.trans_eq ?_
    rw [hts_pow, div_pow]
    have hsp : (∑ i : ι, ‖y i‖ ^ 2) ^ p ≠ 0 := by
      have h1 : 0 < ∑ i : ι, ‖y i‖ ^ 2 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact sq_pos_of_pos hs_pos
      exact (pow_pos h1 p).ne'
    field_simp [ht.ne', hsp]

/-- **Conditional off-diagonal quadratic LDI tail bound.** For a measurable random matrix `B`
independent of `X`, the self-normalized off-diagonal quadratic form satisfies the `2p`-moment tail
bound uniformly over all `t > 0`. -/
theorem measureReal_norm_offDiagQuadForm_gt_le_of_indepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ}
    {B : Ω → Matrix ι ι ℂ} {K t : ℝ}
    (hindep : iIndepFun X P) (hmeasX : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeasB : Measurable B)
    (hXB : IndepFun (fun ω i ↦ X i ω) B P)
    (p : ℕ) (hp : 1 ≤ p) (hLp : ∀ i, MemLp (X i) ((4 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K) (ht : 0 < t)
    (hmom : ∀ i, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖X i ω‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t * Real.sqrt (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖B ω j k‖ ^ 2) <
        ‖offDiagQuadForm (B ω) X ω‖} ≤
      (((4 * p : ℝ) * K) ^ 2 / t) ^ (2 * p) := by
  let S : Set ((ι → ℂ) × Matrix ι ι ℂ) :=
    {xB | t * Real.sqrt (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖xB.2 j k‖ ^ 2) <
      ‖∑ j : ι, ∑ k ∈ Finset.univ.erase j, star (xB.1 j) * xB.2 j k * xB.1 k‖}
  have hS : MeasurableSet S := by
    refine measurableSet_lt ?_ ?_
    · exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
          ((@Matrix.measurable_apply _ _ ℂ _ j k).comp measurable_snd).norm.pow_const 2))
    · exact (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
        ((Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp measurable_fst)).mul
          ((@Matrix.measurable_apply _ _ ℂ _ j k).comp measurable_snd)).mul
            ((measurable_pi_apply k).comp measurable_fst)).norm
  simp_rw [offDiagQuadForm_def]
  refine measureReal_indepFun_le (Measurable.of_eval hmeasX) hmeasB hXB hS
    (pow_nonneg (div_nonneg (sq_nonneg _) ht.le) _) fun M ↦ ?_
  let F2 : ℝ := ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖M j k‖ ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let s : ℝ := Real.sqrt F2
  by_cases hs : s = 0
  · have hM0 : ∀ j : ι, ∀ k ∈ Finset.univ.erase j, M j k = 0 := by
      intro j k hk
      have h1 : ∑ k' ∈ Finset.univ.erase j, ‖M j k'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
          ((Real.sqrt_eq_zero hF2_nn).mp hs) j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 k hk))
    have hempty : {ω | ((fun i ↦ X i ω), M) ∈ S} = ∅ := by
      ext ω; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by simp [hM0 j k hk]]
      simp [mul_nonneg ht.le (Real.sqrt_nonneg _)]
    rw [hempty, measureReal_empty]; exact pow_nonneg (div_nonneg (sq_nonneg _) ht.le) _
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    let C : ℝ := ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖M j k‖
    have hq_int : Integrable (fun ω ↦ ‖offDiagQuadForm M X ω‖ ^ (2 * p)) P := by
      have hdom : Integrable
          (fun ω ↦ (C * (Fintype.card ι : ℝ)) ^ (2 * p) * ∑ i : ι, ‖X i ω‖ ^ (4 * p)) P :=
        (integrable_finsetSum _ fun i _ ↦ (hLp i).integrable_norm_pow (by positivity)).const_mul _
      have hmeasQ : Measurable (fun ω ↦ ‖offDiagQuadForm M X ω‖ ^ (2 * p)) := by
        simp_rw [offDiagQuadForm_def]
        exact ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
          ((Complex.continuous_conj.measurable.comp (hmeasX j)).mul measurable_const).mul
            (hmeasX k)).norm).pow_const (2 * p)
      refine hdom.mono' hmeasQ.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hq_le : ‖offDiagQuadForm M X ω‖ ≤ C * ∑ i : ι, ‖X i ω‖ ^ 2 := by
        rw [offDiagQuadForm_def]
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
        have hjk : ‖X j ω‖ * ‖X k ω‖ ≤ ∑ i : ι, ‖X i ω‖ ^ 2 := by
          have hj : ‖X j ω‖ ^ 2 ≤ ∑ i : ι, ‖X i ω‖ ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ ‖X i ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ j)
          have hk : ‖X k ω‖ ^ 2 ≤ ∑ i : ι, ‖X i ω‖ ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ ‖X i ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ k)
          nlinarith [sq_nonneg (‖X j ω‖ - ‖X k ω‖)]
        calc ‖X j ω‖ * ‖M j k‖ * ‖X k ω‖ = ‖M j k‖ * (‖X j ω‖ * ‖X k ω‖) := by ring
          _ ≤ ‖M j k‖ * ∑ i : ι, ‖X i ω‖ ^ 2 := mul_le_mul_of_nonneg_left hjk (norm_nonneg _)
      have hpow_sum : (∑ i : ι, ‖X i ω‖ ^ 2) ^ (2 * p) ≤
          (Fintype.card ι : ℝ) ^ (2 * p) * ∑ i : ι, ‖X i ω‖ ^ (4 * p) := by
        rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hemp | hne
        · simp [hemp, zero_pow (by omega : 2 * p ≠ 0)]
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖X i ω‖ ^ 2) hne
          have h1 : ∑ i : ι, ‖X i ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖X i₀ ω‖ ^ 2 :=
            (Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)).trans_eq (by simp)
          calc (∑ i : ι, ‖X i ω‖ ^ 2) ^ (2 * p)
              ≤ ((Fintype.card ι : ℝ) * ‖X i₀ ω‖ ^ 2) ^ (2 * p) :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1 _
            _ = (Fintype.card ι : ℝ) ^ (2 * p) * ‖X i₀ ω‖ ^ (4 * p) := by
                rw [mul_pow, ← pow_mul, show 2 * (2 * p) = 4 * p by ring]
            _ ≤ (Fintype.card ι : ℝ) ^ (2 * p) * ∑ i : ι, ‖X i ω‖ ^ (4 * p) :=
                mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i ↦ ‖X i ω‖ ^ (4 * p))
                  (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀)) (by positivity)
      calc ‖offDiagQuadForm M X ω‖ ^ (2 * p)
          ≤ (C * ∑ i : ι, ‖X i ω‖ ^ 2) ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hq_le _
        _ = C ^ (2 * p) * (∑ i : ι, ‖X i ω‖ ^ 2) ^ (2 * p) := mul_pow _ _ _
        _ ≤ C ^ (2 * p) * ((Fintype.card ι : ℝ) ^ (2 * p) * ∑ i : ι, ‖X i ω‖ ^ (4 * p)) :=
            mul_le_mul_of_nonneg_left hpow_sum (pow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _)
        _ = (C * (Fintype.card ι : ℝ)) ^ (2 * p) * ∑ i : ι, ‖X i ω‖ ^ (4 * p) := by
            rw [mul_pow, mul_assoc]
    have hmom_bd := integral_norm_offDiagQuadForm_pow_two_mul_le hindep hmeasX hmean p hLp hK hmom M
    have hts_pow : (t * s) ^ (2 * p) = t ^ (2 * p) * F2 ^ p := by
      rw [mul_pow]; congr 1; dsimp [s]; rw [pow_mul, Real.sq_sqrt hF2_nn]
    have hmark := measureReal_gt_le_of_integral_pow_le hq_int (mul_pos ht hs_pos) hmom_bd
    have hset_eq : {ω | ((fun i ↦ X i ω), M) ∈ S} = {ω | t * s < ‖offDiagQuadForm M X ω‖} := by
      ext ω; simp only [S, mem_ofPred_eq, offDiagQuadForm_def]; rfl
    rw [hset_eq]
    refine hmark.trans_eq ?_
    rw [show (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ‖M j k‖ ^ 2) = F2 from rfl,
      hts_pow, div_pow, ← pow_mul, show 2 * (2 * p) = 4 * p by ring]
    have hF2p : F2 ^ p ≠ 0 := by
      have h1 : 0 < F2 := by rw [← Real.sq_sqrt hF2_nn]; exact sq_pos_of_pos hs_pos
      exact (pow_pos h1 p).ne'
    field_simp [ht.ne', hF2p]

/-- **Conditional bilinear LDI tail bound.** For a measurable random matrix `B : Ω → ι₁ → ι₂ → ℂ`
independent of jointly mutually independent centered vectors `X` and `Y`, the self-normalized
bilinear form satisfies the `2p`-moment tail bound uniformly over all `t > 0`. -/
theorem measureReal_norm_bilinearForm_gt_le_of_indepFun {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι₁ → Ω → ℂ} {Y : ι₂ → Ω → ℂ} {B : Ω → ι₁ → ι₂ → ℂ} {K t : ℝ}
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hmeasX : ∀ j, Measurable (X j)) (hmeasY : ∀ k, Measurable (Y k))
    (hmeanX : ∀ j, ∫ ω, X j ω ∂P = 0) (hmeanY : ∀ k, ∫ ω, Y k ω ∂P = 0)
    (hmeasB : Measurable B) (hXYB : IndepFun (fun ω s ↦ Sum.elim X Y s ω) B P)
    (p : ℕ) (hp : 1 ≤ p) (hLpX : ∀ j, MemLp (X j) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hLpY : ∀ k, MemLp (Y k) ((4 * p : ℕ) : ℝ≥0∞) P) (hK : 0 ≤ K) (ht : 0 < t)
    (hmomX : ∀ j, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖X j ω‖ ^ m ∂P ≤ K ^ m)
    (hmomY : ∀ k, ∀ m, 2 ≤ m → m ≤ 4 * p → ∫ ω, ‖Y k ω‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t * Real.sqrt (∑ j : ι₁, ∑ k : ι₂, ‖B ω j k‖ ^ 2) <
        ‖∑ j : ι₁, ∑ k : ι₂, star (X j ω) * B ω j k * Y k ω‖} ≤
      (((4 * p : ℝ) * K) ^ 2 / t) ^ (2 * p) := by
  classical
  have hembed_meas : Measurable (embedBilinear (ι₁ := ι₁) (ι₂ := ι₂)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    cases i with
    | inl j₁ =>
      cases j with
      | inl _ => change Measurable fun _ ↦ (0 : ℂ); exact measurable_const
      | inr k₂ =>
        change Measurable fun c : ι₁ → ι₂ → ℂ ↦ c j₁ k₂
        exact (measurable_pi_apply k₂).comp (measurable_pi_apply j₁)
    | inr _ =>
      change Measurable fun _ ↦ (0 : ℂ); exact measurable_const
  have h1 := measureReal_norm_offDiagQuadForm_gt_le_of_indepFun
    (X := Sum.elim X Y) (B := embedBilinear ∘ B) hindep
    (fun a ↦ by cases a <;> [exact hmeasX _; exact hmeasY _])
    (fun a ↦ by cases a <;> [exact hmeanX _; exact hmeanY _])
    (hembed_meas.comp hmeasB) (hXYB.comp measurable_id hembed_meas) p hp
    (fun a ↦ by cases a <;> [exact hLpX _; exact hLpY _]) hK ht
    (fun a ↦ by cases a <;> [exact hmomX _; exact hmomY _])
  refine le_of_eq_of_le ?_ h1
  congr 1; ext ω
  simp only [mem_ofPred_eq, Function.comp_apply, offDiagQuadForm_embedBilinear,
    sum_norm_sq_embedBilinear]

end Disintegration

/-! ### Stochastic domination transfer and finite union-bound helpers -/

section StochDomHelpers

/-- Finite union bound for `measureReal`. -/
theorem iso_measureReal_biUnion_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Absorbing a nonnegative constant factor on the scale side of `IsAsymptoticallyDominated`. -/
theorem isAsymptoticallyDominated_of_const_mul {Ω ι : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {E : Type*} [SeminormedAddCommGroup E] {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {U : ∀ N, Set (ι N)} {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : IsAsymptoticallyDominated P U ξ (fun N u ω ↦ c * ζ N u ω))
    (hζ : ∀ N, 1 ≤ N → ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ξ ζ := by
  rw [isAsymptoticallyDominated_iff] at h ⊢; intro ε hε D hD
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε) D hD
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (c ^ (2 / ε))
  refine ⟨max 1 (max N₁ N₂), fun N hN u hu ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hc_le : c ≤ (N : ℝ) ^ (ε / 2) := by
    have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hpow := Real.rpow_le_rpow (by positivity)
      (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN2)).le (half_pos hε).le
    rwa [← Real.rpow_mul hc, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at hpow
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) u hu)
  simp only [mem_ofPred_eq] at hω ⊢
  have hprod : (N : ℝ) ^ (ε / 2) * (c * ζ N u ω) ≤ (N : ℝ) ^ ε * ζ N u ω := by
    rw [show (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by
      rw [← Real.rpow_add hN_pos, add_halves]]
    have := mul_le_mul_of_nonneg_right hc_le
      (mul_nonneg (Real.rpow_nonneg hN_pos.le (ε / 2)) (hζ N hN1 u hu ω))
    linarith
  exact hprod.trans_lt hω

/-- **Moment-to-stochastic-domination transfer.** Uniform even-order moment bounds
`E[‖ξ_N(u)‖^{2p}] ≤ C_p ζ_N(u)^{2p}` for all `p ≥ 1` imply `ξ ≺ ζ`. -/
theorem isAsymptoticallyDominated_of_moment_bound {Ω ι : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {U : ∀ N, Set (ι N)}
    {ξ : ∀ N, ι N → Ω N → ℂ} {ζ : ∀ N, ι N → ℝ}
    (hζ : ∀ N, 1 ≤ N → ∀ u ∈ U N, 0 ≤ ζ N u)
    (hmom : ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
      Integrable (fun ω ↦ ‖ξ N u ω‖ ^ (2 * p)) (P N) ∧
      ∫ ω, ‖ξ N u ω‖ ^ (2 * p) ∂(P N) ≤ C * (ζ N u) ^ (2 * p)) :
    IsAsymptoticallyDominated P U ξ (fun N u _ ↦ ζ N u) := by
  rw [isAsymptoticallyDominated_iff]; intro ε hε D hD
  obtain ⟨p, hp_gt⟩ := exists_nat_gt ((D + 1) / (2 * ε))
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < p := lt_trans (by positivity) hp_gt; simp [h] at this
  obtain ⟨C, _, N₁, hN₁⟩ := hmom p hp1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt C
  refine ⟨max 1 (max N₁ N₂), fun N hN u hu ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have ⟨hint, hbd⟩ := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) u hu
  by_cases hζ0 : ζ N u = 0
  · have hae : (fun ω ↦ ‖ξ N u ω‖ ^ (2 * p)) =ᵐ[P N] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _) hint).mp
        (le_antisymm (by simpa [hζ0, zero_pow (by omega : 2 * p ≠ 0)] using hbd)
          (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _))
    have hsub : {ω | (N : ℝ) ^ ε * ζ N u < ‖ξ N u ω‖} =ᵐ[P N] (∅ : Set (Ω N)) :=
      hae.mono fun ω hω ↦ by
        have hξ0 : ‖ξ N u ω‖ = 0 := (pow_eq_zero_iff (by omega : 2 * p ≠ 0)).mp hω
        simp [hζ0, norm_eq_zero.mp hξ0]
    rw [measureReal_congr hsub, measureReal_empty]; positivity
  · have hζ_pos : 0 < ζ N u := lt_of_le_of_ne (hζ N hN1 u hu) (Ne.symm hζ0)
    have hmark := measureReal_gt_le_of_integral_pow_le hint
      (mul_pos (Real.rpow_pos_of_pos hN_pos ε) hζ_pos) hbd
    have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hC_le : C ≤ (N : ℝ) := (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN2)).le
    have hdiv_eq :
        C * ζ N u ^ (2 * p) / ((N : ℝ) ^ ε * ζ N u) ^ (2 * p) =
          C * (N : ℝ) ^ (-((2 * p : ℕ) * ε)) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) (2 * p), ← Real.rpow_mul hN_pos.le,
        mul_comm, Real.rpow_neg hN_pos.le, div_eq_mul_inv, mul_inv]
      have hζp : ζ N u ^ (2 * p) ≠ 0 := (pow_pos hζ_pos _).ne'
      field_simp [hζp]
    have hexp : D + 1 ≤ (2 * p : ℕ) * ε := by
      have h1 : D + 1 < (p : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hp_gt
      push_cast; linarith
    calc (P N).real {ω | (N : ℝ) ^ ε * ζ N u < ‖ξ N u ω‖}
        ≤ C * (N : ℝ) ^ (-((2 * p : ℕ) * ε)) := hmark.trans_eq hdiv_eq
      _ ≤ (N : ℝ) * (N : ℝ) ^ (-((2 * p : ℕ) * ε)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (1 - ((2 * p : ℕ) * ε)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (-D) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)

/-- Uniform moment transfer from `HasUniformMoments` to the `K^m` scaling needed by the LDI. -/
theorem hasUniformMoments_le_pow {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {μ : ℕ → ℝ}
    (hmom : HasUniformMoments H P μ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (M : ℝ≥0∞) (P N) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ M →
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ m ∂(P N) ≤ K ^ m := by
  have hM' := ((hasUniformMoments_def H P μ).mp hmom) M hM
  refine ⟨1 + μ M, by linarith [hM'.1], fun N hN i j ↦ ?_⟩
  have ⟨hLp, hbd⟩ := hM'.2 N hN i j
  refine ⟨hLp, fun m hm1 hmM ↦ ?_⟩
  have hint_M : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ M) (P N) :=
    hLp.integrable_norm_pow (by positivity)
  have hle_pt (ω : Ω N) :
      ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ m ≤
        1 + ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ M := by
    by_cases hx : ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) hx).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · exact (pow_le_pow_right₀ (not_le.mp hx).le hmM).trans (le_add_of_nonneg_left zero_le_one)
  have hint_m : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ m) (P N) :=
    ((integrable_const (1 : ℝ)).add hint_M).mono' (hLp.aestronglyMeasurable.norm.pow m)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hle_pt ω)
  calc ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ m ∂(P N)
      ≤ ∫ ω, (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ M) ∂(P N) :=
        integral_mono hint_m ((integrable_const 1).add hint_M) hle_pt
    _ = 1 + ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ M ∂(P N) := by
        rw [integral_add (integrable_const 1) hint_M, integral_const]; simp
    _ ≤ 1 + μ M := add_le_add le_rfl hbd
    _ ≤ (1 + μ M) ^ m := le_self_pow₀ (by linarith [hM'.1]) (by omega)

end StochDomHelpers

end ProbabilityTheory
