module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Random-Order Greedy Independent Sets: Definitions, Conditioning, and Variance

Foundational theory of the random-order greedy independent set process on finite simple graphs:
order-preserving subtype restrictions (`SimpleGraph.restrictOrdering`), greedy independent sets
(`SimpleGraph.randomGreedyIndepSet`), residual subgraphs (`SimpleGraph.residualVerts`,
`SimpleGraph.residualGraph`), first-choice conditioning (`SimpleGraph.greedyIndepMean_eq_average`),
and the law of total variance (`SimpleGraph.greedyIndepVar_eq_average_add`), with exact
evaluations on $K_2$ and $S_2$.

## Main declarations

- `SimpleGraph.restrictOrdering`, `SimpleGraph.restrictOrdering_def`,
  `SimpleGraph.restrictOrdering_lt_iff`, `SimpleGraph.sum_restrictOrdering_eq`,
  `SimpleGraph.restrictOrdering_comp`, `SimpleGraph.randomGreedyIndepSet`,
  `SimpleGraph.randomGreedyIndepSet_def`, `SimpleGraph.mem_randomGreedyIndepSet_iff`,
  `SimpleGraph.eq_randomGreedyIndepSet_of_forall_iff`,
  `SimpleGraph.randomGreedyIndepSet_isIndepSet`,
  `SimpleGraph.randomGreedyIndepSet_maximal`, `SimpleGraph.randomGreedyIndepSet_iso`,
  `SimpleGraph.card_randomGreedyIndepSet_iso`, `SimpleGraph.randomGreedyIndepSet_bot`,
  `SimpleGraph.randomGreedyIndepSet_of_isIsolated`,
  `SimpleGraph.card_randomGreedyIndepSet_of_isIsolated`,
  `SimpleGraph.residualVerts`, `SimpleGraph.residualGraph`, `SimpleGraph.residualVerts_def`,
  `SimpleGraph.residualGraph_def`, `SimpleGraph.mem_residualVerts_iff`,
  `SimpleGraph.residualGraph_adj`, `SimpleGraph.card_residualVerts_lt`,
  `SimpleGraph.card_residualVerts_eq`, `SimpleGraph.randomGreedyIndepSet_of_first`,
  `SimpleGraph.card_randomGreedyIndepSet_of_first`, `SimpleGraph.residualGraphCommIso`,
  `SimpleGraph.greedyIndepMean`, `SimpleGraph.greedyIndepVar`, `SimpleGraph.greedyIndepMean_def`,
  `SimpleGraph.greedyIndepVar_def`, `SimpleGraph.greedyIndepMean_eq_sum`,
  `SimpleGraph.greedyIndepVar_eq_sum`, `SimpleGraph.greedyIndepMean_nonneg`,
  `SimpleGraph.greedyIndepVar_nonneg`, `SimpleGraph.greedyIndepMean_le_card`,
  `SimpleGraph.greedyIndepMean_of_isEmpty`, `SimpleGraph.greedyIndepVar_of_isEmpty`,
  `SimpleGraph.greedyIndepMean_of_subsingleton`, `SimpleGraph.greedyIndepVar_of_subsingleton`,
  `SimpleGraph.Iso.greedyIndepMean_eq`, `SimpleGraph.Iso.greedyIndepVar_eq`,
  `SimpleGraph.greedyIndepMean_bot`, `SimpleGraph.greedyIndepVar_bot`,
  `SimpleGraph.greedyIndepMean_of_isIsolated`, `SimpleGraph.greedyIndepMean_eq_average`,
  `SimpleGraph.sum_greedyIndepMean_sub_eq_zero`, `SimpleGraph.greedyIndepVar_eq_average_add`,
  `SimpleGraph.greedyIndepMean_completeGraph_fin_two`,
  `SimpleGraph.greedyIndepVar_completeGraph_fin_two`,
  `SimpleGraph.greedyIndepMean_starGraph_fin_three`,
  `SimpleGraph.greedyIndepVar_starGraph_fin_three`.

## References

* Mubin Shaikh, *Variance of random greedy independent sets in triangle-free graphs*,
  arXiv:2609.14826 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### Linear Ordering Restrictions -/

section RestrictOrdering

private lemma fin_val_le_of_strictMono {k : ℕ} (f : Fin k → Fin k)
    (hf : ∀ a b : Fin k, a < b → f a < f b) (i : Fin k) : i.val ≤ (f i).val := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (hf _ _ (Nat.lt_succ_self m)))

private lemma eq_of_lt_iff_lt {α : Type*} {k : ℕ} (τ₁ τ₂ : α ≃ Fin k)
    (h : ∀ x y : α, τ₁ x < τ₁ y ↔ τ₂ x < τ₂ y) : τ₁ = τ₂ := by
  ext x
  let f : Fin k ≃ Fin k := τ₁.symm.trans τ₂
  have hf : ∀ a b : Fin k, a < b → f a < f b := fun a b hab ↦ (h _ _).mp (by simpa [f] using hab)
  have hfsymm : ∀ a b : Fin k, a < b → f.symm a < f.symm b :=
    fun a b hab ↦ (h _ _).mpr (by simpa [f] using hab)
  exact Nat.le_antisymm (by simpa [f] using fin_val_le_of_strictMono f hf (τ₁ x))
    (by simpa [f] using fin_val_le_of_strictMono f.symm hfsymm (τ₂ x))

/-- Restricts a linear ordering `σ` of `V` to `{v : V // P v}` preserving strict relative order. -/
def restrictOrdering {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (σ : V ≃ Fin (Fintype.card V)) : {v : V // P v} ≃ Fin (Fintype.card {v : V // P v}) :=
  let s := (Finset.univ : Finset {v : V // P v}).image (fun x ↦ σ x.val)
  have hs : s.card = Fintype.card {v : V // P v} :=
    (Finset.card_image_of_injective _ (σ.injective.comp Subtype.val_injective)).trans
      Finset.card_univ
  ({ toFun := fun x ↦ ⟨σ x.val, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
     invFun := fun y ↦ ⟨σ.symm y.val,
       by obtain ⟨x, -, hx⟩ := Finset.mem_image.mp y.property; simpa [← hx] using x.property⟩
     left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
     right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val) } :
    {v : V // P v} ≃ s).trans (s.orderIsoOfFin hs).symm.toEquiv

/-- Definitional expansion of `SimpleGraph.restrictOrdering`. -/
theorem restrictOrdering_def {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (σ : V ≃ Fin (Fintype.card V)) :
    restrictOrdering P σ =
      let s := (Finset.univ : Finset {v : V // P v}).image (fun x ↦ σ x.val)
      have hs : s.card = Fintype.card {v : V // P v} :=
        (Finset.card_image_of_injective _ (σ.injective.comp Subtype.val_injective)).trans
          Finset.card_univ
      ({ toFun := fun x ↦ ⟨σ x.val, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
         invFun := fun y ↦ ⟨σ.symm y.val,
           by obtain ⟨x, -, hx⟩ := Finset.mem_image.mp y.property; simpa [← hx] using x.property⟩
         left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
         right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val) } :
        {v : V // P v} ≃ s).trans (s.orderIsoOfFin hs).symm.toEquiv := rfl

/-- Restricting a linear ordering to a subtype preserves strict relative order. -/
@[simp, grind =]
theorem restrictOrdering_lt_iff {V : Type*} [Fintype V] {P : V → Prop} [DecidablePred P]
    {σ : V ≃ Fin (Fintype.card V)} {x y : {v : V // P v}} :
    restrictOrdering P σ x < restrictOrdering P σ y ↔ σ x.val < σ y.val := by
  rw [restrictOrdering_def, Equiv.trans_apply, Equiv.trans_apply, OrderIso.coe_toEquiv,
    OrderIso.lt_iff_lt]
  rfl

private def extendPerm {V : Type*} (P : V → Prop) [DecidablePred P]
    (e : Equiv.Perm {v : V // P v}) : Equiv.Perm V where
  toFun v := if hv : P v then (e ⟨v, hv⟩).val else v
  invFun v := if hv : P v then (e.symm ⟨v, hv⟩).val else v
  left_inv v := by by_cases hv : P v <;> simp [hv, (e ⟨v, _⟩).property]
  right_inv v := by by_cases hv : P v <;> simp [hv, (e.symm ⟨v, _⟩).property]

private lemma extendPerm_apply_subtype {V : Type*} (P : V → Prop) [DecidablePred P]
    (e : Equiv.Perm {v : V // P v}) (x : {v : V // P v}) : extendPerm P e x.val = (e x).val := by
  simp [extendPerm, x.property]

/-- Averaging over all linear orderings of `V` and restricting to `{v : V // P v}` equals
averaging over all linear orderings of `{v : V // P v}`. -/
theorem sum_restrictOrdering_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P]
    (f : ({v : V // P v} ≃ Fin (Fintype.card {v : V // P v})) → ℝ) :
    ((Fintype.card V).factorial : ℝ)⁻¹ *
        ∑ σ : V ≃ Fin (Fintype.card V), f (restrictOrdering P σ) =
      ((Fintype.card {v : V // P v}).factorial : ℝ)⁻¹ *
        ∑ τ : {v : V // P v} ≃ Fin (Fintype.card {v : V // P v}), f τ := by
  let S := {v : V // P v}
  let fib : (S ≃ Fin (Fintype.card S)) → Finset (V ≃ Fin (Fintype.card V)) :=
    fun τ ↦ Finset.univ.filter (fun σ ↦ restrictOrdering P σ = τ)
  have hfib_le : ∀ τ₁ τ₂ : S ≃ Fin (Fintype.card S), (fib τ₂).card ≤ (fib τ₁).card := by
    intro τ₁ τ₂
    let π : Equiv.Perm V := extendPerm P (τ₁.trans τ₂.symm)
    refine Finset.card_le_card_of_injOn (fun σ ↦ π.trans σ) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ Equiv.ext fun v ↦ by simpa using DFunLike.congr_fun h (π.symm v))
    rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, eq_of_lt_iff_lt _ _ fun x y ↦ ?_⟩
    rw [restrictOrdering_lt_iff, Equiv.trans_apply, Equiv.trans_apply,
      extendPerm_apply_subtype, extendPerm_apply_subtype, ← restrictOrdering_lt_iff, hσ.2]
    simp
  have hfib_eq : ∀ τ₁ τ₂, (fib τ₁).card = (fib τ₂).card :=
    fun τ₁ τ₂ ↦ Nat.le_antisymm (hfib_le τ₂ τ₁) (hfib_le τ₁ τ₂)
  let c : ℕ := (fib (Fintype.equivFin S)).card
  have hcard_V : (Fintype.card V).factorial = (Fintype.card S).factorial * c := by
    rw [← Fintype.card_equiv (Fintype.equivFin V), ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := restrictOrdering P) (t := Finset.univ) (by simp),
      Finset.sum_congr rfl (fun τ _ ↦ hfib_eq τ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin S), smul_eq_mul]
  have hsum : ∑ σ : V ≃ Fin (Fintype.card V), f (restrictOrdering P σ) =
      (c : ℝ) * ∑ τ : S ≃ Fin (Fintype.card S), f τ := by
    have hfib_sum : ∑ σ : V ≃ Fin (Fintype.card V), f (restrictOrdering P σ) =
        ∑ τ : S ≃ Fin (Fintype.card S), ∑ σ ∈ fib τ, f (restrictOrdering P σ) := by
      simpa [fib] using (Finset.sum_fiberwise_eq_sum_filter (s := Finset.univ)
        (t := Finset.univ) (g := restrictOrdering P) (f := fun σ ↦ f (restrictOrdering P σ))).symm
    rw [hfib_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const,
      hfib_eq τ _, nsmul_eq_mul]
  have hc_ne : (c : ℝ) ≠ 0 := fun hc0 ↦ Nat.lt_irrefl 0
    (by simpa [hcard_V, Nat.cast_eq_zero.mp hc0] using Nat.factorial_pos (Fintype.card V))
  have hk_ne : ((Fintype.card S).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [S] at hcard_V hsum hk_ne ⊢
  rw [hsum, hcard_V, Nat.cast_mul]
  field_simp

/-- Iterated restriction of a linear ordering agrees with direct restriction under the canonical
subtype equivalence. -/
theorem restrictOrdering_comp {V : Type*} [Fintype V] (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q] (σ : V ≃ Fin (Fintype.card V)) :
    (Equiv.subtypeSubtypeEquivSubtypeInter P Q).symm.trans
        ((restrictOrdering (fun x : {v : V // P v} ↦ Q x.val) (restrictOrdering P σ)).trans
          (finCongr (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)))) =
      restrictOrdering (fun v ↦ P v ∧ Q v) σ := by
  refine eq_of_lt_iff_lt _ _ fun x y ↦ ?_
  simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
  change restrictOrdering (fun x : {v : V // P v} ↦ Q x.val) (restrictOrdering P σ) _ <
      restrictOrdering (fun x : {v : V // P v} ↦ Q x.val) (restrictOrdering P σ) _ ↔
    restrictOrdering (fun v ↦ P v ∧ Q v) σ x < restrictOrdering (fun v ↦ P v ∧ Q v) σ y
  rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff, restrictOrdering_lt_iff]
  rfl

end RestrictOrdering

/-! ### Greedy Independent Sets -/

section GreedyIndepSet

private noncomputable def greedyIndepStep {V : Type*} (G : SimpleGraph V)
    (acc : Finset V) (v : V) : Finset V :=
  let _ := Classical.decEq V; let _ := Classical.propDecidable
  if ∀ w ∈ acc, ¬G.Adj v w then insert v acc else acc

private noncomputable def greedyIndepAux {V : Type*} (G : SimpleGraph V) (l : List V) :
    Finset V := l.foldl (greedyIndepStep G) ∅

private lemma subset_foldl_greedyIndepStep {V : Type*} (G : SimpleGraph V)
    (l : List V) (acc : Finset V) : acc ⊆ l.foldl (greedyIndepStep G) acc := by
  induction l generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons v vs ih =>
    refine Finset.Subset.trans ?_ (ih (greedyIndepStep G acc v))
    classical
    dsimp [greedyIndepStep]
    split_ifs <;> simp [Finset.subset_insert]

private lemma mem_foldl_greedyIndepStep_subset {V : Type*} (G : SimpleGraph V)
    (l : List V) (acc : Finset V) {x : V}
    (hx : x ∈ l.foldl (greedyIndepStep G) acc) : x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl hx
  | cons v vs ih =>
    rcases ih (greedyIndepStep G acc v) hx with h | h
    · classical
      dsimp [greedyIndepStep] at h
      split_ifs at h
      · exact (Finset.mem_insert.mp h).elim (fun h1 ↦ Or.inr (h1 ▸ List.mem_cons_self)) Or.inl
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem v h)

private lemma mem_foldl_greedyIndepStep_iff {V : Type*} (G : SimpleGraph V)
    (l : List V) (hl : l.Nodup) (acc : Finset V) (hdisj : ∀ x ∈ l, x ∉ acc)
    (i : Fin l.length) :
    let res := l.foldl (greedyIndepStep G) acc
    l[i] ∈ res ↔ (∀ x ∈ acc, ¬G.Adj l[i] x) ∧
      ∀ j : Fin l.length, j < i → l[j] ∈ res → ¬G.Adj l[i] l[j] := by
  induction l generalizing acc with
  | nil => exact i.elim0
  | cons v vs ih =>
    obtain ⟨hv_not_mem, hvs_nodup⟩ := List.nodup_cons.mp hl
    let acc' := greedyIndepStep G acc v
    let res := vs.foldl (greedyIndepStep G) acc'
    have hvs_acc' : ∀ x ∈ vs, x ∉ acc' := fun x hx hmem ↦ by
      classical
      dsimp [acc', greedyIndepStep] at hmem
      split_ifs at hmem
      · exact (Finset.mem_insert.mp hmem).elim (fun h ↦ hv_not_mem (h ▸ hx))
          (hdisj x (List.mem_cons_of_mem v hx))
      · exact hdisj x (List.mem_cons_of_mem v hx) hmem
    have hv_res_iff : v ∈ res ↔ ∀ x ∈ acc, ¬G.Adj v x := by
      refine ⟨fun hv ↦ ?_, fun hcond ↦ subset_foldl_greedyIndepStep G vs acc' (by
        classical
        dsimp [acc', greedyIndepStep]
        rw [ite_eq_left hcond]
        exact Finset.mem_insert_self v acc)⟩
      rcases mem_foldl_greedyIndepStep_subset G vs acc' hv with h1 | h2
      · classical
        dsimp [acc', greedyIndepStep] at h1
        split_ifs at h1 with hcond
        · exact hcond
        · exact False.elim (hdisj v List.mem_cons_self h1)
      · exact False.elim (hv_not_mem h2)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact ⟨fun hv ↦ ⟨hv_res_iff.mp hv, fun j hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩,
        fun h ↦ hv_res_iff.mpr h.1⟩
    · change vs[k] ∈ res ↔ (∀ x ∈ acc, ¬G.Adj vs[k] x) ∧
        ∀ j : Fin (v :: vs).length, j < k.succ →
          (v :: vs)[j] ∈ res → ¬G.Adj vs[k] (v :: vs)[j]
      have hih : vs[k] ∈ res ↔ (∀ x ∈ acc', ¬G.Adj vs[k] x) ∧
          ∀ j : Fin vs.length, j < k → vs[j] ∈ res → ¬G.Adj vs[k] vs[j] :=
        ih hvs_nodup acc' hvs_acc' k
      have hacc'_iff : ∀ w : V, (∀ x ∈ acc', ¬G.Adj w x) ↔
          (∀ x ∈ acc, ¬G.Adj w x) ∧ (v ∈ res → ¬G.Adj w v) := fun w ↦ by
        by_cases hcond : ∀ x ∈ acc, ¬G.Adj v x
        · classical
          rw [show acc' = insert v acc by dsimp [acc', greedyIndepStep]; exact ite_eq_left hcond]
          simp [hv_res_iff.mpr hcond, and_comm]
        · classical
          rw [show acc' = acc by dsimp [acc', greedyIndepStep]; exact ite_eq_right hcond]
          simp [mt hv_res_iff.mp hcond]
      rw [hih, hacc'_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_⟩, fun j hj ↦ ?_⟩⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact h2
        · exact h3 j' (Fin.succ_lt_succ_iff.mp hj)
      · exact h2 0 (Fin.succ_pos k)
      · exact h2 (Fin.succ j) (Fin.succ_lt_succ_iff.mpr hj)

/-- The greedy independent set obtained by scanning `V` in order `σ` and greedily adding
non-neighbors of already-selected vertices. -/
@[no_expose]
noncomputable def randomGreedyIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) : Finset V := greedyIndepAux G (List.ofFn σ.symm)

private lemma randomGreedyIndepSet_def_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) :
    randomGreedyIndepSet G σ = let _ := Classical.decEq V; let _ := Classical.propDecidable
      (List.ofFn σ.symm).foldl
        (fun acc v ↦ if ∀ w ∈ acc, ¬G.Adj v w then insert v acc else acc) ∅ := rfl

/-- Definitional expansion of `SimpleGraph.randomGreedyIndepSet`. -/
theorem randomGreedyIndepSet_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) :
    randomGreedyIndepSet G σ = let _ := Classical.decEq V; let _ := Classical.propDecidable
      (List.ofFn σ.symm).foldl
        (fun acc v ↦ if ∀ w ∈ acc, ¬G.Adj v w then insert v acc else acc) ∅ :=
  randomGreedyIndepSet_def_aux G σ

/-- A vertex `v` belongs to `randomGreedyIndepSet G σ` iff no neighbor `w` of `v` preceding `v`
in `σ` belongs to `randomGreedyIndepSet G σ`. -/
theorem mem_randomGreedyIndepSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : V ≃ Fin (Fintype.card V)} {v : V} :
    v ∈ randomGreedyIndepSet G σ ↔ ∀ w, G.Adj v w → σ w < σ v → w ∉ randomGreedyIndepSet G σ := by
  let l := List.ofFn σ.symm
  let i : Fin l.length := ⟨(σ v).val, by simp [l]⟩
  have hmain := mem_foldl_greedyIndepStep_iff G l (List.nodup_ofFn.mpr σ.symm.injective)
    ∅ (fun _ _ ↦ Finset.notMem_empty _) i
  change l[i] ∈ randomGreedyIndepSet G σ ↔ _ at hmain
  rw [show l[i] = v by simp [l, i]] at hmain
  rw [hmain]
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and]
  refine ⟨fun h w hadj hlt hw ↦ ?_, fun h j hj hw hadj ↦ ?_⟩
  · let j : Fin l.length := ⟨(σ w).val, by simp [l]⟩
    rw [← show l[j] = w by simp [l, j]] at hw hadj
    exact h j hlt hw hadj
  · let w := σ.symm ⟨j.val, by simpa [l] using j.isLt⟩
    rw [show l[j] = w by simp [l, w]] at hw hadj
    exact h w hadj (Fin.lt_def.mpr (by dsimp [w]; rw [Equiv.apply_symm_apply]; exact hj)) hw

private lemma randomGreedyIndepSet_ext_of_ind {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) {I : Finset V}
    (h : ∀ v, (∀ w, σ w < σ v → (w ∈ I ↔ w ∈ randomGreedyIndepSet G σ)) →
      (v ∈ I ↔ v ∈ randomGreedyIndepSet G σ)) : I = randomGreedyIndepSet G σ := by
  ext v
  suffices key : ∀ k : ℕ, ∀ u : V, (σ u).val = k → (u ∈ I ↔ u ∈ randomGreedyIndepSet G σ) from
    key (σ v).val v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih => intro u hk; subst hk; exact h u fun w hlt ↦ ih (σ w).val hlt w rfl

/-- Uniqueness characterization of `SimpleGraph.randomGreedyIndepSet`. -/
theorem eq_randomGreedyIndepSet_of_forall_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) {I : Finset V}
    (hI : ∀ v, v ∈ I ↔ ∀ w, G.Adj v w → σ w < σ v → w ∉ I) : I = randomGreedyIndepSet G σ := by
  refine randomGreedyIndepSet_ext_of_ind G σ fun v ih ↦ ?_
  rw [hI v, mem_randomGreedyIndepSet_iff]
  exact forall_congr' fun w ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ not_congr (ih w hlt)

/-- The set `randomGreedyIndepSet G σ` is an independent set of `G`. -/
theorem randomGreedyIndepSet_isIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) : G.IsIndepSet (randomGreedyIndepSet G σ : Set V) := by
  intro v hv w hw hne hadj
  rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hlt
  · exact (mem_randomGreedyIndepSet_iff.mp hw v hadj.symm hlt) hv
  · exact (mem_randomGreedyIndepSet_iff.mp hv w hadj hlt) hw

/-- The set `randomGreedyIndepSet G σ` is a maximal independent set of `G`. -/
theorem randomGreedyIndepSet_maximal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V ≃ Fin (Fintype.card V)) : Maximal G.IsIndepSet (randomGreedyIndepSet G σ : Set V) := by
  refine ⟨randomGreedyIndepSet_isIndepSet G σ, fun t ht hsub v hv ↦ ?_⟩
  rw [Finset.mem_coe, mem_randomGreedyIndepSet_iff]
  exact fun w hadj _ hw ↦ ht hv (hsub hw) hadj.ne hadj

/-- A graph isomorphism `e : G ≃g H` intertwines `randomGreedyIndepSet` under order-compatible
bijections `σ` and `τ`. -/
theorem randomGreedyIndepSet_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (σ : V ≃ Fin (Fintype.card V)) (τ : W ≃ Fin (Fintype.card W))
    (hord : ∀ u v, τ (e u) < τ (e v) ↔ σ u < σ v) :
    (randomGreedyIndepSet G σ).map e.toEmbedding.toEmbedding = randomGreedyIndepSet H τ := by
  refine eq_randomGreedyIndepSet_of_forall_iff H τ fun y ↦ ?_
  obtain ⟨u, rfl⟩ := e.surjective y
  change e.toEmbedding.toEmbedding u ∈ (randomGreedyIndepSet G σ).map e.toEmbedding.toEmbedding ↔
    ∀ w, H.Adj (e u) w → τ w < τ (e u) →
      w ∉ (randomGreedyIndepSet G σ).map e.toEmbedding.toEmbedding
  rw [Finset.mem_map', mem_randomGreedyIndepSet_iff]
  refine ⟨fun h z hadj hlt hz ↦ ?_, fun h w hadj hlt hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    rw [e.map_rel_iff] at hadj
    rw [hord] at hlt
    change e.toEmbedding.toEmbedding w ∈
      (randomGreedyIndepSet G σ).map e.toEmbedding.toEmbedding at hz
    rw [Finset.mem_map'] at hz
    exact h w hadj hlt hz
  · rw [← e.map_rel_iff] at hadj
    rw [← hord] at hlt
    rw [← Finset.mem_map' (f := e.toEmbedding.toEmbedding)] at hw
    exact h (e w) hadj hlt hw

/-- Isomorphic graphs with order-compatible vertex orderings yield greedy independent sets of the
same cardinality. -/
theorem card_randomGreedyIndepSet_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (σ : V ≃ Fin (Fintype.card V)) (τ : W ≃ Fin (Fintype.card W))
    (hord : ∀ u v, τ (e u) < τ (e v) ↔ σ u < σ v) :
    (randomGreedyIndepSet H τ).card = (randomGreedyIndepSet G σ).card := by
  rw [← randomGreedyIndepSet_iso e σ τ hord, Finset.card_map]

/-- On an edgeless graph `⊥`, the greedy independent set contains every vertex. -/
theorem randomGreedyIndepSet_bot {V : Type*} [Fintype V] (σ : V ≃ Fin (Fintype.card V)) :
    randomGreedyIndepSet (⊥ : SimpleGraph V) σ = Finset.univ :=
  (eq_randomGreedyIndepSet_of_forall_iff (⊥ : SimpleGraph V) σ fun _ ↦ by simp).symm

end GreedyIndepSet

/-! ### Residual Graphs and First-Vertex Conditioning -/

section ResidualGraph

/-- The set of vertices of `G` distinct from `u` and not adjacent to `u`. -/
def residualVerts {V : Type*} (G : SimpleGraph V) (u : V) : Set V := {v : V | v ≠ u ∧ ¬G.Adj u v}

/-- The residual subgraph of `G` obtained by deleting `u` and all neighbors of `u`. -/
def residualGraph {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (residualVerts G u) :=
  G.induce (residualVerts G u)

/-- Definitional expansion of `SimpleGraph.residualVerts`. -/
theorem residualVerts_def {V : Type*} (G : SimpleGraph V) (u : V) :
    residualVerts G u = {v : V | v ≠ u ∧ ¬G.Adj u v} := rfl

/-- Definitional expansion of `SimpleGraph.residualGraph`. -/
theorem residualGraph_def {V : Type*} (G : SimpleGraph V) (u : V) :
    residualGraph G u = G.induce (residualVerts G u) := rfl

/-- Membership characterization for `SimpleGraph.residualVerts`. -/
@[simp, grind =]
theorem mem_residualVerts_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    v ∈ residualVerts G u ↔ v ≠ u ∧ ¬G.Adj u v := Iff.rfl

/-- Adjacency characterization for `SimpleGraph.residualGraph`. -/
@[simp, grind =]
theorem residualGraph_adj {V : Type*} {G : SimpleGraph V} {u : V} {x y : residualVerts G u} :
    (residualGraph G u).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- Canonical `Fintype` instance on `residualVerts G u` for any finite graph. -/
noncomputable instance (priority := low) instFintypeResidualVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) : Fintype (residualVerts G u) :=
  @Subtype.fintype V (· ∈ residualVerts G u) (fun _ ↦ Classical.propDecidable _) ‹Fintype V›

/-- Removing `u` and its neighbors strictly decreases the vertex count. -/
theorem card_residualVerts_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    [DecidablePred (· ∈ residualVerts G u)] :
    Fintype.card (residualVerts G u) < Fintype.card V := by
  rw [(Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_subtype _)]
  refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ ?_)
  exact (mem_residualVerts_iff.mp (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ u)).2).1 rfl

/-- Exact vertex count of `residualVerts G u` in terms of `Fintype.card V` and `G.degree u`. -/
theorem card_residualVerts_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) [DecidablePred (· ∈ residualVerts G u)] :
    Fintype.card (residualVerts G u) = Fintype.card V - G.degree u - 1 := by
  classical
  let s₁ : Finset V := insert u (G.neighborFinset u)
  let s₂ : Finset V := Finset.univ.filter (· ∈ residualVerts G u)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_insert.mp hv1).elim (fun h ↦ (Finset.mem_filter.mp hv2).2.1 h)
      fun h ↦ (Finset.mem_filter.mp hv2).2.2 ((G.mem_neighborFinset u v).mp h)
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext v
    dsimp only [s₁, s₂]
    simp only [Finset.mem_union, Finset.mem_insert, mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, mem_residualVerts_iff, true_and]
    tauto
  have hcard1 : s₁.card = G.degree u + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree]
  have hcard2 : s₂.card = Fintype.card (residualVerts G u) :=
    ((Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_subtype _)).symm
  have htot : s₁.card + s₂.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

private lemma randomGreedyIndepSet_eq_insert_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) {u : V}
    [DecidablePred (· ∈ residualVerts G u)] (hu : u ∈ randomGreedyIndepSet G σ) :
    randomGreedyIndepSet G σ =
      insert u ((randomGreedyIndepSet (residualGraph G u)
        (restrictOrdering (· ∈ residualVerts G u) σ)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
  symm
  let I : Finset V :=
    insert u ((randomGreedyIndepSet (residualGraph G u)
      (restrictOrdering (· ∈ residualVerts G u) σ)).map ⟨Subtype.val, Subtype.val_injective⟩)
  have hadj_notMem : ∀ w, G.Adj u w → w ∉ I := fun w hadj hw ↦
    (Finset.mem_insert.mp hw).elim (fun hwu ↦ G.loopless.irrefl u (hwu ▸ hadj))
      fun hmap ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hmap; exact y.property.2 hadj
  refine randomGreedyIndepSet_ext_of_ind G σ fun v ih ↦ ?_
  by_cases hvu : v = u
  · subst hvu
    exact iff_of_true (Finset.mem_insert_self v _) hu
  · by_cases huv : G.Adj u v
    · exact iff_of_false (hadj_notMem v huv)
        (fun hv ↦ randomGreedyIndepSet_isIndepSet G σ hu hv (Ne.symm hvu) huv)
    · have hmemI : ∀ {x : V} (hx : x ∈ residualVerts G u),
          x ∈ I ↔ ⟨x, hx⟩ ∈ randomGreedyIndepSet (residualGraph G u)
            (restrictOrdering (· ∈ residualVerts G u) σ) := fun {x} hx ↦ by
        simp only [I, Finset.mem_insert, hx.1, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right, hx,
          exists_true_left]
      rw [hmemI ⟨hvu, huv⟩, mem_randomGreedyIndepSet_iff, mem_randomGreedyIndepSet_iff]
      refine ⟨fun h w hadj hlt hw ↦ ?_, fun h ⟨w, hwres⟩ hadj hlt hwmem ↦ ?_⟩
      · have hwu : w ≠ u := fun heq ↦ huv (heq ▸ hadj.symm)
        have huw : ¬G.Adj u w := fun hadj' ↦
          randomGreedyIndepSet_isIndepSet G σ hu hw (Ne.symm hwu) hadj'
        exact (h ⟨w, hwu, huw⟩ hadj (restrictOrdering_lt_iff.mpr hlt))
          ((hmemI ⟨hwu, huw⟩).mp ((ih w hlt).mpr hw))
      · have hlt' : σ w < σ v := restrictOrdering_lt_iff.mp hlt
        exact (h w hadj hlt') ((ih w hlt').mp ((hmemI hwres).mpr hwmem))

/-- An isolated vertex `x` always lies in `randomGreedyIndepSet G σ`, and removing `x` restricts
`randomGreedyIndepSet` to `G.induce {v : V | v ≠ x}`. -/
theorem randomGreedyIndepSet_of_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) {x : V} (hx : ∀ w, ¬G.Adj x w) :
    randomGreedyIndepSet G σ =
      insert x ((randomGreedyIndepSet (G.induce {v : V | v ≠ x})
        (restrictOrdering (· ≠ x) σ)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  rw [randomGreedyIndepSet_eq_insert_residual G σ
    (mem_randomGreedyIndepSet_iff.mpr fun w hadj _ ↦ False.elim (hx w hadj))]
  let e : residualGraph G x ≃g G.induce {v : V | v ≠ x} :=
    { toFun := fun v ↦ ⟨v.val, v.property.1⟩, invFun := fun v ↦ ⟨v.val, v.property, hx v.val⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hiso : (randomGreedyIndepSet (residualGraph G x)
      (restrictOrdering (· ∈ residualVerts G x) σ)).map e.toEmbedding.toEmbedding =
      randomGreedyIndepSet (G.induce {v : V | v ≠ x}) (restrictOrdering (· ≠ x) σ) :=
    randomGreedyIndepSet_iso e _ _ fun a b ↦ by
      rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff]
      rfl
  rw [← hiso, Finset.map_map]
  rfl

/-- Removing an isolated vertex decreases the cardinality of `randomGreedyIndepSet G σ` by `1`. -/
theorem card_randomGreedyIndepSet_of_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) {x : V} (hx : ∀ w, ¬G.Adj x w) :
    (randomGreedyIndepSet G σ).card =
      1 + (randomGreedyIndepSet (G.induce {v : V | v ≠ x}) (restrictOrdering (· ≠ x) σ)).card := by
  rw [randomGreedyIndepSet_of_isIsolated G σ hx, Finset.card_insert_of_notMem, Finset.card_map,
    Nat.add_comm]
  rintro h
  obtain ⟨⟨y, hy⟩, -, hyx⟩ := Finset.mem_map.mp h
  exact hy hyx

/-- If `u` is the first vertex in `σ` (`σ u = 0`), then `randomGreedyIndepSet G σ` consists of `u`
together with the greedy independent set of `residualGraph G u`. -/
theorem randomGreedyIndepSet_of_first {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) {u : V}
    [DecidablePred (· ∈ residualVerts G u)] (hσ : σ u = 0) :
    randomGreedyIndepSet G σ =
      insert u ((randomGreedyIndepSet (residualGraph G u)
        (restrictOrdering (· ∈ residualVerts G u) σ)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
  refine randomGreedyIndepSet_eq_insert_residual G σ
    (mem_randomGreedyIndepSet_iff.mpr fun w _ hlt ↦ ?_)
  rw [hσ] at hlt
  exact False.elim (Fin.not_lt_zero _ hlt)

/-- If `σ u = 0`, then
`(randomGreedyIndepSet G σ).card = 1 + (randomGreedyIndepSet (residualGraph G u) _).card`. -/
theorem card_randomGreedyIndepSet_of_first {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) {u : V}
    [DecidablePred (· ∈ residualVerts G u)] (hσ : σ u = 0) :
    (randomGreedyIndepSet G σ).card =
      1 + (randomGreedyIndepSet (residualGraph G u)
        (restrictOrdering (· ∈ residualVerts G u) σ)).card := by
  classical
  rw [randomGreedyIndepSet_of_first G σ hσ, Finset.card_insert_of_notMem, Finset.card_map,
    Nat.add_comm]
  rintro h
  obtain ⟨⟨y, hy⟩, -, hyu⟩ := Finset.mem_map.mp h
  exact hy.1 hyu

/-- Iterated residual graphs commute up to canonical graph isomorphism. -/
def residualGraphCommIso {V : Type*} (G : SimpleGraph V) (x : V) (u : residualVerts G x) :
    residualGraph (residualGraph G x) u ≃g
      residualGraph (residualGraph G u.val) ⟨x, ne_comm.mp u.property.1,
        fun h ↦ u.property.2 h.symm⟩ where
  toFun z := ⟨⟨z.val.val, fun h ↦ z.property.1 (Subtype.ext h), z.property.2⟩,
    fun h ↦ z.val.property.1 (congrArg Subtype.val h), z.val.property.2⟩
  invFun w := ⟨⟨w.val.val, fun h ↦ w.property.1 (Subtype.ext h), w.property.2⟩,
    fun h ↦ w.val.property.1 (congrArg Subtype.val h), w.val.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end ResidualGraph

/-! ### Greedy Independent Set Mean and Variance -/

section MeanAndVariance

/-- Expected size of `randomGreedyIndepSet G σ` for a uniformly random linear ordering `σ`. -/
noncomputable def greedyIndepMean {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  ∫ σ, ((randomGreedyIndepSet G σ).card : ℝ) ∂
    ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V)))

/-- Variance of `(randomGreedyIndepSet G σ).card` for a uniformly random linear ordering `σ`. -/
noncomputable def greedyIndepVar {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  ProbabilityTheory.variance (fun σ ↦ ((randomGreedyIndepSet G σ).card : ℝ))
    (ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V))))

/-- Definitional expansion of `SimpleGraph.greedyIndepMean`. -/
theorem greedyIndepMean_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    greedyIndepMean G =
      let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
      ∫ σ, ((randomGreedyIndepSet G σ).card : ℝ) ∂
        ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V))) := rfl

/-- Definitional expansion of `SimpleGraph.greedyIndepVar`. -/
theorem greedyIndepVar_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    greedyIndepVar G =
      let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
      ProbabilityTheory.variance (fun σ ↦ ((randomGreedyIndepSet G σ).card : ℝ))
        (ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V)))) := rfl

/-- Normalized finite-sum formula for `SimpleGraph.greedyIndepMean`. -/
theorem greedyIndepMean_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    greedyIndepMean G = ((Fintype.card V).factorial : ℝ)⁻¹ *
      ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) := by
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  rw [greedyIndepMean_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_equiv (Fintype.equivFin V)]

/-- Normalized finite-sum formula for `SimpleGraph.greedyIndepVar`. -/
theorem greedyIndepVar_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    greedyIndepVar G = ((Fintype.card V).factorial : ℝ)⁻¹ *
      ∑ σ : V ≃ Fin (Fintype.card V),
        (((randomGreedyIndepSet G σ).card : ℝ) - greedyIndepMean G) ^ 2 := by
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  rw [greedyIndepVar_def,
    ProbabilityTheory.variance_eq_integral (Measurable.of_discrete).aemeasurable,
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_equiv (Fintype.equivFin V)]
  rfl

/-- `SimpleGraph.greedyIndepMean` is nonnegative. -/
theorem greedyIndepMean_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ greedyIndepMean G := by
  classical
  rw [greedyIndepMean_eq_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- `SimpleGraph.greedyIndepVar` is nonnegative. -/
theorem greedyIndepVar_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ greedyIndepVar G := by
  rw [greedyIndepVar_def]
  exact ProbabilityTheory.variance_nonneg _ _

/-- `SimpleGraph.greedyIndepMean` is at most the number of vertices of `G`. -/
theorem greedyIndepMean_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    greedyIndepMean G ≤ Fintype.card V := by
  classical
  rw [greedyIndepMean_eq_sum]
  have hpos : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) ≤
      ((Fintype.card V).factorial : ℝ) * (Fintype.card V : ℝ) := by
    refine (Finset.sum_le_sum fun σ _ ↦ (Nat.cast_le.mpr (Finset.card_le_univ
      (randomGreedyIndepSet G σ)))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' _)

/-- On an empty vertex type, `greedyIndepMean G = 0`. -/
theorem greedyIndepMean_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    greedyIndepMean G = 0 := by
  classical
  rw [greedyIndepMean_eq_sum]
  simp [Finset.eq_empty_of_isEmpty]

/-- On an empty vertex type, `greedyIndepVar G = 0`. -/
theorem greedyIndepVar_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    greedyIndepVar G = 0 := by
  classical
  rw [greedyIndepVar_eq_sum, greedyIndepMean_of_isEmpty]
  simp [Finset.eq_empty_of_isEmpty]

private lemma greedyIndepMean_and_var_of_forall_eq_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (h : ∀ σ : V ≃ Fin (Fintype.card V), randomGreedyIndepSet G σ = Finset.univ) :
    greedyIndepMean G = Fintype.card V ∧ greedyIndepVar G = 0 := by
  classical
  have hmean : greedyIndepMean G = Fintype.card V := by
    rw [greedyIndepMean_eq_sum,
      show ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) =
        ((Fintype.card V).factorial : ℝ) * (Fintype.card V : ℝ) by
          simp [h, Fintype.card_equiv (Fintype.equivFin V)],
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  refine ⟨hmean, ?_⟩
  rw [greedyIndepVar_eq_sum, hmean]
  simp [h]

private lemma randomGreedyIndepSet_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (σ : V ≃ Fin (Fintype.card V)) :
    randomGreedyIndepSet G σ = Finset.univ := by
  symm
  refine eq_randomGreedyIndepSet_of_forall_iff G σ fun v ↦
    ⟨fun _ w hadj _ ↦ False.elim (G.loopless.irrefl w (Subsingleton.elim v w ▸ hadj)),
      fun _ ↦ Finset.mem_univ v⟩

/-- On a subsingleton vertex type, `greedyIndepMean G` equals `Fintype.card V`. -/
theorem greedyIndepMean_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : greedyIndepMean G = Fintype.card V :=
  (greedyIndepMean_and_var_of_forall_eq_univ G (randomGreedyIndepSet_of_subsingleton G)).1

/-- On a subsingleton vertex type, `greedyIndepVar G = 0`. -/
theorem greedyIndepVar_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : greedyIndepVar G = 0 :=
  (greedyIndepMean_and_var_of_forall_eq_univ G (randomGreedyIndepSet_of_subsingleton G)).2

private def orderingEquivOfIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (V ≃ Fin (Fintype.card V)) ≃ (W ≃ Fin (Fintype.card W)) :=
  Equiv.equivCongr e.toEquiv (finCongr (Fintype.card_congr e.toEquiv))

private lemma card_randomGreedyIndepSet_orderingEquivOfIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (σ : V ≃ Fin (Fintype.card V)) :
    (randomGreedyIndepSet H (orderingEquivOfIso e σ)).card = (randomGreedyIndepSet G σ).card := by
  refine card_randomGreedyIndepSet_iso e σ (orderingEquivOfIso e σ) fun u v ↦ ?_
  change (finCongr (Fintype.card_congr e.toEquiv) (σ (e.symm (e u)))).val <
      (finCongr (Fintype.card_congr e.toEquiv) (σ (e.symm (e v)))).val ↔ (σ u).val < (σ v).val
  simp only [finCongr_apply, Fin.val_cast, e.symm_apply_apply]

/-- Graph isomorphisms preserve `SimpleGraph.greedyIndepMean`. -/
theorem Iso.greedyIndepMean_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    greedyIndepMean G = greedyIndepMean H := by
  classical
  rw [greedyIndepMean_eq_sum, greedyIndepMean_eq_sum,
    show ((Fintype.card V).factorial : ℝ) = ((Fintype.card W).factorial : ℝ) by
      rw [Fintype.card_congr e.toEquiv]]
  exact congrArg _ (Fintype.sum_equiv (orderingEquivOfIso e) _ _ fun σ ↦
    Nat.cast_inj.mpr (card_randomGreedyIndepSet_orderingEquivOfIso e σ).symm)

/-- Graph isomorphisms preserve `SimpleGraph.greedyIndepVar`. -/
theorem Iso.greedyIndepVar_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    greedyIndepVar G = greedyIndepVar H := by
  classical
  rw [greedyIndepVar_eq_sum, greedyIndepVar_eq_sum, e.greedyIndepMean_eq,
    show ((Fintype.card V).factorial : ℝ) = ((Fintype.card W).factorial : ℝ) by
      rw [Fintype.card_congr e.toEquiv]]
  exact congrArg _ (Fintype.sum_equiv (orderingEquivOfIso e) _ _ fun σ ↦
    by rw [card_randomGreedyIndepSet_orderingEquivOfIso])

/-- On an edgeless graph `⊥`, `greedyIndepMean (⊥ : SimpleGraph V) = Fintype.card V`. -/
theorem greedyIndepMean_bot {V : Type*} [Fintype V] :
    greedyIndepMean (⊥ : SimpleGraph V) = Fintype.card V :=
  (greedyIndepMean_and_var_of_forall_eq_univ (⊥ : SimpleGraph V) randomGreedyIndepSet_bot).1

/-- On an edgeless graph `⊥`, `greedyIndepVar (⊥ : SimpleGraph V) = 0`. -/
theorem greedyIndepVar_bot {V : Type*} [Fintype V] :
    greedyIndepVar (⊥ : SimpleGraph V) = 0 :=
  (greedyIndepMean_and_var_of_forall_eq_univ (⊥ : SimpleGraph V) randomGreedyIndepSet_bot).2

/-- Deleting an isolated vertex `x` shifts `greedyIndepMean G` by `1`. -/
theorem greedyIndepMean_of_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x : V} (hx : ∀ w, ¬G.Adj x w) :
    greedyIndepMean G = 1 + greedyIndepMean (G.induce {v : V | v ≠ x}) := by
  rw [greedyIndepMean_eq_sum, greedyIndepMean_eq_sum]
  let f : ({v : V // v ≠ x} ≃ Fin (Fintype.card {v : V // v ≠ x})) → ℝ :=
    fun τ ↦ ((randomGreedyIndepSet (G.induce {v : V | v ≠ x}) τ).card : ℝ)
  have hsum : ∑ σ : V ≃ Fin (Fintype.card V), ((randomGreedyIndepSet G σ).card : ℝ) =
      ((Fintype.card V).factorial : ℝ) +
        ∑ σ : V ≃ Fin (Fintype.card V), f (restrictOrdering (· ≠ x) σ) := by
    have hpt : ∀ σ : V ≃ Fin (Fintype.card V),
        ((randomGreedyIndepSet G σ).card : ℝ) = 1 + f (restrictOrdering (· ≠ x) σ) := fun σ ↦ by
      change ((randomGreedyIndepSet G σ).card : ℝ) =
        1 + ((randomGreedyIndepSet (G.induce {v : V | v ≠ x})
          (restrictOrdering (· ≠ x) σ)).card : ℝ)
      exact_mod_cast card_randomGreedyIndepSet_of_isIsolated G σ hx
    rw [Finset.sum_congr rfl (fun σ _ ↦ hpt σ), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul, mul_one]
  rw [hsum, mul_add, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    sum_restrictOrdering_eq (· ≠ x) f]
  rfl

private lemma card_ne_add_one {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V) : Fintype.card {v : V // v ≠ u} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ]
  exact Nat.sub_add_cancel NeZero.one_le

private def insertZeroOrdering {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V)
    (τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) : V ≃ Fin (Fintype.card V) where
  toFun v := if hv : v = u then ⟨0, NeZero.pos _⟩
    else ⟨(τ ⟨v, hv⟩).val + 1, by have := card_ne_add_one u; omega⟩
  invFun i := if hi : i.val = 0 then u
    else (τ.symm ⟨i.val - 1, by have := card_ne_add_one u; omega⟩).val
  left_inv v := by by_cases hv : v = u <;> simp [hv]
  right_inv i := by
    by_cases hi : i.val = 0
    · exact Fin.ext (by simp [hi])
    · let v := if hi : i.val = 0 then u
        else (τ.symm ⟨i.val - 1, by have := card_ne_add_one u; omega⟩).val
      have hv : v = (τ.symm ⟨i.val - 1, by have := card_ne_add_one u; omega⟩).val :=
        dite_eq_right hi
      have hne : v ≠ u := hv ▸ (τ.symm ⟨i.val - 1, by have := card_ne_add_one u; omega⟩).property
      have htau : τ ⟨v, hne⟩ = ⟨i.val - 1, by have := card_ne_add_one u; omega⟩ := by
        convert τ.apply_symm_apply ⟨i.val - 1, by have := card_ne_add_one u; omega⟩
      refine Fin.ext ?_
      change (if h : v = u then (⟨0, NeZero.pos _⟩ : Fin (Fintype.card V))
        else ⟨(τ ⟨v, h⟩).val + 1, by have := card_ne_add_one u; omega⟩).val = i.val
      rw [dite_eq_right hne]
      simp only [htau]
      omega

private lemma insertZeroOrdering_ne {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (u : V)
    (τ : {v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) {v : V} (hv : v ≠ u) :
    (insertZeroOrdering u τ v).val = (τ ⟨v, hv⟩).val + 1 := by
  change (if h : v = u then (⟨0, NeZero.pos _⟩ : Fin (Fintype.card V))
    else ⟨(τ ⟨v, h⟩).val + 1, by have := card_ne_add_one u; omega⟩).val = (τ ⟨v, hv⟩).val + 1
  rw [dite_eq_right hv]

private def firstVertEquiv {V : Type*} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (u : V) :
    {σ : V ≃ Fin (Fintype.card V) // σ u = 0} ≃
      ({v : V // v ≠ u} ≃ Fin (Fintype.card {v : V // v ≠ u})) where
  toFun σ := restrictOrdering (· ≠ u) σ.val
  invFun τ := ⟨insertZeroOrdering u τ, by ext; simp [insertZeroOrdering]⟩
  left_inv σ := Subtype.ext (eq_of_lt_iff_lt _ _ fun x y ↦ by
    have h0 : (insertZeroOrdering u (restrictOrdering (· ≠ u) σ.val) u).val = 0 := by
      simp [insertZeroOrdering]
    rcases eq_or_ne x u with hx | hx <;> rcases eq_or_ne y u with hy | hy
    · rw [hx, hy]
      simp only [lt_self_iff_false]
    · rw [Fin.lt_def, Fin.lt_def, hx, h0, insertZeroOrdering_ne u _ hy, σ.property, Fin.val_zero]
      exact iff_of_true (Nat.succ_pos _)
        (Fin.pos_iff_ne_zero.mpr fun h ↦ hy (σ.val.injective (h.trans σ.property.symm)))
    · rw [Fin.lt_def, Fin.lt_def, hy, h0, insertZeroOrdering_ne u _ hx, σ.property, Fin.val_zero]
      exact iff_of_false (Nat.not_lt_zero _) (Fin.not_lt_zero _)
    · rw [Fin.lt_def, insertZeroOrdering_ne u _ hx, insertZeroOrdering_ne u _ hy,
        Nat.add_lt_add_iff_right]
      exact restrictOrdering_lt_iff)
  right_inv τ := eq_of_lt_iff_lt _ _ fun x y ↦ by
    rw [restrictOrdering_lt_iff, Fin.lt_def, insertZeroOrdering_ne u τ x.property,
      insertZeroOrdering_ne u τ y.property]
    exact Nat.add_lt_add_iff_right

private lemma inv_factorial_mul_sum_first_eq {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero (Fintype.card V)] (G : SimpleGraph V) (u : V) (g : ℕ → ℝ) :
    ((Fintype.card {v : V // v ≠ u}).factorial : ℝ)⁻¹ *
        ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
          g ((randomGreedyIndepSet G σ).card) =
      ((Fintype.card (residualVerts G u)).factorial : ℝ)⁻¹ *
        ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
          g (1 + (randomGreedyIndepSet (residualGraph G u) η).card) := by
  classical
  let V' := {v : V // v ≠ u}
  let Q : V' → Prop := fun x ↦ x.val ∈ residualVerts G u
  let H : SimpleGraph {x : V' // Q x} := (G.induce {v : V | v ≠ u}).induce {x : V' | Q x}
  let eSub : {x : V' // Q x} ≃ residualVerts G u :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ≠ u) (· ∈ residualVerts G u)).trans
      (Equiv.subtypeEquivRight fun v ↦ and_iff_right_of_imp fun hv ↦ hv.1)
  let eGraph : H ≃g residualGraph G u := ⟨eSub, Iff.rfl⟩
  have hsum1 : ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
      g ((randomGreedyIndepSet G σ).card) =
      ∑ τ : V' ≃ Fin (Fintype.card V'),
        g (1 + (randomGreedyIndepSet H (restrictOrdering Q τ)).card) := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      (({ toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩
          invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } :
        (Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0) :
          Type _) ≃ {σ : V ≃ Fin (Fintype.card V) // σ u = 0}).trans (firstVertEquiv u))
      _ _ fun ⟨σ, hσ⟩ ↦ ?_
    rw [card_randomGreedyIndepSet_of_first G σ (Finset.mem_filter.mp hσ).2,
      (card_randomGreedyIndepSet_iso eGraph _ _ fun a b ↦ by
        rw [restrictOrdering_lt_iff, restrictOrdering_lt_iff, restrictOrdering_lt_iff]
        rfl)]
    rfl
  rw [hsum1, sum_restrictOrdering_eq Q (fun ρ ↦ g (1 + (randomGreedyIndepSet H ρ).card)),
    show ((Fintype.card {x : V' // Q x}).factorial : ℝ) =
      ((Fintype.card (residualVerts G u)).factorial : ℝ) by rw [Fintype.card_congr eSub]]
  exact congrArg _ (Fintype.sum_equiv (orderingEquivOfIso eGraph) _ _ fun ρ ↦ by
    rw [card_randomGreedyIndepSet_orderingEquivOfIso])

private lemma avg_comp_card_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ → ℝ) :
    ((Fintype.card V).factorial : ℝ)⁻¹ *
        ∑ σ : V ≃ Fin (Fintype.card V), g ((randomGreedyIndepSet G σ).card) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : V,
        ((Fintype.card (residualVerts G u)).factorial : ℝ)⁻¹ *
          ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
            g (1 + (randomGreedyIndepSet (residualGraph G u) η).card) := by
  have hpart : ∑ σ : V ≃ Fin (Fintype.card V), g ((randomGreedyIndepSet G σ).card) =
      ∑ u : V, ∑ σ ∈ Finset.univ.filter (fun σ : V ≃ Fin (Fintype.card V) ↦ σ u = 0),
        g ((randomGreedyIndepSet G σ).card) := by
    refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : V ≃ Fin (Fintype.card V) ↦ σ.symm 0)
      (fun _ _ ↦ Finset.mem_univ _) _).symm.trans ?_
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  rw [hpart, Finset.mul_sum (R := ℝ), Finset.mul_sum (R := ℝ)]
  refine Fintype.sum_congr (α := V) (M := ℝ) _ _ fun u ↦ ?_
  have hcard_u : Fintype.card V = Fintype.card {v : V // v ≠ u} + 1 := (card_ne_add_one u).symm
  rw [show ((Fintype.card V).factorial : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card {v : V // v ≠ u}).factorial : ℝ) by
        conv_lhs => rw [hcard_u]
        rw [Nat.factorial_succ, ← hcard_u, Nat.cast_mul], mul_inv, mul_assoc]
  exact congrArg _ (inv_factorial_mul_sum_first_eq G u g)

/-- First-choice conditioning identity for `greedyIndepMean`. -/
theorem greedyIndepMean_eq_average {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    greedyIndepMean G =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (1 + greedyIndepMean (residualGraph G u)) := by
  classical
  rw [greedyIndepMean_eq_sum, avg_comp_card_eq G (fun k ↦ (k : ℝ))]
  refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [show ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
      ((1 + (randomGreedyIndepSet (residualGraph G u) η).card : ℕ) : ℝ) =
      ((Fintype.card (residualVerts G u)).factorial : ℝ) +
        ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
          ((randomGreedyIndepSet (residualGraph G u) η).card : ℝ) by
        simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_equiv (Fintype.equivFin (residualVerts G u))],
    mul_add, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    greedyIndepMean_eq_sum]

/-- Zero-sum centered first-choice deviations for `greedyIndepMean`. -/
theorem sum_greedyIndepMean_sub_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ u : V, (greedyIndepMean G - (1 + greedyIndepMean (residualGraph G u))) = 0 := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · simp
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card V : ℝ) * greedyIndepMean G =
        ∑ u : V, (1 + greedyIndepMean (residualGraph G u)) by
          rw [greedyIndepMean_eq_average G,
            mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)], sub_self]

/-- Law of total variance under first-choice conditioning for `greedyIndepVar`. -/
theorem greedyIndepVar_eq_average_add {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    greedyIndepVar G =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : V, greedyIndepVar (residualGraph G u) +
        (Fintype.card V : ℝ)⁻¹ *
          ∑ u : V, (greedyIndepMean G - (1 + greedyIndepMean (residualGraph G u))) ^ 2 := by
  classical
  let μ := greedyIndepMean G
  rw [greedyIndepVar_eq_sum, avg_comp_card_eq G (fun k ↦ ((k : ℝ) - μ) ^ 2)]
  have hterm : ∀ u : V,
      ((Fintype.card (residualVerts G u)).factorial : ℝ)⁻¹ *
          ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
            (((1 + (randomGreedyIndepSet (residualGraph G u) η).card : ℕ) : ℝ) - μ) ^ 2 =
        greedyIndepVar (residualGraph G u) +
          (μ - (1 + greedyIndepMean (residualGraph G u))) ^ 2 := by
    intro u
    let μu := greedyIndepMean (residualGraph G u)
    let c : ℝ := ((Fintype.card (residualVerts G u)).factorial : ℝ)
    have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : c⁻¹ * ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
        2 * (1 + μu - μ) * (((randomGreedyIndepSet (residualGraph G u) η).card : ℝ) - μu) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_equiv (Fintype.equivFin (residualVerts G u)), nsmul_eq_mul,
        show ∑ η : residualVerts G u ≃ Fin (Fintype.card (residualVerts G u)),
            ((randomGreedyIndepSet (residualGraph G u) η).card : ℝ) = c * μu by
          dsimp only [μu, c]
          rw [greedyIndepMean_eq_sum (residualGraph G u), ← mul_assoc, mul_inv_cancel₀ hc_ne,
            one_mul], sub_self, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun η _ ↦ show
        (((1 + (randomGreedyIndepSet (residualGraph G u) η).card : ℕ) : ℝ) - μ) ^ 2 =
          (((randomGreedyIndepSet (residualGraph G u) η).card : ℝ) - μu) ^ 2 +
            2 * (1 + μu - μ) * (((randomGreedyIndepSet (residualGraph G u) η).card : ℝ) - μu) +
            (μ - (1 + μu)) ^ 2 by push_cast; ring),
      Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add,
      ← greedyIndepVar_eq_sum (residualGraph G u), h2, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin (residualVerts G u)), nsmul_eq_mul,
      inv_mul_cancel_left₀ hc_ne, add_zero]
  rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), Finset.sum_add_distrib, mul_add]

end MeanAndVariance

/-! ### Concrete Benchmark Evaluations -/

section BenchmarkWitnesses

private lemma completeGraph_fin_two_res_empty (u : Fin 2) :
    IsEmpty (residualVerts (⊤ : SimpleGraph (Fin 2)) u) :=
  ⟨fun ⟨v, hv⟩ ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩

/-- On the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`), `greedyIndepMean` equals `1`. -/
theorem greedyIndepMean_completeGraph_fin_two : greedyIndepMean (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have := completeGraph_fin_two_res_empty
  simpa [greedyIndepMean_of_isEmpty] using greedyIndepMean_eq_average (⊤ : SimpleGraph (Fin 2))

/-- On the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`), `greedyIndepVar` equals `0`. -/
theorem greedyIndepVar_completeGraph_fin_two : greedyIndepVar (⊤ : SimpleGraph (Fin 2)) = 0 := by
  have := completeGraph_fin_two_res_empty
  simpa [greedyIndepVar_of_isEmpty, greedyIndepMean_of_isEmpty,
    greedyIndepMean_completeGraph_fin_two] using
    greedyIndepVar_eq_average_add (⊤ : SimpleGraph (Fin 2))

private lemma starGraph_fin_three_res0_empty :
    IsEmpty (residualVerts (starGraph (0 : Fin 3)) 0) :=
  ⟨fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp_all⟩

private lemma starGraph_fin_three_res_subsingleton (u : Fin 3) (hu : u ≠ 0) :
    Subsingleton (residualVerts (starGraph (0 : Fin 3)) u) :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    rw [mem_residualVerts_iff, starGraph_adj] at ha hb
    fin_cases u <;> fin_cases a <;> fin_cases b <;> simp_all⟩

private lemma card_starGraph_fin_three_res (u : Fin 3) (hu : u ≠ 0) :
    Fintype.card (residualVerts (starGraph (0 : Fin 3)) u) = 1 := by
  have := starGraph_fin_three_res_subsingleton u hu
  fin_cases u
  · exact False.elim (hu rfl)
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨2, by simp⟩, fun y ↦ Subsingleton.elim y _⟩
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun y ↦ Subsingleton.elim y _⟩

/-- On the 3-vertex star graph $S_2$ (`starGraph (0 : Fin 3)`), `greedyIndepMean` equals `5 / 3`. -/
theorem greedyIndepMean_starGraph_fin_three : greedyIndepMean (starGraph (0 : Fin 3)) = 5 / 3 := by
  have := starGraph_fin_three_res0_empty
  have := starGraph_fin_three_res_subsingleton 1 (by decide)
  have := starGraph_fin_three_res_subsingleton 2 (by decide)
  rw [greedyIndepMean_eq_average, Fin.sum_univ_three,
    greedyIndepMean_of_isEmpty (residualGraph (starGraph (0 : Fin 3)) 0),
    greedyIndepMean_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 1),
    greedyIndepMean_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 2),
    card_starGraph_fin_three_res 1 (by decide), card_starGraph_fin_three_res 2 (by decide)]
  norm_num

/-- On the 3-vertex star graph $S_2$ (`starGraph (0 : Fin 3)`), `greedyIndepVar` equals `2 / 9`. -/
theorem greedyIndepVar_starGraph_fin_three : greedyIndepVar (starGraph (0 : Fin 3)) = 2 / 9 := by
  have := starGraph_fin_three_res0_empty
  have := starGraph_fin_three_res_subsingleton 1 (by decide)
  have := starGraph_fin_three_res_subsingleton 2 (by decide)
  rw [greedyIndepVar_eq_average_add, greedyIndepMean_starGraph_fin_three,
    Fin.sum_univ_three, Fin.sum_univ_three,
    greedyIndepVar_of_isEmpty (residualGraph (starGraph (0 : Fin 3)) 0),
    greedyIndepVar_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 1),
    greedyIndepVar_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 2),
    greedyIndepMean_of_isEmpty (residualGraph (starGraph (0 : Fin 3)) 0),
    greedyIndepMean_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 1),
    greedyIndepMean_of_subsingleton (residualGraph (starGraph (0 : Fin 3)) 2),
    card_starGraph_fin_three_res 1 (by decide), card_starGraph_fin_three_res 2 (by decide)]
  norm_num

end BenchmarkWitnesses

end SimpleGraph

end
