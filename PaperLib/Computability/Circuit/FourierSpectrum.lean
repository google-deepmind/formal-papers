module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Computability.Circuit.RandomRestriction
public import PaperLib.Computability.Circuit.UnboundedFanIn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.MultiSwitching

/-!
# Fourier L1 spectrum bounds for bounded-depth Boolean circuits

This module establishes level-`k` Fourier `L₁` norm bounds for decision trees, bounded-width DNFs,
and bounded-depth unbounded fan-in Boolean circuits (`AC⁰`) under standard Lean axioms, building
on Håstad's multi-switching lemma in `PaperLib.Computability.Circuit.MultiSwitching`.

## Main definitions

* `PaperLib.Computability.fourierL1`: level-`k` Fourier `L₁` norm `∑_{|S|=k} |f̂(S)|`.

## Main results

* `PaperLib.Computability.fourierL1_eq_sum`: sum expansion `L_{1, k}(g) = ∑_{|S|=k} |ĝ(S)|`.
* `PaperLib.Computability.fourierL1_signVal_decisionTree_le`: `L_{1, k}(t) ≤ C(t.depth, k)`.
* `PaperLib.Computability.fourierL1_signVal_dnf_le`: `L_{1, k}(F) ≤ (32 * w)^k` for width-`w` DNFs.
* `PaperLib.Computability.fourierL1_signVal_le_of_circuit_andOrDepth`: explicit-constant Tal bound
  `L_{1, k}(f) ≤ (32 * (1536 * Real.log m)^(d - 1))^k` for depth-`d`, size-`m` circuits.
* `PaperLib.Computability.fourierL1_signVal_le_universal_of_circuit_andOrDepth`: universal-constant
  form `L_{1, k}(f) ≤ ((49152 * Real.log m)^(d - 1))^k` for `d ≥ 2`.
* `PaperLib.Computability.exists_const_fourierL1_signVal_le_of_circuit_andOrDepth`: fixed-depth
  form `L_{1, k}(f) ≤ 2 * (C * (Real.log m)^(d - 1))^k`.

## References

* A. Tal, *Tight Bounds on the Fourier Spectrum of AC⁰*, Proceedings of the 32nd Computational
  Complexity Conference (CCC 2017), LIPIcs 79, 2017, Theorem 1.1 & Theorem 37(3),
  doi:10.4230/LIPIcs.CCC.2017.15.
* J. Håstad, *On the correlation of parity and small-depth circuits*, SIAM Journal on Computing
  43(5), 2014, 1699–1708, doi:10.1137/120897432.
-/

public section

noncomputable section

open Finset PaperLib.BooleanFunction
open _root_.BooleanCircuit (UnboundedCircuit UnboundedGate Wire)
open scoped BigOperators

namespace PaperLib.Computability

/-! ### Self-contained Fourier, decision-tree, and canonical-tree helpers -/

/-- Minimum depth of a Boolean decision tree computing `f : (ι → Bool) → Bool`. -/
@[expose] noncomputable def dtComplexity {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι Bool, (∀ x, t.eval x = f x) ∧ t.depth ≤ d}

private def fullTree {ι : Type*} [DecidableEq ι] :
    List ι → (ι → Bool) → ((ι → Bool) → Bool) → DecisionTree ι Bool
  | [], acc, f => .leaf (f acc)
  | v :: vs, acc, f =>
    .node v (fullTree vs (Function.update acc v false) f)
      (fullTree vs (Function.update acc v true) f)

private lemma fullTree_eval {ι : Type*} [DecidableEq ι] :
    ∀ (vs : List ι) (acc : ι → Bool) (f : (ι → Bool) → Bool) (x : ι → Bool),
      (∀ i, i ∉ vs → acc i = x i) → (fullTree vs acc f).eval x = f x
  | [], acc, f, x, h => by
    have hEq : acc = x := funext fun i ↦ h i (by simp)
    simp [fullTree, DecisionTree.eval, hEq]
  | v :: vs, acc, f, x, h => by
    cases hx : x v
    · simp only [fullTree, DecisionTree.eval, hx, Bool.cond_false]
      exact fullTree_eval vs _ f x fun i hi ↦ by
        by_cases hiv : i = v
        · subst hiv; simp [hx]
        · simp [hiv, h i (by simp [hiv, hi])]
    · simp only [fullTree, DecisionTree.eval, hx, Bool.cond_true]
      exact fullTree_eval vs _ f x fun i hi ↦ by
        by_cases hiv : i = v
        · subst hiv; simp [hx]
        · simp [hiv, h i (by simp [hiv, hi])]

private lemma dtComplexity_le_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} {d : ℕ} :
    dtComplexity f ≤ d ↔ ∃ t : DecisionTree ι Bool, (∀ x, t.eval x = f x) ∧ t.depth ≤ d := by
  classical
  have hne : {k : ℕ | ∃ t : DecisionTree ι Bool, (∀ x, t.eval x = f x) ∧ t.depth ≤ k}.Nonempty :=
    ⟨(fullTree Finset.univ.toList (fun _ ↦ false) f).depth,
      fullTree Finset.univ.toList (fun _ ↦ false) f,
      fun x ↦ fullTree_eval _ _ f x fun i hi ↦
        (hi (Finset.mem_toList.mpr (Finset.mem_univ i))).elim, le_rfl⟩
  refine ⟨fun h ↦ ?_, fun ht ↦ Nat.sInf_le ht⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne; exact ⟨t, ht, hd.trans h⟩

private def dtMap {ι α β : Type*} (g : α → β) : DecisionTree ι α → DecisionTree ι β
  | .leaf a => .leaf (g a)
  | .node i lo hi => .node i (dtMap g lo) (dtMap g hi)

private lemma dtMap_eval {ι α β : Type*} (g : α → β) (x : ι → Bool) :
    ∀ t : DecisionTree ι α, (dtMap g t).eval x = g (t.eval x)
  | .leaf _ => rfl
  | .node i lo hi => by cases hx : x i <;> simp [dtMap, DecisionTree.eval, hx, dtMap_eval]

private lemma dtMap_depth {ι α β : Type*} (g : α → β) :
    ∀ t : DecisionTree ι α, (dtMap g t).depth = t.depth
  | .leaf _ => rfl
  | .node _ lo hi => by simp [dtMap, DecisionTree.depth, dtMap_depth]

private lemma dtComplexity_comp_bne {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (b : Bool) :
    dtComplexity (fun x ↦ f x != b) = dtComplexity f := by
  have hle (g : (ι → Bool) → Bool) : dtComplexity (fun x ↦ g x != b) ≤ dtComplexity g := by
    obtain ⟨t, ht, hd⟩ := dtComplexity_le_iff.mp (le_refl (dtComplexity g))
    exact dtComplexity_le_iff.mpr ⟨dtMap (· != b) t, fun x ↦ by rw [dtMap_eval, ht],
      (dtMap_depth _ t).le.trans hd⟩
  refine le_antisymm (hle f) ?_
  conv_lhs => rw [show f = fun x ↦ (f x != b) != b from funext fun x ↦ by
    cases f x <;> cases b <;> rfl]
  exact hle _

private lemma abs_fourierCoeff_le_one_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1) (S : Finset ι) : |fourierCoeff g S| ≤ 1 :=
  (abs_fourierCoeff_le_expect_abs g S).trans <|
    (expect_le_expect fun x _ ↦ hg x).trans_eq (by simp [expect_const univ_nonempty])

private lemma chi_update_of_mem {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∈ S)
    (x : ι → Bool) (b : Bool) :
    chi ℝ S (Function.update x i b) = (-1 : ℝ) ^ b.toNat * chi ℝ (S.erase i) x := by
  rw [chi, ← mul_prod_erase S _ hi, Function.update_self, chi]
  congr 1; exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]

private lemma fourierCoeff_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f₀ f₁ : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S =
      (fourierCoeff f₀ S + fourierCoeff f₁ S) / 2 +
        (fourierCoeff f₀ (symmDiff {i} S) - fourierCoeff f₁ (symmDiff {i} S)) / 2 := by
  have hpt (x : ι → Bool) :
      cond (x i) (f₁ x) (f₀ x) * chi ℝ S x =
        ((f₀ x * chi ℝ S x + f₁ x * chi ℝ S x) +
          (f₀ x * chi ℝ (symmDiff {i} S) x - f₁ x * chi ℝ (symmDiff {i} S) x)) / 2 := by
    have hchi : chi ℝ {i} x * chi ℝ S x = chi ℝ (symmDiff {i} S) x := chi_mul_chi {i} S x
    have hi_val : chi ℝ {i} x = if x i then (-1 : ℝ) else 1 := by
      simp only [chi, prod_singleton]; cases x i <;> simp
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hi_val
      have : chi ℝ (symmDiff {i} S) x = chi ℝ S x := by rw [← hchi, hi_val, one_mul]
      rw [this]; simp only [Bool.cond_false]; ring
    · simp only [hx, ↓reduceIte] at hi_val
      have : chi ℝ (symmDiff {i} S) x = -chi ℝ S x := by rw [← hchi, hi_val, neg_one_mul]
      rw [this]; simp only [Bool.cond_true]; ring
  simp only [fourierCoeff, hpt, Fintype.expect_eq_sum_div_card]
  simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_sub_distrib]; ring

private def emptyPA {ι : Type*} : PartialAssignment ι := fun _ ↦ none

private lemma fill_emptyPA {ι : Type*} (x : ι → Bool) :
    (emptyPA : PartialAssignment ι).fill x = x := rfl

private lemma fill_fill_of_extends {ι : Type*} {ρ ρ₀ : PartialAssignment ι} (h : ρ.Extends ρ₀)
    (x : ι → Bool) : ρ₀.fill (ρ.fill x) = ρ.fill x := funext fun i ↦ by
  cases hρ₀ : ρ₀ i with
  | none => simp [PartialAssignment.fill, hρ₀]
  | some b => simp [PartialAssignment.fill, hρ₀, h i b hρ₀]

private def queryList {ι : Type*} [DecidableEq ι] :
    List ι → PartialAssignment ι → (PartialAssignment ι → DecisionTree ι Bool) →
    DecisionTree ι Bool
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont =>
    .node v (queryList vs (Function.update ρ v (some false)) cont)
      (queryList vs (Function.update ρ v (some true)) cont)

private lemma queryList_eval {ι : Type*} [DecidableEq ι] :
    ∀ (vs : List ι) (ρ : PartialAssignment ι)
      (cont : PartialAssignment ι → DecisionTree ι Bool) (x : ι → Bool),
      (queryList vs ρ cont).eval x = (cont (ρ.assign vs.toFinset x)).eval x
  | [], ρ, cont, x => by
    have h : ρ.assign ∅ x = ρ := funext fun i ↦ by simp [PartialAssignment.assign]
    simp [queryList, h]
  | v :: vs, ρ, cont, x => by
    have hupd (b : Bool) (hxv : x v = b) :
        PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset x =
          ρ.assign (v :: vs).toFinset x := funext fun i ↦ by
      simp only [PartialAssignment.assign, List.toFinset_cons, mem_insert]
      by_cases hi : i ∈ vs.toFinset
      · simp [hi]
      · by_cases hiv : i = v
        · subst hiv; simp [hi, hxv]
        · simp [hi, hiv]
    cases hx : x v
    · simp only [queryList, DecisionTree.eval, hx, Bool.cond_false]
      rw [queryList_eval vs _ cont x, hupd false hx]
    · simp only [queryList, DecisionTree.eval, hx, Bool.cond_true]
      rw [queryList_eval vs _ cont x, hupd true hx]

private lemma queryList_depth_le {ι : Type*} [DecidableEq ι] :
    ∀ (vs : List ι), vs.Nodup → ∀ (ρ : PartialAssignment ι)
      (cont : PartialAssignment ι → DecisionTree ι Bool) (d : ℕ),
      (∀ x : ι → Bool, vs.length + (cont (ρ.assign vs.toFinset x)).depth ≤ d) →
      (queryList vs ρ cont).depth ≤ d
  | [], _, ρ, cont, d, hd => by
    have h : ρ.assign ∅ (fun _ ↦ false) = ρ := funext fun i ↦ by simp [PartialAssignment.assign]
    simpa [queryList, h] using hd (fun _ ↦ false)
  | v :: vs, hnd, ρ, cont, d, hd => by
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    have hd1 : 1 ≤ d := by have := hd (fun _ ↦ false); simp at this; omega
    have hbranch (b : Bool) : (queryList vs (Function.update ρ v (some b)) cont).depth ≤ d - 1 := by
      refine queryList_depth_le vs hvs _ cont (d - 1) fun x ↦ ?_
      have hassign : PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset x =
          ρ.assign (v :: vs).toFinset (Function.update x v b) := funext fun i ↦ by
        simp only [PartialAssignment.assign, List.toFinset_cons, mem_insert]
        by_cases hi : i ∈ vs.toFinset
        · have hne : i ≠ v := fun h ↦ hv (List.mem_toFinset.mp (h ▸ hi))
          simp [hi, hne]
        · by_cases hiv : i = v
          · subst hiv; simp [hi]
          · simp [hi, hiv]
      have h' := hd (Function.update x v b)
      rw [hassign]; simp only [List.length_cons] at h'; omega
    simp only [queryList, DecisionTree.depth]
    have := max_le (hbranch false) (hbranch true); omega

private lemma dnf_eval_eq_of_queried_eq_nil {ι : Type*} {F : DNF ι} {ρ : PartialAssignment ι}
    (hq : F.queried ρ = []) (x y : ι → Bool) : F.eval (ρ.fill x) = F.eval (ρ.fill y) := by
  unfold DNF.queried at hq
  cases hf : F.firstTerm ρ with
  | none =>
    have hall : ∀ t ∈ F, t.falsified ρ = true := fun t ht ↦ by
      have := List.find?_eq_none.mp hf t ht; simpa using this
    have hfalse (z : ι → Bool) : F.eval (ρ.fill z) = false := by
      rw [DNF.eval, List.any_eq_false]; intro t ht
      obtain ⟨l, hl, hρl⟩ := List.any_eq_true.mp (hall t ht)
      rw [Term.eval]; intro h
      have h1 := List.all_eq_true.mp h l hl
      cases hρ : ρ l.1 <;> simp_all [Literal.eval, PartialAssignment.fill]
    rw [hfalse x, hfalse y]
  | some t =>
    simp only [hf] at hq
    have ht_mem : t ∈ F := List.mem_of_find?_eq_some hf
    have ht_nf : t.falsified ρ = false := by simpa using List.find?_some hf
    have htrue (z : ι → Bool) : F.eval (ρ.fill z) = true := by
      rw [DNF.eval, List.any_eq_true]; refine ⟨t, ht_mem, ?_⟩
      rw [Term.eval, List.all_eq_true]; intro l hl
      cases hρl : ρ l.1 with
      | none =>
        have hmem : l.1 ∈ t.freeVars ρ :=
          List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hρl]⟩, rfl⟩
        rw [hq] at hmem; cases hmem
      | some b =>
        have hnb : b ≠ !l.2 := fun h ↦ by
          have : t.falsified ρ = true := by
            simp only [Term.falsified, List.any_eq_true]; exact ⟨l, hl, by simp [hρl, h]⟩
          rw [ht_nf] at this; cases this
        have hbe : b = l.2 := by cases b <;> cases h2 : l.2 <;> simp_all
        simp [Literal.eval, PartialAssignment.fill, hρl, hbe]
    rw [htrue x, htrue y]

private def canonicalTreeAux {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι) :
    ℕ → PartialAssignment ι → DecisionTree ι Bool
  | 0, ρ => .leaf (F.eval (ρ.fill fun _ ↦ false))
  | n + 1, ρ =>
    if F.queried ρ = [] then .leaf (F.eval (ρ.fill fun _ ↦ false))
    else queryList (F.queried ρ) ρ (canonicalTreeAux F n)

private lemma canonicalTreeAux_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι) :
    ∀ (n : ℕ) (ρ : PartialAssignment ι), #ρ.free ≤ n →
      ∀ x : ι → Bool, (canonicalTreeAux F n ρ).eval x = F.eval (ρ.fill x)
  | 0, ρ, hfree, x => by
    have hq : F.queried ρ = [] := by
      by_contra hne; have := DNF.card_free_assign_lt hne x; omega
    exact dnf_eval_eq_of_queried_eq_nil hq _ x
  | n + 1, ρ, hfree, x => by
    unfold canonicalTreeAux
    split_ifs with hq
    · exact dnf_eval_eq_of_queried_eq_nil hq _ x
    · rw [queryList_eval]
      have hlt : #(ρ.assign (F.queried ρ).toFinset x).free ≤ n := by
        have := DNF.card_free_assign_lt hq x; omega
      rw [canonicalTreeAux_eval F n _ hlt x]
      have hfill : (ρ.assign (F.queried ρ).toFinset x).fill x = ρ.fill x := funext fun i ↦ by
        simp only [PartialAssignment.fill, PartialAssignment.assign]
        by_cases hi : i ∈ (F.queried ρ).toFinset
        · have hnone : ρ i = none := by
            simpa [PartialAssignment.free] using DNF.toFinset_queried_subset_free hi
          simp [hi, hnone]
        · simp [hi]
      rw [hfill]

private lemma queried_nodup {ι : Type*} {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) : (F.queried ρ).Nodup := by
  unfold DNF.queried
  cases hf : F.firstTerm ρ with
  | none => exact List.nodup_nil
  | some t =>
    exact (hnd t (List.mem_of_find?_eq_some hf)).sublist (List.filter_sublist.map Prod.fst)

private lemma canonicalTreeAux_depth_le {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) :
    ∀ (n : ℕ) (ρ : PartialAssignment ι) (d : ℕ), #ρ.free ≤ n →
      (∀ x : ι → Bool, F.pathLength ρ x ≤ d) → (canonicalTreeAux F n ρ).depth ≤ d
  | 0, ρ, d, _, _ => by simp [canonicalTreeAux, DecisionTree.depth]
  | n + 1, ρ, d, hfree, hpl => by
    unfold canonicalTreeAux
    split_ifs with hq
    · simp [DecisionTree.depth]
    · refine queryList_depth_le (F.queried ρ) (queried_nodup hnd ρ) ρ _ d fun x ↦ ?_
      have hlt : #(ρ.assign (F.queried ρ).toFinset x).free ≤ n := by
        have := DNF.card_free_assign_lt hq x; omega
      have hsub : ∀ y : ι → Bool,
          F.pathLength (ρ.assign (F.queried ρ).toFinset x) y ≤ d - (F.queried ρ).length := by
        intro y
        let z : ι → Bool := fun i ↦ if i ∈ (F.queried ρ).toFinset then x i else y i
        have hass : ρ.assign (F.queried ρ).toFinset z = ρ.assign (F.queried ρ).toFinset x :=
          funext fun i ↦ by
            simp only [PartialAssignment.assign, z]
            by_cases hi : i ∈ (F.queried ρ).toFinset <;> simp [hi]
        have hpl_eq : F.pathLength (ρ.assign (F.queried ρ).toFinset x) y =
            F.pathLength (ρ.assign (F.queried ρ).toFinset x) z := by
          have hall : ∀ (m : ℕ) (σ : PartialAssignment ι), #σ.free ≤ m →
              (∀ i, σ i = none → y i = z i) → F.pathLength σ y = F.pathLength σ z := by
            intro m; induction m with
            | zero =>
              intro σ hm _
              have hqσ : F.queried σ = [] := by
                by_contra hne; have := DNF.card_free_assign_lt hne y; omega
              rw [DNF.pathLength_of_queried_eq_nil hqσ, DNF.pathLength_of_queried_eq_nil hqσ]
            | succ m ih =>
              intro σ hm hagree
              by_cases hqσ : F.queried σ = []
              · rw [DNF.pathLength_of_queried_eq_nil hqσ, DNF.pathLength_of_queried_eq_nil hqσ]
              · rw [DNF.pathLength_of_queried_ne_nil hqσ, DNF.pathLength_of_queried_ne_nil hqσ]
                have hassy : σ.assign (F.queried σ).toFinset y =
                    σ.assign (F.queried σ).toFinset z := funext fun i ↦ by
                  simp only [PartialAssignment.assign]
                  by_cases hi : i ∈ (F.queried σ).toFinset
                  · have hnone : σ i = none := by
                      simpa [PartialAssignment.free] using DNF.toFinset_queried_subset_free hi
                    simp [hi, hagree i hnone]
                  · simp [hi]
                rw [hassy, ih _ (by have := DNF.card_free_assign_lt hqσ z; omega) fun i hi ↦
                  hagree i (by
                    have hi' : i ∈ (σ.assign (F.queried σ).toFinset z).free := by
                      simp [PartialAssignment.free, hi]
                    rw [PartialAssignment.free_assign] at hi'
                    simpa [PartialAssignment.free] using (mem_sdiff.mp hi').1)]
          refine hall #(ρ.assign (F.queried ρ).toFinset x).free _ le_rfl fun i hi ↦ ?_
          have hni : i ∉ (F.queried ρ).toFinset := fun h ↦ by
            simp [PartialAssignment.assign, h] at hi
          simp [z, List.mem_toFinset.not.mp hni]
        have hz := hpl z; rw [DNF.pathLength_of_queried_ne_nil hq, hass] at hz
        rw [hpl_eq]; omega
      have hdep := canonicalTreeAux_depth_le hnd n _ (d - (F.queried ρ).length) hlt hsub
      have hle : (F.queried ρ).length ≤ d := by
        have := hpl x; rw [DNF.pathLength_of_queried_ne_nil hq] at this; omega
      omega

private def canonicalTree {ι : Type*} [Fintype ι] [DecidableEq ι] (F : DNF ι)
    (ρ : PartialAssignment ι) : DecisionTree ι Bool :=
  canonicalTreeAux F #ρ.free ρ

private lemma eval_canonicalTree {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    (ρ : PartialAssignment ι) (x : ι → Bool) :
    (canonicalTree F ρ).eval x = F.eval (ρ.fill x) :=
  canonicalTreeAux_eval F #ρ.free ρ le_rfl x

private lemma depth_canonicalTree_le {ι : Type*} [Fintype ι] [DecidableEq ι] {F : DNF ι}
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (ρ : PartialAssignment ι) :
    (canonicalTree F ρ).depth ≤ univ.sup (F.pathLength ρ) :=
  canonicalTreeAux_depth_le hnd #ρ.free ρ _ le_rfl fun x ↦ le_sup (mem_univ x)

private lemma dtComplexity_lt_of_forall_pathLength_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) {ρ : PartialAssignment ι} {q : ℕ}
    (hq : 1 ≤ q) (h : ∀ x : ι → Bool, F.pathLength ρ x < q) :
    dtComplexity (fun x ↦ F.eval (ρ.fill x)) < q := by
  have hle : dtComplexity (fun x ↦ F.eval (ρ.fill x)) ≤ q - 1 :=
    dtComplexity_le_iff.mpr ⟨canonicalTree F ρ, eval_canonicalTree ρ,
      canonicalTreeAux_depth_le hnd #ρ.free ρ (q - 1) le_rfl fun x ↦ by have := h x; omega⟩
  omega

/-! ### Level-`k` Fourier `L₁` norm and basic properties -/

/-- The **level-`k` Fourier `L₁` norm** of a real-valued function on the Boolean cube:
`L_{1, k}(g) = ∑_{|S| = k} |ĝ(S)|`. -/
@[expose] def fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, |fourierCoeff g S|

section BasicL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fourierL1_eq_sum (g : (ι → Bool) → ℝ) (k : ℕ) :
    fourierL1 g k = ∑ S : Finset ι with #S = k, |fourierCoeff g S| := by
  rfl

theorem fourierL1_nonneg (g : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ fourierL1 g k :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem fourierL1_congr {g₁ g₂ : (ι → Bool) → ℝ} (h : ∀ x, g₁ x = g₂ x) (k : ℕ) :
    fourierL1 g₁ k = fourierL1 g₂ k := by
  have heq : g₁ = g₂ := funext h
  rw [heq]

theorem fourierL1_neg (g : (ι → Bool) → ℝ) (k : ℕ) :
    fourierL1 (fun x ↦ -g x) k = fourierL1 g k := by
  unfold fourierL1
  refine sum_congr rfl fun S _ ↦ ?_
  have h : fourierCoeff (fun x ↦ -g x) S = -fourierCoeff g S := by
    simp only [fourierCoeff, neg_mul, Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div]
  rw [h, abs_neg]

theorem fourierL1_signVal_not (f : (ι → Bool) → Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (!f x)) k = fourierL1 (fun x ↦ signVal (f x)) k := by
  have h : (fun x ↦ signVal (!f x)) = fun x ↦ -signVal (f x) := by
    funext x
    cases f x <;> simp [signVal]
  rw [h, fourierL1_neg]

theorem fourierL1_signVal_bne (f : (ι → Bool) → Bool) (b : Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x != b)) k = fourierL1 (fun x ↦ signVal (f x)) k := by
  cases b
  · simp only [Bool.bne_false]
  · simpa only [Bool.bne_true] using fourierL1_signVal_not f k

theorem fourierL1_zero_le_one_of_abs_le_one {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    fourierL1 g 0 ≤ 1 := by
  unfold fourierL1
  have hset : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
    ext S; simp [card_eq_zero]
  rw [hset, sum_singleton]
  exact abs_fourierCoeff_le_one_of_abs_le_one hg ∅

theorem fourierL1_const (c : ℝ) (k : ℕ) :
    fourierL1 (fun _ : ι → Bool ↦ c) k = if k = 0 then |c| else 0 := by
  unfold fourierL1
  split_ifs with hk
  · subst hk; rw [show (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} by ext; simp [card_eq_zero],
      sum_singleton, fourierCoeff_const, ite_eq_left rfl]
  · refine sum_eq_zero fun S hS ↦ ?_
    have hne : S ≠ ∅ := fun h0 ↦ hk <| by
      have := (mem_filter.1 hS).2; rw [h0, card_empty] at this; exact this.symm
    rw [fourierCoeff_const, ite_eq_right hne, abs_zero]

/-! ### Partial decision tree recursion for `fourierL1` -/

private lemma fourierCoeff_eq_zero_of_indep {g : (ι → Bool) → ℝ} {i : ι}
    (hg : ∀ x b, g (Function.update x i b) = g x) {S : Finset ι} (hi : i ∈ S) :
    fourierCoeff g S = 0 := by
  have hinv : Function.Involutive (fun x : ι → Bool ↦ Function.update x i (!x i)) := fun x ↦
    funext fun j ↦ by by_cases hji : j = i; · subst hji; simp
                      · simp [hji]
  have h1 : 𝔼 x : ι → Bool, g x * chi ℝ S x =
      𝔼 x : ι → Bool, g (Function.update x i (!x i)) * chi ℝ S (Function.update x i (!x i)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl).symm
  have h2 (x : ι → Bool) :
      g (Function.update x i (!x i)) * chi ℝ S (Function.update x i (!x i)) =
        -(g x * chi ℝ S x) := by
    have hsplit : chi ℝ S x = (-1 : ℝ) ^ (x i).toNat * chi ℝ (S.erase i) x := by
      rw [chi, ← mul_prod_erase S _ hi, ← chi]
    rw [hg x (!x i), chi_update_of_mem hi, hsplit]; cases x i <;> norm_num
  have h3 : fourierCoeff g S = -fourierCoeff g S := by
    unfold fourierCoeff; conv_lhs => rw [h1]
    simp_rw [h2]; rw [Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div,
      ← Fintype.expect_eq_sum_div_card]
  linarith

private lemma fourierL1_cond_succ_le {i : ι} {f₀ f₁ : (ι → Bool) → ℝ}
    (hf₀ : ∀ x b, f₀ (Function.update x i b) = f₀ x)
    (hf₁ : ∀ x b, f₁ (Function.update x i b) = f₁ x) (k : ℕ) :
    fourierL1 (fun x ↦ cond (x i) (f₁ x) (f₀ x)) (k + 1) ≤
      (fourierL1 f₀ (k + 1) + fourierL1 f₁ (k + 1)) / 2 +
        (fourierL1 f₀ k + fourierL1 f₁ k) / 2 := by
  unfold fourierL1
  rw [← sum_filter_add_sum_filter_not (univ.filter fun S : Finset ι ↦ #S = k + 1) (fun S ↦ i ∈ S)]
  have hnot : ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
      |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
      (∑ S with #S = k + 1, |fourierCoeff f₀ S| +
        ∑ S with #S = k + 1, |fourierCoeff f₁ S|) / 2 := by
    calc _ ≤ ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∉ S),
            (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 := sum_le_sum fun S hS ↦ by
          have hi_sym : i ∈ symmDiff {i} S := by simp [mem_symmDiff, (mem_filter.1 hS).2]
          rw [fourierCoeff_cond, fourierCoeff_eq_zero_of_indep hf₀ hi_sym,
            fourierCoeff_eq_zero_of_indep hf₁ hi_sym, sub_self, zero_div, add_zero,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ ∑ S with #S = k + 1, (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = _ := by simp_rw [div_eq_mul_inv]; rw [← sum_mul, sum_add_distrib]
  have hmem : ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
      |fourierCoeff (fun x ↦ cond (x i) (f₁ x) (f₀ x)) S| ≤
      (∑ S with #S = k, |fourierCoeff f₀ S| + ∑ S with #S = k, |fourierCoeff f₁ S|) / 2 := by
    have hsub : ((univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S)).image
        (fun S ↦ S.erase i) ⊆ univ.filter fun T : Finset ι ↦ #T = k := fun T hT ↦ by
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
      obtain ⟨hSc, hiS⟩ := mem_filter.1 hS
      rw [mem_filter] at hSc ⊢; refine ⟨mem_univ _, ?_⟩; rw [card_erase_of_mem hiS, hSc.2]; omega
    have hinj : ∀ S₁ ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
        ∀ S₂ ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
        S₁.erase i = S₂.erase i → S₁ = S₂ := fun S₁ hS₁ S₂ hS₂ heq ↦ by
      rw [← insert_erase (mem_filter.1 hS₁).2, ← insert_erase (mem_filter.1 hS₂).2, heq]
    calc _ ≤ ∑ S ∈ (univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S),
            (|fourierCoeff f₀ (S.erase i)| + |fourierCoeff f₁ (S.erase i)|) / 2 :=
          sum_le_sum fun S hS ↦ by
            have hiS : i ∈ S := (mem_filter.1 hS).2
            have hsym : symmDiff {i} S = S.erase i := by
              ext j; simp only [mem_symmDiff, mem_singleton, mem_erase]
              by_cases hji : j = i
              · subst hji; simp [hiS]
              · simp [hji]
            rw [fourierCoeff_cond, fourierCoeff_eq_zero_of_indep hf₀ hiS,
              fourierCoeff_eq_zero_of_indep hf₁ hiS, add_zero, zero_div, zero_add, hsym,
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ = ∑ T ∈ ((univ.filter fun S : Finset ι ↦ #S = k + 1).filter (fun S ↦ i ∈ S)).image
            (fun S ↦ S.erase i), (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
            (sum_image (f := fun T ↦ (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2) hinj).symm
      _ ≤ ∑ T with #T = k, (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = _ := by simp_rw [div_eq_mul_inv]; rw [← sum_mul, sum_add_distrib]
  linarith

private lemma fourierL1_cond_zero_le {i : ι} {f₀ f₁ : (ι → Bool) → ℝ}
    (hf₀ : ∀ x b, f₀ (Function.update x i b) = f₀ x)
    (hf₁ : ∀ x b, f₁ (Function.update x i b) = f₁ x) :
    fourierL1 (fun x ↦ cond (x i) (f₁ x) (f₀ x)) 0 ≤
      (fourierL1 f₀ 0 + fourierL1 f₁ 0) / 2 := by
  unfold fourierL1
  have hset : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
    ext S; simp [card_eq_zero]
  rw [hset, sum_singleton, sum_singleton, sum_singleton, fourierCoeff_cond]
  have hi : i ∈ symmDiff ({i} : Finset ι) ∅ := by simp [mem_symmDiff]
  rw [fourierCoeff_eq_zero_of_indep hf₀ hi, fourierCoeff_eq_zero_of_indep hf₁ hi,
    sub_self, zero_div, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- **Partial decision tree `L_{1, k}` leaf-sum bound**: if a partial decision tree `t` of depth
`≤ D` starting from `ρ` only queries free coordinates and every leaf `ρ'` satisfies
`fourierL1 (f ∘ ρ'.fill) r ≤ M r`, then
`fourierL1 (f ∘ ρ.fill) k ≤ ∑_{j=0}^k C(D, j) * M (k - j)`. -/
theorem fourierL1_le_of_ptree {f : (ι → Bool) → ℝ} {M : ℕ → ℝ} (hM : ∀ r, 0 ≤ M r)
    {t : DecisionTree ι Unit} {ρ : PartialAssignment ι}
    (hv : PTreeValid (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ f (ρ'.fill x)) r ≤ M r) t ρ) :
    ∀ {D : ℕ}, t.depth ≤ D → ∀ k : ℕ,
      fourierL1 (fun x ↦ f (ρ.fill x)) k ≤
        ∑ j ∈ range (k + 1), (Nat.choose D j : ℝ) * M (k - j) := by
  induction t generalizing ρ with
  | leaf _ =>
    intro D _ k
    have h0 : (Nat.choose D 0 : ℝ) * M (k - 0) ≤
        ∑ j ∈ range (k + 1), (Nat.choose D j : ℝ) * M (k - j) :=
      single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM _))
        (mem_range.2 (Nat.zero_lt_succ k))
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0
    exact (hv k).trans h0
  | node i t₀ t₁ ih₀ ih₁ =>
    intro D hD k
    obtain ⟨hfree, hv₀, hv₁⟩ := hv
    have hD_pos : 1 ≤ D := by simp only [DecisionTree.depth] at hD; omega
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    have hd₀ : t₀.depth ≤ D' := by simp only [DecisionTree.depth] at hD; omega
    have hd₁ : t₁.depth ≤ D' := by simp only [DecisionTree.depth] at hD; omega
    let ρ₀ : PartialAssignment ι := Function.update ρ i (some false)
    let ρ₁ : PartialAssignment ι := Function.update ρ i (some true)
    have hind (c : Bool) (x : ι → Bool) (b : Bool) :
        f (PartialAssignment.fill (Function.update ρ i (some c)) (Function.update x i b)) =
          f (PartialAssignment.fill (Function.update ρ i (some c)) x) := by
      congr 1; funext j; by_cases hji : j = i
      · subst hji; simp [PartialAssignment.fill]
      · simp [PartialAssignment.fill, hji]
    have hcond : (fun x ↦ f (ρ.fill x)) =
        fun x ↦ cond (x i) (f (ρ₁.fill x)) (f (ρ₀.fill x)) := funext fun x ↦ by
      cases hx : x i
      · simp only [Bool.cond_false]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₀, PartialAssignment.fill, hfree, hx]
        · simp [ρ₀, PartialAssignment.fill, hji]
      · simp only [Bool.cond_true]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₁, PartialAssignment.fill, hfree, hx]
        · simp [ρ₁, PartialAssignment.fill, hji]
    rw [hcond]
    cases k with
    | zero =>
      have hstep := fourierL1_cond_zero_le (f₀ := fun x ↦ f (ρ₀.fill x))
        (f₁ := fun x ↦ f (ρ₁.fill x)) (hind false) (hind true)
      have h0 := ih₀ hv₀ hd₀ 0; have h1 := ih₁ hv₁ hd₁ 0
      simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero] at h0 h1 ⊢
      linarith
    | succ k =>
      have hstep := fourierL1_cond_succ_le (f₀ := fun x ↦ f (ρ₀.fill x))
        (f₁ := fun x ↦ f (ρ₁.fill x)) (hind false) (hind true) k
      have ha₀ := ih₀ hv₀ hd₀ (k + 1); have ha₁ := ih₁ hv₁ hd₁ (k + 1)
      have hb₀ := ih₀ hv₀ hd₀ k; have hb₁ := ih₁ hv₁ hd₁ k
      have hsum_comb :
          (∑ j ∈ range (k + 2), (Nat.choose D' j : ℝ) * M (k + 1 - j)) +
          (∑ j ∈ range (k + 1), (Nat.choose D' j : ℝ) * M (k - j)) =
          ∑ j ∈ range (k + 2), (Nat.choose (D' + 1) j : ℝ) * M (k + 1 - j) := by
        rw [sum_range_succ' (f := fun j ↦ (Nat.choose D' j : ℝ) * M (k + 1 - j)) (k + 1),
          sum_range_succ' (f := fun j ↦ (Nat.choose (D' + 1) j : ℝ) * M (k + 1 - j)) (k + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        have hadd : (∑ j ∈ range (k + 1), (Nat.choose D' (j + 1) : ℝ) * M (k - j)) +
            (∑ j ∈ range (k + 1), (Nat.choose D' j : ℝ) * M (k - j)) =
            ∑ j ∈ range (k + 1), (Nat.choose (D' + 1) (j + 1) : ℝ) * M (k - j) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        linarith
      linarith

private def restrictToPTree :
    DecisionTree ι Bool → PartialAssignment ι → DecisionTree ι Unit
  | .leaf _, _ => .leaf ()
  | .node i t₀ t₁, ρ =>
    match ρ i with
    | some false => restrictToPTree t₀ ρ
    | some true => restrictToPTree t₁ ρ
    | none =>
      .node i (restrictToPTree t₀ (Function.update ρ i (some false)))
        (restrictToPTree t₁ (Function.update ρ i (some true)))

omit [Fintype ι] in
private lemma depth_restrictToPTree_le (t : DecisionTree ι Bool) (ρ : PartialAssignment ι) :
    (restrictToPTree t ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf _ => simp [restrictToPTree, DecisionTree.depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictToPTree, DecisionTree.depth]
    cases ρ i with
    | none =>
      simp only [DecisionTree.depth]
      exact Nat.add_le_add_right (max_le_max (ih₀ _) (ih₁ _)) 1
    | some b =>
      cases b
      · exact (ih₀ ρ).trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact (ih₁ ρ).trans ((le_max_right _ _).trans (Nat.le_succ _))

omit [Fintype ι] in
private lemma ptreeValid_restrictToPTree (t : DecisionTree ι Bool) (ρ : PartialAssignment ι) :
    PTreeValid (fun ρ' ↦ ∃ c : Bool, ∀ x, t.eval (ρ'.fill x) = c) (restrictToPTree t ρ) ρ := by
  have hlift : ∀ (i : ι) (t₀ t₁ : DecisionTree ι Bool) (b : Bool)
      (pt : DecisionTree ι Unit) (σ : PartialAssignment ι),
      σ i = some b →
      PTreeValid (fun ρ' ↦ ∃ c, ∀ x, (cond b t₁ t₀).eval (ρ'.fill x) = c) pt σ →
      PTreeValid (fun ρ' ↦ ∃ c, ∀ x, (DecisionTree.node i t₀ t₁).eval (ρ'.fill x) = c) pt σ := by
    intro i t₀ t₁ b pt
    induction pt with
    | leaf _ =>
      rintro σ hσ ⟨c, hc⟩
      exact ⟨c, fun x ↦ by
        cases b <;> simpa [DecisionTree.eval, PartialAssignment.fill, hσ] using hc x⟩
    | node j p₀ p₁ jp₀ jp₁ =>
      rintro σ hσ ⟨hj, hp₀, hp₁⟩
      have hji : j ≠ i := fun h ↦ by subst h; simp [hσ] at hj
      exact ⟨hj, jp₀ _ (by simp [hji.symm, hσ]) hp₀, jp₁ _ (by simp [hji.symm, hσ]) hp₁⟩
  induction t generalizing ρ with
  | leaf b => exact ⟨b, fun _ ↦ rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictToPTree]
    cases hρ : ρ i with
    | none =>
      exact ⟨hρ,
        hlift i t₀ t₁ false _ _ (by simp) (ih₀ (Function.update ρ i (some false))),
        hlift i t₀ t₁ true _ _ (by simp) (ih₁ (Function.update ρ i (some true)))⟩
    | some b =>
      cases b
      · exact hlift i t₀ t₁ false _ _ hρ (ih₀ ρ)
      · exact hlift i t₀ t₁ true _ _ hρ (ih₁ ρ)

/-- **Decision tree level-`k` Fourier `L₁` bound**: for any Boolean decision tree `t`,
`fourierL1 (fun x ↦ signVal (t.eval x)) k ≤ Nat.choose t.depth k`. -/
theorem fourierL1_signVal_decisionTree_le (t : DecisionTree ι Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (t.eval x)) k ≤ (Nat.choose t.depth k : ℝ) := by
  let M : ℕ → ℝ := fun r ↦ if r = 0 then 1 else 0
  have hM : ∀ r, 0 ≤ M r := fun r ↦ by dsimp [M]; split_ifs <;> norm_num
  have hv : PTreeValid (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ signVal (t.eval (ρ'.fill x))) r ≤ M r)
      (restrictToPTree t emptyPA) emptyPA := by
    refine ptreeValid_mono (fun ρ' ⟨c, hc⟩ r ↦ ?_)
      (ptreeValid_restrictToPTree t emptyPA)
    rw [fourierL1_congr (fun x ↦ congrArg signVal (hc x)), fourierL1_const, abs_signVal]
  have hbound := fourierL1_le_of_ptree (f := fun x ↦ signVal (t.eval x)) (M := M) hM hv
    (depth_restrictToPTree_le t emptyPA) k
  have hemp : (fun x ↦ signVal (t.eval (emptyPA.fill x))) =
      fun x ↦ signVal (t.eval x) := by
    funext x; simp [fill_emptyPA]
  rw [hemp] at hbound
  refine hbound.trans_eq ?_
  rw [sum_eq_single k]
  · simp [M]
  · intro j hj hjk
    have hne : k - j ≠ 0 := by have := mem_range.1 hj; omega
    simp [M, hne]
  · intro hk; exact absurd (mem_range.2 (Nat.lt_succ_self k)) hk

theorem fourierL1_signVal_le_choose_complexity (f : (ι → Bool) → Bool) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤ (Nat.choose (dtComplexity f) k : ℝ) := by
  obtain ⟨t, ht, hd⟩ := dtComplexity_le_iff.1 (le_refl (dtComplexity f))
  rw [fourierL1_congr (fun x ↦ congrArg signVal (ht x).symm)]
  exact (fourierL1_signVal_decisionTree_le t k).trans
    (Nat.cast_le.2 (Nat.choose_le_choose k hd))

/-- **Random restriction upper bound on `fourierL1`**:
`p^k * fourierL1 (f ∘ ρ₀.fill) k ≤
  ∑ ρ, randomRestrictionWeight p ρ₀ ρ * fourierL1 (f ∘ ρ.fill) k`. -/
theorem pow_mul_fourierL1_le_sum_randomRestrictionWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ₀ : PartialAssignment ι) (f : (ι → Bool) → ℝ) (k : ℕ) :
    p ^ k * fourierL1 (fun x ↦ f (ρ₀.fill x)) k ≤
      ∑ ρ : PartialAssignment ι,
        randomRestrictionWeight p ρ₀ ρ * fourierL1 (fun x ↦ f (ρ.fill x)) k := by
  unfold fourierL1
  rw [mul_sum]
  calc ∑ S with #S = k, p ^ k * |fourierCoeff (fun x ↦ f (ρ₀.fill x)) S|
      = ∑ S with #S = k, |p ^ #S * fourierCoeff (fun x ↦ f (ρ₀.fill x)) S| := by
        refine sum_congr rfl fun S hS ↦ ?_
        rw [(mem_filter.1 hS).2, abs_mul, abs_of_nonneg (pow_nonneg hp0 k)]
    _ = ∑ S with #S = k,
          |∑ ρ, randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S| := by
        refine sum_congr rfl fun S _ ↦ by rw [sum_randomRestrictionWeight_mul_fourierCoeff]
    _ ≤ ∑ S with #S = k,
          ∑ ρ, |randomRestrictionWeight p ρ₀ ρ * fourierCoeff (fun x ↦ f (ρ.fill x)) S| :=
        sum_le_sum fun S _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ ρ, randomRestrictionWeight p ρ₀ ρ *
          ∑ S with #S = k, |fourierCoeff (fun x ↦ f (ρ.fill x)) S| := by
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ)]

/-- **Level-`k` Fourier `L₁` bound for width-`w` DNFs**: for a width-`w` DNF `F` (`w ≥ 1`) with
nodup terms and any base restriction `ρ₀`,
`fourierL1 (fun x ↦ signVal (F.eval (ρ₀.fill x))) k ≤ (32 * w)^k`. -/
private lemma fourierL1_signVal_dnf_fill_le {F : DNF ι} {w : ℕ} (hw : 1 ≤ w)
    (hk : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ₀ : PartialAssignment ι) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (F.eval (ρ₀.fill x))) k ≤ (32 * (w : ℝ)) ^ k := by
  cases k with
  | zero =>
    simpa only [pow_zero] using
      fourierL1_zero_le_one_of_abs_le_one (g := fun x ↦ signVal (F.eval (ρ₀.fill x)))
        (fun x ↦ by simp [abs_signVal])
  | succ k =>
    set p : ℝ := 1 / (32 * (w : ℝ))
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hw_pos : (0 : ℝ) < w := by linarith
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 := by
      dsimp [p]; rw [div_le_one (by positivity)]; linarith
    have hstep := pow_mul_fourierL1_le_sum_randomRestrictionWeight hp_pos.le hp_le ρ₀
      (fun x ↦ signVal (F.eval x)) (k + 1)
    have hterm (ρ : PartialAssignment ι) :
        fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤
          ∑ t ∈ Icc (k + 1) (Fintype.card ι),
            if ∃ x, t ≤ F.pathLength ρ x then (Nat.choose (t - 1) k : ℝ) else 0 := by
      set D : ℕ := univ.sup (F.pathLength ρ)
      have hD_le : D ≤ Fintype.card ι :=
        Finset.sup_le fun x _ ↦ (pathLength_le_card_free hnd ρ x).trans (card_le_univ _)
      have htree : fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤
          (Nat.choose D (k + 1) : ℝ) := by
        rw [fourierL1_congr (fun x ↦ congrArg signVal (eval_canonicalTree ρ x).symm)]
        exact (fourierL1_signVal_decisionTree_le (canonicalTree F ρ) (k + 1)).trans
          (Nat.cast_le.2 (Nat.choose_le_choose _ (depth_canonicalTree_le hnd ρ)))
      refine htree.trans ?_
      rw [choose_eq_sum_Icc (Nat.succ_pos k), Nat.cast_sum]
      have hiff (t : ℕ) : t ≤ D ↔ ∃ x : ι → Bool, t ≤ F.pathLength ρ x := by
        constructor
        · intro hle
          obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (F.pathLength ρ)
          exact ⟨x, hle.trans_eq hx⟩
        · rintro ⟨x, hx⟩
          exact hx.trans (le_sup (f := F.pathLength ρ) (mem_univ x))
      rw [← sum_filter]
      have hsub : Icc (k + 1) D ⊆ (Icc (k + 1) (Fintype.card ι)).filter
          (fun t ↦ ∃ x, t ≤ F.pathLength ρ x) := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
        exact mem_filter.2 ⟨mem_Icc.2 ⟨ht1, ht2.trans hD_le⟩, (hiff t).1 ht2⟩
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_le : ∑ ρ : PartialAssignment ι,
          randomRestrictionWeight p ρ₀ ρ *
            fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1) ≤ 1 := by
      calc ∑ ρ, randomRestrictionWeight p ρ₀ ρ *
              fourierL1 (fun x ↦ signVal (F.eval (ρ.fill x))) (k + 1)
          ≤ ∑ ρ, randomRestrictionWeight p ρ₀ ρ * ∑ t ∈ Icc (k + 1) (Fintype.card ι),
              if ∃ x, t ≤ F.pathLength ρ x then (Nat.choose (t - 1) k : ℝ) else 0 :=
            sum_le_sum fun ρ _ ↦
              mul_le_mul_of_nonneg_left (hterm ρ)
                (randomRestrictionWeight_nonneg hp_pos.le hp_le ρ₀ ρ)
        _ = ∑ t ∈ Icc (k + 1) (Fintype.card ι), (Nat.choose (t - 1) k : ℝ) *
              ∑ ρ with ∃ x, t ≤ F.pathLength ρ x, randomRestrictionWeight p ρ₀ ρ := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun t _ ↦ ?_
            rw [sum_filter]
            refine sum_congr rfl fun ρ _ ↦ ?_
            split_ifs <;> ring
        _ ≤ ∑ t ∈ Icc (k + 1) (Fintype.card ι),
              (Nat.choose (t - 1) k : ℝ) * (1 / 2 : ℝ) ^ t := by
            refine sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left
                (sum_randomRestrictionWeight_pathLength_ge_le hw hk hnd ρ₀ t) (Nat.cast_nonneg _)
        _ ≤ 1 := sum_choose_mul_inv_two_pow_le (k + 1) (Fintype.card ι) (Nat.succ_pos k)
    have hfin := hstep.trans hsum_le
    have hpinv : p ^ (k + 1) * (32 * (w : ℝ)) ^ (k + 1) = 1 := by
      rw [← mul_pow]; dsimp [p]; rw [one_div_mul_cancel (by positivity), one_pow]
    have hpow_pos : 0 < p ^ (k + 1) := pow_pos hp_pos _
    nlinarith [hfin, hpinv]

/-- **Level-`k` Fourier `L₁` bound for width-`w` DNFs**: for a width-`w` DNF `F` (`w ≥ 1`) with
nodup terms, `fourierL1 (fun x ↦ signVal (F.eval x)) k ≤ (32 * w)^k`. -/
theorem fourierL1_signVal_dnf_le {F : DNF ι} {w : ℕ} (hw : 1 ≤ w)
    (hk : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (F.eval x)) k ≤ (32 * (w : ℝ)) ^ k := by
  simpa only [fill_emptyPA] using
    fourierL1_signVal_dnf_fill_le hw hk hnd emptyPA k

end BasicL1

/-! ### Induction on AND/OR depth for unbounded fan-in Boolean circuits -/

section CircuitBound

private lemma lookup_eq_none_iff {V : Type*} [BEq V] [LawfulBEq V] {p : Term V} {i : V} :
    p.lookup i = none ↔ i ∉ p.map Prod.fst := by
  induction p with
  | nil => simp [List.lookup]
  | cons hd tl ih =>
    simp only [List.lookup, List.map_cons, List.mem_cons]
    cases heq : (i == hd.1)
    · rw [beq_eq_false_iff_ne] at heq; simp [heq, ih]
    · rw [beq_iff_eq] at heq; simp [heq]

private lemma toDNFAux_spec {V : Type*} [BEq V] [LawfulBEq V]
    (t : DecisionTree V Bool) (p : Term V) (hp : (p.map Prod.fst).Nodup) :
    (∀ u ∈ DecisionTree.toDNFAux t p, u.length ≤ t.depth + p.length ∧ (u.map Prod.fst).Nodup) ∧
    (∀ z : V → Bool, DNF.eval z (DecisionTree.toDNFAux t p) = (Term.eval z p && t.eval z)) := by
  induction t generalizing p with
  | leaf b =>
    refine ⟨fun u hu ↦ ?_,
      fun z ↦ by cases b <;> simp [DecisionTree.toDNFAux, DNF.eval, DecisionTree.eval]⟩
    cases b
    · simp [DecisionTree.toDNFAux] at hu
    · simp only [DecisionTree.toDNFAux, List.mem_singleton] at hu; subst hu
      exact ⟨by simp [DecisionTree.depth], hp⟩
  | node i lo hi ihlo ihhi =>
    cases hlook : p.lookup i with
    | some b =>
      have hmem : (i, b) ∈ p := by
        clear ihlo ihhi hp
        induction p with
        | nil => simp [List.lookup] at hlook
        | cons hd tl ih =>
          simp only [List.lookup] at hlook
          cases heq : (i == hd.1)
          · rw [heq] at hlook; exact List.mem_cons_of_mem _ (ih hlook)
          · rw [heq, Option.some.injEq] at hlook
            rw [beq_iff_eq.mp heq, ← hlook]; exact List.mem_cons_self
      cases b
      · obtain ⟨h1, h2⟩ := ihlo p hp
        refine ⟨fun u hu ↦ ?_, fun z ↦ ?_⟩
        · simp only [DecisionTree.toDNFAux, hlook] at hu
          have := h1 u hu; simp only [DecisionTree.depth]; exact ⟨by omega, this.2⟩
        · simp only [DecisionTree.toDNFAux, hlook, DecisionTree.eval]
          rw [h2 z]
          cases hzi : z i
          · simp
          · have hpf : Term.eval z p = false := by
              rw [Term.eval, List.all_eq_false]
              exact ⟨(i, false), hmem, by simp [Literal.eval, hzi]⟩
            simp [hpf]
      · obtain ⟨h1, h2⟩ := ihhi p hp
        refine ⟨fun u hu ↦ ?_, fun z ↦ ?_⟩
        · simp only [DecisionTree.toDNFAux, hlook] at hu
          have := h1 u hu; simp only [DecisionTree.depth]; exact ⟨by omega, this.2⟩
        · simp only [DecisionTree.toDNFAux, hlook, DecisionTree.eval]
          rw [h2 z]
          cases hzi : z i
          · have hpf : Term.eval z p = false := by
              rw [Term.eval, List.all_eq_false]
              exact ⟨(i, true), hmem, by simp [Literal.eval, hzi]⟩
            simp [hpf]
          · simp
    | none =>
      have hni : i ∉ p.map Prod.fst := lookup_eq_none_iff.mp hlook
      have hp0 : (((i, false) :: p).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hni, hp⟩
      have hp1 : (((i, true) :: p).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hni, hp⟩
      obtain ⟨hlo1, hlo2⟩ := ihlo ((i, false) :: p) hp0
      obtain ⟨hhi1, hhi2⟩ := ihhi ((i, true) :: p) hp1
      refine ⟨fun u hu ↦ ?_, fun z ↦ ?_⟩
      · simp only [DecisionTree.toDNFAux, hlook, List.mem_append] at hu
        rcases hu with h | h
        · have := hlo1 u h; simp only [DecisionTree.depth, List.length_cons] at this ⊢
          exact ⟨by omega, this.2⟩
        · have := hhi1 u h; simp only [DecisionTree.depth, List.length_cons] at this ⊢
          exact ⟨by omega, this.2⟩
      · simp only [DecisionTree.toDNFAux, hlook, DNF.eval, List.any_append, DecisionTree.eval]
        change (DNF.eval z (DecisionTree.toDNFAux lo ((i, false) :: p)) ||
          DNF.eval z (DecisionTree.toDNFAux hi ((i, true) :: p))) = _
        rw [hlo2 z, hhi2 z]
        cases hzi : z i <;> simp [Term.eval, Literal.eval, hzi]

private lemma toDNF_spec {V : Type*} [BEq V] [LawfulBEq V] (t : DecisionTree V Bool) :
    (∀ u ∈ t.toDNF, u.length ≤ t.depth ∧ (u.map Prod.fst).Nodup) ∧
    (∀ z : V → Bool, DNF.eval z t.toDNF = t.eval z) := by
  have ⟨h1, h2⟩ := toDNFAux_spec t [] List.nodup_nil
  exact ⟨fun u hu ↦ by simpa [DecisionTree.toDNF] using h1 u hu,
    fun z ↦ by simpa [DecisionTree.toDNF, Term.eval] using h2 z⟩

private lemma dtComplexity_const_le {ι : Type*} [Fintype ι] (b : Bool) :
    dtComplexity (fun _ : ι → Bool ↦ b) ≤ 0 :=
  dtComplexity_le_iff.mpr ⟨.leaf b, fun _ ↦ rfl, le_rfl⟩

private lemma dtComplexity_coord_le {ι : Type*} [Fintype ι] (i : ι) :
    dtComplexity (fun x : ι → Bool ↦ x i) ≤ 1 :=
  dtComplexity_le_iff.mpr ⟨.node i (.leaf false) (.leaf true),
    fun x ↦ by cases hx : x i <;> simp [DecisionTree.eval, hx], le_rfl⟩

private def dtRestrict {ι : Type*} (ρ' : PartialAssignment ι) :
    DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node i lo hi =>
    match ρ' i with
    | some false => dtRestrict ρ' lo
    | some true => dtRestrict ρ' hi
    | none => .node i (dtRestrict ρ' lo) (dtRestrict ρ' hi)

private lemma dtRestrict_eval {ι : Type*} (ρ' : PartialAssignment ι) (x : ι → Bool) :
    ∀ u : DecisionTree ι Bool, (dtRestrict ρ' u).eval x = u.eval (ρ'.fill x)
  | .leaf _ => rfl
  | .node i lo hi => by
    unfold dtRestrict
    cases hρ' : ρ' i with
    | none =>
      cases hx : x i <;> simp [DecisionTree.eval, PartialAssignment.fill, hρ', hx, dtRestrict_eval]
    | some b => cases b <;> simp [DecisionTree.eval, PartialAssignment.fill, hρ', dtRestrict_eval]

private lemma dtRestrict_depth_le {ι : Type*} (ρ' : PartialAssignment ι) :
    ∀ u : DecisionTree ι Bool, (dtRestrict ρ' u).depth ≤ u.depth
  | .leaf _ => le_rfl
  | .node i lo hi => by
    unfold dtRestrict
    cases ρ' i with
    | none =>
      simp only [DecisionTree.depth]
      exact Nat.add_le_add_right
        (max_le_max (dtRestrict_depth_le ρ' lo) (dtRestrict_depth_le ρ' hi)) 1
    | some b =>
      cases b
      · exact (dtRestrict_depth_le ρ' lo).trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact (dtRestrict_depth_le ρ' hi).trans ((le_max_right _ _).trans (Nat.le_succ _))

private lemma dtComplexity_restrict_le {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} {ρ ρ' : PartialAssignment ι} (hext : ρ'.Extends ρ) :
    dtComplexity (fun x ↦ f (ρ'.fill x)) ≤ dtComplexity (fun x ↦ f (ρ.fill x)) := by
  obtain ⟨t, ht, hd⟩ := dtComplexity_le_iff.mp (le_refl (dtComplexity fun x ↦ f (ρ.fill x)))
  exact dtComplexity_le_iff.mpr ⟨dtRestrict ρ' t, fun x ↦ by
    rw [dtRestrict_eval, ht (ρ'.fill x), fill_fill_of_extends hext],
    (dtRestrict_depth_le ρ' t).trans hd⟩

private lemma finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ u ∈ s, f u = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sup_insert, mem_insert, exists_eq_or_imp, ← ih]
    cases f a <;> cases s.sup f <;> simp

private lemma finset_inf_bool_eq_false {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = false ↔ ∃ u ∈ s, f u = false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [inf_insert, mem_insert, exists_eq_or_imp, ← ih]
    cases f a <;> cases s.inf f <;> simp

private lemma dtComplexity_wire_le_one_of_altDepth_zero {n : ℕ}
    (circ : UnboundedCircuit (Fin n)) (ρ₀ : PartialAssignment (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ circ.size) (w : Wire (Fin n) k),
      circ.wireAltDepth hk w = 0 →
      dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hk w) ≤ 1 := by
  have hgate : ∀ (m : ℕ) (hm : m < circ.size),
      circ.gateAltDepth ⟨m, hm⟩ = 0 →
      dtComplexity (fun x ↦ circ.gateVal (ρ₀.fill x) ⟨m, hm⟩) ≤ 1 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hd0
      rw [UnboundedCircuit.gateAltDepth_eq] at hd0
      cases hg : circ.gates ⟨m, hm⟩ with
      | inf s => simp [hg] at hd0
      | sup s => simp [hg] at hd0
      | compl w =>
        simp only [hg, UnboundedGate.altDepthVal_compl] at hd0
        have hval : (fun x ↦ circ.gateVal (ρ₀.fill x) ⟨m, hm⟩) =
            fun x ↦ (w.evalVal (ρ₀.fill x) (fun j : Fin m ↦
              circ.gateVal (ρ₀.fill x) ⟨j.val, Nat.lt_trans j.isLt hm⟩)) != true :=
          funext fun x ↦ by rw [UnboundedCircuit.gateVal_eq, hg]; simp
        rw [hval, dtComplexity_comp_bne]
        cases w with
        | const b => simpa using (dtComplexity_const_le (ι := Fin n) b).trans (Nat.zero_le 1)
        | input i =>
          cases hρ : ρ₀ i with
          | none =>
            simpa [PartialAssignment.fill, hρ] using dtComplexity_coord_le (ι := Fin n) i
          | some b =>
            have heq : (fun x : Fin n → Bool ↦
                Wire.evalVal (ρ₀.fill x) (fun j : Fin m ↦
                  circ.gateVal (ρ₀.fill x) ⟨j.val, Nat.lt_trans j.isLt hm⟩) (.input i)) =
                fun _ ↦ b := funext fun x ↦ by simp [PartialAssignment.fill, hρ]
            rw [heq]; exact (dtComplexity_const_le (ι := Fin n) b).trans (Nat.zero_le 1)
        | gate j =>
          simp only [Wire.depthVal_gate] at hd0
          exact ih j.val j.isLt (Nat.lt_trans j.isLt hm) hd0
  intro k hk w hw
  cases w with
  | const b =>
    simpa [UnboundedCircuit.wireVal_const_bool] using
      (dtComplexity_const_le (ι := Fin n) b).trans (Nat.zero_le 1)
  | input i =>
    cases hρ : ρ₀ i with
    | none =>
      simpa [UnboundedCircuit.wireVal_input, PartialAssignment.fill, hρ] using
        dtComplexity_coord_le (ι := Fin n) i
    | some b =>
      have heq : (fun x : Fin n → Bool ↦ circ.wireVal (ρ₀.fill x) hk (.input i)) = fun _ ↦ b :=
        funext fun x ↦ by simp [UnboundedCircuit.wireVal_input, PartialAssignment.fill, hρ]
      rw [heq]; exact (dtComplexity_const_le (ι := Fin n) b).trans (Nat.zero_le 1)
  | gate j =>
    rw [UnboundedCircuit.wireAltDepth_def, Wire.depthVal_gate] at hw
    simpa only [UnboundedCircuit.wireVal_gate] using hgate j.val (Nat.lt_of_lt_of_le j.isLt hk) hw

private lemma exists_dnf_of_shallow_gate {n w : ℕ} (circ : UnboundedCircuit (Fin n))
    (ρ₀ : PartialAssignment (Fin n)) (gi : Fin circ.size)
    (hcompl : ∀ u, circ.gates gi ≠ .compl u)
    (hbase : ∀ (k : ℕ) (hk : k ≤ circ.size) (u : Wire (Fin n) k),
      circ.wireAltDepth hk u < circ.gateAltDepth gi →
      dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hk u) ≤ w) :
    ∃ (D : DNF (Fin n)) (negb : Bool),
      (∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) ∧
      ∀ y : Fin n → Bool,
        DNF.eval y D = (circ.gateVal (ρ₀.fill y) gi != negb) := by
  have hlist_dnf : ∀ (s : Finset (Wire (Fin n) gi.val)) (flip : Bool),
      (∀ u ∈ s, dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) gi.isLt.le u != flip) ≤ w) →
      ∃ D : DNF (Fin n), (∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) ∧
        ∀ y : Fin n → Bool,
          DNF.eval y D = s.sup fun u ↦ circ.wireVal (ρ₀.fill y) gi.isLt.le u != flip := by
    intro s flip hdt
    have htree : ∀ u : s, ∃ t : DecisionTree (Fin n) Bool,
        (∀ y, t.eval y = (circ.wireVal (ρ₀.fill y) gi.isLt.le u.val != flip)) ∧ t.depth ≤ w :=
      fun u ↦ dtComplexity_le_iff.mp (hdt u.val u.property)
    choose tr htr_ev htr_dep using htree
    let D : DNF (Fin n) := s.attach.toList.flatMap fun u ↦ (tr u).toDNF
    refine ⟨D, fun t ht ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨u, _, hut⟩ := List.mem_flatMap.mp ht
      have hspec := (toDNF_spec (tr u)).1 t hut
      exact ⟨hspec.1.trans (htr_dep u), hspec.2⟩
    · rw [Bool.eq_iff_iff, DNF.eval, List.any_eq_true, finset_sup_bool_eq_true]
      simp only [D, List.mem_flatMap, Finset.mem_toList, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨t, ⟨u, hut⟩, hte⟩
        refine ⟨u.val, u.property, ?_⟩
        rw [← htr_ev u y, ← (toDNF_spec (tr u)).2 y, DNF.eval, List.any_eq_true]
        exact ⟨t, hut, hte⟩
      · rintro ⟨u, hu, hev⟩
        have htrue : DNF.eval y (tr ⟨u, hu⟩).toDNF = true := by
          rw [(toDNF_spec _).2 y, htr_ev ⟨u, hu⟩ y, hev]
        obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp htrue
        exact ⟨t, ⟨⟨u, hu⟩, ht⟩, hte⟩
  cases hg : circ.gates gi with
  | compl u => exact (hcompl u hg).elim
  | sup s =>
    have hlt : ∀ u ∈ s, circ.wireAltDepth gi.isLt.le u < circ.gateAltDepth gi := fun u hu ↦ by
      rw [UnboundedCircuit.gateAltDepth_eq, hg, UnboundedGate.altDepthVal_sup,
        UnboundedCircuit.wireAltDepth_def]
      exact Nat.lt_succ_of_le (Finset.le_sup
        (f := fun w : Wire (Fin n) gi.val ↦
          w.depthVal fun j ↦ circ.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt gi.isLt⟩) hu)
    obtain ⟨D, hD, hev⟩ := hlist_dnf s false fun u hu ↦ by
      simpa only [Bool.bne_false] using hbase gi.val gi.isLt.le u (hlt u hu)
    refine ⟨D, false, hD, fun y ↦ ?_⟩
    rw [hev y, UnboundedCircuit.gateVal_eq, hg, UnboundedGate.evalVal_sup]
    simp [UnboundedCircuit.wireVal_def]
  | inf s =>
    have hlt : ∀ u ∈ s, circ.wireAltDepth gi.isLt.le u < circ.gateAltDepth gi := fun u hu ↦ by
      rw [UnboundedCircuit.gateAltDepth_eq, hg, UnboundedGate.altDepthVal_inf,
        UnboundedCircuit.wireAltDepth_def]
      exact Nat.lt_succ_of_le (Finset.le_sup
        (f := fun w : Wire (Fin n) gi.val ↦
          w.depthVal fun j ↦ circ.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt gi.isLt⟩) hu)
    obtain ⟨D, hD, hev⟩ := hlist_dnf s true fun u hu ↦ by
      rw [dtComplexity_comp_bne]; exact hbase gi.val gi.isLt.le u (hlt u hu)
    refine ⟨D, true, hD, fun y ↦ ?_⟩
    rw [hev y, UnboundedCircuit.gateVal_eq, hg, UnboundedGate.evalVal_inf, Bool.bne_true,
      Bool.eq_iff_iff, finset_sup_bool_eq_true, Bool.not_eq_true', finset_inf_bool_eq_false]
    simp [UnboundedCircuit.wireVal_def]

private lemma sum_pow_mul_pow_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∑ j ∈ range (k + 1), a ^ j * b ^ (k - j) ≤ (a + b) ^ k := by
  rw [add_pow]
  refine sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hc : (1 : ℝ) ≤ (Nat.choose k j : ℝ) := by exact_mod_cast Nat.choose_pos hj_le
  have hprod : 0 ≤ a ^ j * b ^ (k - j) := mul_nonneg (pow_nonneg ha j) (pow_nonneg hb (k - j))
  nlinarith

private def isNotCompl {n k : ℕ} : UnboundedGate (Fin n) k → Bool
  | .compl _ => false
  | .inf _ => true
  | .sup _ => true

private lemma fourierL1_circuit_induction {n q : ℕ} (hq : 2 ≤ q)
    (circ : UnboundedCircuit (Fin n)) (hm : circ.size ≤ 2 ^ q) :
    ∀ (e b w : ℕ), 1 ≤ w → w ≤ q →
      ∀ (ρ₀ : PartialAssignment (Fin n)),
      (∀ (m : ℕ) (hm' : m ≤ circ.size) (u : Wire (Fin n) m),
        circ.wireAltDepth hm' u ≤ b →
        dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hm' u) ≤ w) →
      ∀ (m : ℕ) (hm' : m ≤ circ.size) (v : Wire (Fin n) m),
        circ.wireAltDepth hm' v ≤ b + e + 1 →
      ∀ k : ℕ,
        fourierL1 (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hm' v)) k ≤
          (32 * (w : ℝ) * (512 * (q : ℝ)) ^ e) ^ k := by
  intro e
  induction e with
  | zero =>
    intro b w hw _ ρ₀ hbase
    have hgate : ∀ (j : ℕ) (hj : j < circ.size),
        circ.gateAltDepth ⟨j, hj⟩ ≤ b + 0 + 1 →
        ∀ k : ℕ, fourierL1 (fun x ↦ signVal (circ.gateVal (ρ₀.fill x) ⟨j, hj⟩)) k ≤
          (32 * (w : ℝ) * (512 * (q : ℝ)) ^ 0) ^ k := by
      intro j; induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj hgi k
        cases hg : circ.gates ⟨j, hj⟩ with
        | compl u =>
          have hdep : circ.wireAltDepth hj.le u ≤ b + 0 + 1 := by
            rw [UnboundedCircuit.gateAltDepth_eq, hg, UnboundedGate.altDepthVal_compl] at hgi
            simpa only [UnboundedCircuit.wireAltDepth_def] using hgi
          have heq : (fun x ↦ signVal (circ.gateVal (ρ₀.fill x) ⟨j, hj⟩)) =
              fun x ↦ signVal (!circ.wireVal (ρ₀.fill x) hj.le u) := funext fun x ↦ by
            rw [UnboundedCircuit.gateVal_eq, hg, UnboundedGate.evalVal_compl,
              UnboundedCircuit.wireVal_def]; rfl
          rw [heq, fourierL1_signVal_not]
          cases u with
          | const c =>
            rw [show (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hj.le (.const c))) =
              fun _ ↦ signVal c from funext fun _ ↦ by simp [UnboundedCircuit.wireVal_const_bool],
              fourierL1_const, abs_signVal]
            split_ifs with hk0
            · subst hk0; simp
            · positivity
          | input i =>
            have hdt : dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hj.le (.input i)) ≤ w :=
              hbase j hj.le (.input i) (by simp [UnboundedCircuit.wireAltDepth_def])
            calc fourierL1 (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hj.le (.input i))) k
                ≤ (Nat.choose (dtComplexity _) k : ℝ) := fourierL1_signVal_le_choose_complexity _ k
              _ ≤ (Nat.choose w k : ℝ) := Nat.cast_le.2 (Nat.choose_le_choose k hdt)
              _ ≤ (w : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow w k
              _ ≤ (32 * (w : ℝ) * (512 * (q : ℝ)) ^ 0) ^ k := by
                rw [pow_zero, mul_one]
                exact pow_le_pow_left₀ (Nat.cast_nonneg w)
                  (by linarith [Nat.cast_nonneg (α := ℝ) w]) k
          | gate j' =>
            rw [UnboundedCircuit.wireAltDepth_def, Wire.depthVal_gate] at hdep
            simpa only [UnboundedCircuit.wireVal_gate] using
              ih j'.val j'.isLt (Nat.lt_trans j'.isLt hj) hdep k
        | inf s | sup s =>
          have hnc : ∀ u, circ.gates ⟨j, hj⟩ ≠ .compl u := fun _ h ↦ by rw [hg] at h; cases h
          obtain ⟨D, negb, hD, heval⟩ := exists_dnf_of_shallow_gate circ ρ₀ ⟨j, hj⟩ hnc
            fun m hm' u hu ↦ hbase m hm' u (by omega)
          have hfun : (fun x ↦ signVal (circ.gateVal (ρ₀.fill x) ⟨j, hj⟩)) =
              fun x ↦ signVal (DNF.eval x D != negb) := funext fun x ↦ by
            rw [heval x]; cases circ.gateVal (ρ₀.fill x) ⟨j, hj⟩ <;> cases negb <;> rfl
          rw [hfun, fourierL1_signVal_bne, pow_zero, mul_one]
          exact fourierL1_signVal_dnf_le hw (fun t ht ↦ (hD t ht).1) (fun t ht ↦ (hD t ht).2) k
    intro m hm' v hv k
    cases v with
    | const c =>
      rw [show (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hm' (.const c))) =
        fun _ ↦ signVal c from funext fun _ ↦ by simp [UnboundedCircuit.wireVal_const_bool],
        fourierL1_const, abs_signVal]
      split_ifs with hk0
      · subst hk0; simp
      · positivity
    | input i =>
      have hdt : dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hm' (.input i)) ≤ w :=
        hbase m hm' (.input i) (by simp [UnboundedCircuit.wireAltDepth_def])
      calc fourierL1 (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hm' (.input i))) k
          ≤ (Nat.choose (dtComplexity _) k : ℝ) := fourierL1_signVal_le_choose_complexity _ k
        _ ≤ (Nat.choose w k : ℝ) := Nat.cast_le.2 (Nat.choose_le_choose k hdt)
        _ ≤ (w : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow w k
        _ ≤ (32 * (w : ℝ) * (512 * (q : ℝ)) ^ 0) ^ k := by
          rw [pow_zero, mul_one]
          exact pow_le_pow_left₀ (Nat.cast_nonneg w) (by linarith [Nat.cast_nonneg (α := ℝ) w]) k
    | gate j =>
      rw [UnboundedCircuit.wireAltDepth_def, Wire.depthVal_gate] at hv
      simpa only [UnboundedCircuit.wireVal_gate] using
        hgate j.val (Nat.lt_of_lt_of_le j.isLt hm') hv k
  | succ e ih =>
    intro b w hw hwq ρ₀ hbase m hm' v hv k
    let T : Finset (Fin circ.size) :=
      univ.filter fun gi ↦ isNotCompl (circ.gates gi) = true ∧ circ.gateAltDepth gi = b + 1
    have hT_card : #T ≤ 2 ^ q := (card_le_univ T).trans (by simpa using hm)
    let eT : Fin #T ≃ T := (equivFinOfCardEq rfl).symm
    have hDNF_ex : ∀ r : Fin #T, ∃ (D : DNF (Fin n)) (negb : Bool),
        (∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) ∧
        ∀ y : Fin n → Bool,
          DNF.eval (ρ₀.fill y) D = (circ.gateVal (ρ₀.fill y) (eT r).val != negb) := by
      intro r
      obtain ⟨hnc_b, hdep⟩ := (mem_filter.1 (eT r).property).2
      have hnc : ∀ u, circ.gates (eT r).val ≠ .compl u := fun u h ↦ by
        rw [h] at hnc_b; cases hnc_b
      obtain ⟨D, negb, hD, heval⟩ := exists_dnf_of_shallow_gate circ ρ₀ (eT r).val hnc
        fun m' hm'' u hu ↦ hbase m' hm'' u (by omega)
      refine ⟨D, negb, hD, fun y ↦ ?_⟩
      rw [heval (ρ₀.fill y), fill_fill_of_extends (fun _ _ h ↦ h)]
    choose ℱ negb hℱ_prop hℱ_eval using hDNF_ex
    have hℱ_w : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w := fun r t ht ↦ (hℱ_prop r t ht).1
    have hℱ_nd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup := fun r t ht ↦ (hℱ_prop r t ht).2
    have hq1 : 1 ≤ q := by omega
    set prob : ℝ := 1 / (256 * (w : ℝ))
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hw_pos : (0 : ℝ) < w := by linarith
    have hp_pos : 0 < prob := by positivity
    have hp_le : prob ≤ 1 := by
      dsimp [prob]; rw [div_le_one (by positivity)]; linarith
    have hstep := pow_mul_fourierL1_le_sum_randomRestrictionWeight hp_pos.le hp_le ρ₀
      (fun x ↦ signVal (circ.wireVal x hm' v)) k
    let M : ℕ → ℝ := fun r ↦ (32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ r
    have hM_nn : ∀ r, 0 ≤ M r := fun r ↦ by dsimp [M]; positivity
    have hρ_bound (ρ : PartialAssignment (Fin n)) (hext : ρ.Extends ρ₀) :
        fourierL1 (fun x ↦ signVal (circ.wireVal (ρ.fill x) hm' v)) k ≤
          ∑ j ∈ range (k + 1),
            (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ) * M (k - j) := by
      have hvalid_ext :
          PTreeValid (fun ρ' ↦ ρ'.Extends ρ₀ ∧ ∀ r y, (ℱ r).pathLength ρ' y < q)
            (commonPartialTree ℱ q ρ) ρ := by
        have hcomb : ∀ (pt : DecisionTree (Fin n) Unit) (σ : PartialAssignment (Fin n)),
            σ.Extends ρ₀ → PTreeValid (fun ρ' ↦ ∀ r y, (ℱ r).pathLength ρ' y < q) pt σ →
            PTreeValid (fun ρ' ↦ ρ'.Extends ρ₀ ∧ ∀ r y, (ℱ r).pathLength ρ' y < q) pt σ := by
          intro pt; induction pt with
          | leaf _ => intro σ hσ hP; exact ⟨hσ, hP⟩
          | node i t₀ t₁ ih₀ ih₁ =>
            rintro σ hσ ⟨hi, ht₀, ht₁⟩
            have hext_upd (c : Bool) :
                PartialAssignment.Extends (Function.update σ i (some c)) ρ₀ := by
              intro j b hb
              have hji : j ≠ i := fun h' ↦ by subst h'; have := hσ j b hb; simp [hi] at this
              rw [Function.update_of_ne hji]; exact hσ j b hb
            exact ⟨hi, ih₀ _ (hext_upd false) ht₀, ih₁ _ (hext_upd true) ht₁⟩
        exact hcomb _ ρ hext (ptreeValid_commonPartialTree hℱ_nd hq1 ρ)
      have hvalid_M : PTreeValid
          (fun ρ' ↦ ∀ r, fourierL1 (fun x ↦ signVal (circ.wireVal (ρ'.fill x) hm' v)) r ≤ M r)
          (commonPartialTree ℱ q ρ) ρ := by
        refine ptreeValid_mono (fun ρ' ⟨hext', hshort⟩ r ↦ ?_) hvalid_ext
        have hgate' : ∀ (j : ℕ) (hj : j < circ.size),
            circ.gateAltDepth ⟨j, hj⟩ ≤ b + 1 →
            dtComplexity (fun x ↦ circ.gateVal (ρ'.fill x) ⟨j, hj⟩) ≤ q := by
          intro j; induction j using Nat.strong_induction_on with
          | ind j ihj =>
            intro hj hdep
            by_cases hleb : circ.gateAltDepth ⟨j, hj⟩ ≤ b
            · have h1 := hbase circ.size le_rfl (.gate ⟨j, hj⟩)
                (by simpa [UnboundedCircuit.wireAltDepth_def] using hleb)
              simpa only [UnboundedCircuit.wireVal_gate] using
                (dtComplexity_restrict_le
                  (f := fun x ↦ circ.wireVal x le_rfl (.gate ⟨j, hj⟩)) hext').trans (h1.trans hwq)
            · have heqb : circ.gateAltDepth ⟨j, hj⟩ = b + 1 := by omega
              cases hg : circ.gates ⟨j, hj⟩ with
              | compl u =>
                have hu_dep : circ.wireAltDepth hj.le u ≤ b + 1 := by
                  rw [UnboundedCircuit.gateAltDepth_eq, hg, UnboundedGate.altDepthVal_compl] at hdep
                  simpa only [UnboundedCircuit.wireAltDepth_def] using hdep
                have heq : (fun x ↦ circ.gateVal (ρ'.fill x) ⟨j, hj⟩) =
                    fun x ↦ circ.wireVal (ρ'.fill x) hj.le u != true := funext fun x ↦ by
                  rw [UnboundedCircuit.gateVal_eq, hg, UnboundedGate.evalVal_compl,
                    UnboundedCircuit.wireVal_def]; simp
                rw [heq, dtComplexity_comp_bne]
                cases u with
                | const c =>
                  simpa [UnboundedCircuit.wireVal_const_bool] using
                    (dtComplexity_const_le (ι := Fin n) c).trans (Nat.zero_le q)
                | input i =>
                  have h1 := hbase j hj.le (.input i) (by simp [UnboundedCircuit.wireAltDepth_def])
                  exact (dtComplexity_restrict_le
                    (f := fun x ↦ circ.wireVal x hj.le (.input i)) hext').trans (h1.trans hwq)
                | gate j' =>
                  rw [UnboundedCircuit.wireAltDepth_def, Wire.depthVal_gate] at hu_dep
                  simpa only [UnboundedCircuit.wireVal_gate] using
                    ihj j'.val j'.isLt (Nat.lt_trans j'.isLt hj) hu_dep
              | inf _ | sup _ =>
                have hmemT : (⟨j, hj⟩ : Fin circ.size) ∈ T :=
                  mem_filter.2 ⟨mem_univ _, by simp [isNotCompl, hg], heqb⟩
                let idx : Fin #T := eT.symm ⟨⟨j, hj⟩, hmemT⟩
                have hgi_eq : (eT idx).val = ⟨j, hj⟩ := by simp [idx]
                have hdt : dtComplexity (fun x ↦ DNF.eval (ρ'.fill x) (ℱ idx)) < q :=
                  dtComplexity_lt_of_forall_pathLength_lt (hℱ_nd idx) hq1 (hshort idx)
                have hfun : (fun x ↦ DNF.eval (ρ'.fill x) (ℱ idx)) =
                    fun x ↦ circ.gateVal (ρ'.fill x) ⟨j, hj⟩ != negb idx := funext fun x ↦ by
                  have hf := hℱ_eval idx (ρ'.fill x)
                  rw [fill_fill_of_extends hext', hgi_eq] at hf; exact hf
                rw [hfun, dtComplexity_comp_bne] at hdt
                exact hdt.le
        have hbase' : ∀ (m' : ℕ) (hm'' : m' ≤ circ.size) (u : Wire (Fin n) m'),
            circ.wireAltDepth hm'' u ≤ b + 1 →
            dtComplexity (fun x ↦ circ.wireVal (ρ'.fill x) hm'' u) ≤ q := by
          intro m' hm'' u hu
          cases u with
          | const c =>
            simpa [UnboundedCircuit.wireVal_const_bool] using
              (dtComplexity_const_le (ι := Fin n) c).trans (Nat.zero_le q)
          | input i =>
            have h1 := hbase m' hm'' (.input i) (by simp [UnboundedCircuit.wireAltDepth_def])
            exact (dtComplexity_restrict_le
              (f := fun x ↦ circ.wireVal x hm'' (.input i)) hext').trans (h1.trans hwq)
          | gate j =>
            rw [UnboundedCircuit.wireAltDepth_def, Wire.depthVal_gate] at hu
            simpa only [UnboundedCircuit.wireVal_gate] using
              hgate' j.val (Nat.lt_of_lt_of_le j.isLt hm'') hu
        exact ih (b + 1) q hq1 le_rfl ρ' hbase' m hm' v (by omega) r
      exact fourierL1_le_of_ptree (f := fun x ↦ signVal (circ.wireVal x hm' v)) (M := M)
        hM_nn hvalid_M le_rfl k
    have hsum_le : ∑ ρ : PartialAssignment (Fin n),
          randomRestrictionWeight prob ρ₀ ρ *
            fourierL1 (fun x ↦ signVal (circ.wireVal (ρ.fill x) hm' v)) k ≤
        (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k := by
      calc ∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
              fourierL1 (fun x ↦ signVal (circ.wireVal (ρ.fill x) hm' v)) k
          ≤ ∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
              ∑ j ∈ range (k + 1),
                (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ) * M (k - j) := by
            refine sum_le_sum fun ρ _ ↦ ?_
            by_cases hext : ρ.Extends ρ₀
            · exact mul_le_mul_of_nonneg_left (hρ_bound ρ hext)
                (randomRestrictionWeight_nonneg hp_pos.le hp_le ρ₀ ρ)
            · rw [randomRestrictionWeight_eq_zero_of_not_extends hext, zero_mul, zero_mul]
        _ = ∑ j ∈ range (k + 1),
              (∑ ρ, randomRestrictionWeight prob ρ₀ ρ *
                (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ)) * M (k - j) := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_mul]; refine sum_congr rfl fun ρ _ ↦ by ring
        _ ≤ ∑ j ∈ range (k + 1), (3 * (q : ℝ)) ^ j * M (k - j) := by
            refine sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (sum_randomRestrictionWeight_choose_commonPartialTree_depth_le
                (ℱ := ℱ) hT_card hw hq1 hℱ_w hℱ_nd ρ₀ j) (hM_nn _)
        _ ≤ (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k :=
            sum_pow_mul_pow_sub_le (by positivity) (by positivity) k
    have hfin := hstep.trans hsum_le
    have hpinv : prob ^ k * (256 * (w : ℝ)) ^ k = 1 := by
      rw [← mul_pow]; dsimp [prob]; rw [one_div_mul_cancel (by positivity), one_pow]
    have hmul_bound : (256 * (w : ℝ)) * (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ≤
        32 * (w : ℝ) * (512 * (q : ℝ)) ^ (e + 1) := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h512 : (1 : ℝ) ≤ (512 * (q : ℝ)) ^ e := one_le_pow₀ (by linarith)
      have hwq_nn : (0 : ℝ) ≤ (w : ℝ) * (q : ℝ) := by positivity
      have hprod : (w : ℝ) * (q : ℝ) ≤ (w : ℝ) * (q : ℝ) * (512 * (q : ℝ)) ^ e := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h512 hwq_nn
      rw [pow_succ']; nlinarith
    have hpow_pos : 0 < prob ^ k := pow_pos hp_pos k
    have hstep2 : fourierL1 (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hm' v)) k ≤
        ((256 * (w : ℝ)) * (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e)) ^ k := by
      rw [mul_pow]
      have h1 : prob ^ k * fourierL1 (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) hm' v)) k ≤
          prob ^ k * ((256 * (w : ℝ)) ^ k *
            (3 * (q : ℝ) + 32 * (q : ℝ) * (512 * (q : ℝ)) ^ e) ^ k) := by
        rw [← mul_assoc, hpinv, one_mul]; exact hfin
      exact le_of_mul_le_mul_left h1 hpow_pos
    exact hstep2.trans (pow_le_pow_left₀ (by positivity) hmul_bound k)

private lemma max_two_clog_le_three_log {m : ℕ} (hm : 2 ≤ m) :
    ((max 2 (Nat.clog 2 m) : ℕ) : ℝ) ≤ 3 * Real.log (m : ℝ) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by have h := Real.log_two_gt_d9; linarith
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : (2 / 3 : ℝ) < Real.log (m : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hmR)
  rw [Nat.cast_max, Nat.cast_ofNat]
  refine max_le (by linarith) ?_
  by_cases hc : Nat.clog 2 m ≤ 1
  · have : (Nat.clog 2 m : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow] at h1
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at hlog_lt; nlinarith

/-- **Tal's level-`k` Fourier `L₁` bound for restricted unbounded fan-in circuits**:
if `circ : UnboundedCircuit (Fin n)` computes `f` with AND/OR depth `d ≥ 1` and gate count
`m := circ.size ≥ 2`, then for every partial assignment `ρ₀ : PartialAssignment (Fin n)` and every
`k : ℕ`,
`fourierL1 (fun x ↦ signVal (f (ρ₀.fill x))) k ≤ (32 * (1536 * Real.log circ.size)^(d - 1))^k`. -/
theorem fourierL1_signVal_restrict_le_of_circuit_andOrDepth {n d : ℕ} (hd1 : 1 ≤ d)
    {f : (Fin n → Bool) → Bool} {circ : UnboundedCircuit (Fin n)}
    (hC : circ.Computes f) (hd : circ.altDepth ≤ d) (hm : 2 ≤ circ.size)
    (ρ₀ : PartialAssignment (Fin n)) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f (ρ₀.fill x))) k ≤
      (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  set q : ℕ := max 2 (Nat.clog 2 circ.size)
  have hq2 : 2 ≤ q := le_max_left _ _
  have hm_pow : circ.size ≤ 2 ^ q :=
    (Nat.le_pow_clog (by norm_num) circ.size).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hbase : ∀ (m : ℕ) (hm' : m ≤ circ.size) (u : Wire (Fin n) m),
      circ.wireAltDepth hm' u ≤ 0 →
      dtComplexity (fun x ↦ circ.wireVal (ρ₀.fill x) hm' u) ≤ 1 := fun m hm' u hu ↦
    dtComplexity_wire_le_one_of_altDepth_zero circ ρ₀ m hm' u (Nat.le_zero.1 hu)
  have hv : circ.wireAltDepth le_rfl circ.output ≤ 0 + (d - 1) + 1 := by
    rw [UnboundedCircuit.altDepth_def] at hd; omega
  have hind := fourierL1_circuit_induction hq2 circ hm_pow (d - 1) 0 1 le_rfl (by omega)
    ρ₀ hbase circ.size le_rfl circ.output hv k
  have hfun : (fun x ↦ signVal (circ.wireVal (ρ₀.fill x) le_rfl circ.output)) =
      fun x ↦ signVal (f (ρ₀.fill x)) := funext fun x ↦ by
    rw [← UnboundedCircuit.eval_def, UnboundedCircuit.computes_iff.mp hC (ρ₀.fill x)]
  rw [hfun, Nat.cast_one] at hind
  refine hind.trans ?_
  have hq_le : (q : ℝ) ≤ 3 * Real.log (circ.size : ℝ) := max_two_clog_le_three_log hm
  have hbase_le : 32 * (1 : ℝ) * (512 * (q : ℝ)) ^ (d - 1) ≤
      32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by norm_num)
  exact pow_le_pow_left₀ (by positivity) hbase_le k

/-- **Tal's level-`k` Fourier `L₁` bound for bounded-depth unbounded fan-in circuits**
(explicit constants): if `circ : UnboundedCircuit (Fin n)` computes `f` with AND/OR depth
`d ≥ 1` (`circ.altDepth ≤ d`) and gate count `m := circ.size ≥ 2`, for every `k : ℕ`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ (32 * (1536 * Real.log circ.size)^(d - 1))^k`. -/
theorem fourierL1_signVal_le_of_circuit_andOrDepth {n d : ℕ} (hd1 : 1 ≤ d)
    {f : (Fin n → Bool) → Bool} {circ : UnboundedCircuit (Fin n)}
    (hC : circ.Computes f) (hd : circ.altDepth ≤ d) (hm : 2 ≤ circ.size) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤
      (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  simpa only [fill_emptyPA] using
    fourierL1_signVal_restrict_le_of_circuit_andOrDepth hd1 hC hd hm emptyPA k

/-- **Tal's level-`k` Fourier `L₁` bound (universal-constant form for `d ≥ 2`)**:
for any unbounded fan-in circuit of AND/OR depth `2 ≤ d` and size `m ≥ 2`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ ((49152 * Real.log m)^(d - 1))^k`. -/
theorem fourierL1_signVal_le_universal_of_circuit_andOrDepth {n d : ℕ} (hd2 : 2 ≤ d)
    {f : (Fin n → Bool) → Bool} {circ : UnboundedCircuit (Fin n)}
    (hC : circ.Computes f) (hd : circ.altDepth ≤ d) (hm : 2 ≤ circ.size) (k : ℕ) :
    fourierL1 (fun x ↦ signVal (f x)) k ≤
      ((49152 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  refine (fourierL1_signVal_le_of_circuit_andOrDepth (by omega) hC hd hm k).trans ?_
  have hlog_nn : 0 ≤ Real.log (circ.size : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ circ.size))
  have h32 : (32 : ℝ) ≤ (32 : ℝ) ^ (d - 1) := by
    calc (32 : ℝ) = 32 ^ 1 := (pow_one 32).symm
      _ ≤ 32 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) ≤
      (49152 * Real.log (circ.size : ℝ)) ^ (d - 1) := by
    calc 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)
        ≤ 32 ^ (d - 1) * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = (32 * (1536 * Real.log (circ.size : ℝ))) ^ (d - 1) := (mul_pow _ _ _).symm
      _ = (49152 * Real.log (circ.size : ℝ)) ^ (d - 1) := by ring_nf
  exact pow_le_pow_left₀ (by positivity) hbase k

/-- **Tal's Theorem 37(3) (fixed-depth constant form)**: for every depth `d ≥ 1`, there exists
`C > 0` such that for every Boolean function `f : (Fin n → Bool) → Bool` computed by an unbounded
fan-in circuit of AND/OR depth at most `d` and size `m ≥ 2`, and every `k : ℕ`,
`fourierL1 (fun x ↦ signVal (f x)) k ≤ 2 * (C * (Real.log m)^(d - 1))^k`. -/
theorem exists_const_fourierL1_signVal_le_of_circuit_andOrDepth {d : ℕ} (hd1 : 1 ≤ d) :
    ∃ C > 0, ∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {circ : UnboundedCircuit (Fin n)},
      circ.Computes f → circ.altDepth ≤ d → 2 ≤ circ.size → ∀ k : ℕ,
        fourierL1 (fun x ↦ signVal (f x)) k ≤
          2 * (C * (Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
  refine ⟨32 * (1536 : ℝ) ^ (d - 1), by positivity, fun {n f circ} hC hd hm k ↦ ?_⟩
  have h := fourierL1_signVal_le_of_circuit_andOrDepth hd1 hC hd hm k
  have hlog_nn : 0 ≤ Real.log (circ.size : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ circ.size))
  have heq : 32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1) =
      32 * (1536 : ℝ) ^ (d - 1) * (Real.log (circ.size : ℝ)) ^ (d - 1) := by
    rw [mul_pow]; ring
  rw [heq] at h
  have hnn : 0 ≤ (32 * (1536 : ℝ) ^ (d - 1) * (Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k := by
    positivity
  linarith

end CircuitBound

end PaperLib.Computability
