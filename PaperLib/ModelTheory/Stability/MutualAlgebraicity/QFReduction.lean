module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.HypergraphZhegalkin
import Mathlib.Data.Set.Finite.Lattice

/-!
# Quantifier-Free Reduction for Mutually Algebraic Structures

This module completes the quantifier-free reduction theorem for mutually algebraic structures:
every quantifier-free `L[[M]]`-formula over a mutually algebraic `L`-structure `M` is equivalent in
`M` to a Boolean combination of quantifier-free mutually algebraic `L[[M]]`-formulas.

## Main declarations

- `PaperLib.FirstOrder.Language.Structure.exists_isBCQFMA_of_isQF`: every quantifier-free
  `L[[M]]`-formula
  over a mutually algebraic `L`-structure `M` is equivalent in `M` to a Boolean combination of
  quantifier-free mutually algebraic `L[[M]]`-formulas.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

open QFReductionDetail

section QFReductionMain

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private noncomputable def xorAlphas {n : ℕ} (alphas : List (L[[M]].Formula (Fin n)))
    (a : Fin n → M) : Bool :=
  alphas.foldr (fun α acc ↦ Bool.xor (@decide (α.Realize a) (Classical.propDecidable _)) acc)
    false

private lemma listSup_realize_of_xorAlphas {n : ℕ} {alphas : List (L[[M]].Formula (Fin n))}
    {a : Fin n → M} (h : xorAlphas alphas a = true) :
    Formula.Realize (BoundedFormula.listSup alphas) a := by
  classical
  rw [Formula.Realize, BoundedFormula.realize_listSup]
  induction alphas with
  | nil => simp [xorAlphas] at h
  | cons α rest ih =>
    dsimp only [xorAlphas] at h; rw [List.foldr_cons] at h
    by_cases hα : α.Realize a
    · exact ⟨α, List.mem_cons_self, hα⟩
    · have hdec : @decide (α.Realize a) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hα
      rw [hdec, Bool.false_xor] at h
      obtain ⟨φ, hφ, hsat⟩ := ih h
      exact ⟨φ, List.mem_cons_of_mem α hφ, hsat⟩

private noncomputable def chooseFiniteCover {m : ℕ} (S : Set (Fin m → M)) (N : ℕ) : Finset M := by
  classical
  exact if h : ∃ f : Fin N → (Fin m → M), (∀ r, f r ∈ S) ∧
    ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i₁ i₂, f r₁ i₁ ≠ f r₂ i₂
  then ∅
  else Classical.choose ((Formula.exists_pairwiseDisjoint_or_finite_cover S N).resolve_left h)

private lemma chooseFiniteCover_spec {m : ℕ} (S : Set (Fin m → M)) (N : ℕ)
    (hno : ¬ ∃ f : Fin N → (Fin m → M), (∀ r, f r ∈ S) ∧
      ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i₁ i₂, f r₁ i₁ ≠ f r₂ i₂) :
    ∀ a ∈ S, ∃ i, a i ∈ chooseFiniteCover S N := by
  classical
  dsimp only [chooseFiniteCover]
  split_ifs
  exact Classical.choose_spec
    ((Formula.exists_pairwiseDisjoint_or_finite_cover S N).resolve_left hno)

private noncomputable def allFactorSets {n : ℕ} (R : List (List (MAFactor L M n))) :
    Finset (Finset (Fin n)) :=
  R.foldr (fun term acc ↦ (term.foldr (fun f s ↦ insert (Finset.univ.image f.embed) s) ∅) ∪ acc)
    ∅

private lemma mem_allFactorSets_iff {n : ℕ} {R : List (List (MAFactor L M n))}
    {S : Finset (Fin n)} :
    S ∈ allFactorSets R ↔ ∃ term ∈ R, ∃ f ∈ term, Finset.univ.image f.embed = S := by
  induction R with
  | nil =>
    simp only [allFactorSets, List.foldr_nil, Finset.notMem_empty, List.not_mem_nil,
      false_and, exists_false]
  | cons term rest ih =>
    have hterm : ∀ (t : List (MAFactor L M n)),
        S ∈ t.foldr (fun f s ↦ insert (Finset.univ.image f.embed) s) ∅ ↔
          ∃ f ∈ t, Finset.univ.image f.embed = S := fun t ↦ by
      induction t with
      | nil =>
        simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, iff_false]
        exact Finset.notMem_empty S
      | cons f fs ihf =>
        rw [List.foldr_cons, Finset.mem_insert, ihf]
        simp [eq_comm]
    simp only [allFactorSets, List.foldr_cons, Finset.mem_union] at ih ⊢
    rw [hterm term, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

private lemma allFactorSets_filter_subset {n : ℕ} (R : List (List (MAFactor L M n)))
    (p : List (MAFactor L M n) → Bool) :
    allFactorSets (R.filter p) ⊆ allFactorSets R := by
  intro S hS; rw [mem_allFactorSets_iff] at hS ⊢
  obtain ⟨term, ht, f, hf, rfl⟩ := hS
  exact ⟨term, (List.mem_filter.mp ht).1, f, hf, rfl⟩

private lemma evalPoly_const_of_all_nil {n : ℕ} :
    ∀ (R : List (List (MAFactor L M n))), (∀ term ∈ R, term = []) →
      ∃ cR : Bool, ∀ a : Fin n → M, evalPoly R a = cR
  | [], _ => ⟨false, fun _ ↦ rfl⟩
  | term :: rest, hnil => by
    obtain rfl : term = [] := hnil term List.mem_cons_self
    obtain ⟨cR, hcR⟩ := evalPoly_const_of_all_nil rest fun t ht ↦ hnil t (List.mem_cons_of_mem _ ht)
    refine ⟨!cR, fun a ↦ ?_⟩
    rw [evalPoly_cons, hcR a]; cases cR <;> rfl

private lemma evalPoly_eq_const_of_empty_sets {n : ℕ} {R : List (List (MAFactor L M n))}
    (hempty : (allFactorSets R).card = 0) :
    ∃ cR : Bool, ∀ a : Fin n → M, evalPoly R a = cR := by
  rw [Finset.card_eq_zero] at hempty
  refine evalPoly_const_of_all_nil R fun term ht ↦ ?_
  cases term with
  | nil => rfl
  | cons f fs =>
    exfalso
    have hmem : Finset.univ.image f.embed ∈ allFactorSets R :=
      mem_allFactorSets_iff.mpr ⟨f :: fs, ht, f, List.mem_cons_self, rfl⟩
    rw [hempty] at hmem; exact Finset.notMem_empty _ hmem

private lemma isMA_of_imp {n : ℕ} {φ ψ : L[[M]].Formula (Fin n)}
    (himp : ∀ a : Fin n → M, φ.Realize a → ψ.Realize a)
    (hψ : Formula.IsMutuallyAlgebraic M ψ) : Formula.IsMutuallyAlgebraic M φ := by
  obtain ⟨k, hk⟩ := hψ
  refine ⟨k, fun S hS hSc a₀ ↦ ?_⟩
  refine le_trans (Set.encard_mono fun b hb ↦ himp _ hb) (hk S hS hSc a₀)

private lemma countP_le_add_countP {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

private lemma countP_exists_le_sum_map {α β : Type*} (l : List α) (ls : List β) (f : β → α → Bool) :
    (l.countP fun x ↦ @decide (∃ y ∈ ls, f y x = true) (Classical.propDecidable _)) ≤
      (ls.map fun y ↦ l.countP (f y)).sum := by
  classical
  induction ls with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := countP_le_add_countP l
      (fun x ↦ @decide (∃ z ∈ y :: ys, f z x = true) (Classical.propDecidable _))
      (f y) (fun x ↦ @decide (∃ z ∈ ys, f z x = true) (Classical.propDecidable _)) (fun x _ hx ↦ by
        obtain ⟨z, hz, hzx⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hx
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact Or.inl hzx
        · exact Or.inr (@decide_eq_true _ (Classical.propDecidable _) ⟨z, hmem, hzx⟩))
    omega

private lemma sum_map_le_sum_map {α : Type*} (ls : List α) (f g : α → ℕ)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

private lemma evalPoly_eq_true_exists {n : ℕ} (p : List (List (MAFactor L M n))) (a : Fin n → M)
    (h : evalPoly p a = true) : ∃ t ∈ p, evalTerm t a = true := by
  induction p with
  | nil => simp [evalPoly] at h
  | cons t ts ih =>
    rw [evalPoly_cons] at h
    by_cases ht : evalTerm t a = true
    · exact ⟨t, List.mem_cons_self, ht⟩
    · have htf : evalTerm t a = false := Bool.eq_false_iff.mpr ht
      rw [htf, Bool.false_xor] at h
      obtain ⟨u, hu, hu_sat⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem t hu, hu_sat⟩

private lemma evalTerm_eq_true_mem {n : ℕ} (t : List (MAFactor L M n)) (a : Fin n → M)
    (h : evalTerm t a = true) {f : MAFactor L M n} (hf : f ∈ t) : f.eval a = true := by
  induction t with
  | nil => exact absurd hf List.not_mem_nil
  | cons g gs ih =>
    rw [evalTerm_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hf with rfl | hm
    · exact h.1
    · exact ih h.2 hm

private lemma evalPoly_filter_xor {n : ℕ} (R : List (List (MAFactor L M n)))
    (p : List (MAFactor L M n) → Bool) (a : Fin n → M) :
    Bool.xor (evalPoly (R.filter p) a) (evalPoly (R.filter fun t ↦ !p t) a) = evalPoly R a := by
  induction R with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p t <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
      rw [evalPoly_cons, evalPoly_cons, ← ih] <;>
      cases evalTerm t a <;> cases evalPoly (ts.filter p) a <;>
      cases evalPoly (ts.filter fun t ↦ !p t) a <;> rfl

private lemma evalPoly_eq_evalPoly_of_forall_evalTerm {n : ℕ} :
    ∀ (p : List (List (MAFactor L M n))) (a b : Fin n → M),
      (∀ t ∈ p, evalTerm t a = evalTerm t b) → evalPoly p a = evalPoly p b
  | [], _, _, _ => rfl
  | t :: ts, a, b, h => by
    rw [evalPoly_cons, evalPoly_cons, h t List.mem_cons_self,
      evalPoly_eq_evalPoly_of_forall_evalTerm ts a b fun u hu ↦ h u (List.mem_cons_of_mem t hu)]

private def compileBilinearExpr {n : ℕ} {X' Y' : Type*}
    (fR : Y' → L[[M]].Formula (Fin n)) (fL : X' → L[[M]].Formula (Fin n)) :
    BoolBilinearExpr X' Y' → L[[M]].Formula (Fin n)
  | .const false => ⊥
  | .const true => ⊤
  | .xSlice y₀ => fR y₀
  | .ySlice x₀ => fL x₀
  | .xor e₁ e₂ => ∼((compileBilinearExpr fR fL e₁).iff (compileBilinearExpr fR fL e₂))
  | .and e₁ e₂ => compileBilinearExpr fR fL e₁ ⊓ compileBilinearExpr fR fL e₂

private lemma compileBilinearExpr_isBCQFMA {n : ℕ} {X' Y' : Type*}
    (fR : Y' → L[[M]].Formula (Fin n)) (fL : X' → L[[M]].Formula (Fin n))
    (hfR : ∀ y₀, Formula.IsBCQFMA M (fR y₀)) (hfL : ∀ x₀, Formula.IsBCQFMA M (fL x₀)) :
    ∀ e : BoolBilinearExpr X' Y', Formula.IsBCQFMA M (compileBilinearExpr fR fL e)
  | .const false => Formula.IsBCQFMA.bot
  | .const true => Formula.IsBCQFMA.top
  | .xSlice y₀ => hfR y₀
  | .ySlice x₀ => hfL x₀
  | .xor e₁ e₂ =>
    ((compileBilinearExpr_isBCQFMA fR fL hfR hfL e₁).iff
      (compileBilinearExpr_isBCQFMA fR fL hfR hfL e₂)).not
  | .and e₁ e₂ =>
    (compileBilinearExpr_isBCQFMA fR fL hfR hfL e₁).inf
      (compileBilinearExpr_isBCQFMA fR fL hfR hfL e₂)

private lemma compileBilinearExpr_eval {n : ℕ} {X' Y' : Type*}
    (S : X' → Y' → Bool) {merge : X' → Y' → Fin n → M}
    {fR : Y' → L[[M]].Formula (Fin n)} {fL : X' → L[[M]].Formula (Fin n)}
    (hfR : ∀ y₀ x y,
      @decide ((fR y₀).Realize (merge x y)) (Classical.propDecidable _) = S x y₀)
    (hfL : ∀ x₀ x y,
      @decide ((fL x₀).Realize (merge x y)) (Classical.propDecidable _) = S x₀ y) :
    ∀ (e : BoolBilinearExpr X' Y') (x : X') (y : Y'),
      @decide ((compileBilinearExpr fR fL e).Realize (merge x y)) (Classical.propDecidable _) =
        e.eval S x y
  | .const false, _, _ => by simp [compileBilinearExpr, Formula.Realize, BoolBilinearExpr.eval]
  | .const true, _, _ => by simp [compileBilinearExpr, Formula.Realize, BoolBilinearExpr.eval]
  | .xSlice y₀, x, y => hfR y₀ x y
  | .ySlice x₀, x, y => hfL x₀ x y
  | .xor e₁ e₂, x, y => by
    have h₁ := compileBilinearExpr_eval S hfR hfL e₁ x y
    have h₂ := compileBilinearExpr_eval S hfR hfL e₂ x y
    dsimp only [compileBilinearExpr, BoolBilinearExpr.eval]
    rw [← h₁, ← h₂]
    change @decide (BoundedFormula.Realize (∼((compileBilinearExpr fR fL e₁).iff
        (compileBilinearExpr fR fL e₂))) (merge x y) default) (Classical.propDecidable _) = _
    rw [BoundedFormula.realize_not, BoundedFormula.realize_iff]
    by_cases p₁ : BoundedFormula.Realize (compileBilinearExpr fR fL e₁) (merge x y) default <;>
      by_cases p₂ : BoundedFormula.Realize (compileBilinearExpr fR fL e₂) (merge x y) default <;>
      simp [p₁, p₂, Formula.Realize]
  | .and e₁ e₂, x, y => by
    have h₁ := compileBilinearExpr_eval S hfR hfL e₁ x y
    have h₂ := compileBilinearExpr_eval S hfR hfL e₂ x y
    dsimp only [compileBilinearExpr, BoolBilinearExpr.eval]
    rw [← h₁, ← h₂]
    change @decide (BoundedFormula.Realize ((compileBilinearExpr fR fL e₁) ⊓
        (compileBilinearExpr fR fL e₂)) (merge x y) default) (Classical.propDecidable _) = _
    rw [BoundedFormula.realize_inf]
    by_cases p₁ : BoundedFormula.Realize (compileBilinearExpr fR fL e₁) (merge x y) default <;>
      by_cases p₂ : BoundedFormula.Realize (compileBilinearExpr fR fL e₂) (merge x y) default <;>
      simp [p₁, p₂, Formula.Realize]

private lemma countP_finRange_cut_le {N p : ℕ} {ψ : L[[M]].Formula (Fin p)}
    (hψ : Formula.IsMutuallyAlgebraic M ψ) {n : ℕ} (ι : Fin p ↪ Fin n)
    (T Tc : Finset (Fin n)) (hTc : ∀ i, i ∈ Tc ↔ i ∉ T)
    (hTe : ∃ i₀ : Fin p, ι i₀ ∈ T) (hTec : ∃ j₀ : Fin p, ι j₀ ∉ T)
    (b : Fin N → (Fin Tc.card → M))
    (hbDisj : ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → ∀ j₁ j₂ : Fin Tc.card, b r₁ j₁ ≠ b r₂ j₂)
    (eT : ↥T ≃ Fin T.card) (eTc : ↥Tc ≃ Fin Tc.card)
    (x : Fin T.card → M) :
    ((List.finRange N).countP fun r ↦
      @decide (ψ.Realize ((fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else
        b r (eTc ⟨i, (hTc i).mpr hi⟩)) ∘ ⇑ι))
        (Classical.propDecidable _)) ≤ Classical.choose hψ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hTe
  obtain ⟨j₀, hj₀⟩ := hTec
  let k := Classical.choose hψ
  have hk : Formula.IsMutuallyAlgebraicWithBound M ψ k := Classical.choose_spec hψ
  let S_p : Set (Fin p) := {i : Fin p | ι i ∈ T}
  have hSp : S_p.Nonempty := ⟨i₀, hi₀⟩
  have hSpc : (S_pᶜ : Set (Fin p)).Nonempty := ⟨j₀, hj₀⟩
  let a₀ : ↥S_p → M := fun ⟨i, hi⟩ ↦ x (eT ⟨ι i, hi⟩)
  let mk (r : Fin N) : Fin n → M := fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else
    b r (eTc ⟨i, (hTc i).mpr hi⟩)
  let lift (r : Fin N) : ↥(S_pᶜ : Set (Fin p)) → M := fun ⟨i, hi⟩ ↦
    b r (eTc ⟨ι i, (hTc (ι i)).mpr hi⟩)
  have hinj : Function.Injective lift := fun r₁ r₂ hEq ↦ by
    by_contra hne
    exact hbDisj r₁ r₂ hne _ _ (congrFun hEq ⟨j₀, hj₀⟩)
  let bad : Finset (Fin N) := Finset.univ.filter fun r ↦ ψ.Realize (mk r ∘ ⇑ι)
  have hcount : ((List.finRange N).countP fun r ↦
      @decide (ψ.Realize (mk r ∘ ⇑ι)) (Classical.propDecidable _)) = bad.card := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.finRange N).filter fun r ↦
        @decide (ψ.Realize (mk r ∘ ⇑ι)) (Classical.propDecidable _)).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext r; simp [bad]
  rw [hcount]
  have hcard : (bad.card : ℕ∞) ≤ k := by
    calc (bad.card : ℕ∞) = (bad : Set (Fin N)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
      _ = (lift '' (bad : Set (Fin N))).encard := (hinj.injOn.encard_image).symm
      _ ≤ k := by
        refine (Set.encard_mono ?_).trans (hk S_p hSp hSpc a₀)
        rintro _ ⟨r, hr, rfl⟩
        have hsat : ψ.Realize (mk r ∘ ⇑ι) := (Finset.mem_filter.mp hr).2
        have hEq : mk r ∘ ⇑ι = Formula.patchTuple S_p a₀ (lift r) := by
          ext i; dsimp only [Function.comp_apply, mk]
          by_cases hi : i ∈ S_p
          · have hTi : ι i ∈ T := hi
            simp [hTi, Formula.patchTuple_of_mem _ _ hi, a₀]
          · have hTi : ι i ∉ T := hi
            simp [hTi, Formula.patchTuple_of_notMem _ _ hi, lift]
        change ψ.Realize (Formula.patchTuple S_p a₀ (lift r)); rwa [← hEq]
  exact Nat.cast_le.mp hcard

private lemma qf_base_of_empty_sets {n : ℕ}
    (ih_lt : ∀ m < n, ∀ θ : L[[M]].Formula (Fin m), θ.IsQF →
      ∃ ψ : L[[M]].Formula (Fin m),
        (∀ x : Fin m → M, θ.Realize x ↔ ψ.Realize x) ∧ Formula.IsBCQFMA M ψ)
    (A : L[[M]].Formula (Fin n)) (hA_qf : A.IsQF) (F : Finset M) (c₀ : Bool)
    (alphas : List (L[[M]].Formula (Fin n)))
    (halphas : ∀ α ∈ alphas, Formula.IsMutuallyAlgebraic M α)
    (R : List (List (MAFactor L M n))) (hempty : (allFactorSets R).card = 0)
    (hagree : ∀ a : Fin n → M, (∀ i, a i ∉ F) →
      @decide (A.Realize a) (Classical.propDecidable _) =
        Bool.xor c₀ (Bool.xor (xorAlphas alphas a) (evalPoly R a))) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, A.Realize a ↔ ψ.Realize a) ∧ Formula.IsBCQFMA M ψ := by
  classical
  cases n with
  | zero => exact ⟨A, fun _ ↦ Iff.rfl, Formula.IsBCQFMA.of_subsingleton hA_qf⟩
  | succ n' =>
    obtain ⟨cR, hcR⟩ := evalPoly_eq_const_of_empty_sets hempty
    let coordEmb (i : Fin (n' + 1)) : Fin 1 ↪ Fin (n' + 1) :=
      ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩
    let eqCoord (i : Fin (n' + 1)) (c : M) : L[[M]].Formula (Fin (n' + 1)) :=
      ((Term.var 0).equal (L.con c).term).relabel ⇑(coordEmb i)
    have heq_real : ∀ i c (a : Fin (n' + 1) → M),
        (eqCoord i c).Realize a ↔ a i = c := fun i c a ↦ by
      dsimp only [eqCoord]; rw [Formula.realize_relabel]
      rw [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual]
      change a i = c ↔ a i = c; rfl
    have heq_bc : ∀ i c, Formula.IsBCQFMA M (eqCoord i c) := fun i c ↦
      Formula.IsBCQFMA.of_relabel (BoundedFormula.IsAtomic.equal _ _).isQF
        (Formula.isMutuallyAlgebraic_of_subsingleton ((Term.var 0).equal (L.con c).term))
        (coordEmb i)
    let pairs := (List.finRange (n' + 1)).product F.toList
    let avoidF : L[[M]].Formula (Fin (n' + 1)) :=
      BoundedFormula.listInf (pairs.map fun p ↦ ∼(eqCoord p.1 p.2))
    have havoid_real : ∀ a : Fin (n' + 1) → M,
        avoidF.Realize a ↔ ∀ i : Fin (n' + 1), a i ∉ F := fun a ↦ by
      simp only [avoidF, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map]
      constructor
      · intro h i hiF
        have h1 := h _ ⟨(i, a i),
          List.mem_product.mpr ⟨List.mem_finRange _, Finset.mem_toList.mpr hiF⟩, rfl⟩
        rw [← Formula.Realize, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
          heq_real] at h1
        exact h1 rfl
      · rintro h _ ⟨⟨i, c⟩, hcF, rfl⟩
        rw [← Formula.Realize, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
          heq_real]
        intro hic; exact h i (hic ▸ Finset.mem_toList.mp (List.mem_product.mp hcF).2)
    have havoid_bc : Formula.IsBCQFMA M avoidF := by
      refine Formula.IsBCQFMA.listInf fun _ h ↦ ?_
      rw [List.mem_map] at h; obtain ⟨⟨i, c⟩, _, rfl⟩ := h; exact (heq_bc i c).not
    have hsupMA : Formula.IsMutuallyAlgebraic M (BoundedFormula.listSup alphas) :=
      Formula.isMutuallyAlgebraic_listSup halphas
    have hhyp : ∀ (i : Fin (n' + 1)) (c : M), c ∈ F →
        ∃ χ : L[[M]].Formula (Fin n'),
          (∀ b : Fin n' → M, (Formula.substCoord (M := M) A i c).Realize b ↔ χ.Realize b) ∧
          Formula.IsBCQFMA M χ := fun i c _ ↦
      ih_lt n' (Nat.lt_succ_self n') (Formula.substCoord (M := M) A i c)
        (Formula.substCoord_isQF hA_qf i c)
    cases hcomb : Bool.xor c₀ cR
    · let ψ₀ : L[[M]].Formula (Fin (n' + 1)) := A ⊓ avoidF
      have hψ₀_MA : Formula.IsMutuallyAlgebraic M ψ₀ := by
        refine isMA_of_imp (fun a ha ↦ ?_) hsupMA
        rw [Formula.Realize, BoundedFormula.realize_inf] at ha
        have hF : ∀ i, a i ∉ F := (havoid_real a).mp ha.2
        have h1 := hagree a hF
        rw [hcR a] at h1
        have hAtrue : @decide (A.Realize a) (Classical.propDecidable _) = true :=
          decide_eq_true ha.1
        rw [hAtrue] at h1
        have hxor : xorAlphas alphas a = true := by
          revert h1 hcomb; generalize c₀ = x0; generalize cR = xR
          generalize xorAlphas alphas a = xa
          cases x0 <;> cases xR <;> cases xa <;> simp_all
        exact listSup_realize_of_xorAlphas hxor
      have hψ₀_bc : Formula.IsBCQFMA M ψ₀ :=
        Formula.IsBCQFMA.of_isQF_isMA (hA_qf.inf havoid_bc.isQF) hψ₀_MA
      refine Formula.exists_isBCQFMA_of_restrict_hyperplanes A F ψ₀ hψ₀_bc (fun a hF ↦ ?_) hhyp
      change A.Realize a ↔ BoundedFormula.Realize (A ⊓ avoidF) a default
      rw [BoundedFormula.realize_inf]
      exact ⟨fun ha ↦ ⟨ha, (havoid_real a).mpr hF⟩, And.left⟩
    · let A₁ : L[[M]].Formula (Fin (n' + 1)) := (∼A) ⊓ avoidF
      have hA₁_MA : Formula.IsMutuallyAlgebraic M A₁ := by
        refine isMA_of_imp (fun a ha ↦ ?_) hsupMA
        rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not] at ha
        have hF : ∀ i, a i ∉ F := (havoid_real a).mp ha.2
        have h1 := hagree a hF
        rw [hcR a] at h1
        have hAfalse : @decide (A.Realize a) (Classical.propDecidable _) = false :=
          decide_eq_false ha.1
        rw [hAfalse] at h1
        have hxor : xorAlphas alphas a = true := by
          revert h1 hcomb; generalize c₀ = x0; generalize cR = xR
          generalize xorAlphas alphas a = xa
          cases x0 <;> cases xR <;> cases xa <;> simp_all
        exact listSup_realize_of_xorAlphas hxor
      let ψ₀ : L[[M]].Formula (Fin (n' + 1)) := ∼A₁
      have hψ₀_bc : Formula.IsBCQFMA M ψ₀ :=
        (Formula.IsBCQFMA.of_isQF_isMA (hA_qf.not.inf havoid_bc.isQF) hA₁_MA).not
      refine Formula.exists_isBCQFMA_of_restrict_hyperplanes A F ψ₀ hψ₀_bc (fun a hF ↦ ?_) hhyp
      change A.Realize a ↔ BoundedFormula.Realize (∼((∼A) ⊓ avoidF)) a default
      rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_not]
      exact ⟨fun ha h ↦ h.1 ha, fun h ↦ by_contra fun ha ↦ h ⟨ha, (havoid_real a).mpr hF⟩⟩

private lemma qf_slice_majority_vote {n : ℕ}
    (ih_lt : ∀ m < n, ∀ θ : L[[M]].Formula (Fin m), θ.IsQF →
      ∃ ψ : L[[M]].Formula (Fin m),
        (∀ x : Fin m → M, θ.Realize x ↔ ψ.Realize x) ∧ Formula.IsBCQFMA M ψ)
    (A : L[[M]].Formula (Fin n)) (hA_qf : A.IsQF) (F : Finset M) (c₀ : Bool)
    (alphas : List (L[[M]].Formula (Fin n)))
    (halphas : ∀ α ∈ alphas, Formula.IsMutuallyAlgebraic M α)
    (sep cross : List (List (MAFactor L M n)))
    (T Tc : Finset (Fin n)) (hTc : ∀ i, i ∈ Tc ↔ i ∉ T)
    (hT_ne : T.Nonempty) (hTc_ne : Tc.Nonempty) (hT_lt : T.card < n)
    (eT : ↥T ≃ Fin T.card) (eTc : ↥Tc ≃ Fin Tc.card)
    (crossRep : (t : List (MAFactor L M n)) → t ∈ cross → MAFactor L M n)
    (hcrossRep_spec : ∀ t (ht : t ∈ cross), crossRep t ht ∈ t ∧
      (∃ i₀, (crossRep t ht).embed i₀ ∈ T) ∧ (∃ j₀, (crossRep t ht).embed j₀ ∉ T))
    (hagree_sep_cross : ∀ a : Fin n → M, (∀ i, a i ∉ F) →
      @decide (A.Realize a) (Classical.propDecidable _) =
        Bool.xor c₀ (Bool.xor (xorAlphas alphas a)
          (Bool.xor (evalPoly sep a) (evalPoly cross a))))
    (y₀ : Fin Tc.card → M) (b : Fin (2 * ((alphas.attach.map fun ⟨α, hα⟩ ↦
        Classical.choose (halphas α hα)).sum +
      (cross.attach.map fun ⟨t, ht⟩ ↦
        Classical.choose (crossRep t ht).isMA).sum) + 1) → Fin Tc.card → M)
    (hbF : ∀ r j, b r j ∉ F)
    (hbSep : ∀ r (x : Fin T.card → M), evalPoly sep (fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else
        b r (eTc ⟨i, (hTc i).mpr hi⟩)) =
      evalPoly sep (fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else
        y₀ (eTc ⟨i, (hTc i).mpr hi⟩)))
    (hbDisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ j₁ j₂, b r₁ j₁ ≠ b r₂ j₂) :
    ∃ φT : L[[M]].Formula (Fin T.card), Formula.IsBCQFMA M φT ∧
      ∀ x : Fin T.card → M, (∀ j, x j ∉ F) →
        (φT.Realize x ↔ evalPoly sep (fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else
          y₀ (eTc ⟨i, (hTc i).mpr hi⟩)) = true) := by
  classical
  let K_alphas : ℕ := (alphas.attach.map fun ⟨α, hα⟩ ↦ Classical.choose (halphas α hα)).sum
  let K_cross : ℕ :=
    (cross.attach.map fun ⟨t, ht⟩ ↦ Classical.choose (crossRep t ht).isMA).sum
  let K_tot : ℕ := K_alphas + K_cross
  let N : ℕ := 2 * K_tot + 1
  let mergeT (x : Fin T.card → M) (y : Fin Tc.card → M) : Fin n → M :=
    fun i ↦ if hi : i ∈ T then x (eT ⟨i, hi⟩) else y (eTc ⟨i, (hTc i).mpr hi⟩)
  have hsub_ex : ∀ r : Fin N, ∃ ψr : L[[M]].Formula (Fin T.card),
      (∀ x : Fin T.card → M, A.Realize (mergeT x (b r)) ↔ ψr.Realize x) ∧
      Formula.IsBCQFMA M ψr := fun r ↦ by
    let sub (i : Fin n) : L[[M]].Term (Fin T.card) :=
      if hi : i ∈ T then Term.var (eT ⟨i, hi⟩) else (L.con (b r (eTc ⟨i, (hTc i).mpr hi⟩))).term
    have hsub_qf : (A.subst sub).IsQF := Formula.isQF_formula_subst hA_qf sub
    obtain ⟨ψr, hψr_eq, hψr_bc⟩ := ih_lt T.card hT_lt (A.subst sub) hsub_qf
    refine ⟨ψr, fun x ↦ ?_, hψr_bc⟩
    have hvec : (fun i ↦ Term.realize x (sub i)) = mergeT x (b r) := by
      ext i; dsimp only [sub, mergeT]; split_ifs with hi
      · simp
      · simp [Constants.term, Language.con]; rfl
    have h1 : BoundedFormula.Realize (A.subst sub) x default ↔ ψr.Realize x := hψr_eq x
    rw [BoundedFormula.realize_subst, hvec] at h1
    change BoundedFormula.Realize A (mergeT x (b r)) default ↔ _
    rwa [Eq.to_iff (congrArg (BoundedFormula.Realize A _) (Subsingleton.elim _ default))]
  choose ψr hψr_eq hψr_bc using hsub_ex
  let fs : List (L[[M]].Formula (Fin T.card)) := (List.finRange N).map ψr
  let majBase : L[[M]].Formula (Fin T.card) := Formula.atLeastCount (M := M) (K_tot + 1) fs
  let majFin : L[[M]].Formula (Fin T.card) := if c₀ then ∼majBase else majBase
  have hmaj_bc : Formula.IsBCQFMA M majFin := by
    have hbc : Formula.IsBCQFMA M majBase := Formula.isBCQFMA_atLeastCount _ _ fun f hf ↦ by
      rw [List.mem_map] at hf; obtain ⟨r, _, rfl⟩ := hf; exact hψr_bc r
    cases c₀ <;> [exact hbc; exact hbc.not]
  refine ⟨majFin, hmaj_bc, fun x hxF ↦ ?_⟩
  let target : Bool := Bool.xor c₀ (evalPoly sep (mergeT x y₀))
  have herr_tot : (fs.countP fun f ↦
      decide ((@decide (f.Realize x) (Classical.propDecidable _)) ≠ target)) ≤ K_tot := by
    have hcount_fin : (fs.countP fun f ↦
        decide ((@decide (f.Realize x) (Classical.propDecidable _)) ≠ target)) =
        ((List.finRange N).countP fun r ↦
          decide ((@decide ((ψr r).Realize x) (Classical.propDecidable _)) ≠ target)) := by
      dsimp only [fs]; rw [List.countP_map]; rfl
    rw [hcount_fin]
    have hbad_imp : ∀ r : Fin N,
        (@decide ((ψr r).Realize x) (Classical.propDecidable _)) ≠ target →
        xorAlphas alphas (mergeT x (b r)) = true ∨
          evalPoly cross (mergeT x (b r)) = true := fun r hne ↦ by
      have hmF : ∀ i : Fin n, mergeT x (b r) i ∉ F := fun i ↦ by
        dsimp only [mergeT]; split_ifs with hi
        · exact hxF _
        · exact hbF r _
      have h1 := hagree_sep_cross (mergeT x (b r)) hmF
      rw [hbSep r x] at h1
      have hEqA : @decide ((ψr r).Realize x) (Classical.propDecidable _) =
          @decide (A.Realize (mergeT x (b r))) (Classical.propDecidable _) := by
        by_cases hs : (ψr r).Realize x
        · simp [hs, (hψr_eq r x).mpr hs]
        · simp [hs, mt (hψr_eq r x).mp hs]
      rw [hEqA, h1] at hne
      dsimp only [target] at hne
      cases hxa : xorAlphas alphas (mergeT x (b r)) <;>
        cases hxc : evalPoly cross (mergeT x (b r))
      · exfalso; apply hne; rw [hxa, hxc]
        cases c₀ <;> cases evalPoly sep (mergeT x y₀) <;> rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hle_or := countP_le_add_countP (List.finRange N)
      (fun r ↦ decide ((@decide ((ψr r).Realize x) (Classical.propDecidable _)) ≠ target))
      (fun r ↦ xorAlphas alphas (mergeT x (b r)))
      (fun r ↦ evalPoly cross (mergeT x (b r)))
      (fun r _ hr ↦ hbad_imp r (of_decide_eq_true hr))
    have hle_alphas : ((List.finRange N).countP fun r ↦ xorAlphas alphas (mergeT x (b r))) ≤
        K_alphas := by
      have hmono : ((List.finRange N).countP fun r ↦ xorAlphas alphas (mergeT x (b r))) ≤
          ((List.finRange N).countP fun r ↦ @decide (∃ p ∈ alphas.attach,
            (@decide (p.val.Realize (mergeT x (b r))) (Classical.propDecidable _)) = true)
            (Classical.propDecidable _)) := by
        refine List.countP_mono_left fun r _ hr ↦ @decide_eq_true _ (Classical.propDecidable _) ?_
        have hsup := listSup_realize_of_xorAlphas hr
        rw [Formula.Realize, BoundedFormula.realize_listSup] at hsup
        obtain ⟨α, hα, hsat⟩ := hsup
        exact ⟨⟨α, hα⟩, List.mem_attach _ _, @decide_eq_true _ (Classical.propDecidable _) hsat⟩
      have hsum := countP_exists_le_sum_map (List.finRange N) alphas.attach
        (fun p r ↦ @decide (p.val.Realize (mergeT x (b r))) (Classical.propDecidable _))
      have hbd := sum_map_le_sum_map alphas.attach
        (fun p ↦ (List.finRange N).countP fun r ↦
          @decide (p.val.Realize (mergeT x (b r))) (Classical.propDecidable _))
        (fun p ↦ Classical.choose (halphas p.val p.property)) (fun ⟨α, hα⟩ _ ↦ by
          obtain ⟨i₀, hi₀⟩ := hT_ne
          obtain ⟨j₀, hj₀⟩ := hTc_ne
          have hcnt := countP_finRange_cut_le (halphas α hα) (Function.Embedding.refl (Fin n))
            T Tc hTc ⟨i₀, hi₀⟩ ⟨j₀, (hTc j₀).mp hj₀⟩ b hbDisj eT eTc x
          refine le_trans (le_of_eq (congrArg (fun q ↦ (List.finRange N).countP q)
            (funext fun r ↦ ?_))) hcnt
          congr 1)
      exact le_trans (le_trans hmono hsum) hbd
    have hle_cross : ((List.finRange N).countP fun r ↦ evalPoly cross (mergeT x (b r))) ≤
        K_cross := by
      have hmono : ((List.finRange N).countP fun r ↦ evalPoly cross (mergeT x (b r))) ≤
          ((List.finRange N).countP fun r ↦ @decide (∃ p ∈ cross.attach,
            (crossRep p.val p.property).eval (mergeT x (b r)) = true)
            (Classical.propDecidable _)) := by
        refine List.countP_mono_left fun r _ hr ↦ @decide_eq_true _ (Classical.propDecidable _) ?_
        obtain ⟨t, ht, htsat⟩ := evalPoly_eq_true_exists cross (mergeT x (b r)) hr
        exact ⟨⟨t, ht⟩, List.mem_attach _ _,
          evalTerm_eq_true_mem t (mergeT x (b r)) htsat (hcrossRep_spec t ht).1⟩
      have hsum := countP_exists_le_sum_map (List.finRange N) cross.attach
        (fun p r ↦ (crossRep p.val p.property).eval (mergeT x (b r)))
      have hbd := sum_map_le_sum_map cross.attach
        (fun p ↦ (List.finRange N).countP fun r ↦ (crossRep p.val p.property).eval (mergeT x (b r)))
        (fun p ↦ Classical.choose (crossRep p.val p.property).isMA) (fun ⟨t, ht⟩ _ ↦ by
          have hsp := hcrossRep_spec t ht
          exact countP_finRange_cut_le (crossRep t ht).isMA (crossRep t ht).embed
            T Tc hTc hsp.2.1 hsp.2.2 b hbDisj eT eTc x)
      exact le_trans (le_trans hmono hsum) hbd
    exact le_trans hle_or (Nat.add_le_add hle_alphas hle_cross)
  have hmajBase := Formula.realize_majVote_eq K_tot fs (by simp [fs, N]) x target herr_tot
  dsimp only [majFin]
  cases hc0 : c₀
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hmajBase]; dsimp only [target]; rw [hc0, Bool.false_xor]
  · simp only [↓reduceIte, Formula.Realize, BoundedFormula.realize_not]
    change ¬majBase.Realize x ↔ evalPoly sep (mergeT x y₀) = true
    rw [hmajBase]; dsimp only [target]; rw [hc0, Bool.true_xor]
    cases evalPoly sep (mergeT x y₀) <;> simp

private lemma iff_not_iff_of_not_iff_iff {p q r : Prop} (h : ¬(p ↔ q) ↔ r) : p ↔ ¬(r ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

private lemma qf_step_reduction [Infinite M] {n : ℕ}
    (ih_lt : ∀ m < n, ∀ θ : L[[M]].Formula (Fin m), θ.IsQF →
      ∃ ψ : L[[M]].Formula (Fin m),
        (∀ x : Fin m → M, θ.Realize x ↔ ψ.Realize x) ∧ Formula.IsBCQFMA M ψ) :
    ∀ (k : ℕ) (A : L[[M]].Formula (Fin n)), A.IsQF → ∀ (F : Finset M) (c₀ : Bool)
      (alphas : List (L[[M]].Formula (Fin n))),
      (∀ α ∈ alphas, Formula.IsMutuallyAlgebraic M α) →
      ∀ (R : List (List (MAFactor L M n))),
      (∀ term ∈ R, ∀ f ∈ term, (Finset.univ.image f.embed).card < n) →
      (∀ term ∈ R, term.Pairwise fun f₁ f₂ ↦ Disjoint (Finset.univ.image f₁.embed)
        (Finset.univ.image f₂.embed)) →
      (allFactorSets R).card ≤ k →
      (∀ a : Fin n → M, (∀ i, a i ∉ F) →
        @decide (A.Realize a) (Classical.propDecidable _) =
          Bool.xor c₀ (Bool.xor (xorAlphas alphas a) (evalPoly R a))) →
      ∃ ψ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, A.Realize a ↔ ψ.Realize a) ∧ Formula.IsBCQFMA M ψ := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA_qf F c₀ alphas halphas R _ _ hcard hagree
    exact qf_base_of_empty_sets ih_lt A hA_qf F c₀ alphas halphas R (Nat.eq_zero_of_le_zero hcard)
      hagree
  | succ k ih_k =>
    intro A hA_qf F c₀ alphas halphas R hR_lt hR_disj hcard hagree
    by_cases hzero : (allFactorSets R).card = 0
    · exact qf_base_of_empty_sets ih_lt A hA_qf F c₀ alphas halphas R hzero hagree
    · obtain ⟨S, hS_all⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨term₀, hterm₀, f₀, hf₀, rfl⟩ := mem_allFactorSets_iff.mp hS_all
      let S := Finset.univ.image f₀.embed
      change S ∈ allFactorSets R at hS_all
      let Sc : Finset (Fin n) := Finset.univ \ S
      have hSc_iff : ∀ i, i ∈ Sc ↔ i ∉ S := fun i ↦ by simp [Sc]
      have hS_iff : ∀ i, i ∈ S ↔ i ∉ Sc := fun i ↦ by simp [Sc]
      have hSne : S.Nonempty := ⟨f₀.embed ⟨0, f₀.posArity⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hS_lt : S.card < n := hR_lt term₀ hterm₀ f₀ hf₀
      have hSc_ne : Sc.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_fin n]
        omega
      have hSc_lt : Sc.card < n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin n]
        have hpos : 0 < S.card := Finset.card_pos.mpr hSne
        omega
      let eS : ↥S ≃ Fin S.card := S.equivFin
      let eSc : ↥Sc ≃ Fin Sc.card := Sc.equivFin
      let ιS : Fin S.card ↪ Fin n :=
        ⟨fun j ↦ (eS.symm j).val, fun _ _ h ↦ eS.symm.injective (Subtype.ext h)⟩
      let ιSc : Fin Sc.card ↪ Fin n :=
        ⟨fun j ↦ (eSc.symm j).val, fun _ _ h ↦ eSc.symm.injective (Subtype.ext h)⟩
      let merge (x : Fin S.card → M) (y : Fin Sc.card → M) : Fin n → M :=
        fun i ↦ if hi : i ∈ S then x (eS ⟨i, hi⟩) else y (eSc ⟨i, (hSc_iff i).mpr hi⟩)
      let resL (a : Fin n → M) : Fin S.card → M := fun j ↦ a (eS.symm j).val
      let resR (a : Fin n → M) : Fin Sc.card → M := fun j ↦ a (eSc.symm j).val
      have hmerge_res : ∀ a : Fin n → M, merge (resL a) (resR a) = a := fun a ↦ by
        ext i; dsimp only [merge, resL, resR]; split_ifs with hi
        · exact congrArg a (congrArg Subtype.val (eS.symm_apply_apply ⟨i, hi⟩))
        · exact congrArg a (congrArg Subtype.val (eSc.symm_apply_apply _))
      let isSepTerm (term : List (MAFactor L M n)) : Bool :=
        decide (∀ f ∈ term, Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S)
      let sep := R.filter isSepTerm
      let cross := R.filter fun t ↦ !isSepTerm t
      have hR_split : ∀ a : Fin n → M,
          evalPoly R a = Bool.xor (evalPoly sep a) (evalPoly cross a) := fun a ↦
        (evalPoly_filter_xor R isSepTerm a).symm
      have hcross_card : (allFactorSets cross).card ≤ k := by
        have hnotS : S ∉ allFactorSets cross := by
          intro hSin; rw [mem_allFactorSets_iff] at hSin
          obtain ⟨term, ht, f, hf, hEq⟩ := hSin
          have htR := (List.mem_filter.mp ht).1
          have hnotsep := (List.mem_filter.mp ht).2
          have hdisj := hR_disj term htR
          have hall : ∀ g ∈ term,
              Finset.univ.image g.embed ⊆ S ∨ Disjoint (Finset.univ.image g.embed) S := by
            intro g hg
            by_cases hV : Finset.univ.image g.embed = Finset.univ.image f.embed
            · left; rw [hV, hEq]
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
              obtain ⟨j, hj, hfj⟩ := List.mem_iff_getElem.mp hf
              have hij : i ≠ j := by
                rintro rfl
                exact hV (congrArg (fun x : MAFactor L M n ↦ Finset.univ.image x.embed) hfj)
              right; rw [← hEq, ← hfj]
              rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
              · exact (List.pairwise_iff_getElem.mp hdisj) i j hi hj hlt
              · exact ((List.pairwise_iff_getElem.mp hdisj) j i hj hi hlt).symm
          have htrue : isSepTerm term = true := decide_eq_true hall
          rw [htrue] at hnotsep; exact Bool.noConfusion hnotsep
        have hsub : allFactorSets cross ⊆ (allFactorSets R).erase S :=
          Finset.subset_erase.mpr ⟨allFactorSets_filter_subset R _, hnotS⟩
        have hlt := Finset.card_lt_card (Finset.erase_ssubset hS_all)
        have hle := Finset.card_le_card hsub
        omega
      have hex_cross : ∀ term ∈ cross, ∃ f ∈ term, ¬ (Finset.univ.image f.embed ⊆ S ∨
          Disjoint (Finset.univ.image f.embed) S) := fun term ht ↦ by
        have hnot := (List.mem_filter.mp ht).2
        by_contra hnone; push Not at hnone
        have : isSepTerm term = true := decide_eq_true hnone
        rw [this] at hnot; exact Bool.noConfusion hnot
      let crossRep (term : List (MAFactor L M n)) (ht : term ∈ cross) : MAFactor L M n :=
        Classical.choose (hex_cross term ht)
      have hcrossRep_spec : ∀ term (ht : term ∈ cross),
          crossRep term ht ∈ term ∧
          (∃ i₀, (crossRep term ht).embed i₀ ∈ S) ∧
          (∃ j₀, (crossRep term ht).embed j₀ ∉ S) := fun term ht ↦ by
        have hspec := Classical.choose_spec (hex_cross term ht)
        refine ⟨hspec.1, ?_, ?_⟩
        · by_contra hno; push Not at hno
          apply hspec.2; right; rw [Finset.disjoint_left]
          intro v hv; rw [Finset.mem_image] at hv; obtain ⟨i, _, rfl⟩ := hv; exact hno i
        · by_contra hno; push Not at hno
          apply hspec.2; left
          intro v hv; rw [Finset.mem_image] at hv; obtain ⟨i, _, rfl⟩ := hv; exact hno i
      let K_alphas : ℕ := (alphas.attach.map fun ⟨α, hα⟩ ↦ Classical.choose (halphas α hα)).sum
      let K_cross : ℕ :=
        (cross.attach.map fun ⟨t, ht⟩ ↦ Classical.choose (crossRep t ht).isMA).sum
      let N : ℕ := 2 * (K_alphas + K_cross) + 1
      let sepL : List (MAFactor L M n) :=
        sep.flatten.filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S)
      let sepR : List (MAFactor L M n) :=
        sep.flatten.filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S)
      let colorL (x : Fin S.card → M) : Fin sepL.length → Bool :=
        fun i ↦ sepL[i].eval (merge x (fun _ ↦ Classical.arbitrary M))
      let colorR (y : Fin Sc.card → M) : Fin sepR.length → Bool :=
        fun i ↦ sepR[i].eval (merge (fun _ ↦ Classical.arbitrary M) y)
      have hsepL_inv : ∀ (f : MAFactor L M n), Finset.univ.image f.embed ⊆ S →
          ∀ x y₁ y₂, f.eval (merge x y₁) = f.eval (merge x y₂) := fun f hf x y₁ y₂ ↦ by
        dsimp only [MAFactor.eval]; congr 1; congr 1
        ext i; dsimp only [Function.comp_apply, merge]
        have hi : f.embed i ∈ S := hf (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [hi]
      have hsepR_inv : ∀ (f : MAFactor L M n), Disjoint (Finset.univ.image f.embed) S →
          ∀ x₁ x₂ y, f.eval (merge x₁ y) = f.eval (merge x₂ y) := fun f hf x₁ x₂ y ↦ by
        dsimp only [MAFactor.eval]; congr 1; congr 1
        ext i; dsimp only [Function.comp_apply, merge]
        have hi : f.embed i ∉ S :=
          Finset.disjoint_left.mp hf (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [hi]
      have hsep_const_R : ∀ y₁ y₂ : Fin Sc.card → M, colorR y₁ = colorR y₂ →
          ∀ x : Fin S.card → M, evalPoly sep (merge x y₁) = evalPoly sep (merge x y₂) := by
        intro y₁ y₂ hcol x
        refine evalPoly_eq_evalPoly_of_forall_evalTerm sep _ _ fun t ht ↦ ?_
        have htsep : ∀ f ∈ t,
            Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S :=
          of_decide_eq_true (List.mem_filter.mp ht).2
        suffices hgen : ∀ ts : List (MAFactor L M n),
            (∀ f ∈ ts, Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S) →
            (∀ f ∈ ts, f ∈ t) →
            evalTerm ts (merge x y₁) = evalTerm ts (merge x y₂) from
          hgen t htsep fun _ h ↦ h
        intro ts hts hsub
        induction ts with
        | nil => rfl
        | cons f fs ihf =>
          rw [evalTerm_cons, evalTerm_cons,
            ihf (fun g hg ↦ hts g (List.mem_cons_of_mem f hg))
              (fun g hg ↦ hsub g (List.mem_cons_of_mem f hg))]
          rcases hts f List.mem_cons_self with hfL | hfR
          · rw [hsepL_inv f hfL x y₁ y₂]
          · have hfmem : f ∈ sepR := List.mem_filter.mpr
              ⟨List.mem_flatten.mpr ⟨t, ht, hsub f List.mem_cons_self⟩, decide_eq_true hfR⟩
            obtain ⟨idx, hi, hidx⟩ := List.mem_iff_getElem.mp hfmem
            have hcol_i := congrFun hcol ⟨idx, hi⟩
            dsimp only [colorR] at hcol_i
            change sepR[idx].eval (merge (fun _ ↦ Classical.arbitrary M) y₁) =
              sepR[idx].eval (merge (fun _ ↦ Classical.arbitrary M) y₂) at hcol_i
            rw [hsepR_inv f hfR x (fun _ ↦ Classical.arbitrary M) y₁,
              hsepR_inv f hfR x (fun _ ↦ Classical.arbitrary M) y₂, ← hidx, hcol_i]
      have hsep_const_L : ∀ x₁ x₂ : Fin S.card → M, colorL x₁ = colorL x₂ →
          ∀ y : Fin Sc.card → M, evalPoly sep (merge x₁ y) = evalPoly sep (merge x₂ y) := by
        intro x₁ x₂ hcol y
        refine evalPoly_eq_evalPoly_of_forall_evalTerm sep _ _ fun t ht ↦ ?_
        have htsep : ∀ f ∈ t,
            Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S :=
          of_decide_eq_true (List.mem_filter.mp ht).2
        suffices hgen : ∀ ts : List (MAFactor L M n),
            (∀ f ∈ ts, Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S) →
            (∀ f ∈ ts, f ∈ t) →
            evalTerm ts (merge x₁ y) = evalTerm ts (merge x₂ y) from
          hgen t htsep fun _ h ↦ h
        intro ts hts hsub
        induction ts with
        | nil => rfl
        | cons f fs ihf =>
          rw [evalTerm_cons, evalTerm_cons,
            ihf (fun g hg ↦ hts g (List.mem_cons_of_mem f hg))
              (fun g hg ↦ hsub g (List.mem_cons_of_mem f hg))]
          rcases hts f List.mem_cons_self with hfL | hfR
          · have hfmem : f ∈ sepL := List.mem_filter.mpr
              ⟨List.mem_flatten.mpr ⟨t, ht, hsub f List.mem_cons_self⟩, decide_eq_true hfL⟩
            obtain ⟨idx, hi, hidx⟩ := List.mem_iff_getElem.mp hfmem
            have hcol_i := congrFun hcol ⟨idx, hi⟩
            dsimp only [colorL] at hcol_i
            change sepL[idx].eval (merge x₁ (fun _ ↦ Classical.arbitrary M)) =
              sepL[idx].eval (merge x₂ (fun _ ↦ Classical.arbitrary M)) at hcol_i
            rw [hsepL_inv f hfL x₁ y (fun _ ↦ Classical.arbitrary M),
              hsepL_inv f hfL x₂ y (fun _ ↦ Classical.arbitrary M), ← hidx, hcol_i]
          · rw [hsepR_inv f hfR x₁ x₂ y]
      let classL (d : Fin sepL.length → Bool) : Set (Fin S.card → M) :=
        {x | (∀ j, x j ∉ F) ∧ colorL x = d}
      let classR (c : Fin sepR.length → Bool) : Set (Fin Sc.card → M) :=
        {y | (∀ j, y j ∉ F) ∧ colorR y = c}
      have hcovL := fun d ↦ Formula.exists_pairwiseDisjoint_or_finite_cover (classL d) N
      have hcovR := fun c ↦ Formula.exists_pairwiseDisjoint_or_finite_cover (classR c) N
      let F_L : Finset M := (Finset.univ : Finset (Fin sepL.length → Bool)).biUnion fun d ↦
        chooseFiniteCover (classL d) N
      let F_R : Finset M := (Finset.univ : Finset (Fin sepR.length → Bool)).biUnion fun c ↦
        chooseFiniteCover (classR c) N
      let F' : Finset M := F ∪ F_L ∪ F_R
      have hgood_colR : ∀ y : Fin Sc.card → M, (∀ j, y j ∉ F') →
          ∃ b : Fin N → (Fin Sc.card → M),
            (∀ r, b r ∈ classR (colorR y)) ∧
            ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i₁ i₂, b r₁ i₁ ≠ b r₂ i₂ := fun y hy ↦ by
        by_contra hno
        have hhit := chooseFiniteCover_spec (classR (colorR y)) N hno
        obtain ⟨j, hj⟩ := hhit y ⟨fun i hiF ↦ hy i (Finset.mem_union_left _
          (Finset.mem_union_left _ hiF)), rfl⟩
        exact hy j
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨colorR y, Finset.mem_univ _, hj⟩))
      have hgood_colL : ∀ x : Fin S.card → M, (∀ j, x j ∉ F') →
          ∃ a : Fin N → (Fin S.card → M),
            (∀ r, a r ∈ classL (colorL x)) ∧
            ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i₁ i₂, a r₁ i₁ ≠ a r₂ i₂ := fun x hx ↦ by
        by_contra hno
        have hhit := chooseFiniteCover_spec (classL (colorL x)) N hno
        obtain ⟨j, hj⟩ := hhit x ⟨fun i hiF ↦ hx i (Finset.mem_union_left _
          (Finset.mem_union_left _ hiF)), rfl⟩
        exact hx j (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨colorL x, Finset.mem_univ _, hj⟩)))
      have hagree_sc : ∀ a : Fin n → M, (∀ i, a i ∉ F) →
          @decide (A.Realize a) (Classical.propDecidable _) =
            Bool.xor c₀ (Bool.xor (xorAlphas alphas a)
              (Bool.xor (evalPoly sep a) (evalPoly cross a))) := fun a ha ↦ by
        rw [hagree a ha, hR_split a]
      have hsliceR_ex : ∀ (y₀ : Fin Sc.card → M), (∀ j, y₀ j ∉ F') →
          ∃ φS : L[[M]].Formula (Fin S.card), Formula.IsBCQFMA M φS ∧
            ∀ x : Fin S.card → M, (∀ j, x j ∉ F) →
              (φS.Realize x ↔ evalPoly sep (merge x y₀) = true) := by
        intro y₀ hy₀
        obtain ⟨b, hbClass, hbDisj⟩ := hgood_colR y₀ hy₀
        exact qf_slice_majority_vote ih_lt A hA_qf F c₀ alphas halphas sep cross S Sc hSc_iff
          hSne hSc_ne hS_lt eS eSc crossRep hcrossRep_spec hagree_sc y₀ b
          (fun r j ↦ (hbClass r).1 j)
          (fun r x ↦ hsep_const_R (b r) y₀ (hbClass r).2 x) hbDisj
      have hsliceL_ex : ∀ (x₀ : Fin S.card → M), (∀ j, x₀ j ∉ F') →
          ∃ φSc : L[[M]].Formula (Fin Sc.card), Formula.IsBCQFMA M φSc ∧
            ∀ y : Fin Sc.card → M, (∀ j, y j ∉ F) →
              (φSc.Realize y ↔ evalPoly sep (merge x₀ y) = true) := by
        intro x₀ hx₀
        obtain ⟨aT, haClass, haDisj⟩ := hgood_colL x₀ hx₀
        let crossRep' (t : List (MAFactor L M n)) (ht : t ∈ cross) : MAFactor L M n :=
          crossRep t ht
        have hcrossRep' : ∀ t (ht : t ∈ cross), crossRep' t ht ∈ t ∧
            (∃ i₀, (crossRep' t ht).embed i₀ ∈ Sc) ∧
            (∃ j₀, (crossRep' t ht).embed j₀ ∉ Sc) := fun t ht ↦ by
          have hsp := hcrossRep_spec t ht
          refine ⟨hsp.1, ?_, ?_⟩
          · obtain ⟨j₀, hj₀⟩ := hsp.2.2; exact ⟨j₀, (hSc_iff _).mpr hj₀⟩
          · obtain ⟨i₀, hi₀⟩ := hsp.2.1; exact ⟨i₀, fun h ↦ (hSc_iff _).mp h hi₀⟩
        have hswap_eq : ∀ (y : Fin Sc.card → M) (x : Fin S.card → M),
            (fun i ↦ if hi : i ∈ Sc then y (eSc ⟨i, hi⟩) else x (eS ⟨i, (hS_iff i).mpr hi⟩)) =
              merge x y := fun y x ↦ by
          ext i; dsimp only [merge]
          by_cases hi : i ∈ S
          · have hiSc : i ∉ Sc := fun h ↦ (hSc_iff i).mp h hi
            simp [hi, hiSc]
          · have hiSc : i ∈ Sc := (hSc_iff i).mpr hi
            simp [hi, hiSc]
        have hres := qf_slice_majority_vote ih_lt A hA_qf F c₀ alphas halphas sep cross Sc S hS_iff
          hSc_ne hSne hSc_lt eSc eS crossRep' hcrossRep' hagree_sc x₀ aT
          (fun r j ↦ (haClass r).1 j)
          (fun r y ↦ by rw [hswap_eq, hswap_eq]; exact hsep_const_L (aT r) x₀ (haClass r).2 y)
          haDisj
        obtain ⟨φSc, hφSc_bc, hφSc_eq⟩ := hres
        refine ⟨φSc, hφSc_bc, fun y hy ↦ ?_⟩
        have h1 := hφSc_eq y hy
        rwa [hswap_eq] at h1
      let X' := {x : Fin S.card → M // ∀ j, x j ∉ F'}
      let Y' := {y : Fin Sc.card → M // ∀ j, y j ∉ F'}
      obtain ⟨cFree, hcFree⟩ := (Set.infinite_univ.sdiff F'.finite_toSet).nonempty
      have : Nonempty X' := ⟨⟨fun _ ↦ cFree, fun _ ↦ hcFree.2⟩⟩
      have : Nonempty Y' := ⟨⟨fun _ ↦ cFree, fun _ ↦ hcFree.2⟩⟩
      let S_sep (x : X') (y : Y') : Bool := evalPoly sep (merge x.val y.val)
      let γ_sep (i : Fin sep.length) (x : X') : Bool :=
        evalTerm (sep[i].filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
          (merge x.val (fun _ ↦ Classical.arbitrary M))
      let β_sep (i : Fin sep.length) (y : Y') : Bool :=
        evalTerm (sep[i].filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
          (merge (fun _ ↦ Classical.arbitrary M) y.val)
      have hS_sep_eq : ∀ x y, S_sep x y = Bool.xor false (Bool.xor false
          (xorFin fun i ↦ γ_sep i x && β_sep i y)) := fun x y ↦ by
        simp only [Bool.false_xor]
        have hterm_split : ∀ t ∈ sep, evalTerm t (merge x.val y.val) =
            (evalTerm (t.filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
              (merge x.val (fun _ ↦ Classical.arbitrary M)) &&
             evalTerm (t.filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
              (merge (fun _ ↦ Classical.arbitrary M) y.val)) := fun t ht ↦ by
          have htsep : ∀ f ∈ t,
              Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S :=
            of_decide_eq_true (List.mem_filter.mp ht).2
          suffices hgen : ∀ ts : List (MAFactor L M n),
              (∀ f ∈ ts, Finset.univ.image f.embed ⊆ S ∨ Disjoint (Finset.univ.image f.embed) S) →
              evalTerm ts (merge x.val y.val) =
                (evalTerm (ts.filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
                  (merge x.val (fun _ ↦ Classical.arbitrary M)) &&
                 evalTerm (ts.filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
                  (merge (fun _ ↦ Classical.arbitrary M) y.val)) from hgen t htsep
          intro ts hts; induction ts with
          | nil => rfl
          | cons f fs ih =>
            rw [evalTerm_cons, List.filter_cons, List.filter_cons]
            have hfs := ih (fun g hg ↦ hts g (List.mem_cons_of_mem f hg))
            rcases hts f List.mem_cons_self with hfL | hfR
            · have hfnotR : decide (Disjoint (Finset.univ.image f.embed) S) = false := by
                rw [decide_eq_false_iff_not]; intro hdisj
                have h0 : (⟨0, f.posArity⟩ : Fin f.arity) ∈ Finset.univ := Finset.mem_univ _
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_image_of_mem _ h0) (hfL (Finset.mem_image_of_mem _ h0))
              simp only [decide_eq_true hfL, ↓reduceIte, hfnotR, Bool.false_eq_true, evalTerm_cons]
              rw [hsepL_inv f hfL x.val y.val (fun _ ↦ Classical.arbitrary M), hfs]
              cases f.eval (merge x.val (fun _ ↦ Classical.arbitrary M)) <;>
                cases evalTerm (fs.filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
                  (merge x.val (fun _ ↦ Classical.arbitrary M)) <;>
                cases evalTerm (fs.filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
                  (merge (fun _ ↦ Classical.arbitrary M) y.val) <;> rfl
            · have hfnotL : decide (Finset.univ.image f.embed ⊆ S) = false := by
                rw [decide_eq_false_iff_not]; intro hsub
                have h0 : (⟨0, f.posArity⟩ : Fin f.arity) ∈ Finset.univ := Finset.mem_univ _
                exact Finset.disjoint_left.mp hfR
                  (Finset.mem_image_of_mem _ h0) (hsub (Finset.mem_image_of_mem _ h0))
              simp only [hfnotL, Bool.false_eq_true, ↓reduceIte, decide_eq_true hfR, evalTerm_cons]
              rw [hsepR_inv f hfR x.val (fun _ ↦ Classical.arbitrary M) y.val, hfs]
              cases f.eval (merge (fun _ ↦ Classical.arbitrary M) y.val) <;>
                cases evalTerm (fs.filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
                  (merge x.val (fun _ ↦ Classical.arbitrary M)) <;>
                cases evalTerm (fs.filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
                  (merge (fun _ ↦ Classical.arbitrary M) y.val) <;> rfl
        clear hagree hcross_card
        suffices hgen : ∀ (l : List (List (MAFactor L M n)))
            (hl : ∀ t ∈ l, t ∈ sep),
            evalPoly l (merge x.val y.val) = xorFin fun i : Fin l.length ↦
              evalTerm (l[i].filter fun f ↦ decide (Finset.univ.image f.embed ⊆ S))
                (merge x.val (fun _ ↦ Classical.arbitrary M)) &&
              evalTerm (l[i].filter fun f ↦ decide (Disjoint (Finset.univ.image f.embed) S))
                (merge (fun _ ↦ Classical.arbitrary M) y.val) by
          exact hgen sep fun _ h ↦ h
        intro l hl; induction l with
        | nil => rfl
        | cons t ts ih =>
          rw [evalPoly_cons, xorFin_succ, hterm_split t (hl t List.mem_cons_self),
            ih (fun u hu ↦ hl u (List.mem_cons_of_mem t hu))]; rfl
      obtain ⟨expr, hexpr⟩ :=
        exists_boolBilinearExpr_of_rank sep.length S_sep (fun _ ↦ false) (fun _ ↦ false)
          γ_sep β_sep hS_sep_eq
      let fR : Y' → L[[M]].Formula (Fin n) :=
        fun y₀ ↦ (Classical.choose (hsliceR_ex y₀.val y₀.property)).relabel ⇑ιS
      let fL : X' → L[[M]].Formula (Fin n) :=
        fun x₀ ↦ (Classical.choose (hsliceL_ex x₀.val x₀.property)).relabel ⇑ιSc
      let Q_S := compileBilinearExpr fR fL expr
      have hQ_bc : Formula.IsBCQFMA M Q_S :=
        compileBilinearExpr_isBCQFMA fR fL
          (fun y₀ ↦ (Classical.choose_spec (hsliceR_ex y₀.val y₀.property)).1.relabel ⇑ιS)
          (fun x₀ ↦ (Classical.choose_spec (hsliceL_ex x₀.val x₀.property)).1.relabel ⇑ιSc) expr
      have hQ_eval : ∀ (x : X') (y : Y'),
          @decide (Q_S.Realize (merge x.val y.val)) (Classical.propDecidable _) =
            expr.eval S_sep x y := by
        intro x y
        refine compileBilinearExpr_eval S_sep (merge := fun x y ↦ merge x.val y.val)
          (fR := fR) (fL := fL) (fun y₀ x y ↦ ?_) (fun x₀ x y ↦ ?_) expr x y
        · rw [Formula.realize_relabel]
          have hcomp : merge x.val y.val ∘ ⇑ιS = x.val := by
            ext j; dsimp only [Function.comp_apply, ιS, merge]
            split_ifs with hj
            · exact congrArg x.val (eS.apply_symm_apply j)
            · exact absurd (eS.symm j).property hj
          rw [hcomp]
          have hxF : ∀ j, x.val j ∉ F := fun j hi ↦ x.property j (Finset.mem_union_left _
            (Finset.mem_union_left _ hi))
          have hiff := (Classical.choose_spec (hsliceR_ex y₀.val y₀.property)).2 x.val hxF
          by_cases h1 : (Classical.choose (hsliceR_ex y₀.val y₀.property)).Realize x.val
          · simp [h1, hiff.mp h1, S_sep]
          · have h2 : S_sep x y₀ = false := by
              cases hb : S_sep x y₀
              · rfl
              · exact absurd (hiff.mpr hb) h1
            simp [h1, h2]
        · rw [Formula.realize_relabel]
          have hcomp : merge x.val y.val ∘ ⇑ιSc = y.val := by
            ext j; dsimp only [Function.comp_apply, ιSc, merge]
            have hj : (eSc.symm j).val ∉ S := (hSc_iff _).mp (eSc.symm j).property
            split_ifs with hmem
            · exact absurd hmem hj
            · change y.val (eSc (eSc.symm j)) = y.val j; simp
          rw [hcomp]
          have hyF : ∀ j, y.val j ∉ F := fun j hi ↦ y.property j (Finset.mem_union_left _
            (Finset.mem_union_left _ hi))
          have hiff := (Classical.choose_spec (hsliceL_ex x₀.val x₀.property)).2 y.val hyF
          by_cases h1 : (Classical.choose (hsliceL_ex x₀.val x₀.property)).Realize y.val
          · simp [h1, hiff.mp h1, S_sep]
          · have h2 : S_sep x₀ y = false := by
              cases hb : S_sep x₀ y
              · rfl
              · exact absurd (hiff.mpr hb) h1
            simp [h1, h2]
      have hQ_agree : ∀ a : Fin n → M, (∀ i, a i ∉ F') →
          @decide (Q_S.Realize a) (Classical.propDecidable _) = evalPoly sep a := fun a ha ↦ by
        let x : X' := ⟨resL a, fun j ↦ ha _⟩
        let y : Y' := ⟨resR a, fun j ↦ ha _⟩
        have hEq : merge x.val y.val = a := hmerge_res a
        rw [← hEq]
        exact (hQ_eval x y).trans (hexpr x y)
      let A' : L[[M]].Formula (Fin n) := ∼(A.iff Q_S)
      have hA'_qf : A'.IsQF := ((hA_qf.imp hQ_bc.isQF).inf (hQ_bc.isQF.imp hA_qf)).not
      have hA'_agree : ∀ a : Fin n → M, (∀ i, a i ∉ F') →
          @decide (A'.Realize a) (Classical.propDecidable _) =
            Bool.xor c₀ (Bool.xor (xorAlphas alphas a) (evalPoly cross a)) := fun a ha ↦ by
        have hmF : ∀ i, a i ∉ F := fun i hi ↦ ha i (Finset.mem_union_left _
          (Finset.mem_union_left _ hi))
        have h1 := hagree a hmF
        have h2 := hQ_agree a ha
        rw [hR_split a] at h1
        have hEqA' : @decide (A'.Realize a) (Classical.propDecidable _) =
            Bool.xor (@decide (A.Realize a) (Classical.propDecidable _))
              (@decide (Q_S.Realize a) (Classical.propDecidable _)) := by
          dsimp only [A']
          rw [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_iff]
          by_cases ha1 : BoundedFormula.Realize A a default <;>
            by_cases hq1 : BoundedFormula.Realize Q_S a default <;> simp [ha1, hq1, Formula.Realize]
        rw [hEqA', h1, h2]
        cases c₀ <;> cases xorAlphas alphas a <;> cases evalPoly sep a <;>
          cases evalPoly cross a <;> rfl
      have hcross_lt : ∀ term ∈ cross, ∀ f ∈ term, (Finset.univ.image f.embed).card < n :=
        fun term ht ↦ hR_lt term (List.mem_filter.mp ht).1
      have hcross_disj : ∀ term ∈ cross, term.Pairwise fun f₁ f₂ ↦
          Disjoint (Finset.univ.image f₁.embed) (Finset.univ.image f₂.embed) :=
        fun term ht ↦ hR_disj term (List.mem_filter.mp ht).1
      obtain ⟨ψ', hψ'_eq, hψ'_bc⟩ :=
        ih_k A' hA'_qf F' c₀ alphas halphas cross hcross_lt hcross_disj hcross_card hA'_agree
      refine ⟨∼(ψ'.iff Q_S), fun a ↦ ?_, (hψ'_bc.iff hQ_bc).not⟩
      have h1 := hψ'_eq a
      dsimp only [A'] at h1
      simp only [Formula.Realize] at h1 ⊢
      rw [BoundedFormula.realize_not, BoundedFormula.realize_iff] at h1 ⊢
      exact iff_not_iff_of_not_iff_iff h1

/-- **Quantifier-free reduction for mutually algebraic structures**: in any mutually algebraic
`L`-structure `M`, every quantifier-free `L[[M]]`-formula `φ` is equivalent in `M` to a Boolean
combination of quantifier-free mutually algebraic `L[[M]]`-formulas. -/
theorem Structure.exists_isBCQFMA_of_isQF (hMA : Structure.IsMutuallyAlgebraic L M) :
    ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)), φ.IsQF →
      ∃ ψ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧ Formula.IsBCQFMA M ψ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_lt =>
    intro φ hφ_qf
    by_cases hfin : Finite M
    · exact Formula.exists_isBCQFMA_of_finite φ
    · have : Infinite M := not_finite_iff_infinite.mp hfin
      obtain ⟨ψ_bc, hψ_bc_eq, hψ_bc⟩ := hMA n φ
      obtain ⟨c₀, p, hp⟩ := zhegalkin_of_isBC hψ_bc
      have hdecomp_list : ∃ (c' : Bool) (alphas : List (L[[M]].Formula (Fin n)))
          (R : List (List (MAFactor L M n))),
          (∀ α ∈ alphas, Formula.IsMutuallyAlgebraic M α) ∧
          (∀ term ∈ R, ∀ f ∈ term, (Finset.univ.image f.embed).card < n) ∧
          (∀ term ∈ R, term.Pairwise fun f₁ f₂ ↦ Disjoint (Finset.univ.image f₁.embed)
            (Finset.univ.image f₂.embed)) ∧
          ∀ a : Fin n → M, evalPoly p a =
            Bool.xor c' (Bool.xor (xorAlphas alphas a) (evalPoly R a)) := by
        clear hψ_bc_eq hψ_bc hp
        induction p with
        | nil => exact ⟨false, [], [], fun _ h ↦ absurd h List.not_mem_nil,
            fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
            fun _ ↦ rfl⟩
        | cons t rest ih =>
          obtain ⟨c', alphas, R, halphas, hlt, hdisj, hEq⟩ := ih
          rcases decomposeTerm t with ⟨α, hα, htα⟩ | ⟨clean, hcl_lt, hcl_disj, htclean⟩
          · refine ⟨c', α :: alphas, R, fun β hβ ↦ ?_, hlt, hdisj, fun a ↦ ?_⟩
            · rcases List.mem_cons.mp hβ with rfl | hrest
              · exact hα
              · exact halphas β hrest
            · rw [evalPoly_cons, htα a, hEq a]
              change Bool.xor (@decide (α.Realize a) (Classical.propDecidable _)) _ =
                Bool.xor c' (Bool.xor (Bool.xor (@decide (α.Realize a) (Classical.propDecidable _))
                  (xorAlphas alphas a)) (evalPoly R a))
              cases @decide (α.Realize a) (Classical.propDecidable _) <;> cases c' <;>
                cases xorAlphas alphas a <;> cases evalPoly R a <;> rfl
          · refine ⟨c', alphas, clean :: R, halphas, fun u hu ↦ ?_, fun u hu ↦ ?_, fun a ↦ ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hrest
              · exact hcl_lt
              · exact hlt u hrest
            · rcases List.mem_cons.mp hu with rfl | hrest
              · exact hcl_disj
              · exact hdisj u hrest
            · rw [evalPoly_cons, htclean a, hEq a, evalPoly_cons]
              cases evalTerm clean a <;> cases c' <;> cases xorAlphas alphas a <;>
                cases evalPoly R a <;> rfl
      obtain ⟨c', alphas, R, halphas, hR_lt, hR_disj, hp_dec⟩ := hdecomp_list
      refine qf_step_reduction ih_lt (allFactorSets R).card φ hφ_qf ∅ (Bool.xor c₀ c')
        alphas halphas R hR_lt hR_disj le_rfl (fun a _ ↦ ?_)
      have h1 : @decide (φ.Realize a) (Classical.propDecidable _) =
          @decide (ψ_bc.Realize a) (Classical.propDecidable _) := by
        by_cases ha : φ.Realize a
        · simp [ha, (hψ_bc_eq a).mp ha]
        · simp [ha, mt (hψ_bc_eq a).mpr ha]
      rw [h1, hp a, hp_dec a]
      cases c₀ <;> cases c' <;> cases xorAlphas alphas a <;> cases evalPoly R a <;> rfl

end QFReductionMain

end PaperLib.FirstOrder.Language
