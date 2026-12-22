module

public import PaperLib.Combinatorics.SimpleGraph.PrecisePathColoring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.ChainOfFn

/-!
# Run-Compression Decomposition and Lettington–Schmidt Path Profile Formula

This module establishes the run-compression decomposition of unrestricted finite words and proves
the Lettington–Schmidt alternating multinomial formula (Lettington and Schmidt, *Integers* **20**
(2020), #A61) for `SimpleGraph.pathProfileColoringCount` under standard Lean axioms:

1. **Multinomial enumeration of words with prescribed profile**:
   `SimpleGraph.card_words_with_profile_eq_multinomial` identifies the number of unrestricted words
   `w : Fin n → Fin m` of letter-multiplicity profile `r` (`∑ j, r j = n`) with
   `Nat.multinomial Finset.univ r`.
2. **Run-compression multinomial identity**:
   bijective run-length compression into proper path colorings paired with coordinatewise positive
   integer compositions proves
   `SimpleGraph.multinomial_eq_sum_pathProfileColoringCount_mul_prod_choose`.
3. **Lettington–Schmidt alternating multinomial formula and concrete benchmarks**:
   multivariate binomial inversion proves
   `SimpleGraph.cast_pathProfileColoringCount_eq_alternating_sum`, verified on concrete
   `pathGraph 4` profiles `![2, 2]` and `![2, 1, 1]`.

## Main declarations

- `SimpleGraph.card_words_with_profile_eq_multinomial`
- `SimpleGraph.multinomial_eq_sum_pathProfileColoringCount_mul_prod_choose`
- `SimpleGraph.cast_pathProfileColoringCount_eq_alternating_sum`
- `SimpleGraph.pathProfileColoringCount_pair_two_two`
- `SimpleGraph.pathProfileColoringCount_triple_two_one_one`

## References

* Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt, *On c-polynomial factorisations*,
  arXiv:2609.38567 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

section LettingtonSchmidt

private lemma card_words_split_zero {n m : ℕ} (r : Fin (m + 1) → ℕ) :
    #{w : Fin n → Fin (m + 1) | ∀ j, #{i : Fin n | w i = j} = r j} =
      n.choose (r 0) *
        #{g : Fin (n - r 0) → Fin m | ∀ j, #{i : Fin (n - r 0) | g i = j} = r j.succ} := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (r 0)
  let G : Finset (Fin (n - r 0) → Fin m) :=
    Finset.univ.filter fun g : Fin (n - r 0) → Fin m ↦
      ∀ j, #{i : Fin (n - r 0) | g i = j} = r j.succ
  have hPG : #(P ×ˢ G) = n.choose (r 0) * #G := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hPG]
  refine Finset.card_bij
    (fun w hw ↦
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ w i = 0)
      have hS : #S = r 0 := (Finset.mem_filter.1 hw).2 0
      have hSc : #Sᶜ = n - r 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
      let emb := Sᶜ.orderIsoOfFin hSc
      (S, fun k ↦ (w (emb k).val).pred (by simpa [S] using (emb k).property)))
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) (fun sg hsg ↦ ?_)
  · have hw' := (Finset.mem_filter.1 hw).2
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ w i = 0)
    have hS : #S = r 0 := hw' 0
    have hSc : #Sᶜ = n - r 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    let emb := Sᶜ.orderIsoOfFin hSc
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_⟩⟩
    rw [← hw' j.succ]
    refine Finset.card_bij (fun k _ ↦ (emb k).val) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ emb.injective (Subtype.ext h)) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hne : w (emb k).val ≠ 0 := by simpa [S] using (emb k).property
      rw [← Fin.succ_pred (w (emb k).val) hne, hk]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hiSc : i ∈ Sᶜ := by simp [S, hi]
      refine ⟨emb.symm ⟨i, hiSc⟩, ?_, congrArg Subtype.val (emb.apply_symm_apply ⟨i, hiSc⟩)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have happ : (emb (emb.symm ⟨i, hiSc⟩)).val = i :=
        congrArg Subtype.val (emb.apply_symm_apply ⟨i, hiSc⟩)
      exact Fin.succ_injective _ (by rw [Fin.succ_pred]; exact happ.symm ▸ hi)
  · have hS12 : Finset.univ.filter (fun i : Fin n ↦ w₁ i = 0) =
        Finset.univ.filter (fun i : Fin n ↦ w₂ i = 0) := (Prod.mk.inj hEq).1
    funext i
    by_cases hi1 : w₁ i = 0
    · have hi2 : i ∈ Finset.univ.filter (fun x : Fin n ↦ w₂ x = 0) := by
        rw [← hS12]; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi1⟩
      rw [hi1, (Finset.mem_filter.1 hi2).2]
    · let S₁ : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ w₁ x = 0)
      let S₂ : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ w₂ x = 0)
      have hSc₁ : #S₁ᶜ = n - r 0 := by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.1 hw₁).2 0]
      have hSc₂ : #S₂ᶜ = n - r 0 := by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.1 hw₂).2 0]
      let k : Fin (n - r 0) :=
        (S₁ᶜ.orderIsoOfFin hSc₁).symm ⟨i, Finset.mem_compl.2 (by simp [S₁, hi1])⟩
      have hg := congrFun (Prod.mk.inj hEq).2 k
      have hk1 : ((S₁ᶜ.orderIsoOfFin hSc₁) k).val = i := by simp [k]
      have hk2 : ((S₂ᶜ.orderIsoOfFin hSc₂) k).val = i := by
        have hcoe : ∀ (A B : Finset (Fin n)) (hAB : A = B) (hAc : #Aᶜ = n - r 0)
            (hBc : #Bᶜ = n - r 0), ((Aᶜ.orderIsoOfFin hAc) k).val =
                ((Bᶜ.orderIsoOfFin hBc) k).val := by
          rintro A _ rfl _ _; rfl
        exact (hcoe S₂ S₁ hS12.symm hSc₂ hSc₁).trans hk1
      have hg' : w₁ ((S₁ᶜ.orderIsoOfFin hSc₁) k).val = w₂ ((S₂ᶜ.orderIsoOfFin hSc₂) k).val := by
        simpa only [Fin.succ_pred] using congrArg Fin.succ hg
      rwa [hk1, hk2] at hg'
  · rcases sg with ⟨S, g⟩
    obtain ⟨hSP, hgG⟩ := Finset.mem_product.1 hsg
    have hS : #S = r 0 := (Finset.mem_powersetCard.1 hSP).2
    have hg := (Finset.mem_filter.1 hgG).2
    have hSc : #Sᶜ = n - r 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    let emb := Sᶜ.orderIsoOfFin hSc
    let w : Fin n → Fin (m + 1) := fun i ↦
      if hi : i ∈ S then 0 else (g (emb.symm ⟨i, Finset.mem_compl.2 hi⟩)).succ
    have hwS : Finset.univ.filter (fun i : Fin n ↦ w i = 0) = S := by
      ext i; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S <;> simp [hi, Fin.succ_ne_zero]
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hwS, hS]
      · rw [← hg j']
        refine Finset.card_bij (fun i hi ↦ emb.symm ⟨i, Finset.mem_compl.2 ?_⟩)
          (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
          intro hmem; simp only [hmem, ↓reduceDIte] at hi
          exact Fin.succ_ne_zero j' hi.symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi ⊢
          by_cases hmem : i ∈ S
          · exfalso; simp only [hmem, ↓reduceDIte] at hi
            exact Fin.succ_ne_zero j' hi.symm
          · simp only [hmem, ↓reduceDIte, Fin.succ_inj] at hi; exact hi
        · simpa using congrArg (fun x ↦ (emb x).val) h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hnot : (emb k).val ∉ S := Finset.mem_compl.1 (emb k).property
          exact ⟨(emb k).val, by simp [w, hnot, hk], by simp⟩
    · refine Prod.ext hwS (funext fun k ↦ ?_)
      have hcoe : ∀ (T : Finset (Fin n)) (hT : T = S) (hTc : #Tᶜ = n - r 0),
          ((Tᶜ.orderIsoOfFin hTc) k).val = (emb k).val := by rintro T rfl _; rfl
      have hnot : (emb k).val ∉ S := Finset.mem_compl.1 (emb k).property
      dsimp only; simp [hcoe _ hwS _, w, hnot]

/-- The number of unrestricted words `w : Fin n → Fin m` with exact letter-multiplicity profile
`r` summing to `n` equals `Nat.multinomial Finset.univ r`. -/
theorem card_words_with_profile_eq_multinomial {n m : ℕ} {r : Fin m → ℕ}
    (hr : ∑ j : Fin m, r j = n) :
    Fintype.card {w : Fin n → Fin m // ∀ j : Fin m, #{i : Fin n | w i = j} = r j} =
      Nat.multinomial Finset.univ r := by
  rw [Fintype.card_subtype]
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hr.symm
    subst hn
    have huniv : ({w : Fin 0 → Fin 0 | ∀ j : Fin 0, #{i : Fin 0 | w i = j} = r j} : Finset _) =
        Finset.univ := by ext w; simp
    have : Unique (Fin 0 → Fin 0) := ⟨⟨Fin.elim0⟩, fun f ↦ funext fun x ↦ Fin.elim0 x⟩
    rw [huniv, Finset.card_univ, Fintype.card_unique]; simp
  | succ m ih =>
    have hr' : r 0 + ∑ j : Fin m, r j.succ = n := by simpa [Fin.sum_univ_succ] using hr
    have hsub : ∑ j : Fin m, r j.succ = n - r 0 := by omega
    rw [card_words_split_zero r, ih hsub]
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert (0 : Fin (m + 1)) (Finset.univ.map (Fin.succEmb m)) := by
      ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
    have h0 : (0 : Fin (m + 1)) ∉ Finset.univ.map (Fin.succEmb m) := by simp
    have hmapSum : ∑ x ∈ Finset.univ.map (Fin.succEmb m), r x = ∑ j : Fin m, r j.succ := by
      rw [Finset.sum_map]; rfl
    have hmapMult : Nat.multinomial (Finset.univ.map (Fin.succEmb m)) r =
        Nat.multinomial Finset.univ (fun j : Fin m ↦ r j.succ) := by
      simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map]; rfl
    rw [huniv, Nat.multinomial_insert h0 r, hmapSum, hr', hmapMult]

/-- Run-length encoding of a list over a decidable alphabet: groups maximal contiguous runs of
equal elements into `(letter, multiplicity)` pairs with positive multiplicities. -/
private def runEncode {α : Type*} [DecidableEq α] : List α → List (α × ℕ)
  | [] => []
  | a :: l =>
    match runEncode l with
    | [] => [(a, 1)]
    | (b, k) :: t => if a = b then (b, k + 1) :: t else (a, 1) :: (b, k) :: t

/-- Inflating a run-encoded list `List (α × ℕ)` back into a word by replicating each letter. -/
private def runDecode {α : Type*} : List (α × ℕ) → List α
  | [] => []
  | (a, k) :: t => List.replicate k a ++ runDecode t

private lemma runEncode_pos {α : Type*} [DecidableEq α] (l : List α) :
    ∀ p ∈ runEncode l, 1 ≤ p.2 := by
  induction l with
  | nil => simp [runEncode]
  | cons a l ih =>
    simp only [runEncode]
    rcases h : runEncode l with _ | ⟨⟨b, k⟩, t⟩
    · simp
    · rw [h] at ih
      by_cases hab : a = b <;> simp only [hab, ↓reduceIte, List.mem_cons]
      · rintro p (rfl | hp)
        · omega
        · exact ih _ (List.mem_cons_of_mem _ hp)
      · rintro p (rfl | rfl | hp)
        · omega
        · exact ih _ List.mem_cons_self
        · exact ih _ (List.mem_cons_of_mem _ hp)

private lemma isChain_map_fst_runEncode {α : Type*} [DecidableEq α] (l : List α) :
    ((runEncode l).map Prod.fst).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [runEncode]
  | cons a l ih =>
    simp only [runEncode]
    rcases h : runEncode l with _ | ⟨⟨b, k⟩, t⟩
    · simp
    · rw [h] at ih
      by_cases hab : a = b
      · simpa [hab] using ih
      · simp only [hab, ↓reduceIte, List.map_cons, List.isChain_cons_cons]; exact ⟨hab, ih⟩

private lemma runDecode_runEncode {α : Type*} [DecidableEq α] (l : List α) :
    runDecode (runEncode l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [runEncode]
    rcases h : runEncode l with _ | ⟨⟨b, k⟩, t⟩
    · rw [h] at ih; simpa [runDecode] using ih
    · rw [h] at ih
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, runDecode, List.replicate_succ, List.cons_append]
        exact congrArg (a :: ·) ih
      · simp only [hab, ↓reduceIte, runDecode, List.replicate_one, List.singleton_append]
        exact congrArg (a :: ·) ih

private lemma runEncode_replicate_append {α : Type*} [DecidableEq α] (a : α) {k : ℕ}
    (hk : 1 ≤ k) (t : List (α × ℕ)) (hchain : ((a :: t.map Prod.fst)).IsChain (· ≠ ·))
    (ht : runEncode (runDecode t) = t) :
    runEncode (List.replicate k a ++ runDecode t) = (a, k) :: t := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.singleton_append, runEncode]
    rcases t with _ | ⟨⟨b, m⟩, t'⟩
    · simp [runDecode, runEncode]
    · simp only [ht]; simp [List.rel_of_isChain_cons_cons hchain]
  | succ k' ih =>
    rw [List.replicate_succ, List.cons_append, runEncode, ih (Nat.succ_pos k')]; simp

private lemma runEncode_runDecode {α : Type*} [DecidableEq α] (runs : List (α × ℕ))
    (hchain : (runs.map Prod.fst).IsChain (· ≠ ·)) (hpos : ∀ p ∈ runs, 1 ≤ p.2) :
    runEncode (runDecode runs) = runs := by
  induction runs with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a, k⟩
    have ht_chain : (t.map Prod.fst).IsChain (· ≠ ·) := by
      rw [List.map_cons] at hchain; exact hchain.tail
    have ht_pos : ∀ q ∈ t, 1 ≤ q.2 := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    exact runEncode_replicate_append a (hpos (a, k) List.mem_cons_self) t hchain
      (ih ht_chain ht_pos)

private lemma count_runDecode {α : Type*} [DecidableEq α] (runs : List (α × ℕ)) (a : α) :
    (runDecode runs).count a = ((runs.filter (fun p ↦ p.1 = a)).map Prod.snd).sum := by
  induction runs with
  | nil => simp [runDecode]
  | cons p t ih =>
    rcases p with ⟨b, k⟩
    simp only [runDecode, List.count_append, List.count_replicate, ih, List.filter_cons]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]

private lemma count_map_fst_eq_length_filter {α : Type*} [DecidableEq α] (runs : List (α × ℕ))
    (a : α) : (runs.map Prod.fst).count a = (runs.filter (·.1 = a)).length := by
  induction runs with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨b, k⟩
    simp only [List.map_cons, List.filter_cons]
    by_cases hba : b = a
    · subst hba; simp [ih]
    · simp [hba, ih]

private lemma length_le_sum_map_snd_of_pos {α : Type*} :
    ∀ (fl : List (α × ℕ)), (∀ p ∈ fl, 1 ≤ p.2) → fl.length ≤ (fl.map Prod.snd).sum
  | [], _ => Nat.zero_le _
  | p :: t, hall => by
    have hp := hall p List.mem_cons_self
    have ht := length_le_sum_map_snd_of_pos t fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma length_pos_iff_sum_map_snd_pos {α : Type*} :
    ∀ (fl : List (α × ℕ)), (∀ p ∈ fl, 1 ≤ p.2) →
      (1 ≤ fl.length ↔ 1 ≤ (fl.map Prod.snd).sum)
  | [], _ => by simp
  | p :: t, hall => by
    have hp := hall p List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma count_map_fst_runEncode_pos_iff {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    1 ≤ ((runEncode l).map Prod.fst).count a ↔ 1 ≤ l.count a := by
  have h1 := count_map_fst_eq_length_filter (runEncode l) a
  have h2 : l.count a = (((runEncode l).filter (·.1 = a)).map Prod.snd).sum := by
    conv_lhs => rw [← runDecode_runEncode l]
    exact count_runDecode (runEncode l) a
  rw [h1, h2]
  exact length_pos_iff_sum_map_snd_pos _ fun p hp ↦
    runEncode_pos l p (List.mem_of_mem_filter hp)

private lemma count_map_fst_runEncode_le {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    ((runEncode l).map Prod.fst).count a ≤ l.count a := by
  conv_rhs => rw [← runDecode_runEncode l]
  rw [count_runDecode, count_map_fst_eq_length_filter]
  exact length_le_sum_map_snd_of_pos _ fun p hp ↦ runEncode_pos l p (List.mem_of_mem_filter hp)

private lemma length_eq_sum_count_fin {m : ℕ} (l : List (Fin m)) :
    l.length = ∑ j : Fin m, l.count j := by
  rw [← List.ofFn_get l, List.length_ofFn]
  have h := (sum_colorMultiplicityProfile l.get).symm
  exact h.trans (Finset.sum_congr rfl fun j _ ↦
    (colorMultiplicityProfile_apply l.get j).trans (List.count_ofFn l.get j).symm)

/-- Recursively inflate a skeleton word `cs : List α` by consuming the head of `comp a` at each
occurrence of letter `a`. -/
private def inflateRuns {α : Type*} [DecidableEq α] :
    List α → (α → List ℕ) → List (α × ℕ)
  | [], _ => []
  | a :: cs, comp =>
    (a, (comp a).headD 0) :: inflateRuns cs (Function.update comp a (comp a).tail)

private lemma map_fst_inflateRuns {α : Type*} [DecidableEq α] (cs : List α) (comp : α → List ℕ) :
    (inflateRuns cs comp).map Prod.fst = cs := by
  induction cs generalizing comp with
  | nil => rfl
  | cons a cs ih => simp [inflateRuns, ih]

private lemma filter_fst_inflateRuns {α : Type*} [DecidableEq α] (cs : List α)
    (comp : α → List ℕ) (hlen : ∀ b, (comp b).length = cs.count b) (j : α) :
    ((inflateRuns cs comp).filter (·.1 = j)).map Prod.snd = comp j := by
  induction cs generalizing comp with
  | nil =>
    have h0 := hlen j; simp only [List.count_nil, List.length_eq_zero_iff] at h0
    simp [inflateRuns, h0]
  | cons a cs ih =>
    have hlen' : ∀ b, (Function.update comp a (comp a).tail b).length = cs.count b := fun b ↦ by
      by_cases hba : b = a
      · subst hba
        have ha : (comp b).length = cs.count b + 1 := by simpa using hlen b
        simp [Function.update_self, ha]
      · have hb : (comp b).length = cs.count b := by
          simpa [List.count_cons_of_ne (Ne.symm hba)] using hlen b
        simpa [Function.update_of_ne hba] using hb
    simp only [inflateRuns, List.filter_cons]
    by_cases haj : a = j
    · subst haj
      have ha_len : (comp a).length = cs.count a + 1 := by simpa using hlen a
      rcases hca : comp a with _ | ⟨k, t⟩
      · rw [hca] at ha_len; cases ha_len
      · have hih := ih (Function.update comp a t) (by simpa [hca] using hlen')
        simpa [Function.update_self, hca] using hih
    · have hdec : decide (a = j) = false := decide_eq_false haj
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      simpa [Function.update_of_ne (Ne.symm haj)] using ih _ hlen'

private lemma inflateRuns_pos {α : Type*} [DecidableEq α] (cs : List α) (comp : α → List ℕ)
    (hlen : ∀ b, (comp b).length = cs.count b) (hpos : ∀ b, ∀ k ∈ comp b, 1 ≤ k) :
    ∀ q ∈ inflateRuns cs comp, 1 ≤ q.2 := by
  induction cs generalizing comp with
  | nil => simp [inflateRuns]
  | cons a cs ih =>
    have ha_len : (comp a).length = cs.count a + 1 := by simpa using hlen a
    rcases hca : comp a with _ | ⟨k, t⟩
    · rw [hca] at ha_len; cases ha_len
    · intro q hq
      simp only [inflateRuns, hca, List.headD_cons, List.tail_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hpos a k (hca ▸ List.mem_cons_self)
      · refine ih _ (fun b ↦ ?_) (fun b m hm ↦ ?_) q hq
        · by_cases hba : b = a
          · subst hba
            have htlen : t.length + 1 = cs.count b + 1 := by simpa [hca] using ha_len
            simp only [Function.update_self]; omega
          · have hb : (comp b).length = cs.count b := by
              simpa [List.count_cons_of_ne (Ne.symm hba)] using hlen b
            simpa [Function.update_of_ne hba] using hb
        · by_cases hba : b = a
          · subst hba; simp only [Function.update_self] at hm
            exact hpos b m (hca ▸ List.mem_cons_of_mem _ hm)
          · rw [Function.update_of_ne hba] at hm; exact hpos b m hm

private lemma inflateRuns_of_runs {α : Type*} [DecidableEq α] (runs : List (α × ℕ)) :
    inflateRuns (runs.map Prod.fst) (fun j ↦ (runs.filter (·.1 = j)).map Prod.snd) = runs := by
  induction runs with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a, k⟩
    simp only [List.map_cons, inflateRuns, List.filter_cons, decide_true, ↓reduceIte,
      List.headD_cons]
    congr 1
    have hupd : Function.update (fun j ↦ ((if decide (a = j) then (a, k) :: t.filter (·.1 = j)
          else t.filter (·.1 = j)).map Prod.snd)) a (t.filter (·.1 = a) |>.map Prod.snd) =
        fun j ↦ (t.filter (·.1 = j)).map Prod.snd := by
      funext j
      by_cases hja : j = a
      · subst hja; simp [Function.update_self]
      · simp [Function.update_of_ne hja, Ne.symm hja]
    simpa only [List.map_cons, List.tail_cons, hupd] using ih

private lemma length_runDecode_inflateRuns {m : ℕ} (cs : List (Fin m)) {s r : Fin m → ℕ}
    (hcs : ∀ j, cs.count j = s j) (cp : ∀ j : Fin m, Composition (r j))
    (hcp : ∀ j, (cp j).length = s j) :
    (runDecode (inflateRuns cs (fun j ↦ (cp j).blocks))).length = ∑ j : Fin m, r j := by
  rw [length_eq_sum_count_fin]
  have hlen : ∀ j, ((cp j).blocks).length = cs.count j :=
    fun j ↦ (Composition.blocks_length _).trans ((hcp j).trans (hcs j).symm)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [count_runDecode, filter_fst_inflateRuns cs _ hlen j, (cp j).blocks_sum]

/-- **Run-compression multinomial identity**: for any strictly positive letter-multiplicity
profile `r : Fin m → ℕ`, the multinomial count of unrestricted words of profile `r` decomposes
over smaller positive profiles `s` into `pathProfileColoringCount m s` times the product of
stars-and-bars binomial factors `∏ j, (r j - 1).choose (s j - 1)`. -/
theorem multinomial_eq_sum_pathProfileColoringCount_mul_prod_choose (m : ℕ) (r : Fin m → ℕ)
    (hr : ∀ j : Fin m, 1 ≤ r j) :
    Nat.multinomial Finset.univ r =
      ∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (r j)),
        pathProfileColoringCount m s * ∏ j : Fin m, (r j - 1).choose (s j - 1) := by
  classical
  set N := ∑ j : Fin m, r j
  rw [← card_words_with_profile_eq_multinomial (r := r) rfl, Fintype.card_subtype]
  set W : Finset (Fin N → Fin m) :=
    Finset.univ.filter fun w : Fin N → Fin m ↦ ∀ j : Fin m, #{i : Fin N | w i = j} = r j
  have hmaps : ∀ w ∈ W,
      (fun j : Fin m ↦ ((runEncode (List.ofFn w)).map Prod.fst).count j) ∈
        Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (r j)) := by
    intro w hw
    have hw' := (Finset.mem_filter.1 hw).2
    refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ⟨?_, ?_⟩
    · rw [count_map_fst_runEncode_pos_iff, List.count_ofFn, hw' j]; exact hr j
    · exact (count_map_fst_runEncode_le (List.ofFn w) j).trans (by rw [List.count_ofFn, hw' j])
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ r j :=
    fun j ↦ Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hs j)
  set Cset : Finset ((pathGraph (∑ j, s j)).Coloring (Fin m)) :=
    Finset.univ.filter fun c ↦ ∀ j : Fin m, #{i : Fin (∑ j, s j) | c i = j} = s j
  let CompBox : Finset (∀ j : Fin m, Composition (r j)) :=
    Fintype.piFinset fun j : Fin m ↦
      Finset.univ.filter fun cp : Composition (r j) ↦ cp.length = s j
  have hcard_rhs :
      #(Cset ×ˢ CompBox) =
        pathProfileColoringCount m s * ∏ j : Fin m, (r j - 1).choose (s j - 1) := by
    rw [Finset.card_product, card_filter_pathProfileColoring_eq, Fintype.card_piFinset]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦
      Composition.card_filter_length_eq_choose (hr j) (hs_bounds j).1)
  rw [← hcard_rhs]; symm
  refine Finset.card_bij
    (fun p hp ↦
      have hc_prof : ∀ j, (List.ofFn p.1).count j = s j := fun j ↦ by
        rw [List.count_ofFn]; exact (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2 j
      have hcp_len : ∀ j, (p.2 j).length = s j := fun j ↦
        (Finset.mem_filter.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 j)).2
      have hlen : (runDecode (inflateRuns (List.ofFn p.1) (fun j ↦ (p.2 j).blocks))).length = N :=
        length_runDecode_inflateRuns (List.ofFn p.1) hc_prof p.2 hcp_len
      fun i : Fin N ↦
        (runDecode (inflateRuns (List.ofFn p.1) (fun j ↦ (p.2 j).blocks)))[i.val]'(by
          rw [hlen]; exact i.isLt))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨hcC, hcpB⟩ := Finset.mem_product.1 hp
    have hc_prof : ∀ j, (List.ofFn p.1).count j = s j := fun j ↦ by
      rw [List.count_ofFn]; exact (Finset.mem_filter.1 hcC).2 j
    have hcp_len : ∀ j, (p.2 j).length = s j := fun j ↦
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hcpB j)).2
    have hlen_b : ∀ j, ((p.2 j).blocks).length = (List.ofFn p.1).count j :=
      fun j ↦ (Composition.blocks_length _).trans ((hcp_len j).trans (hc_prof j).symm)
    let runs := inflateRuns (List.ofFn p.1) (fun j ↦ (p.2 j).blocks)
    have hfsts := map_fst_inflateRuns (List.ofFn p.1) (fun j ↦ (p.2 j).blocks)
    have hchain : (runs.map Prod.fst).IsChain (· ≠ ·) := by
      rw [hfsts, List.isChain_ofFn]
      exact fun _ _ ↦ p.1.valid (pathGraph_adj.2 (Or.inl rfl))
    have hpos := inflateRuns_pos (List.ofFn p.1) _ hlen_b
      (fun j _ hk ↦ Nat.succ_le_of_lt ((p.2 j).blocks_pos hk))
    have hlen_dec : (runDecode runs).length = N :=
      length_runDecode_inflateRuns (List.ofFn p.1) hc_prof p.2 hcp_len
    have hofFn_dec : List.ofFn (fun i : Fin N ↦ (runDecode runs)[i.val]'(by
          rw [hlen_dec]; exact i.isLt)) = runDecode runs :=
      List.ext_getElem (by rw [List.length_ofFn, hlen_dec]) fun _ _ _ ↦ by simp
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_⟩, ?_⟩
    · rw [← List.count_ofFn, hofFn_dec, count_runDecode,
        filter_fst_inflateRuns (List.ofFn p.1) _ hlen_b j, (p.2 j).blocks_sum]
    · funext j
      rw [hofFn_dec, runEncode_runDecode runs hchain hpos, hfsts, hc_prof j]
  · obtain ⟨hc₁, hcp₁⟩ := Finset.mem_product.1 hp₁
    obtain ⟨hc₂, hcp₂⟩ := Finset.mem_product.1 hp₂
    have hc₁_prof : ∀ j, (List.ofFn p₁.1).count j = s j := fun j ↦ by
      rw [List.count_ofFn]; exact (Finset.mem_filter.1 hc₁).2 j
    have hc₂_prof : ∀ j, (List.ofFn p₂.1).count j = s j := fun j ↦ by
      rw [List.count_ofFn]; exact (Finset.mem_filter.1 hc₂).2 j
    have hcp₁_len : ∀ j, (p₁.2 j).length = s j := fun j ↦
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hcp₁ j)).2
    have hcp₂_len : ∀ j, (p₂.2 j).length = s j := fun j ↦
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hcp₂ j)).2
    have hlen₁ : ∀ j, ((p₁.2 j).blocks).length = (List.ofFn p₁.1).count j :=
      fun j ↦ (Composition.blocks_length _).trans ((hcp₁_len j).trans (hc₁_prof j).symm)
    have hlen₂ : ∀ j, ((p₂.2 j).blocks).length = (List.ofFn p₂.1).count j :=
      fun j ↦ (Composition.blocks_length _).trans ((hcp₂_len j).trans (hc₂_prof j).symm)
    let runs₁ := inflateRuns (List.ofFn p₁.1) (fun j ↦ (p₁.2 j).blocks)
    let runs₂ := inflateRuns (List.ofFn p₂.1) (fun j ↦ (p₂.2 j).blocks)
    have hchain₁ : (runs₁.map Prod.fst).IsChain (· ≠ ·) := by
      rw [map_fst_inflateRuns, List.isChain_ofFn]
      exact fun _ _ ↦ p₁.1.valid (pathGraph_adj.2 (Or.inl rfl))
    have hchain₂ : (runs₂.map Prod.fst).IsChain (· ≠ ·) := by
      rw [map_fst_inflateRuns, List.isChain_ofFn]
      exact fun _ _ ↦ p₂.1.valid (pathGraph_adj.2 (Or.inl rfl))
    have hl₁ : (runDecode runs₁).length = N :=
      length_runDecode_inflateRuns (List.ofFn p₁.1) hc₁_prof p₁.2 hcp₁_len
    have hl₂ : (runDecode runs₂).length = N :=
      length_runDecode_inflateRuns (List.ofFn p₂.1) hc₂_prof p₂.2 hcp₂_len
    have hdec_eq : runDecode runs₁ = runDecode runs₂ :=
      List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ _ ↦
        congrFun hEq ⟨i, by rw [← hl₁]; exact hi₁⟩
    have hruns_eq : runs₁ = runs₂ := by
      rw [← runEncode_runDecode runs₁ hchain₁
          (inflateRuns_pos _ _ hlen₁ fun j _ hk ↦ Nat.succ_le_of_lt ((p₁.2 j).blocks_pos hk)),
        hdec_eq, runEncode_runDecode runs₂ hchain₂
          (inflateRuns_pos _ _ hlen₂ fun j _ hk ↦ Nat.succ_le_of_lt ((p₂.2 j).blocks_pos hk))]
    have hc_eq : p₁.1 = p₂.1 := RelHom.ext fun i ↦ by
      have hf := congrArg (List.map Prod.fst) hruns_eq
      rw [map_fst_inflateRuns, map_fst_inflateRuns, List.ofFn_inj] at hf
      exact congrFun hf i
    have hcp_eq : p₁.2 = p₂.2 := funext fun j ↦ Composition.ext <| by
      rw [← filter_fst_inflateRuns (List.ofFn p₁.1) _ hlen₁ j,
        ← filter_fst_inflateRuns (List.ofFn p₂.1) _ hlen₂ j]
      exact congrArg (fun rs ↦ (rs.filter (·.1 = j)).map Prod.snd) hruns_eq
    exact Prod.ext hc_eq hcp_eq
  · obtain ⟨hwW, hws⟩ := Finset.mem_filter.1 hw
    have hw_prof := (Finset.mem_filter.1 hwW).2
    have hws_j : ∀ j : Fin m, ((runEncode (List.ofFn w)).map Prod.fst).count j = s j :=
      congrFun hws
    let runs := runEncode (List.ofFn w)
    have hruns_len : runs.length = ∑ j : Fin m, s j := calc
      runs.length = (runs.map Prod.fst).length := (List.length_map Prod.fst).symm
      _ = ∑ j : Fin m, (runs.map Prod.fst).count j := length_eq_sum_count_fin _
      _ = ∑ j : Fin m, s j := Finset.sum_congr rfl fun j _ ↦ hws_j j
    have hchain := isChain_map_fst_runEncode (List.ofFn w)
    let c : (pathGraph (∑ j, s j)).Coloring (Fin m) :=
      Coloring.mk (fun i ↦ (runs[i.val]'(by omega)).1) fun {u v} hadj ↦ by
        rw [pathGraph_adj] at hadj
        have hch := List.isChain_iff_getElem.1 hchain
        rcases hadj with huv | hvu
        · have hu : u.val + 1 < (runs.map Prod.fst).length := by simp [hruns_len]; omega
          simpa [← huv] using hch u.val hu
        · have hv : v.val + 1 < (runs.map Prod.fst).length := by simp [hruns_len]; omega
          exact Ne.symm (by simpa [← hvu] using hch v.val hv)
    have hof_c : List.ofFn c = runs.map Prod.fst :=
      List.ext_getElem (by simp [hruns_len]) fun _ _ _ ↦ by simp [c, Coloring.mk]
    have hc_prof : ∀ j : Fin m, #{i : Fin (∑ j, s j) | c i = j} = s j := fun j ↦ by
      rw [← List.count_ofFn, hof_c, hws_j j]
    let cp : ∀ j : Fin m, Composition (r j) := fun j ↦
      { blocks := (runs.filter (·.1 = j)).map Prod.snd
        blocks_pos := by
          intro k hk
          obtain ⟨p, hp1, rfl⟩ := List.mem_map.1 hk
          exact runEncode_pos _ p (List.mem_of_mem_filter hp1)
        blocks_sum := by rw [← count_runDecode, runDecode_runEncode, List.count_ofFn, hw_prof j] }
    have hcp_len : ∀ j : Fin m, (cp j).length = s j := fun j ↦ by
      dsimp [Composition.length, cp]
      rw [List.length_map, ← count_map_fst_eq_length_filter, hws_j j]
    refine ⟨(c, cp), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_prof⟩,
      Fintype.mem_piFinset.2 fun j ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hcp_len j⟩⟩, ?_⟩
    funext i; dsimp only
    have hdec : runDecode (inflateRuns (List.ofFn c) (fun j ↦ (cp j).blocks)) = List.ofFn w := by
      rw [hof_c, inflateRuns_of_runs, runDecode_runEncode]
    have hget : ∀ (l₁ l₂ : List (Fin m)) (hl : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length)
        (hk₂ : k < l₂.length), l₁[k]'hk₁ = l₂[k]'hk₂ := by rintro l₁ _ rfl _ _ _; rfl
    exact (hget _ (List.ofFn w) hdec i.val _ (by simp)).trans (List.getElem_ofFn _)

private lemma alternating_sum_choose_orthog {a b : ℕ} (hba : b ≤ a) :
    ∑ t ∈ Finset.range (a + 1), (-1 : ℤ) ^ (a - t) * (a.choose t : ℤ) * (t.choose b : ℤ) =
      if b = a then 1 else 0 := by
  rw [(by omega : a + 1 = b + (a - b + 1)), Finset.sum_range_add]
  have hlow : ∑ t ∈ Finset.range b, (-1 : ℤ) ^ (a - t) * (a.choose t : ℤ) * (t.choose b : ℤ) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 ht), Nat.cast_zero, mul_zero]
  rw [hlow, zero_add]
  have hrew :
      ∑ u ∈ Finset.range (a - b + 1),
          (-1 : ℤ) ^ (a - (b + u)) * (a.choose (b + u) : ℤ) * ((b + u).choose b : ℤ) =
        (a.choose b : ℤ) * ∑ u ∈ Finset.range (a - b + 1),
          (1 : ℤ) ^ u * (-1 : ℤ) ^ (a - b - u) * ((a - b).choose u : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcm : a.choose (b + u) * (b + u).choose b = a.choose b * (a - b).choose u := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right b u) (n := a)
    rw [(by omega : a - (b + u) = a - b - u), mul_assoc, ← Nat.cast_mul, hcm, Nat.cast_mul,
      one_pow, one_mul]; ring
  rw [hrew, ← add_pow (1 : ℤ) (-1 : ℤ) (a - b)]
  rcases eq_or_ne b a with rfl | hne
  · simp
  · simp [hne, zero_pow (by omega : a - b ≠ 0)]

/-- **Lettington–Schmidt alternating multinomial formula** (Lettington and Schmidt, *Integers*
**20** (2020), #A61): for every positive color-multiplicity profile `ν : Fin m → ℕ` (`1 ≤ ν j`),
the integer cast of `pathProfileColoringCount m ν` equals the alternating sum over
`k ∈ ∏ j, {0, ..., ν j - 1}` of `(-1)^(∑ k_j) * multinomial(ν - k) * ∏ j, choose(ν_j - 1, k_j)`. -/
theorem cast_pathProfileColoringCount_eq_alternating_sum {m : ℕ} {ν : Fin m → ℕ}
    (hν : ∀ j : Fin m, 1 ≤ ν j) :
    (pathProfileColoringCount m ν : ℤ) =
      ∑ k ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (ν j)),
        (-1 : ℤ) ^ (∑ j, k j) * (Nat.multinomial Finset.univ (fun j ↦ ν j - k j) : ℤ) *
          ∏ j : Fin m, ((ν j - 1).choose (k j) : ℤ) := by
  classical
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset (fun j : Fin m ↦ Finset.range (ν j))
  have hflip :
      ∑ k ∈ Box, (-1 : ℤ) ^ (∑ j, k j) *
          (Nat.multinomial Finset.univ (fun j ↦ ν j - k j) : ℤ) *
          ∏ j : Fin m, ((ν j - 1).choose (k j) : ℤ) =
        ∑ r' ∈ Box, (-1 : ℤ) ^ (∑ j, (ν j - 1 - r' j)) *
          (Nat.multinomial Finset.univ (fun j ↦ r' j + 1) : ℤ) *
          ∏ j : Fin m, ((ν j - 1).choose (r' j) : ℤ) := by
    refine Finset.sum_bij (fun k _ j ↦ ν j - 1 - k j) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun r' hr' ↦ ⟨fun j ↦ ν j - 1 - r' j, ?_, ?_⟩)
      (fun k hk ↦ ?_)
    · refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 ?_
      have hkj := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j)
      have := hν j; omega
    · funext j
      have hk₁j := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk₁ j)
      have hk₂j := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk₂ j)
      have hj := congrFun h j; omega
    · refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 ?_
      have := hν j; omega
    · funext j
      have hr'j := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr' j); dsimp only; omega
    · have hsub1 : (∑ j : Fin m, (ν j - 1 - (ν j - 1 - k j))) = ∑ j : Fin m, k j :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hkj := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j); omega
      have hsub2 : (fun j : Fin m ↦ ν j - 1 - k j + 1) = fun j : Fin m ↦ ν j - k j := by
        funext j; have hkj := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j); omega
      have hprod : (∏ j : Fin m, ((ν j - 1).choose (k j) : ℤ)) =
          ∏ j : Fin m, ((ν j - 1).choose (ν j - 1 - k j) : ℤ) :=
        Finset.prod_congr rfl fun j _ ↦ by
          have hkj := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j)
          rw [Nat.choose_symm (by omega : k j ≤ ν j - 1)]
      rw [hsub1, hsub2, hprod]
  rw [hflip]
  have hexpand : ∀ r' ∈ Box,
      (Nat.multinomial Finset.univ (fun j ↦ r' j + 1) : ℤ) =
        ∑ s' ∈ Box, (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
          ∏ j : Fin m, ((r' j).choose (s' j) : ℤ) := by
    intro r' hr'
    have hmc := congrArg (Nat.cast (R := ℤ))
      (multinomial_eq_sum_pathProfileColoringCount_mul_prod_choose m (fun j ↦ r' j + 1)
        (fun _ ↦ Nat.le_add_left 1 _))
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, Nat.add_sub_cancel] at hmc
    rw [hmc]
    let SubBox := Fintype.piFinset (fun j : Fin m ↦ Finset.range (r' j + 1))
    have hshift :
        ∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (r' j + 1)),
            (pathProfileColoringCount m s : ℤ) * ∏ j : Fin m, ((r' j).choose (s j - 1) : ℤ) =
          ∑ s' ∈ SubBox,
            (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
              ∏ j : Fin m, ((r' j).choose (s' j) : ℤ) := by
      refine Finset.sum_bij (fun s _ j ↦ s j - 1)
        (fun s hs ↦ Fintype.mem_piFinset.2 fun j ↦ by
          have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hs j)
          exact Finset.mem_range.2 (by omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ funext fun j ↦ by
          have h₁ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hs₁ j)
          have h₂ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hs₂ j)
          have hj := congrFun h j; omega)
        (fun s' hs' ↦ ⟨fun j ↦ s' j + 1, Fintype.mem_piFinset.2 fun j ↦ by
          have h := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs' j)
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩, funext fun _ ↦ Nat.add_sub_cancel _ 1⟩)
        (fun s hs ↦ by
          have hs_eq : (fun j ↦ s j - 1 + 1) = s := funext fun j ↦ by
            have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hs j); omega
          rw [hs_eq])
    rw [hshift]
    refine Finset.sum_subset (Fintype.piFinset_subset _ _ fun j ↦ Finset.range_mono ?_) ?_
    · have hr'j := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr' j); omega
    · intro s' _ hnot
      simp only [SubBox, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have h0 : (∏ j : Fin m, ((r' j).choose (s' j) : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (by rw [Nat.choose_eq_zero_of_lt hj₀, Nat.cast_zero])
      rw [h0, mul_zero]
  calc
    (pathProfileColoringCount m ν : ℤ)
        = ∑ s' ∈ Box, (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
            ∏ j : Fin m, (if s' j = ν j - 1 then (1 : ℤ) else 0) := by
          have htarget : (fun j : Fin m ↦ ν j - 1) ∈ Box :=
            Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 (by have := hν j; omega)
          rw [Finset.sum_eq_single (fun j ↦ ν j - 1)]
          · have hν_eq : (fun j ↦ ν j - 1 + 1) = ν := funext fun j ↦ by have := hν j; omega
            simp [hν_eq]
          · intro s' _ hne
            obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
            rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
          · intro hnot; exact absurd htarget hnot
    _ = ∑ s' ∈ Box, (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
          ∏ j : Fin m, ∑ r'_j ∈ Finset.range (ν j),
            (-1 : ℤ) ^ (ν j - 1 - r'_j) * ((ν j - 1).choose r'_j : ℤ) *
              (r'_j.choose (s' j) : ℤ) := by
          refine Finset.sum_congr rfl fun s' hs' ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
          have hs'j : s' j ≤ ν j - 1 := by
            have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs' j); omega
          have hlen : ν j = (ν j - 1) + 1 := by have := hν j; omega
          have horth := alternating_sum_choose_orthog hs'j
          rw [← hlen] at horth; exact horth.symm
    _ = ∑ s' ∈ Box, (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
          ∑ r' ∈ Box, (-1 : ℤ) ^ (∑ j, (ν j - 1 - r' j)) *
            (∏ j : Fin m, ((ν j - 1).choose (r' j) : ℤ)) *
            (∏ j : Fin m, ((r' j).choose (s' j) : ℤ)) := by
          refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ = ∑ r' ∈ Box, (-1 : ℤ) ^ (∑ j, (ν j - 1 - r' j)) *
          (∑ s' ∈ Box, (pathProfileColoringCount m (fun j ↦ s' j + 1) : ℤ) *
            ∏ j : Fin m, ((r' j).choose (s' j) : ℤ)) *
          ∏ j : Fin m, ((ν j - 1).choose (r' j) : ℤ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    _ = ∑ r' ∈ Box, (-1 : ℤ) ^ (∑ j, (ν j - 1 - r' j)) *
          (Nat.multinomial Finset.univ (fun j ↦ r' j + 1) : ℤ) *
          ∏ j : Fin m, ((ν j - 1).choose (r' j) : ℤ) :=
          Finset.sum_congr rfl fun r' hr' ↦ by rw [hexpand r' hr']

/-- Concrete profile benchmark for `ν = ![2, 2]` on `pathGraph 4`: exactly `2` proper alternating
colorings `(0, 1, 0, 1)` and `(1, 0, 1, 0)`. -/
theorem pathProfileColoringCount_pair_two_two :
    pathProfileColoringCount 2 ![2, 2] = 2 := by
  have h := cast_pathProfileColoringCount_eq_alternating_sum (m := 2) (ν := ![2, 2])
    (fun j ↦ by fin_cases j <;> decide)
  have hrhs :
      (∑ k ∈ Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (![2, 2] j)),
        (-1 : ℤ) ^ (∑ j, k j) * (Nat.multinomial Finset.univ (fun j ↦ ![2, 2] j - k j) : ℤ) *
          ∏ j : Fin 2, ((![2, 2] j - 1).choose (k j) : ℤ)) = 2 := by decide
  exact Int.ofNat.inj (h.trans hrhs)

/-- Concrete profile benchmark for `ν = ![2, 1, 1]` on `pathGraph 4`: exactly `6` proper
`3`-colorings with color multiplicities `(2, 1, 1)`. -/
theorem pathProfileColoringCount_triple_two_one_one :
    pathProfileColoringCount 3 ![2, 1, 1] = 6 := by
  have h := cast_pathProfileColoringCount_eq_alternating_sum (m := 3) (ν := ![2, 1, 1])
    (fun j ↦ by fin_cases j <;> decide)
  have hrhs :
      (∑ k ∈ Fintype.piFinset (fun j : Fin 3 ↦ Finset.range (![2, 1, 1] j)),
        (-1 : ℤ) ^ (∑ j, k j) * (Nat.multinomial Finset.univ (fun j ↦ ![2, 1, 1] j - k j) : ℤ) *
          ∏ j : Fin 3, ((![2, 1, 1] j - 1).choose (k j) : ℤ)) = 6 := by decide
  exact Int.ofNat.inj (h.trans hrhs)

end LettingtonSchmidt

end SimpleGraph
