module

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

/-!
# Analytic Determinacy via Martin's Unfolded Closed Game

Infrastructure (under standard Lean axioms) for Martin's analytic determinacy theorem:
1. **Explicit list coding**: `Descriptive.codeList` and `Descriptive.decodeList` establish a
   length-bounded bijection `List ℕ ≃ ℕ` with `(decodeList k).length ≤ k`.
2. **Normal tree representation**: every $\boldsymbol{\Sigma}^1_1$ subset `A ⊆ (ℕ → ℕ)` has
   complement `{x | Tree.IsWellFounded (fiberTree T x)}` for a tree `T : tree ℕ`.
3. **Kleene–Brouwer linear order**: `Descriptive.kbLT` on `List ℕ` is a strict linear order whose
   well-foundedness on a tree `S : tree ℕ` is equivalent to `Tree.IsWellFounded S`, yielding an
   order-preserving embedding of any well-founded tree into any well-order of cardinality `> ℵ₀`.
4. **Martin's unfolded closed game**: `Descriptive.martinGameSet T Λ` on `ℕ → MartinMove Λ` is
   closed, hence determined by Gale–Stewart (`IsClosed.isDetermined`), with strategy transfers for
   Player I (forgetting ordinals) and Player II (from any uncountable indiscernible subset `H ⊆ Λ`).
5. **Measurable-cardinal branch**: normalization of a $\kappa$-complete nonprincipal ultrafilter to
   a normal ultrafilter, diagonal intersection, Rowbottom's partition theorem for `ℕ`-colorings,
   and `Descriptive.isDetermined_isProjectiveSigma_one_of_isMeasurable_core`.

## Main declarations
* `Descriptive.codeList`, `Descriptive.decodeList`, `Descriptive.length_decodeList_le`.
* `Descriptive.fiberTree`, `Descriptive.inFiberPrefix`,
  `Descriptive.exists_tree_compl_eq_setOf_isWellFounded_fiberTree`.
* `Descriptive.kbLT`, `Descriptive.isWellFounded_iff_wellFounded_kbLT`,
  `Descriptive.exists_kbLT_embedding_of_aleph0_lt`.
* `Descriptive.MartinMove`, `Descriptive.martinGameSet`, `Descriptive.isClosed_martinGameSet`,
  `Descriptive.exists_isWinningOne_fiberTree_of_martinGame`,
  `Descriptive.exists_isWinningTwo_fiberTree_of_indiscernible`.
* `Descriptive.exists_normal_ultrafilter_of_isMeasurable`,
  `Descriptive.rowbottom_nat_of_normal`,
  `Descriptive.isDetermined_isProjectiveSigma_one_of_isMeasurable_core`.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Descriptive

open Cardinal Filter Function Order Set TopologicalSpace Topology

/-! ### Length-bounded coding of `List ℕ` -/

section ListCoding

/-- Canonical bijective code `List ℕ → ℕ` via `Nat.pair`, satisfying `l.length ≤ codeList l`. -/
def codeList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (codeList l) + 1

/-- Inverse decoding `ℕ → List ℕ` of `codeList`. -/
def decodeList : ℕ → List ℕ
  | 0 => []
  | n + 1 => (Nat.unpair n).1 :: decodeList (Nat.unpair n).2
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

@[simp]
lemma codeList_nil : codeList [] = 0 := rfl

@[simp]
lemma codeList_cons (a : ℕ) (l : List ℕ) :
    codeList (a :: l) = Nat.pair a (codeList l) + 1 := rfl

@[simp]
lemma decodeList_zero : decodeList 0 = [] := by simp [decodeList]

@[simp]
lemma decodeList_succ (n : ℕ) :
    decodeList (n + 1) = (Nat.unpair n).1 :: decodeList (Nat.unpair n).2 := by
  rw [decodeList]

@[simp]
lemma decodeList_codeList (l : List ℕ) : decodeList (codeList l) = l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.unpair_pair, ih]

@[simp]
lemma codeList_decodeList (n : ℕ) : codeList (decodeList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [decodeList_succ, codeList_cons,
        ih (Nat.unpair m).2 (Nat.lt_succ_of_le (Nat.unpair_right_le m)), Nat.pair_unpair]

lemma codeList_injective : Injective codeList :=
  LeftInverse.injective decodeList_codeList

lemma decodeList_injective : Injective decodeList :=
  LeftInverse.injective codeList_decodeList

lemma length_le_codeList (l : List ℕ) : l.length ≤ codeList l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, codeList_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair a (codeList l)))

/-- The decoded list of any code `n : ℕ` has length at most `n`. -/
lemma length_decodeList_le (n : ℕ) : (decodeList n).length ≤ n := by
  simpa using length_le_codeList (decodeList n)

end ListCoding

/-! ### Normal tree representation of analytic sets -/

section FiberTrees

/-- Finite-prefix fiber predicate for a tree `T : tree ℕ` coding a closed subset of
`(ℕ → ℕ) × (ℕ → ℕ)` via `Nat.pair`. -/
def inFiberPrefix (T : tree ℕ) (w v : List ℕ) : Prop :=
  (w.take v.length).zipWith Nat.pair v ∈ T

/-- The fiber tree `T_x : tree ℕ` of `T` at `x : ℕ → ℕ`, whose nodes are `v : List ℕ` such that
`(seqPrefix x v.length).zipWith Nat.pair v ∈ T`. -/
def fiberTree (T : tree ℕ) (x : ℕ → ℕ) : tree ℕ :=
  ⟨{v : List ℕ | (seqPrefix x v.length).zipWith Nat.pair v ∈ T}, by
    intro u a hua
    have hpref : (seqPrefix x u.length).zipWith Nat.pair u <+:
        (seqPrefix x (u ++ [a]).length).zipWith Nat.pair (u ++ [a]) := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hiu : i < u.length := by simpa using hi₁
      simp [List.getElem_append_left hiu]
    exact Tree.mem_of_prefix hpref hua⟩

@[simp]
lemma mem_fiberTree_iff (T : tree ℕ) (x : ℕ → ℕ) (v : List ℕ) :
    v ∈ fiberTree T x ↔ (seqPrefix x v.length).zipWith Nat.pair v ∈ T := Iff.rfl

lemma inFiberPrefix_iff_mem_fiberTree (T : tree ℕ) (x : ℕ → ℕ) {w v : List ℕ}
    (hw : seqPrefix x w.length = w) (hv : v.length ≤ w.length) :
    inFiberPrefix T w v ↔ v ∈ fiberTree T x := by
  rw [inFiberPrefix, ← hw, take_seqPrefix, Nat.min_eq_left hv, mem_fiberTree_iff]

lemma seqPrefix_baireProdHomeomorph (x y : ℕ → ℕ) (n : ℕ) :
    seqPrefix (baireProdHomeomorph (x, y)) n =
      (seqPrefix x n).zipWith Nat.pair (seqPrefix y n) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hin : i < n := by simpa using hi₁
  simp [baireProdHomeomorph_apply]

lemma not_isWellFounded_fiberTree_iff (T : tree ℕ) (x : ℕ → ℕ) :
    ¬ Tree.IsWellFounded (fiberTree T x) ↔
      ∃ y : ℕ → ℕ, baireProdHomeomorph (x, y) ∈ PaperLib.SetTheory.Descriptive.body T := by
  rw [Tree.not_isWellFounded_iff_nonempty_body]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, fun n ↦ ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, fun n ↦ ?_⟩⟩
  · rw [seqPrefix_baireProdHomeomorph]
    simpa [mem_fiberTree_iff, length_seqPrefix] using hy n
  · rw [mem_fiberTree_iff, length_seqPrefix, ← seqPrefix_baireProdHomeomorph]
    exact hy n

/-- Every $\boldsymbol{\Sigma}^1_1$ subset `A ⊆ (ℕ → ℕ)` is the complement of the set of reals
whose fiber tree `fiberTree T x` is well-founded, for some descriptive tree `T : tree ℕ`. -/
theorem exists_tree_compl_eq_setOf_isWellFounded_fiberTree {A : Set (ℕ → ℕ)}
    (hA : IsProjectiveSigma 1 A) :
    ∃ T : tree ℕ, Aᶜ = {x : ℕ → ℕ | Tree.IsWellFounded (fiberTree T x)} := by
  rcases hA with ⟨F, hF, rfl⟩
  have hclosed : IsClosed (baireProdHomeomorph '' F) := by
    rw [baireProdHomeomorph.image_eq_preimage_symm]
    exact hF.preimage baireProdHomeomorph.continuous_symm
  obtain ⟨T, _, hbody⟩ := (Tree.isClosed_iff_exists_isPruned_body_eq).mp hclosed
  refine ⟨T, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_image, Prod.exists, exists_and_right, exists_eq_right,
    mem_ofPred_eq]
  rw [not_iff_comm, not_isWellFounded_fiberTree_iff]
  refine exists_congr fun y ↦ ?_
  rw [← hbody, baireProdHomeomorph.image_eq_preimage_symm]
  simp

end FiberTrees

/-! ### Kleene–Brouwer linear order on `List ℕ` -/

section KleeneBrouwer

/-- The Kleene–Brouwer strict linear order on `List ℕ`: proper extensions are smaller than their
prefixes, and incomparable lists are ordered lexicographically at their first differing index. -/
def kbLT : List ℕ → List ℕ → Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => True
  | a :: u, b :: v => a < b ∨ (a = b ∧ kbLT u v)

/-- Decidability of the Kleene–Brouwer strict linear order `kbLT` on `List ℕ`. -/
instance instDecidableRelKbLT : DecidableRel kbLT
  | [], [] => isFalse id
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isTrue trivial
  | a :: u, b :: v =>
    if hab : a < b then isTrue (Or.inl hab)
    else if heq : a = b then
      match instDecidableRelKbLT u v with
      | isTrue h => isTrue (Or.inr ⟨heq, h⟩)
      | isFalse h => isFalse (fun hk ↦ hk.elim hab fun h2 ↦ h h2.2)
    else isFalse (fun hk ↦ hk.elim hab fun h2 ↦ heq h2.1)

lemma kbLT_irrefl (u : List ℕ) : ¬ kbLT u u := by
  induction u with
  | nil => simp [kbLT]
  | cons a u ih =>
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl a h
    · exact ih h

lemma kbLT_trans {u v w : List ℕ} (huv : kbLT u v) (hvw : kbLT v w) : kbLT u w := by
  induction u generalizing v w with
  | nil => cases v <;> simp [kbLT] at huv
  | cons a u ih =>
    cases v with
    | nil => cases w <;> simp [kbLT] at hvw
    | cons b v =>
      cases w with
      | nil => simp [kbLT]
      | cons c w =>
        rcases huv with hab | ⟨rfl, huv'⟩
        · rcases hvw with hbc | ⟨rfl, _⟩
          · exact Or.inl (hab.trans hbc)
          · exact Or.inl hab
        · rcases hvw with hbc | ⟨rfl, hvw'⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih huv' hvw'⟩

lemma kbLT_trichotomous (u v : List ℕ) : kbLT u v ∨ u = v ∨ kbLT v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inr (Or.inr trivial)
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl trivial
    | cons b v =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inl hab)
      · rcases ih v with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl hba))

lemma kbLT_append_singleton (u : List ℕ) (a : ℕ) : kbLT (u ++ [a]) u := by
  induction u with
  | nil => simp [kbLT]
  | cons b u ih => exact Or.inr ⟨rfl, ih⟩

lemma kbLT_append_left {p u v : List ℕ} : kbLT (p ++ u) (p ++ v) ↔ kbLT u v := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.cons_append, kbLT, lt_self_iff_false, false_or, true_and]
    exact ih

private lemma not_kbLT_nil (v : List ℕ) : ¬ kbLT [] v := by
  cases v <;> simp [kbLT]

private lemma kbLT_step_at {p u v : List ℕ} {a b : ℕ}
    (h : kbLT (p ++ a :: u) (p ++ b :: v)) : a < b ∨ (a = b ∧ kbLT u v) :=
  kbLT_append_left.mp h

private lemma exists_stable_of_antitone_nat (g : ℕ → ℕ) (hg : ∀ n, g (n + 1) ≤ g n) :
    ∃ M : ℕ, ∀ n ≥ M, g n = g M := by
  classical
  have hne : (range g).Nonempty := ⟨g 0, 0, rfl⟩
  obtain ⟨M, hM⟩ := WellFounded.min_mem Nat.lt_wfRel.wf (range g) hne
  refine ⟨M, fun n hn ↦ ?_⟩
  have hle : g n ≤ g M := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hg (M + d)).trans ih
  have hge : g M ≤ g n := by
    rw [hM]
    exact not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf (range g) ⟨n, rfl⟩)
  exact le_antisymm hle hge

/-- **Kleene–Brouwer Theorem**: a descriptive tree `S : tree ℕ` is well-founded if and only if
the Kleene–Brouwer strict linear order `kbLT` restricted to `S` is well-founded. -/
theorem isWellFounded_iff_wellFounded_kbLT (S : tree ℕ) :
    Tree.IsWellFounded S ↔ WellFounded (fun u v : S ↦ kbLT u.val v.val) := by
  refine ⟨fun hS ↦ ?_, fun hwf ↦ ?_⟩
  · by_contra hnot
    obtain ⟨c, hc⟩ :=
      not_isEmpty_iff.mp (wellFounded_iff_isEmpty_descending_chain.not.mp hnot)
    have hstep : ∀ k : ℕ, ∃ (p : List ℕ) (N : ℕ),
        p.length = k ∧ ∀ n ≥ N, ∃ t : List ℕ, t ≠ [] ∧ (c n).val = p ++ t := by
      intro k
      induction k with
      | zero =>
        refine ⟨[], 1, rfl, fun n hn ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hne : (c (1 + m)).val ≠ [] := by
          intro hnil
          have hdesc := hc m
          rw [show m + 1 = 1 + m by omega, hnil] at hdesc
          exact not_kbLT_nil _ hdesc
        exact ⟨(c (1 + m)).val, hne, by simp⟩
      | succ k ih =>
        rcases ih with ⟨p, N, hplen, hpref⟩
        choose tail htail_ne htail_eq using hpref
        let a (n : ℕ) : ℕ :=
          (tail (N + n) (Nat.le_add_right N n)).head (htail_ne (N + n) (Nat.le_add_right N n))
        let rest (n : ℕ) : List ℕ :=
          (tail (N + n) (Nat.le_add_right N n)).tail
        have hdecomp (n : ℕ) : (c (N + n)).val = p ++ a n :: rest n := by
          rw [htail_eq (N + n) (Nat.le_add_right N n),
            List.cons_head_tail (htail_ne (N + n) (Nat.le_add_right N n))]
        have hanti (n : ℕ) : a (n + 1) ≤ a n := by
          have hlt : kbLT (c (N + (n + 1))).val (c (N + n)).val := hc (N + n)
          rw [hdecomp (n + 1), hdecomp n] at hlt
          rcases kbLT_step_at hlt with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1.le
        obtain ⟨M, hM⟩ := exists_stable_of_antitone_nat a hanti
        refine ⟨p ++ [a M], N + M + 1, by simp [hplen], fun n hn ↦ ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hidx1 : N + M + 1 + d = N + (M + d + 1) := by omega
        have hidx0 : N + (M + d) + 1 = N + (M + d + 1) := by omega
        have hlt : kbLT (c (N + (M + d + 1))).val (c (N + (M + d))).val := by
          rw [← hidx0]; exact hc (N + (M + d))
        rw [hdecomp (M + d + 1), hdecomp (M + d),
          hM (M + d + 1) (by omega), hM (M + d) (by omega)] at hlt
        rcases kbLT_step_at hlt with h1 | ⟨_, hrest⟩
        · exact absurd h1 (lt_irrefl _)
        · have hrest_ne : rest (M + d + 1) ≠ [] := by
            intro hnil
            rw [hnil] at hrest
            exact not_kbLT_nil _ hrest
          refine ⟨rest (M + d + 1), hrest_ne, ?_⟩
          rw [hidx1, hdecomp (M + d + 1), hM (M + d + 1) (by omega)]
          simp [List.append_assoc]
    choose pref N hpref_len hpref_ext using hstep
    have hpref_agree : ∀ j k : ℕ, j ≤ k → pref j <+: pref k := by
      intro j k hjk
      let n := max (N j) (N k)
      obtain ⟨t₁, _, ht₁⟩ := hpref_ext j n (le_max_left _ _)
      obtain ⟨t₂, _, ht₂⟩ := hpref_ext k n (le_max_right _ _)
      have htake : (c n).val.take j = pref j := by
        rw [ht₁, List.take_append_of_le_length (hpref_len j).ge]
        exact List.take_of_length_le (hpref_len j).le
      have htake2 : (c n).val.take k = pref k := by
        rw [ht₂, List.take_append_of_le_length (hpref_len k).ge]
        exact List.take_of_length_le (hpref_len k).le
      rw [← htake, ← htake2, List.prefix_iff_eq_take, List.length_take,
        Nat.min_eq_left (by rw [ht₁, List.length_append, hpref_len j]; omega),
        List.take_take, Nat.min_eq_left hjk]
    have hpref_mem (k : ℕ) : pref k ∈ S := by
      obtain ⟨t, _, ht⟩ := hpref_ext k (N k) le_rfl
      exact Tree.mem_of_prefix ⟨t, ht.symm⟩ (c (N k)).property
    let f : ℕ → ℕ := fun k ↦
      (pref (k + 1))[k]'(by rw [hpref_len]; exact Nat.lt_succ_self k)
    have hseq (k : ℕ) : seqPrefix f k = pref k := by
      refine List.ext_getElem (by simp [hpref_len]) fun i hi₁ hi₂ ↦ ?_
      have hik : i < k := by simpa using hi₁
      rw [getElem_seqPrefix]
      dsimp only [f]
      rcases hpref_agree (i + 1) k hik with ⟨t, ht⟩
      have hi_len : i < (pref (i + 1)).length := by rw [hpref_len]; exact Nat.lt_succ_self i
      simp [← ht, List.getElem_append_left hi_len]
    have hbody : f ∈ PaperLib.SetTheory.Descriptive.body S := fun k ↦ by
      rw [hseq k]; exact hpref_mem k
    exact (Tree.not_isWellFounded_iff_nonempty_body.mpr ⟨f, hbody⟩) hS
  · rw [Tree.isWellFounded_iff]
    refine Subrelation.wf (r := fun u v : S ↦ kbLT u.val v.val) ?_ hwf
    intro v u h
    rcases Tree.childRel_iff.mp h with ⟨a, ha⟩
    rw [ha]
    exact kbLT_append_singleton u.val a

/-- Every well-founded tree `S : tree ℕ` admits a strictly `kbLT`-order-preserving map into any
uncountable subset `H : Set Λ` of a well-ordered type `Λ`. -/
theorem exists_kbLT_embedding_of_aleph0_lt {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    {H : Set Λ} (hH : (ℵ₀ : Cardinal.{u}) < #H) {S : tree ℕ} (hS : Tree.IsWellFounded S) :
    ∃ e : S → Λ, (∀ u, e u ∈ H) ∧ ∀ u v : S, kbLT u.val v.val → e u < e v := by
  let r : ULift.{u} S → ULift.{u} S → Prop := fun u v ↦ kbLT u.down.val v.down.val
  have hwf_S : WellFounded (fun u v : S ↦ kbLT u.val v.val) :=
    (isWellFounded_iff_wellFounded_kbLT S).mp hS
  have hwo : IsWellOrder (ULift.{u} S) r :=
    { trichotomous := fun u v h1 h2 ↦ by
        rcases kbLT_trichotomous u.down.val v.down.val with h | h | h
        · exact absurd h h1
        · exact ULift.ext (Subtype.ext h)
        · exact absurd h h2
      wf := InvImage.wf ULift.down hwf_S }
  have hle_type : @Ordinal.type (ULift.{u} S) r hwo ≤
      Ordinal.type ((· < ·) : H → H → Prop) := by
    by_contra hnot
    have hlt : Ordinal.type ((· < ·) : H → H → Prop) < @Ordinal.type (ULift.{u} S) r hwo :=
      not_le.mp hnot
    have hcard_le : #H ≤ #(ULift.{u} S) := by
      have hc := Ordinal.card_le_card hlt.le
      rwa [Ordinal.card_type, @Ordinal.card_type (ULift.{u} S) r hwo] at hc
    have hS_le : #(ULift.{u} S) ≤ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift]
      have h1 : #S ≤ #(List ℕ) := Cardinal.mk_subtype_le _
      have h2 : #(List ℕ) = ℵ₀ := Cardinal.mk_eq_aleph0 (List ℕ)
      have h3 : Cardinal.lift.{u} #S ≤ Cardinal.lift.{u} (ℵ₀ : Cardinal.{0}) :=
        Cardinal.lift_le.mpr (h1.trans_eq h2)
      simp at h3 ⊢
    exact (hH.trans_le (hcard_le.trans hS_le)).false
  obtain ⟨f⟩ := (@Ordinal.type_le_iff' (ULift.{u} S) H r (· < ·) hwo _).mp hle_type
  refine ⟨fun u ↦ (f (ULift.up u)).val, fun u ↦ (f (ULift.up u)).property, fun u v huv ↦ ?_⟩
  exact f.map_rel_iff.mpr huv

end KleeneBrouwer

/-! ### Martin's unfolded closed game and strategy transfer -/

section MartinClosedGame

/-- A move in Martin's unfolded closed game `G*(T, Λ)`: a natural-number coordinate together with
an optional ordinal witness in `Λ`. Equipped with the discrete topology `⊥`. -/
@[ext]
structure MartinMove (Λ : Type u) where
  /-- The Baire-space natural-number move. -/
  nat : ℕ
  /-- The auxiliary ordinal move (used by Player I to witness `decodeList k ∈ T_x`). -/
  ord : Option Λ

/-- The discrete topology on `MartinMove Λ`. -/
instance instTopologicalSpaceMartinMove (Λ : Type u) : TopologicalSpace (MartinMove Λ) := ⊥

/-- `MartinMove Λ` carries the discrete topology. -/
instance instDiscreteTopologyMartinMove (Λ : Type u) : DiscreteTopology (MartinMove Λ) := ⟨rfl⟩

/-- `MartinMove Λ` is nontrivial for any type `Λ`, witnessed by `⟨0, none⟩ ≠ ⟨1, none⟩`. -/
instance instNontrivialMartinMove (Λ : Type u) : Nontrivial (MartinMove Λ) :=
  ⟨⟨⟨0, none⟩, ⟨1, none⟩, by simp⟩⟩

/-- Project a play in `MartinMove Λ` to its underlying Baire real `ℕ → ℕ`. -/
def projPlay {Λ : Type u} (p : ℕ → MartinMove Λ) : ℕ → ℕ :=
  fun n ↦ (p n).nat

@[simp]
lemma projPlay_apply {Λ : Type u} (p : ℕ → MartinMove Λ) (n : ℕ) :
    projPlay p n = (p n).nat := rfl

lemma seqPrefix_projPlay {Λ : Type u} (p : ℕ → MartinMove Λ) (n : ℕ) :
    seqPrefix (projPlay p) n = (seqPrefix p n).map MartinMove.nat := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Martin's unfolded closed payoff set `G*(T, Λ)` for Player I: at each round `2 * k`, Player I's
auxiliary move is `some α_k` iff `decodeList k ∈ fiberTree T (projPlay p)`, and the played
ordinals strictly preserve the Kleene–Brouwer order `kbLT`. -/
def martinGameSet (T : tree ℕ) (Λ : Type u) [LinearOrder Λ] : Set (ℕ → MartinMove Λ) :=
  {p | (∀ k : ℕ, (p (2 * k)).ord.isSome ↔ decodeList k ∈ fiberTree T (projPlay p)) ∧
       ∀ i j : ℕ, ∀ α β : Λ,
         (p (2 * i)).ord = some α → (p (2 * j)).ord = some β →
         kbLT (decodeList i) (decodeList j) → α < β}

/-- Martin's unfolded game payoff `martinGameSet T Λ` is closed in the product topology on
`ℕ → MartinMove Λ`. -/
theorem isClosed_martinGameSet (T : tree ℕ) (Λ : Type u) [LinearOrder Λ] :
    IsClosed (martinGameSet T Λ) := by
  have hrew : martinGameSet T Λ =
      (⋂ k : ℕ, {p : ℕ → MartinMove Λ |
          (p (2 * k)).ord.isSome ↔
            inFiberPrefix T (seqPrefix (projPlay p) (2 * k)) (decodeList k)}) ∩
      (⋂ i : ℕ, ⋂ j : ℕ, {p : ℕ → MartinMove Λ |
          ∀ α β : Λ, (p (2 * i)).ord = some α → (p (2 * j)).ord = some β →
            kbLT (decodeList i) (decodeList j) → α < β}) := by
    ext p
    simp only [martinGameSet, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr (forall_congr' fun k ↦ ?_) Iff.rfl
    have hlen : (decodeList k).length ≤ (seqPrefix (projPlay p) (2 * k)).length := by
      rw [length_seqPrefix]
      exact (length_decodeList_le k).trans (by omega)
    rw [inFiberPrefix_iff_mem_fiberTree T (projPlay p) (by rw [length_seqPrefix]) hlen]
  rw [hrew]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun k ↦ ?_
    let proj : (ℕ → MartinMove Λ) → (Fin (2 * k + 1) → MartinMove Λ) :=
      fun p i ↦ p i.val
    have hcont : Continuous proj :=
      continuous_pi fun i ↦ continuous_apply i.val
    let S : Set (Fin (2 * k + 1) → MartinMove Λ) :=
      {q | (q ⟨2 * k, Nat.lt_succ_self _⟩).ord.isSome ↔
        inFiberPrefix T (List.ofFn (fun i : Fin (2 * k) ↦ (q ⟨i.val, by omega⟩).nat))
          (decodeList k)}
    have hpre : proj ⁻¹' S = {p : ℕ → MartinMove Λ |
        (p (2 * k)).ord.isSome ↔
          inFiberPrefix T (seqPrefix (projPlay p) (2 * k)) (decodeList k)} := by
      ext p
      simp [proj, S, seqPrefix_def, projPlay]
    rw [← hpre]
    exact (isClosed_discrete S).preimage hcont
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    let proj : (ℕ → MartinMove Λ) → MartinMove Λ × MartinMove Λ :=
      fun p ↦ (p (2 * i), p (2 * j))
    have hcont : Continuous proj :=
      (continuous_apply (2 * i)).prodMk (continuous_apply (2 * j))
    let S : Set (MartinMove Λ × MartinMove Λ) :=
      {q | ∀ α β : Λ, q.1.ord = some α → q.2.ord = some β →
        kbLT (decodeList i) (decodeList j) → α < β}
    exact (isClosed_discrete S).preimage hcont

/-- Martin's unfolded closed game `martinGameSet T Λ` is determined. -/
theorem isDetermined_martinGameSet (T : tree ℕ) (Λ : Type u) [LinearOrder Λ] :
    IsDetermined (martinGameSet T Λ) :=
  (isClosed_martinGameSet T Λ).isDetermined

/-- Tail-recursive worker for `liftHistOne`. -/
def liftHistOneGo {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ)) :
    List ℕ → List (MartinMove Λ) → List (MartinMove Λ)
  | [], acc => acc
  | a :: rest, acc =>
    let mv : MartinMove Λ :=
      if hev : Even acc.length then ⟨a, (σM ⟨acc, hev⟩).ord⟩ else ⟨a, none⟩
    liftHistOneGo σM rest (acc ++ [mv])

/-- Lift a finite Baire history `u : List ℕ` into `List (MartinMove Λ)` by having Player I follow
`σM` (recording `σM`'s auxiliary ordinal coordinate) and Player II play `ord = none`. -/
def liftHistOne {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ)) (u : List ℕ) :
    List (MartinMove Λ) :=
  liftHistOneGo σM u []

private lemma liftHistOneGo_append {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ))
    (u v : List ℕ) (acc : List (MartinMove Λ)) :
    liftHistOneGo σM (u ++ v) acc = liftHistOneGo σM v (liftHistOneGo σM u acc) := by
  induction u generalizing acc with
  | nil => rfl
  | cons a u ih => exact ih _

private lemma liftHistOneGo_length {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ))
    (u : List ℕ) (acc : List (MartinMove Λ)) :
    (liftHistOneGo σM u acc).length = acc.length + u.length := by
  induction u generalizing acc with
  | nil => simp [liftHistOneGo]
  | cons a u ih =>
    simp only [liftHistOneGo, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

lemma length_liftHistOne {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ)) (u : List ℕ) :
    (liftHistOne σM u).length = u.length := by
  rw [liftHistOne, liftHistOneGo_length]; simp

lemma liftHistOne_append_singleton {Λ : Type u} (σM : PlayerOneStrategy (MartinMove Λ))
    (u : List ℕ) (a : ℕ) :
    liftHistOne σM (u ++ [a]) =
      liftHistOne σM u ++
        [if hev : Even (liftHistOne σM u).length then ⟨a, (σM ⟨liftHistOne σM u, hev⟩).ord⟩
         else ⟨a, none⟩] := by
  rw [liftHistOne, liftHistOne, liftHistOneGo_append]; rfl

/-- **Player I strategy transfer**: if Player I wins `martinGameSet T Λ` (for any well-ordered `Λ`),
then Player I wins `{x | Tree.IsWellFounded (fiberTree T x)}` in Baire space. -/
theorem exists_isWinningOne_fiberTree_of_martinGame {T : tree ℕ} {Λ : Type u}
    [LinearOrder Λ] [WellFoundedLT Λ] {σM : PlayerOneStrategy (MartinMove Λ)}
    (hσM : IsWinningOne (martinGameSet T Λ) σM) :
    ∃ σ : PlayerOneStrategy ℕ,
      IsWinningOne {x : ℕ → ℕ | Tree.IsWellFounded (fiberTree T x)} σ := by
  let σ : PlayerOneStrategy ℕ := fun h ↦
    (σM ⟨liftHistOne σM h.val, by rw [length_liftHistOne]; exact h.property⟩).nat
  refine ⟨σ, fun x hx ↦ ?_⟩
  let p : ℕ → MartinMove Λ := playAgainstOne σM (fun k ↦ ⟨x (2 * k + 1), none⟩)
  have hp_pref (n : ℕ) : seqPrefix p n = liftHistOne σM (seqPrefix x n) := by
    induction n with
    | zero => simp [liftHistOne, liftHistOneGo]
    | succ n ih =>
      rw [seqPrefix_succ, seqPrefix_succ, ih, liftHistOne_append_singleton]
      congr 1; congr 1
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hev : Even (liftHistOne σM (seqPrefix x (2 * k))).length := by
          rw [length_liftHistOne]; exact even_length_seqPrefix_two_mul x k
        rw [dite_eq_left hev]
        have hx2k : x (2 * k) =
            (σM ⟨liftHistOne σM (seqPrefix x (2 * k)), hev⟩).nat := by
          simpa [σ] using hx k
        have hp2k : p (2 * k) = σM ⟨liftHistOne σM (seqPrefix x (2 * k)), hev⟩ := by
          dsimp only [p]
          rw [playAgainstOne_two_mul]
          exact congrArg σM (Subtype.ext ih)
        rw [hp2k]
        cases hmv : σM ⟨liftHistOne σM (seqPrefix x (2 * k)), hev⟩ with
        | mk a o =>
          simp only [hmv] at hx2k
          simp [hx2k]
      · have hodd : ¬ Even (liftHistOne σM (seqPrefix x (2 * k + 1))).length := by
          rw [length_liftHistOne]
          exact Nat.not_even_iff_odd.mpr (odd_length_seqPrefix_two_mul_add_one x k)
        rw [dite_eq_right hodd]
        simp [p]
  have hproj : projPlay p = x := by
    ext n
    have h1 := congrArg (fun l ↦ l[n]?) (hp_pref (n + 1))
    rw [seqPrefix_succ, seqPrefix_succ, liftHistOne_append_singleton] at h1
    have hlen_p : (seqPrefix p n).length = n := length_seqPrefix p n
    have hlen_l : (liftHistOne σM (seqPrefix x n)).length = n := by
      rw [length_liftHistOne, length_seqPrefix]
    rw [List.getElem?_append_right hlen_p.le, List.getElem?_append_right hlen_l.le] at h1
    have hsub_p : n - (seqPrefix p n).length = 0 := by omega
    have hsub_l : n - (liftHistOne σM (seqPrefix x n)).length = 0 := by omega
    rw [hsub_p, hsub_l] at h1
    simp only [List.getElem?_cons_zero] at h1
    have hmv := Option.some.inj h1
    split_ifs at hmv <;> simp [projPlay, hmv]
  have hp_mem : p ∈ martinGameSet T Λ := hσM (followsOne_playAgainstOne σM _)
  dsimp only [martinGameSet, mem_ofPred_eq] at hp_mem
  rw [hproj] at hp_mem
  rw [mem_ofPred_eq, isWellFounded_iff_wellFounded_kbLT]
  have hsome (u : fiberTree T x) : (p (2 * codeList u.val)).ord.isSome :=
    (hp_mem.1 (codeList u.val)).mpr (by simp [u.property])
  let rankFn : fiberTree T x → Λ := fun u ↦
    (p (2 * codeList u.val)).ord.get (hsome u)
  refine Subrelation.wf (r := InvImage (· < ·) rankFn) ?_
    (InvImage.wf rankFn wellFounded_lt)
  intro u v huv
  have hu : (p (2 * codeList u.val)).ord = some (rankFn u) := (Option.some_get (hsome u)).symm
  have hv : (p (2 * codeList v.val)).ord = some (rankFn v) := (Option.some_get (hsome v)).symm
  exact hp_mem.2 (codeList u.val) (codeList v.val) (rankFn u) (rankFn v) hu hv (by simpa using huv)

/-- Extend a finite sequence of Player I moves `Fin (m + 1) → MartinMove Λ` to an infinite
sequence by padding with `⟨0, none⟩`. -/
def extendMoves {Λ : Type u} {m : ℕ} (a : Fin (m + 1) → MartinMove Λ) (k : ℕ) : MartinMove Λ :=
  if h : k < m + 1 then a ⟨k, h⟩ else ⟨0, none⟩

/-- The natural-number response of Player II's strategy `τM` at round `2 * m + 1` to Player I's
first `m + 1` moves `a : Fin (m + 1) → MartinMove Λ`. -/
def natResp {Λ : Type u} (τM : PlayerTwoStrategy (MartinMove Λ)) (m : ℕ)
    (a : Fin (m + 1) → MartinMove Λ) : ℕ :=
  (playAgainstTwo τM (extendMoves a) (2 * m + 1)).nat

lemma natResp_eq_playAgainstTwo {Λ : Type u} (τM : PlayerTwoStrategy (MartinMove Λ))
    (A : ℕ → MartinMove Λ) (m : ℕ) :
    (playAgainstTwo τM A (2 * m + 1)).nat =
      natResp τM m (fun i : Fin (m + 1) ↦ A i.val) := by
  dsimp only [natResp]
  congr 1
  exact playAgainstTwo_two_mul_add_one_congr τM fun i hi ↦ by
    have hlt : i < m + 1 := Nat.lt_succ_of_le hi
    simp [extendMoves, hlt]

/-- Two finite Player I move tuples `a, b : Fin (m + 1) → MartinMove Λ` are **order-equivalent
over `H`** if they agree on `.nat` and `.ord.isSome`, all played ordinals lie in `H`, `a`'s played
ordinals are pairwise distinct, and both tuples induce the exact same strict `<`-order on
indices with `ord = some _`. -/
def OrderEquivMoves {Λ : Type u} [LinearOrder Λ] {m : ℕ} (H : Set Λ)
    (a b : Fin (m + 1) → MartinMove Λ) : Prop :=
  (∀ i, (a i).nat = (b i).nat) ∧
  (∀ i, (a i).ord.isSome = (b i).ord.isSome) ∧
  (∀ i α, (a i).ord = some α → α ∈ H) ∧
  (∀ i β, (b i).ord = some β → β ∈ H) ∧
  (∀ i j α β, i ≠ j → (a i).ord = some α → (a j).ord = some β → α ≠ β) ∧
  (∀ i j α β α' β',
    (a i).ord = some α → (a j).ord = some β →
    (b i).ord = some α' → (b j).ord = some β' → (α < β ↔ α' < β'))

/-- A Player II strategy `τM` in `MartinMove Λ` is **order-indiscernible on `H`** if `natResp τM m`
is invariant under `OrderEquivMoves H` for every `m : ℕ`. -/
def IsOrderIndiscernible {Λ : Type u} [LinearOrder Λ]
    (τM : PlayerTwoStrategy (MartinMove Λ)) (H : Set Λ) : Prop :=
  ∀ m : ℕ, ∀ a b : Fin (m + 1) → MartinMove Λ,
    OrderEquivMoves H a b → natResp τM m a = natResp τM m b

/-- **Player II strategy transfer**: if Player II has a winning strategy `τM` for
`martinGameSet T Λ` that is order-indiscernible on an uncountable subset `H ⊆ Λ`, then Player II
wins `{x | Tree.IsWellFounded (fiberTree T x)}` in Baire space. -/
theorem exists_isWinningTwo_fiberTree_of_indiscernible {T : tree ℕ} {Λ : Type u}
    [LinearOrder Λ] [WellFoundedLT Λ] {τM : PlayerTwoStrategy (MartinMove Λ)}
    (hτM : IsWinningTwo (martinGameSet T Λ) τM)
    {H : Set Λ} (hH : (ℵ₀ : Cardinal.{u}) < #H) (hind : IsOrderIndiscernible τM H) :
    ∃ τ : PlayerTwoStrategy ℕ,
      IsWinningTwo {x : ℕ → ℕ | Tree.IsWellFounded (fiberTree T x)} τ := by
  classical
  have hH_inf : H.Infinite := by
    intro hfin
    have hfin' : Finite H := Set.finite_coe_iff.mpr hfin
    have hlt : #H < ℵ₀ := @mk_lt_aleph0 H hfin'
    exact (hH.trans hlt).false
  obtain ⟨incH, hincH_mono, hincH_mem⟩ := hH_inf.exists_strictMono_of_wellFoundedLT
  let active (w : List ℕ) (m : ℕ) (i : Fin (m + 1)) : Prop :=
    inFiberPrefix T (w.take (2 * i.val)) (decodeList i.val)
  let rankIdx (w : List ℕ) (m : ℕ) (i : Fin (m + 1)) : ℕ :=
    ((Finset.univ : Finset (Fin (m + 1))).filter
      (fun j ↦ active w m j ∧ kbLT (decodeList j.val) (decodeList i.val))).card
  let buildMove (w : List ℕ) (m : ℕ) (hw : w.length = 2 * m + 1) (i : Fin (m + 1)) :
      MartinMove Λ :=
    ⟨w[2 * i.val]'(by omega),
      if active w m i then some (incH (rankIdx w m i)) else none⟩
  have hrank_strict : ∀ (w : List ℕ) (m : ℕ) (i j : Fin (m + 1)),
      active w m i → active w m j → kbLT (decodeList i.val) (decodeList j.val) →
      rankIdx w m i < rankIdx w m j := by
    intro w m i j hi hj hij
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.1, kbLT_trans hr.2 hij⟩
    · intro heq
      have himem : i ∈ (Finset.univ : Finset (Fin (m + 1))).filter
          (fun r ↦ active w m r ∧ kbLT (decodeList r.val) (decodeList j.val)) := by
        simp [hi, hij]
      rw [← heq] at himem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himem
      exact kbLT_irrefl _ himem.2
  let τ : PlayerTwoStrategy ℕ := fun h ↦
    let m := h.val.length / 2
    have hm : h.val.length = 2 * m + 1 := by
      rcases h.property with ⟨k, hk⟩
      omega
    natResp τM m (buildMove h.val m hm)
  refine ⟨τ, fun x hx hwf ↦ ?_⟩
  obtain ⟨E, hE_mem, hE_mono⟩ := exists_kbLT_embedding_of_aleph0_lt hH hwf
  let A : ℕ → MartinMove Λ := fun i ↦
    if hi : decodeList i ∈ fiberTree T x then ⟨x (2 * i), some (E ⟨decodeList i, hi⟩)⟩
    else ⟨x (2 * i), none⟩
  let p : ℕ → MartinMove Λ := playAgainstTwo τM A
  have hp_proj_pref (n : ℕ) : seqPrefix (projPlay p) n = seqPrefix x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [seqPrefix_succ, seqPrefix_succ, ih]
      congr 1; congr 1
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · dsimp only [projPlay, p]
        rw [playAgainstTwo_two_mul]
        dsimp only [A]
        split_ifs <;> rfl
      · let w := seqPrefix x (2 * m + 1)
        have hw_len : w.length = 2 * m + 1 := length_seqPrefix x (2 * m + 1)
        have hact (i : Fin (m + 1)) : active w m i ↔ decodeList i.val ∈ fiberTree T x := by
          dsimp only [active, w]
          rw [take_seqPrefix, Nat.min_eq_left (by omega)]
          exact inFiberPrefix_iff_mem_fiberTree T x (by rw [length_seqPrefix])
            (by rw [length_seqPrefix]; exact (length_decodeList_le i.val).trans (by omega))
        have hx_move : x (2 * m + 1) = natResp τM m (buildMove w m hw_len) := by
          have hstep := hx m
          dsimp only [τ] at hstep
          have hdiv : (seqPrefix x (2 * m + 1)).length / 2 = m := by
            rw [length_seqPrefix]; omega
          have hbuild_eq :
              ∀ (m' : ℕ) (hm' : w.length = 2 * m' + 1) (heq : m' = m),
                natResp τM m' (buildMove w m' hm') = natResp τM m (buildMove w m hw_len) := by
            rintro _ hm' rfl; rfl
          exact hstep.trans (hbuild_eq _ (by rw [hdiv]; exact hw_len) hdiv)
        have hp_move : projPlay p (2 * m + 1) =
            natResp τM m (fun i : Fin (m + 1) ↦ A i.val) := by
          simpa [projPlay, p] using natResp_eq_playAgainstTwo τM A m
        rw [hx_move, hp_move]
        refine (hind m (buildMove w m hw_len) (fun i : Fin (m + 1) ↦ A i.val) ?_).symm
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only [buildMove, A, w]
          split_ifs <;> simp
        · intro i
          dsimp only [buildMove, A]
          by_cases hi : decodeList i.val ∈ fiberTree T x
          · have hai : active w m i := (hact i).mpr hi
            simp [hi, hai]
          · have hai : ¬ active w m i := fun h ↦ hi ((hact i).mp h)
            simp [hi, hai]
        · intro i α hα
          dsimp only [buildMove] at hα
          split_ifs at hα with hai
          cases hα; exact hincH_mem _
        · intro i β hβ
          dsimp only [A] at hβ
          split_ifs at hβ with hi
          cases hβ; exact hE_mem _
        · intro i j α β hij hα hβ
          dsimp only [buildMove] at hα hβ
          split_ifs at hα with hai
          split_ifs at hβ with haj
          cases hα; cases hβ
          have hne : decodeList i.val ≠ decodeList j.val :=
            fun h ↦ hij (Fin.ext (decodeList_injective h))
          rcases kbLT_trichotomous (decodeList i.val) (decodeList j.val) with hlt | heq | hgt
          · exact (hincH_mono (hrank_strict w m i j hai haj hlt)).ne
          · exact absurd heq hne
          · exact (hincH_mono (hrank_strict w m j i haj hai hgt)).ne'
        · intro i j α β α' β' hα hβ hα' hβ'
          dsimp only [buildMove] at hα hβ
          dsimp only [A] at hα' hβ'
          split_ifs at hα with hai
          split_ifs at hβ with haj
          split_ifs at hα' with hi
          split_ifs at hβ' with hj
          cases hα; cases hβ; cases hα'; cases hβ'
          rcases kbLT_trichotomous (decodeList i.val) (decodeList j.val) with hlt | heq | hgt
          · exact ⟨fun _ ↦ hE_mono ⟨_, hi⟩ ⟨_, hj⟩ hlt,
              fun _ ↦ hincH_mono (hrank_strict w m i j hai haj hlt)⟩
          · have hij : i = j := Fin.ext (decodeList_injective heq)
            subst hij
            simp
          · have h1 : incH (rankIdx w m j) < incH (rankIdx w m i) :=
              hincH_mono (hrank_strict w m j i haj hai hgt)
            have h2 : E ⟨decodeList j.val, hj⟩ < E ⟨decodeList i.val, hi⟩ :=
              hE_mono ⟨_, hj⟩ ⟨_, hi⟩ hgt
            exact ⟨fun h ↦ absurd (h.trans h1) (lt_irrefl _),
              fun h ↦ absurd (h.trans h2) (lt_irrefl _)⟩
  have hproj : projPlay p = x := by
    ext n
    have h1 := congrArg (fun l ↦ l[n]?) (hp_proj_pref (n + 1))
    simpa [getElem_seqPrefix] using h1
  have hp_mem : p ∈ martinGameSet T Λ := by
    refine ⟨fun k ↦ ?_, fun i j α β hα hβ hlt ↦ ?_⟩
    · rw [hproj]
      dsimp only [p]
      rw [playAgainstTwo_two_mul]
      dsimp only [A]
      split_ifs with hk <;> simp [hk]
    · dsimp only [p] at hα hβ
      rw [playAgainstTwo_two_mul] at hα hβ
      dsimp only [A] at hα hβ
      split_ifs at hα with hi
      split_ifs at hβ with hj
      cases hα; cases hβ
      exact hE_mono ⟨_, hi⟩ ⟨_, hj⟩ hlt
  exact hτM (followsTwo_playAgainstTwo τM A) hp_mem

end MartinClosedGame

/-! ### Measurable-cardinal branch: normal ultrafilters and Rowbottom's theorem -/

section MeasurableBranch

/-- A `κ`-complete nonprincipal ultrafilter `V` on `κ.ord.ToType` is **normal** if every
regressive function on a `V`-large set is constant on a `V`-large set. -/
def IsNormalUltrafilter {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType) : Prop :=
  (V : Filter κ.ord.ToType).IsKappaComplete κ ∧
  (V : Filter κ.ord.ToType).IsNonprincipal ∧
  ∀ g : κ.ord.ToType → κ.ord.ToType,
    {y | g y < y} ∈ (V : Filter κ.ord.ToType) →
    ∃ a : κ.ord.ToType, {y | g y = a} ∈ (V : Filter κ.ord.ToType)

private lemma mk_Iic_lt_of_isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable)
    (a : κ.ord.ToType) : #(Set.Iic a) < κ := by
  rw [show Set.Iic a = insert a (Set.Iio a) by ext x; simp [le_iff_eq_or_lt]]
  exact Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
    ((Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType κ))
    (Cardinal.one_lt_aleph0.trans hκ.aleph0_lt))

/-- Every measurable cardinal `κ` carries a normal `κ`-complete nonprincipal ultrafilter on
`κ.ord.ToType` (obtained by pushing `U` forward along a `<_U`-minimal unbounded function). -/
theorem exists_normal_ultrafilter_of_isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    ∃ V : Ultrafilter κ.ord.ToType, IsNormalUltrafilter V := by
  obtain ⟨hω, U, hcomp, hnp⟩ := hκ
  let ltMod (f g : κ.ord.ToType → κ.ord.ToType) : Prop :=
    {x | f x < g x} ∈ (U : Filter κ.ord.ToType)
  have hwf : WellFounded ltMod := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
    have hlt_u : #(ULift.{u} ℕ) < κ := by simpa using hω
    have hinter : (⋂ n : ULift.{u} ℕ, {x | c (n.down + 1) x < c n.down x}) ∈
        (U : Filter κ.ord.ToType) := hcomp hlt_u _ fun n ↦ hc n.down
    obtain ⟨x, hx⟩ := U.nonempty_of_mem hinter
    have hdesc : ∀ n : ℕ, c (n + 1) x < c n x := fun n ↦
      Set.mem_iInter.mp hx (ULift.up n)
    exact (wellFounded_iff_isEmpty_descending_chain.mp
      (wellFounded_lt (α := κ.ord.ToType))).false ⟨fun n ↦ c n x, hdesc⟩
  let Unb (f : κ.ord.ToType → κ.ord.ToType) : Prop :=
    ∀ a : κ.ord.ToType, {x | a < f x} ∈ (U : Filter κ.ord.ToType)
  have hid : Unb id := fun a ↦ by
    have hIic : (Set.Iic a)ᶜ ∈ (U : Filter κ.ord.ToType) :=
      hcomp.compl_mem_of_card_lt hnp (mk_Iic_lt_of_isMeasurable ⟨hω, U, hcomp, hnp⟩ a)
    refine Filter.mem_of_superset hIic fun x hx ↦ ?_
    exact not_le.mp (show ¬ x ≤ a from hx)
  let f₀ : κ.ord.ToType → κ.ord.ToType := hwf.min {f | Unb f} ⟨id, hid⟩
  have hf₀_unb : Unb f₀ := hwf.min_mem {f | Unb f} ⟨id, hid⟩
  let V : Ultrafilter κ.ord.ToType := U.map f₀
  refine ⟨V, ?_, ?_, ?_⟩
  · intro ι hι S hS
    have hpre : f₀ ⁻¹' (⋂ i, S i) = ⋂ i, f₀ ⁻¹' S i := Set.preimage_iInter
    change f₀ ⁻¹' (⋂ i, S i) ∈ (U : Filter κ.ord.ToType)
    rw [hpre]
    exact hcomp hι (fun i ↦ f₀ ⁻¹' S i) hS
  · intro a
    change f₀ ⁻¹' ({a}ᶜ) ∈ (U : Filter κ.ord.ToType)
    exact Filter.mem_of_superset (hf₀_unb a) fun x hx hEq ↦ (ne_of_gt hx) hEq
  · intro g hg
    have hlt : ltMod (g ∘ f₀) f₀ := hg
    have hnot_unb : ¬ Unb (g ∘ f₀) := fun hunb ↦
      hwf.not_lt_min {f | Unb f} hunb hlt
    dsimp only [Unb] at hnot_unb
    push Not at hnot_unb
    obtain ⟨b, hb⟩ := hnot_unb
    have hle_V : {y | g y ≤ b} ∈ (V : Filter κ.ord.ToType) := by
      have hcompl : ({x | b < g (f₀ x)})ᶜ ∈ (U : Filter κ.ord.ToType) :=
        Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr hb)
      change f₀ ⁻¹' {y | g y ≤ b} ∈ (U : Filter κ.ord.ToType)
      refine Filter.mem_of_superset hcompl fun x hx ↦ ?_
      exact not_lt.mp (show ¬ b < g (f₀ x) from hx)
    by_contra! hnot
    have hne (a : Set.Iic b) : {y | g y ≠ a.val} ∈ (V : Filter κ.ord.ToType) :=
      Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr (hnot a.val))
    have hinter_V : (⋂ a : Set.Iic b, {y | g y ≠ a.val}) ∈ (V : Filter κ.ord.ToType) := by
      have hpre : f₀ ⁻¹' (⋂ a : Set.Iic b, {y | g y ≠ a.val}) =
          ⋂ a : Set.Iic b, f₀ ⁻¹' {y | g y ≠ a.val} := Set.preimage_iInter
      change f₀ ⁻¹' _ ∈ (U : Filter κ.ord.ToType)
      rw [hpre]
      exact hcomp (mk_Iic_lt_of_isMeasurable ⟨hω, U, hcomp, hnp⟩ b) _ hne
    have hempty : ({y | g y ≤ b} ∩ ⋂ a : Set.Iic b, {y | g y ≠ a.val}) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iic,
        mem_empty_iff_false, iff_false, not_and]
      intro hy hall
      exact hall (g y) hy rfl
    exact V.empty_notMem (hempty ▸ Filter.inter_mem hle_V hinter_V)

/-- Diagonal intersection of a family of sets in a normal ultrafilter belongs to the ultrafilter. -/
lemma diagInter_mem_of_isNormal {κ : Cardinal.{u}} {V : Ultrafilter κ.ord.ToType}
    (hV : IsNormalUltrafilter V) (A : κ.ord.ToType → Set κ.ord.ToType)
    (hA : ∀ a, A a ∈ (V : Filter κ.ord.ToType)) :
    {y : κ.ord.ToType | ∀ a < y, y ∈ A a} ∈ (V : Filter κ.ord.ToType) := by
  classical
  by_contra hnot
  have hcompl : {y : κ.ord.ToType | ∃ a < y, y ∉ A a} ∈ (V : Filter κ.ord.ToType) := by
    have hc : ({y : κ.ord.ToType | ∀ a < y, y ∈ A a})ᶜ ∈ (V : Filter κ.ord.ToType) :=
      Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    refine Filter.mem_of_superset hc fun y hy ↦ ?_
    simpa [not_forall] using hy
  let g : κ.ord.ToType → κ.ord.ToType := fun y ↦
    if h : ∃ a < y, y ∉ A a then h.choose else y
  have hreg : {y | g y < y} ∈ (V : Filter κ.ord.ToType) :=
    Filter.mem_of_superset hcompl fun y hy ↦ by
      have hy' : ∃ a < y, y ∉ A a := hy
      change g y < y
      dsimp only [g]; rw [dite_eq_left hy']; exact hy'.choose_spec.1
  obtain ⟨a₀, ha₀⟩ := hV.2.2 g hreg
  have hinter : ({y | g y = a₀} ∩ {y | ∃ a < y, y ∉ A a} ∩ A a₀) ∈ (V : Filter κ.ord.ToType) :=
    Filter.inter_mem (Filter.inter_mem ha₀ hcompl) (hA a₀)
  obtain ⟨y, ⟨hyg, hyc⟩, hya⟩ := V.nonempty_of_mem hinter
  have hyc' : ∃ a < y, y ∉ A a := hyc
  have hnotmem : y ∉ A (g y) := by
    dsimp only [g]; rw [dite_eq_left hyc']; exact hyc'.choose_spec.2
  rw [hyg] at hnotmem
  exact hnotmem hya

/-- **Rowbottom's Partition Theorem** for `ℕ`-colorings of strictly increasing `n`-tuples below
a measurable cardinal `κ` equipped with a normal ultrafilter `V`. -/
theorem rowbottom_nat_of_normal {κ : Cardinal.{u}} (hω : ℵ₀ < κ)
    {V : Ultrafilter κ.ord.ToType} (hV : IsNormalUltrafilter V) :
    ∀ (n : ℕ) (c : {t : Fin n → κ.ord.ToType // StrictMono t} → ℕ),
      ∃ (H : Set κ.ord.ToType) (val : ℕ),
        H ∈ (V : Filter κ.ord.ToType) ∧
        ∀ (t : Fin n → κ.ord.ToType) (ht : StrictMono t),
          (∀ i, t i ∈ H) → c ⟨t, ht⟩ = val := by
  classical
  intro n
  induction n with
  | zero =>
    intro c
    refine ⟨Set.univ, c ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, Filter.univ_mem, fun t ht _ ↦ ?_⟩
    congr 1
    exact Subtype.ext (funext fun i ↦ Fin.elim0 i)
  | succ n ih =>
    intro c
    let cSlice (a : κ.ord.ToType) : {s : Fin n → κ.ord.ToType // StrictMono s} → ℕ := fun s ↦
      if h : ∀ i : Fin n, a < s.val i then
        c ⟨Fin.cons a s.val, by
          intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun j' _ ↦ h j') j
          · refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero _))
              (fun j' h' ↦ s.property (Fin.succ_lt_succ_iff.mp h')) j⟩
      else 0
    choose Ha vala hHa_mem hHa_hom using fun a ↦ ih (cSlice a)
    have hcov : (⋃ v : ULift.{u} ℕ, {a : κ.ord.ToType | vala a = v.down}) = Set.univ := by
      ext a
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨ULift.up (vala a), rfl⟩
    have hlt_u : #(ULift.{u} ℕ) < κ := by simpa using hω
    obtain ⟨⟨val⟩, hval_mem⟩ :=
      Filter.IsKappaComplete.exists_mem_of_iUnion_eq_univ hV.1 hlt_u hcov
    let H : Set κ.ord.ToType :=
      {a | vala a = val} ∩ {y | ∀ a < y, y ∈ Ha a}
    refine ⟨H, val, Filter.inter_mem hval_mem (diagInter_mem_of_isNormal hV Ha hHa_mem), ?_⟩
    intro t ht htH
    let a := t 0
    let s : Fin n → κ.ord.ToType := fun i ↦ t i.succ
    have hs_mono : StrictMono s := fun i j hij ↦ ht (Fin.succ_lt_succ_iff.mpr hij)
    have ha_lt : ∀ i : Fin n, a < s i := fun i ↦ ht (Fin.succ_pos i)
    have hs_mem : ∀ i : Fin n, s i ∈ Ha a := fun i ↦ (htH i.succ).2 a (ha_lt i)
    have hcons : Fin.cons a s = t := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    have h1 := hHa_hom a s hs_mono hs_mem
    dsimp only [cSlice] at h1
    rw [dite_eq_left ha_lt] at h1
    have h2 : vala a = val := (htH 0).1
    rw [← h2, ← h1]
    congr 1
    exact Subtype.ext hcons.symm

private lemma aleph0_lt_mk_of_mem_normal {κ : Cardinal.{u}} (hω : ℵ₀ < κ)
    {V : Ultrafilter κ.ord.ToType} (hV : IsNormalUltrafilter V)
    {H : Set κ.ord.ToType} (hH : H ∈ (V : Filter κ.ord.ToType)) :
    (ℵ₀ : Cardinal.{u}) < #H := by
  by_contra hnot
  have hle : #H ≤ ℵ₀ := not_lt.mp hnot
  have hcompl : Hᶜ ∈ (V : Filter κ.ord.ToType) :=
    Filter.IsKappaComplete.compl_mem_of_card_lt hV.1 hV.2.1 (hle.trans_lt hω)
  exact V.empty_notMem ((Set.inter_compl_self H) ▸ Filter.inter_mem hH hcompl)

/-- Given any Player II strategy `τM` on `MartinMove κ.ord.ToType` and a normal ultrafilter `V`,
there exists `H ∈ V` on which `τM` is order-indiscernible. -/
theorem exists_mem_normal_isOrderIndiscernible {κ : Cardinal.{u}} (hω : ℵ₀ < κ)
    {V : Ultrafilter κ.ord.ToType} (hV : IsNormalUltrafilter V)
    (τM : PlayerTwoStrategy (MartinMove κ.ord.ToType)) :
    ∃ H : Set κ.ord.ToType, H ∈ (V : Filter κ.ord.ToType) ∧ IsOrderIndiscernible τM H := by
  classical
  let Template : Type 0 :=
    Σ (m : ℕ) (xs : Fin (m + 1) → ℕ) (mask : Fin (m + 1) → Bool) (k : ℕ),
      {i : Fin (m + 1) // mask i = true} ≃ Fin k
  have hTemplate_countable : Countable Template := inferInstance
  let mkMoves (tpl : Template) (t : Fin tpl.2.2.2.1 → κ.ord.ToType) :
      Fin (tpl.1 + 1) → MartinMove κ.ord.ToType :=
    fun i ↦
      ⟨tpl.2.1 i,
        if hi : tpl.2.2.1 i = true then some (t (tpl.2.2.2.2 ⟨i, hi⟩)) else none⟩
  let color (tpl : Template) (t : {t : Fin tpl.2.2.2.1 → κ.ord.ToType // StrictMono t}) : ℕ :=
    natResp τM tpl.1 (mkMoves tpl t.val)
  choose Htpl valtpl hHtpl_mem hHtpl_hom using fun tpl : Template ↦
    rowbottom_nat_of_normal hω hV tpl.2.2.2.1 (color tpl)
  have hlt_tpl : #(ULift.{u} Template) < κ := by
    have hle : #(ULift.{u} Template) ≤ ℵ₀ := by
      rw [Cardinal.mk_uLift]
      exact (Cardinal.lift_le.mpr (@Cardinal.mk_le_aleph0 Template hTemplate_countable)).trans_eq
        (by simp)
    exact hle.trans_lt hω
  let H : Set κ.ord.ToType := ⋂ tpl : ULift.{u} Template, Htpl tpl.down
  have hH_mem : H ∈ (V : Filter κ.ord.ToType) :=
    hV.1 hlt_tpl (fun tpl : ULift.{u} Template ↦ Htpl tpl.down) fun tpl ↦ hHtpl_mem tpl.down
  refine ⟨H, hH_mem, fun m a b hab ↦ ?_⟩
  rcases hab with ⟨hnat, hisSome, haH, hbH, hainj, hord⟩
  let xs : Fin (m + 1) → ℕ := fun i ↦ (a i).nat
  let mask : Fin (m + 1) → Bool := fun i ↦ (a i).ord.isSome
  let Active := {i : Fin (m + 1) // mask i = true}
  let aVal (i : Active) : κ.ord.ToType := (a i.val).ord.get i.property
  let bVal (i : Active) : κ.ord.ToType :=
    (b i.val).ord.get ((hisSome i.val).symm.trans i.property)
  have haVal_inj : Injective aVal := by
    intro i j hij
    by_contra hne
    have h1 : (a i.val).ord = some (aVal i) := (Option.some_get i.property).symm
    have h2 : (a j.val).ord = some (aVal j) := (Option.some_get j.property).symm
    exact hainj i.val j.val (aVal i) (aVal j) (fun h ↦ hne (Subtype.ext h)) h1 h2 hij
  let k : ℕ := Fintype.card Active
  have hlt_card (i : Active) : (Finset.univ.filter fun j : Active ↦ aVal j < aVal i).card < k := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hi : i ∈ Finset.univ.filter fun j : Active ↦ aVal j < aVal i := by
      rw [heq]; exact Finset.mem_univ i
    exact (lt_irrefl (aVal i)) (Finset.mem_filter.mp hi).2
  let rankA (i : Active) : Fin k :=
    ⟨(Finset.univ.filter fun j : Active ↦ aVal j < aVal i).card, hlt_card i⟩
  have hrankA_mono : ∀ i j : Active, aVal i < aVal j → rankA i < rankA j := by
    intro i j hij
    refine Fin.mk_lt_mk.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.trans hij
    · intro heq
      have hi : i ∈ Finset.univ.filter fun r : Active ↦ aVal r < aVal j := by
        simp [hij]
      rw [← heq] at hi
      exact lt_irrefl (aVal i) (Finset.mem_filter.mp hi).2
  have hrankA_inj : Injective rankA := by
    intro i j hij
    rcases lt_trichotomy (aVal i) (aVal j) with hlt | heq | hgt
    · exact absurd (hij ▸ hrankA_mono i j hlt) (lt_irrefl _)
    · exact haVal_inj heq
    · exact absurd (hij ▸ hrankA_mono j i hgt) (lt_irrefl _)
  have hrankA_bij : Bijective rankA := by
    have hcard : Fintype.card Active = Fintype.card (Fin k) := by simp [k]
    exact (Fintype.bijective_iff_injective_and_card rankA).mpr ⟨hrankA_inj, hcard⟩
  let perm : Active ≃ Fin k := Equiv.ofBijective rankA hrankA_bij
  let ta : Fin k → κ.ord.ToType := fun r ↦ aVal (perm.symm r)
  let tb : Fin k → κ.ord.ToType := fun r ↦ bVal (perm.symm r)
  have hta_mono : StrictMono ta := by
    intro r₁ r₂ hr
    rcases lt_trichotomy (ta r₁) (ta r₂) with hlt | heq | hgt
    · exact hlt
    · exact absurd (perm.symm.injective (haVal_inj heq)) hr.ne
    · have h1 : rankA (perm.symm r₂) < rankA (perm.symm r₁) := hrankA_mono _ _ hgt
      have hp1 : rankA (perm.symm r₁) = r₁ := perm.apply_symm_apply r₁
      have hp2 : rankA (perm.symm r₂) = r₂ := perm.apply_symm_apply r₂
      rw [hp1, hp2] at h1
      exact absurd (hr.trans h1) (lt_irrefl _)
  have htb_mono : StrictMono tb := fun r₁ r₂ hr ↦ by
    have h1 : ta r₁ < ta r₂ := hta_mono hr
    have ha1 : (a (perm.symm r₁).val).ord = some (ta r₁) :=
      (Option.some_get (perm.symm r₁).property).symm
    have ha2 : (a (perm.symm r₂).val).ord = some (ta r₂) :=
      (Option.some_get (perm.symm r₂).property).symm
    have hb1 : (b (perm.symm r₁).val).ord = some (tb r₁) :=
      (Option.some_get ((hisSome _).symm.trans (perm.symm r₁).property)).symm
    have hb2 : (b (perm.symm r₂).val).ord = some (tb r₂) :=
      (Option.some_get ((hisSome _).symm.trans (perm.symm r₂).property)).symm
    exact (hord _ _ _ _ _ _ ha1 ha2 hb1 hb2).mp h1
  let tpl : Template := ⟨m, xs, mask, k, perm⟩
  have hta_H (r : Fin k) : ta r ∈ Htpl tpl :=
    Set.mem_iInter.mp (haH (perm.symm r).val (ta r) (Option.some_get (perm.symm r).property).symm)
      (ULift.up tpl)
  have htb_H (r : Fin k) : tb r ∈ Htpl tpl :=
    Set.mem_iInter.mp
      (hbH (perm.symm r).val (tb r) (Option.some_get ((hisSome _).symm.trans
          (perm.symm r).property)).symm)
      (ULift.up tpl)
  have ha_eq : a = mkMoves tpl ta := by
    funext i
    apply MartinMove.ext
    · rfl
    · dsimp only [mkMoves, tpl, ta]
      by_cases hi : mask i = true
      · rw [dite_eq_left hi, Equiv.symm_apply_apply]
        exact (Option.some_get hi).symm
      · rw [dite_eq_right hi]
        exact Option.eq_none_iff_forall_ne_some.mpr fun α hα ↦
          hi (by simp [mask, hα])
  have hb_eq : b = mkMoves tpl tb := by
    funext i
    apply MartinMove.ext
    · exact (hnat i).symm
    · dsimp only [mkMoves, tpl, tb]
      by_cases hi : mask i = true
      · rw [dite_eq_left hi, Equiv.symm_apply_apply]
        exact (Option.some_get ((hisSome i).symm.trans hi)).symm
      · rw [dite_eq_right hi]
        exact Option.eq_none_iff_forall_ne_some.mpr fun β hβ ↦
          hi ((hisSome i).trans (by simp [hβ]))
  rw [ha_eq, hb_eq]
  exact (hHtpl_hom tpl ta hta_mono hta_H).trans (hHtpl_hom tpl tb htb_mono htb_H).symm

/-- **Martin's Analytic Determinacy from a Measurable Cardinal**: if there exists a measurable
cardinal `κ`, then every $\boldsymbol{\Sigma}^1_1$ subset of `ℕ → ℕ` is determined. -/
theorem isDetermined_isProjectiveSigma_one_of_isMeasurable_core.{v}
    {κ : Cardinal.{v}} (hκ : κ.IsMeasurable) {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    IsDetermined A := by
  have hPi : ∀ B : Set (ℕ → ℕ), IsProjectivePi 1 B → IsDetermined B := by
    intro B hB
    have hBc : IsProjectiveSigma 1 Bᶜ := hB
    obtain ⟨T, hT⟩ := exists_tree_compl_eq_setOf_isWellFounded_fiberTree hBc
    rw [compl_compl] at hT
    rw [hT]
    rcases isDetermined_martinGameSet T κ.ord.ToType with ⟨σM, hσM⟩ | ⟨τM, hτM⟩
    · exact Or.inl (exists_isWinningOne_fiberTree_of_martinGame hσM)
    · obtain ⟨V, hV⟩ := exists_normal_ultrafilter_of_isMeasurable hκ
      obtain ⟨H, hH_mem, hH_ind⟩ := exists_mem_normal_isOrderIndiscernible hκ.aleph0_lt hV τM
      have hH_card := aleph0_lt_mk_of_mem_normal hκ.aleph0_lt hV hH_mem
      exact Or.inr (exists_isWinningTwo_fiberTree_of_indiscernible hτM hH_card hH_ind)
  exact (forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma 1).mp hPi A hA

end MeasurableBranch

end Descriptive
