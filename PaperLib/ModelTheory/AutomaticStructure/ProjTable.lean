module

public import PaperLib.ModelTheory.AutomaticStructure.TableCompiler

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Projection Tables for Synchronous Finite Automata

This module constructs explicit primitive-recursive transition tables (`FinDFA.TableTuple`) for
existential coordinate projection of synchronous finite-automaton relations over `Fin a`:

1. **Last-coordinate projection table** (`FinDFA.projLastTable`): given a base-`a` domain table `D`
   and an `(a + 1) ^ (n + 1)`-letter table `M`, computes a bitmask powerset determinization over
   `2 ^ (D.1 * 2 * M.1)` states together with a `D.1 * M.1`-step bounded backward reachability table
   for padded `Fin.snoc (fun _ ↦ none) (some y)` tails, intersected with
   `FinDFA.validDomainTable D a n` to match `FinDFA.projLastConv`.
2. **Block-prefix projection table** (`FinDFA.projPrefixTable`): iterates `FinDFA.projLastTable`
   over the trailing `m` coordinates from arity `n + m` down to arity `n`, preserving
   `FinDFA.IsTableCode`, soundness against `FinDFA.evalTable`, and primitive recursiveness.

## Main declarations

* `FinDFA.projNFATable`, `FinDFA.projLastTable`, `FinDFA.projLastTable_def`,
  `FinDFA.isTableCode_projLastTable`, `FinDFA.projLastTable_evalTable`,
  `FinDFA.primrec_projLastTable`: primitive-recursive last-coordinate projection table,
  table-code invariant, and evaluation soundness.
* `FinDFA.projPrefixTable`, `FinDFA.projPrefixTable_def`, `FinDFA.projPrefixTable_zero`,
  `FinDFA.projPrefixTable_succ`, `FinDFA.isTableCode_projPrefixTable`,
  `FinDFA.projPrefixTable_evalTable`, `FinDFA.primrec_projPrefixTable`: iterated `m`-coordinate
  projection table, table-code invariant, and evaluation soundness.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FinDFA

section Helpers

private lemma mul_add_div_lt {x y B : ℕ} (hy : y < B) : (x * B + y) / B = x := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le y) hy
  rw [Nat.add_comm, Nat.mul_comm x B, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hy,
    Nat.zero_add]

private lemma mul_add_mod_lt {x y B : ℕ} (hy : y < B) : (x * B + y) % B = y := by
  rw [Nat.add_comm, Nat.mul_comm x B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

private lemma mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have hmul : a * B + B ≤ A * B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha
  omega

private lemma foldl_tblStep_lt {k : ℕ} {M : TableTuple} (hM : IsTableCode k M) {q : ℕ}
    (hq : q < M.1) {w : List ℕ} (hw : ∀ c ∈ w, c < k) :
    w.foldl (tblStep M) q < M.1 := by
  induction w generalizing q with
  | nil => exact hq
  | cons c w ih =>
    exact ih (tblStep_lt_of_isTableCode hM hq (hw c List.mem_cons_self))
      fun x hx ↦ hw x (List.mem_cons_of_mem c hx)

private lemma list_any_eq_foldl {α : Type*} (l : List α) (p : α → Bool) :
    l.any p = l.foldl (fun acc x ↦ acc || p x) false := by
  have h : ∀ b, l.foldl (fun acc x ↦ acc || p x) b = (b || l.any p) := by
    induction l with
    | nil => intro b; simp
    | cons _ _ ih => intro b; simp [List.foldl_cons, ih, Bool.or_assoc]
  simpa using (h false).symm

private lemma primrec_list_any_range {α : Type*} [Primcodable α]
    {n : α → ℕ} (hn : Primrec n) {p : α → ℕ → Bool} (hp : Primrec₂ p) :
    Primrec fun x : α ↦ (List.range (n x)).any (p x) :=
  (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun x ↦
    (list_any_eq_foldl (List.range (n x)) (p x)).symm

private lemma primrec_tblStep_of {α : Type*} [Primcodable α]
    {M : α → TableTuple} {q c : α → ℕ} (hM : Primrec M) (hq : Primrec q) (hc : Primrec c) :
    Primrec fun x : α ↦ tblStep (M x) (q x) (c x) :=
  primrec_tblStep.comp ((hM.pair hq).pair hc)

private lemma primrec_tblAcc_of {α : Type*} [Primcodable α]
    {M : α → TableTuple} {q : α → ℕ} (hM : Primrec M) (hq : Primrec q) :
    Primrec fun x : α ↦ tblAcc (M x) (q x) :=
  primrec₂_tblAcc.comp hM hq

private def bitMaskFold (f : ℕ → Bool) (l : List ℕ) (init : ℕ) : ℕ :=
  l.foldl (fun acc i ↦ if f i then Nat.bitwise or acc (2 ^ i) else acc) init

private lemma bitMaskFold_lt {f : ℕ → Bool} {l : List ℕ} {N init : ℕ}
    (hinit : init < 2 ^ N) (hl : ∀ i ∈ l, i < N) :
    bitMaskFold f l init < 2 ^ N := by
  induction l generalizing init with
  | nil => exact hinit
  | cons i l ih =>
    dsimp only [bitMaskFold] at ih ⊢
    rw [List.foldl_cons]
    apply ih
    · split_ifs with hfi
      · exact Nat.bitwise_lt_two_pow hinit
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (hl i List.mem_cons_self))
      · exact hinit
    · exact fun j hj ↦ hl j (List.mem_cons_of_mem i hj)

private lemma testBit_bitMaskFold (f : ℕ → Bool) (l : List ℕ) (init j : ℕ) :
    (bitMaskFold f l init).testBit j =
      (init.testBit j || l.any fun i ↦ f i && decide (i = j)) := by
  induction l generalizing init with
  | nil => simp [bitMaskFold]
  | cons i l ih =>
    dsimp only [bitMaskFold] at ih ⊢
    rw [List.foldl_cons, ih]
    have hstep : (if f i = true then Nat.bitwise or init (2 ^ i) else init).testBit j =
        (init.testBit j || (f i && decide (i = j))) := by
      cases hfi : f i
      · simp
      · simp [Nat.testBit_bitwise (f := or) rfl, Nat.testBit_two_pow]
    rw [hstep, List.any_cons, Bool.or_assoc]

private lemma testBit_bitMaskFold_range (f : ℕ → Bool) (N j : ℕ) :
    (bitMaskFold f (List.range N) 0).testBit j = true ↔ j < N ∧ f j = true := by
  rw [testBit_bitMaskFold, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hfi, hij⟩ ↦ hij ▸ ⟨hi, hfi⟩, fun ⟨hj, hfj⟩ ↦ ⟨j, hj, hfj, rfl⟩⟩

private lemma primrec_bitMaskFold_of {α : Type*} [Primcodable α]
    {N : α → ℕ} (hN : Primrec N) {f : α → ℕ → Bool} (hf : Primrec₂ f) :
    Primrec fun x : α ↦ bitMaskFold (f x) (List.range (N x)) 0 :=
  Primrec.list_foldl (Primrec.list_range.comp hN) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.const true))
      ((Primrec.nat_bitwise or rfl).to₂.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)).to₂

end Helpers

section TailReachability

private def tailInit (D M : TableTuple) : List Bool :=
  (List.range (D.1 * M.1)).map fun p ↦ tblAcc D (p / M.1) && tblAcc M (p % M.1)

private def tailStep (D M : TableTuple) (a n : ℕ) (cur : List Bool) : List Bool :=
  (List.range (D.1 * M.1)).map fun p ↦
    cur.getD p false || (List.range a).any fun y ↦
      cur.getD (tblStep D (p / M.1) y * M.1 +
        tblStep M (p % M.1) (((a + 1) ^ n - 1) * (a + 1) + y)) false

private def tailIter (D M : TableTuple) (a n r : ℕ) : List Bool :=
  Nat.rec (tailInit D M) (fun _ cur ↦ tailStep D M a n cur) r

private def tailReachList (D M : TableTuple) (a n : ℕ) : List Bool :=
  tailIter D M a n (D.1 * M.1)

private lemma tailPadLetter_lt (a n y : ℕ) (hy : y < a) :
    ((a + 1) ^ n - 1) * (a + 1) + y < (a + 1) ^ (n + 1) := by
  have hpow : 1 ≤ (a + 1) ^ n := Nat.one_le_pow n (a + 1) (Nat.succ_pos a)
  rw [pow_succ]
  have hmul : ((a + 1) ^ n - 1) * (a + 1) + (a + 1) = (a + 1) ^ n * (a + 1) := by
    have h1 : ((a + 1) ^ n - 1 + 1) * (a + 1) = ((a + 1) ^ n - 1) * (a + 1) + (a + 1) := by
      rw [Nat.add_mul, one_mul]
    rw [Nat.sub_add_cancel hpow] at h1
    exact h1.symm
  omega

private lemma tailIter_length (D M : TableTuple) (a n r : ℕ) :
    (tailIter D M a n r).length = D.1 * M.1 := by
  cases r with
  | zero => simp [tailIter, tailInit]
  | succ _ => simp [tailIter, tailStep]

private lemma tailIter_getD_iff {D M : TableTuple} {a n : ℕ}
    (hD : IsTableCode a D) (hM : IsTableCode ((a + 1) ^ (n + 1)) M) :
    ∀ (r : ℕ) {qD qM : ℕ}, qD < D.1 → qM < M.1 →
      ((tailIter D M a n r).getD (qD * M.1 + qM) false = true ↔
        ∃ u₂ : List (Fin a), u₂.length ≤ r ∧
          tblAcc D ((u₂.map Fin.val).foldl (tblStep D) qD) = true ∧
          tblAcc M ((u₂.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val).foldl (tblStep M) qM) =
            true)
  | 0, qD, qM, hqD, hqM => by
    have hp : qD * M.1 + qM < D.1 * M.1 := mul_add_lt hqD hqM
    have hinit : (tailIter D M a n 0).getD (qD * M.1 + qM) false =
        (tblAcc D qD && tblAcc M qM) := by
      change (tailInit D M).getD (qD * M.1 + qM) false = _
      dsimp only [tailInit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
        Option.map_some, Option.getD_some, mul_add_div_lt hqM, mul_add_mod_lt hqM]
    rw [hinit, Bool.and_eq_true]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨[], Nat.zero_le 0, h₁, h₂⟩, fun ⟨u₂, hu, h₁, h₂⟩ ↦ by
      obtain rfl : u₂ = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hu)
      exact ⟨h₁, h₂⟩⟩
  | r + 1, qD, qM, hqD, hqM => by
    have hp : qD * M.1 + qM < D.1 * M.1 := mul_add_lt hqD hqM
    have hstep : (tailStep D M a n (tailIter D M a n r)).getD (qD * M.1 + qM) false =
        ((tailIter D M a n r).getD (qD * M.1 + qM) false ||
          (List.range a).any fun y ↦
            (tailIter D M a n r).getD (tblStep D qD y * M.1 +
              tblStep M qM (((a + 1) ^ n - 1) * (a + 1) + y)) false) := by
      dsimp only [tailStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
        Option.map_some, Option.getD_some, mul_add_div_lt hqM, mul_add_mod_lt hqM]
    change (tailStep D M a n (tailIter D M a n r)).getD (qD * M.1 + qM) false = true ↔ _
    rw [hstep, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_range]
    rw [tailIter_getD_iff hD hM r hqD hqM]
    constructor
    · rintro (⟨u₂, hlen, haccD, haccM⟩ | ⟨y, hy, hyReach⟩)
      · exact ⟨u₂, Nat.le_succ_of_le hlen, haccD, haccM⟩
      · have hqD' : tblStep D qD y < D.1 := tblStep_lt_of_isTableCode hD hqD hy
        have hqM' : tblStep M qM (((a + 1) ^ n - 1) * (a + 1) + y) < M.1 :=
          tblStep_lt_of_isTableCode hM hqM (tailPadLetter_lt a n y hy)
        obtain ⟨u₂, hlen, haccD, haccM⟩ := (tailIter_getD_iff hD hM r hqD' hqM').mp hyReach
        exact ⟨⟨y, hy⟩ :: u₂, Nat.succ_le_succ hlen, by simpa using haccD, by simpa using haccM⟩
    · rintro ⟨_ | ⟨y, u₂⟩, hlen, haccD, haccM⟩
      · exact Or.inl ⟨[], Nat.zero_le r, haccD, haccM⟩
      · refine Or.inr ⟨y.val, y.isLt, ?_⟩
        have hqD' : tblStep D qD y.val < D.1 := tblStep_lt_of_isTableCode hD hqD y.isLt
        have hqM' : tblStep M qM (((a + 1) ^ n - 1) * (a + 1) + y.val) < M.1 :=
          tblStep_lt_of_isTableCode hM hqM (tailPadLetter_lt a n y.val y.isLt)
        rw [tailIter_getD_iff hD hM r hqD' hqM']
        exact ⟨u₂, Nat.le_of_succ_le_succ hlen, by simpa using haccD, by simpa using haccM⟩

private lemma exists_short_tail_of_exists {D M : TableTuple} {a n : ℕ}
    (hD : IsTableCode a D) (hM : IsTableCode ((a + 1) ^ (n + 1)) M) :
    ∀ (L : ℕ) (u₂ : List (Fin a)), u₂.length = L → ∀ {qD qM : ℕ}, qD < D.1 → qM < M.1 →
      tblAcc D ((u₂.map Fin.val).foldl (tblStep D) qD) = true →
      tblAcc M ((u₂.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val).foldl (tblStep M) qM) =
        true →
      ∃ u₂' : List (Fin a), u₂'.length < D.1 * M.1 ∧
        tblAcc D ((u₂'.map Fin.val).foldl (tblStep D) qD) = true ∧
        tblAcc M ((u₂'.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val).foldl (tblStep M) qM) =
          true := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    rintro u₂ rfl qD qM hqD hqM haccD haccM
    by_cases hshort : u₂.length < D.1 * M.1
    · exact ⟨u₂, hshort, haccD, haccM⟩
    · let g (y : Fin a) : ℕ := ((a + 1) ^ n - 1) * (a + 1) + y.val
      let stateAt (k : Fin (u₂.length + 1)) : Fin D.1 × Fin M.1 :=
        (⟨((u₂.take k.val).map Fin.val).foldl (tblStep D) qD,
            foldl_tblStep_lt hD hqD fun c hc ↦ by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc; exact y.isLt⟩,
          ⟨((u₂.take k.val).map g).foldl (tblStep M) qM,
            foldl_tblStep_lt hM hqM fun c hc ↦ by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc; exact tailPadLetter_lt a n y.val y.isLt⟩)
      have hcard : Fintype.card (Fin D.1 × Fin M.1) < Fintype.card (Fin (u₂.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; omega
      obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt stateAt hcard
      have hcut : ∀ k₁ k₂ : Fin (u₂.length + 1), k₁.val < k₂.val → stateAt k₁ = stateAt k₂ →
          ∃ u₂' : List (Fin a), u₂'.length < D.1 * M.1 ∧
            tblAcc D ((u₂'.map Fin.val).foldl (tblStep D) qD) = true ∧
            tblAcc M ((u₂'.map g).foldl (tblStep M) qM) = true := by
        intro k₁ k₂ hlt heq'
        let u₂' := u₂.take k₁.val ++ u₂.drop k₂.val
        have hlen' : u₂'.length < u₂.length := by
          have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
          simp only [u₂', List.length_append, List.length_take, List.length_drop]
          omega
        have hstateD : ((u₂.take k₁.val).map Fin.val).foldl (tblStep D) qD =
            ((u₂.take k₂.val).map Fin.val).foldl (tblStep D) qD :=
          congrArg (fun p ↦ p.1.val) heq'
        have hstateM : ((u₂.take k₁.val).map g).foldl (tblStep M) qM =
            ((u₂.take k₂.val).map g).foldl (tblStep M) qM :=
          congrArg (fun p ↦ p.2.val) heq'
        have hD' : ((u₂'.map Fin.val).foldl (tblStep D) qD) =
            ((u₂.map Fin.val).foldl (tblStep D) qD) := by
          simp only [u₂', List.map_append, List.foldl_append, hstateD]
          rw [← List.foldl_append, ← List.map_append, List.take_append_drop]
        have hM' : ((u₂'.map g).foldl (tblStep M) qM) =
            ((u₂.map g).foldl (tblStep M) qM) := by
          simp only [u₂', List.map_append, List.foldl_append, hstateM]
          rw [← List.foldl_append, ← List.map_append, List.take_append_drop]
        exact ih u₂'.length hlen' u₂' rfl hqD hqM (hD'.symm ▸ haccD) (hM'.symm ▸ haccM)
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
      · exact hcut k₁ k₂ hlt heq
      · exact hcut k₂ k₁ hlt heq.symm

private lemma tailReachList_getD_iff {D M : TableTuple} {a n : ℕ}
    (hD : IsTableCode a D) (hM : IsTableCode ((a + 1) ^ (n + 1)) M)
    {qD qM : ℕ} (hqD : qD < D.1) (hqM : qM < M.1) :
    (tailReachList D M a n).getD (qD * M.1 + qM) false = true ↔
      ∃ u₂ : List (Fin a),
        tblAcc D ((u₂.map Fin.val).foldl (tblStep D) qD) = true ∧
        tblAcc M ((u₂.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val).foldl (tblStep M) qM) =
          true := by
  rw [tailReachList, tailIter_getD_iff hD hM (D.1 * M.1) hqD hqM]
  refine ⟨fun ⟨u₂, _, haccD, haccM⟩ ↦ ⟨u₂, haccD, haccM⟩, fun ⟨u₂, haccD, haccM⟩ ↦ ?_⟩
  obtain ⟨u₂', hlen', h₁, h₂⟩ :=
    exists_short_tail_of_exists hD hM u₂.length u₂ rfl hqD hqM haccD haccM
  exact ⟨u₂', hlen'.le, h₁, h₂⟩

private lemma primrec_tailInit_of {α : Type*} [Primcodable α]
    {D M : α → TableTuple} (hD : Primrec D) (hM : Primrec M) :
    Primrec fun x : α ↦ tailInit (D x) (M x) := by
  have hK : Primrec fun x : α ↦ (D x).1 * (M x).1 :=
    Primrec.nat_mul.comp (Primrec.fst.comp hD) (Primrec.fst.comp hM)
  have hm1 : Primrec fun y : α × ℕ ↦ (M y.1).1 := Primrec.fst.comp (hM.comp Primrec.fst)
  exact Primrec.list_map (Primrec.list_range.comp hK)
    (Primrec.and.comp
      (primrec_tblAcc_of (hD.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd hm1))
      (primrec_tblAcc_of (hM.comp Primrec.fst) (Primrec.nat_mod.comp Primrec.snd hm1))).to₂

private lemma primrec_tailStep_of {α : Type*} [Primcodable α]
    {D M : α → TableTuple} {a n : α → ℕ} {cur : α → List Bool}
    (hD : Primrec D) (hM : Primrec M) (ha : Primrec a) (hn : Primrec n) (hcur : Primrec cur) :
    Primrec fun x : α ↦ tailStep (D x) (M x) (a x) (n x) (cur x) := by
  have hK : Primrec fun x : α ↦ (D x).1 * (M x).1 :=
    Primrec.nat_mul.comp (Primrec.fst.comp hD) (Primrec.fst.comp hM)
  have hcurP : Primrec fun z : α × ℕ ↦ (cur z.1).getD z.2 false :=
    (Primrec.list_getD false).comp (hcur.comp Primrec.fst) Primrec.snd
  have hnextIdx : Primrec fun r : (α × ℕ) × ℕ ↦
      tblStep (D r.1.1) (r.1.2 / (M r.1.1).1) r.2 * (M r.1.1).1 +
        tblStep (M r.1.1) (r.1.2 % (M r.1.1).1)
          (((a r.1.1 + 1) ^ n r.1.1 - 1) * (a r.1.1 + 1) + r.2) := by
    let R := (α × ℕ) × ℕ
    have rD : Primrec fun r : R ↦ D r.1.1 := hD.comp (Primrec.fst.comp Primrec.fst)
    have rM : Primrec fun r : R ↦ M r.1.1 := hM.comp (Primrec.fst.comp Primrec.fst)
    have rM1 : Primrec fun r : R ↦ (M r.1.1).1 := Primrec.fst.comp rM
    have ra : Primrec fun r : R ↦ a r.1.1 := ha.comp (Primrec.fst.comp Primrec.fst)
    have rn : Primrec fun r : R ↦ n r.1.1 := hn.comp (Primrec.fst.comp Primrec.fst)
    have rp : Primrec fun r : R ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    have hpow := Primrec.nat_pow.comp (Primrec.succ.comp ra) rn
    have hpad := Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_sub.comp hpow (Primrec.const 1)) (Primrec.succ.comp ra))
      Primrec.snd
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_tblStep_of rD (Primrec.nat_div.comp rp rM1) Primrec.snd) rM1)
      (primrec_tblStep_of rM (Primrec.nat_mod.comp rp rM1) hpad)
  have hany : Primrec fun z : α × ℕ ↦ (List.range (a z.1)).any fun y ↦
      (cur z.1).getD (tblStep (D z.1) (z.2 / (M z.1).1) y * (M z.1).1 +
        tblStep (M z.1) (z.2 % (M z.1).1) (((a z.1 + 1) ^ n z.1 - 1) * (a z.1 + 1) + y))
        false :=
    primrec_list_any_range (ha.comp Primrec.fst)
      ((Primrec.list_getD false).comp (hcur.comp (Primrec.fst.comp Primrec.fst)) hnextIdx).to₂
  exact Primrec.list_map (Primrec.list_range.comp hK) (Primrec.or.comp hcurP hany).to₂

private lemma primrec_tailReachList :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦
      tailReachList p.1.1 p.2.2 p.1.2 p.2.1 := by
  let P := (TableTuple × ℕ) × (ℕ × TableTuple)
  have hD : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hM : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hK : Primrec fun p : P ↦ p.1.1.1 * p.2.2.1 :=
    Primrec.nat_mul.comp (Primrec.fst.comp hD) (Primrec.fst.comp hM)
  have hstep : Primrec₂ fun (p : P) (rc : ℕ × List Bool) ↦
      tailStep p.1.1 p.2.2 p.1.2 p.2.1 rc.2 :=
    (primrec_tailStep_of (hD.comp Primrec.fst) (hM.comp Primrec.fst)
      (ha.comp Primrec.fst) (hn.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.nat_rec' hK (primrec_tailInit_of hD hM) hstep

end TailReachability

section ProjLastTable

private def pIdx (mCard qD b qM : ℕ) : ℕ :=
  (qD * 2 + b) * mCard + qM

private lemma pIdx_lt {dCard mCard qD b qM : ℕ}
    (hqD : qD < dCard) (hb : b < 2) (hqM : qM < mCard) :
    pIdx mCard qD b qM < dCard * 2 * mCard := by
  have h1 : qD * 2 + b < dCard * 2 := by omega
  exact mul_add_lt h1 hqM

private lemma pIdx_decode {mCard qD b qM : ℕ} (hb : b < 2) (hqM : qM < mCard) :
    let p := pIdx mCard qD b qM
    p % mCard = qM ∧ (p / mCard) / 2 = qD ∧ (p / mCard) % 2 = b := by
  dsimp only [pIdx]
  rw [mul_add_mod_lt hqM, mul_add_div_lt hqM]
  omega

private def projStepMatch (D M : TableTuple) (a p c o p' : ℕ) : Bool :=
  let qM := p % M.1; let qb := p / M.1; let qD := qb / 2; let b := qb % 2
  let qM' := p' % M.1; let qb' := p' / M.1; let qD' := qb' / 2; let b' := qb' % 2
  decide (qM' = tblStep M qM (c * (a + 1) + o)) &&
    if o < a then decide (b = 0) && decide (b' = 0) && decide (qD' = tblStep D qD o)
    else decide (o = a) && decide (b' = 1) && decide (qD' = qD)

private def projHasPred (D M : TableTuple) (a S c p' : ℕ) : Bool :=
  (List.range (D.1 * 2 * M.1)).any fun p ↦
    S.testBit p && (List.range (a + 1)).any fun o ↦ projStepMatch D M a p c o p'

private def tailAccFlag (D M : TableTuple) (tr : List Bool) (p : ℕ) : Bool :=
  let qM := p % M.1; let qb := p / M.1; let qD := qb / 2; let b := qb % 2
  if b = 1 then tblAcc D qD && tblAcc M qM else tr.getD (qD * M.1 + qM) false

/-- Raw determinized NFA table (without domain-word validation) corresponding to the existential
projection of the last coordinate of `M` over `D`. -/
def projNFATable (D : TableTuple) (a n : ℕ) (M : TableTuple) : TableTuple :=
  let nStates := D.1 * 2 * M.1
  let tr := tailReachList D M a n
  let rows := (List.range (2 ^ nStates)).map fun S ↦
    (List.range ((a + 1) ^ n)).map fun c ↦
      bitMaskFold (projHasPred D M a S c) (List.range nStates) 0
  let s₀ := (D.2.2.1 * 2) * M.1 + M.2.2.1
  let start := if s₀ < nStates then 2 ^ s₀ else 0
  let accept := (List.range (2 ^ nStates)).map fun S ↦
    (List.range nStates).any fun p ↦ S.testBit p && tailAccFlag D M tr p
  (2 ^ nStates, rows, start, accept)

/-- Raw table constructor corresponding to `FinDFA.projLastConv`. Given a base-`a` domain table
`D` and an `(a + 1) ^ (n + 1)`-letter table `M`, constructs an `(a + 1) ^ n`-letter table for
existential projection of the last coordinate by intersecting `FinDFA.validDomainTable D a n` with
bitmask powerset determinization and bounded padded-tail reachability. -/
def projLastTable (D : TableTuple) (a n : ℕ) (M : TableTuple) : TableTuple :=
  prodInterTbl (validDomainTable D a n) (projNFATable D a n M) ((a + 1) ^ n)

/-- Definitional unfolding of `FinDFA.projLastTable`. -/
theorem projLastTable_def (D : TableTuple) (a n : ℕ) (M : TableTuple) :
    projLastTable D a n M =
      prodInterTbl (validDomainTable D a n) (projNFATable D a n M) ((a + 1) ^ n) := by rfl

private lemma isTableCode_projNFATable (D : TableTuple) (a n : ℕ) (M : TableTuple) :
    IsTableCode ((a + 1) ^ n) (projNFATable D a n M) := by
  let nStates := D.1 * 2 * M.1
  refine ⟨by simp [projNFATable], fun r hr ↦ ?_, ?_, by simp [projNFATable]⟩
  · simp only [projNFATable, List.mem_map, List.mem_range] at hr
    obtain ⟨S, _, rfl⟩ := hr
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact bitMaskFold_lt (Nat.two_pow_pos nStates) fun i hi ↦ List.mem_range.mp hi
  · dsimp only [projNFATable]
    split_ifs with hs
    · exact Nat.pow_lt_pow_right (by decide : 1 < 2) hs
    · exact Nat.two_pow_pos nStates

/-- `FinDFA.projLastTable` satisfies `FinDFA.IsTableCode ((a + 1) ^ n)` whenever `D` satisfies
`FinDFA.IsTableCode a D`. -/
theorem isTableCode_projLastTable {D : TableTuple} {a n : ℕ} (M : TableTuple)
    (hD : IsTableCode a D) : IsTableCode ((a + 1) ^ n) (projLastTable D a n M) :=
  isTableCode_prodInterTbl (isTableCode_validDomainTable a n hD) (isTableCode_projNFATable D a n M)

private lemma tblStep_projNFATable (D : TableTuple) (a n : ℕ) (M : TableTuple)
    {S c : ℕ} (hS : S < 2 ^ (D.1 * 2 * M.1)) (hc : c < (a + 1) ^ n) :
    tblStep (projNFATable D a n M) S c =
      bitMaskFold (projHasPred D M a S c) (List.range (D.1 * 2 * M.1)) 0 := by
  rw [tblStep_def, projNFATable, List.getD_eq_getElem?_getD]; simp [hS, hc]

private lemma tblAcc_projNFATable (D : TableTuple) (a n : ℕ) (M : TableTuple)
    {S : ℕ} (hS : S < 2 ^ (D.1 * 2 * M.1)) :
    tblAcc (projNFATable D a n M) S =
      (List.range (D.1 * 2 * M.1)).any fun p ↦
        S.testBit p && tailAccFlag D M (tailReachList D M a n) p := by
  rw [tblAcc_def, projNFATable, List.getD_eq_getElem?_getD]; simp [hS]

private abbrev snocPadWords {α : Type*} {n : ℕ} (v : List (Fin n → Option α)) (u₁ : List α) :
    List (Fin (n + 1) → Option α) :=
  List.zipWith (@Fin.snoc n fun _ ↦ Option α) v
    (u₁.map some ++ List.replicate (v.length - u₁.length) none)

private lemma zipWith_append_singleton {α β γ : Type*} (f : α → β → γ)
    (xs : List α) (ys : List β) (x : α) (y : β) (h : xs.length = ys.length) :
    List.zipWith f (xs ++ [x]) (ys ++ [y]) = List.zipWith f xs ys ++ [f x y] := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons _ xs ih =>
    cases ys with
    | nil => simp at h
    | cons _ ys => simp only [List.length_cons, Nat.add_right_cancel_iff] at h; simp [ih ys h]

private lemma snocPadWords_append_some {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (u : List α) (c : Fin n → Option α) (a : α)
    (h : u.length = v.length) :
    snocPadWords (v ++ [c]) (u ++ [a]) = snocPadWords v u ++ [Fin.snoc c (some a)] := by
  simp only [snocPadWords, List.length_append, List.length_singleton, h, Nat.sub_self,
    List.replicate_zero, List.append_nil, List.map_append, List.map_singleton]
  exact zipWith_append_singleton _ v (u.map some) c (some a) (by simp [h])

private lemma snocPadWords_append_none {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (u : List α) (c : Fin n → Option α)
    (h : u.length ≤ v.length) :
    snocPadWords (v ++ [c]) u = snocPadWords v u ++ [Fin.snoc c none] := by
  have hsub : (v ++ [c]).length - u.length = (v.length - u.length) + 1 := by simp; omega
  rw [snocPadWords, hsub, List.replicate_succ', ← List.append_assoc]
  exact zipWith_append_singleton _ v _ c none (by simp; omega)

private def tailPadWord {α : Type*} (n : ℕ) (u₂ : List α) : List (Fin (n + 1) → Option α) :=
  u₂.map fun a ↦ Fin.snoc (fun _ ↦ none) (some a)

private lemma convolveTuple_snoc_of_le {α : Type*} {n : ℕ} (w : Fin n → List α) (u : List α)
    (hle : u.length ≤ List.tupleMaxLength w) :
    List.convolveTuple (Fin.snoc w u) = snocPadWords (List.convolveTuple w) u := by
  have hlen : (List.convolveTuple (Fin.snoc w u)).length =
      (snocPadWords (List.convolveTuple w) u).length := by
    simp only [snocPadWords, List.length_convolveTuple, List.tupleMaxLength_snoc, max_eq_left hle,
      List.length_zipWith, List.length_append, List.length_map, List.length_replicate]
    omega
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  dsimp only [snocPadWords] at hk2 ⊢
  rw [List.getElem_convolveTuple, List.getElem_zipWith, List.getElem_convolveTuple]
  refine funext fun j ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j
  simp only [Fin.snoc_last]
  by_cases hku : k < u.length
  · rw [List.getElem?_eq_getElem hku, List.getElem_append_left (by simp [hku])]; simp
  · have hge : u.length ≤ k := by omega
    rw [List.getElem?_eq_none hge, List.getElem_append_right (by simp [hge])]; simp

private lemma convolveTuple_snoc_append {α : Type*} {n : ℕ} (w : Fin n → List α)
    (u₁ u₂ : List α) (hlen : u₁.length = List.tupleMaxLength w) :
    List.convolveTuple (Fin.snoc w (u₁ ++ u₂)) =
      snocPadWords (List.convolveTuple w) u₁ ++ tailPadWord n u₂ := by
  have hmax : List.tupleMaxLength (Fin.snoc w (u₁ ++ u₂)) =
      List.tupleMaxLength w + u₂.length := by
    rw [List.tupleMaxLength_snoc, List.length_append, hlen]; omega
  refine List.ext_getElem
      (by rw [List.length_convolveTuple, hmax]; simp [snocPadWords, tailPadWord, hlen])
      fun k hk1 hk2 ↦ ?_
  rw [List.getElem_convolveTuple]
  by_cases hkw : k < List.tupleMaxLength w
  · have hzl : k < (snocPadWords (List.convolveTuple w) u₁).length := by
      simp [snocPadWords, hlen, hkw]
    rw [List.getElem_append_left hzl]
    dsimp only [snocPadWords]
    rw [List.getElem_zipWith, List.getElem_convolveTuple]
    refine funext fun j ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j
    rw [List.getElem_append_left (by simp [hlen, hkw])]
    simp [List.getElem?_append_left (hlen ▸ hkw), List.getElem?_eq_getElem (hlen ▸ hkw)]
  · have hge : List.tupleMaxLength w ≤ k := by omega
    have hzl : (snocPadWords (List.convolveTuple w) u₁).length = List.tupleMaxLength w := by
      simp [snocPadWords, hlen]
    rw [List.getElem_append_right (hzl ▸ hge)]
    simp only [hzl, tailPadWord, List.getElem_map]
    refine funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      rw [List.getElem?_append_right (hlen ▸ hge)]
      have hkr : k - u₁.length < u₂.length := by
        rw [List.length_convolveTuple, hmax] at hk1; omega
      rw [List.getElem?_eq_getElem hkr]; simp [hlen]
    · simp only [Fin.snoc_castSucc]
      exact List.getElem?_eq_none (le_trans (List.le_tupleMaxLength w i) hge)

private lemma testBit_projNFATable_foldl_iff {a n : ℕ} (D : FinDFA (Fin a))
    {M : TableTuple} (hM : IsTableCode ((a + 1) ^ (n + 1)) M)
    (v : List (Fin n → Option (Fin a))) :
    let DT := tableOfDFA (Equiv.refl (Fin a)) D
    let PT := projNFATable DT a n M
    let mask := (v.map fun c ↦ (tupleOptEquivFin a n c).val).foldl (tblStep PT) PT.2.2.1
    mask < 2 ^ (DT.1 * 2 * M.1) ∧
      ∀ {qD : Fin D.stateCount} {ended : Bool} {qM : ℕ}, qM < M.1 →
        (mask.testBit (pIdx M.1 qD.val (if ended then 1 else 0) qM) = true ↔
          ∃ u₁ : List (Fin a), u₁.length ≤ v.length ∧ ended = decide (u₁.length < v.length) ∧
            qD = D.eval u₁ ∧
            qM = ((snocPadWords v u₁).map fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl
              (tblStep M) M.2.2.1) := by
  dsimp only
  set DT := tableOfDFA (Equiv.refl (Fin a)) D
  set PT := projNFATable DT a n M
  have hPT : IsTableCode ((a + 1) ^ n) PT := isTableCode_projNFATable DT a n M
  have hs0 : (DT.2.2.1 * 2) * M.1 + M.2.2.1 < DT.1 * 2 * M.1 := by
    simpa [DT, pIdx] using pIdx_lt (b := 0) D.start.isLt (by decide) hM.2.2.1
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨hPT.2.2.1, fun {qD ended qM} hqM ↦ ?_⟩
    have hstart : PT.2.2.1 = 2 ^ pIdx M.1 D.start.val 0 M.2.2.1 := by
      dsimp only [PT, projNFATable]; simp [hs0]; rfl
    simp only [List.map_nil, List.foldl_nil, hstart, Nat.testBit_two_pow, decide_eq_true_eq,
      List.length_nil, Nat.le_zero, List.length_eq_zero_iff, Nat.not_lt_zero, decide_false,
      snocPadWords, List.zipWith_nil_left, exists_eq_left]
    constructor
    · intro hEq
      have hp' := pIdx_decode (mCard := M.1) (qD := qD.val) (b := if ended then 1 else 0)
        (qM := qM) (by cases ended <;> decide) hqM
      have hp0 := pIdx_decode (mCard := M.1) (qD := D.start.val) (b := 0) (qM := M.2.2.1)
        (by decide) hM.2.2.1
      have hqM_eq : qM = M.2.2.1 := by rw [← hp'.1, ← hp0.1, hEq]
      have hqD_eq : qD.val = D.start.val := by rw [← hp'.2.1, ← hp0.2.1, hEq]
      have hb_eq : (if ended then 1 else 0) = 0 :=
        hp'.2.2.symm.trans ((congrArg (fun z ↦ (z / M.1) % 2) hEq.symm).trans hp0.2.2)
      cases ended
      · exact ⟨rfl, Fin.ext hqD_eq, hqM_eq⟩
      · simp at hb_eq
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  | append_singleton v c ih =>
    obtain ⟨ihLt, ihBit⟩ := ih
    set S := (v.map fun c ↦ (tupleOptEquivFin a n c).val).foldl (tblStep PT) PT.2.2.1
    have hstepEq : tblStep PT S (tupleOptEquivFin a n c).val =
        bitMaskFold (projHasPred DT M a S (tupleOptEquivFin a n c).val)
          (List.range (DT.1 * 2 * M.1)) 0 :=
      tblStep_projNFATable DT a n M ihLt (tupleOptEquivFin a n c).isLt
    have hfoldEq : ((v ++ [c]).map fun c ↦ (tupleOptEquivFin a n c).val).foldl
          (tblStep PT) PT.2.2.1 =
        bitMaskFold (projHasPred DT M a S (tupleOptEquivFin a n c).val)
          (List.range (DT.1 * 2 * M.1)) 0 := by
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hstepEq]
    refine ⟨hfoldEq ▸ bitMaskFold_lt (Nat.two_pow_pos _) fun i hi ↦ List.mem_range.mp hi,
      fun {qD ended qM} hqM ↦ ?_⟩
    rw [hfoldEq, testBit_bitMaskFold_range]
    have hpIdxLt : pIdx M.1 qD.val (if ended then 1 else 0) qM < DT.1 * 2 * M.1 :=
      pIdx_lt qD.isLt (by cases ended <;> decide) hqM
    rw [and_iff_right hpIdxLt]
    dsimp only [projHasPred]
    rw [List.any_eq_true]
    have hdec := pIdx_decode (mCard := M.1) (qD := qD.val) (b := if ended then 1 else 0)
      (qM := qM) (by cases ended <;> decide) hqM
    constructor
    · rintro ⟨p, hp, hSho⟩
      rw [Bool.and_eq_true] at hSho
      rcases hSho with ⟨hS, ho⟩
      rw [List.mem_range] at hp
      have hMpos : 0 < M.1 := lt_of_le_of_lt (Nat.zero_le _) hqM
      let qM₀ := p % M.1; let qb₀ := p / M.1; let qD₀v := qb₀ / 2; let b₀ := qb₀ % 2
      have hqM₀ : qM₀ < M.1 := Nat.mod_lt p hMpos
      have hqb₀ : qb₀ < DT.1 * 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm _ M.1 ▸ hp)
      have hqD₀ : qD₀v < D.stateCount := by
        dsimp only [DT] at hqb₀; rw [tableOfDFA_stateCount] at hqb₀; omega
      have hb₀ : b₀ = 0 ∨ b₀ = 1 := by omega
      let qD₀ : Fin D.stateCount := ⟨qD₀v, hqD₀⟩
      let ended₀ : Bool := decide (b₀ = 1)
      have hpEq : p = pIdx M.1 qD₀.val (if ended₀ then 1 else 0) qM₀ := by
        dsimp only [pIdx, ended₀, qD₀, qD₀v, qb₀, qM₀, b₀]
        have hqb_eq : p / M.1 / 2 * 2 + (if decide (p / M.1 % 2 = 1) = true then 1 else 0) =
            p / M.1 := by
          rcases hb₀ with h0 | h1
          · simp [b₀, qb₀] at h0; simp [h0]; omega
          · simp [b₀, qb₀] at h1; simp [h1]; omega
        rw [hqb_eq, Nat.div_add_mod']
      rw [hpEq, ihBit hqM₀] at hS
      obtain ⟨u₀, hle₀, hend₀, hqD₀_eq, hqM₀_eq⟩ := hS
      rw [List.any_eq_true] at ho
      obtain ⟨o, ho, hm⟩ := ho
      rw [List.mem_range] at ho
      dsimp only [projStepMatch] at hm
      have hdec₀ := pIdx_decode (mCard := M.1) (qD := qD₀.val) (b := if ended₀ then 1 else 0)
        (qM := qM₀) (by cases ended₀ <;> decide) hqM₀
      rw [hpEq] at hm
      rw [hdec.1, hdec.2.1, hdec.2.2, hdec₀.1, hdec₀.2.1, hdec₀.2.2] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rcases hm with ⟨hqM_step, hbranch⟩
      by_cases hoa : o < a
      · simp only [hoa, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbranch
        rcases hbranch with ⟨⟨hb0, hb'0⟩, hqD_step⟩
        have hend₀_false : ended₀ = false := by revert hb0; cases ended₀ <;> simp
        have hend_false : ended = false := by revert hb'0; cases ended <;> simp
        have hnlt : ¬ u₀.length < v.length :=
          decide_eq_false_iff_not.mp (hend₀.symm.trans hend₀_false)
        have hlen₀ : u₀.length = v.length := by omega
        let y : Fin a := ⟨o, hoa⟩
        have hstepD : tblStep DT qD₀.val o = (D.step qD₀ y).val := by
          simpa using tblStep_tableOfDFA (Equiv.refl (Fin a)) D qD₀ y
        have hcStep : (tupleOptEquivFin a n c).val * (a + 1) + o =
            (tupleOptEquivFin a (n + 1) (Fin.snoc c (some y))).val := by
          rw [tupleOptEquivFin_apply_snoc]
        refine ⟨u₀ ++ [y], by simp [hlen₀], by simp [hend_false, hlen₀],
          Fin.ext (by rw [hqD_step, hstepD, hqD₀_eq, D.eval_append_singleton]), ?_⟩
        rw [snocPadWords_append_some v u₀ c y hlen₀, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil, hqM_step, hcStep, hqM₀_eq]
      · have hoa_eq : o = a := by omega
        rw [hoa_eq] at hbranch
        simp only [lt_self_iff_false, ↓reduceIte, decide_true, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hbranch
        rcases hbranch with ⟨hb'1, hqD_step⟩
        have hend_true : ended = true := by revert hb'1; cases ended <;> simp
        have hcStep : (tupleOptEquivFin a n c).val * (a + 1) + o =
            (tupleOptEquivFin a (n + 1) (Fin.snoc c none)).val := by
          rw [tupleOptEquivFin_apply_snoc, hoa_eq]
        refine ⟨u₀, by simp; omega, by simp [hend_true]; omega,
          Fin.ext (hqD_step.trans (congrArg Fin.val hqD₀_eq)), ?_⟩
        rw [snocPadWords_append_none v u₀ c hle₀, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil, hqM_step, hcStep, hqM₀_eq]
    · rintro ⟨u₁, hle₁, hend₁, rfl, rfl⟩
      cases ended
      · have hnlt : ¬ u₁.length < (v ++ [c]).length := decide_eq_false_iff_not.mp hend₁.symm
        rw [List.length_append, List.length_singleton] at hle₁ hnlt
        have heq₁ : u₁.length = v.length + 1 := by omega
        rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₀, y, hcat⟩
        · simp at heq₁
        · rw [List.concat_eq_append] at hcat; subst hcat
          have heq₀ : u₀.length = v.length := by simp at heq₁; omega
          set qM₀ := ((snocPadWords v u₀).map fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl
            (tblStep M) M.2.2.1
          have hqM₀ : qM₀ < M.1 := foldl_tblStep_lt hM hM.2.2.1 fun k hk ↦ by
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a (n + 1) d).isLt
          have hp₀_lt : pIdx M.1 (D.eval u₀).val 0 qM₀ < DT.1 * 2 * M.1 :=
            pIdx_lt (D.eval u₀).isLt (by decide) hqM₀
          refine ⟨pIdx M.1 (D.eval u₀).val 0 qM₀, List.mem_range.mpr hp₀_lt,
            (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
          · exact (ihBit (qD := D.eval u₀) (ended := false) (qM := qM₀) hqM₀).mpr
              ⟨u₀, heq₀.le, by simp [heq₀], rfl, rfl⟩
          · rw [List.any_eq_true]
            refine ⟨y.val, List.mem_range.mpr (Nat.lt_succ_of_lt y.isLt), ?_⟩
            have hdec₀ := pIdx_decode (mCard := M.1) (qD := (D.eval u₀).val) (b := 0) (qM := qM₀)
              (by decide) hqM₀
            dsimp only [projStepMatch]
            rw [hdec.1, hdec.2.1, hdec.2.2, hdec₀.1, hdec₀.2.1, hdec₀.2.2]
            have hcStep : (tupleOptEquivFin a n c).val * (a + 1) + y.val =
                (tupleOptEquivFin a (n + 1) (Fin.snoc c (some y))).val := by
              rw [tupleOptEquivFin_apply_snoc]
            have hstepD : tblStep DT (D.eval u₀).val y.val = (D.step (D.eval u₀) y).val := by
              simpa using tblStep_tableOfDFA (Equiv.refl (Fin a)) D (D.eval u₀) y
            have hqM_step : List.foldl (tblStep M) M.2.2.1
                ((snocPadWords (v ++ [c]) (u₀ ++ [y])).map
                  fun d ↦ (tupleOptEquivFin a (n + 1) d).val) =
                tblStep M qM₀ ((tupleOptEquivFin a n c).val * (a + 1) + y.val) := by
              rw [snocPadWords_append_some v u₀ c y heq₀, List.map_append, List.map_singleton,
                List.foldl_append, List.foldl_cons, List.foldl_nil, hcStep]
            rw [hqM_step, D.eval_append_singleton]
            simp [y.isLt, hstepD]
      · have hlt₁ : u₁.length < (v ++ [c]).length := of_decide_eq_true hend₁.symm
        rw [List.length_append, List.length_singleton] at hlt₁
        have hle₀ : u₁.length ≤ v.length := by omega
        let ended₀ := decide (u₁.length < v.length)
        set qM₀ := ((snocPadWords v u₁).map fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl
          (tblStep M) M.2.2.1
        have hqM₀ : qM₀ < M.1 := foldl_tblStep_lt hM hM.2.2.1 fun k hk ↦ by
          obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a (n + 1) d).isLt
        have hp₀_lt : pIdx M.1 (D.eval u₁).val (if ended₀ then 1 else 0) qM₀ < DT.1 * 2 * M.1 :=
          pIdx_lt (D.eval u₁).isLt (by cases ended₀ <;> decide) hqM₀
        refine ⟨pIdx M.1 (D.eval u₁).val (if ended₀ then 1 else 0) qM₀, List.mem_range.mpr hp₀_lt,
          (Bool.and_eq_true _ _).mpr
            ⟨(ihBit (qD := D.eval u₁) (ended := ended₀) (qM := qM₀) hqM₀).mpr
              ⟨u₁, hle₀, rfl, rfl, rfl⟩, ?_⟩⟩
        rw [List.any_eq_true]
        refine ⟨a, List.mem_range.mpr (Nat.lt_succ_self a), ?_⟩
        have hdec₀ := pIdx_decode (mCard := M.1) (qD := (D.eval u₁).val)
          (b := if ended₀ then 1 else 0) (qM := qM₀) (by cases ended₀ <;> decide) hqM₀
        dsimp only [projStepMatch]
        rw [hdec.1, hdec.2.1, hdec.2.2, hdec₀.1, hdec₀.2.1, hdec₀.2.2]
        have hcStep : (tupleOptEquivFin a n c).val * (a + 1) + a =
            (tupleOptEquivFin a (n + 1) (Fin.snoc c none)).val := by
          rw [tupleOptEquivFin_apply_snoc]
        have hqM_step : List.foldl (tblStep M) M.2.2.1
            ((snocPadWords (v ++ [c]) u₁).map fun d ↦ (tupleOptEquivFin a (n + 1) d).val) =
            tblStep M qM₀ ((tupleOptEquivFin a n c).val * (a + 1) + a) := by
          rw [snocPadWords_append_none v u₁ c hle₀, List.map_append, List.map_singleton,
            List.foldl_append, List.foldl_cons, List.foldl_nil, hcStep]
        rw [hqM_step]
        simp

private lemma evalTable_projNFATable_convolveTuple {a n : ℕ} (D : FinDFA (Fin a))
    {M : TableTuple} (hM : IsTableCode ((a + 1) ^ (n + 1)) M)
    (M₀ : FinDFA (Fin (n + 1) → Option (Fin a)))
    (hMeval : ∀ v : List (Fin (n + 1) → Option (Fin a)),
      evalTable M (v.map fun d ↦ (tupleOptEquivFin a (n + 1) d).val) = M₀.evalBool v)
    (w : Fin n → List (Fin a)) :
    evalTable (projNFATable (tableOfDFA (Equiv.refl (Fin a)) D) a n M)
        ((List.convolveTuple w).map fun c ↦ (tupleOptEquivFin a n c).val) = true ↔
      ∃ u ∈ D.accepts, List.convolveTuple (Fin.snoc w u) ∈ M₀.accepts := by
  set DT := tableOfDFA (Equiv.refl (Fin a)) D
  set PT := projNFATable DT a n M
  obtain ⟨hmLt, hmBit⟩ := testBit_projNFATable_foldl_iff D hM (List.convolveTuple w)
  have hDT : IsTableCode a DT := isTableCode_tableOfDFA (Equiv.refl (Fin a)) D
  have hMlt : ∀ v : List (Fin (n + 1) → Option (Fin a)),
      ((v.map fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl (tblStep M) M.2.2.1) < M.1 :=
    fun v ↦ foldl_tblStep_lt hM hM.2.2.1 fun k hk ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a (n + 1) d).isLt
  have hDacc : ∀ (qD : Fin D.stateCount) (u₂ : List (Fin a)),
      tblAcc DT ((u₂.map Fin.val).foldl (tblStep DT) qD.val) = D.accept (D.evalFrom qD u₂) := by
    intro qD u₂; induction u₂ generalizing qD with
    | nil => exact tblAcc_tableOfDFA (Equiv.refl (Fin a)) D qD
    | cons y u₂ ih =>
      simp only [List.map_cons, List.foldl_cons, evalFrom_cons]
      have hst : tblStep DT qD.val y.val = (D.step qD y).val := by
        simpa using tblStep_tableOfDFA (Equiv.refl (Fin a)) D qD y
      rw [hst]; exact ih (D.step qD y)
  have htailLetter (y : Fin a) :
      ((a + 1) ^ n - 1) * (a + 1) + y.val =
        (tupleOptEquivFin a (n + 1) (Fin.snoc (fun _ ↦ none) (some y))).val := by
    rw [tupleOptEquivFin_apply_snoc, tupleOptEquivFin_const_none]
  rw [evalTable_def, tblAcc_projNFATable DT a n M hmLt, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, hbit, hflag⟩
    have hMpos : 0 < M.1 := lt_of_le_of_lt (Nat.zero_le _) hM.2.2.1
    let qM := p % M.1; let qb := p / M.1; let qDv := qb / 2; let b := qb % 2
    have hqM : qM < M.1 := Nat.mod_lt p hMpos
    have hqb : qb < DT.1 * 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm _ M.1 ▸ hp)
    have hqD : qDv < D.stateCount := by
      dsimp only [DT] at hqb; rw [tableOfDFA_stateCount] at hqb; omega
    have hb : b = 0 ∨ b = 1 := by omega
    let qD : Fin D.stateCount := ⟨qDv, hqD⟩; let ended : Bool := decide (b = 1)
    have hpEq : p = pIdx M.1 qD.val (if ended then 1 else 0) qM := by
      dsimp only [pIdx, ended, qD, qDv, qb, qM, b]
      have hqb_eq : p / M.1 / 2 * 2 + (if decide (p / M.1 % 2 = 1) = true then 1 else 0) =
          p / M.1 := by
        rcases hb with h0 | h1
        · simp [b, qb] at h0; simp [h0]; omega
        · simp [b, qb] at h1; simp [h1]; omega
      rw [hqb_eq, Nat.div_add_mod']
    rw [hpEq, hmBit hqM] at hbit
    obtain ⟨u₁, hle₁, hend₁, hqD_eq, hqM_eq⟩ := hbit
    rw [List.length_convolveTuple] at hle₁ hend₁
    dsimp only [tailAccFlag] at hflag
    have hqm : p % M.1 = qM := rfl
    have hqd : (p / M.1) / 2 = qD.val := rfl
    have hb' : (p / M.1) % 2 = b := rfl
    by_cases hlt₁ : u₁.length < List.tupleMaxLength w
    · have hb1 : b = 1 := by
        by_contra hne
        have hb0 : b = 0 := by omega
        simp [ended, hb0, hlt₁] at hend₁
      dsimp only [DT] at hflag
      simp only [hb', hb1, ↓reduceIte, hqd, hqm, congrArg Fin.val hqD_eq, hqM_eq,
        tblAcc_tableOfDFA, Bool.and_eq_true] at hflag
      refine ⟨u₁, hflag.1, ?_⟩
      rw [convolveTuple_snoc_of_le w u₁ hle₁, mem_accepts_iff, ← hMeval]
      exact hflag.2
    · have hb0 : b = 0 := by
        by_contra hne
        have hb1 : b = 1 := by omega
        simp [ended, hb1, hlt₁] at hend₁
      have hlen₁ : u₁.length = List.tupleMaxLength w := by omega
      simp only [hb', hb0, Nat.zero_ne_one, ↓reduceIte, hqd, hqm, congrArg Fin.val hqD_eq,
        hqM_eq] at hflag
      rw [tailReachList_getD_iff hDT hM (D.eval u₁).isLt (hqM_eq ▸ hqM)] at hflag
      obtain ⟨u₂, haccD, haccM⟩ := hflag
      refine ⟨u₁ ++ u₂, ?_, ?_⟩
      · rw [mem_accepts_iff, evalBool_def, eval_append, ← hDacc (D.eval u₁) u₂]; exact haccD
      · rw [convolveTuple_snoc_append w u₁ u₂ hlen₁, mem_accepts_iff, ← hMeval, evalTable_def,
          List.map_append, List.foldl_append]
        have htailMap : (tailPadWord n u₂).map (fun d ↦ (tupleOptEquivFin a (n + 1) d).val) =
            u₂.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val := by
          simp only [tailPadWord, List.map_map, Function.comp_def, htailLetter]
        rwa [htailMap]
  · rintro ⟨u, huD, huM⟩
    by_cases hlt : u.length < List.tupleMaxLength w
    · set qM := ((snocPadWords (List.convolveTuple w) u).map
        fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl (tblStep M) M.2.2.1
      have hqM : qM < M.1 := hMlt _
      have hpLt : pIdx M.1 (D.eval u).val 1 qM < DT.1 * 2 * M.1 :=
        pIdx_lt (D.eval u).isLt (by decide) hqM
      have hdec := pIdx_decode (mCard := M.1) (qD := (D.eval u).val) (b := 1) (qM := qM)
        (by decide) hqM
      refine ⟨pIdx M.1 (D.eval u).val 1 qM, hpLt, ?_, ?_⟩
      · exact (hmBit (qD := D.eval u) (ended := true) (qM := qM) hqM).mpr
          ⟨u, by simp [hlt.le], by simp [hlt], rfl, rfl⟩
      · dsimp only [DT]
        simp only [tailAccFlag, hdec.1, hdec.2.1, hdec.2.2, ↓reduceIte, tblAcc_tableOfDFA,
          Bool.and_eq_true]
        refine ⟨huD, ?_⟩
        change evalTable M ((snocPadWords (List.convolveTuple w) u).map
          fun d ↦ (tupleOptEquivFin a (n + 1) d).val) = true
        rw [← convolveTuple_snoc_of_le w u hlt.le, hMeval, ← mem_accepts_iff]; exact huM
    · have hge : List.tupleMaxLength w ≤ u.length := by omega
      let u₁ := u.take (List.tupleMaxLength w); let u₂ := u.drop (List.tupleMaxLength w)
      have hu_eq : u₁ ++ u₂ = u := List.take_append_drop _ u
      have hlen₁ : u₁.length = List.tupleMaxLength w := List.length_take_of_le hge
      set qM := ((snocPadWords (List.convolveTuple w) u₁).map
        fun d ↦ (tupleOptEquivFin a (n + 1) d).val).foldl (tblStep M) M.2.2.1
      have hqM : qM < M.1 := hMlt _
      have hpLt : pIdx M.1 (D.eval u₁).val 0 qM < DT.1 * 2 * M.1 :=
        pIdx_lt (D.eval u₁).isLt (by decide) hqM
      have hdec := pIdx_decode (mCard := M.1) (qD := (D.eval u₁).val) (b := 0) (qM := qM)
        (by decide) hqM
      refine ⟨pIdx M.1 (D.eval u₁).val 0 qM, hpLt, ?_, ?_⟩
      · exact (hmBit (qD := D.eval u₁) (ended := false) (qM := qM) hqM).mpr
          ⟨u₁, by simp [hlen₁], by simp [hlen₁], rfl, rfl⟩
      · simp only [tailAccFlag, hdec.1, hdec.2.1, hdec.2.2, Nat.zero_ne_one, ↓reduceIte]
        rw [tailReachList_getD_iff hDT hM (D.eval u₁).isLt hqM]
        refine ⟨u₂, ?_, ?_⟩
        · rw [hDacc, ← D.eval_append, hu_eq]; exact huD
        · have htailMap : (tailPadWord n u₂).map (fun d ↦ (tupleOptEquivFin a (n + 1) d).val) =
              u₂.map fun y ↦ ((a + 1) ^ n - 1) * (a + 1) + y.val := by
            simp only [tailPadWord, List.map_map, Function.comp_def, htailLetter]
          rw [← htailMap, ← List.foldl_append, ← List.map_append,
            ← convolveTuple_snoc_append w u₁ u₂ hlen₁, hu_eq]
          change evalTable M _ = true
          rw [hMeval, ← mem_accepts_iff]; exact huM

/-- Evaluating `FinDFA.projLastTable (tableOfDFA (Equiv.refl (Fin a)) D) a n M` on any word
`u : List (Fin n → Option (Fin a))` computes `(FinDFA.projLastConv D M₀).evalBool u`. -/
theorem projLastTable_evalTable {a n : ℕ} (D : FinDFA (Fin a))
    {M : TableTuple} (hM : IsTableCode ((a + 1) ^ (n + 1)) M)
    (M₀ : FinDFA (Fin (n + 1) → Option (Fin a)))
    (hMeval : ∀ v : List (Fin (n + 1) → Option (Fin a)),
      evalTable M (v.map fun d ↦ (tupleOptEquivFin a (n + 1) d).val) = M₀.evalBool v)
    (u : List (Fin n → Option (Fin a))) :
    evalTable (projLastTable (tableOfDFA (Equiv.refl (Fin a)) D) a n M)
        (u.map fun c ↦ (tupleOptEquivFin a n c).val) =
      (projLastConv D M₀).evalBool u := by
  have hwlt : ∀ k ∈ u.map fun c ↦ (tupleOptEquivFin a n c).val, k < (a + 1) ^ n := fun k hk ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a n c).isLt
  rw [projLastTable, evalTable_prodInterTbl_of_isTableCode
    (isTableCode_validDomainTable a n (isTableCode_tableOfDFA (Equiv.refl (Fin a)) D))
    (isTableCode_projNFATable _ a n M) hwlt, validDomainTable_evalTable]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, ← mem_accepts_iff, ← mem_accepts_iff, accepts_validDomainConv,
    accepts_projLastConv, Language.mem_convolveSet_iff, Language.mem_convolveSet_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hP⟩
    rw [evalTable_projNFATable_convolveTuple D hM M₀ hMeval w] at hP
    exact ⟨w, ⟨hw, hP⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hP⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, (evalTable_projNFATable_convolveTuple D hM M₀ hMeval w).mpr hP⟩

private lemma primrec_projStepMatch_of {α : Type*} [Primcodable α]
    {D M : α → TableTuple} {a p c o p' : α → ℕ}
    (hD : Primrec D) (hM : Primrec M) (ha : Primrec a)
    (hp : Primrec p) (hc : Primrec c) (ho : Primrec o) (hp' : Primrec p') :
    Primrec fun x : α ↦ projStepMatch (D x) (M x) (a x) (p x) (c x) (o x) (p' x) := by
  have hm : Primrec fun x : α ↦ (M x).1 := Primrec.fst.comp hM
  have hqM : Primrec fun x : α ↦ p x % (M x).1 := Primrec.nat_mod.comp hp hm
  have hqb : Primrec fun x : α ↦ p x / (M x).1 := Primrec.nat_div.comp hp hm
  have hqD : Primrec fun x : α ↦ (p x / (M x).1) / 2 := Primrec.nat_div.comp hqb (Primrec.const 2)
  have hb : Primrec fun x : α ↦ (p x / (M x).1) % 2 := Primrec.nat_mod.comp hqb (Primrec.const 2)
  have hqM' : Primrec fun x : α ↦ p' x % (M x).1 := Primrec.nat_mod.comp hp' hm
  have hqb' : Primrec fun x : α ↦ p' x / (M x).1 := Primrec.nat_div.comp hp' hm
  have hqD' : Primrec fun x : α ↦ (p' x / (M x).1) / 2 :=
    Primrec.nat_div.comp hqb' (Primrec.const 2)
  have hb' : Primrec fun x : α ↦ (p' x / (M x).1) % 2 := Primrec.nat_mod.comp hqb' (Primrec.const 2)
  have hcNext : Primrec fun x : α ↦ c x * (a x + 1) + o x :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hc (Primrec.succ.comp ha)) ho
  have hMmatch := Primrec.eq.decide.comp hqM' (primrec_tblStep_of hM hqM hcNext)
  have hThen := Primrec.and.comp
    (Primrec.and.comp (Primrec.eq.decide.comp hb (Primrec.const 0))
      (Primrec.eq.decide.comp hb' (Primrec.const 0)))
    (Primrec.eq.decide.comp hqD' (primrec_tblStep_of hD hqD ho))
  have hElse := Primrec.and.comp
    (Primrec.and.comp (Primrec.eq.decide.comp ho ha)
      (Primrec.eq.decide.comp hb' (Primrec.const 1)))
    (Primrec.eq.decide.comp hqD' hqD)
  exact Primrec.and.comp hMmatch (Primrec.ite (Primrec.nat_lt.comp ho ha) hThen hElse)

private lemma primrec_projHasPred_of {α : Type*} [Primcodable α]
    {D M : α → TableTuple} {a S c p' : α → ℕ}
    (hD : Primrec D) (hM : Primrec M) (ha : Primrec a)
    (hS : Primrec S) (hc : Primrec c) (hp' : Primrec p') :
    Primrec fun x : α ↦ projHasPred (D x) (M x) (a x) (S x) (c x) (p' x) := by
  have hnStates : Primrec fun x : α ↦ (D x).1 * 2 * (M x).1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp hD) (Primrec.const 2))
      (Primrec.fst.comp hM)
  have hmatch : Primrec₂ fun (y : α × ℕ) (o : ℕ) ↦
      projStepMatch (D y.1) (M y.1) (a y.1) y.2 (c y.1) o (p' y.1) :=
    (primrec_projStepMatch_of
      (hD.comp (Primrec.fst.comp Primrec.fst))
      (hM.comp (Primrec.fst.comp Primrec.fst))
      (ha.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      (hc.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd
      (hp'.comp (Primrec.fst.comp Primrec.fst))).to₂
  have hoAny := primrec_list_any_range (Primrec.succ.comp (ha.comp Primrec.fst)) hmatch
  have htest := Primrec.nat_testBit.comp (hS.comp Primrec.fst) Primrec.snd
  exact primrec_list_any_range hnStates (Primrec.and.comp htest hoAny).to₂

private lemma primrec_tailAccFlag_of {α : Type*} [Primcodable α]
    {D M : α → TableTuple} {tr : α → List Bool} {p : α → ℕ}
    (hD : Primrec D) (hM : Primrec M) (htr : Primrec tr) (hp : Primrec p) :
    Primrec fun x : α ↦ tailAccFlag (D x) (M x) (tr x) (p x) := by
  have hm1 : Primrec fun x : α ↦ (M x).1 := Primrec.fst.comp hM
  have hqM : Primrec fun x : α ↦ p x % (M x).1 := Primrec.nat_mod.comp hp hm1
  have hqb : Primrec fun x : α ↦ p x / (M x).1 := Primrec.nat_div.comp hp hm1
  have hqD : Primrec fun x : α ↦ (p x / (M x).1) / 2 :=
    Primrec.nat_div.comp hqb (Primrec.const 2)
  have hb : Primrec fun x : α ↦ (p x / (M x).1) % 2 := Primrec.nat_mod.comp hqb (Primrec.const 2)
  have hthen := Primrec.and.comp (primrec_tblAcc_of hD hqD) (primrec_tblAcc_of hM hqM)
  have helse := (Primrec.list_getD false).comp htr
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hqD hm1) hqM)
  exact Primrec.ite (Primrec.eq.comp hb (Primrec.const 1)) hthen helse

private lemma primrec_projNFA_nStates :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦ p.1.1.1 * 2 * p.2.2.1 :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 2))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

private lemma primrec_projNFA_qCount :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦ 2 ^ (p.1.1.1 * 2 * p.2.2.1) :=
  Primrec.nat_pow.comp (Primrec.const 2) primrec_projNFA_nStates

private lemma primrec_projNFARows :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦
      (List.range (2 ^ (p.1.1.1 * 2 * p.2.2.1))).map fun S ↦
        (List.range ((p.1.2 + 1) ^ p.2.1)).map fun c ↦
          bitMaskFold (projHasPred p.1.1 p.2.2 p.1.2 S c)
            (List.range (p.1.1.1 * 2 * p.2.2.1)) 0 := by
  let P := (TableTuple × ℕ) × (ℕ × TableTuple)
  have hD : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hM : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hsymCount : Primrec fun p : P ↦ (p.1.2 + 1) ^ p.2.1 :=
    Primrec.nat_pow.comp (Primrec.succ.comp ha) hn
  have hhasPred : Primrec fun y : ((P × ℕ) × ℕ) × ℕ ↦
      projHasPred y.1.1.1.1.1 y.1.1.1.2.2 y.1.1.1.1.2 y.1.1.2 y.1.2 y.2 :=
    primrec_projHasPred_of
      (hD.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (hM.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (ha.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      Primrec.snd
  have hcell : Primrec fun y : (P × ℕ) × ℕ ↦
      bitMaskFold (projHasPred y.1.1.1.1 y.1.1.2.2 y.1.1.1.2 y.1.2 y.2)
        (List.range (y.1.1.1.1.1 * 2 * y.1.1.2.2.1)) 0 :=
    primrec_bitMaskFold_of (primrec_projNFA_nStates.comp (Primrec.fst.comp Primrec.fst))
      hhasPred.to₂
  exact Primrec.list_map (Primrec.list_range.comp primrec_projNFA_qCount)
    (Primrec.list_map (Primrec.list_range.comp (hsymCount.comp Primrec.fst)) hcell.to₂).to₂

private lemma primrec_projNFAAcc :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦
      (List.range (2 ^ (p.1.1.1 * 2 * p.2.2.1))).map fun S ↦
        (List.range (p.1.1.1 * 2 * p.2.2.1)).any fun q ↦
          S.testBit q && tailAccFlag p.1.1 p.2.2 (tailReachList p.1.1 p.2.2 p.1.2 p.2.1) q := by
  let P := (TableTuple × ℕ) × (ℕ × TableTuple)
  have hD : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hM : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have htr : Primrec fun p : P ↦ tailReachList p.1.1 p.2.2 p.1.2 p.2.1 := primrec_tailReachList
  have htailFlag : Primrec₂ fun (ps : P × ℕ) (q : ℕ) ↦
      tailAccFlag ps.1.1.1 ps.1.2.2 (tailReachList ps.1.1.1 ps.1.2.2 ps.1.1.2 ps.1.2.1) q :=
    (primrec_tailAccFlag_of
      (hD.comp (Primrec.fst.comp Primrec.fst))
      (hM.comp (Primrec.fst.comp Primrec.fst))
      (htr.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).to₂
  have hany : Primrec fun ps : P × ℕ ↦
      (List.range (ps.1.1.1.1 * 2 * ps.1.2.2.1)).any fun q ↦
        ps.2.testBit q &&
          tailAccFlag ps.1.1.1 ps.1.2.2 (tailReachList ps.1.1.1 ps.1.2.2 ps.1.1.2 ps.1.2.1) q :=
    primrec_list_any_range (primrec_projNFA_nStates.comp Primrec.fst)
      (Primrec.and.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        htailFlag).to₂
  exact Primrec.list_map (Primrec.list_range.comp primrec_projNFA_qCount) hany.to₂

private lemma primrec_projNFATable :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦
      projNFATable p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (TableTuple × ℕ) × (ℕ × TableTuple)
  have hD : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hM : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hs0 : Primrec fun p : P ↦ (p.1.1.2.2.1 * 2) * p.2.2.1 + p.2.2.2.2.1 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hD)))
          (Primrec.const 2))
        (Primrec.fst.comp hM))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hM)))
  have hstart : Primrec fun p : P ↦
      if (p.1.1.2.2.1 * 2) * p.2.2.1 + p.2.2.2.2.1 < p.1.1.1 * 2 * p.2.2.1
      then 2 ^ ((p.1.1.2.2.1 * 2) * p.2.2.1 + p.2.2.2.2.1) else 0 :=
    Primrec.ite (Primrec.nat_lt.comp hs0 primrec_projNFA_nStates)
      (Primrec.nat_pow.comp (Primrec.const 2) hs0) (Primrec.const 0)
  exact (Primrec.pair primrec_projNFA_qCount
    (Primrec.pair primrec_projNFARows (Primrec.pair hstart primrec_projNFAAcc))).of_eq fun _ ↦ rfl

/-- `FinDFA.projLastTable` is primitive recursive. -/
theorem primrec_projLastTable :
    Primrec fun p : (TableTuple × ℕ) × (ℕ × TableTuple) ↦
      projLastTable p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (TableTuple × ℕ) × (ℕ × TableTuple)
  have hvd : Primrec fun p : P ↦ validDomainTable p.1.1 p.1.2 p.2.1 :=
    primrec_validDomainTable.comp
      ((Primrec.fst.comp Primrec.fst |>.pair (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.fst.comp Primrec.snd))
  have hsymN : Primrec fun p : P ↦ (p.1.2 + 1) ^ p.2.1 :=
    Primrec.nat_pow.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  exact primrec_prodInterTbl.comp ((hvd.pair primrec_projNFATable).pair hsymN)

end ProjLastTable

section ProjPrefixTable

/-- Iterated `m`-coordinate existential projection table over `Fin n → Option (Fin a)`,
projecting the trailing `m` coordinates of an `(a + 1) ^ (n + m)`-letter table `A` down to arity
`n`. -/
def projPrefixTable (D : TableTuple) (a n : ℕ) : ℕ → TableTuple → TableTuple
  | 0, A => A
  | m + 1, A => projPrefixTable D a n m (projLastTable D a (n + m) A)

/-- Definitional unfolding of `FinDFA.projPrefixTable` at `0` and `m + 1`. -/
theorem projPrefixTable_def (D : TableTuple) (a n m : ℕ) (A : TableTuple) :
    projPrefixTable D a n m A =
      match m with
      | 0 => A
      | m' + 1 => projPrefixTable D a n m' (projLastTable D a (n + m') A) := by
  cases m <;> rfl

@[simp, grind =]
theorem projPrefixTable_zero (D : TableTuple) (a n : ℕ) (A : TableTuple) :
    projPrefixTable D a n 0 A = A := by rfl

@[simp, grind =]
theorem projPrefixTable_succ (D : TableTuple) (a n m : ℕ) (A : TableTuple) :
    projPrefixTable D a n (m + 1) A =
      projPrefixTable D a n m (projLastTable D a (n + m) A) := by rfl

/-- `FinDFA.projPrefixTable` preserves `FinDFA.IsTableCode ((a + 1) ^ n)`. -/
theorem isTableCode_projPrefixTable {D : TableTuple} {a n : ℕ} (hD : IsTableCode a D) :
    ∀ (m : ℕ) {A : TableTuple}, IsTableCode ((a + 1) ^ (n + m)) A →
      IsTableCode ((a + 1) ^ n) (projPrefixTable D a n m A)
  | 0, _, hA => by simpa using hA
  | m + 1, A, hA =>
    isTableCode_projPrefixTable hD m (isTableCode_projLastTable A hD)

/-- Evaluating `FinDFA.projPrefixTable (tableOfDFA (Equiv.refl (Fin a)) D) a n m A` on any word
`u : List (Fin n → Option (Fin a))` computes existential projection of the trailing `m`
coordinates whenever `A₀` recognizes `Language.convolveSet R` over `D.accepts ^ (n + m)`. -/
theorem projPrefixTable_evalTable {a n : ℕ} (D : FinDFA (Fin a)) :
    ∀ (m : ℕ) {A : TableTuple}, IsTableCode ((a + 1) ^ (n + m)) A →
      ∀ (A₀ : FinDFA (Fin (n + m) → Option (Fin a))),
        (∀ v : List (Fin (n + m) → Option (Fin a)),
          evalTable A (v.map fun d ↦ (tupleOptEquivFin a (n + m) d).val) = A₀.evalBool v) →
        ∀ (R : Set (Fin (n + m) → List (Fin a))),
          A₀.accepts = _root_.Language.convolveSet R →
          (∀ u ∈ R, ∀ i, u i ∈ D.accepts) →
          ∀ (u : List (Fin n → Option (Fin a))),
            evalTable (projPrefixTable (tableOfDFA (Equiv.refl (Fin a)) D) a n m A)
                (u.map fun c ↦ (tupleOptEquivFin a n c).val) = true ↔
              ∃ w : Fin n → List (Fin a),
                ((∀ i, w i ∈ D.accepts) ∧ ∃ z : Fin m → List (Fin a), Fin.append w z ∈ R) ∧
                List.convolveTuple w = u
  | 0, A, _, A₀, hAeval, R, hRA, hRD, u => by
    have hu0 := hAeval u
    change evalTable A (u.map fun c ↦ (tupleOptEquivFin a n c).val) = A₀.evalBool u at hu0
    rw [projPrefixTable_zero, hu0, ← mem_accepts_iff, hRA, Language.mem_convolveSet_iff]
    have happ : ∀ w : Fin n → List (Fin a), Fin.append w Fin.elim0 = w := fun w ↦ funext fun i ↦
      Fin.addCases (fun j ↦ (Fin.append_left w Fin.elim0 j).trans (congrArg w (Fin.ext rfl)))
        (fun j ↦ j.elim0) i
    refine ⟨fun ⟨w, hwR, hwu⟩ ↦ ⟨w, ⟨hRD w hwR, Fin.elim0, ?_⟩, hwu⟩,
      fun ⟨w, ⟨_, z, hz⟩, hwu⟩ ↦ ⟨w, ?_, hwu⟩⟩
    · rwa [happ w]
    · rwa [Subsingleton.elim z Fin.elim0, happ w] at hz
  | m + 1, A, hA, A₀, hAeval, R, hRA, hRD, u => by
    rw [projPrefixTable_succ]
    let A₁ := projLastTable (tableOfDFA (Equiv.refl (Fin a)) D) a (n + m) A
    let A₁₀ := projLastConv D A₀
    let R' : Set (Fin (n + m) → List (Fin a)) :=
      {v : Fin (n + m) → List (Fin a) | (∀ i, v i ∈ D.accepts) ∧ ∃ x ∈ D.accepts, Fin.snoc v x ∈ R}
    have hA₁ : IsTableCode ((a + 1) ^ (n + m)) A₁ :=
      isTableCode_projLastTable A (isTableCode_tableOfDFA (Equiv.refl (Fin a)) D)
    have hA₁eval : ∀ v : List (Fin (n + m) → Option (Fin a)),
        evalTable A₁ (v.map fun d ↦ (tupleOptEquivFin a (n + m) d).val) = A₁₀.evalBool v :=
      projLastTable_evalTable D hA A₀ hAeval
    have hRA₁ : A₁₀.accepts = Language.convolveSet R' := by
      dsimp only [A₁₀]
      rw [accepts_projLastConv, hRA]
      congr 1; ext v
      simp only [Set.mem_ofPred_eq, Language.convolveTuple_mem_convolveSet_iff, R']
      rfl
    have hRD₁ : ∀ v ∈ R', ∀ i, v i ∈ D.accepts := fun _ hv ↦ hv.1
    rw [projPrefixTable_evalTable D m hA₁ A₁₀ hA₁eval R' hRA₁ hRD₁ u]
    refine exists_congr fun w ↦ and_congr_left fun _ ↦ and_congr_right fun hw ↦ ?_
    dsimp only [R']
    constructor
    · rintro ⟨z, ⟨_, x, _, hsnoc⟩⟩
      exact ⟨Fin.snoc z x, by simpa only [← Fin.append_snoc] using hsnoc⟩
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, ⟨fun i ↦ ?_, y (Fin.last m), ?_, ?_⟩⟩
      · have hi : Fin.append w (Fin.init y) i =
            Fin.append w y (Fin.cast (Nat.add_assoc n m 1) i.castSucc) := by
          refine Fin.addCases (fun c ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.append_left]
            exact (Fin.append_left w y c).symm.trans (congrArg (Fin.append w y) (Fin.ext rfl))
          · rw [Fin.append_right]
            exact (Fin.append_right w y b.castSucc).symm.trans
              (congrArg (Fin.append w y) (Fin.ext rfl))
        exact hi ▸ hRD _ hy _
      · exact (Fin.append_right w y (Fin.last m)) ▸ hRD _ hy (Fin.natAdd n (Fin.last m))
      · rwa [← Fin.append_snoc, Fin.snoc_init_self]

private lemma projPrefixTable_eq_foldr (D : TableTuple) (a n m : ℕ) (A : TableTuple) :
    projPrefixTable D a n m A =
      (List.range m).foldr (fun k acc ↦ projLastTable D a (n + k) acc) A := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih => rw [projPrefixTable_succ, ih, List.range_succ, List.foldr_append]; rfl

/-- `FinDFA.projPrefixTable` is primitive recursive. -/
theorem primrec_projPrefixTable :
    Primrec fun p : ((TableTuple × ℕ) × (ℕ × ℕ)) × TableTuple ↦
      projPrefixTable p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  let P := ((TableTuple × ℕ) × (ℕ × ℕ)) × TableTuple
  have hD : Primrec fun p : P ↦ p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec fun p : P ↦ p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec fun p : P ↦ p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec fun p : P ↦ p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec fun p : P ↦ p.2 := Primrec.snd
  have hstep : Primrec₂ fun (p : P) (ka : ℕ × TableTuple) ↦
      projLastTable p.1.1.1 p.1.1.2 (p.1.2.1 + ka.1) ka.2 :=
    (primrec_projLastTable.comp
      (((hD.comp Primrec.fst).pair (ha.comp Primrec.fst)).pair
        ((Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldr (Primrec.list_range.comp hm) hA hstep).of_eq fun p ↦
    (projPrefixTable_eq_foldr p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2).symm

end ProjPrefixTable

end FinDFA
