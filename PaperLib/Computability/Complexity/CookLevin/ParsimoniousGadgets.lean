module

public import PaperLib.Computability.Complexity.ThreeSAT

/-!
# Parsimonious Tseitin Gadget Compilation and Slot Instantiation

Develops a parsimonious fixed-arity Boolean relation 3-CNF compiler
(`Computability.parsCompileBoolRel`, `Computability.parsCompiledClauses`,
`Computability.parsInstGadgetList`) whose compiled clauses preserve the exact cardinality of
satisfying assignments (`Computability.parsInstGadgetListEquiv`,
`Computability.natCard_parsInstGadgetList`) by uniquely fixing every Tseitin auxiliary bit and
padding every unused slot variable to `false`.

## Main declarations

- **Parsimonious Tseitin compiler**: `Computability.gadgetLitNeg`,
  `Computability.parsSplitRawClause`, `Computability.parsSplitRawCNF`,
  `Computability.parsCompileBoolRel`, `Computability.parsCompileBoolRel_spec`,
  `Computability.parsPadClauses`, `Computability.parsCompiledClauses`,
  `Computability.parsCompiledClauses_spec`.
- **Parsimonious gadget-list instantiation**: `Computability.parsInstSlot`,
  `Computability.parsInstGadgetList`, `Computability.encode_parsInstGadgetList`,
  `Computability.parsInstGadgetListEquiv`, `Computability.natCard_parsInstGadgetList`.
-/

public section

namespace Computability

/-! ### Section 1: Parsimonious Tseitin Compilation and Slot Padding -/

/-- Boolean negation of a gadget literal. -/
@[expose] def gadgetLitNeg {M : ℕ} (l : GadgetLit M) : GadgetLit M :=
  (l.1, !l.2)

/-- Definitional unfolding of `Computability.gadgetLitNeg`. -/
lemma gadgetLitNeg_def {M : ℕ} (l : GadgetLit M) : gadgetLitNeg l = (l.1, !l.2) := rfl

@[simp, grind =]
lemma evalGadgetLit_gadgetLitNeg {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) :
    evalGadgetLit w aux (gadgetLitNeg l) = !(evalGadgetLit w aux l) := by
  rcases l with ⟨_ | _, p⟩ <;> cases p <;> simp [gadgetLitNeg]

@[simp, grind =]
lemma litAuxLt_gadgetLitNeg {M : ℕ} (k : ℕ) (l : GadgetLit M) :
    litAuxLt k (gadgetLitNeg l) ↔ litAuxLt k l := by
  rcases l with ⟨_ | _, _⟩ <;> simp [gadgetLitNeg]

private def evalRawClause' {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool :=
  ls.any (evalGadgetLit w aux)

private lemma litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨_ | a, _⟩
  · trivial
  · exact lt_of_lt_of_le (show a < k₁ from hl) h

private lemma clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨litAuxLt_mono h hc.1, litAuxLt_mono h hc.2.1, litAuxLt_mono h hc.2.2⟩

private lemma evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨_ | a, _⟩
  · rfl
  · rw [evalGadgetLit_inr, evalGadgetLit_inr, h a hl]

private lemma evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  rw [evalGadgetClause_def, evalGadgetClause_def, evalGadgetLit_congr h hc.1,
    evalGadgetLit_congr h hc.2.1, evalGadgetLit_congr h hc.2.2]

private lemma evalRawClause'_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause' w a₁ ls = evalRawClause' w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause', List.any_cons, evalGadgetLit_congr h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

private lemma allAssignments_zero_eq : allAssignments 0 = [Fin.elim0] := rfl

private lemma allAssignments_succ_eq (M : ℕ) :
    allAssignments (M + 1) =
      (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f] := rfl

private lemma mem_allAssignments {M : ℕ} (w : Fin M → Bool) : w ∈ allAssignments M := by
  induction M with
  | zero =>
    rw [allAssignments_zero_eq]
    simp [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | succ M ih =>
    rw [allAssignments_succ_eq, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, ih (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

/-- Parsimonious Tseitin splitting of an arbitrary-length disjunctive clause `ls` into 3-literal
clauses: every step `l₁ :: l₂ :: l₃ :: l₄ :: rest` emits the three definition clauses
`l₁ ∨ l₂ ∨ z`, `¬l₁ ∨ ¬z ∨ ¬z`, and `¬l₂ ∨ ¬z ∨ ¬z`, uniquely determining `z = ¬(l₁ ∨ l₂)`. -/
def parsSplitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) :
    List (GadgetClause M) × ℕ :=
  match ls with
  | [] =>
    ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
      ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := parsSplitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) ::
      (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) ::
      (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) :: res.1, res.2)
termination_by ls.length

private lemma parsSplitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause' w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) → (∀ c ∈ [c₀], evalGadgetClause w aux' c = true) →
        evalRawClause' w aux ls = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        evalRawClause' w aux ls = true →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ [c₀], evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ [c₀], evalGadgetClause w aux₂ c = true) →
        ∀ j < nxt, aux₁ j = aux₂ j) :=
  ⟨le_rfl, fun _ hc ↦ (List.mem_singleton.mp hc) ▸ hc₀,
    fun w aux aux' hpre hall ↦ by
      have h := hall c₀ (List.mem_cons_self ..)
      rwa [evalGadgetClause_congr hpre hc₀, hev] at h,
    fun w aux h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
      rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩,
    fun _ _ _ hpre _ _ ↦ hpre⟩

private lemma bool_pin_aux (a b x : Bool)
    (ha : (a || b || (x == true)) = true)
    (hb : (!a || (x == false) || (x == false)) = true)
    (hc : (!b || (x == false) || (x == false)) = true) :
    x = !(a || b) := by
  revert a b x ha hb hc; decide

private lemma bool_step_sound (a b x r : Bool)
    (ha : (a || b || (x == true)) = true)
    (htl : ((x == false) || r) = true) : (a || (b || r)) = true := by
  revert a b x r ha htl; decide

private lemma bool_step_comp (a b r : Bool) (h : (a || (b || r)) = true) :
    ((!(a || b) == false) || r) = true := by
  revert a b r h; decide

private lemma bool_clause1_ok (a b : Bool) : (a || b || (!(a || b) == true)) = true := by
  cases a <;> cases b <;> rfl

private lemma bool_clause2_ok (a b : Bool) :
    (!a || (!(a || b) == false) || (!(a || b) == false)) = true := by
  cases a <;> cases b <;> rfl

private lemma bool_clause3_ok (a b : Bool) :
    (!b || (!(a || b) == false) || (!(a || b) == false)) = true := by
  cases a <;> cases b <;> rfl

private lemma parsSplitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (parsSplitRawClause ls nxt).2 ∧
      (∀ c ∈ (parsSplitRawClause ls nxt).1, clauseAuxLt (parsSplitRawClause ls nxt).2 c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux' c = true) →
        evalRawClause' w aux ls = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        evalRawClause' w aux ls = true →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux₂ c = true) →
        ∀ j < (parsSplitRawClause ls nxt).2, aux₁ j = aux₂ j)
  | [], nxt, _ => by
    rw [parsSplitRawClause]; dsimp only
    have hs := Nat.lt_succ_self nxt
    have hcontra : ∀ (w : Fin M → Bool) (aux' : ℕ → Bool),
        (∀ c ∈ [((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
          ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))],
          evalGadgetClause w aux' c = true) → False := fun w aux' h ↦ by
      have h1 := h _ (List.mem_cons_self ..)
      have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [evalGadgetClause_def, evalGadgetLit_inr] at h1 h2
      simp only [Bool.or_self, beq_iff_eq] at h1 h2
      exact Bool.noConfusion (h1.symm.trans h2)
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w _ aux' _ h ↦ (hcontra w aux' h).elim,
      fun _ _ h ↦ by simp [evalRawClause'] at h,
      fun w aux₁ _ _ h _ ↦ (hcontra w aux₁ h).elim⟩
  | [l], nxt, hl => by
    rw [parsSplitRawClause]
    have h := hl l (by simp)
    exact parsSplitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by
      rw [evalGadgetClause_def]; simp [evalRawClause']
  | [l₁, l₂], nxt, hl => by
    rw [parsSplitRawClause]
    exact parsSplitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩
      fun _ _ ↦ by rw [evalGadgetClause_def]; simp [evalRawClause']
  | [l₁, l₂, l₃], nxt, hl => by
    rw [parsSplitRawClause]
    exact parsSplitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩
      fun _ _ ↦ by rw [evalGadgetClause_def]; simp [evalRawClause', Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        litAuxLt_mono (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hsound, hcomp, huniq⟩ :=
      parsSplitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp)
    have h2 := hl l₂ (by simp)
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    have hc1_lt : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨litAuxLt_mono (Nat.le_succ nxt) h1, litAuxLt_mono (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have hc2_lt : clauseAuxLt (nxt + 1) (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) :=
      ⟨(litAuxLt_gadgetLitNeg _ _).mpr (litAuxLt_mono (Nat.le_succ nxt) h1),
        Nat.lt_succ_self nxt, Nat.lt_succ_self nxt⟩
    have hc3_lt : clauseAuxLt (nxt + 1) (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) :=
      ⟨(litAuxLt_gadgetLitNeg _ _).mpr (litAuxLt_mono (Nat.le_succ nxt) h2),
        Nat.lt_succ_self nxt, Nat.lt_succ_self nxt⟩
    have hpin : ∀ (w : Fin M → Bool) (aux' : ℕ → Bool),
        evalGadgetClause w aux' (l₁, l₂, (.inr nxt, true)) = true →
        evalGadgetClause w aux' (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) = true →
        evalGadgetClause w aux' (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) = true →
        aux' nxt = !(evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂) := by
      intro w aux' ha hb hc
      rw [evalGadgetClause_def, evalGadgetLit_inr] at ha
      rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, evalGadgetLit_inr] at hb hc
      exact bool_pin_aux _ _ _ ha hb hc
    rw [parsSplitRawClause]
    dsimp only
    refine ⟨by omega, fun c hc ↦ ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact clauseAuxLt_mono hle hc1_lt
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact clauseAuxLt_mono hle hc2_lt
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact clauseAuxLt_mono hle hc3_lt
          · exact hbound c hc
    · intro w aux aux' hpre hall
      have ha := hall _ (List.mem_cons_self ..)
      have htl := hsound w aux' aux' (fun _ _ ↦ rfl)
        (fun c hc ↦ hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hc))))
      rw [evalRawClause', List.any_cons] at htl
      rw [evalRawClause', List.any_cons, List.any_cons,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause',
        ← evalRawClause'_congr (w := w) hpre htl_lt]
      rw [evalGadgetClause_def, evalGadgetLit_inr] at ha
      dsimp only at ha
      rw [evalGadgetLit_inr, ← evalRawClause'] at htl
      exact bool_step_sound _ _ _ _ ha htl
    · intro w aux hev
      let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause' w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause', List.any_cons, ← evalRawClause',
          evalRawClause'_congr (w := w) h1pre htl_lt, evalGadgetLit_inr]
        dsimp only [aux1]
        rw [Function.update_self]
        rw [evalRawClause', List.any_cons, List.any_cons, ← evalRawClause'] at hev
        exact bool_step_comp _ _ _ hev
      obtain ⟨aux', hpre', hall'⟩ := hcomp w aux1 hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      have hpre_all : ∀ j < nxt, aux' j = aux j := fun j hj ↦
        (hpre' j (by omega)).trans (h1pre j hj)
      have haux'_nxt : aux' nxt = y :=
        (hpre' nxt (Nat.lt_succ_self nxt)).trans (Function.update_self nxt y aux)
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [evalGadgetClause_def, evalGadgetLit_congr hpre_all h1, evalGadgetLit_congr hpre_all h2,
          evalGadgetLit_inr, haux'_nxt]
        exact bool_clause1_ok _ _
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, evalGadgetLit_congr hpre_all h1,
            evalGadgetLit_inr, haux'_nxt]
          exact bool_clause2_ok _ _
        · rcases List.mem_cons.mp hc with rfl | hc
          · rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, evalGadgetLit_congr hpre_all h2,
              evalGadgetLit_inr, haux'_nxt]
            exact bool_clause3_ok _ _
          · exact hall' c hc
    · intro w aux₁ aux₂ hpre hall₁ hall₂
      have htl_fn := huniq w aux₁ aux₂ fun j hj ↦ ?_
      · exact htl_fn
          (fun c hc ↦ hall₁ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hc))))
          (fun c hc ↦ hall₂ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hc))))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · exact hpre j hj_lt
        · have hp1 := hpin w aux₁ (hall₁ _ (List.mem_cons_self ..))
            (hall₁ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (hall₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          have hp2 := hpin w aux₂ (hall₂ _ (List.mem_cons_self ..))
            (hall₂ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (hall₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          rw [hp1, hp2, evalGadgetLit_congr hpre h1, evalGadgetLit_congr hpre h2]
termination_by ls => ls.length

/-- Splits a list of arbitrary-width disjunctive clauses into a parsimonious 3-CNF gadget. -/
def parsSplitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := parsSplitRawClause cl nxt
    let r2 := parsSplitRawCNF cls r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma parsSplitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (parsSplitRawCNF cls nxt).2 ∧
      (∀ c ∈ (parsSplitRawCNF cls nxt).1, clauseAuxLt (parsSplitRawCNF cls nxt).2 c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) →
        ∀ cl ∈ cls, evalRawClause' w aux cl = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∀ cl ∈ cls, evalRawClause' w aux cl = true) →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux₂ c = true) →
        ∀ j < (parsSplitRawCNF cls nxt).2, aux₁ j = aux₂ j) := by
  induction cls with
  | nil =>
    intro nxt _
    exact ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ _ _ _ _ hc ↦ (List.not_mem_nil hc).elim,
      fun _ aux _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩,
      fun _ _ _ h _ _ ↦ h⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hsound1, hcomp1, huniq1⟩ :=
      parsSplitRawClause_spec cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hsound2, hcomp2, huniq2⟩ :=
      ih (parsSplitRawClause cl nxt).2 fun c hc l hl ↦
        litAuxLt_mono hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    rw [parsSplitRawCNF]
    dsimp only
    refine ⟨le_trans hle1 hle2,
      fun c hc ↦ (List.mem_append.mp hc).elim (fun h ↦ clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c),
      fun w aux aux' hpre hall c hc ↦ ?_,
      fun w aux hall ↦ ?_,
      fun w aux₁ aux₂ hpre hall₁ hall₂ ↦ ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hsound1 w aux aux' hpre fun g hg ↦ hall g (List.mem_append_left _ hg)
      · have hsub := hsound2 w aux' aux' (fun _ _ ↦ rfl)
          (fun g hg ↦ hall g (List.mem_append_right _ hg)) c hc
        rwa [evalRawClause'_congr hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · obtain ⟨aux1, hpre1, hall1⟩ := hcomp1 w aux (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := hcomp2 w aux1 fun c hc ↦ by
        rw [evalRawClause'_congr hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc
    · have hmid : ∀ j < (parsSplitRawClause cl nxt).2, aux₁ j = aux₂ j :=
        huniq1 w aux₁ aux₂ hpre
          (fun g hg ↦ hall₁ g (List.mem_append_left _ hg))
          (fun g hg ↦ hall₂ g (List.mem_append_left _ hg))
      exact huniq2 w aux₁ aux₂ hmid
        (fun g hg ↦ hall₁ g (List.mem_append_right _ hg))
        (fun g hg ↦ hall₂ g (List.mem_append_right _ hg))

/-- Compiles an `M`-ary Boolean relation `R : (Fin M → Bool) → Bool` into a parsimonious finite
3-CNF gadget `(clauses, numAux)` whose auxiliary variables `Fin numAux` are uniquely determined
whenever `R w = true`. -/
@[expose] def parsCompileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) :
    List (GadgetClause M) × ℕ :=
  parsSplitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

/-- Evaluates a finite auxiliary vector `aux : Fin K → Bool` padded with `false` above `K`. -/
@[expose] def finAuxFun {K : ℕ} (aux : Fin K → Bool) (a : ℕ) : Bool :=
  if ha : a < K then aux ⟨a, ha⟩ else false

/-- Correctness and uniqueness of `parsCompileBoolRel`: all auxiliary indices are
`< (parsCompileBoolRel R).2`, and `R w = true` iff there exists a unique
`aux : Fin (parsCompileBoolRel R).2 → Bool` satisfying every compiled clause. -/
theorem parsCompileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (parsCompileBoolRel R).1, clauseAuxLt (parsCompileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃! aux : Fin (parsCompileBoolRel R).2 → Bool,
        ∀ c ∈ (parsCompileBoolRel R).1, evalGadgetClause w (finAuxFun aux) c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
    split_ifs at ha
    have hcl' := Option.some.inj ha
    subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
    trivial
  have ⟨_, hb, hsound, hcomp, huniq⟩ := parsSplitRawCNF_spec raw 0 hlt
  change (∀ c ∈ (parsSplitRawCNF raw 0).1, clauseAuxLt (parsSplitRawCNF raw 0).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃! aux : Fin (parsSplitRawCNF raw 0).2 → Bool,
        ∀ c ∈ (parsSplitRawCNF raw 0).1, evalGadgetClause w (finAuxFun aux) c = true
  refine ⟨hb, fun w ↦ ?_⟩
  have hraw : R w = true ↔ ∀ cl ∈ raw, evalRawClause' w (fun _ ↦ false) cl = true := by
    constructor
    · intro hRw cl hcl
      rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
      split_ifs at ha with hRa
      have hcl' := Option.some.inj ha
      subst hcl'
      have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
        by_contra hall
        exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
      refine List.any_eq_true.mpr
        ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      change (w i == !(a i)) = true
      cases hwi : w i <;> cases hai : a i <;>
        (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
    · intro hall
      by_contra hRw
      have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
        List.mem_filterMap.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
      rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      change (w i == !(w i)) = true at hlt'
      cases hwi : w i <;> simp [hwi] at hlt'
  constructor
  · intro hRw
    obtain ⟨aux₀, _, hall₀⟩ := hcomp w (fun _ ↦ false) (hraw.mp hRw)
    let aux : Fin (parsSplitRawCNF raw 0).2 → Bool := fun a ↦ aux₀ a.val
    refine ⟨aux, fun c hc ↦ ?_, fun aux' haux' ↦ funext fun a ↦ ?_⟩
    · rw [evalGadgetClause_congr (a₂ := aux₀) (fun j hj ↦ by simp [finAuxFun, aux, hj]) (hb c hc)]
      exact hall₀ c hc
    · have hagree := huniq w (finAuxFun aux') (finAuxFun aux)
        (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
        haux' (fun c hc ↦ by
          rw [evalGadgetClause_congr (a₂ := aux₀) (fun j hj ↦ by simp [finAuxFun, aux, hj])
            (hb c hc)]
          exact hall₀ c hc) a.val a.isLt
      simpa [finAuxFun, a.isLt] using hagree
  · rintro ⟨aux, haux, _⟩
    exact hraw.mpr (hsound w (fun _ ↦ false) (finAuxFun aux)
      (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) haux)

/-- Padding unit-false clauses `¬z ∨ ¬z ∨ ¬z` fixing every auxiliary index `a ∈ [k, B)` to
`false`. -/
@[expose] def parsPadClauses {M : ℕ} (k B : ℕ) : List (GadgetClause M) :=
  (List.range (B - k)).map fun d ↦
    ((.inr (k + d), false), (.inr (k + d), false), (.inr (k + d), false))

/-- Compiled clauses of `R` padded to uniform auxiliary slot width `B`. -/
@[expose] def parsCompiledClauses {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool) :
    List (GadgetClause M) :=
  let res := parsCompileBoolRel R
  res.1 ++ parsPadClauses res.2 B

/-- All clauses in `parsCompiledClauses B R` have auxiliary variable indices strictly below `B`
whenever `(parsCompileBoolRel R).2 ≤ B`. -/
lemma parsCompiledClauses_auxLt {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) :
    ∀ c ∈ parsCompiledClauses B R, clauseAuxLt B c := by
  intro c hc
  rw [parsCompiledClauses] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact clauseAuxLt_mono hB ((parsCompileBoolRel_spec R).1 c hc)
  · rw [parsPadClauses, List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    have hd_lt : (parsCompileBoolRel R).2 + d < B := by
      have := List.mem_range.mp hd
      omega
    exact ⟨hd_lt, hd_lt, hd_lt⟩

/-- Direct soundness extraction for `parsCompileBoolRel`: any auxiliary vector satisfying
`(parsCompileBoolRel R).1` on `w` witnesses `R w = true`. -/
lemma eval_of_parsCompileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool)
    (w : Fin M → Bool) (aux : Fin (parsCompileBoolRel R).2 → Bool)
    (hsat : ∀ c ∈ (parsCompileBoolRel R).1, evalGadgetClause w (finAuxFun aux) c = true) :
    R w = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
    split_ifs at ha
    have hcl' := Option.some.inj ha
    subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
    trivial
  have hsound := (parsSplitRawCNF_spec raw 0 hlt).2.2.1 w (fun _ ↦ false) (finAuxFun aux)
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) hsat
  by_contra hRw
  have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
    List.mem_filterMap.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
  rcases List.any_eq_true.mp (hsound _ hmem) with ⟨l, hl, hlt'⟩
  rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
  change (w i == !(w i)) = true at hlt'
  cases hwi : w i <;> simp [hwi] at hlt'

/-- Parsimony and exactness of `parsCompiledClauses B R` at uniform auxiliary width `B`:
`R w = true` iff there exists a unique `aux : Fin B → Bool` satisfying every clause. -/
theorem parsCompiledClauses_spec {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) (w : Fin M → Bool) :
    R w = true ↔
      ∃! aux : Fin B → Bool,
        ∀ c ∈ parsCompiledClauses B R, evalGadgetClause w (finAuxFun aux) c = true := by
  have ⟨hb, hspec⟩ := parsCompileBoolRel_spec R
  constructor
  · intro hRw
    obtain ⟨aux₀, haux₀, huniq₀⟩ := (hspec w).mp hRw
    let aux : Fin B → Bool := fun a ↦
      if ha : a.val < (parsCompileBoolRel R).2 then aux₀ ⟨a.val, ha⟩ else false
    have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux j = finAuxFun aux₀ j :=
      fun j hj ↦ by simp [finAuxFun, aux, hj, lt_of_lt_of_le hj hB]
    refine ⟨aux, fun c hc ↦ ?_, fun aux' haux' ↦ funext fun a ↦ ?_⟩
    · rw [parsCompiledClauses] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [evalGadgetClause_congr hfin (hb c hc)]
        exact haux₀ c hc
      · rw [parsPadClauses, List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩
        have hltB : (parsCompileBoolRel R).2 + d < B := by
          have := List.mem_range.mp hd; omega
        have hnlt : ¬ ((parsCompileBoolRel R).2 + d < (parsCompileBoolRel R).2) := by omega
        rw [evalGadgetClause_def, evalGadgetLit_inr]
        simp [finAuxFun, aux, hltB, hnlt]
    · by_cases ha : a.val < (parsCompileBoolRel R).2
      · let aux'₀ : Fin (parsCompileBoolRel R).2 → Bool :=
          fun b ↦ aux' ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
        have hsat' : ∀ c ∈ (parsCompileBoolRel R).1,
            evalGadgetClause w (finAuxFun aux'₀) c = true := fun c hc ↦ by
          have hc' := haux' c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)
          have hcong : evalGadgetClause w (finAuxFun aux'₀) c =
              evalGadgetClause w (finAuxFun aux') c :=
            evalGadgetClause_congr (fun j hj ↦ by
              have hlt : j < B := lt_of_lt_of_le hj hB
              simp [finAuxFun, aux'₀, hj, hlt]) (hb c hc)
          exact hcong.trans hc'
        have heq₀ := huniq₀ aux'₀ hsat'
        have ha_eq : aux'₀ ⟨a.val, ha⟩ = aux₀ ⟨a.val, ha⟩ := congrFun heq₀ ⟨a.val, ha⟩
        simpa [aux, aux'₀, ha] using ha_eq
      · let d := a.val - (parsCompileBoolRel R).2
        have hd_mem : d ∈ List.range (B - (parsCompileBoolRel R).2) :=
          List.mem_range.mpr (by omega)
        have hpad : ((.inr a.val, false), (.inr a.val, false), (.inr a.val, false)) ∈
            parsCompiledClauses B R := by
          rw [parsCompiledClauses]
          refine List.mem_append_right _ (List.mem_map.mpr ⟨d, hd_mem, ?_⟩)
          have hadd : (parsCompileBoolRel R).2 + d = a.val := by dsimp only [d]; omega
          rw [hadd]
        have hpc := haux' _ hpad
        rw [evalGadgetClause_def, evalGadgetLit_inr] at hpc
        simp only [Bool.or_self, finAuxFun, a.isLt, ↓reduceDIte, beq_false,
          Bool.not_eq_true'] at hpc
        simpa [aux, ha] using hpc
  · rintro ⟨aux, haux, _⟩
    let aux₀ : Fin (parsCompileBoolRel R).2 → Bool := fun b ↦ aux ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
    have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux₀ j = finAuxFun aux j :=
      fun j hj ↦ by
        have hlt : j < B := lt_of_lt_of_le hj hB
        simp [finAuxFun, aux₀, hj, hlt]
    exact eval_of_parsCompileBoolRel R w aux₀ fun c hc ↦ by
      rw [evalGadgetClause_congr hfin (hb c hc)]
      exact haux c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)

/-- Direct soundness extraction for `parsCompiledClauses`: any auxiliary vector satisfying
`parsCompiledClauses B R` on `w` witnesses `R w = true`. -/
lemma eval_of_parsCompiledClauses {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) (w : Fin M → Bool) (aux : Fin B → Bool)
    (hsat : ∀ c ∈ parsCompiledClauses B R, evalGadgetClause w (finAuxFun aux) c = true) :
    R w = true := by
  let aux₀ : Fin (parsCompileBoolRel R).2 → Bool := fun b ↦ aux ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
  have hb := (parsCompileBoolRel_spec R).1
  have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux₀ j = finAuxFun aux j :=
    fun j hj ↦ by
      have hlt : j < B := lt_of_lt_of_le hj hB
      simp [finAuxFun, aux₀, hj, hlt]
  exact eval_of_parsCompileBoolRel R w aux₀ fun c hc ↦ by
    rw [evalGadgetClause_congr hfin (hb c hc)]
    exact hsat c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)

/-! ### Section 3: Parsimonious Slot-List Instantiation & Bijection -/

/-- Instantiates one parsimonious slot `(g, s)` into concrete 3-SAT clauses using
`parsCompiledClauses B g.2.1`. -/
@[expose] def parsInstSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (parsCompileBoolRel g.2.1).2 ≤ B) (hs : s < len) :
    List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (parsCompiledClauses B g.2.1) B
    (parsCompiledClauses_auxLt B g.2.1 hb) (fun i ↦ (g.2.2 i).val)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
    (N₀ + s * B) (slot_aux_bound le_rfl hs)

/-- Instantiates a list of Boolean constraint gadgets `gs` over `N₀` base variables into a single
parsimonious `ThreeSATInstance` with `N₀ + gs.length * B` variables. -/
@[expose] def parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B,
    (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

/-- Definitional unfolding of `Computability.parsInstGadgetList`. -/
lemma parsInstGadgetList_def {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    parsInstGadgetList B gs hB =
      ⟨N₀ + gs.length * B,
        (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
          parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
        (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩ := rfl

private lemma encode_instantiateGadget' {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.val ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by
      rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

/-- Bit-string encoding formula for `parsInstGadgetList`. -/
theorem encode_parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (parsInstGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (parsCompiledClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]
  dsimp only [parsInstGadgetList]
  congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (parsCompiledClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL
      simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [parsInstSlot, encode_instantiateGadget', ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

private lemma slot_clauses_iff {N₀ B len s : ℕ} (g : GSpec N₀)
    (hb : (parsCompileBoolRel g.2.1).2 ≤ B) (hs : s < len)
    (τ : Fin (N₀ + len * B) → Bool) :
    (∀ c ∈ parsInstSlot B len g s hb hs, c.Satisfies τ) ↔
      ∀ gc ∈ parsCompiledClauses B g.2.1,
        evalGadgetClause
          (fun i ↦ τ ⟨(g.2.2 i).val, lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _)⟩)
          (finAuxFun fun a : Fin B ↦
            τ ⟨N₀ + s * B + a.val,
              lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) (slot_aux_bound le_rfl hs)⟩)
          gc = true := by
  have hlt_slot : N₀ + s * B + B ≤ N₀ + len * B := slot_aux_bound le_rfl hs
  have hauxLt := parsCompiledClauses_auxLt B g.2.1 hb
  have hlit : ∀ (l : GadgetLit g.1) (hl : litAuxLt B l),
      (τ (instantiateGadgetLit (fun i ↦ (g.2.2 i).val)
          (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
          (N₀ + s * B) B hlt_slot l hl).1 =
        (instantiateGadgetLit (fun i ↦ (g.2.2 i).val)
          (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
          (N₀ + s * B) B hlt_slot l hl).2) ↔
      evalGadgetLit (fun i ↦ τ ⟨(g.2.2 i).val, lt_of_lt_of_le (g.2.2 i).isLt
          (Nat.le_add_right _ _)⟩)
        (finAuxFun fun a : Fin B ↦
          τ ⟨N₀ + s * B + a.val, lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) hlt_slot⟩) l =
              true := by
    rintro ⟨i | a, p⟩ hl
    · rw [evalGadgetLit_inl]
      change (τ ⟨(g.2.2 i).val, _⟩ = p) ↔ _
      simp
    · have haB : a < B := hl
      rw [evalGadgetLit_inr]
      change (τ ⟨N₀ + s * B + a, _⟩ = p) ↔ _
      simp [finAuxFun, haB]
  constructor
  · intro hτ gc hgc
    have hc := hτ _ (List.mem_pmap.mpr ⟨gc, hgc, rfl⟩)
    rw [ThreeSATClause.satisfies_iff] at hc
    rw [evalGadgetClause_def, Bool.or_eq_true, Bool.or_eq_true]
    have h1 := hauxLt gc hgc
    exact hc.elim
      (fun h ↦ Or.inl (Or.inl ((hlit gc.1 h1.1).mp h)))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr ((hlit gc.2.1 h1.2.1).mp h)))
        (fun h ↦ Or.inr ((hlit gc.2.2 h1.2.2).mp h)))
  · intro hgc c hc
    rcases List.mem_pmap.mp hc with ⟨gc, hgc', rfl⟩
    have hsat := hgc gc hgc'
    rw [evalGadgetClause_def, Bool.or_eq_true, Bool.or_eq_true] at hsat
    rw [ThreeSATClause.satisfies_iff]
    have h1 := hauxLt gc hgc'
    exact hsat.elim
      (fun h ↦ h.elim (fun h ↦ Or.inl ((hlit gc.1 h1.1).mpr h))
        (fun h ↦ Or.inr (Or.inl ((hlit gc.2.1 h1.2.1).mpr h))))
      (fun h ↦ Or.inr (Or.inr ((hlit gc.2.2 h1.2.2).mpr h)))

/-- Parsimonious bijection between satisfying assignments of `parsInstGadgetList B gs hB` and
base assignments `Fin N₀ → Bool` satisfying every gadget in `gs`. -/
noncomputable def parsInstGadgetListEquiv {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    {τ : Fin (N₀ + gs.length * B) → Bool //
      ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} ≃
    {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} := by
  classical
  let toFun : {τ : Fin (N₀ + gs.length * B) → Bool //
      ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} →
      {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} := fun ⟨τ, hτ⟩ ↦
    ⟨fun u ↦ τ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩, fun g hg ↦ by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
      have hzip : (gs[s], s) ∈ gs.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
      have hslot : ∀ c ∈ parsInstSlot B gs.length gs[s] s (hB _ (List.getElem_mem hs)) hs,
          c.Satisfies τ := fun c hc ↦
        hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
      have hgc := (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs τ).mp hslot
      exact eval_of_parsCompiledClauses B (gs[s]).2.1 (hB _ (List.getElem_mem hs)) _ _ hgc⟩
  let chs (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true)
      (s : ℕ) (hs : s < gs.length) :=
    (parsCompiledClauses_spec B (gs[s]).2.1 (hB _ (List.getElem_mem hs))
      (base ∘ (gs[s]).2.2)).mp (hbase gs[s] (List.getElem_mem hs))
  let slotAux (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true)
      (s : ℕ) : Fin B → Bool := fun a ↦
    if hs : s < gs.length then Classical.choose (chs base hbase s hs).exists a else false
  let mkTau (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true) :
      Fin (N₀ + gs.length * B) → Bool := fun v ↦
    if hv : v.val < N₀ then base ⟨v.val, hv⟩
    else
      have hBpos : 0 < B := by
        by_contra hB0
        have hBeq : B = 0 := by omega
        subst hBeq
        omega
      slotAux base hbase ((v.val - N₀) / B) ⟨(v.val - N₀) % B, Nat.mod_lt _ hBpos⟩
  let invFun : {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} →
      {τ : Fin (N₀ + gs.length * B) → Bool //
        ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} := fun ⟨base, hbase⟩ ↦
    ⟨mkTau base hbase, fun c hc ↦ by
      rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc'⟩
      rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
      have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
      have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
      have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget)
      subst hgs
      refine (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs (mkTau base hbase)).mpr
        ?_ c hc'
      intro gc hgc
      have hspec := Classical.choose_spec (chs base hbase s hs).exists gc hgc
      have hbase_eq :
          (fun i ↦ mkTau base hbase
            ⟨((gs[s]).2.2 i).val, lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)⟩) =
          base ∘ (gs[s]).2.2 := funext fun i ↦ by
        simp [mkTau, ((gs[s]).2.2 i).isLt]
      have haux_eq :
          (fun a : Fin B ↦ mkTau base hbase
            ⟨N₀ + s * B + a.val,
              lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _)
                (slot_aux_bound le_rfl hs)⟩) =
          Classical.choose (chs base hbase s hs).exists := funext fun a ↦ by
        have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
        have hnlt : ¬ (N₀ + s * B + a.val < N₀) := by omega
        have hdiv : (N₀ + s * B + a.val - N₀) / B = s := by
          rw [show N₀ + s * B + a.val - N₀ = a.val + s * B by omega, Nat.mul_comm s B,
            Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
        have hmod : (N₀ + s * B + a.val - N₀) % B = a.val := by
          rw [show N₀ + s * B + a.val - N₀ = a.val + s * B by omega, Nat.mul_comm s B,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        have hfin : (⟨(N₀ + s * B + a.val - N₀) % B, Nat.mod_lt _ hBpos⟩ : Fin B) = a :=
          Fin.ext hmod
        dsimp only [mkTau]
        rw [dite_eq_right hnlt, hfin, hdiv]
        dsimp only [slotAux]
        exact dite_eq_left hs
      rw [hbase_eq, haux_eq]
      exact hspec⟩
  refine ⟨toFun, invFun, fun ⟨τ, hτ⟩ ↦ Subtype.ext <| funext fun v ↦ ?_,
    fun ⟨base, hbase⟩ ↦ Subtype.ext <| funext fun u ↦ ?_⟩
  · by_cases hv : v.val < N₀
    · simp [toFun, invFun, mkTau, hv]
    · have hv_ge : N₀ ≤ v.val := by omega
      have hBpos : 0 < B := by
        by_contra hB0
        have hBeq : B = 0 := by omega
        subst hBeq
        omega
      let s := (v.val - N₀) / B
      let a : Fin B := ⟨(v.val - N₀) % B, Nat.mod_lt _ hBpos⟩
      have hsub_lt : v.val - N₀ < B * gs.length := calc
        v.val - N₀ < gs.length * B := by have := v.isLt; omega
        _ = B * gs.length := Nat.mul_comm _ _
      have hs : s < gs.length := Nat.div_lt_of_lt_mul hsub_lt
      have hv_eq : N₀ + s * B + a.val = v.val := by
        have hdm : B * s + a.val = v.val - N₀ := Nat.div_add_mod (v.val - N₀) B
        rw [Nat.mul_comm] at hdm
        omega
      have hzip : (gs[s], s) ∈ gs.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
      have hslot : ∀ c ∈ parsInstSlot B gs.length gs[s] s (hB _ (List.getElem_mem hs)) hs,
          c.Satisfies τ := fun c hc ↦
        hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
      have hgc := (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs τ).mp hslot
      have hch := chs (toFun ⟨τ, hτ⟩).val (toFun ⟨τ, hτ⟩).property s hs
      have huniq : (fun b : Fin B ↦ τ ⟨N₀ + s * B + b.val,
          lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _)
            (slot_aux_bound le_rfl hs)⟩) =
          Classical.choose hch.exists :=
        hch.unique hgc (Classical.choose_spec hch.exists)
      have ha_eq : τ ⟨N₀ + s * B + a.val,
          lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _)
            (slot_aux_bound le_rfl hs)⟩ =
          Classical.choose hch.exists a := congrFun huniq a
      dsimp only [invFun, mkTau]
      rw [dite_eq_right hv]
      change slotAux (toFun ⟨τ, hτ⟩).val (toFun ⟨τ, hτ⟩).property s a = τ v
      dsimp only [slotAux]
      rw [dite_eq_left hs, ← ha_eq]
      exact congrArg τ (Fin.ext hv_eq)
  · simp [toFun, invFun, mkTau, u.isLt]

/-- Exact cardinality of satisfying assignments of `parsInstGadgetList B gs hB` equals `Nat.card`
of satisfying base assignments `Fin N₀ → Bool`. -/
theorem natCard_parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    Nat.card {τ : Fin (parsInstGadgetList B gs hB).numVars → Bool //
        ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} =
      Nat.card {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} :=
  Nat.card_congr (parsInstGadgetListEquiv B gs hB)

end Computability
