module

public import PaperLib.Computability.Complexity.CookLevin.ParsimoniousCodecs
public import PaperLib.Computability.Complexity.CookLevin.ParsimoniousGadgets
public import PaperLib.Computability.Complexity.CookLevin.Tableau

/-!
# Parsimonious Cook–Levin Spacetime Tableau and Witness Bijection

Strengthens `PaperLib.Computability.Complexity.CookLevin.Tableau` to a strictly parsimonious
Boolean gadget tableau (`Computability.TableauParams.parsTableauGadgets`,
`Computability.TableauParams.parsTableauInstance`) over canonical finite-width bit codecs from
`PaperLib.Computability.Complexity.CookLevin.ParsimoniousCodecs`, and establishes an explicit
bijection (`Computability.TableauParams.parsTableauInstanceEquiv`) between satisfying truth
assignments of `P.parsTableauInstance` and accepting binary witnesses `w : List Bool` with
`w.length ≤ P.Q`.

## Main declarations

- `Computability.TableauParams.parsInitCellGadget`: parsimonious initial tape cell gadget.
- `Computability.TableauParams.parsStepGadgets`: parsimonious transition gadgets at step `t`.
- `Computability.TableauParams.parsTableauGadgets`: complete parsimonious tableau gadget list.
- `Computability.TableauParams.parsTableauGadgets_aux_le`: uniform auxiliary variable bound.
- `Computability.TableauParams.parsTableauInstance`: compiled parsimonious 3-SAT instance.
- `Computability.TableauParams.parsTableauInstanceEquiv`: exact satisfying-assignment / witness
  bijection.
- `Computability.TableauParams.natCard_parsTableauInstance`: exact satisfying-assignment
  cardinality identity.

## References

* Gäher & Kunze (2021), Mechanising Complexity Theory: The Cook-Levin Theorem in Coq, ITP 2021 —
  prior Coq mechanization of the Cook–Levin theorem.
* Balbach (2023), The Cook-Levin Theorem, Archive of Formal Proofs — prior Isabelle/HOL
  mechanization of the Cook–Levin theorem.
* Cook (1971), The complexity of theorem-proving procedures, STOC 1971; Levin (1973), Universal
  sequential search problems — classical Cook–Levin theorem missing from annotations.
* Simon (1975/1977), On Some Central Problems in Computational Complexity / On the difference
  between one and many, ICALP 1977 — classical parsimonious Cook–Levin reduction.
* Prior mechanization — Coq (Coq Library of Undecidability Proofs): Gäher & Kunze (ITP 2021),
  Mechanising Complexity Theory: The Cook-Levin Theorem in Coq.
* Prior mechanization — Isabelle/HOL (AFP): Frank J. Balbach (2023), The Cook-Levin Theorem.
-/

public section

namespace Computability

open Turing

private lemma parsCompile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelInitCtrl M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma parsCompile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelCtrl M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma parsCompile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelFixSym M none)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma parsCompile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelWitnessCell M inR)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma parsCompile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelWitnessBlank M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelAccept M acc)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (parsCompileBoolRel (parsRelHead M k)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup (f := fun k' ↦ (parsCompileBoolRel (parsRelHead M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma parsCompile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (parsCompileBoolRel (parsRelFixSym M (some c))).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup (f := fun c' ↦ (parsCompileBoolRel (parsRelFixSym M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (parsCompileBoolRel (parsRelCell M k z l)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-! ### Section 1: Parsimonious Tableau Gadgets and Instance -/

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

/-- Parsimonious initial cell gadget for `(k, j)` at `t = 0`. -/
@[expose] def parsInitCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, parsRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, parsRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, parsRelFixSym P.M none, w⟩

/-- Definitional unfolding of `TableauParams.parsInitCellGadget`. -/
lemma parsInitCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.parsInitCellGadget k j hj =
      let w := P.wiresCell 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, parsRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, parsRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, parsRelFixSym P.M none, w⟩ := rfl

/-- Parsimonious gadgets at time step `t < T`: one `parsRelCtrl`, `nK` parsimonious head checks,
and `nK * S` parsimonious cell steps. -/
@[expose] def parsStepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
        P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
          P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars))

/-- Definitional unfolding of `TableauParams.parsStepGadgets`. -/
lemma parsStepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.parsStepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
              P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars)) := rfl

/-- Exact gadget count in `P.parsStepGadgets t ht`. -/
@[simp] lemma length_parsStepGadgets (t : ℕ) (ht : t < P.T) :
    (P.parsStepGadgets t ht).length = 1 + P.M.nK + P.M.nK * P.S := by
  rw [parsStepGadgets_def]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_flatMap,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Complete parsimonious gadget list for the Cook–Levin tableau (adding a final canonical `none`
head-symbol check on `headSym(T)` alongside `microRelAccept`). -/
@[expose] def parsTableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.parsInitCellGadget k j.val j.isLt) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
    fun r _ ↦ by have := r.isLt; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.parsStepGadgets t.val t.isLt) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩,
   ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩]

/-- Definitional unfolding of `TableauParams.parsTableauGadgets`. -/
lemma parsTableauGadgets_def :
    P.parsTableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.parsInitCellGadget k j.val j.isLt) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.parsStepGadgets t.val t.isLt) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩,
       ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩] := rfl

/-- Exact total gadget count in `P.parsTableauGadgets`. -/
@[simp] lemma length_parsTableauGadgets :
    P.parsTableauGadgets.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 2 := by
  rw [parsTableauGadgets_def]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.length_map, List.length_pmap, List.length_finRange, length_parsStepGadgets,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- Every gadget in `P.parsTableauGadgets` uses at most
`parsMicroAuxBound P.M P.inR P.isAcceptSym` auxiliary variables. -/
theorem parsTableauGadgets_aux_le :
    ∀ g ∈ P.parsTableauGadgets,
      (parsCompileBoolRel g.2.1).2 ≤ parsMicroAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [parsTableauGadgets_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | (rfl | rfl)
  · exact parsCompile_initCtrl_le P.M P.inR P.isAcceptSym
  · rw [parsInitCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      by_cases h1 : j.val < P.inSyms.length
      · rw [dite_eq_left h1]; exact parsCompile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dite_eq_right h1]
        by_cases h2 : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left h2]; exact parsCompile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [ite_eq_right h2]; exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [ite_eq_right hk]; exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym
  · exact parsCompile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact parsCompile_ctrl_le P.M P.inR P.isAcceptSym
    · exact parsCompile_head_le P.M P.inR P.isAcceptSym k
    · exact parsCompile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact parsCompile_accept_le P.M P.inR P.isAcceptSym
  · exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym

/-- The canonical parsimonious 3-SAT instance produced by compiling `P.parsTableauGadgets`. -/
@[expose] def parsTableauInstance : ThreeSATInstance :=
  parsInstGadgetList (parsMicroAuxBound P.M P.inR P.isAcceptSym) P.parsTableauGadgets
    P.parsTableauGadgets_aux_le

/-- Definitional unfolding of `TableauParams.parsTableauInstance`. -/
lemma parsTableauInstance_def :
    P.parsTableauInstance =
      parsInstGadgetList (parsMicroAuxBound P.M P.inR P.isAcceptSym) P.parsTableauGadgets
        P.parsTableauGadgets_aux_le := rfl

/-- Exact variable count of `P.parsTableauInstance`. -/
@[simp] lemma parsTableauInstance_numVars :
    P.parsTableauInstance.numVars =
      P.numBaseVars +
        (1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 2) *
          parsMicroAuxBound P.M P.inR P.isAcceptSym := by
  rw [parsTableauInstance_def, parsInstGadgetList_def]
  dsimp only
  rw [length_parsTableauGadgets]

/-! ### Section 2: Wire-Composition Helpers & Canonical Base Equivalence -/

private lemma getElem?_microStepStk' {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (microStepStk prog k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match prog pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [microStepStk_def]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [ite_eq_left hjS]; exact List.getElem?_eq_none (by omega)
        · rw [ite_eq_right hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

private lemma microRelWitnessBlank_comp_appendWires' (base : Fin P.numBaseVars → Bool)
    (u v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelWitnessBlank P.M (base ∘ appendWires u v) =
      match decodeOptFinBits P.M.C (base ∘ u) with
      | none => decide (decodeOptFinBits P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBSym P.M + i.val, Nat.add_lt_add_left i.isLt _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelWitnessBlank_def, h0, h1]; simp only
  cases decodeOptFinBits P.M.C (base ∘ u) <;> rfl

private lemma microRelAccept_comp_appendWires' (base : Fin P.numBaseVars → Bool)
    (u : Fin (microBCtrl P.M) → Fin P.numBaseVars)
    (v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelAccept P.M P.isAcceptSym (base ∘ appendWires u v) =
      match (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).1,
            (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).2,
            decodeOptFinBits P.M.C (base ∘ v) with
      | none, some _, some sym => P.isAcceptSym sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBCtrl P.M + i.val, Nat.add_lt_add_left i.isLt _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelAccept_def, h0, h1]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases decodeOptFinBits P.M.C (base ∘ v) <;> rfl

private lemma parsRelCtrl_comp_wiresCtrlStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) :
    parsRelCtrl P.M (base ∘ P.wiresCtrlStep t ht) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht))
      let c1Bits := base ∘ P.wiresCtrl (t + 1) ht
      let c1 := decodeCtrlBits P.M.nPC P.M.nσ c1Bits
      (match c0.2, c1.2 with
       | some v0, some v1 =>
         let nxt := microStepCtrl P.M.prog c0.1 v0 hs
         decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
       | _, _ => false) && isCanonCtrlBits P.M.nPC P.M.nσ c1Bits := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresHead t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresHead t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl (t + 1) ht := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCtrl (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [parsRelCtrl_def, microRelCtrl_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

private lemma parsRelHead_comp_wiresHeadCheck (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    parsRelHead P.M k (base ∘ P.wiresHeadCheck t ht k) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht)
      let hsBits := base ∘ P.wiresHead t ht
      let hs := decodeOptFinBits P.M.C hsBits
      let top := decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k 0 P.S_pos)
      isCanonOptFinBits P.M.C hsBits &&
        match c0.1, c0.2 with
        | none, some _ => decide (hs = none)
        | some pc, some _ =>
          match P.M.prog pc with
          | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
          | _ => decide (hs = none)
        | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresHead t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresHead t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t ht k 0 P.S_pos := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCell t ht k 0 P.S_pos) (Fin.ext (by dsimp only; omega))
  rw [parsRelHead_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

private lemma parsRelCell_comp_wiresCellStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    parsRelCell P.M k (j == 0) (j + 1 == P.S) (base ∘ P.wiresCellStep t ht k j hj) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let left := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj)
      let right := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let nextBits := base ∘ P.wiresCell (t + 1) ht k j hj
      let next := decodeOptFinBits P.M.C nextBits
      (match c0.1, c0.2 with
       | none, some _ => decide (next = cur)
       | some pc, some v0 =>
         match P.M.prog pc with
         | .push k' f _ =>
           if k' = k then decide (next = if j == 0 then some (f v0) else left)
           else decide (next = cur)
         | .pop k' _ _ =>
           if k' = k then decide (next = if j + 1 == P.S then none else right)
           else decide (next = cur)
         | _ => decide (next = cur)
       | _, _ => false) && isCanonOptFinBits P.M.C nextBits := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 2 * microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 3 * microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCell (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [parsRelCell_def, microRelCell_def, h0, h1, h2, h3, h4]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

private lemma filterMap_range_getElem?_of_mono' {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

private def parsCanonicalBaseNat
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.rowStride
  let r := u % P.rowStride
  let cfg := cfgAt t
  if hr1 : r < microBCtrl P.M then
    encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < microBCtrl P.M + microBSym P.M then
    encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2)
      ⟨r - microBCtrl P.M, by rw [microBSym_def] at hr2; omega⟩
  else
    let rem := r - (microBCtrl P.M + microBSym P.M)
    let kj := rem / microBSym P.M
    let b := rem % microBSym P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      encodeOptFinBits P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?)
        ⟨b, Nat.mod_lt _ (by rw [microBSym_def]; exact bitWidth_pos _)⟩
    else false

private def parsCanonicalBase
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.numBaseVars) : Bool :=
  P.parsCanonicalBaseNat cfgAt u.val

private lemma rowStride_pos' : 0 < P.rowStride := by
  have := bitWidth_pos (P.M.C + 1)
  rw [rowStride_def, microBSym_def]
  omega

private lemma parsCanonicalBase_wiresCtrl
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.parsCanonicalBase cfgAt ∘ P.wiresCtrl t ht =
      encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.val < P.rowStride := by have := i.isLt; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt (t * P.rowStride + i.val) = _
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + i.val) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + i.val) % P.rowStride = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.isLt, ↓reduceDIte]

private lemma parsCanonicalBase_wiresHead
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.parsCanonicalBase cfgAt ∘ P.wiresHead t ht =
      encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : microBCtrl P.M + i.val < P.rowStride := by have := i.isLt; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt (t * P.rowStride + microBCtrl P.M + i.val) = _
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + microBCtrl P.M + i.val) / P.rowStride = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.rowStride + microBCtrl P.M + i.val) % P.rowStride =
      microBCtrl P.M + i.val := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (microBCtrl P.M + i.val < microBCtrl P.M) by omega,
    Nat.add_lt_add_left i.isLt (microBCtrl P.M), ↓reduceDIte]
  exact congrArg (encodeOptFinBits P.M.C _) (Fin.ext (by simp))

private lemma parsCanonicalBase_wiresCell
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.parsCanonicalBase cfgAt ∘ P.wiresCell t ht k j hj =
      encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.val * P.S + j < P.M.nK * P.S := by
    calc k.val * P.S + j < k.val * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.val + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.isLt
  have hkjb : (k.val * P.S + j) * microBSym P.M + i.val < P.M.nK * P.S * microBSym P.M := by
    calc (k.val * P.S + j) * microBSym P.M + i.val
        < (k.val * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left i.isLt _
      _ = (k.val * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  let off := microBCtrl P.M + microBSym P.M + ((k.val * P.S + j) * microBSym P.M + i.val)
  have hoff_rs : off < P.rowStride := by dsimp only [off]; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt
    (t * P.rowStride + microBCtrl P.M + microBSym P.M + (k.val * P.S + j) * microBSym P.M +
        i.val) = _
  have hval : t * P.rowStride + microBCtrl P.M + microBSym P.M +
      (k.val * P.S + j) * microBSym P.M + i.val = t * P.rowStride + off := by
          dsimp only [off]; omega
  rw [hval]
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + off) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + off) % P.rowStride = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (microBCtrl P.M + microBSym P.M) =
      (k.val * P.S + j) * microBSym P.M + i.val := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < microBSym P.M := by rw [microBSym_def]; exact bitWidth_pos _
  have hdiv1 : ((k.val * P.S + j) * microBSym P.M + i.val) / microBSym P.M = k.val * P.S + j := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.isLt,
      Nat.add_zero]
  have hmod1 : ((k.val * P.S + j) * microBSym P.M + i.val) % microBSym P.M = i.val := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hdiv2 : (k.val * P.S + j) / P.S = k.val := by
    rw [Nat.mul_comm k.val P.S, Nat.mul_add_div P.S_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.val * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.val P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < microBCtrl P.M) by dsimp only [off]; omega,
    show ¬ (off < microBCtrl P.M + microBSym P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.isLt, hk_eq]

private lemma eq_parsCanonicalBase_of_wires (base : Fin P.numBaseVars → Bool)
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hctrl : ∀ t (ht : t ≤ P.T),
      base ∘ P.wiresCtrl t ht = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1)
    (hhead : ∀ t (ht : t ≤ P.T),
      base ∘ P.wiresHead t ht =
        encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2))
    (hcell : ∀ t (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell t ht k j hj = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?)) :
    base = P.parsCanonicalBase cfgAt := by
  funext u
  let t := u.val / P.rowStride
  let r := u.val % P.rowStride
  have hu_num : u.val < (P.T + 1) * P.rowStride := by
    rw [← numBaseVars_def]; exact u.isLt
  have ht_lt : t < P.T + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ht : t ≤ P.T := Nat.lt_succ_iff.mp ht_lt
  have hr_lt : r < P.rowStride := Nat.mod_lt _ P.rowStride_pos'
  have hut : u.val = t * P.rowStride + r := by
    have hdm := Nat.div_add_mod u.val P.rowStride
    dsimp only [t, r]; linarith
  by_cases hr1 : r < microBCtrl P.M
  · have hu_w : u = P.wiresCtrl t ht ⟨r, hr1⟩ :=
      Fin.ext (by rw [wiresCtrl_val, ctrlVar_def, hut])
    rw [hu_w]
    calc
      base (P.wiresCtrl t ht ⟨r, hr1⟩) = (base ∘ P.wiresCtrl t ht) ⟨r, hr1⟩ := rfl
      _ = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 ⟨r, hr1⟩ :=
          congrFun (hctrl t ht) ⟨r, hr1⟩
      _ = (P.parsCanonicalBase cfgAt ∘ P.wiresCtrl t ht) ⟨r, hr1⟩ :=
          congrFun (P.parsCanonicalBase_wiresCtrl cfgAt t ht).symm ⟨r, hr1⟩
  · by_cases hr2 : r < microBCtrl P.M + microBSym P.M
    · let b : Fin (microBSym P.M) := ⟨r - microBCtrl P.M, by omega⟩
      have hu_w : u = P.wiresHead t ht b :=
        Fin.ext (by rw [wiresHead_val, headVar_def, hut]; dsimp only [b]; omega)
      rw [hu_w]
      calc
        base (P.wiresHead t ht b) = (base ∘ P.wiresHead t ht) b := rfl
        _ = encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) b :=
            congrFun (hhead t ht) b
        _ = (P.parsCanonicalBase cfgAt ∘ P.wiresHead t ht) b :=
            congrFun (P.parsCanonicalBase_wiresHead cfgAt t ht).symm b
    · have hrs : P.rowStride =
          microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
        P.rowStride_def
      let rem := r - (microBCtrl P.M + microBSym P.M)
      have hrem_lt : rem < P.M.nK * P.S * microBSym P.M := by omega
      have hbSym_pos : 0 < microBSym P.M := by rw [microBSym_def]; exact bitWidth_pos _
      let kj := rem / microBSym P.M
      have hkj_lt : kj < P.M.nK * P.S := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let b : Fin (microBSym P.M) := ⟨rem % microBSym P.M, Nat.mod_lt _ hbSym_pos⟩
      let k : Fin P.M.nK := ⟨kj / P.S, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j := kj % P.S
      have hj : j < P.S := Nat.mod_lt _ P.S_pos
      have hrem_eq : rem = (k.val * P.S + j) * microBSym P.M + b.val := by
        have h1 : P.S * (kj / P.S) + kj % P.S = kj := Nat.div_add_mod kj P.S
        have h2 : microBSym P.M * (rem / microBSym P.M) + rem % microBSym P.M = rem :=
          Nat.div_add_mod rem (microBSym P.M)
        have hk_eq : k.val * P.S + j = kj := by dsimp only [k, j]; rw [Nat.mul_comm]; exact h1
        dsimp only [b]; rw [hk_eq]; dsimp only [kj]; rw [Nat.mul_comm]; exact h2.symm
      have hu_w : u = P.wiresCell t ht k j hj b := Fin.ext (by
        rw [wiresCell_val, cellVar_def, hut]
        have hrem_sub : r = microBCtrl P.M + microBSym P.M + rem := by dsimp only [rem]; omega
        rw [hrem_sub, hrem_eq]; omega)
      rw [hu_w]
      calc
        base (P.wiresCell t ht k j hj b) = (base ∘ P.wiresCell t ht k j hj) b := rfl
        _ = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) b :=
            congrFun (hcell t ht k j hj) b
        _ = (P.parsCanonicalBase cfgAt ∘ P.wiresCell t ht k j hj) b :=
            congrFun (P.parsCanonicalBase_wiresCell cfgAt t ht k j hj).symm b

private lemma parsTableau_sound_step (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.parsStepGadgets t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : base ∘ P.wiresCtrl t (Nat.le_of_lt ht0) =
      encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1)
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell t (Nat.le_of_lt ht0) k j hj =
        encodeOptFinBits P.M.C ((cfg.2.2 k)[j]?)) :
    let cfg' := microStep P.M.prog cfg
    base ∘ P.wiresHead t (Nat.le_of_lt ht0) =
      encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2) ∧
    base ∘ P.wiresCtrl (t + 1) ht0 =
      encodeCtrlBits P.M.nPC P.M.nσ cfg'.1 cfg'.2.1 ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell (t + 1) ht0 k j hj =
        encodeOptFinBits P.M.C ((cfg'.2.2 k)[j]?) := by
  have hctrl_dec : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1) := by
    rw [hctrl_t, decodeCtrlBits_encodeCtrlBits]
  have hcell_dec : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]? := fun k j hj ↦ by
    rw [hcell_t k j hj, decodeOptFinBits_encodeOptFinBits]
  have hhead_k : ∀ k : Fin P.M.nK,
      parsRelHead P.M k (base ∘ P.wiresHeadCheck t (Nat.le_of_lt ht0) k) = true := fun k ↦
    h_step ⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
      P.wiresHeadCheck t (Nat.le_of_lt ht0) k⟩
      (by simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
  have hhead_canon : isCanonOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht0)) = true := by
    have h0 := hhead_k (P.M.eK tm.k₀)
    rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0)] at h0
    exact (Bool.and_eq_true _ _ |>.mp h0).1
  have hhead_val : decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht0)) =
      microReadHead P.M.prog cfg.1 cfg.2.2 := by
    rw [microReadHead_def]
    rcases hcfg1 : cfg.1 with _ | pc
    · have h0 := hhead_k (P.M.eK tm.k₀)
      rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h0).2
    · rcases hprog : P.M.prog pc with
        ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k k'
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1,
          hcell_dec k' 0 P.S_pos] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        simp only [↓reduceIte] at hm
        dsimp only; rw [hprog]; dsimp only
        rw [of_decide_eq_true hm, List.head?_eq_getElem?]
      · have h0 := hhead_k k'
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1,
          hcell_dec k' 0 P.S_pos] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        simp only [↓reduceIte] at hm
        dsimp only; rw [hprog]; dsimp only
        rw [of_decide_eq_true hm, List.head?_eq_getElem?]
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
  have hhead_bits : base ∘ P.wiresHead t (Nat.le_of_lt ht0) =
      encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2) :=
    (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hhead_canon, hhead_val⟩
  refine ⟨hhead_bits, ?_, fun k j hj ↦ ?_⟩
  · have hctrl_sat : parsRelCtrl P.M (base ∘ P.wiresCtrlStep t ht0) = true :=
      h_step ⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M, P.wiresCtrlStep t ht0⟩
        (by simp [parsStepGadgets_def])
    rw [P.parsRelCtrl_comp_wiresCtrlStep base t ht0, hctrl_dec, hhead_val] at hctrl_sat
    dsimp only at hctrl_sat
    rcases Bool.and_eq_true _ _ |>.mp hctrl_sat with ⟨hrel, hcan⟩
    rcases hc1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) with
      ⟨opc1, _ | v1⟩
    · rw [hc1] at hrel; cases hrel
    · rw [hc1] at hrel; dsimp only at hrel
      rcases of_decide_eq_true hrel with ⟨hopc1, hv1⟩
      have hdec1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) =
          ((microStep P.M.prog cfg).1, some (microStep P.M.prog cfg).2.1) := by
        rw [hc1, microStep_def, hopc1, hv1]
      exact (isCanonCtrlBits_and_decodeCtrlBits_iff _ _ _).mp ⟨hcan, hdec1⟩
  · have hcs := h_step
      ⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j == 0) (j + 1 == P.S),
        P.wiresCellStep t ht0 k j hj⟩
      (by simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.parsRelCell_comp_wiresCellStep base t ht0 k j hj, hctrl_dec] at hcs
    dsimp only at hcs
    rcases Bool.and_eq_true _ _ |>.mp hcs with ⟨hrel, hcan⟩
    have hnext_dec : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
        ((microStep P.M.prog cfg).2.2 k)[j]? := by
      rw [microStep_def]; dsimp only
      rw [getElem?_microStepStk' P.M.prog k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
      rcases hcfg1 : cfg.1 with _ | pc
      · rw [hcfg1] at hrel; dsimp only at hrel ⊢
        exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
      · rw [hcfg1] at hrel; dsimp only at hrel ⊢
        rcases hprog : P.M.prog pc with
          ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          by_cases hk' : k' = k
          · rw [ite_eq_left hk'] at hrel ⊢
            have hnx := of_decide_eq_true hrel
            by_cases hj0 : j = 0
            · simpa [hj0] using hnx
            · have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                  decodeOptFinBits P.M.C
                    (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
                simpa [hj0] using hnx
              simpa [hj0] using hnx'.trans (hcell_dec k (j - 1) (by omega))
          · rw [ite_eq_right hk'] at hrel ⊢; exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          by_cases hk' : k' = k
          · rw [ite_eq_left hk'] at hrel ⊢
            have hnx := of_decide_eq_true hrel
            by_cases hjS : j + 1 = P.S
            · simpa [hjS] using hnx
            · have hjlt : j + 1 < P.S := by omega
              have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                  decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k
                    (if j + 1 < P.S then j + 1 else j)
                    (by rw [ite_eq_left hjlt]; exact hjlt)) := by
                simpa [hjS] using hnx
              simpa [hjS] using hnx'.trans ((hcell_dec k (if j + 1 < P.S then j + 1 else j)
                (by rw [ite_eq_left hjlt]; exact hjlt)).trans (by simp [hjlt]))
          · rw [ite_eq_right hk'] at hrel ⊢; exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hcan, hnext_dec⟩

private lemma parsTableau_base_extract (base : Fin P.numBaseVars → Bool)
    (hg_mem : ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ (∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true) ∧
      base = P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t] initCfg) := by
  have h_initCtrl : microRelInitCtrl P.M (base ∘ P.wiresCtrl 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩
      (by simp [parsTableauGadgets_def])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.parsInitCellGadget k j.val j.isLt).2.1
        (base ∘ (P.parsInitCellGadget k j.val j.isLt).2.2) = true := fun k j ↦ hg_mem _ (by
    simp only [parsTableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.witnessBlankGadget r hr).2.1 (base ∘ (P.witnessBlankGadget r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [parsTableauGadgets_def, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : GSpec P.numBaseVars), g ∈ P.parsStepGadgets t.val t.isLt →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦ hg_mem _ (by
    simp only [parsTableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and]
    exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : microRelAccept P.M P.isAcceptSym
      (base ∘ appendWires (P.wiresCtrl P.T le_rfl)
        (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)) = true :=
    hg_mem ⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
      appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩
      (by simp [parsTableauGadgets_def])
  have h_headT : parsRelFixSym P.M none (base ∘ P.wiresHead P.T le_rfl) = true :=
    hg_mem ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩
      (by simp [parsTableauGadgets_def])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [witnessBlankGadget_def] at hwb; dsimp only at hwb
    rw [P.microRelWitnessBlank_comp_appendWires'] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dite_eq_left (by omega : r < P.Q)] at h0
    rw [dite_eq_left hr]
    rcases hcell0 : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.inSyms.length + r < P.S),
      base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj =
        encodeOptFinBits P.M.C ((w.map P.inR)[r]?) := by
    intro r hr hj
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.inSyms.length + r, hj⟩
    rw [parsInitCellGadget_def] at hwc; dsimp only at hwc
    rw [ite_eq_left rfl, dite_eq_right (by omega), ite_eq_left (by omega)] at hwc
    dsimp only at hwc; rw [parsRelWitnessCell_def, microRelWitnessCell_def] at hwc
    rcases Bool.and_eq_true _ _ |>.mp hwc with ⟨hcan, hrel⟩
    have hval : (w.map P.inR)[r]? = decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) := by
      dsimp only [w]
      rw [List.getElem?_map, filterMap_range_getElem?_of_mono' witOpt hwit_mono r hr]
      dsimp only [witOpt]; rw [dite_eq_left hr]
      rcases hcell : decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) with
        _ | c
      · rfl
      · rw [hcell] at hrel
        rcases of_decide_eq_true hrel with rfl | rfl
        · simp [P.inR_injective.ne Bool.false_ne_true]
        · simp
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hcan, hval.symm⟩
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      base ∘ P.wiresCtrl t ht = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        base ∘ P.wiresCell t ht k j hj = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [microRelInitCtrl_def] at h_initCtrl
      refine ⟨(decodeCtrlBits_eq_some_iff _ P.M.pcMain P.M.vInit).mp
        (of_decide_eq_true h_initCtrl), fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [parsInitCellGadget_def] at hic
      dsimp only [cfgAt, initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [ite_eq_left rfl] at hic ⊢
        by_cases h1 : j < P.inSyms.length
        · rw [dite_eq_left h1] at hic; dsimp only at hic
          rw [parsRelFixSym_eq_true_iff] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact hic
        · rw [dite_eq_right h1] at hic
          by_cases h2 : j < P.inSyms.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.inSyms.length < P.Q := by omega
            have hjeq : P.inSyms.length + (j - P.inSyms.length) = j := by omega
            have hw' := hwit_cell (j - P.inSyms.length) hr (by omega)
            have hwires : P.wiresCell 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.inSyms.length + (j - P.inSyms.length)) (by omega) =
                P.wiresCell 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [wiresCell_def, hjeq])
            rwa [hwires] at hw'
          · rw [ite_eq_right h2] at hic; dsimp only at hic
            rw [parsRelFixSym_eq_true_iff] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact hic
      · rw [ite_eq_right hk] at hic ⊢; dsimp only at hic
        rw [parsRelFixSym_eq_true_iff] at hic
        simpa using hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, ((cfgAt t).2.2 k).length < P.S := fun k ↦ by
        have h1 : ((cfgAt t).2.2 k).length ≤ (initCfg.2.2 k).length + t :=
          length_iterate_microStep_le P.M.prog initCfg t k
        have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
          dsimp only [initCfg]; split_ifs <;> simp; omega
        have := P.hS; omega
      have hst := P.parsTableau_sound_step base t ht (h_step ⟨t, ht⟩) (cfgAt t)
        hlen_t hctrl_t hcell_t
      simpa only [cfgAt, Function.iterate_succ_apply'] using hst.2
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  rw [P.microRelAccept_comp_appendWires', hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.S_pos,
    decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits] at h_acc
  dsimp only at h_acc
  rcases hres1 : (cfgAt P.T).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : ((cfgAt P.T).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      have hhead : ∀ (t : ℕ) (ht : t ≤ P.T),
          base ∘ P.wiresHead t ht =
            encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
        intro t ht
        by_cases hlt : t < P.T
        · obtain ⟨hctrl_t, hcell_t⟩ := hsim t (Nat.le_of_lt hlt)
          have hlen_t : ∀ k : Fin P.M.nK, ((cfgAt t).2.2 k).length < P.S := fun k ↦ by
            have h1 : ((cfgAt t).2.2 k).length ≤ (initCfg.2.2 k).length + t :=
              length_iterate_microStep_le P.M.prog initCfg t k
            have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
              dsimp only [initCfg]; split_ifs <;> simp; omega
            have := P.hS; omega
          exact (P.parsTableau_sound_step base t hlt (h_step ⟨t, hlt⟩) (cfgAt t)
            hlen_t hctrl_t hcell_t).1
        · obtain rfl : t = P.T := by omega
          rw [parsRelFixSym_eq_true_iff] at h_headT
          rw [microReadHead_def, hres1]
          exact h_headT
      refine ⟨w, hw_len, hres1, ⟨sym, by rwa [List.head?_eq_getElem?], h_acc⟩, ?_⟩
      exact P.eq_parsCanonicalBase_of_wires base cfgAt (fun t ht ↦ (hsim t ht).1) hhead
        (fun t ht k j hj ↦ (hsim t ht).2 k j hj)
  · rw [hres1] at h_acc; cases h_acc

private lemma parsTableau_complete_step (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : GSpec P.numBaseVars) (hg : g ∈ P.parsStepGadgets t.val t.isLt) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (microStep P.M.prog)^[s] initCfg
    g.2.1 (P.parsCanonicalBase cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.parsRelCtrl_comp_wiresCtrlStep]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresHead,
      P.parsCanonicalBase_wiresCtrl, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeCtrlBits_encodeCtrlBits]
    have hstep : cfgAt (t.val + 1) = microStep P.M.prog (cfgAt t.val) :=
      Function.iterate_succ_apply' _ t.val initCfg
    rw [hstep, microStep_def]
    have hcan : isCanonCtrlBits P.M.nPC P.M.nσ
        (encodeCtrlBits P.M.nPC P.M.nσ
          (microStepCtrl P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.1
            (microReadHead P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.2)).1
          (microStepCtrl P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.1
            (microReadHead P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.2)).2) = true :=
      ((isCanonCtrlBits_and_decodeCtrlBits_iff _ _ _).mpr rfl).1
    simp [hcan]
  · dsimp only
    rw [P.parsRelHead_comp_wiresHeadCheck]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresHead,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits, microReadHead_def]
    rw [isCanonOptFinBits_encodeOptFinBits, Bool.true_and]
    rcases hpc : (cfgAt t.val).1 with _ | pc
    · simp
    · dsimp only
      obtain ⟨op, hop⟩ : ∃ op, P.M.prog pc = op := ⟨_, rfl⟩
      simp only [hop]
      rcases op with ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · simp
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · simp
      · simp
      · simp
      · simp
  · dsimp only
    rw [P.parsRelCell_comp_wiresCellStep]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits]
    rw [isCanonOptFinBits_encodeOptFinBits, Bool.and_true]
    have hlen_t : ((cfgAt t.val).2.2 k).length < P.S := by
      have h1 : ((cfgAt t.val).2.2 k).length ≤ (initCfg.2.2 k).length + t.val :=
        length_iterate_microStep_le P.M.prog initCfg t.val k
      have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.isLt; omega
    have hstep : (cfgAt (t.val + 1)).2.2 k =
        microStepStk P.M.prog k (cfgAt t.val).1 (cfgAt t.val).2.1 ((cfgAt t.val).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', microStep_def]
    rw [hstep, getElem?_microStepStk' P.M.prog k (cfgAt t.val).1 (cfgAt t.val).2.1
      ((cfgAt t.val).2.2 k) hlen_t j.val j.isLt]
    rcases hpc : (cfgAt t.val).1 with _ | pc
    · simp
    · dsimp only
      obtain ⟨op, hop⟩ : ∃ op, P.M.prog pc = op := ⟨_, rfl⟩
      simp only [hop]
      rcases op with ⟨k', _, _⟩ | _ | ⟨k', _, _⟩ | _ | _ | _ | _
      · dsimp only
        by_cases hk' : k' = k <;> by_cases hj0 : j.val = 0 <;> simp [hk', hj0]
      · simp
      · dsimp only
        by_cases hk' : k' = k
        · by_cases hjS : j.val + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.val + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

private lemma parsTableau_complete_of_witness (w : List Bool) (hw_len : w.length ≤ P.Q)
    (hpc_T : ((microStep P.M.prog)^[P.T]
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])).1 = none)
    (hsym : ∃ sym : Fin P.M.C, (((microStep P.M.prog)^[P.T]
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])).2.2
        (P.M.eK tm.k₁)).head? = some sym ∧ P.isAcceptSym sym = true) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    ∀ g ∈ P.parsTableauGadgets,
      g.2.1 (P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t] initCfg) ∘ g.2.2) = true := by
  intro initCfg g hg
  rcases hsym with ⟨sym, hhead_T, hacc_sym⟩
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  simp only [parsTableauGadgets_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | (rfl | rfl)
  · dsimp only; rw [microRelInitCtrl_def]
    rw [P.parsCanonicalBase_wiresCtrl cfgAt 0 (Nat.zero_le _), decodeCtrlBits_encodeCtrlBits]
    simp [cfgAt, initCfg]
  · rw [parsInitCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      have hstk0 : (cfgAt 0).2.2 k = P.inSyms ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.val < P.inSyms.length
      · rw [dite_eq_left hj_in]; dsimp only; rw [parsRelFixSym_eq_true_iff]
        rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt,
          hstk0, List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
      · rw [dite_eq_right hj_in]
        by_cases hj_w : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left hj_w]; dsimp only
          rw [parsRelWitnessCell_def, microRelWitnessCell_def]
          rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt]
          have hcan : isCanonOptFinBits P.M.C
              (encodeOptFinBits P.M.C (((cfgAt 0).2.2 k)[j.val]?)) = true :=
            ((isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mpr rfl).1
          rw [hcan, Bool.true_and, decodeOptFinBits_encodeOptFinBits, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.val - P.inSyms.length]? with _ | (_ | _) <;> simp
        · rw [ite_eq_right hj_w]; dsimp only; rw [parsRelFixSym_eq_true_iff]
          rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt,
            hstk0, List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right hk]; dsimp only; rw [parsRelFixSym_eq_true_iff]
      rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt]
      simp [cfgAt, initCfg, hk]
  · rw [witnessBlankGadget_def]; dsimp only
    rw [P.microRelWitnessBlank_comp_appendWires', P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.inSyms ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.inSyms ++ w.map P.inR)[P.inSyms.length + r.val]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.inSyms ++ w.map P.inR)[P.inSyms.length + (r.val + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.parsTableau_complete_step w hw_len t g hg
  · dsimp only
    rw [P.microRelAccept_comp_appendWires', P.parsCanonicalBase_wiresCtrl,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym
  · dsimp only
    rw [parsRelFixSym_eq_true_iff, P.parsCanonicalBase_wiresHead cfgAt P.T le_rfl]
    dsimp only [cfgAt]
    rw [microReadHead_def, hpc_T]

private lemma parsCanonicalBase_witness_inj {w₁ w₂ : List Bool}
    (hw₁ : w₁.length ≤ P.Q) (hw₂ : w₂.length ≤ P.Q)
    (heq :
      P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w₁.map P.inR else [])) =
      P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w₂.map P.inR else []))) :
    w₁ = w₂ := by
  refine List.ext_getElem? fun r ↦ ?_
  by_cases hr : r < P.Q
  · have hj : P.inSyms.length + r < P.S := by have := P.hS; omega
    have hcomp := congrArg (· ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
      (P.inSyms.length + r) hj) heq
    rw [P.parsCanonicalBase_wiresCell, P.parsCanonicalBase_wiresCell] at hcomp
    have hdec := congrArg (decodeOptFinBits P.M.C) hcomp
    rw [decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits] at hdec
    simp only [Function.iterate_zero_apply, ↓reduceIte,
      List.getElem?_append_right (Nat.le_add_right _ _),
      show P.inSyms.length + r - P.inSyms.length = r by omega, List.getElem?_map] at hdec
    rcases h1 : w₁[r]? with _ | b1 <;> rcases h2 : w₂[r]? with _ | b2
    · rfl
    · rw [h1, h2] at hdec; simp at hdec
    · rw [h1, h2] at hdec; simp at hdec
    · rw [h1, h2] at hdec
      exact congrArg some (P.inR_injective (Option.some.inj hdec))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Parsimonious bijection between satisfying truth assignments of `P.parsTableauInstance` and
accepting binary witnesses `w : List Bool` with `w.length ≤ P.Q`. -/
noncomputable def parsTableauInstanceEquiv :
    {τ : Fin P.parsTableauInstance.numVars → Bool //
      ∀ c ∈ P.parsTableauInstance.clauses, c.Satisfies τ} ≃
    {w : List Bool //
      w.length ≤ P.Q ∧
        let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
        let res := (microStep P.M.prog)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.isAcceptSym sym = true} := by
  classical
  let W := {w : List Bool //
    w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true}
  let Base := {base : Fin P.numBaseVars → Bool //
    ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true}
  have hBaseW : Base ≃ W :=
    { toFun := fun ⟨base, hbase⟩ ↦
        let hex := P.parsTableau_base_extract base hbase
        ⟨Classical.choose hex,
          (Classical.choose_spec hex).1,
          (Classical.choose_spec hex).2.1,
          (Classical.choose_spec hex).2.2.1⟩
      invFun := fun ⟨w, hw, hpc, hsym⟩ ↦
        ⟨P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])),
          P.parsTableau_complete_of_witness w hw hpc hsym⟩
      left_inv := fun ⟨base, hbase⟩ ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (P.parsTableau_base_extract base hbase)).2.2.2.symm
      right_inv := fun ⟨w, hw, hpc, hsym⟩ ↦ by
        apply Subtype.ext
        let base := P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else []))
        have hbase : ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true :=
          P.parsTableau_complete_of_witness w hw hpc hsym
        have hspec := Classical.choose_spec (P.parsTableau_base_extract base hbase)
        exact P.parsCanonicalBase_witness_inj hspec.1 hw hspec.2.2.2.symm }
  exact (parsInstGadgetListEquiv (parsMicroAuxBound P.M P.inR P.isAcceptSym)
    P.parsTableauGadgets P.parsTableauGadgets_aux_le).trans hBaseW

/-- Exact cardinality of satisfying truth assignments of `P.parsTableauInstance` equals the number
of accepting binary witnesses `w : List Bool` of length `≤ P.Q`. -/
theorem natCard_parsTableauInstance :
    Nat.card {τ : Fin P.parsTableauInstance.numVars → Bool //
        ∀ c ∈ P.parsTableauInstance.clauses, c.Satisfies τ} =
      Nat.card {w : List Bool //
        w.length ≤ P.Q ∧
          let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
            (some P.M.pcMain, P.M.vInit,
              fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
          let res := (microStep P.M.prog)^[P.T] initCfg
          res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
            P.isAcceptSym sym = true} :=
  Nat.card_congr P.parsTableauInstanceEquiv

end TableauParams

end Computability
