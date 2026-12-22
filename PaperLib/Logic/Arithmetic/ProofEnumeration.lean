/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Computability.RE
public import PaperLib.Logic.Arithmetic.CodingPrimrec
public import PaperLib.Logic.Arithmetic.NaturalDeduction

import Mathlib.Tactic.Linarith

/-!
# Primitive Recursive Proof Checking and Recursive Enumerability of Provability

This module constructs a total Gödel-number decoder and primitive recursive proof checker
`checkProofNat` for first-order arithmetic natural-deduction proof trees (`ProofTree`), proves its
exact soundness and completeness with respect to `Provable`, and deduces that `Provable T` is
recursively enumerable (`REPred`) whenever `T : Set ArithSentence` is recursively enumerable (and
uniformly across primitive recursively decidable theory families).

## Main definitions

- `PaperLib.Logic.Arithmetic.packSummary`, `PaperLib.Logic.Arithmetic.summaryAxCodes`,
  `PaperLib.Logic.Arithmetic.summaryArity`, `PaperLib.Logic.Arithmetic.summaryCtxCodes`,
  `PaperLib.Logic.Arithmetic.summaryConclusion`: natural-number packing and projections for
  checked proof-tree summaries `(axCodes, n, Γc, φc)`.
- `PaperLib.Logic.Arithmetic.checkProofNat`: total natural-number proof checker returning `0` on
  invalid codes and a positive packed summary on valid proof codes.

## Main results

- `PaperLib.Logic.Arithmetic.primrec_checkProofNat`: `checkProofNat` is primitive recursive.
- `PaperLib.Logic.Arithmetic.provable_iff_exists_checkProofNat`: `T ⊢ φ` holds iff there exist a
  proof code `k : ℕ` and encoded axiom list `axCodes` accepted by `checkProofNat` whose decoded
  sentences lie in `T`.
- `PaperLib.Logic.Arithmetic.rePred_provable`: `REPred (· ∈ T) → REPred (Provable T)`.
- `PaperLib.Logic.Arithmetic.rePred_provable_boolFamily`: uniform `REPred` of provability across any
  primitive recursively decidable family `B : ℕ → ArithSentence → Bool`.

## References

- K. Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I,"
  *Monatshefte für Mathematik und Physik* **38** (1931), 173–198, doi:10.1007/BF01700692.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-22156-3.

## Tags

proof checking, primitive recursive, recursively enumerable theories, first-order provability
-/

public section

namespace PaperLib.Logic.Arithmetic

private lemma eval_dite_pos {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (t : P → α) (e : ¬P → α) : dite P t e = t h := by split_ifs; rfl

private lemma eval_dite_neg {α : Sort*} {P : Prop} [Decidable P] (h : ¬P)
    (t : P → α) (e : ¬P → α) : dite P t e = e h := by split_ifs; rfl

private lemma eval_ite_pos {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (t e : α) : ite P t e = t := by split_ifs; rfl

private lemma eval_ite_neg {α : Sort*} {P : Prop} [Decidable P] (h : ¬P)
    (t e : α) : ite P t e = e := by split_ifs; rfl

private def decodeNatList (m : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) m).getD []

private lemma primrec_decodeNatList : Primrec decodeNatList :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])

private lemma decodeNatList_encode (l : List ℕ) :
    decodeNatList (Encodable.encode l) = l := by
  simp [decodeNatList]

private def ofNatProofTreeAux : ℕ → ℕ → ProofTree
  | 0, _ => .ax (ofNatFormula 0 0)
  | fuel + 1, k =>
    let pay := k.unpair.2
    match k.unpair.1 with
    | 0 => .ax (ofNatFormula 0 pay)
    | 1 =>
      let n := pay.unpair.1
      let Γ := (decodeNatList pay.unpair.2.unpair.1).map (ofNatFormula n)
      let φ := ofNatFormula n pay.unpair.2.unpair.2
      .hyp n Γ φ
    | 2 =>
      let tr := ofNatProofTreeAux fuel pay.unpair.1
      let n := pay.unpair.2.unpair.1
      let Δ := (decodeNatList pay.unpair.2.unpair.2).map (ofNatFormula n)
      .weakenCtx n tr Δ
    | 3 => .impIntro (ofNatProofTreeAux fuel pay)
    | 4 => .impElim (ofNatProofTreeAux fuel pay.unpair.1) (ofNatProofTreeAux fuel pay.unpair.2)
    | 5 =>
      let tr := ofNatProofTreeAux fuel pay.unpair.1
      let n := pay.unpair.2.unpair.1
      let φ := ofNatFormula n pay.unpair.2.unpair.2
      .botElim n φ tr
    | 6 => .byContra (ofNatProofTreeAux fuel pay)
    | 7 => .weakenVar (ofNatProofTreeAux fuel pay)
    | 8 =>
      let tr := ofNatProofTreeAux fuel pay.unpair.1
      let n := pay.unpair.2.unpair.1
      let Γ := (decodeNatList pay.unpair.2.unpair.2).map (ofNatFormula n)
      .allIntro n Γ tr
    | 9 =>
      let tr := ofNatProofTreeAux fuel pay.unpair.1
      let n := pay.unpair.2.unpair.1
      let rest := pay.unpair.2.unpair.2
      let φ := ofNatFormula (n + 1) rest.unpair.1
      let t := ofNatTerm n rest.unpair.2
      .allElim n φ t tr
    | 10 =>
      let n := pay.unpair.1
      let Γ := (decodeNatList pay.unpair.2.unpair.1).map (ofNatFormula n)
      let t := ofNatTerm n pay.unpair.2.unpair.2
      .eqRefl n Γ t
    | 11 =>
      let tr₁ := ofNatProofTreeAux fuel pay.unpair.1.unpair.1
      let tr₂ := ofNatProofTreeAux fuel pay.unpair.1.unpair.2
      let n := pay.unpair.2.unpair.1
      let rest := pay.unpair.2.unpair.2
      let φ := ofNatFormula (n + 1) rest.unpair.1
      let t₁ := ofNatTerm n rest.unpair.2.unpair.1
      let t₂ := ofNatTerm n rest.unpair.2.unpair.2
      .eqSubst n φ t₁ t₂ tr₁ tr₂
    | _ => .ax (ofNatFormula 0 0)

private def ofNatProofTree (k : ℕ) : ProofTree :=
  ofNatProofTreeAux (k + 1) k

private lemma ofNatProofTreeAux_eq :
    ∀ (m fuel : ℕ), m < fuel → ofNatProofTreeAux fuel m = ofNatProofTree m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    rw [ofNatProofTree]
    conv_lhs => rw [ofNatProofTreeAux]
    conv_rhs => rw [ofNatProofTreeAux]
    have hsub_of_pos (hpos : 1 ≤ m.unpair.1) : m.unpair.2 < m := by
      have hp := lt_pair_of_pos_left (tag := m.unpair.1) (pay := m.unpair.2) hpos
      rwa [Nat.pair_unpair] at hp
    rcases htag : m.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · rfl
    · rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change ProofTree.weakenCtx m.unpair.2.unpair.2.unpair.1
          (ofNatProofTreeAux fuel m.unpair.2.unpair.1) _ =
        ProofTree.weakenCtx m.unpair.2.unpair.2.unpair.1
          (ofNatProofTreeAux m m.unpair.2.unpair.1) _
      rw [ih _ hp1 fuel (by omega), ih _ hp1 m hp1]
    · have hpay := hsub_of_pos (by omega)
      change ProofTree.impIntro (ofNatProofTreeAux fuel m.unpair.2) =
        ProofTree.impIntro (ofNatProofTreeAux m m.unpair.2)
      rw [ih _ hpay fuel (by omega), ih _ hpay m hpay]
    · have hpay := hsub_of_pos (by omega)
      have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hp2 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      change ProofTree.impElim (ofNatProofTreeAux fuel m.unpair.2.unpair.1)
          (ofNatProofTreeAux fuel m.unpair.2.unpair.2) =
        ProofTree.impElim (ofNatProofTreeAux m m.unpair.2.unpair.1)
          (ofNatProofTreeAux m m.unpair.2.unpair.2)
      rw [ih _ hp1 fuel (by omega), ih _ hp2 fuel (by omega),
        ih _ hp1 m hp1, ih _ hp2 m hp2]
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change ProofTree.botElim _ _ (ofNatProofTreeAux fuel m.unpair.2.unpair.1) =
        ProofTree.botElim _ _ (ofNatProofTreeAux m m.unpair.2.unpair.1)
      rw [ih _ hp1 fuel (by omega), ih _ hp1 m hp1]
    · have hpay := hsub_of_pos (by omega)
      change ProofTree.byContra (ofNatProofTreeAux fuel m.unpair.2) =
        ProofTree.byContra (ofNatProofTreeAux m m.unpair.2)
      rw [ih _ hpay fuel (by omega), ih _ hpay m hpay]
    · have hpay := hsub_of_pos (by omega)
      change ProofTree.weakenVar (ofNatProofTreeAux fuel m.unpair.2) =
        ProofTree.weakenVar (ofNatProofTreeAux m m.unpair.2)
      rw [ih _ hpay fuel (by omega), ih _ hpay m hpay]
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change ProofTree.allIntro _ _ (ofNatProofTreeAux fuel m.unpair.2.unpair.1) =
        ProofTree.allIntro _ _ (ofNatProofTreeAux m m.unpair.2.unpair.1)
      rw [ih _ hp1 fuel (by omega), ih _ hp1 m hp1]
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change ProofTree.allElim _ _ _ (ofNatProofTreeAux fuel m.unpair.2.unpair.1) =
        ProofTree.allElim _ _ _ (ofNatProofTreeAux m m.unpair.2.unpair.1)
      rw [ih _ hp1 fuel (by omega), ih _ hp1 m hp1]
    · rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      have hp11 := lt_of_le_of_lt (Nat.unpair_left_le _) hp1
      have hp12 := lt_of_le_of_lt (Nat.unpair_right_le _) hp1
      change ProofTree.eqSubst _ _ _ _
          (ofNatProofTreeAux fuel m.unpair.2.unpair.1.unpair.1)
          (ofNatProofTreeAux fuel m.unpair.2.unpair.1.unpair.2) =
        ProofTree.eqSubst _ _ _ _
          (ofNatProofTreeAux m m.unpair.2.unpair.1.unpair.1)
          (ofNatProofTreeAux m m.unpair.2.unpair.1.unpair.2)
      rw [ih _ hp11 fuel (by omega), ih _ hp12 fuel (by omega),
        ih _ hp11 m hp11, ih _ hp12 m hp12]
    · rfl

private def encodeProofTree : ProofTree → ℕ
  | .ax φ => Nat.pair 0 (encodeFormula φ)
  | .hyp n Γ φ =>
    Nat.pair 1 (Nat.pair n (Nat.pair (Encodable.encode (Γ.map encodeFormula)) (encodeFormula φ)))
  | .weakenCtx n tr Δ =>
    Nat.pair 2 (Nat.pair (encodeProofTree tr) (Nat.pair n (Encodable.encode (Δ.map encodeFormula))))
  | .impIntro tr => Nat.pair 3 (encodeProofTree tr)
  | .impElim tr₁ tr₂ => Nat.pair 4 (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂))
  | .botElim n φ tr =>
    Nat.pair 5 (Nat.pair (encodeProofTree tr) (Nat.pair n (encodeFormula φ)))
  | .byContra tr => Nat.pair 6 (encodeProofTree tr)
  | .weakenVar tr => Nat.pair 7 (encodeProofTree tr)
  | .allIntro n Γ tr =>
    Nat.pair 8 (Nat.pair (encodeProofTree tr) (Nat.pair n (Encodable.encode (Γ.map encodeFormula))))
  | .allElim n φ t tr =>
    Nat.pair 9 (Nat.pair (encodeProofTree tr)
      (Nat.pair n (Nat.pair (encodeFormula φ) (encodeTerm t))))
  | .eqRefl n Γ t =>
    Nat.pair 10 (Nat.pair n (Nat.pair (Encodable.encode (Γ.map encodeFormula)) (encodeTerm t)))
  | .eqSubst n φ t₁ t₂ tr₁ tr₂ =>
    Nat.pair 11 (Nat.pair (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂))
      (Nat.pair n (Nat.pair (encodeFormula φ) (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))))

private lemma map_ofNatFormula_encodeFormula {n : ℕ} (Γ : List (ArithFormula n)) :
    (Γ.map encodeFormula).map (ofNatFormula n) = Γ := by
  induction Γ with
  | nil => rfl
  | cons ψ tl ih => simp [ih]

private lemma ofNatProofTree_encodeProofTree (tr : ProofTree) :
    ofNatProofTree (encodeProofTree tr) = tr := by
  induction tr with
  | ax φ =>
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; rw [Nat.unpair_pair]; dsimp only []
    rw [ofNatFormula_encodeFormula]; rfl
  | hyp n Γ φ =>
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [decodeNatList_encode, map_ofNatFormula_encodeFormula, ofNatFormula_encodeFormula]; rfl
  | weakenCtx n tr Δ ih =>
    have hlt : encodeProofTree tr < encodeProofTree (.weakenCtx n tr Δ) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos_left (tag := 2) (by decide))
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree] at hsub
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [hsub, decodeNatList_encode, map_ofNatFormula_encodeFormula]; rfl
  | impIntro tr ih =>
    have hlt : encodeProofTree tr < Nat.pair 3 (encodeProofTree tr) :=
      lt_pair_of_pos_left (tag := 3) (by decide)
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; rw [Nat.unpair_pair]; dsimp only []; rw [hsub]; rfl
  | impElim tr₁ tr₂ ih₁ ih₂ =>
    have hpay : Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂) <
        Nat.pair 4 (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂)) :=
      lt_pair_of_pos_left (tag := 4) (by decide)
    have h₁ := lt_of_le_of_lt (Nat.left_le_pair _ _) hpay
    have h₂ := lt_of_le_of_lt (Nat.right_le_pair _ _) hpay
    have hs₁ := (ofNatProofTreeAux_eq (encodeProofTree tr₁) _ h₁).trans ih₁
    have hs₂ := (ofNatProofTreeAux_eq (encodeProofTree tr₂) _ h₂).trans ih₂
    have henc : encodeProofTree (.impElim tr₁ tr₂) =
        Nat.pair 4 (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂)) := rfl
    rw [henc, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [hs₁, hs₂]; rfl
  | botElim n φ tr ih =>
    have hlt : encodeProofTree tr < encodeProofTree (.botElim n φ tr) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos_left (tag := 5) (by decide))
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree] at hsub
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [hsub, ofNatFormula_encodeFormula]; rfl
  | byContra tr ih =>
    have hlt : encodeProofTree tr < Nat.pair 6 (encodeProofTree tr) :=
      lt_pair_of_pos_left (tag := 6) (by decide)
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; rw [Nat.unpair_pair]; dsimp only []; rw [hsub]; rfl
  | weakenVar tr ih =>
    have hlt : encodeProofTree tr < Nat.pair 7 (encodeProofTree tr) :=
      lt_pair_of_pos_left (tag := 7) (by decide)
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; rw [Nat.unpair_pair]; dsimp only []; rw [hsub]; rfl
  | allIntro n Γ tr ih =>
    have hlt : encodeProofTree tr < encodeProofTree (.allIntro n Γ tr) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos_left (tag := 8) (by decide))
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree] at hsub
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [hsub, decodeNatList_encode, map_ofNatFormula_encodeFormula]; rfl
  | allElim n φ t tr ih =>
    have hlt : encodeProofTree tr < encodeProofTree (.allElim n φ t tr) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos_left (tag := 9) (by decide))
    have hsub := (ofNatProofTreeAux_eq (encodeProofTree tr) _ hlt).trans ih
    rw [encodeProofTree] at hsub
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [hsub, ofNatFormula_encodeFormula, ofNatTerm_encodeTerm]; rfl
  | eqRefl n Γ t =>
    rw [encodeProofTree, ofNatProofTree, ofNatProofTreeAux]
    dsimp only []; repeat rw [Nat.unpair_pair]; dsimp only []
    rw [decodeNatList_encode, map_ofNatFormula_encodeFormula, ofNatTerm_encodeTerm]; rfl
  | eqSubst n φ t₁ t₂ tr₁ tr₂ ih₁ ih₂ =>
    have hlt_outer := lt_pair_of_pos_left (tag := 11)
      (pay := Nat.pair (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂))
        (Nat.pair n (Nat.pair (encodeFormula φ) (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))))
      (by decide)
    have hp12 := lt_of_le_of_lt (Nat.left_le_pair _ _) hlt_outer
    have h₁ := lt_of_le_of_lt (Nat.left_le_pair _ _) hp12
    have h₂ := lt_of_le_of_lt (Nat.right_le_pair _ _) hp12
    have hs₁ := (ofNatProofTreeAux_eq (encodeProofTree tr₁) _ h₁).trans ih₁
    have hs₂ := (ofNatProofTreeAux_eq (encodeProofTree tr₂) _ h₂).trans ih₂
    have henc : encodeProofTree (.eqSubst n φ t₁ t₂ tr₁ tr₂) =
        Nat.pair 11 (Nat.pair (Nat.pair (encodeProofTree tr₁) (encodeProofTree tr₂))
          (Nat.pair n (Nat.pair (encodeFormula φ)
            (Nat.pair (encodeTerm t₁) (encodeTerm t₂))))) := rfl
    rw [henc, ofNatProofTree, ofNatProofTreeAux]
    simp only [Nat.unpair_pair, hs₁, hs₂]
    rw [Nat.unpair_pair]; dsimp only []
    rw [Nat.unpair_pair]; dsimp only []
    rw [Nat.unpair_pair]; dsimp only []
    rw [ofNatFormula_encodeFormula, ofNatTerm_encodeTerm, ofNatTerm_encodeTerm]

/-- Pack a checked natural-deduction proof summary `(axCodes, n, Γc, φc)` into a positive natural
number (`0` denotes an invalid proof code). -/
def packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) : ℕ :=
  Nat.pair (Encodable.encode axCodes) (Nat.pair n (Nat.pair (Encodable.encode Γc) φc)) + 1

/-- Extract the list of encoded axiom sentences from a packed proof summary `s : ℕ`. -/
def summaryAxCodes (s : ℕ) : List ℕ :=
  decodeNatList (s - 1).unpair.1

/-- Extract the free-variable arity `n` from a packed proof summary `s : ℕ`. -/
def summaryArity (s : ℕ) : ℕ :=
  (s - 1).unpair.2.unpair.1

/-- Extract the list of encoded context formulas from a packed proof summary `s : ℕ`. -/
def summaryCtxCodes (s : ℕ) : List ℕ :=
  decodeNatList (s - 1).unpair.2.unpair.2.unpair.1

/-- Extract the encoded conclusion formula from a packed proof summary `s : ℕ`. -/
def summaryConclusion (s : ℕ) : ℕ :=
  (s - 1).unpair.2.unpair.2.unpair.2

@[simp]
private lemma summaryAxCodes_packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) :
    summaryAxCodes (packSummary axCodes n Γc φc) = axCodes := by
  simp [summaryAxCodes, packSummary, decodeNatList_encode]

@[simp]
private lemma summaryArity_packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) :
    summaryArity (packSummary axCodes n Γc φc) = n := by
  simp [summaryArity, packSummary]

@[simp]
private lemma summaryCtxCodes_packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) :
    summaryCtxCodes (packSummary axCodes n Γc φc) = Γc := by
  simp [summaryCtxCodes, packSummary, decodeNatList_encode]

@[simp]
private lemma summaryConclusion_packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) :
    summaryConclusion (packSummary axCodes n Γc φc) = φc := by
  simp [summaryConclusion, packSummary]

private def wrapSummary :
    Option (List ArithSentence × Σ n, List (ArithFormula n) × ArithFormula n) → ℕ
  | none => 0
  | some (axs, ⟨n, Γ, φ⟩) =>
    packSummary (axs.map encodeFormula) n (Γ.map encodeFormula) (encodeFormula φ)

/-- Total natural-number proof checker: decodes `k` into a proof tree and returns a positive packed
summary `packSummary (axs.map encodeFormula) n (Γ.map encodeFormula) (encodeFormula φ)` when valid,
or `0` when invalid. -/
def checkProofNat (k : ℕ) : ℕ :=
  wrapSummary (checkProofTree (ofNatProofTree k))

private lemma encodeFormula_inj {n : ℕ} {φ ψ : ArithFormula n}
    (h : encodeFormula φ = encodeFormula ψ) : φ = ψ :=
  Encodable.encode_inj.mp h

private lemma map_encodeFormula_inj {n : ℕ} {Γ₁ Γ₂ : List (ArithFormula n)} :
    Γ₁.map encodeFormula = Γ₂.map encodeFormula ↔ Γ₁ = Γ₂ :=
  ⟨fun h ↦ List.map_injective_iff.mpr (@encodeFormula_inj n) h, fun h ↦ h ▸ rfl⟩

private lemma mem_map_encodeFormula_iff {n : ℕ} {φ : ArithFormula n} {Γ : List (ArithFormula n)} :
    encodeFormula φ ∈ Γ.map encodeFormula ↔ φ ∈ Γ :=
  List.mem_map_of_injective (@encodeFormula_inj n)

private lemma primrec_pred1 : Primrec (fun s : ℕ ↦ s - 1) :=
  Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

private lemma primrec_summaryAxCodes : Primrec summaryAxCodes :=
  primrec_decodeNatList.comp (Primrec.fst.comp (Primrec.unpair.comp primrec_pred1))

private lemma primrec_summaryArity : Primrec summaryArity :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_pred1)))

private lemma primrec_summaryCtxCodes : Primrec summaryCtxCodes :=
  primrec_decodeNatList.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp primrec_pred1))))))

private lemma primrec_summaryConclusion : Primrec summaryConclusion :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp primrec_pred1)))))

private lemma primrec_packSummary_comp {α : Type*} [Primcodable α]
    {fa : α → List ℕ} {fn : α → ℕ} {fΓ : α → List ℕ} {fφ : α → ℕ}
    (ha : Primrec fa) (hn : Primrec fn) (hΓ : Primrec fΓ) (hφ : Primrec fφ) :
    Primrec (fun x ↦ packSummary (fa x) (fn x) (fΓ x) (fφ x)) :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.encode.comp ha)
    (Primrec₂.natPair.comp hn (Primrec₂.natPair.comp (Primrec.encode.comp hΓ) hφ)))

private def listIsEmptyBool (l : List ℕ) : Bool :=
  List.casesOn l true (fun _ _ ↦ false)

private lemma primrec_listIsEmptyBool : Primrec listIsEmptyBool :=
  Primrec.list_casesOn Primrec.id (Primrec.const true) (Primrec.const false).to₂

private lemma listIsEmptyBool_eq_true {l : List ℕ} :
    listIsEmptyBool l = true ↔ l = [] := by
  cases l <;> simp [listIsEmptyBool]

@[simp]
private lemma listIsEmptyBool_cons (x : ℕ) (xs : List ℕ) :
    listIsEmptyBool (x :: xs) = false := rfl

private def listEqBool (l₁ l₂ : List ℕ) : Bool :=
  Encodable.encode l₁ == Encodable.encode l₂

private lemma primrec₂_listEqBool : Primrec₂ listEqBool :=
  (Primrec.beq.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).to₂

private lemma listEqBool_eq_true {l₁ l₂ : List ℕ} :
    listEqBool l₁ l₂ = true ↔ l₁ = l₂ := by
  simp [listEqBool, beq_iff_eq]

@[simp]
private lemma listEqBool_self (l : List ℕ) :
    listEqBool l l = true :=
  listEqBool_eq_true.mpr rfl

private lemma listEqBool_eq_false {l₁ l₂ : List ℕ} (h : l₁ ≠ l₂) :
    listEqBool l₁ l₂ = false :=
  Bool.eq_false_iff.mpr (mt listEqBool_eq_true.mp h)

private def memNatListBool (x : ℕ) (l : List ℕ) : Bool :=
  l.any (· == x)

private lemma primrec₂_memNatListBool : Primrec₂ memNatListBool :=
  (Primrec.list_any Primrec.snd
    (Primrec.beq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).to₂

private lemma memNatListBool_eq_true {x : ℕ} {l : List ℕ} :
    memNatListBool x l = true ↔ x ∈ l := by
  simp only [memNatListBool, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private def subsetNatListBool (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun c ↦ memNatListBool c l₂)

private lemma primrec₂_subsetNatListBool : Primrec₂ subsetNatListBool :=
  (Primrec.list_all Primrec.fst
    (primrec₂_memNatListBool.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

private def nonzeroBool (s : ℕ) : Bool :=
  !(s == 0)

private lemma primrec_nonzeroBool : Primrec nonzeroBool :=
  Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))

private lemma primrec₂_mapNorm :
    Primrec₂ (fun (n : ℕ) (l : List ℕ) ↦ l.map (normFormulaCode n)) :=
  Primrec.to₂ (Primrec.list_map Primrec.snd
    (primrec₂_normFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

private lemma primrec₂_mapWeak :
    Primrec₂ (fun (n : ℕ) (l : List ℕ) ↦ l.map (weakenFormulaCode n)) :=
  Primrec.to₂ (Primrec.list_map Primrec.snd
    (primrec₂_weakenFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

private abbrev StepHist : Type := List ℕ

private lemma primrec_hist_pay : Primrec (fun IH : StepHist ↦ IH.length.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length)

private lemma primrec_hist_p1 : Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp primrec_hist_pay)

private lemma primrec_hist_p2 : Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp primrec_hist_pay)

private lemma primrec_hist_p11 :
    Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.1.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp primrec_hist_p1)

private lemma primrec_hist_p12 :
    Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.1.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp primrec_hist_p1)

private lemma primrec_hist_p21 :
    Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.2.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp primrec_hist_p2)

private lemma primrec_hist_p22 :
    Primrec (fun IH : StepHist ↦ IH.length.unpair.2.unpair.2.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp primrec_hist_p2)

private lemma primrec_hist_getPay :
    Primrec (fun IH : StepHist ↦ IH.getD IH.length.unpair.2 0) :=
  (Primrec.list_getD (0 : ℕ)).comp Primrec.id primrec_hist_pay

private lemma primrec_hist_get1 :
    Primrec (fun IH : StepHist ↦ IH.getD IH.length.unpair.2.unpair.1 0) :=
  (Primrec.list_getD (0 : ℕ)).comp Primrec.id primrec_hist_p1

private lemma primrec_hist_get2 :
    Primrec (fun IH : StepHist ↦ IH.getD IH.length.unpair.2.unpair.2 0) :=
  (Primrec.list_getD (0 : ℕ)).comp Primrec.id primrec_hist_p2

private lemma primrec_hist_get11 :
    Primrec (fun IH : StepHist ↦ IH.getD IH.length.unpair.2.unpair.1.unpair.1 0) :=
  (Primrec.list_getD (0 : ℕ)).comp Primrec.id primrec_hist_p11

private lemma primrec_hist_get12 :
    Primrec (fun IH : StepHist ↦ IH.getD IH.length.unpair.2.unpair.1.unpair.2 0) :=
  (Primrec.list_getD (0 : ℕ)).comp Primrec.id primrec_hist_p12

private def stepCase0 (IH : StepHist) : ℕ :=
  let c := normFormulaCode 0 IH.length.unpair.2
  packSummary [c] 0 [] c

private lemma primrec_stepCase0 : Primrec stepCase0 := by
  have hc := primrec₂_normFormulaCode.comp (Primrec.const 0) primrec_hist_pay
  exact primrec_packSummary_comp
    (Primrec.list_cons.comp hc (Primrec.const [])) (Primrec.const 0) (Primrec.const []) hc

private def stepCase1 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let n := pay.unpair.1
  let Γc := (decodeNatList pay.unpair.2.unpair.1).map (normFormulaCode n)
  let φc := normFormulaCode n pay.unpair.2.unpair.2
  bif memNatListBool φc Γc then packSummary [] n Γc φc else 0

private lemma primrec_stepCase1 : Primrec stepCase1 := by
  have hΓ := primrec₂_mapNorm.comp primrec_hist_p1 (primrec_decodeNatList.comp primrec_hist_p21)
  have hφ := primrec₂_normFormulaCode.comp primrec_hist_p1 primrec_hist_p22
  exact Primrec.cond (primrec₂_memNatListBool.comp hφ hΓ)
    (primrec_packSummary_comp (Primrec.const []) primrec_hist_p1 hΓ hφ)
    (Primrec.const 0)

private def stepCase2 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s := IH.getD pay.unpair.1 0
  let n := pay.unpair.2.unpair.1
  let Δc := (decodeNatList pay.unpair.2.unpair.2).map (normFormulaCode n)
  bif nonzeroBool s && (summaryArity s == n) && subsetNatListBool (summaryCtxCodes s) Δc then
    packSummary (summaryAxCodes s) n Δc (summaryConclusion s)
  else 0

private lemma primrec_stepCase2 : Primrec stepCase2 := by
  have hs := primrec_hist_get1
  have hΔ := primrec₂_mapNorm.comp primrec_hist_p21 (primrec_decodeNatList.comp primrec_hist_p22)
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.beq.comp (primrec_summaryArity.comp hs) primrec_hist_p21
  have hb3 := primrec₂_subsetNatListBool.comp (primrec_summaryCtxCodes.comp hs) hΔ
  exact Primrec.cond (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) primrec_hist_p21 hΔ (primrec_summaryConclusion.comp hs))
    (Primrec.const 0)

private def stepCase3 (IH : StepHist) : ℕ :=
  let s := IH.getD IH.length.unpair.2 0
  let ctx := summaryCtxCodes s
  bif nonzeroBool s && !listIsEmptyBool ctx then
    packSummary (summaryAxCodes s) (summaryArity s) ctx.tail
      (Nat.pair 3 (Nat.pair (ctx.getD 0 0) (summaryConclusion s)))
  else 0

private lemma primrec_stepCase3 : Primrec stepCase3 := by
  have hs := primrec_hist_getPay
  have hctx := primrec_summaryCtxCodes.comp hs
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.not.comp (primrec_listIsEmptyBool.comp hctx)
  have hhd := (Primrec.list_getD (0 : ℕ)).comp hctx (Primrec.const 0)
  have htl := Primrec.list_tail.comp hctx
  have hconc := Primrec₂.natPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp hhd (primrec_summaryConclusion.comp hs))
  exact Primrec.cond (Primrec.and.comp hb1 hb2)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) (primrec_summaryArity.comp hs) htl hconc)
    (Primrec.const 0)

private def stepCase4 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s₁ := IH.getD pay.unpair.1 0
  let s₂ := IH.getD pay.unpair.2 0
  let χc := summaryConclusion s₁
  bif nonzeroBool s₁ && nonzeroBool s₂ && (summaryArity s₁ == summaryArity s₂) &&
      listEqBool (summaryCtxCodes s₁) (summaryCtxCodes s₂) &&
      (χc.unpair.1 == 3) && (χc.unpair.2.unpair.1 == summaryConclusion s₂) then
    packSummary (summaryAxCodes s₁ ++ summaryAxCodes s₂) (summaryArity s₂)
      (summaryCtxCodes s₂) χc.unpair.2.unpair.2
  else 0

private lemma primrec_stepCase4 : Primrec stepCase4 := by
  have hs₁ := primrec_hist_get1
  have hs₂ := primrec_hist_get2
  have hχ := primrec_summaryConclusion.comp hs₁
  have hb1 := primrec_nonzeroBool.comp hs₁
  have hb2 := primrec_nonzeroBool.comp hs₂
  have hb3 := Primrec.beq.comp (primrec_summaryArity.comp hs₁) (primrec_summaryArity.comp hs₂)
  have hb4 := primrec₂_listEqBool.comp
    (primrec_summaryCtxCodes.comp hs₁) (primrec_summaryCtxCodes.comp hs₂)
  have hb5 := Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp hχ)) (Primrec.const 3)
  have hb6 := Primrec.beq.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hχ))))
    (primrec_summaryConclusion.comp hs₂)
  have haxs := Primrec.list_append.comp
    (primrec_summaryAxCodes.comp hs₁) (primrec_summaryAxCodes.comp hs₂)
  have hψ := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hχ)))
  exact Primrec.cond
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3) hb4) hb5) hb6)
    (primrec_packSummary_comp
      haxs (primrec_summaryArity.comp hs₂) (primrec_summaryCtxCodes.comp hs₂) hψ)
    (Primrec.const 0)

private def stepCase5 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s := IH.getD pay.unpair.1 0
  let n := pay.unpair.2.unpair.1
  let φc := normFormulaCode n pay.unpair.2.unpair.2
  bif nonzeroBool s && (summaryArity s == n) && (summaryConclusion s == Nat.pair 2 0) then
    packSummary (summaryAxCodes s) n (summaryCtxCodes s) φc
  else 0

private lemma primrec_stepCase5 : Primrec stepCase5 := by
  have hs := primrec_hist_get1
  have hφ := primrec₂_normFormulaCode.comp primrec_hist_p21 primrec_hist_p22
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.beq.comp (primrec_summaryArity.comp hs) primrec_hist_p21
  have hb3 := Primrec.beq.comp (primrec_summaryConclusion.comp hs) (Primrec.const (Nat.pair 2 0))
  exact Primrec.cond (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) primrec_hist_p21 (primrec_summaryCtxCodes.comp hs) hφ)
    (Primrec.const 0)

private def stepCase6 (IH : StepHist) : ℕ :=
  let s := IH.getD IH.length.unpair.2 0
  let ctx := summaryCtxCodes s
  let αc := ctx.getD 0 0
  bif nonzeroBool s && !listIsEmptyBool ctx && (αc.unpair.1 == 3) &&
      (αc.unpair.2.unpair.2 == Nat.pair 2 0) &&
      (summaryConclusion s == Nat.pair 2 0) then
    packSummary (summaryAxCodes s) (summaryArity s) ctx.tail αc.unpair.2.unpair.1
  else 0

private lemma primrec_stepCase6 : Primrec stepCase6 := by
  have hs := primrec_hist_getPay
  have hctx := primrec_summaryCtxCodes.comp hs
  have hα := (Primrec.list_getD (0 : ℕ)).comp hctx (Primrec.const 0)
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.not.comp (primrec_listIsEmptyBool.comp hctx)
  have hb3 := Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp hα)) (Primrec.const 3)
  have hb4 := Primrec.beq.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hα))))
    (Primrec.const (Nat.pair 2 0))
  have hb5 := Primrec.beq.comp (primrec_summaryConclusion.comp hs) (Primrec.const (Nat.pair 2 0))
  have hφ := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hα)))
  exact Primrec.cond
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3) hb4) hb5)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) (primrec_summaryArity.comp hs)
      (Primrec.list_tail.comp hctx) hφ)
    (Primrec.const 0)

private def stepCase7 (IH : StepHist) : ℕ :=
  let s := IH.getD IH.length.unpair.2 0
  let n := summaryArity s
  bif nonzeroBool s then
    packSummary (summaryAxCodes s) (n + 1)
      ((summaryCtxCodes s).map (weakenFormulaCode n))
      (weakenFormulaCode n (summaryConclusion s))
  else 0

private lemma primrec_stepCase7 : Primrec stepCase7 := by
  have hs := primrec_hist_getPay
  have hn := primrec_summaryArity.comp hs
  have hΓ := primrec₂_mapWeak.comp hn (primrec_summaryCtxCodes.comp hs)
  have hφ := primrec₂_weakenFormulaCode.comp hn (primrec_summaryConclusion.comp hs)
  exact Primrec.cond (primrec_nonzeroBool.comp hs)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) (Primrec.succ.comp hn) hΓ hφ)
    (Primrec.const 0)

private def stepCase8 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s := IH.getD pay.unpair.1 0
  let n := pay.unpair.2.unpair.1
  let Γc := (decodeNatList pay.unpair.2.unpair.2).map (normFormulaCode n)
  bif nonzeroBool s && (summaryArity s == n + 1) &&
      listEqBool (summaryCtxCodes s) (Γc.map (weakenFormulaCode n)) then
    packSummary (summaryAxCodes s) n Γc (Nat.pair 4 (summaryConclusion s))
  else 0

private lemma primrec_stepCase8 : Primrec stepCase8 := by
  have hs := primrec_hist_get1
  have hn := primrec_hist_p21
  have hΓ := primrec₂_mapNorm.comp hn (primrec_decodeNatList.comp primrec_hist_p22)
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.beq.comp (primrec_summaryArity.comp hs) (Primrec.succ.comp hn)
  have hb3 := primrec₂_listEqBool.comp
    (primrec_summaryCtxCodes.comp hs) (primrec₂_mapWeak.comp hn hΓ)
  have hconc := Primrec₂.natPair.comp (Primrec.const 4) (primrec_summaryConclusion.comp hs)
  exact Primrec.cond (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3)
    (primrec_packSummary_comp (primrec_summaryAxCodes.comp hs) hn hΓ hconc)
    (Primrec.const 0)

private def stepCase9 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s := IH.getD pay.unpair.1 0
  let n := pay.unpair.2.unpair.1
  let rest := pay.unpair.2.unpair.2
  bif nonzeroBool s && (summaryArity s == n) &&
      (summaryConclusion s == Nat.pair 4 (normFormulaCode (n + 1) rest.unpair.1)) then
    packSummary (summaryAxCodes s) n (summaryCtxCodes s)
      (subst0FormulaCode n rest.unpair.1 rest.unpair.2)
  else 0

private lemma primrec_stepCase9 : Primrec stepCase9 := by
  have hs := primrec_hist_get1
  have hn := primrec_hist_p21
  have hr1 := Primrec.fst.comp (Primrec.unpair.comp primrec_hist_p22)
  have hr2 := Primrec.snd.comp (Primrec.unpair.comp primrec_hist_p22)
  have hallc := Primrec₂.natPair.comp (Primrec.const 4)
    (primrec₂_normFormulaCode.comp (Primrec.succ.comp hn) hr1)
  have hb1 := primrec_nonzeroBool.comp hs
  have hb2 := Primrec.beq.comp (primrec_summaryArity.comp hs) hn
  have hb3 := Primrec.beq.comp (primrec_summaryConclusion.comp hs) hallc
  have hsub := primrec_subst0FormulaCode.comp (Primrec.pair (Primrec.pair hn hr1) hr2)
  exact Primrec.cond (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3)
    (primrec_packSummary_comp
      (primrec_summaryAxCodes.comp hs) hn (primrec_summaryCtxCodes.comp hs) hsub)
    (Primrec.const 0)

private def stepCase10 (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let n := pay.unpair.1
  let Γc := (decodeNatList pay.unpair.2.unpair.1).map (normFormulaCode n)
  let tc := normTermCode n pay.unpair.2.unpair.2
  packSummary [] n Γc (Nat.pair 0 (Nat.pair tc tc))

private lemma primrec_stepCase10 : Primrec stepCase10 := by
  have hΓ := primrec₂_mapNorm.comp primrec_hist_p1 (primrec_decodeNatList.comp primrec_hist_p21)
  have htc := primrec₂_normTermCode.comp primrec_hist_p1 primrec_hist_p22
  have hconc := Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp htc htc)
  exact primrec_packSummary_comp (Primrec.const []) primrec_hist_p1 hΓ hconc

private def stepCase11CondA (IH : StepHist) : Bool :=
  let pay := IH.length.unpair.2
  let s₁ := IH.getD pay.unpair.1.unpair.1 0
  let s₂ := IH.getD pay.unpair.1.unpair.2 0
  let n := pay.unpair.2.unpair.1
  nonzeroBool s₁ && nonzeroBool s₂ && (summaryArity s₁ == n) && (summaryArity s₂ == n) &&
    listEqBool (summaryCtxCodes s₁) (summaryCtxCodes s₂)

private lemma primrec_stepCase11CondA : Primrec stepCase11CondA := by
  have hs₁ := primrec_hist_get11
  have hs₂ := primrec_hist_get12
  have hn := primrec_hist_p21
  have hb1 := primrec_nonzeroBool.comp hs₁
  have hb2 := primrec_nonzeroBool.comp hs₂
  have hb3 := Primrec.beq.comp (primrec_summaryArity.comp hs₁) hn
  have hb4 := Primrec.beq.comp (primrec_summaryArity.comp hs₂) hn
  have hb5 := primrec₂_listEqBool.comp
    (primrec_summaryCtxCodes.comp hs₁) (primrec_summaryCtxCodes.comp hs₂)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3) hb4)
    hb5

private def stepCase11CondB (IH : StepHist) : Bool :=
  let pay := IH.length.unpair.2
  let s₁ := IH.getD pay.unpair.1.unpair.1 0
  let s₂ := IH.getD pay.unpair.1.unpair.2 0
  let n := pay.unpair.2.unpair.1
  let rest := pay.unpair.2.unpair.2
  let t₁c := normTermCode n rest.unpair.2.unpair.1
  let t₂c := normTermCode n rest.unpair.2.unpair.2
  (summaryConclusion s₁ == Nat.pair 0 (Nat.pair t₁c t₂c)) &&
    (summaryConclusion s₂ == subst0FormulaCode n rest.unpair.1 rest.unpair.2.unpair.1)

private lemma primrec_stepCase11CondB : Primrec stepCase11CondB := by
  have hs₁ := primrec_hist_get11
  have hs₂ := primrec_hist_get12
  have hn := primrec_hist_p21
  have hr1 := Primrec.fst.comp (Primrec.unpair.comp primrec_hist_p22)
  have hr2 := Primrec.snd.comp (Primrec.unpair.comp primrec_hist_p22)
  have hr21 := Primrec.fst.comp (Primrec.unpair.comp hr2)
  have hr22 := Primrec.snd.comp (Primrec.unpair.comp hr2)
  have ht₁ := primrec₂_normTermCode.comp hn hr21
  have ht₂ := primrec₂_normTermCode.comp hn hr22
  have heqc := Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp ht₁ ht₂)
  have hsub₁ := primrec_subst0FormulaCode.comp (Primrec.pair (Primrec.pair hn hr1) hr21)
  exact Primrec.and.comp
    (Primrec.beq.comp (primrec_summaryConclusion.comp hs₁) heqc)
    (Primrec.beq.comp (primrec_summaryConclusion.comp hs₂) hsub₁)

private def stepCase11Then (IH : StepHist) : ℕ :=
  let pay := IH.length.unpair.2
  let s₁ := IH.getD pay.unpair.1.unpair.1 0
  let s₂ := IH.getD pay.unpair.1.unpair.2 0
  let n := pay.unpair.2.unpair.1
  let rest := pay.unpair.2.unpair.2
  packSummary (summaryAxCodes s₁ ++ summaryAxCodes s₂) n (summaryCtxCodes s₁)
    (subst0FormulaCode n rest.unpair.1 rest.unpair.2.unpair.2)

private lemma primrec_stepCase11Then : Primrec stepCase11Then := by
  have hs₁ := primrec_hist_get11
  have hs₂ := primrec_hist_get12
  have hn := primrec_hist_p21
  have hr1 := Primrec.fst.comp (Primrec.unpair.comp primrec_hist_p22)
  have hr2 := Primrec.snd.comp (Primrec.unpair.comp primrec_hist_p22)
  have hr22 := Primrec.snd.comp (Primrec.unpair.comp hr2)
  have hsub₂ := primrec_subst0FormulaCode.comp (Primrec.pair (Primrec.pair hn hr1) hr22)
  have haxs := Primrec.list_append.comp
    (primrec_summaryAxCodes.comp hs₁) (primrec_summaryAxCodes.comp hs₂)
  exact primrec_packSummary_comp haxs hn (primrec_summaryCtxCodes.comp hs₁) hsub₂

private def stepCase11 (IH : StepHist) : ℕ :=
  bif stepCase11CondA IH && stepCase11CondB IH then stepCase11Then IH else 0

private lemma primrec_stepCase11 : Primrec stepCase11 :=
  Primrec.cond (Primrec.and.comp primrec_stepCase11CondA primrec_stepCase11CondB)
    primrec_stepCase11Then (Primrec.const 0)

private def defaultSummary : ℕ :=
  packSummary [normFormulaCode 0 0] 0 [] (normFormulaCode 0 0)

private def checkProofStep (IH : StepHist) : ℕ :=
  let tag := IH.length.unpair.1
  bif tag == 0 then stepCase0 IH
  else bif tag == 1 then stepCase1 IH
  else bif tag == 2 then stepCase2 IH
  else bif tag == 3 then stepCase3 IH
  else bif tag == 4 then stepCase4 IH
  else bif tag == 5 then stepCase5 IH
  else bif tag == 6 then stepCase6 IH
  else bif tag == 7 then stepCase7 IH
  else bif tag == 8 then stepCase8 IH
  else bif tag == 9 then stepCase9 IH
  else bif tag == 10 then stepCase10 IH
  else bif tag == 11 then stepCase11 IH
  else defaultSummary

private lemma primrec_checkProofStep : Primrec checkProofStep := by
  have htag : Primrec (fun IH : StepHist ↦ IH.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)
  have hdef : Primrec (fun _ : StepHist ↦ defaultSummary) := Primrec.const defaultSummary
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 0)) primrec_stepCase0 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 1)) primrec_stepCase1 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 2)) primrec_stepCase2 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 3)) primrec_stepCase3 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 4)) primrec_stepCase4 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 5)) primrec_stepCase5 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 6)) primrec_stepCase6 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 7)) primrec_stepCase7 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 8)) primrec_stepCase8 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 9)) primrec_stepCase9 ?_
  refine Primrec.cond (Primrec.beq.comp htag (Primrec.const 10)) primrec_stepCase10 ?_
  exact Primrec.cond (Primrec.beq.comp htag (Primrec.const 11)) primrec_stepCase11 hdef

private lemma map_normFormulaCode_eq (n : ℕ) (l : List ℕ) :
    l.map (normFormulaCode n) = (l.map (ofNatFormula n)).map encodeFormula := by
  rw [List.map_map]; rfl

private lemma subsetNatListBool_map_encodeFormula {n : ℕ} (Γ : List (ArithFormula n))
    (l : List ℕ) :
    subsetNatListBool (Γ.map encodeFormula) (l.map (normFormulaCode n)) =
      Γ.all (fun ψ ↦ decide (ψ ∈ l.map (ofNatFormula n))) := by
  unfold subsetNatListBool
  induction Γ with
  | nil => rfl
  | cons ψ tl ih =>
    simp only [List.map_cons, List.all_cons, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [memNatListBool_eq_true, map_normFormulaCode_eq, decide_eq_true_eq]
    exact mem_map_encodeFormula_iff

private lemma hist_getD_of_lt {k idx : ℕ} (h : idx < k) :
    (List.map (fun m ↦ checkProofNat m) (List.range k)).getD idx 0 =
      checkProofNat idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

@[simp]
private lemma nonzeroBool_packSummary (axCodes : List ℕ) (n : ℕ) (Γc : List ℕ) (φc : ℕ) :
    nonzeroBool (packSummary axCodes n Γc φc) = true := rfl

/-- `checkProofNat` is primitive recursive. -/
theorem primrec_checkProofNat : Primrec checkProofNat := by
  let g : Unit → StepHist → Option ℕ := fun _ IH ↦ some (checkProofStep IH)
  have hg : Primrec₂ g :=
    Primrec.to₂ (Primrec.option_some_iff.2 (primrec_checkProofStep.comp Primrec.snd))
  have h2 : Primrec₂ (fun (_ : Unit) (k : ℕ) ↦ checkProofNat k) := by
    refine Primrec.nat_strong_rec (fun _ k ↦ checkProofNat k) hg fun _ k ↦ ?_
    dsimp only [g]
    congr 1
    unfold checkProofStep
    have hlen : (List.map (fun m ↦ checkProofNat m) (List.range k)).length = k := by
      rw [List.length_map, List.length_range]
    rw [hlen]
    conv_rhs => rw [checkProofNat, ofNatProofTree, ofNatProofTreeAux]
    have hsub_of_pos (hpos : 1 ≤ k.unpair.1) : k.unpair.2 < k := by
      have hp := lt_pair_of_pos_left (tag := k.unpair.1) (pay := k.unpair.2) hpos
      rwa [Nat.pair_unpair] at hp
    let IH : StepHist := List.map (fun m ↦ checkProofNat m) (List.range k)
    rcases htag : k.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · change stepCase0 IH = wrapSummary (checkProofTree (.ax (ofNatFormula 0 k.unpair.2)))
      dsimp only [stepCase0, checkProofTree_ax, IH, wrapSummary]; rw [hlen]; rfl
    · change stepCase1 IH = wrapSummary (checkProofTree (.hyp k.unpair.2.unpair.1
        ((decodeNatList k.unpair.2.unpair.2.unpair.1).map (ofNatFormula k.unpair.2.unpair.1))
        (ofNatFormula k.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2)))
      dsimp only [stepCase1, checkProofTree_hyp, IH]
      rw [hlen]
      have hmem : memNatListBool
            (normFormulaCode k.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2)
            (List.map (normFormulaCode k.unpair.2.unpair.1)
              (decodeNatList k.unpair.2.unpair.2.unpair.1)) =
          decide (ofNatFormula k.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2 ∈
            List.map (ofNatFormula k.unpair.2.unpair.1)
              (decodeNatList k.unpair.2.unpair.2.unpair.1)) := by
        apply Bool.eq_iff_iff.mpr
        rw [memNatListBool_eq_true, map_normFormulaCode_eq, decide_eq_true_eq]
        exact mem_map_encodeFormula_iff
      rw [hmem]
      rcases hd : decide (ofNatFormula k.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2 ∈
          List.map (ofNatFormula k.unpair.2.unpair.1)
            (decodeNatList k.unpair.2.unpair.2.unpair.1))
      · rw [eval_ite_neg Bool.false_ne_true]; rfl
      · rw [eval_ite_pos rfl]; dsimp only [wrapSummary]; rw [map_normFormulaCode_eq]; rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change stepCase2 IH = wrapSummary (checkProofTree (.weakenCtx k.unpair.2.unpair.2.unpair.1
        (ofNatProofTreeAux k k.unpair.2.unpair.1)
        ((decodeNatList k.unpair.2.unpair.2.unpair.2).map
          (ofNatFormula k.unpair.2.unpair.2.unpair.1))))
      dsimp only [stepCase2, checkProofTree_weakenCtx, IH]
      rw [hlen, hist_getD_of_lt hp1, ofNatProofTreeAux_eq _ k hp1]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2.unpair.1) with
          _ | ⟨axs, ⟨m, Γ, φ⟩⟩
      · rfl
      · dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
          bind, Option.bind]
        rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
          summaryAxCodes_packSummary, summaryConclusion_packSummary]
        let n := k.unpair.2.unpair.2.unpair.1
        by_cases hmn : m = n
        · subst hmn
          rw [beq_self_eq_true, Bool.true_and, subsetNatListBool_map_encodeFormula,
            eval_dite_pos rfl]
          dsimp only []
          rcases hall : Γ.all (fun ψ ↦ decide (ψ ∈
              List.map (ofNatFormula n) (decodeNatList k.unpair.2.unpair.2.unpair.2)))
          · rw [eval_ite_neg Bool.false_ne_true]; rfl
          · rw [eval_ite_pos rfl, map_normFormulaCode_eq]; rfl
        · rw [beq_false_of_ne hmn, eval_dite_neg hmn]; rfl
    · have hpay := hsub_of_pos (by omega)
      change stepCase3 IH =
        wrapSummary (checkProofTree (.impIntro (ofNatProofTreeAux k k.unpair.2)))
      dsimp only [stepCase3, checkProofTree_impIntro, IH]
      rw [hlen, hist_getD_of_lt hpay, ofNatProofTreeAux_eq _ k hpay]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2) with _ | ⟨axs, ⟨n, ctx, ψ⟩⟩
      · rfl
      · dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
          bind, Option.bind]
        rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
          summaryAxCodes_packSummary, summaryConclusion_packSummary]
        rcases ctx with _ | ⟨α, Γ⟩ <;> rfl
    · have hpay := hsub_of_pos (by omega)
      have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hp2 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      change stepCase4 IH = wrapSummary (checkProofTree (.impElim
        (ofNatProofTreeAux k k.unpair.2.unpair.1) (ofNatProofTreeAux k k.unpair.2.unpair.2)))
      dsimp only [stepCase4, checkProofTree_impElim, IH]
      rw [hlen, hist_getD_of_lt hp1, hist_getD_of_lt hp2,
        ofNatProofTreeAux_eq _ k hp1, ofNatProofTreeAux_eq _ k hp2]
      unfold checkProofNat
      rcases htr₁ : checkProofTree (ofNatProofTree k.unpair.2.unpair.1) with
          _ | ⟨axs₁, ⟨n₁, Γ₁, χ⟩⟩
      · rfl
      rcases htr₂ : checkProofTree (ofNatProofTree k.unpair.2.unpair.2) with
          _ | ⟨axs₂, ⟨n₂, Γ₂, φ⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryArity_packSummary,
        summaryCtxCodes_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryAxCodes_packSummary,
        summaryConclusion_packSummary, summaryConclusion_packSummary]
      by_cases hn : n₁ = n₂
      · subst n₁
        rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
        dsimp only []
        rcases χ with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩ | _ | ⟨α, ψ⟩ | ⟨ψ⟩
        · rw [encodeFormula_eq, Nat.unpair_pair]; dsimp only []
          cases listEqBool (Γ₁.map encodeFormula) (Γ₂.map encodeFormula) <;> rfl
        · rw [encodeFormula_le, Nat.unpair_pair]; dsimp only []
          cases listEqBool (Γ₁.map encodeFormula) (Γ₂.map encodeFormula) <;> rfl
        · rw [encodeFormula_bot, Nat.unpair_pair]; dsimp only []
          cases listEqBool (Γ₁.map encodeFormula) (Γ₂.map encodeFormula) <;> rfl
        · rw [encodeFormula_imp]; repeat rw [Nat.unpair_pair]; dsimp only []
          by_cases hΓ : Γ₁ = Γ₂
          · subst hΓ
            rw [listEqBool_eq_true.mpr rfl]
            by_cases hα : α = φ
            · subst hα
              rw [beq_self_eq_true, beq_self_eq_true, eval_ite_pos (decide_eq_true ⟨rfl, rfl⟩)]
              dsimp only [wrapSummary]; rw [List.map_append]; rfl
            · rw [beq_false_of_ne (mt encodeFormula_inj hα),
                eval_ite_neg (by simpa only [decide_eq_true_eq, true_and] using hα)]; rfl
          · rw [listEqBool_eq_false (mt map_encodeFormula_inj.mp hΓ),
              eval_ite_neg (by intro hd; exact hΓ (of_decide_eq_true hd).1)]; rfl
        · rw [encodeFormula_all, Nat.unpair_pair]; dsimp only []
          cases listEqBool (Γ₁.map encodeFormula) (Γ₂.map encodeFormula) <;> rfl
      · rw [beq_false_of_ne hn, eval_dite_neg hn]; rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change stepCase5 IH = wrapSummary (checkProofTree (.botElim k.unpair.2.unpair.2.unpair.1
        (ofNatFormula k.unpair.2.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2)
        (ofNatProofTreeAux k k.unpair.2.unpair.1)))
      dsimp only [stepCase5, checkProofTree_botElim, IH]
      rw [hlen, hist_getD_of_lt hp1, ofNatProofTreeAux_eq _ k hp1]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2.unpair.1) with
          _ | ⟨axs, ⟨m, Γ, χ⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryConclusion_packSummary]
      by_cases hm : m = k.unpair.2.unpair.2.unpair.1
      · subst m
        rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
        dsimp only []
        by_cases hb : χ = .bot
        · subst hb
          rw [encodeFormula_bot, beq_self_eq_true, eval_ite_pos (decide_eq_true rfl)]; rfl
        · have hb_ne : encodeFormula χ ≠ Nat.pair 2 0 :=
            fun h ↦ hb (encodeFormula_inj (by simpa using h))
          rw [beq_false_of_ne hb_ne, eval_ite_neg (by simpa only [decide_eq_true_eq] using hb)]; rfl
      · rw [beq_false_of_ne hm, eval_dite_neg hm]; rfl
    · have hpay := hsub_of_pos (by omega)
      change stepCase6 IH =
        wrapSummary (checkProofTree (.byContra (ofNatProofTreeAux k k.unpair.2)))
      dsimp only [stepCase6, checkProofTree_byContra, IH]
      rw [hlen, hist_getD_of_lt hpay, ofNatProofTreeAux_eq _ k hpay]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2) with _ | ⟨axs, ⟨n, ctx, χ⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryConclusion_packSummary]
      rcases ctx with _ | ⟨α, Γ⟩
      · rfl
      rw [List.map_cons, listIsEmptyBool_cons, List.getD_cons_zero, List.tail_cons]
      rcases α with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩ | _ | ⟨φ, δ⟩ | ⟨ψ⟩
      · rw [encodeFormula_eq, Nat.unpair_pair]; rfl
      · rw [encodeFormula_le, Nat.unpair_pair]; rfl
      · rw [encodeFormula_bot, Nat.unpair_pair]; rfl
      · rw [encodeFormula_imp]; repeat rw [Nat.unpair_pair]
        simp only [beq_self_eq_true, Bool.not_false, Bool.true_and]
        rcases δ with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩ | _ | ⟨β₁, β₂⟩ | ⟨β⟩
        · have hne : encodeFormula (ArithFormula.eq t₁ t₂) ≠ Nat.pair 2 0 := by
            intro h; have := congrArg (fun x ↦ x.unpair.1) h
            rw [encodeFormula_eq, Nat.unpair_pair, Nat.unpair_pair] at this; omega
          rw [beq_false_of_ne hne]; rfl
        · have hne : encodeFormula (ArithFormula.le t₁ t₂) ≠ Nat.pair 2 0 := by
            intro h; have := congrArg (fun x ↦ x.unpair.1) h
            rw [encodeFormula_le, Nat.unpair_pair, Nat.unpair_pair] at this; omega
          rw [beq_false_of_ne hne]; rfl
        · dsimp only []
          rw [encodeFormula_bot, beq_self_eq_true, Bool.true_and]
          by_cases hb : χ = .bot
          · subst hb
            rw [encodeFormula_bot, beq_self_eq_true, eval_ite_pos (decide_eq_true rfl)]; rfl
          · have hb_ne : encodeFormula χ ≠ Nat.pair 2 0 :=
              fun h ↦ hb (encodeFormula_inj (by simpa using h))
            rw [beq_false_of_ne hb_ne,
              eval_ite_neg (by simpa only [decide_eq_true_eq] using hb)]; rfl
        · have hne : encodeFormula (β₁.imp β₂) ≠ Nat.pair 2 0 := by
            intro h; have := congrArg (fun x ↦ x.unpair.1) h
            rw [encodeFormula_imp, Nat.unpair_pair, Nat.unpair_pair] at this; omega
          rw [beq_false_of_ne hne]; rfl
        · have hne : encodeFormula (ArithFormula.all β) ≠ Nat.pair 2 0 := by
            intro h; have := congrArg (fun x ↦ x.unpair.1) h
            rw [encodeFormula_all, Nat.unpair_pair, Nat.unpair_pair] at this; omega
          rw [beq_false_of_ne hne]; rfl
      · rw [encodeFormula_all, Nat.unpair_pair]; rfl
    · have hpay := hsub_of_pos (by omega)
      change stepCase7 IH =
        wrapSummary (checkProofTree (.weakenVar (ofNatProofTreeAux k k.unpair.2)))
      dsimp only [stepCase7, checkProofTree_weakenVar, IH]
      rw [hlen, hist_getD_of_lt hpay, ofNatProofTreeAux_eq _ k hpay]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2) with _ | ⟨axs, ⟨n, Γ, φ⟩⟩
      · rfl
      · dsimp only [wrapSummary, nonzeroBool_packSummary, bind, Option.bind]
        rw [summaryAxCodes_packSummary, summaryArity_packSummary,
          summaryCtxCodes_packSummary, summaryConclusion_packSummary]
        rw [List.map_map]
        have h1 : (weakenFormulaCode n ∘ encodeFormula) =
            (encodeFormula ∘ ArithFormula.weaken (n := n)) :=
          funext fun ψ ↦ by simp
        have h2_eq : weakenFormulaCode n (encodeFormula φ) = encodeFormula φ.weaken := by simp
        rw [h1, h2_eq, ← List.map_map]; rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change stepCase8 IH = wrapSummary (checkProofTree (.allIntro k.unpair.2.unpair.2.unpair.1
        ((decodeNatList k.unpair.2.unpair.2.unpair.2).map
          (ofNatFormula k.unpair.2.unpair.2.unpair.1))
        (ofNatProofTreeAux k k.unpair.2.unpair.1)))
      dsimp only [stepCase8, checkProofTree_allIntro, IH]
      rw [hlen, hist_getD_of_lt hp1, ofNatProofTreeAux_eq _ k hp1]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2.unpair.1) with
          _ | ⟨axs, ⟨m, ctx, φ⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryConclusion_packSummary]
      by_cases hm : m = k.unpair.2.unpair.2.unpair.1 + 1
      · subst m
        rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
        dsimp only []
        let n := k.unpair.2.unpair.2.unpair.1
        let Γ := (decodeNatList k.unpair.2.unpair.2.unpair.2).map (ofNatFormula n)
        have hctx_eq :
            ((decodeNatList k.unpair.2.unpair.2.unpair.2).map (normFormulaCode n)).map
              (weakenFormulaCode n) =
            (Γ.map ArithFormula.weaken).map encodeFormula := by
          dsimp only [Γ]
          simp only [List.map_map, Function.comp_def, normFormulaCode_eq_encodeFormula,
            weakenFormulaCode_encodeFormula]
        rw [hctx_eq]
        by_cases hc : ctx = Γ.map ArithFormula.weaken
        · rw [listEqBool_eq_true.mpr (hc ▸ rfl), eval_ite_pos (decide_eq_true hc),
            map_normFormulaCode_eq]; rfl
        · rw [listEqBool_eq_false (mt map_encodeFormula_inj.mp hc),
            eval_ite_neg (by simpa only [decide_eq_true_eq] using hc)]; rfl
      · rw [beq_false_of_ne hm, eval_dite_neg hm]; rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      change stepCase9 IH = wrapSummary (checkProofTree (.allElim k.unpair.2.unpair.2.unpair.1
        (ofNatFormula (k.unpair.2.unpair.2.unpair.1 + 1) k.unpair.2.unpair.2.unpair.2.unpair.1)
        (ofNatTerm k.unpair.2.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2.unpair.2)
        (ofNatProofTreeAux k k.unpair.2.unpair.1)))
      dsimp only [stepCase9, checkProofTree_allElim, IH]
      rw [hlen, hist_getD_of_lt hp1, ofNatProofTreeAux_eq _ k hp1]
      unfold checkProofNat
      rcases htr : checkProofTree (ofNatProofTree k.unpair.2.unpair.1) with
          _ | ⟨axs, ⟨m, Γ, χ⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryConclusion_packSummary]
      let n := k.unpair.2.unpair.2.unpair.1
      let rest := k.unpair.2.unpair.2.unpair.2
      by_cases hm : m = n
      · subst hm
        rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
        dsimp only []
        by_cases hc : χ = .all (ofNatFormula (n + 1) rest.unpair.1)
        · rw [hc]
          have hbeq : (encodeFormula (ArithFormula.all (ofNatFormula (n + 1) rest.unpair.1)) ==
              Nat.pair 4 (normFormulaCode (n + 1) rest.unpair.1)) = true :=
            beq_self_eq_true _
          rw [hbeq, eval_ite_pos (decide_eq_true rfl)]; rfl
        · have hnc : encodeFormula χ ≠ Nat.pair 4 (normFormulaCode (n + 1) rest.unpair.1) :=
            fun h ↦ hc (encodeFormula_inj (h.trans rfl))
          rw [beq_false_of_ne hnc, eval_ite_neg (by simpa only [decide_eq_true_eq] using hc)]; rfl
      · rw [beq_false_of_ne hm, eval_dite_neg hm]; rfl
    · change stepCase10 IH = wrapSummary (checkProofTree (.eqRefl k.unpair.2.unpair.1
        ((decodeNatList k.unpair.2.unpair.2.unpair.1).map (ofNatFormula k.unpair.2.unpair.1))
        (ofNatTerm k.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2)))
      dsimp only [stepCase10, checkProofTree_eqRefl, IH, wrapSummary]
      rw [hlen, map_normFormulaCode_eq]; rfl
    · have hp1 := lt_of_le_of_lt (Nat.unpair_left_le _) (hsub_of_pos (by omega))
      have hp11 := lt_of_le_of_lt (Nat.unpair_left_le _) hp1
      have hp12 := lt_of_le_of_lt (Nat.unpair_right_le _) hp1
      change stepCase11 IH = wrapSummary (checkProofTree (.eqSubst k.unpair.2.unpair.2.unpair.1
        (ofNatFormula (k.unpair.2.unpair.2.unpair.1 + 1) k.unpair.2.unpair.2.unpair.2.unpair.1)
        (ofNatTerm k.unpair.2.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1)
        (ofNatTerm k.unpair.2.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2)
        (ofNatProofTreeAux k k.unpair.2.unpair.1.unpair.1)
        (ofNatProofTreeAux k k.unpair.2.unpair.1.unpair.2)))
      dsimp only [stepCase11, stepCase11CondA, stepCase11CondB, stepCase11Then,
        checkProofTree_eqSubst, IH]
      rw [hlen, hist_getD_of_lt hp11, hist_getD_of_lt hp12,
        ofNatProofTreeAux_eq _ k hp11, ofNatProofTreeAux_eq _ k hp12]
      unfold checkProofNat
      rcases htr₁ : checkProofTree (ofNatProofTree k.unpair.2.unpair.1.unpair.1) with
          _ | ⟨axs₁, ⟨m₁, Γ₁, χ₁⟩⟩
      · rfl
      rcases htr₂ : checkProofTree (ofNatProofTree k.unpair.2.unpair.1.unpair.2) with
          _ | ⟨axs₂, ⟨m₂, Γ₂, χ₂⟩⟩
      · rfl
      dsimp only [wrapSummary, nonzeroBool_packSummary, Bool.true_and, Option.bind_some,
        bind, Option.bind]
      rw [summaryArity_packSummary, summaryArity_packSummary,
        summaryCtxCodes_packSummary, summaryCtxCodes_packSummary,
        summaryAxCodes_packSummary, summaryAxCodes_packSummary,
        summaryConclusion_packSummary, summaryConclusion_packSummary,
        normTermCode_eq_encodeTerm, normTermCode_eq_encodeTerm,
        subst0FormulaCode_eq_encodeFormula, subst0FormulaCode_eq_encodeFormula]
      generalize k.unpair.2.unpair.2.unpair.1 = n
      generalize ofNatFormula (n + 1) k.unpair.2.unpair.2.unpair.2.unpair.1 = φ₀
      generalize ofNatTerm n k.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 = t₁
      generalize ofNatTerm n k.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 = t₂
      have h_eqc : Nat.pair 0 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) =
          encodeFormula (.eq t₁ t₂) := rfl
      rw [h_eqc]
      by_cases hm₁ : m₁ = n
      · subst m₁
        rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
        dsimp only []
        by_cases hm₂ : m₂ = n
        · subst m₂
          rw [beq_self_eq_true, Bool.true_and, eval_dite_pos rfl]
          dsimp only []
          by_cases hΓ : Γ₁ = Γ₂
          · subst hΓ
            rw [listEqBool_self (Γ₁.map encodeFormula), Bool.true_and]
            by_cases hχ₁ : χ₁ = .eq t₁ t₂
            · subst hχ₁
              rw [beq_self_eq_true, Bool.true_and]
              by_cases hχ₂ : χ₂ = φ₀.subst0 t₁
              · subst hχ₂
                rw [beq_self_eq_true, eval_ite_pos (decide_eq_true ⟨rfl, rfl, rfl⟩)]
                dsimp only [wrapSummary]; rw [List.map_append]; rfl
              · rw [beq_false_of_ne (mt encodeFormula_inj hχ₂),
                  eval_ite_neg (by intro hd; exact hχ₂ (of_decide_eq_true hd).2.2)]; rfl
            · rw [beq_false_of_ne (mt encodeFormula_inj hχ₁),
                eval_ite_neg (by intro hd; exact hχ₁ (of_decide_eq_true hd).2.1)]; rfl
          · rw [listEqBool_eq_false (mt map_encodeFormula_inj.mp hΓ),
              eval_ite_neg (by intro hd; exact hΓ (of_decide_eq_true hd).1)]; rfl
        · rw [beq_false_of_ne hm₂, eval_dite_neg hm₂]; rfl
      · rw [beq_false_of_ne hm₁, eval_dite_neg hm₁]; rfl
    · change defaultSummary = wrapSummary (checkProofTree (.ax (ofNatFormula 0 0)))
      rfl
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Exact characterization of `Provable T φ` via the natural-number proof checker
`checkProofNat`. -/
theorem provable_iff_exists_checkProofNat {T : Set ArithSentence} (φ : ArithSentence) :
    Provable T φ ↔
      ∃ (k : ℕ) (axCodes : List ℕ),
        checkProofNat k = packSummary axCodes 0 [] (encodeFormula φ) ∧
          ∀ c ∈ axCodes, ofNatFormula 0 c ∈ T := by
  rw [provable_iff_exists_proofTree]
  constructor
  · rintro ⟨tr, axs, htr, haxs⟩
    refine ⟨encodeProofTree tr, axs.map encodeFormula, ?_, ?_⟩
    · simp [checkProofNat, ofNatProofTree_encodeProofTree, htr, wrapSummary]
    · intro c hc
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hc
      simpa using haxs χ hχ
  · rintro ⟨k, axCodes, hk, haxs⟩
    unfold checkProofNat at hk
    rcases htr : checkProofTree (ofNatProofTree k) with _ | ⟨axs', ⟨n, Γ, ψ⟩⟩
    · simp [htr, wrapSummary, packSummary] at hk
    rw [htr] at hk
    dsimp only [wrapSummary] at hk
    have hax : axs'.map encodeFormula = axCodes := by simpa using congrArg summaryAxCodes hk
    have hn : n = 0 := by simpa using congrArg summaryArity hk
    subst hn
    have hΓ : Γ = [] := by simpa using congrArg summaryCtxCodes hk
    subst hΓ
    have hψ : ψ = φ := encodeFormula_inj (by simpa using congrArg summaryConclusion hk)
    subst hψ
    refine ⟨ofNatProofTree k, axs', htr, fun χ hχ ↦ ?_⟩
    have hmem : encodeFormula χ ∈ axCodes := hax ▸ List.mem_map_of_mem hχ
    simpa using haxs (encodeFormula χ) hmem

private def isClosedSummaryFor (φc s : ℕ) : Bool :=
  nonzeroBool s && (summaryArity s == 0) && listIsEmptyBool (summaryCtxCodes s) &&
    (summaryConclusion s == φc)

private lemma primrec₂_isClosedSummaryFor : Primrec₂ isClosedSummaryFor := by
  have hb1 : Primrec (fun q : ℕ × ℕ ↦ nonzeroBool q.2) :=
    primrec_nonzeroBool.comp Primrec.snd
  have hb2 : Primrec (fun q : ℕ × ℕ ↦ summaryArity q.2 == 0) :=
    Primrec.beq.comp (primrec_summaryArity.comp Primrec.snd) (Primrec.const 0)
  have hb3 : Primrec (fun q : ℕ × ℕ ↦ listIsEmptyBool (summaryCtxCodes q.2)) :=
    primrec_listIsEmptyBool.comp (primrec_summaryCtxCodes.comp Primrec.snd)
  have hb4 : Primrec (fun q : ℕ × ℕ ↦ summaryConclusion q.2 == q.1) :=
    Primrec.beq.comp (primrec_summaryConclusion.comp Primrec.snd) Primrec.fst
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3) hb4).to₂

private lemma checkProofNat_closed_iff (k φc : ℕ) :
    isClosedSummaryFor φc (checkProofNat k) = true ↔
      checkProofNat k = packSummary (summaryAxCodes (checkProofNat k)) 0 [] φc := by
  unfold checkProofNat
  rcases htr : checkProofTree (ofNatProofTree k) with _ | ⟨axs, ⟨n, Γ, ψ⟩⟩
  · simp [wrapSummary, isClosedSummaryFor, nonzeroBool, packSummary]
  · dsimp only [wrapSummary]
    simp only [isClosedSummaryFor, nonzeroBool_packSummary, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, listIsEmptyBool_eq_true, summaryArity_packSummary, summaryCtxCodes_packSummary,
      summaryConclusion_packSummary, summaryAxCodes_packSummary]
    constructor
    · rintro ⟨⟨rfl, hΓ⟩, rfl⟩
      rw [hΓ]
    · intro h
      have hn : n = 0 := by simpa using congrArg summaryArity h
      have hΓ : Γ.map encodeFormula = [] := by simpa using congrArg summaryCtxCodes h
      have hψ : encodeFormula ψ = φc := by simpa using congrArg summaryConclusion h
      exact ⟨⟨hn, hΓ⟩, hψ⟩

private lemma list_all_evaln_iff (c : Nat.Partrec.Code) (axCodes : List ℕ) :
    (∀ m ∈ axCodes, (c.eval m).Dom) ↔
      ∃ fuel : ℕ,
        (axCodes.all fun m ↦ (Nat.Partrec.Code.evaln fuel c m).isSome) = true := by
  constructor
  · intro hall
    induction axCodes with
    | nil => exact ⟨0, rfl⟩
    | cons m₀ tl ih =>
      obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp (hall m₀ List.mem_cons_self)
      obtain ⟨f₀, hf₀⟩ := Nat.Partrec.Code.evaln_complete.mp hy₀
      obtain ⟨f₁, hf₁⟩ := ih fun m hm ↦ hall m (List.mem_cons_of_mem _ hm)
      refine ⟨max f₀ f₁, ?_⟩
      simp only [List.all_cons, Bool.and_eq_true]
      refine ⟨Option.isSome_iff_exists.mpr
        ⟨y₀, Nat.Partrec.Code.evaln_mono (le_max_left f₀ f₁) hf₀⟩, ?_⟩
      rw [List.all_eq_true] at hf₁ ⊢
      intro m hm
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf₁ m hm)
      exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono (le_max_right f₀ f₁) hy⟩
  · rintro ⟨fuel, hfuel⟩ m hm
    rw [List.all_eq_true] at hfuel
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hfuel m hm)
    exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

private def checkCodeProofBool (c : Nat.Partrec.Code) (φc : ℕ) (w : ℕ × ℕ) : Bool :=
  let s := checkProofNat w.1
  isClosedSummaryFor φc s &&
    (summaryAxCodes s).all (fun m ↦ (Nat.Partrec.Code.evaln w.2 c m).isSome)

private lemma primrec_checkCodeProofBool (c : Nat.Partrec.Code) :
    Primrec (Function.uncurry (checkCodeProofBool c)) := by
  let P := ℕ × (ℕ × ℕ)
  have hs : Primrec (fun p : P ↦ checkProofNat p.2.1) :=
    primrec_checkProofNat.comp (Primrec.fst.comp Primrec.snd)
  have haxs : Primrec (fun p : P ↦ summaryAxCodes (checkProofNat p.2.1)) :=
    primrec_summaryAxCodes.comp hs
  have heval_bool : Primrec₂ (fun (p : P) (m : ℕ) ↦
      (Nat.Partrec.Code.evaln p.2.2 c m).isSome) := by
    have hev : Primrec (fun r : P × ℕ ↦ Nat.Partrec.Code.evaln r.1.2.2 c r.2) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const c))
          Primrec.snd)
    exact (Primrec.option_isSome.comp hev).to₂
  exact Primrec.and.comp
    (primrec₂_isClosedSummaryFor.comp Primrec.fst hs)
    (Primrec.list_all haxs heval_bool)

/-- If `T : Set ArithSentence` is recursively enumerable, then `Provable T` is recursively
enumerable. -/
theorem rePred_provable {T : Set ArithSentence} (hT : REPred (· ∈ T)) :
    REPred (Provable T) := by
  have hT_nat : REPred (fun m : ℕ ↦ ofNatFormula 0 m ∈ T) :=
    hT.comp (primrec_ofNatFormula 0).to_comp
  have hpart : Nat.Partrec
      (fun m : ℕ ↦ (Part.assert (ofNatFormula 0 m ∈ T) fun _ ↦ Part.some ()).map
        fun _ ↦ (0 : ℕ)) :=
    Partrec.nat_iff.mp (hT_nat.map (Computable.const 0).partrec)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  have hc_mem : ∀ m : ℕ, ofNatFormula 0 m ∈ T ↔ (c.eval m).Dom := fun m ↦ by
    simp [hc, Part.dom_iff_mem]
  have hcp : ComputablePred (Function.uncurry fun (φc : ℕ) (w : ℕ × ℕ) ↦
      checkCodeProofBool c φc w = true) :=
    (Primrec.eq.comp (primrec_checkCodeProofBool c) (Primrec.const true)).computablePred
  have hre_code : REPred (fun φc : ℕ ↦ ∃ w : ℕ × ℕ, checkCodeProofBool c φc w = true) :=
    REPred.exists hcp.to_re
  refine (hre_code.comp (Primrec.encode (α := ArithSentence)).to_comp).of_eq fun φ ↦ ?_
  suffices hiff : (∃ w, checkCodeProofBool c (Encodable.encode φ) w = true) ↔ Provable T φ by
    exact Part.ext fun _ ↦ by simp [hiff]
  rw [provable_iff_exists_checkProofNat]
  constructor
  · rintro ⟨⟨k, fuel⟩, htrue⟩
    dsimp only [checkCodeProofBool] at htrue
    rw [Bool.and_eq_true, checkProofNat_closed_iff] at htrue
    rcases htrue with ⟨hk, hfuel⟩
    refine ⟨k, summaryAxCodes (checkProofNat k), hk, fun m hm ↦ ?_⟩
    exact (hc_mem m).mpr ((list_all_evaln_iff c _).mpr ⟨fuel, hfuel⟩ m hm)
  · rintro ⟨k, axCodes, hk, haxs⟩
    obtain ⟨fuel, hfuel⟩ := (list_all_evaln_iff c axCodes).mp
      fun m hm ↦ (hc_mem m).mp (haxs m hm)
    refine ⟨⟨k, fuel⟩, ?_⟩
    dsimp only [checkCodeProofBool]
    rw [Bool.and_eq_true, checkProofNat_closed_iff]
    have hax_eq : summaryAxCodes (checkProofNat k) = axCodes := by simp [hk]
    rw [hax_eq]
    exact ⟨hk, hfuel⟩

private def checkFamilyProofBool (B : ℕ → ArithSentence → Bool) (km : ℕ × ℕ) (p : ℕ) : Bool :=
  let s := checkProofNat p
  isClosedSummaryFor (normFormulaCode 0 km.2) s &&
    (summaryAxCodes s).all (fun c ↦ B km.1 (ofNatFormula 0 c))

private lemma primrec_checkFamilyProofBool {B : ℕ → ArithSentence → Bool} (hB : Primrec₂ B) :
    Primrec (Function.uncurry (checkFamilyProofBool B)) := by
  let P := (ℕ × ℕ) × ℕ
  have hs : Primrec (fun q : P ↦ checkProofNat q.2) :=
    primrec_checkProofNat.comp Primrec.snd
  have hnorm : Primrec (fun q : P ↦ normFormulaCode 0 q.1.2) :=
    primrec₂_normFormulaCode.comp (Primrec.const 0) (Primrec.snd.comp Primrec.fst)
  have haxs : Primrec (fun q : P ↦ summaryAxCodes (checkProofNat q.2)) :=
    primrec_summaryAxCodes.comp hs
  have hall : Primrec (fun q : P ↦
      (summaryAxCodes (checkProofNat q.2)).all (fun c ↦ B q.1.1 (ofNatFormula 0 c))) :=
    Primrec.list_all haxs
      (hB.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        ((primrec_ofNatFormula 0).comp Primrec.snd)).to₂
  exact Primrec.and.comp (primrec₂_isClosedSummaryFor.comp hnorm hs) hall

/-- Uniform recursive enumerability of provability across any primitive recursively decidable
family `B : ℕ → ArithSentence → Bool` of theories `{χ | B k χ = true}`. -/
theorem rePred_provable_boolFamily {B : ℕ → ArithSentence → Bool} (hB : Primrec₂ B) :
    REPred (Function.uncurry fun k m : ℕ ↦
      Provable {χ | B k χ = true} (ofNatFormula 0 m)) := by
  have hcp : ComputablePred (Function.uncurry fun (km : ℕ × ℕ) (p : ℕ) ↦
      checkFamilyProofBool B km p = true) :=
    (Primrec.eq.comp (primrec_checkFamilyProofBool hB) (Primrec.const true)).computablePred
  have hre : REPred (fun km : ℕ × ℕ ↦ ∃ p : ℕ, checkFamilyProofBool B km p = true) :=
    ComputablePred.rePred_exists hcp
  refine hre.of_eq fun ⟨k, m⟩ ↦ ?_
  dsimp only [Function.uncurry]
  rw [provable_iff_exists_checkProofNat]
  constructor
  · rintro ⟨p, htrue⟩
    dsimp only [checkFamilyProofBool] at htrue
    rw [Bool.and_eq_true, checkProofNat_closed_iff, List.all_eq_true] at htrue
    exact ⟨p, summaryAxCodes (checkProofNat p), htrue.1, htrue.2⟩
  · rintro ⟨p, axCodes, hp, hall⟩
    refine ⟨p, ?_⟩
    dsimp only [checkFamilyProofBool]
    rw [Bool.and_eq_true, checkProofNat_closed_iff, List.all_eq_true]
    have hax_eq : summaryAxCodes (checkProofNat p) = axCodes := by simp [hp]
    rw [hax_eq]
    exact ⟨hp, hall⟩

end PaperLib.Logic.Arithmetic
