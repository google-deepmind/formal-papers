module

public import PaperLib.Computability.Complexity.CookLevin.Equisatisfiability

/-!
# Prefix-Constrained Equisatisfiability for Cook–Levin Spacetime Tableaux

Extends `Computability.TableauParams.tableauInstance_isSatisfiable_iff` with prefix-constrained
witness specialization (`Computability.TableauParams.withPrefix` and
`Computability.TableauParams.tableauInstance_satisfies_with_prefix_iff`), showing that fixing the
initial `pref.length` witness-cell bit-vectors on stack `k₀` at `t = 0` to `pref : List Bool`
(`pref.length ≤ P.Q`) in `P.tableauInstance` is equivalent to satisfiability of
`(P.withPrefix pref hpref).tableauInstance`, and hence to the existence of a witness suffix
`suf : List Bool` (`pref.length + suf.length ≤ P.Q`) driving `P.M.prog` from
`P.inSyms ++ (pref ++ suf).map P.inR` to an accepting configuration in `P.T` micro-steps.

## Main declarations

- `Computability.TableauParams.withPrefix`: shifts a witness prefix `pref : List Bool`
  (`pref.length ≤ P.Q`) into `inSyms` while preserving `numBaseVars`, `T`, and `S`.
- `Computability.TableauParams.tableauInstance_satisfies_with_prefix_iff`: prefix-constrained
  equisatisfiability fixing witness prefix cells `0, ..., pref.length - 1` on stack `k₀`.

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing

private lemma testBit_decodeNatBits {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    Nat.testBit (decodeNatBits f) i.val = f i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    rw [decodeNatBits_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
      cases f 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [Fin.val_succ]
      rw [Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ)) / 2 =
          decodeNatBits (f ∘ Fin.succ) := by
        rcases Bool.eq_false_or_eq_true (f 0) with hf | hf <;> rw [hf] <;> dsimp <;> omega
      rw [hdiv]
      exact ih (f ∘ Fin.succ) j

private lemma decodeOptFinBits_eq_some_iff (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool)
    (x : Fin N) :
    decodeOptFinBits N f = some x ↔ ∀ i, f i = encodeOptFinBits N (some x) i := by
  constructor
  · intro h
    rw [decodeOptFinBits_def] at h
    rcases hk : decodeNatBits f with _ | k
    · rw [hk] at h; cases h
    · rw [hk] at h
      change (if hk : k < N then some ⟨k, hk⟩ else none) = some x at h
      split_ifs at h with hlt
      · cases h
        intro i
        rw [encodeOptFinBits_def]
        dsimp only
        rw [← hk]
        exact (testBit_decodeNatBits f i).symm
  · intro h
    have hfun : f = encodeOptFinBits N (some x) := funext h
    rw [hfun, decodeOptFinBits_encodeOptFinBits]

private lemma instGadgetList_satisfies_base_iff {N₀ : ℕ} (B : ℕ)
    (gs : List (GSpec N₀)) (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B)
    (base : Fin N₀ → Bool) :
    (∃ τ : Fin (instGadgetList B gs hB).numVars → Bool,
      (∀ c ∈ (instGadgetList B gs hB).clauses, c.Satisfies τ) ∧
      ∀ u : Fin N₀, τ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = base u) ↔
    ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  change (∃ τ : Fin (N₀ + gs.length * B) → Bool,
    (∀ c ∈ (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
      (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten, c.Satisfies τ) ∧
    ∀ u : Fin N₀, τ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = base u) ↔ _
  constructor
  · rintro ⟨τ, hτ, hbase⟩ g hg
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    have hev : (fun i ↦ τ ⟨((gs[s]).2.2 i).val,
        lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)⟩) = base ∘ (gs[s]).2.2 :=
      funext fun i ↦ hbase ((gs[s]).2.2 i)
    rw [← hev]
    refine ((compileBoolRel_spec (gs[s]).2.1).2 _).mpr ⟨fun a ↦
      if ha : N₀ + s * B + a < N₀ + gs.length * B then τ ⟨N₀ + s * B + a, ha⟩
      else false, fun c hc ↦ ?_⟩
    have hk := slot_aux_bound (N₀ := N₀) (hB gs[s] (List.getElem_mem hs)) hs
    have hw : ∀ i : Fin (gs[s]).1, ((gs[s]).2.2 i).val < N₀ + gs.length * B := fun i ↦
      lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)
    have hinst := hτ _ (List.mem_flatten.mpr
      ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, List.mem_pmap.mpr ⟨c, hc, rfl⟩⟩)
    have hlit : ∀ (l : GadgetLit (gs[s]).1) (hl : litAuxLt (compileBoolRel (gs[s]).2.1).2 l),
        τ (instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).val) hw (N₀ + s * B)
          (compileBoolRel (gs[s]).2.1).2 hk l hl).1 =
          (instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).val) hw (N₀ + s * B)
            (compileBoolRel (gs[s]).2.1).2 hk l hl).2 →
        evalGadgetLit (fun i ↦ τ ⟨((gs[s]).2.2 i).val, hw i⟩)
          (fun a ↦ if ha : N₀ + s * B + a < N₀ + gs.length * B
            then τ ⟨N₀ + s * B + a, ha⟩ else false) l = true := by
      rintro ⟨i | a, p⟩ hl heq
      · change τ ⟨((gs[s]).2.2 i).val, hw i⟩ = p at heq
        simpa using heq
      · have haN : N₀ + s * B + a < N₀ + gs.length * B := by
          have : a < (compileBoolRel (gs[s]).2.1).2 := hl
          omega
        change τ ⟨N₀ + s * B + a, haN⟩ = p at heq
        simp [haN, heq]
    rw [evalGadgetClause_def]
    rcases ThreeSATClause.satisfies_iff.mp hinst with h1 | h2 | h3 <;>
      [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]
  · intro hbase
    classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((compileBoolRel_spec (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool :=
      if hs : s < gs.length then Classical.choose (chs s hs) else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.val < N₀ then base ⟨v.val, hv⟩ else slotAux ((v.val - N₀) / B) ((v.val - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_, fun u ↦ by simp [τ, u.isLt]⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget)
    subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (compileBoolRel_spec (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).val)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _))
      (N₀ + s * B) (compileBoolRel (gs[s]).2.1).2 (slot_aux_bound hB_s hs)
    have hlit : ∀ (l : GadgetLit (gs[s]).1) (hl : litAuxLt (compileBoolRel (gs[s]).2.1).2 l),
        evalGadgetLit (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · change τ ⟨((gs[s]).2.2 i).val,
            lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)⟩ = p
        dsimp only [τ]
        simp only [((gs[s]).2.2 i).isLt, ↓reduceDIte, Fin.eta]
        simpa using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        have haN : N₀ + s * B + a < N₀ + gs.length * B := by
          have ha_lt : a < (compileBoolRel (gs[s]).2.1).2 := hl
          have := slot_aux_bound (N₀ := N₀) hB_s hs; omega
        change τ ⟨N₀ + s * B + a, haN⟩ = p
        dsimp only [τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa using hev
    rw [ThreeSATClause.satisfies_iff]
    rw [evalGadgetClause_def] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

/-- Shifts a witness prefix `pref : List Bool` (`pref.length ≤ P.Q`) into the fixed `inSyms`
prefix of `P`, reducing the remaining witness budget to `P.Q - pref.length` while preserving
`M`, `T`, `S`, and `numBaseVars`. -/
def withPrefix (pref : List Bool) (hpref : pref.length ≤ P.Q) : TableauParams tm where
  M := P.M
  inR := P.inR
  inR_injective := P.inR_injective
  isAcceptSym := P.isAcceptSym
  inSyms := P.inSyms ++ pref.map P.inR
  Q := P.Q - pref.length
  T := P.T
  S := P.S
  hS := by have := P.hS; simp; omega

/-- Definitional unfolding of `TableauParams.withPrefix`. -/
lemma withPrefix_def (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    P.withPrefix pref hpref =
      { M := P.M
        inR := P.inR
        inR_injective := P.inR_injective
        isAcceptSym := P.isAcceptSym
        inSyms := P.inSyms ++ pref.map P.inR
        Q := P.Q - pref.length
        T := P.T
        S := P.S
        hS := by have := P.hS; simp; omega } := rfl

@[simp] lemma withPrefix_M (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).M = P.M := rfl

@[simp] lemma withPrefix_inR (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).inR = P.inR := rfl

@[simp] lemma withPrefix_isAcceptSym (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).isAcceptSym = P.isAcceptSym := rfl

@[simp] lemma withPrefix_inSyms (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).inSyms = P.inSyms ++ pref.map P.inR := rfl

@[simp] lemma withPrefix_Q (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).Q = P.Q - pref.length := rfl

@[simp] lemma withPrefix_T (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).T = P.T := rfl

@[simp] lemma withPrefix_S (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).S = P.S := rfl

@[simp] lemma withPrefix_numBaseVars (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).numBaseVars = P.numBaseVars := rfl

@[simp] lemma withPrefix_wiresCtrl (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).wiresCtrl = P.wiresCtrl := rfl

@[simp] lemma withPrefix_wiresCell (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).wiresCell = P.wiresCell := rfl

@[simp] lemma withPrefix_stepGadgets (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (P.withPrefix pref hpref).stepGadgets = P.stepGadgets := rfl

private lemma tableauGadgets_withPrefix_iff (pref : List Bool) (hpref : pref.length ≤ P.Q)
    (base : Fin P.numBaseVars → Bool) :
    ((∀ g ∈ P.tableauGadgets, g.2.1 (base ∘ g.2.2) = true) ∧
      ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
        base (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.inSyms.length + r.val) (by have := P.hS; omega) i) =
          encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i) ↔
    ∀ g ∈ (P.withPrefix pref hpref).tableauGadgets, g.2.1 (base ∘ g.2.2) = true := by
  let icg (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : GSpec P.numBaseVars :=
    let w := P.wiresCell 0 (Nat.zero_le _) k j hj
    if k = P.M.eK tm.k₀ then
      if hj_in : j < (P.inSyms ++ pref.map P.inR).length then
        ⟨microBSym P.M, microRelFixSym P.M (some ((P.inSyms ++ pref.map P.inR)[j]'hj_in)), w⟩
      else if j < (P.inSyms ++ pref.map P.inR).length + (P.Q - pref.length) then
        ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
      else
        ⟨microBSym P.M, microRelFixSym P.M none, w⟩
    else
      ⟨microBSym P.M, microRelFixSym P.M none, w⟩
  let wbg (r' : ℕ) (hr' : r' + 1 < P.Q - pref.length) : GSpec P.numBaseVars :=
    ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
      appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          ((P.inSyms ++ pref.map P.inR).length + r') (by have := P.hS; simp; omega))
        (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          ((P.inSyms ++ pref.map P.inR).length + (r' + 1)) (by have := P.hS; simp; omega))⟩
  let gs' : List (GSpec P.numBaseVars) :=
    [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦ icg k j.val j.isLt) ++
    ((List.finRange (P.Q - pref.length - 1)).pmap (fun r hr ↦ wbg r.val hr)
      fun r _ ↦ by have := r.isLt; omega) ++
    ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.val t.isLt) ++
    [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
      appendWires (P.wiresCtrl P.T le_rfl)
        (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩]
  change _ ↔ ∀ g ∈ gs', g.2.1 (base ∘ g.2.2) = true
  constructor
  · rintro ⟨hbase, hfix⟩ g hg
    dsimp only [gs'] at hg
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_pmap] at hg
    rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r', -, rfl⟩) | ⟨t, hgt⟩) | rfl
    · refine hbase _ ?_
      rw [tableauGadgets_def]
      simp
    · have hjP : j.val < P.S := j.isLt
      have hmemP : P.initCellGadget k j.val hjP ∈ P.tableauGadgets := by
        rw [tableauGadgets_def]
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨k, ⟨j.val, hjP⟩, rfl⟩)))
      have hgP := hbase _ hmemP
      dsimp only [icg]
      rw [initCellGadget_def] at hgP
      dsimp only at hgP
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [ite_eq_left rfl] at hgP ⊢
        by_cases hj0 : j.val < P.inSyms.length
        · have hj0' : j.val < (P.inSyms ++ pref.map P.inR).length := by simp; omega
          rw [dite_eq_left hj0] at hgP
          rw [dite_eq_left hj0']
          have helem : (P.inSyms ++ pref.map P.inR)[j.val]'hj0' = P.inSyms[j.val]'hj0 :=
            List.getElem_append_left hj0
          rwa [helem]
        · by_cases hj1 : j.val < (P.inSyms ++ pref.map P.inR).length
          · rw [dite_eq_left hj1]
            have hr_lt : j.val - P.inSyms.length < pref.length := by simp at hj1; omega
            let r : Fin pref.length := ⟨j.val - P.inSyms.length, hr_lt⟩
            have helem : (P.inSyms ++ pref.map P.inR)[j.val]'hj1 = P.inR (pref.get r) := by
              rw [List.getElem_append_right (by omega), List.getElem_map]
              rfl
            rw [helem]
            dsimp only
            rw [microRelFixSym_def, decide_eq_true_eq, decodeOptFinBits_eq_some_iff]
            intro i
            have hj_eq : P.inSyms.length + r.val = j.val := by dsimp [r]; omega
            simpa [Function.comp_apply, wiresCell_def, hj_eq] using hfix r i
          · rw [dite_eq_right hj0] at hgP
            rw [dite_eq_right hj1]
            by_cases hj2 : j.val < P.inSyms.length + P.Q
            · have hj2' : j.val < (P.inSyms ++ pref.map P.inR).length + (P.Q - pref.length) := by
                simp; omega
              rw [ite_eq_left hj2] at hgP
              rw [ite_eq_left hj2']
              exact hgP
            · have hj2' : ¬ (j.val < (P.inSyms ++ pref.map P.inR).length +
                (P.Q - pref.length)) := by
                simp; omega
              rw [ite_eq_right hj2] at hgP
              rw [ite_eq_right hj2']
              exact hgP
      · rw [ite_eq_right hk] at hgP ⊢; exact hgP
    · have hr' : r'.val + 1 < P.Q - pref.length := by have := r'.isLt; omega
      have hrP : pref.length + r'.val + 1 < P.Q := by have := r'.isLt; omega
      have hmemP : P.witnessBlankGadget (pref.length + r'.val) hrP ∈ P.tableauGadgets := by
        rw [tableauGadgets_def]
        simp only [List.mem_append, List.mem_pmap, List.mem_finRange]
        exact .inl (.inl (.inr ⟨⟨pref.length + r'.val, by omega⟩, trivial, rfl⟩))
      have hgP := hbase _ hmemP
      have hidx0 : (P.inSyms ++ pref.map P.inR).length + r'.val =
          P.inSyms.length + (pref.length + r'.val) := by simp; omega
      have hidx1 : (P.inSyms ++ pref.map P.inR).length + (r'.val + 1) =
          P.inSyms.length + (pref.length + r'.val + 1) := by simp; omega
      have hg_eq : wbg r'.val hr' = P.witnessBlankGadget (pref.length + r'.val) hrP := by
        dsimp only [wbg]
        rw [witnessBlankGadget_def]
        congr 2
        ext ⟨m, hm⟩
        rw [appendWires_val, appendWires_val]
        split_ifs <;> simp only [wiresCell_val, hidx0, hidx1]
      rwa [hg_eq]
    · refine hbase g ?_
      rw [tableauGadgets_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inl (.inr ⟨t, hgt⟩)
    · refine hbase _ ?_
      rw [tableauGadgets_def]
      simp
  · intro hbase'
    have hfix : ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
        base (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.inSyms.length + r.val) (by have := P.hS; omega) i) =
          encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i := by
      intro r
      have hjS : P.inSyms.length + r.val < P.S := by have := P.hS; omega
      have hmem' : icg (P.M.eK tm.k₀) (P.inSyms.length + r.val) hjS ∈ gs' := by
        dsimp only [gs']
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨P.M.eK tm.k₀, ⟨P.inSyms.length + r.val, hjS⟩, rfl⟩)))
      have hg' := hbase' _ hmem'
      have hj1 : P.inSyms.length + r.val < (P.inSyms ++ pref.map P.inR).length := by simp
      dsimp only [icg] at hg'
      rw [ite_eq_left rfl, dite_eq_left hj1] at hg'
      have helem : (P.inSyms ++ pref.map P.inR)[P.inSyms.length + r.val]'hj1 =
          P.inR (pref.get r) := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp [List.get_eq_getElem]
      rw [helem] at hg'
      dsimp only at hg'
      rw [microRelFixSym_def, decide_eq_true_eq, decodeOptFinBits_eq_some_iff] at hg'
      exact hg'
    refine ⟨fun g hg ↦ ?_, hfix⟩
    rw [tableauGadgets_def] at hg
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_pmap] at hg
    rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, -, rfl⟩) | ⟨t, hgt⟩) | rfl
    · refine hbase' _ ?_
      dsimp only [gs']
      simp
    · have hjS' : j.val < P.S := j.isLt
      have hmem' : icg k j.val hjS' ∈ gs' := by
        dsimp only [gs']
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨k, ⟨j.val, hjS'⟩, rfl⟩)))
      have hg' := hbase' _ hmem'
      dsimp only [icg] at hg'
      rw [initCellGadget_def]
      dsimp only
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [ite_eq_left rfl] at hg' ⊢
        by_cases hj0 : j.val < P.inSyms.length
        · have hj0' : j.val < (P.inSyms ++ pref.map P.inR).length := by simp; omega
          rw [dite_eq_left hj0'] at hg'
          rw [dite_eq_left hj0]
          have helem : (P.inSyms ++ pref.map P.inR)[j.val]'hj0' = P.inSyms[j.val]'hj0 :=
            List.getElem_append_left hj0
          rwa [helem] at hg'
        · rw [dite_eq_right hj0]
          by_cases hj1 : j.val < (P.inSyms ++ pref.map P.inR).length
          · have hj2 : j.val < P.inSyms.length + P.Q := by simp at hj1; omega
            rw [ite_eq_left hj2]
            let r0 : Fin pref.length := ⟨j.val - P.inSyms.length, by simp at hj1; omega⟩
            have hw_eq : base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) j.val j.isLt =
                encodeOptFinBits P.M.C (some (P.inR (pref.get r0))) := by
              funext i
              have hj_eq : P.inSyms.length + r0.val = j.val := by dsimp [r0]; omega
              simpa [Function.comp_apply, wiresCell_def, hj_eq] using hfix r0 i
            dsimp only
            rw [microRelWitnessCell_def, hw_eq, decodeOptFinBits_encodeOptFinBits]
            cases pref.get r0 <;> simp
          · rw [dite_eq_right hj1] at hg'
            by_cases hj2 : j.val < P.inSyms.length + P.Q
            · have hj2' : j.val < (P.inSyms ++ pref.map P.inR).length + (P.Q - pref.length) := by
                simp; omega
              rw [ite_eq_left hj2'] at hg'
              rw [ite_eq_left hj2]
              exact hg'
            · have hj2' : ¬ (j.val < (P.inSyms ++ pref.map P.inR).length +
                (P.Q - pref.length)) := by
                simp; omega
              rw [ite_eq_right hj2'] at hg'
              rw [ite_eq_right hj2]
              exact hg'
      · rw [ite_eq_right hk] at hg' ⊢; exact hg'
    · by_cases hr0 : r.val < pref.length
      · let r0 : Fin pref.length := ⟨r.val, hr0⟩
        rw [witnessBlankGadget_def]
        dsimp only
        rw [microRelWitnessBlank_def]
        have hleft : (fun i : Fin (microBSym P.M) ↦
            (base ∘ appendWires
              (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r.val)
                (by have := P.hS; omega))
              (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r.val + 1))
                (by have := P.hS; omega)))
              ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
            encodeOptFinBits P.M.C (some (P.inR (pref.get r0))) := by
          funext i
          rw [comp_appendWires_left]
          exact hfix r0 i
        dsimp only
        rw [hleft, decodeOptFinBits_encodeOptFinBits]
      · have hr_lt : r.val + 1 < P.Q := by have := r.isLt; omega
        have hr' : (r.val - pref.length) + 1 < P.Q - pref.length := by have := r.isLt; omega
        have hmem' : wbg (r.val - pref.length) hr' ∈ gs' := by
          dsimp only [gs']
          simp only [List.mem_append, List.mem_pmap, List.mem_finRange]
          exact .inl (.inl (.inr ⟨⟨r.val - pref.length, by omega⟩, trivial, rfl⟩))
        have hg' := hbase' _ hmem'
        have hidx0 : (P.inSyms ++ pref.map P.inR).length + (r.val - pref.length) =
            P.inSyms.length + r.val := by simp; omega
        have hidx1 : (P.inSyms ++ pref.map P.inR).length + (r.val - pref.length + 1) =
            P.inSyms.length + (r.val + 1) := by simp; omega
        have hg_eq : P.witnessBlankGadget r.val hr_lt = wbg (r.val - pref.length) hr' := by
          dsimp only [wbg]
          rw [witnessBlankGadget_def]
          congr 2
          ext ⟨m, hm⟩
          rw [appendWires_val, appendWires_val]
          split_ifs <;> simp only [wiresCell_val, hidx0, hidx1]
        rwa [hg_eq]
    · refine hbase' g ?_
      dsimp only [gs']
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inl (.inr ⟨t, hgt⟩)
    · refine hbase' _ ?_
      dsimp only [gs']
      simp

/-- Prefix-constrained equisatisfiability of the Cook–Levin tableau: fixing the first
`pref.length` witness cells on stack `k₀` at `t = 0` to `pref` corresponds to
extending `pref` with a suffix `suf` (`pref.length + suf.length ≤ P.Q`) such that `P.M.prog`
accepts `(pref ++ suf)` in `P.T` micro-steps. -/
theorem tableauInstance_satisfies_with_prefix_iff
    (pref : List Bool) (hpref : pref.length ≤ P.Q) :
    (∃ τ : Fin P.tableauInstance.numVars → Bool,
      (∀ c ∈ P.tableauInstance.clauses, c.Satisfies τ) ∧
      ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
        τ ⟨(P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r.val)
              (by have := P.hS; omega) i).val,
            lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
              (P.inSyms.length + r.val) (by have := P.hS; omega) i).isLt
              (by rw [tableauInstance_def]; exact Nat.le_add_right _ _)⟩ =
          encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i) ↔
    ∃ suf : List Bool, pref.length + suf.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ (pref ++ suf).map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true := by
  have hlhs :
      (∃ τ : Fin P.tableauInstance.numVars → Bool,
        (∀ c ∈ P.tableauInstance.clauses, c.Satisfies τ) ∧
        ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
          τ ⟨(P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r.val)
                (by have := P.hS; omega) i).val,
              lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
                (P.inSyms.length + r.val) (by have := P.hS; omega) i).isLt
                (by rw [tableauInstance_def]; exact Nat.le_add_right _ _)⟩ =
            encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i) ↔
      ∃ base : Fin P.numBaseVars → Bool,
        (∀ g ∈ P.tableauGadgets, g.2.1 (base ∘ g.2.2) = true) ∧
        ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
          base (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
            (P.inSyms.length + r.val) (by have := P.hS; omega) i) =
            encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i := by
    constructor
    · rintro ⟨τ, hτ, hfix⟩
      let base : Fin P.numBaseVars → Bool := fun u ↦
        τ ⟨u.val, lt_of_lt_of_le u.isLt (by rw [tableauInstance_def]; exact Nat.le_add_right _ _)⟩
      refine ⟨base, (instGadgetList_satisfies_base_iff
        (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le base).mp
        ⟨τ, hτ, fun _ ↦ rfl⟩, fun r i ↦ hfix r i⟩
    · rintro ⟨base, hbase, hfix⟩
      obtain ⟨τ, hτ, hτ_base⟩ := (instGadgetList_satisfies_base_iff
        (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le base).mpr
        hbase
      exact ⟨τ, hτ, fun r i ↦ (hτ_base _).trans (hfix r i)⟩
  rw [hlhs]
  have hmid :
      (∃ base : Fin P.numBaseVars → Bool,
        (∀ g ∈ P.tableauGadgets, g.2.1 (base ∘ g.2.2) = true) ∧
        ∀ (r : Fin pref.length) (i : Fin (microBSym P.M)),
          base (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
            (P.inSyms.length + r.val) (by have := P.hS; omega) i) =
            encodeOptFinBits P.M.C (some (P.inR (pref.get r))) i) ↔
      (P.withPrefix pref hpref).tableauInstance.IsSatisfiable := by
    rw [tableauInstance_def, instGadgetList_isSatisfiable_iff]
    exact exists_congr fun base ↦ P.tableauGadgets_withPrefix_iff pref hpref base
  rw [hmid, (P.withPrefix pref hpref).tableauInstance_isSatisfiable_iff]
  refine exists_congr fun suf ↦ and_congr (by simp; omega) ?_
  have happ : P.inSyms ++ (pref ++ suf).map P.inR =
      P.inSyms ++ pref.map P.inR ++ suf.map P.inR := by
    simp [List.map_append, List.append_assoc]
  dsimp only [withPrefix_M, withPrefix_inSyms, withPrefix_inR, withPrefix_T, withPrefix_isAcceptSym]
  rw [happ]
  rfl

end TableauParams

end Computability
