module

public import PaperLib.ModelTheory.AutomaticStructure.ProjTable
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Term and Formula Transition-Table Compiler

This module constructs primitive-recursive transition tables (`FinDFA.TableTuple`) directly from
Gödel codes of first-order terms (`FirstOrder.Language.encodeTerm`) and bounded formulas
(`FirstOrder.Language.encodeBoundedFormula`) over finite alphabets `Fin a`:

1. **Table association-list lookup and iterated intersection/join-projection tables**
   (`FinDFA.lookupTable`, `FinDFA.prodInterListTable`, `FinDFA.applyJoinProjTable`):
   primitive-recursive association lookup by `(arity, symbolCode)`, folded conjunction tables,
   and coordinate-reindexed join-plus-prefix-projection tables over a domain table `DT`, together
   with `FinDFA.IsTableCode` preservation, `FinDFA.evalTable` characterization, and `Primrec`
   witnesses.
2. **Term transition-table compiler** (`FirstOrder.Language.termTable`): course-of-values
   primitive-recursive compilation of Gödel-coded terms `(k, c)` into `(a + 1) ^ (k + 1)`-letter
   tables, with `varCode`/`funcCode` rewrite equations (`termTable_varCode`, `termTable_funcCode`),
   `FinDFA.IsTableCode` invariance (`isTableCode_termTable`), and `Primrec` witness
   (`primrec_termTable`).
3. **Bounded-formula transition-table compiler** (`FirstOrder.Language.formulaTable`):
   course-of-values primitive-recursive compilation of Gödel-coded bounded formulas `(k, c)` into
   `(a + 1) ^ k`-letter tables, with case equations for `falsumCode`, `equalCode`, `relCode`,
   `impCode`, and `allCode`, `FinDFA.IsTableCode` invariance (`isTableCode_formulaTable`), and
   `Primrec` witness (`primrec_formulaTable`).

## Main declarations

* `FinDFA.lookupTable`, `FinDFA.lookupTable_eq_of_mem_of_unique`, `FinDFA.primrec_lookupTable`:
  primitive-recursive association-list lookup for symbol transition tables.
* `FinDFA.prodInterListTable`, `FinDFA.isTableCode_prodInterListTable`,
  `FinDFA.evalTable_prodInterListTable`, `FinDFA.primrec_prodInterListTable`:
  iterated `FinDFA.prodInterTbl` fold from a base table `D₀`.
* `FinDFA.applyJoinProjTable`, `FinDFA.isTableCode_applyJoinProjTable`,
  `FinDFA.primrec_applyJoinProjTable`: joined symbol and argument-graph tables followed by
  existential projection of the `m` intermediate coordinates.
* `FirstOrder.Language.termTable`, `FirstOrder.Language.termTable_varCode`,
  `FirstOrder.Language.termTable_funcCode`, `FirstOrder.Language.isTableCode_termTable`,
  `FirstOrder.Language.primrec_termTable`: effective term-graph table compiler.
* `FirstOrder.Language.formulaTable`, `FirstOrder.Language.formulaTable_falsumCode`,
  `FirstOrder.Language.formulaTable_equalCode`, `FirstOrder.Language.formulaTable_relCode`,
  `FirstOrder.Language.formulaTable_impCode`, `FirstOrder.Language.formulaTable_allCode`,
  `FirstOrder.Language.isTableCode_formulaTable`, `FirstOrder.Language.primrec_formulaTable`:
  effective bounded-formula satisfaction table compiler.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FinDFA

section TableOperations

/-- Looks up an entry by `(arity, symbolCode)` key in an association list of transition tables,
returning `fallback` if the key does not appear. -/
@[expose]
def lookupTable (tbls : List ((ℕ × ℕ) × TableTuple)) (key : ℕ × ℕ)
    (fallback : TableTuple) : TableTuple :=
  tbls.foldr (fun p acc ↦ if p.1 = key then p.2 else acc) fallback

/-- Definitional unfolding of `FinDFA.lookupTable`. -/
theorem lookupTable_def (tbls : List ((ℕ × ℕ) × TableTuple)) (key : ℕ × ℕ)
    (fallback : TableTuple) :
    lookupTable tbls key fallback =
      tbls.foldr (fun p acc ↦ if p.1 = key then p.2 else acc) fallback := rfl

/-- If `key` appears in `tbls` and every matching entry equals `T`, then `lookupTable` returns
`T`. -/
theorem lookupTable_eq_of_mem_of_unique (tbls : List ((ℕ × ℕ) × TableTuple))
    (key : ℕ × ℕ) (fallback T : TableTuple)
    (hex : ∃ p ∈ tbls, p.1 = key)
    (huniq : ∀ p ∈ tbls, p.1 = key → p.2 = T) :
    lookupTable tbls key fallback = T := by
  induction tbls with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
    dsimp only [lookupTable, List.foldr_cons]
    split_ifs with hk
    · exact huniq hd List.mem_cons_self hk
    · have hex' : ∃ p ∈ tl, p.1 = key := by
        rcases hex with ⟨p, hp, hpk⟩
        rcases List.mem_cons.mp hp with rfl | hptl
        · exact absurd hpk hk
        · exact ⟨p, hptl, hpk⟩
      exact ih hex' fun p hp hpk ↦ huniq p (List.mem_cons_of_mem hd hp) hpk

private lemma isTableCode_lookupTable {tbls : List ((ℕ × ℕ) × TableTuple)} {P : ℕ → ℕ}
    (htbls : ∀ p ∈ tbls, IsTableCode (P p.1.1) p.2) (n sym : ℕ) {fb : TableTuple}
    (hfb : IsTableCode (P n) fb) :
    IsTableCode (P n) (lookupTable tbls (n, sym) fb) := by
  induction tbls with
  | nil => exact hfb
  | cons hd tl ih =>
    dsimp only [lookupTable, List.foldr_cons]
    split_ifs with hhd
    · have hfst : hd.1.1 = n := congrArg Prod.fst hhd
      exact hfst ▸ htbls hd List.mem_cons_self
    · exact ih fun q hq ↦ htbls q (List.mem_cons_of_mem hd hq)

private lemma primrec_lookupTable_of {α : Type*} [Primcodable α]
    (tbls : List ((ℕ × ℕ) × TableTuple))
    {key : α → ℕ × ℕ} (hkey : Primrec key)
    {fb : α → TableTuple} (hfb : Primrec fb) :
    Primrec fun x : α ↦ lookupTable tbls (key x) (fb x) :=
  Primrec.list_foldr (Primrec.const tbls) hfb
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (hkey.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- For any fixed table list `tbls`, `FinDFA.lookupTable tbls` is primitive recursive in the
key-fallback pair `(key, fallback)`. -/
theorem primrec_lookupTable (tbls : List ((ℕ × ℕ) × TableTuple)) :
    Primrec fun p : (ℕ × ℕ) × TableTuple ↦ lookupTable tbls p.1 p.2 :=
  primrec_lookupTable_of tbls Primrec.fst Primrec.snd

/-- Iterated synchronous product-intersection table starting from a base table `D₀`. -/
@[expose]
def prodInterListTable (symCard : ℕ) (D₀ : TableTuple) (As : List TableTuple) : TableTuple :=
  As.foldr (fun A acc ↦ prodInterTbl A acc symCard) D₀

/-- Definitional unfolding of `FinDFA.prodInterListTable`. -/
theorem prodInterListTable_def (symCard : ℕ) (D₀ : TableTuple) (As : List TableTuple) :
    prodInterListTable symCard D₀ As = As.foldr (fun A acc ↦ prodInterTbl A acc symCard) D₀ :=
  rfl

/-- `FinDFA.prodInterListTable` preserves `FinDFA.IsTableCode symCard`. -/
theorem isTableCode_prodInterListTable {symCard : ℕ} {D₀ : TableTuple}
    {As : List TableTuple} (hD₀ : IsTableCode symCard D₀)
    (hAs : ∀ A ∈ As, IsTableCode symCard A) :
    IsTableCode symCard (prodInterListTable symCard D₀ As) := by
  induction As with
  | nil => exact hD₀
  | cons A As ih =>
    exact isTableCode_prodInterTbl (hAs A List.mem_cons_self)
      (ih fun B hB ↦ hAs B (List.mem_cons_of_mem A hB))

/-- Evaluating `FinDFA.prodInterListTable symCard D₀ As` on a valid symbol list `w` holds iff
both `D₀` and every `A ∈ As` accept `w`. -/
theorem evalTable_prodInterListTable {symCard : ℕ} {D₀ : TableTuple}
    {As : List TableTuple} (hD₀ : IsTableCode symCard D₀)
    (hAs : ∀ A ∈ As, IsTableCode symCard A) {w : List ℕ} (hw : ∀ c ∈ w, c < symCard) :
    evalTable (prodInterListTable symCard D₀ As) w = true ↔
      evalTable D₀ w = true ∧ ∀ A ∈ As, evalTable A w = true := by
  induction As with
  | nil => simp [prodInterListTable]
  | cons A As ih =>
    have hRest : IsTableCode symCard (prodInterListTable symCard D₀ As) :=
      isTableCode_prodInterListTable hD₀ fun B hB ↦ hAs B (List.mem_cons_of_mem A hB)
    change evalTable (prodInterTbl A (prodInterListTable symCard D₀ As) symCard) w = true ↔ _
    rw [evalTable_prodInterTbl_of_isTableCode (hAs A List.mem_cons_self) hRest hw,
      Bool.and_eq_true, ih fun B hB ↦ hAs B (List.mem_cons_of_mem A hB)]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private lemma primrec_prodInterListTable_of {α : Type*} [Primcodable α]
    {symCard : α → ℕ} (hsym : Primrec symCard)
    {D₀ : α → TableTuple} (hD₀ : Primrec D₀)
    {As : α → List TableTuple} (hAs : Primrec As) :
    Primrec fun x : α ↦ prodInterListTable (symCard x) (D₀ x) (As x) :=
  Primrec.list_foldr hAs hD₀
    (primrec_prodInterTbl.comp
      ((Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
        (hsym.comp Primrec.fst))).to₂

/-- `FinDFA.prodInterListTable` is primitive recursive. -/
theorem primrec_prodInterListTable :
    Primrec fun p : (ℕ × TableTuple) × List TableTuple ↦
      prodInterListTable p.1.1 p.1.2 p.2 :=
  primrec_prodInterListTable_of (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd

/-- Pulls back a symbol table `symTbl` along coordinate map `gSym` and each argument-graph table in
`subTbls` along `[0, ..., k - 1, targetBase + j]` into arity `targetBase + m`, intersects with the
domain validator over `DT`, and existentially projects the trailing `m` coordinates. -/
@[expose]
def applyJoinProjTable (DT : TableTuple) (a k targetBase m : ℕ)
    (gSym : List ℕ) (symTbl : TableTuple) (subTbls : List TableTuple) : TableTuple :=
  let n := targetBase + m
  let dfSym := pullbackTable DT a n gSym symTbl
  let dfArgs := (List.range m).map fun j ↦
    pullbackTable DT a n (List.range k ++ [targetBase + j])
      ((subTbls[j]?).getD (emptyLangTable ((a + 1) ^ (k + 1))))
  let joinTbl := prodInterListTable ((a + 1) ^ n) (validDomainTable DT a n) (dfSym :: dfArgs)
  projPrefixTable DT a targetBase m joinTbl

/-- Definitional unfolding of `FinDFA.applyJoinProjTable`. -/
theorem applyJoinProjTable_def (DT : TableTuple) (a k targetBase m : ℕ)
    (gSym : List ℕ) (symTbl : TableTuple) (subTbls : List TableTuple) :
    applyJoinProjTable DT a k targetBase m gSym symTbl subTbls =
      projPrefixTable DT a targetBase m
        (prodInterListTable ((a + 1) ^ (targetBase + m))
          (validDomainTable DT a (targetBase + m))
          (pullbackTable DT a (targetBase + m) gSym symTbl ::
            ((List.range m).map fun j ↦
              pullbackTable DT a (targetBase + m) (List.range k ++ [targetBase + j])
                ((subTbls[j]?).getD (emptyLangTable ((a + 1) ^ (k + 1))))))) := rfl

/-- `FinDFA.applyJoinProjTable` produces a valid `(a + 1) ^ targetBase`-letter table code. -/
theorem isTableCode_applyJoinProjTable {DT symTbl : TableTuple}
    {a k targetBase m : ℕ} {gSym : List ℕ} {subTbls : List TableTuple}
    (hDT : IsTableCode a DT)
    (hsym : IsTableCode ((a + 1) ^ gSym.length) symTbl)
    (hsub : ∀ T ∈ subTbls, IsTableCode ((a + 1) ^ (k + 1)) T) :
    IsTableCode ((a + 1) ^ targetBase)
      (applyJoinProjTable DT a k targetBase m gSym symTbl subTbls) := by
  let n := targetBase + m
  have hdom := isTableCode_validDomainTable a n hDT
  have hdfSym : IsTableCode ((a + 1) ^ n) (pullbackTable DT a n gSym symTbl) :=
    isTableCode_pullbackTable hDT hsym
  have hdfArgs : ∀ A ∈ ((List.range m).map fun j ↦
      pullbackTable DT a n (List.range k ++ [targetBase + j])
        ((subTbls[j]?).getD (emptyLangTable ((a + 1) ^ (k + 1))))),
      IsTableCode ((a + 1) ^ n) A := by
    intro A hA
    rw [List.mem_map] at hA
    obtain ⟨j, _, rfl⟩ := hA
    refine isTableCode_pullbackTable hDT ?_
    have hlen : (List.range k ++ [targetBase + j]).length = k + 1 := by simp
    rw [hlen]
    cases hj : subTbls[j]? with
    | none => exact isTableCode_emptyLangTable _
    | some T => exact hsub T (List.mem_of_getElem? hj)
  have hjoin : IsTableCode ((a + 1) ^ n)
      (prodInterListTable ((a + 1) ^ n) (validDomainTable DT a n)
        (pullbackTable DT a n gSym symTbl :: _)) :=
    isTableCode_prodInterListTable hdom fun A hA ↦ by
      rcases List.mem_cons.mp hA with rfl | hmem
      · exact hdfSym
      · exact hdfArgs A hmem
  exact isTableCode_projPrefixTable hDT m hjoin

private lemma primrec_powSucc_of {α : Type*} [Primcodable α] (a : ℕ)
    {e : α → ℕ} (he : Primrec e) : Primrec fun x : α ↦ (a + 1) ^ e x :=
  Primrec.nat_pow.comp (Primrec.const (a + 1)) he

private lemma primrec_applyJoinProjTable_of {α : Type*} [Primcodable α]
    (DT : TableTuple) (a : ℕ)
    {k targetBase m : α → ℕ} {gSym : α → List ℕ}
    {symTbl : α → TableTuple} {subTbls : α → List TableTuple}
    (hk : Primrec k) (hbase : Primrec targetBase) (hm : Primrec m)
    (hgSym : Primrec gSym) (hsymTbl : Primrec symTbl) (hsubTbls : Primrec subTbls) :
    Primrec fun x : α ↦
      applyJoinProjTable DT a (k x) (targetBase x) (m x) (gSym x) (symTbl x) (subTbls x) := by
  have hn := Primrec.nat_add.comp hbase hm
  have hsymN := primrec_powSucc_of a hn
  have hsymK1 := primrec_powSucc_of a (Primrec.succ.comp hk)
  have hdfSym : Primrec fun x : α ↦ pullbackTable DT a (targetBase x + m x) (gSym x) (symTbl x) :=
    primrec_pullbackTable.comp (((Primrec.const (DT, a)).pair (hn.pair hgSym)).pair hsymTbl)
  have hsubGet : Primrec fun p : α × ℕ ↦
      ((subTbls p.1)[p.2]?).getD (emptyLangTable ((a + 1) ^ (k p.1 + 1))) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (hsubTbls.comp Primrec.fst) Primrec.snd)
      (primrec_emptyLangTable.comp (hsymK1.comp Primrec.fst))
  have hgArg : Primrec fun p : α × ℕ ↦ List.range (k p.1) ++ [targetBase p.1 + p.2] :=
    Primrec.list_append.comp (Primrec.list_range.comp (hk.comp Primrec.fst))
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp (hbase.comp Primrec.fst) Primrec.snd)
        (Primrec.const ([] : List ℕ)))
  have hdfArg : Primrec₂ fun (x : α) (j : ℕ) ↦
      pullbackTable DT a (targetBase x + m x) (List.range (k x) ++ [targetBase x + j])
        (((subTbls x)[j]?).getD (emptyLangTable ((a + 1) ^ (k x + 1)))) :=
    (primrec_pullbackTable.comp
      (((Primrec.const (DT, a)).pair ((hn.comp Primrec.fst).pair hgArg)).pair hsubGet)).to₂
  have hdfArgs := Primrec.list_map (Primrec.list_range.comp hm) hdfArg
  have hvd : Primrec fun x : α ↦ validDomainTable DT a (targetBase x + m x) :=
    primrec_validDomainTable.comp ((Primrec.const (DT, a)).pair hn)
  have hjoin := primrec_prodInterListTable_of hsymN hvd (Primrec.list_cons.comp hdfSym hdfArgs)
  exact primrec_projPrefixTable.comp
    ((((Primrec.const (DT, a)).pair (hbase.pair hm))).pair hjoin)

/-- For fixed `DT` and `a`, `FinDFA.applyJoinProjTable DT a` is primitive recursive in the
remaining parameters. -/
theorem primrec_applyJoinProjTable (DT : TableTuple) (a : ℕ) :
    Primrec fun p : ((ℕ × ℕ × ℕ) × (List ℕ × TableTuple)) × List TableTuple ↦
      applyJoinProjTable DT a p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2 :=
  primrec_applyJoinProjTable_of DT a
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    Primrec.snd

end TableOperations

end FinDFA

namespace FirstOrder.Language

open FirstOrder

section TermCompiler

private def termSubCalls (kc : ℕ × ℕ) : List (ℕ × ℕ) :=
  if kc.2.unpair.1 = 1 then
    (Denumerable.ofNat (List ℕ) kc.2.unpair.2.unpair.2.unpair.2).map (kc.1, ·)
  else []

private def termStep (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) (kc : ℕ × ℕ)
    (subs : List FinDFA.TableTuple) : FinDFA.TableTuple :=
  let k := kc.1; let tag := kc.2.unpair.1; let body := kc.2.unpair.2
  if tag = 0 then FinDFA.pullbackTable DT a (k + 1) [body / 2, k] ET
  else if tag = 1 then
    let n := body.unpair.1; let sym := body.unpair.2.unpair.1
    let symTbl := FinDFA.lookupTable FT (n, sym) (FinDFA.emptyLangTable ((a + 1) ^ (n + 1)))
    let gSym := (List.range n).map (k + 1 + ·) ++ [k]
    FinDFA.applyJoinProjTable DT a k (k + 1) n gSym symTbl subs
  else FinDFA.emptyLangTable ((a + 1) ^ (k + 1))

/-- Compiles a pair `(k, c)` (variable context arity `k` and Gödel term code `c`) into an
`(a + 1) ^ (k + 1)`-letter transition table for the synchronous term graph over `DT`, `ET`, and
function-table list `FT`. -/
def termTable (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) : ℕ × ℕ → FinDFA.TableTuple
  | (k, c) =>
    let tag := c.unpair.1; let body := c.unpair.2
    if h1 : tag = 1 then
      let n := body.unpair.1
      let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
      have htag : c.unpair.1 = 1 := h1
      have hce : c = funcCode n body.unpair.2.unpair.1 (Encodable.encode args) := by
        dsimp only [n, args, body]
        rw [Denumerable.encode_ofNat, funcCode_def, Nat.pair_unpair, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      let subs := args.attach.map fun ⟨x, hx⟩ ↦
        have hxlt : x < c := lt_of_lt_of_eq (lt_funcCode_of_mem hx) hce.symm
        termTable DT ET FT a (k, x)
      termStep DT ET FT a (k, c) subs
    else termStep DT ET FT a (k, c) []
termination_by kc => kc.2

private lemma termTable_eq_step (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) (kc : ℕ × ℕ) :
    termTable DT ET FT a kc =
      termStep DT ET FT a kc ((termSubCalls kc).map (termTable DT ET FT a)) := by
  rcases kc with ⟨k, c⟩
  conv_lhs => rw [termTable]
  dsimp only [termSubCalls]
  split_ifs with h1
  · congr 1
    simp only [List.map_map, Function.comp_def]
    induction Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2 with
    | nil => rfl
    | cons _ _ _ => simp [List.attach_cons]
  · rfl

/-- Evaluating `termTable` on a variable code `varCode v` pulls back `ET` to coordinates
`[v / 2, k]`. -/
@[simp]
theorem termTable_varCode (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k v : ℕ) :
    termTable DT ET FT a (k, varCode v) = FinDFA.pullbackTable DT a (k + 1) [v / 2, k] ET := by
  rw [termTable_eq_step]
  simp [varCode_def, termStep]

/-- Evaluating `termTable` on a function code `funcCode n sym (Encodable.encode args)` joins the
looked-up symbol table with the recursively compiled argument tables and projects the `n`
intermediate coordinates. -/
theorem termTable_funcCode (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k n sym : ℕ) (args : List ℕ) :
    termTable DT ET FT a (k, funcCode n sym (Encodable.encode args)) =
      FinDFA.applyJoinProjTable DT a k (k + 1) n ((List.range n).map (k + 1 + ·) ++ [k])
        (FinDFA.lookupTable FT (n, sym) (FinDFA.emptyLangTable ((a + 1) ^ (n + 1))))
        (args.map fun x ↦ termTable DT ET FT a (k, x)) := by
  rw [termTable_eq_step]
  simp only [funcCode_def, termSubCalls, termStep, Nat.unpair_pair, Nat.one_ne_zero, ↓reduceIte,
    Denumerable.ofNat_encode, List.map_map, Function.comp_def]

/-- `termTable` always returns a valid `FinDFA.IsTableCode ((a + 1) ^ (k + 1))`. -/
theorem isTableCode_termTable {DT ET : FinDFA.TableTuple}
    {FT : List ((ℕ × ℕ) × FinDFA.TableTuple)} {a : ℕ}
    (hDT : FinDFA.IsTableCode a DT) (hET : FinDFA.IsTableCode ((a + 1) ^ 2) ET)
    (hFT : ∀ p ∈ FT, FinDFA.IsTableCode ((a + 1) ^ (p.1.1 + 1)) p.2) :
    ∀ c k : ℕ, FinDFA.IsTableCode ((a + 1) ^ (k + 1)) (termTable DT ET FT a (k, c)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro k
    rw [termTable_eq_step]
    dsimp only [termStep]
    split_ifs with h0 h1
    · exact FinDFA.isTableCode_pullbackTable hDT (by simpa using hET)
    · let n := c.unpair.2.unpair.1
      let sym := c.unpair.2.unpair.2.unpair.1
      have hsym : FinDFA.IsTableCode ((a + 1) ^ (n + 1))
          (FinDFA.lookupTable FT (n, sym) (FinDFA.emptyLangTable ((a + 1) ^ (n + 1)))) :=
        FinDFA.isTableCode_lookupTable (P := fun m ↦ (a + 1) ^ (m + 1)) hFT n sym
          (FinDFA.isTableCode_emptyLangTable _)
      have hglen : ((List.range n).map (k + 1 + ·) ++ [k]).length = n + 1 := by simp
      refine FinDFA.isTableCode_applyJoinProjTable hDT (hglen.symm ▸ hsym) fun T hT ↦ ?_
      rw [List.mem_map] at hT
      obtain ⟨kc, hkc, rfl⟩ := hT
      dsimp only [termSubCalls] at hkc
      simp only [h1, ↓reduceIte, List.mem_map] at hkc
      obtain ⟨x, hx, rfl⟩ := hkc
      have hce : c = funcCode n sym (Encodable.encode
          (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)) := by
        simp only [Denumerable.encode_ofNat, funcCode_def, n, sym, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [h1])
      exact ih x (lt_of_lt_of_eq (lt_funcCode_of_mem hx) hce.symm) k
    · exact FinDFA.isTableCode_emptyLangTable _

/-- `FirstOrder.Language.termTable` is primitive recursive in `(k, c)`. -/
theorem primrec_termTable (DT ET : FinDFA.TableTuple)
    (FT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) :
    Primrec (termTable DT ET FT a) := by
  have hm : Primrec (fun kc : ℕ × ℕ ↦ kc.2) := Primrec.snd
  have hl : Primrec termSubCalls := by
    have htag := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    have hargs := (Primrec.ofNat (List ℕ)).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))))))))
    have hmk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1, p.2) :=
      Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.list_map hargs hmk.to₂) (Primrec.const ([] : List (ℕ × ℕ)))
  have hstep : Primrec₂ (fun kc subs ↦ some (termStep DT ET FT a kc subs)) := by
    let P := (ℕ × ℕ) × List FinDFA.TableTuple
    have hk : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
    have hc : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
    have htag : Primrec fun p : P ↦ p.1.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hc)
    have hbody : Primrec fun p : P ↦ p.1.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hc)
    have hn : Primrec fun p : P ↦ p.1.2.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hbody)
    have hsym : Primrec fun p : P ↦ p.1.2.unpair.2.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hbody)))
    have hvarList : Primrec fun p : P ↦ [p.1.2.unpair.2 / 2, p.1.1] :=
      Primrec.list_cons.comp (Primrec.nat_div.comp hbody (Primrec.const 2))
        (Primrec.list_cons.comp hk (Primrec.const ([] : List ℕ)))
    have hvarTbl : Primrec fun p : P ↦ FinDFA.pullbackTable DT a (p.1.1 + 1)
        [p.1.2.unpair.2 / 2, p.1.1] ET :=
      FinDFA.primrec_pullbackTable.comp
        (((Primrec.const (DT, a)).pair ((Primrec.succ.comp hk).pair hvarList)).pair
          (Primrec.const ET))
    have hsymTbl := FinDFA.primrec_lookupTable_of FT (hn.pair hsym)
      (FinDFA.primrec_emptyLangTable.comp
        (FinDFA.primrec_powSucc_of a (Primrec.succ.comp hn)))
    have hgSym : Primrec fun p : P ↦
        (List.range p.1.2.unpair.2.unpair.1).map (p.1.1 + 1 + ·) ++ [p.1.1] :=
      Primrec.list_append.comp
        (Primrec.list_map (Primrec.list_range.comp hn)
          (Primrec.nat_add.comp (Primrec.succ.comp (hk.comp Primrec.fst)) Primrec.snd).to₂)
        (Primrec.list_cons.comp hk (Primrec.const ([] : List ℕ)))
    have hfuncTbl := FinDFA.primrec_applyJoinProjTable_of DT a hk (Primrec.succ.comp hk) hn
      hgSym hsymTbl Primrec.snd
    have hfb := FinDFA.primrec_emptyLangTable.comp
      (FinDFA.primrec_powSucc_of a (Primrec.succ.comp hk))
    exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarTbl
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncTbl hfb))).to₂
  refine Primrec.nat_omega_rec' (termTable DT ET FT a) hm hl hstep ?_ ?_
  · rintro ⟨k, c⟩ ⟨k', x⟩ hx
    dsimp only [termSubCalls] at hx ⊢
    split_ifs at hx with h1
    · rw [List.mem_map] at hx
      obtain ⟨y, hy, hyEq⟩ := hx
      obtain rfl : y = x := congrArg Prod.snd hyEq
      have hce : c = funcCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
          (Encodable.encode
            (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)) := by
        calc
          c = Nat.pair c.unpair.1 c.unpair.2 := (Nat.pair_unpair c).symm
          _ = Nat.pair 1 c.unpair.2 := by rw [h1]
          _ = funcCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
              (Encodable.encode (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2)) := by
            rw [Denumerable.encode_ofNat, funcCode_def, Nat.pair_unpair, Nat.pair_unpair]
      exact lt_of_lt_of_eq (lt_funcCode_of_mem hy) hce.symm
    · cases hx
  · intro kc
    exact congrArg some (termTable_eq_step DT ET FT a kc).symm

end TermCompiler

section FormulaCompiler

private def formulaSubCalls (kc : ℕ × ℕ) : List (ℕ × ℕ) :=
  let tag := kc.2.unpair.1; let body := kc.2.unpair.2
  if tag = 3 then [(kc.1, body.unpair.1), (kc.1, body.unpair.2)]
  else if tag = 4 then [(kc.1 + 1, body)]
  else []

private def formulaStep (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) (kc : ℕ × ℕ)
    (subs : List FinDFA.TableTuple) : FinDFA.TableTuple :=
  let k := kc.1; let tag := kc.2.unpair.1; let body := kc.2.unpair.2
  if tag = 0 then FinDFA.emptyLangTable ((a + 1) ^ k)
  else if tag = 1 then
    let t₁ := termTable DT ET FT a (k, body.unpair.1)
    let t₂ := termTable DT ET FT a (k, body.unpair.2)
    FinDFA.projLastTable DT a k (FinDFA.prodInterTbl t₁ t₂ ((a + 1) ^ (k + 1)))
  else if tag = 2 then
    let n := body.unpair.1; let sym := body.unpair.2.unpair.1
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let subTbls := args.map fun x ↦ termTable DT ET FT a (k, x)
    let symTbl := FinDFA.lookupTable RT (n, sym) (FinDFA.emptyLangTable ((a + 1) ^ n))
    let gSym := (List.range n).map (k + ·)
    FinDFA.applyJoinProjTable DT a k k n gSym symTbl subTbls
  else if tag = 3 then
    let s₁ := subs.getD 0 (FinDFA.emptyLangTable 0)
    let s₂ := subs.getD 1 (FinDFA.emptyLangTable 0)
    FinDFA.prodUnionTbl
      (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a k) s₁ ((a + 1) ^ k))
      s₂ ((a + 1) ^ k)
  else if tag = 4 then
    let s := subs.getD 0 (FinDFA.emptyLangTable 0)
    FinDFA.sdiffTbl (FinDFA.validDomainTable DT a k)
      (FinDFA.projLastTable DT a k
        (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a (k + 1)) s ((a + 1) ^ (k + 1))))
      ((a + 1) ^ k)
  else FinDFA.emptyLangTable ((a + 1) ^ k)

/-- Compiles a pair `(k, c)` (variable context arity `k` and Gödel formula code `c`) into an
`(a + 1) ^ k`-letter transition table recognizing the synchronous satisfaction relation over `DT`,
`ET`, `FT`, and relation-table list `RT`. -/
def formulaTable (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) : ℕ × ℕ → FinDFA.TableTuple
  | (k, c) =>
    let tag := c.unpair.1; let body := c.unpair.2
    if h3 : tag = 3 then
      have htag : c.unpair.1 = 3 := h3
      have hce : c = impCode body.unpair.1 body.unpair.2 := by
        dsimp only [body]
        rw [impCode_def, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ : body.unpair.1 < c := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
      have hlt₂ : body.unpair.2 < c := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
      have hlt₁' : k + body.unpair.1 < k + c := Nat.add_lt_add_left hlt₁ k
      have hlt₂' : k + body.unpair.2 < k + c := Nat.add_lt_add_left hlt₂ k
      let s₁ := formulaTable DT ET FT RT a (k, body.unpair.1)
      let s₂ := formulaTable DT ET FT RT a (k, body.unpair.2)
      formulaStep DT ET FT RT a (k, c) [s₁, s₂]
    else if h4 : tag = 4 then
      have htag : c.unpair.1 = 4 := h4
      have hle : 4 + body ≤ c := by
        have hsum := Nat.unpair_add_le c
        rw [htag] at hsum
        exact hsum
      have hlt₀ : k + 1 + body < k + c := by omega
      let s := formulaTable DT ET FT RT a (k + 1, body)
      formulaStep DT ET FT RT a (k, c) [s]
    else formulaStep DT ET FT RT a (k, c) []
termination_by kc => kc.1 + kc.2
decreasing_by
  · exact hlt₁'
  · exact hlt₂'
  · exact hlt₀

private lemma formulaTable_eq_step (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) (kc : ℕ × ℕ) :
    formulaTable DT ET FT RT a kc =
      formulaStep DT ET FT RT a kc ((formulaSubCalls kc).map (formulaTable DT ET FT RT a)) := by
  rcases kc with ⟨k, c⟩
  conv_lhs => rw [formulaTable]
  dsimp only [formulaSubCalls]
  split_ifs with h3 h4 <;> rfl

/-- Evaluating `formulaTable` on `falsumCode` returns the empty-language table of arity `k`. -/
@[simp]
theorem formulaTable_falsumCode (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k : ℕ) :
    formulaTable DT ET FT RT a (k, falsumCode) = FinDFA.emptyLangTable ((a + 1) ^ k) := by
  rw [formulaTable_eq_step]
  simp [falsumCode_def, formulaStep]

/-- Evaluating `formulaTable` on `equalCode c₁ c₂` projects the intersection of the two compiled
term tables for `c₁` and `c₂`. -/
@[simp]
theorem formulaTable_equalCode (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k c₁ c₂ : ℕ) :
    formulaTable DT ET FT RT a (k, equalCode c₁ c₂) =
      FinDFA.projLastTable DT a k
        (FinDFA.prodInterTbl (termTable DT ET FT a (k, c₁)) (termTable DT ET FT a (k, c₂))
          ((a + 1) ^ (k + 1))) := by
  rw [formulaTable_eq_step]
  simp [equalCode_def, formulaStep]

/-- Evaluating `formulaTable` on `relCode n sym (Encodable.encode args)` joins the looked-up
relation table with the compiled argument term tables and projects the `n` intermediate
coordinates. -/
theorem formulaTable_relCode (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k n sym : ℕ) (args : List ℕ) :
    formulaTable DT ET FT RT a (k, relCode n sym (Encodable.encode args)) =
      FinDFA.applyJoinProjTable DT a k k n ((List.range n).map (k + ·))
        (FinDFA.lookupTable RT (n, sym) (FinDFA.emptyLangTable ((a + 1) ^ n)))
        (args.map fun x ↦ termTable DT ET FT a (k, x)) := by
  rw [formulaTable_eq_step]
  simp [relCode_def, formulaStep]

/-- Evaluating `formulaTable` on `impCode c₁ c₂` combines the domain-complemented antecedent table
and the consequent table via union. -/
@[simp]
theorem formulaTable_impCode (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k c₁ c₂ : ℕ) :
    formulaTable DT ET FT RT a (k, impCode c₁ c₂) =
      FinDFA.prodUnionTbl
        (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a k) (formulaTable DT ET FT RT a (k, c₁))
          ((a + 1) ^ k))
        (formulaTable DT ET FT RT a (k, c₂)) ((a + 1) ^ k) := by
  rw [formulaTable_eq_step]
  simp [impCode_def, formulaSubCalls, formulaStep]

/-- Evaluating `formulaTable` on `allCode c` dualizes existential projection via domain
complement. -/
@[simp]
theorem formulaTable_allCode (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a k c : ℕ) :
    formulaTable DT ET FT RT a (k, allCode c) =
      FinDFA.sdiffTbl (FinDFA.validDomainTable DT a k)
        (FinDFA.projLastTable DT a k
          (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a (k + 1))
            (formulaTable DT ET FT RT a (k + 1, c)) ((a + 1) ^ (k + 1))))
        ((a + 1) ^ k) := by
  rw [formulaTable_eq_step]
  simp [allCode_def, formulaSubCalls, formulaStep]

/-- `FirstOrder.Language.formulaTable` is primitive recursive in `(k, c)`. -/
theorem primrec_formulaTable (DT ET : FinDFA.TableTuple)
    (FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)) (a : ℕ) :
    Primrec (formulaTable DT ET FT RT a) := by
  have hm : Primrec (fun kc : ℕ × ℕ ↦ kc.1 + kc.2) := Primrec.nat_add.comp Primrec.fst Primrec.snd
  have hl : Primrec formulaSubCalls := by
    have hk : Primrec fun kc : ℕ × ℕ ↦ kc.1 := Primrec.fst
    have htag := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    have hbody := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
    have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.list_cons.comp (hk.pair hb1)
        (Primrec.list_cons.comp (hk.pair hb2) (Primrec.const ([] : List (ℕ × ℕ)))))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
        (Primrec.list_cons.comp ((Primrec.succ.comp hk).pair hbody)
          (Primrec.const ([] : List (ℕ × ℕ))))
        (Primrec.const ([] : List (ℕ × ℕ))))
  have hterm := primrec_termTable DT ET FT a
  have hstep : Primrec₂ (fun kc subs ↦ some (formulaStep DT ET FT RT a kc subs)) := by
    let P := (ℕ × ℕ) × List FinDFA.TableTuple
    have hk : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
    have hk1 : Primrec fun p : P ↦ p.1.1 + 1 := Primrec.succ.comp hk
    have hc : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
    have hsubs : Primrec fun p : P ↦ p.2 := Primrec.snd
    have htag : Primrec fun p : P ↦ p.1.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hc)
    have hbody : Primrec fun p : P ↦ p.1.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hc)
    have hb1 : Primrec fun p : P ↦ p.1.2.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hbody)
    have hb2 : Primrec fun p : P ↦ p.1.2.unpair.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hbody)
    have hsymK := FinDFA.primrec_powSucc_of a hk
    have hsymK1 := FinDFA.primrec_powSucc_of a hk1
    have hemp := FinDFA.primrec_emptyLangTable.comp hsymK
    have hvdK := FinDFA.primrec_validDomainTable.comp ((Primrec.const (DT, a)).pair hk)
    have hvdK1 := FinDFA.primrec_validDomainTable.comp ((Primrec.const (DT, a)).pair hk1)
    have heqTbl : Primrec fun p : P ↦ FinDFA.projLastTable DT a p.1.1
        (FinDFA.prodInterTbl (termTable DT ET FT a (p.1.1, p.1.2.unpair.2.unpair.1))
          (termTable DT ET FT a (p.1.1, p.1.2.unpair.2.unpair.2)) ((a + 1) ^ (p.1.1 + 1))) :=
      FinDFA.primrec_projLastTable.comp ((Primrec.const (DT, a)).pair
        (hk.pair (FinDFA.primrec_prodInterTbl.comp
          (((hterm.comp (hk.pair hb1)).pair (hterm.comp (hk.pair hb2))).pair hsymK1))))
    have hrelSym := Primrec.fst.comp (Primrec.unpair.comp hb2)
    have hrelArgs := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
    have hrelSubs := Primrec.list_map hrelArgs
      (hterm.comp ((hk.comp Primrec.fst).pair Primrec.snd)).to₂
    have hrelSymTbl := FinDFA.primrec_lookupTable_of RT (hb1.pair hrelSym)
      (FinDFA.primrec_emptyLangTable.comp (FinDFA.primrec_powSucc_of a hb1))
    have hgSym : Primrec fun p : P ↦ (List.range p.1.2.unpair.2.unpair.1).map (p.1.1 + ·) :=
      Primrec.list_map (Primrec.list_range.comp hb1)
        (Primrec.nat_add.comp (hk.comp Primrec.fst) Primrec.snd).to₂
    have hrelTbl :=
      FinDFA.primrec_applyJoinProjTable_of DT a hk hk hb1 hgSym hrelSymTbl hrelSubs
    have hs0 := (Primrec.list_getD (FinDFA.emptyLangTable 0)).comp hsubs (Primrec.const 0)
    have hs1 := (Primrec.list_getD (FinDFA.emptyLangTable 0)).comp hsubs (Primrec.const 1)
    have himpTbl := FinDFA.primrec_prodUnionTbl.comp
      (((FinDFA.primrec_sdiffTbl.comp ((hvdK.pair hs0).pair hsymK)).pair hs1).pair hsymK)
    have hallTbl := FinDFA.primrec_sdiffTbl.comp
      ((hvdK.pair (FinDFA.primrec_projLastTable.comp ((Primrec.const (DT, a)).pair
        (hk.pair (FinDFA.primrec_sdiffTbl.comp ((hvdK1.pair hs0).pair hsymK1)))))).pair hsymK)
    exact (Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hemp
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqTbl
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelTbl
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpTbl
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallTbl hemp)))))).to₂
  refine Primrec.nat_omega_rec' (formulaTable DT ET FT RT a) hm hl hstep ?_ ?_
  · rintro ⟨k, c⟩ ⟨k', c'⟩ hx
    dsimp only [formulaSubCalls] at hx ⊢
    split_ifs at hx with h3 h4
    · have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        simp only [impCode_def, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [h3])
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.add_lt_add_left (lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm) k'
      · exact Nat.add_lt_add_left (lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm) k'
    · simp only [List.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩
      have hsum := Nat.unpair_add_le c
      rw [show c.unpair.1 = 4 from h4] at hsum
      omega
    · cases hx
  · intro kc
    exact congrArg some (formulaTable_eq_step DT ET FT RT a kc).symm

/-- `formulaTable` always returns a valid `FinDFA.IsTableCode ((a + 1) ^ kc.1)`. -/
theorem isTableCode_formulaTable {DT ET : FinDFA.TableTuple}
    {FT RT : List ((ℕ × ℕ) × FinDFA.TableTuple)} {a : ℕ}
    (hDT : FinDFA.IsTableCode a DT) (hET : FinDFA.IsTableCode ((a + 1) ^ 2) ET)
    (hFT : ∀ p ∈ FT, FinDFA.IsTableCode ((a + 1) ^ (p.1.1 + 1)) p.2)
    (hRT : ∀ p ∈ RT, FinDFA.IsTableCode ((a + 1) ^ p.1.1) p.2) :
    ∀ kc : ℕ × ℕ, FinDFA.IsTableCode ((a + 1) ^ kc.1) (formulaTable DT ET FT RT a kc) := by
  intro kc
  induction hn : kc.1 + kc.2 using Nat.strong_induction_on generalizing kc with
  | ind n ih =>
    rcases kc with ⟨k, c⟩
    rw [formulaTable_eq_step]
    dsimp only [formulaStep]
    split_ifs with h0 h1 h2 h3 h4
    · exact FinDFA.isTableCode_emptyLangTable _
    · exact FinDFA.isTableCode_projLastTable _ hDT
    · let ar := c.unpair.2.unpair.1
      let sym := c.unpair.2.unpair.2.unpair.1
      have hsym : FinDFA.IsTableCode ((a + 1) ^ ar)
          (FinDFA.lookupTable RT (ar, sym) (FinDFA.emptyLangTable ((a + 1) ^ ar))) :=
        FinDFA.isTableCode_lookupTable (P := fun m ↦ (a + 1) ^ m) hRT ar sym
          (FinDFA.isTableCode_emptyLangTable _)
      have hglen : ((List.range ar).map (k + ·)).length = ar := by simp
      refine FinDFA.isTableCode_applyJoinProjTable hDT (hglen.symm ▸ hsym) fun T hT ↦ ?_
      rw [List.mem_map] at hT
      obtain ⟨x, _, rfl⟩ := hT
      exact isTableCode_termTable hDT hET hFT x k
    · have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        simp only [impCode_def, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [h3])
      have hs₁ := ih _ (hn ▸ Nat.add_lt_add_left (lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm) k)
        (k, c.unpair.2.unpair.1) rfl
      have hs₂ := ih _ (hn ▸ Nat.add_lt_add_left (lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm) k)
        (k, c.unpair.2.unpair.2) rfl
      simp only [formulaSubCalls, h3, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      exact FinDFA.isTableCode_prodUnionTbl
        (FinDFA.isTableCode_sdiffTbl (FinDFA.isTableCode_validDomainTable a k hDT) hs₁) hs₂
    · have hsum := Nat.unpair_add_le c
      rw [show c.unpair.1 = 4 from h4] at hsum
      have hs := ih _ (hn ▸ by omega) (k + 1, c.unpair.2) rfl
      simp only [formulaSubCalls, h4, ↓reduceIte, Nat.reduceEqDiff, List.map_cons, List.map_nil,
        List.getD_cons_zero]
      exact FinDFA.isTableCode_sdiffTbl (FinDFA.isTableCode_validDomainTable a k hDT)
        (FinDFA.isTableCode_projLastTable _ hDT)
    · exact FinDFA.isTableCode_emptyLangTable _

end FormulaCompiler

end FirstOrder.Language
