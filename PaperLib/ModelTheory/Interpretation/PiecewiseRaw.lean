module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PiecewiseInterpretation
public import PaperLib.ModelTheory.Interpretation.SyntaxCodeMaps

/-!
# Raw Finitary Coding of Piecewise Interpretations

This module defines the finitary syntactic representation `FirstOrder.Language.RawPiecewiseInterp`
of first-order piecewise interpretations over finite computable target signatures, establishes its
`Primcodable` structure, computable syntactic validity `RawPiecewiseInterp.WellFormed`, round-trip
bijections (`toInterp` / `toRaw`), and primitive-recursive atomic formula code relabelings.

## Main declarations

- `FirstOrder.Language.RawPiecewiseInterp`: `Primcodable` finitary coding of a piecewise
  interpretation by formula codes and lookup tables.
- `FirstOrder.Language.RawPiecewiseInterp.WellFormed`,
  `RawPiecewiseInterp.computablePred_wellFormed`: computable syntactic validity predicate.
- `FirstOrder.Language.RawPiecewiseInterp.toInterp`, `PiecewiseInterpretation.toRaw`,
  `PiecewiseInterpretation.wellFormed_toRaw`, `PiecewiseInterpretation.toInterp_toRaw`: round-trip
  correspondence between raw codings and semantic `PiecewiseInterpretation` structures.
- `FirstOrder.Language.RawPiecewiseInterp.domAtCode`, `eqAtCode`, `funAtCode`, `relAtCode`,
  `forallParamCode`: primitive-recursive code combinators matching `domAt`, `eqAt`, `funAt`,
  `relAt`, and `forallParam`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula

section RawHelpers

private lemma pcListMem_and {α : Type*} {l : List α} {p : α → Bool} :
    (l.foldr (fun x acc ↦ p x && acc) true = true) ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma foldr_eq_of_mem {α : Type*} (l : List α) (p : α → Bool) (g : α → ℕ) (v : ℕ)
    (hall : ∀ e ∈ l, p e = true → g e = v) (hex : ∃ e ∈ l, p e = true) :
    l.foldr (fun e acc ↦ if p e then g e else acc) 0 = v := by
  induction l with
  | nil => obtain ⟨_, hmem, _⟩ := hex; cases hmem
  | cons e l ih =>
    rcases hex with ⟨e', he', hp'⟩
    by_cases he : p e = true
    · simp [he, hall e List.mem_cons_self he]
    · have hl : ∃ x ∈ l, p x = true :=
        ⟨e', (List.mem_cons.1 he').resolve_left (by rintro rfl; exact he hp'), hp'⟩
      simp [he, ih (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) hl]

private lemma foldr_any_eq_true {α : Type*} (l : List α) (p : α → Bool) :
    l.foldr (fun e acc ↦ p e || acc) false = true ↔ ∃ e ∈ l, p e = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private def pFin (d e : ℕ) : Bool := decide (e < d)

private def pSum (p₁ p₂ : ℕ → Bool) (e : ℕ) : Bool :=
  if e % 2 = 0 then p₁ (e / 2) else p₂ (e / 2)

private def pSigma (ds : List ℕ) (e : ℕ) : Bool :=
  decide (e.unpair.1 < ds.length) && decide (e.unpair.2 < ds.getD e.unpair.1 0)

private lemma primrec₂_pFin : Primrec₂ pFin :=
  (PrimrecRel.decide Primrec.nat_lt).comp Primrec.snd Primrec.fst |>.to₂

private lemma primrec_pSum {α : Type*} [Primcodable α] {p₁ p₂ : α → ℕ → Bool}
    (hp₁ : Primrec₂ p₁) (hp₂ : Primrec₂ p₂) : Primrec₂ fun a e ↦ pSum (p₁ a) (p₂ a) e :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (hp₁.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
    (hp₂.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))).to₂

private lemma primrec₂_pSigma : Primrec₂ pSigma := by
  have h1 : Primrec₂ fun (ds : List ℕ) (e : ℕ) ↦ decide (e.unpair.1 < ds.length) :=
    ((PrimrecRel.decide Primrec.nat_lt).comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst)).to₂
  have h2 : Primrec₂ fun (ds : List ℕ) (e : ℕ) ↦ decide (e.unpair.2 < ds.getD e.unpair.1 0) :=
    ((PrimrecRel.decide Primrec.nat_lt).comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      ((Primrec.list_getD 0).comp Primrec.fst
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to₂
  exact (Primrec.and.comp h1 h2).to₂

private lemma pFin_iff (d e : ℕ) : pFin d e = true ↔ ∃ i : Fin d, Encodable.encode i = e := by
  simp only [pFin, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨⟨e, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

private lemma pSum_iff {α β : Type*} [Encodable α] [Encodable β] {p₁ p₂ : ℕ → Bool}
    (hp₁ : ∀ e, p₁ e = true ↔ ∃ a : α, Encodable.encode a = e)
    (hp₂ : ∀ e, p₂ e = true ↔ ∃ b : β, Encodable.encode b = e) (e : ℕ) :
    pSum p₁ p₂ e = true ↔ ∃ x : α ⊕ β, Encodable.encode x = e := by
  rw [pSum]
  by_cases hmod : e % 2 = 0
  · simp only [hmod, ↓reduceIte, hp₁]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨.inl a, by change 2 * Encodable.encode a = e; omega⟩, ?_⟩
    rintro ⟨a | b, rfl⟩
    · exact ⟨a, by change Encodable.encode a = (2 * Encodable.encode a) / 2; omega⟩
    · have h0 : Encodable.encode (Sum.inr b : α ⊕ β) = 2 * Encodable.encode b + 1 := rfl
      rw [h0] at hmod; omega
  · simp only [hmod, ↓reduceIte, hp₂]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨.inr b, by change 2 * Encodable.encode b + 1 = e; omega⟩, ?_⟩
    rintro ⟨a | b, rfl⟩
    · have h0 : Encodable.encode (Sum.inl a : α ⊕ β) = 2 * Encodable.encode a := rfl
      rw [h0] at hmod; omega
    · exact ⟨b, by change Encodable.encode b = (2 * Encodable.encode b + 1) / 2; omega⟩

private lemma pSigma_iff {m : ℕ} (ds : Fin m → ℕ) (e : ℕ) :
    pSigma (List.ofFn ds) e = true ↔ ∃ p : Σ i : Fin m, Fin (ds i), Encodable.encode p = e := by
  simp only [pSigma, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
  constructor
  · rintro ⟨h1, h2⟩
    have hget : (List.ofFn ds).getD e.unpair.1 0 = ds ⟨e.unpair.1, h1⟩ := by
      simp [List.getD_eq_getElem?_getD, h1]
    rw [hget] at h2
    refine ⟨⟨⟨e.unpair.1, h1⟩, ⟨e.unpair.2, h2⟩⟩, ?_⟩
    change Nat.pair e.unpair.1 e.unpair.2 = e
    exact Nat.pair_unpair e
  · rintro ⟨⟨i, j⟩, rfl⟩
    change (Nat.pair i.val j.val).unpair.1 < m ∧
      (Nat.pair i.val j.val).unpair.2 < (List.ofFn ds).getD (Nat.pair i.val j.val).unpair.1 0
    rw [Nat.unpair_pair]
    exact ⟨i.isLt, by simp [List.getD_eq_getElem?_getD, i.isLt]⟩

end RawHelpers

/-! ### 1. Finitary Coding of Piecewise Interpretations -/

section RawPiecewise

/-- Concrete finitary syntactic representation of a `PiecewiseInterpretation` by Gödel codes and
lookup tables. -/
structure RawPiecewiseInterp where
  /-- Number of domain pieces. -/
  numPieces : ℕ
  /-- Dimensions `dim p` of the pieces as a list indexed by `p < numPieces`. -/
  dimList : List ℕ
  /-- Number of parameter variables. -/
  paramDim : ℕ
  /-- Gödel code of `paramFormula`. -/
  paramCode : ℕ
  /-- Gödel codes of `domFormula p` for `p < numPieces`. -/
  domCodes : List ℕ
  /-- Two-dimensional table of Gödel codes for `eqFormula p q`. -/
  eqTable : List (List ℕ)
  /-- Association list mapping `((m, encodeFunc f), (ps, q, code))` for `funFormula`. -/
  funEntries : List ((ℕ × ℕ) × (List ℕ × ℕ × ℕ))
  /-- Association list mapping `((m, encodeRel R), (ps, code))` for `relFormula`. -/
  relEntries : List ((ℕ × ℕ) × (List ℕ × ℕ))

/-- Canonical tuple equivalence for `RawPiecewiseInterp`. -/
def RawPiecewiseInterp.equivProd :
    RawPiecewiseInterp ≃
      (ℕ × List ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) ×
        (List ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × List ((ℕ × ℕ) × (List ℕ × ℕ))) where
  toFun r :=
    ((r.numPieces, r.dimList, r.paramDim, r.paramCode, r.domCodes, r.eqTable),
      (r.funEntries, r.relEntries))
  invFun t :=
    ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableRawPiecewiseInterp : Primcodable RawPiecewiseInterp :=
  Primcodable.ofEquiv _ RawPiecewiseInterp.equivProd

private lemma primrec_rawEquiv_toFun : Primrec RawPiecewiseInterp.equivProd :=
  Primrec.of_equiv (e := RawPiecewiseInterp.equivProd)

/-- `RawPiecewiseInterp.numPieces` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_numPieces : Primrec RawPiecewiseInterp.numPieces :=
  Primrec.fst.comp (Primrec.fst.comp primrec_rawEquiv_toFun)

/-- `RawPiecewiseInterp.dimList` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_dimList : Primrec RawPiecewiseInterp.dimList :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp primrec_rawEquiv_toFun))

/-- `RawPiecewiseInterp.paramDim` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_paramDim : Primrec RawPiecewiseInterp.paramDim :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp primrec_rawEquiv_toFun)))

/-- `RawPiecewiseInterp.paramCode` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_paramCode : Primrec RawPiecewiseInterp.paramCode :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp primrec_rawEquiv_toFun))))

/-- `RawPiecewiseInterp.domCodes` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_domCodes : Primrec RawPiecewiseInterp.domCodes :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp primrec_rawEquiv_toFun)))))

/-- `RawPiecewiseInterp.eqTable` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_eqTable : Primrec RawPiecewiseInterp.eqTable :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp primrec_rawEquiv_toFun)))))

/-- `RawPiecewiseInterp.funEntries` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_funEntries : Primrec RawPiecewiseInterp.funEntries :=
  Primrec.fst.comp (Primrec.snd.comp primrec_rawEquiv_toFun)

/-- `RawPiecewiseInterp.relEntries` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_relEntries : Primrec RawPiecewiseInterp.relEntries :=
  Primrec.snd.comp (Primrec.snd.comp primrec_rawEquiv_toFun)

/-- Looking up piece dimension `r.dimList.getD p 0` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec₂_dimAt :
    Primrec₂ fun (r : RawPiecewiseInterp) (p : ℕ) ↦ r.dimList.getD p 0 :=
  ((Primrec.list_getD 0).comp (RawPiecewiseInterp.primrec_dimList.comp Primrec.fst) Primrec.snd).to₂

/-- Finite list of `(arity, encodeFunc f)` pairs for a finite computable language `L'`. -/
noncomputable def sigFuncList (L' : Language.{0, 0}) [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] : List (ℕ × ℕ) :=
  let _ := Fintype.ofFinite (Σ n, L'.Functions n)
  (Finset.univ : Finset (Σ n, L'.Functions n)).toList.map
    fun s ↦ (s.1, ComputableLanguage.encodeFunc s.2)

/-- Finite list of `(arity, encodeRel R)` pairs for a finite computable language `L'`. -/
noncomputable def sigRelList (L' : Language.{0, 0}) [ComputableLanguage L']
    [Finite (Σ n, L'.Relations n)] : List (ℕ × ℕ) :=
  let _ := Fintype.ofFinite (Σ n, L'.Relations n)
  (Finset.univ : Finset (Σ n, L'.Relations n)).toList.map
    fun s ↦ (s.1, ComputableLanguage.encodeRel s.2)

/-- Membership of `(n, encodeFunc f)` in `sigFuncList L'`. -/
theorem mem_sigFuncList {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] {n : ℕ} (f : L'.Functions n) :
    (n, ComputableLanguage.encodeFunc f) ∈ sigFuncList L' := by
  let _ := Fintype.ofFinite (Σ n, L'.Functions n)
  exact List.mem_map.2 ⟨⟨n, f⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

/-- Membership of `(n, encodeRel R)` in `sigRelList L'`. -/
theorem mem_sigRelList {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Relations n)] {n : ℕ} (R : L'.Relations n) :
    (n, ComputableLanguage.encodeRel R) ∈ sigRelList L' := by
  let _ := Fintype.ofFinite (Σ n, L'.Relations n)
  exact List.mem_map.2 ⟨⟨n, R⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

/-- Extraction of a function symbol from membership in `sigFuncList L'`. -/
theorem exists_of_mem_sigFuncList {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] {p : ℕ × ℕ} (hp : p ∈ sigFuncList L') :
    ∃ f : L'.Functions p.1, ComputableLanguage.encodeFunc f = p.2 := by
  rw [sigFuncList, List.mem_map] at hp
  obtain ⟨⟨n, f⟩, _, rfl⟩ := hp
  exact ⟨f, rfl⟩

/-- Extraction of a relation symbol from membership in `sigRelList L'`. -/
theorem exists_of_mem_sigRelList {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Relations n)] {p : ℕ × ℕ} (hp : p ∈ sigRelList L') :
    ∃ R : L'.Relations p.1, ComputableLanguage.encodeRel R = p.2 := by
  rw [sigRelList, List.mem_map] at hp
  obtain ⟨⟨n, R⟩, _, rfl⟩ := hp
  exact ⟨R, rfl⟩

@[simp]
theorem mem_sigFuncList_iff {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] (p : ℕ × ℕ) :
    p ∈ sigFuncList L' ↔ ∃ f : L'.Functions p.1, ComputableLanguage.encodeFunc f = p.2 :=
  ⟨exists_of_mem_sigFuncList, fun ⟨f, hf⟩ ↦ by
    rcases p with ⟨n, c⟩; dsimp at f hf; subst hf; exact mem_sigFuncList f⟩

@[simp]
theorem mem_sigRelList_iff {L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Relations n)] (p : ℕ × ℕ) :
    p ∈ sigRelList L' ↔ ∃ R : L'.Relations p.1, ComputableLanguage.encodeRel R = p.2 :=
  ⟨exists_of_mem_sigRelList, fun ⟨R, hR⟩ ↦ by
    rcases p with ⟨n, c⟩; dsimp at R hR; subst hR; exact mem_sigRelList R⟩

/-- Lookup of a function formula code in `r.funEntries`. -/
def RawPiecewiseInterp.lookupFunCode (r : RawPiecewiseInterp) (m fCode : ℕ) (ps : List ℕ)
    (q : ℕ) : ℕ :=
  r.funEntries.foldr
    (fun e acc ↦ if e.1 == (m, fCode) && e.2.1 == ps && e.2.2.1 == q then e.2.2.2 else acc) 0

private def hasFunEntry (r : RawPiecewiseInterp) (m fCode : ℕ) (ps : List ℕ) (q : ℕ) : Bool :=
  r.funEntries.foldr
    (fun e acc ↦ (e.1 == (m, fCode) && e.2.1 == ps && e.2.2.1 == q) || acc) false

/-- Lookup of a relation formula code in `r.relEntries`. -/
def RawPiecewiseInterp.lookupRelCode (r : RawPiecewiseInterp) (m rCode : ℕ) (ps : List ℕ) : ℕ :=
  r.relEntries.foldr
    (fun e acc ↦ if e.1 == (m, rCode) && e.2.1 == ps then e.2.2 else acc) 0

private def hasRelEntry (r : RawPiecewiseInterp) (m rCode : ℕ) (ps : List ℕ) : Bool :=
  r.relEntries.foldr
    (fun e acc ↦ (e.1 == (m, rCode) && e.2.1 == ps) || acc) false

private lemma primrec_beq {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ ((· == ·) : α → α → Bool) := by
  classical
  exact Primrec₂.of_eq (PrimrecRel.decide (Primrec.eq (α := α))) fun a b ↦
    Bool.eq_iff_iff.2 (by simp)

/-- Primitive recursiveness of `RawPiecewiseInterp.lookupFunCode`. -/
theorem RawPiecewiseInterp.primrec_lookupFunCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm ff fc : α → ℕ} {fps : α → List ℕ}
    (hr : Primrec fr) (hm : Primrec fm) (hf : Primrec ff) (hps : Primrec fps) (hq : Primrec fc) :
    Primrec fun a ↦ (fr a).lookupFunCode (fm a) (ff a) (fps a) (fc a) := by
  have hc : Primrec₂ fun (a : α) (e : (ℕ × ℕ) × (List ℕ × ℕ × ℕ)) ↦
      (e.1 == (fm a, ff a) && e.2.1 == fps a && e.2.2.1 == fc a) :=
    (Primrec.and.comp
      (Primrec.and.comp
        (primrec_beq.comp (Primrec.fst.comp Primrec.snd) ((hm.pair hf).comp Primrec.fst))
        (primrec_beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hps.comp Primrec.fst)))
      (primrec_beq.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (hq.comp Primrec.fst))).to₂
  exact Primrec.list_foldr (RawPiecewiseInterp.primrec_funEntries.comp hr) (Primrec.const 0)
    (Primrec.ite
      (Primrec.eq.comp (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma primrec_hasFunEntry {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm ff fc : α → ℕ} {fps : α → List ℕ}
    (hr : Primrec fr) (hm : Primrec fm) (hf : Primrec ff) (hps : Primrec fps) (hq : Primrec fc) :
    Primrec fun a ↦ hasFunEntry (fr a) (fm a) (ff a) (fps a) (fc a) := by
  have hc : Primrec₂ fun (a : α) (e : (ℕ × ℕ) × (List ℕ × ℕ × ℕ)) ↦
      (e.1 == (fm a, ff a) && e.2.1 == fps a && e.2.2.1 == fc a) :=
    (Primrec.and.comp
      (Primrec.and.comp
        (primrec_beq.comp (Primrec.fst.comp Primrec.snd) ((hm.pair hf).comp Primrec.fst))
        (primrec_beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hps.comp Primrec.fst)))
      (primrec_beq.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (hq.comp Primrec.fst))).to₂
  exact Primrec.list_foldr (RawPiecewiseInterp.primrec_funEntries.comp hr) (Primrec.const false)
    (Primrec.or.comp (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Primitive recursiveness of `RawPiecewiseInterp.lookupRelCode`. -/
theorem RawPiecewiseInterp.primrec_lookupRelCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm fr' : α → ℕ} {fps : α → List ℕ}
    (hr : Primrec fr) (hm : Primrec fm) (hrc : Primrec fr') (hps : Primrec fps) :
    Primrec fun a ↦ (fr a).lookupRelCode (fm a) (fr' a) (fps a) := by
  have hc : Primrec₂ fun (a : α) (e : (ℕ × ℕ) × (List ℕ × ℕ)) ↦
      (e.1 == (fm a, fr' a) && e.2.1 == fps a) :=
    (Primrec.and.comp
      (primrec_beq.comp (Primrec.fst.comp Primrec.snd) ((hm.pair hrc).comp Primrec.fst))
      (primrec_beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (hps.comp Primrec.fst))).to₂
  exact Primrec.list_foldr (RawPiecewiseInterp.primrec_relEntries.comp hr) (Primrec.const 0)
    (Primrec.ite
      (Primrec.eq.comp (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma primrec_hasRelEntry {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm fr' : α → ℕ} {fps : α → List ℕ}
    (hr : Primrec fr) (hm : Primrec fm) (hrc : Primrec fr') (hps : Primrec fps) :
    Primrec fun a ↦ hasRelEntry (fr a) (fm a) (fr' a) (fps a) := by
  have hc : Primrec₂ fun (a : α) (e : (ℕ × ℕ) × (List ℕ × ℕ)) ↦
      (e.1 == (fm a, fr' a) && e.2.1 == fps a) :=
    (Primrec.and.comp
      (primrec_beq.comp (Primrec.fst.comp Primrec.snd) ((hm.pair hrc).comp Primrec.fst))
      (primrec_beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (hps.comp Primrec.fst))).to₂
  exact Primrec.list_foldr (RawPiecewiseInterp.primrec_relEntries.comp hr) (Primrec.const false)
    (Primrec.or.comp (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private def pParamVars (r : RawPiecewiseInterp) (e : ℕ) : Bool := pFin r.paramDim e

private def pDomVars (a : RawPiecewiseInterp × ℕ) (e : ℕ) : Bool :=
  pSum (pFin a.1.paramDim) (pFin (a.1.dimList.getD a.2 0)) e

private def pEqVars (a : RawPiecewiseInterp × ℕ × ℕ) (e : ℕ) : Bool :=
  pSum (pFin a.1.paramDim)
    (pSum (pFin (a.1.dimList.getD a.2.1 0)) (pFin (a.1.dimList.getD a.2.2 0))) e

private def pFunVars (a : RawPiecewiseInterp × List ℕ × ℕ) (e : ℕ) : Bool :=
  pSum (pFin a.1.paramDim)
    (pSum (pSigma (a.2.1.map fun p ↦ a.1.dimList.getD p 0)) (pFin (a.1.dimList.getD a.2.2 0))) e

private def pRelVars (a : RawPiecewiseInterp × List ℕ) (e : ℕ) : Bool :=
  pSum (pFin a.1.paramDim) (pSigma (a.2.map fun p ↦ a.1.dimList.getD p 0)) e

private lemma pParamVars_iff (r : RawPiecewiseInterp) (e : ℕ) :
    pParamVars r e = true ↔ ∃ x : Fin r.paramDim, Encodable.encode x = e :=
  pFin_iff _ e

private lemma pDomVars_iff (r : RawPiecewiseInterp) (p e : ℕ) :
    pDomVars (r, p) e = true ↔
      ∃ x : Fin r.paramDim ⊕ Fin (r.dimList.getD p 0), Encodable.encode x = e :=
  pSum_iff (pFin_iff _) (pFin_iff _) e

private lemma pEqVars_iff (r : RawPiecewiseInterp) (p q e : ℕ) :
    pEqVars (r, p, q) e = true ↔
      ∃ x : Fin r.paramDim ⊕ (Fin (r.dimList.getD p 0) ⊕ Fin (r.dimList.getD q 0)),
        Encodable.encode x = e :=
  pSum_iff (pFin_iff _) (pSum_iff (pFin_iff _) (pFin_iff _)) e

private lemma pFunVars_iff (r : RawPiecewiseInterp) {m : ℕ} (ps : Fin m → Fin r.numPieces)
    (q e : ℕ) :
    pFunVars (r, List.ofFn fun i ↦ (ps i).val, q) e = true ↔
      ∃ x : Fin r.paramDim ⊕
        ((Σ i : Fin m, Fin (r.dimList.getD (ps i).val 0)) ⊕ Fin (r.dimList.getD q 0)),
        Encodable.encode x = e := by
  have hds : List.map (fun p ↦ r.dimList.getD p 0) (List.ofFn fun i ↦ (ps i).val) =
      List.ofFn fun i ↦ r.dimList.getD (ps i).val 0 := by simp [List.map_ofFn, Function.comp_def]
  exact pSum_iff (pFin_iff _) (pSum_iff (fun y ↦ by
    change pSigma ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) y = true ↔ _
    rw [hds]; exact pSigma_iff (fun i ↦ r.dimList.getD (ps i).val 0) y) (pFin_iff _)) e

private lemma pRelVars_iff (r : RawPiecewiseInterp) {m : ℕ} (ps : Fin m → Fin r.numPieces)
    (e : ℕ) :
    pRelVars (r, List.ofFn fun i ↦ (ps i).val) e = true ↔
      ∃ x : Fin r.paramDim ⊕ (Σ i : Fin m, Fin (r.dimList.getD (ps i).val 0)),
        Encodable.encode x = e := by
  have hds : List.map (fun p ↦ r.dimList.getD p 0) (List.ofFn fun i ↦ (ps i).val) =
      List.ofFn fun i ↦ r.dimList.getD (ps i).val 0 := by simp [List.map_ofFn, Function.comp_def]
  exact pSum_iff (pFin_iff _) (fun y ↦ by
    change pSigma ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) y = true ↔ _
    rw [hds]; exact pSigma_iff (fun i ↦ r.dimList.getD (ps i).val 0) y) e

private lemma primrec₂_pParamVars : Primrec₂ pParamVars :=
  primrec₂_pFin.comp (RawPiecewiseInterp.primrec_paramDim.comp Primrec.fst) Primrec.snd

private lemma primrec₂_pDomVars : Primrec₂ pDomVars :=
  have hr : Primrec fun p : (RawPiecewiseInterp × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hp : Primrec fun p : (RawPiecewiseInterp × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  primrec_pSum (primrec₂_pFin.comp (RawPiecewiseInterp.primrec_paramDim.comp hr) Primrec.snd)
    (primrec₂_pFin.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hp) Primrec.snd)

private lemma primrec₂_pEqVars : Primrec₂ pEqVars :=
  have hr : Primrec fun p : (RawPiecewiseInterp × ℕ × ℕ) × ℕ ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec fun p : (RawPiecewiseInterp × ℕ × ℕ) × ℕ ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec fun p : (RawPiecewiseInterp × ℕ × ℕ) × ℕ ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  primrec_pSum
    (primrec₂_pFin.comp (RawPiecewiseInterp.primrec_paramDim.comp hr) Primrec.snd)
    (primrec_pSum
      (primrec₂_pFin.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hp) Primrec.snd)
      (primrec₂_pFin.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq) Primrec.snd))

private lemma primrec₂_pFunVars : Primrec₂ pFunVars := by
  have hr : Primrec fun p : (RawPiecewiseInterp × List ℕ × ℕ) × ℕ ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hps : Primrec fun p : (RawPiecewiseInterp × List ℕ × ℕ) × ℕ ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec fun p : (RawPiecewiseInterp × List ℕ × ℕ) × ℕ ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hds : Primrec fun p : (RawPiecewiseInterp × List ℕ × ℕ) × ℕ ↦
      p.1.2.1.map fun q ↦ p.1.1.dimList.getD q 0 :=
    Primrec.list_map hps (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst)
      Primrec.snd).to₂
  exact primrec_pSum
    (primrec₂_pFin.comp (RawPiecewiseInterp.primrec_paramDim.comp hr) Primrec.snd)
    (primrec_pSum (primrec₂_pSigma.comp hds Primrec.snd)
      (primrec₂_pFin.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq) Primrec.snd))

private lemma primrec₂_pRelVars : Primrec₂ pRelVars := by
  have hr : Primrec fun p : (RawPiecewiseInterp × List ℕ) × ℕ ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hps : Primrec fun p : (RawPiecewiseInterp × List ℕ) × ℕ ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hds : Primrec fun p : (RawPiecewiseInterp × List ℕ) × ℕ ↦
      p.1.2.map fun q ↦ p.1.1.dimList.getD q 0 :=
    Primrec.list_map hps (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst)
      Primrec.snd).to₂
  exact primrec_pSum
    (primrec₂_pFin.comp (RawPiecewiseInterp.primrec_paramDim.comp hr) Primrec.snd)
    (primrec₂_pSigma.comp hds Primrec.snd)

/-- Syntactic validity predicate for `r : RawPiecewiseInterp` over computable signatures `L, L'`
with finite target signature `L'`. -/
def RawPiecewiseInterp.WellFormed (L L' : Language.{0, 0}) [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) : Prop :=
  r.dimList.length = r.numPieces ∧
  r.domCodes.length = r.numPieces ∧
  isOpenFormulaCode pParamVars L r r.paramCode ∧
  (∀ p ∈ List.range r.numPieces, isOpenFormulaCode pDomVars L (r, p) (r.domCodes.getD p 0)) ∧
  r.eqTable.length = r.numPieces ∧
  (∀ p ∈ List.range r.numPieces, (r.eqTable.getD p []).length = r.numPieces ∧
    ∀ q ∈ List.range r.numPieces,
      isOpenFormulaCode pEqVars L (r, p, q) ((r.eqTable.getD p []).getD q 0)) ∧
  (∀ mf ∈ sigFuncList L', ∀ ps ∈ allTupleLists r.numPieces mf.1,
    ∀ q ∈ List.range r.numPieces,
      hasFunEntry r mf.1 mf.2 ps q = true ∧
      isOpenFormulaCode pFunVars L (r, ps, q) (r.lookupFunCode mf.1 mf.2 ps q)) ∧
  (∀ mr ∈ sigRelList L', ∀ ps ∈ allTupleLists r.numPieces mr.1,
    hasRelEntry r mr.1 mr.2 ps = true ∧
    isOpenFormulaCode pRelVars L (r, ps) (r.lookupRelCode mr.1 mr.2 ps))

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computablePred_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical
  exact Computable.computablePred (p := fun a ↦ f a = g a)
    ((Primrec.eq (α := β)).decide.to_comp.comp hf hg)

private lemma computablePred_forall_mem {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {P : α → β → Prop} (hfl : Computable fl)
    (hP : ComputablePred fun p : α × β ↦ P p.1 p.2) :
    ComputablePred fun a ↦ ∀ b ∈ fl a, P a b := by
  classical
  let dec := fun p : α × β ↦ decide (P p.1 p.2)
  have hdec : Computable dec := hP.decide
  let step : α → ℕ × Bool → Bool := fun a p ↦
    Option.casesOn ((fl a)[p.1]?) p.2 fun b ↦ dec (a, b) && p.2
  have hstep : Computable₂ step := by
    have hopt := Computable.option_casesOn
      (Computable.list_getElem?.comp (hfl.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Primrec.and.to_comp.comp
        (hdec.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
    exact hopt.to₂
  have hc : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ Bool) true (fun n IH ↦ step a (n, IH)) (fl a).length :=
    Computable.nat_rec (Computable.list_length.comp hfl) (Computable.const true) hstep
  refine (Computable.computablePred (p := fun a ↦
    Nat.rec (motive := fun _ ↦ Bool) true (fun n IH ↦ step a (n, IH))
      (fl a).length = true) hc).of_eq fun a ↦ ?_
  have hrec : ∀ n, Nat.rec (motive := fun _ ↦ Bool) true (fun i IH ↦ step a (i, IH)) n = true ↔
      ∀ i < n, ∀ b, (fl a)[i]? = some b → P a b := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simp only [step]
      cases hget : (fl a)[n]? with
      | none =>
        refine ih.trans ⟨fun h i hi b hb ↦ ?_, fun h i hi b hb ↦ h i (Nat.lt_succ_of_lt hi) b hb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact h i hi' b hb
        · simp [hget] at hb
      | some b₀ =>
        simp only [Bool.and_eq_true, dec, decide_eq_true_eq]
        constructor
        · rintro ⟨hb₀, hprev⟩ i hi b hb
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
          · exact ih.1 hprev i hi' b hb
          · rw [hget, Option.some.injEq] at hb; exact hb ▸ hb₀
        · intro h
          exact ⟨h n (Nat.lt_succ_self n) b₀ hget,
            ih.2 fun i hi b hb ↦ h i (Nat.lt_succ_of_lt hi) b hb⟩
  refine (hrec (fl a).length).trans ⟨fun h b hb ↦ ?_, fun h i hi b hb ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    exact h i hi _ (List.getElem?_eq_getElem hi)
  · exact h b (List.mem_of_getElem? hb)

/-- Syntactic validity `RawPiecewiseInterp.WellFormed L L'` is computable. -/
theorem RawPiecewiseInterp.computablePred_wellFormed (L L' : Language.{0, 0}) [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)] :
    ComputablePred (RawPiecewiseInterp.WellFormed L L') := by
  have h1 : ComputablePred fun r : RawPiecewiseInterp ↦ r.dimList.length = r.numPieces :=
    computablePred_eq (Primrec.list_length.to_comp.comp RawPiecewiseInterp.primrec_dimList.to_comp)
      RawPiecewiseInterp.primrec_numPieces.to_comp
  have h2 : ComputablePred fun r : RawPiecewiseInterp ↦ r.domCodes.length = r.numPieces :=
    computablePred_eq (Primrec.list_length.to_comp.comp RawPiecewiseInterp.primrec_domCodes.to_comp)
      RawPiecewiseInterp.primrec_numPieces.to_comp
  have h3 : ComputablePred fun r : RawPiecewiseInterp ↦
      isOpenFormulaCode pParamVars L r r.paramCode :=
    computablePred_comp (computablePred_isOpenFormulaCode primrec₂_pParamVars)
      (Computable.id.pair RawPiecewiseInterp.primrec_paramCode.to_comp)
  have h4 : ComputablePred fun r : RawPiecewiseInterp ↦
      ∀ p ∈ List.range r.numPieces, isOpenFormulaCode pDomVars L (r, p) (r.domCodes.getD p 0) :=
    computablePred_forall_mem
      (Primrec.list_range.to_comp.comp RawPiecewiseInterp.primrec_numPieces.to_comp)
      (computablePred_comp (computablePred_isOpenFormulaCode primrec₂_pDomVars)
        (Computable.id.pair ((Primrec.list_getD 0).to_comp.comp
          (RawPiecewiseInterp.primrec_domCodes.to_comp.comp Computable.fst) Computable.snd)))
  have h5 : ComputablePred fun r : RawPiecewiseInterp ↦ r.eqTable.length = r.numPieces :=
    computablePred_eq (Primrec.list_length.to_comp.comp RawPiecewiseInterp.primrec_eqTable.to_comp)
      RawPiecewiseInterp.primrec_numPieces.to_comp
  have h6 : ComputablePred fun r : RawPiecewiseInterp ↦
      ∀ p ∈ List.range r.numPieces, (r.eqTable.getD p []).length = r.numPieces ∧
        ∀ q ∈ List.range r.numPieces,
          isOpenFormulaCode pEqVars L (r, p, q) ((r.eqTable.getD p []).getD q 0) :=
    computablePred_forall_mem
      (Primrec.list_range.to_comp.comp RawPiecewiseInterp.primrec_numPieces.to_comp)
      (computablePred_and
        (computablePred_eq
          (Primrec.list_length.to_comp.comp ((Primrec.list_getD ([] : List ℕ)).to_comp.comp
            (RawPiecewiseInterp.primrec_eqTable.to_comp.comp Computable.fst) Computable.snd))
          (RawPiecewiseInterp.primrec_numPieces.to_comp.comp Computable.fst))
        (computablePred_forall_mem
          (Primrec.list_range.to_comp.comp
            (RawPiecewiseInterp.primrec_numPieces.to_comp.comp Computable.fst))
          (computablePred_comp (computablePred_isOpenFormulaCode primrec₂_pEqVars)
            (((Computable.fst.comp Computable.fst).pair
              ((Computable.snd.comp Computable.fst).pair Computable.snd)).pair
              ((Primrec.list_getD 0).to_comp.comp
                ((Primrec.list_getD ([] : List ℕ)).to_comp.comp
                  (RawPiecewiseInterp.primrec_eqTable.to_comp.comp
                    (Computable.fst.comp Computable.fst))
                  (Computable.snd.comp Computable.fst))
                Computable.snd)))))
  have h7 : ComputablePred fun r : RawPiecewiseInterp ↦
      ∀ mf ∈ sigFuncList L', ∀ ps ∈ allTupleLists r.numPieces mf.1,
        ∀ q ∈ List.range r.numPieces,
          hasFunEntry r mf.1 mf.2 ps q = true ∧
          isOpenFormulaCode pFunVars L (r, ps, q) (r.lookupFunCode mf.1 mf.2 ps q) :=
    computablePred_forall_mem (Computable.const (sigFuncList L'))
      (computablePred_forall_mem
        (primrec₂_allTupleLists.to_comp.comp
          (RawPiecewiseInterp.primrec_numPieces.to_comp.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (computablePred_forall_mem
          (Primrec.list_range.to_comp.comp (RawPiecewiseInterp.primrec_numPieces.to_comp.comp
            (Computable.fst.comp Computable.fst)))
          (computablePred_and
            (Computable.computablePred
              (primrec_hasFunEntry
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)
            (computablePred_comp (computablePred_isOpenFormulaCode primrec₂_pFunVars)
              (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
                ((Computable.snd.comp Computable.fst).pair Computable.snd)).pair
                (RawPiecewiseInterp.primrec_lookupFunCode
                  (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                  (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                  (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)))))
  have h8 : ComputablePred fun r : RawPiecewiseInterp ↦
      ∀ mr ∈ sigRelList L', ∀ ps ∈ allTupleLists r.numPieces mr.1,
        hasRelEntry r mr.1 mr.2 ps = true ∧
        isOpenFormulaCode pRelVars L (r, ps) (r.lookupRelCode mr.1 mr.2 ps) :=
    computablePred_forall_mem (Computable.const (sigRelList L'))
      (computablePred_forall_mem
        (primrec₂_allTupleLists.to_comp.comp
          (RawPiecewiseInterp.primrec_numPieces.to_comp.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (computablePred_and
          (Computable.computablePred
            (primrec_hasRelEntry (Primrec.fst.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp)
          (computablePred_comp (computablePred_isOpenFormulaCode primrec₂_pRelVars)
            (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
              (RawPiecewiseInterp.primrec_lookupRelCode (Primrec.fst.comp Primrec.fst)
                (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
                (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp))))
  exact computablePred_and h1 (computablePred_and h2 (computablePred_and h3
    (computablePred_and h4 (computablePred_and h5 (computablePred_and h6
      (computablePred_and h7 h8))))))

/-- Membership characterization for encoded piece-index lists in `allTupleLists`. -/
theorem mem_allTupleLists_iff (numPieces : ℕ) {m : ℕ} (ps : Fin m → Fin numPieces) :
    (List.ofFn fun i ↦ (ps i).val) ∈ allTupleLists numPieces m := by
  rw [allTupleLists_eq]
  exact List.mem_map.2 ⟨ps, PiecewiseInterpretation.mem_allPieceTuples ps, rfl⟩

/-- Decodes a syntactically valid `RawPiecewiseInterp` into a genuine `PiecewiseInterpretation`.
-/
noncomputable def RawPiecewiseInterp.toInterp {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') : L.PiecewiseInterpretation L' where
  numPieces := r.numPieces
  dim p := r.dimList.getD p.val 0
  paramDim := r.paramDim
  paramFormula := Classical.choose ((isOpenFormulaCode_iff
    (pParamVars_iff r) r.paramCode).1 hr.2.2.1)
  domFormula p := Classical.choose ((isOpenFormulaCode_iff
    (pDomVars_iff r p.val) (r.domCodes.getD p.val 0)).1
    (hr.2.2.2.1 p.val (List.mem_range.2 p.isLt)))
  eqFormula p q := Classical.choose ((isOpenFormulaCode_iff
    (pEqVars_iff r p.val q.val) ((r.eqTable.getD p.val []).getD q.val 0)).1
    ((hr.2.2.2.2.2.1 p.val (List.mem_range.2 p.isLt)).2 q.val (List.mem_range.2 q.isLt)))
  funFormula {m} f ps q :=
    have hmem := mem_allTupleLists_iff r.numPieces ps
    have hf := (hr.2.2.2.2.2.2.1 (m, ComputableLanguage.encodeFunc f) (mem_sigFuncList f)
      _ hmem q.val (List.mem_range.2 q.isLt)).2
    Classical.choose ((isOpenFormulaCode_iff (pFunVars_iff r ps q.val)
      (r.lookupFunCode m (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ (ps i).val) q.val)).1 hf)
  relFormula {m} R ps :=
    have hmem := mem_allTupleLists_iff r.numPieces ps
    have hR := (hr.2.2.2.2.2.2.2 (m, ComputableLanguage.encodeRel R) (mem_sigRelList R)
      _ hmem).2
    Classical.choose ((isOpenFormulaCode_iff (pRelVars_iff r ps)
      (r.lookupRelCode m (ComputableLanguage.encodeRel R)
        (List.ofFn fun i ↦ (ps i).val))).1 hR)

@[simp]
theorem RawPiecewiseInterp.toInterp_numPieces {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') :
    (r.toInterp hr).numPieces = r.numPieces := by rfl

@[simp]
theorem RawPiecewiseInterp.toInterp_dim {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p : Fin (r.toInterp hr).numPieces) :
    (r.toInterp hr).dim p = r.dimList.getD p.val 0 := by rfl

@[simp]
theorem RawPiecewiseInterp.toInterp_paramDim {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') :
    (r.toInterp hr).paramDim = r.paramDim := by rfl

/-- Gödel code of `(r.toInterp hr).paramFormula`. -/
@[simp]
theorem RawPiecewiseInterp.encode_toInterp_param {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') :
    encodeBoundedFormula (r.toInterp hr).paramFormula = r.paramCode :=
  Classical.choose_spec ((isOpenFormulaCode_iff (pParamVars_iff r) r.paramCode).1 hr.2.2.1)

/-- Gödel code of `(r.toInterp hr).domFormula p`. -/
@[simp]
theorem RawPiecewiseInterp.encode_toInterp_dom {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p : Fin (r.toInterp hr).numPieces) :
    encodeBoundedFormula ((r.toInterp hr).domFormula p) = r.domCodes.getD p.val 0 :=
  Classical.choose_spec ((isOpenFormulaCode_iff
    (pDomVars_iff r p.val) (r.domCodes.getD p.val 0)).1
    (hr.2.2.2.1 p.val (List.mem_range.2 p.isLt)))

/-- Gödel code of `(r.toInterp hr).eqFormula p q`. -/
@[simp]
theorem RawPiecewiseInterp.encode_toInterp_eq {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p q : Fin (r.toInterp hr).numPieces) :
    encodeBoundedFormula ((r.toInterp hr).eqFormula p q) = (r.eqTable.getD p.val []).getD q.val 0 :=
  Classical.choose_spec ((isOpenFormulaCode_iff
    (pEqVars_iff r p.val q.val) ((r.eqTable.getD p.val []).getD q.val 0)).1
    ((hr.2.2.2.2.2.1 p.val (List.mem_range.2 p.isLt)).2 q.val (List.mem_range.2 q.isLt)))

/-- Gödel code of `(r.toInterp hr).funFormula f ps q`. -/
@[simp]
theorem RawPiecewiseInterp.encode_toInterp_fun {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces) (q : Fin (r.toInterp hr).numPieces) :
    encodeBoundedFormula ((r.toInterp hr).funFormula f ps q) =
      r.lookupFunCode m (ComputableLanguage.encodeFunc f) (List.ofFn fun i ↦ (ps i).val)
        q.val :=
  Classical.choose_spec ((isOpenFormulaCode_iff (pFunVars_iff r ps q.val)
    (r.lookupFunCode m (ComputableLanguage.encodeFunc f)
      (List.ofFn fun i ↦ (ps i).val) q.val)).1
    (hr.2.2.2.2.2.2.1 (m, ComputableLanguage.encodeFunc f) (mem_sigFuncList f)
      _ (mem_allTupleLists_iff r.numPieces ps) q.val (List.mem_range.2 q.isLt)).2)

/-- Gödel code of `(r.toInterp hr).relFormula R ps`. -/
@[simp]
theorem RawPiecewiseInterp.encode_toInterp_rel {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (R : L'.Relations m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces) :
    encodeBoundedFormula ((r.toInterp hr).relFormula R ps) =
      r.lookupRelCode m (ComputableLanguage.encodeRel R) (List.ofFn fun i ↦ (ps i).val) :=
  Classical.choose_spec ((isOpenFormulaCode_iff (pRelVars_iff r ps)
    (r.lookupRelCode m (ComputableLanguage.encodeRel R)
      (List.ofFn fun i ↦ (ps i).val))).1
    (hr.2.2.2.2.2.2.2 (m, ComputableLanguage.encodeRel R) (mem_sigRelList R)
      _ (mem_allTupleLists_iff r.numPieces ps)).2)

/-- Encodes any `PiecewiseInterpretation` over finite computable target signature `L'` into a
finitary `RawPiecewiseInterp`. -/
noncomputable def PiecewiseInterpretation.toRaw {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') : RawPiecewiseInterp where
  numPieces := I.numPieces
  dimList := List.ofFn fun p : Fin I.numPieces ↦ I.dim p
  paramDim := I.paramDim
  paramCode := encodeBoundedFormula I.paramFormula
  domCodes := List.ofFn fun p : Fin I.numPieces ↦ encodeBoundedFormula (I.domFormula p)
  eqTable := List.ofFn fun p : Fin I.numPieces ↦ List.ofFn fun q : Fin I.numPieces ↦
    encodeBoundedFormula (I.eqFormula p q)
  funEntries :=
    let _ := Fintype.ofFinite (Σ n, L'.Functions n)
    (Finset.univ : Finset (Σ n, L'.Functions n)).toList.flatMap fun ⟨m, f⟩ ↦
      (PiecewiseInterpretation.allPieceTuples I.numPieces m).flatMap fun ps ↦
        (List.finRange I.numPieces).map fun q ↦
          ((m, ComputableLanguage.encodeFunc f),
            ((List.ofFn fun i ↦ (ps i).val), q.val, encodeBoundedFormula (I.funFormula f ps q)))
  relEntries :=
    let _ := Fintype.ofFinite (Σ n, L'.Relations n)
    (Finset.univ : Finset (Σ n, L'.Relations n)).toList.flatMap fun ⟨m, R⟩ ↦
      (PiecewiseInterpretation.allPieceTuples I.numPieces m).map fun ps ↦
        ((m, ComputableLanguage.encodeRel R),
          ((List.ofFn fun i ↦ (ps i).val), encodeBoundedFormula (I.relFormula R ps)))

@[simp]
theorem PiecewiseInterpretation.toRaw_numPieces {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') : I.toRaw.numPieces = I.numPieces := by rfl

@[simp]
theorem PiecewiseInterpretation.toRaw_dimList {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') :
    I.toRaw.dimList = List.ofFn fun p : Fin I.numPieces ↦ I.dim p := by rfl

@[simp]
theorem PiecewiseInterpretation.toRaw_paramDim {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') : I.toRaw.paramDim = I.paramDim := by rfl

@[simp]
theorem PiecewiseInterpretation.toRaw_paramCode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') :
    I.toRaw.paramCode = encodeBoundedFormula I.paramFormula := by rfl

private lemma list_ofFn_getD_eq {n : ℕ} (f : Fin n → ℕ) (p : Fin n) :
    (List.ofFn f).getD p.val 0 = f p := by
  simp [List.getD_eq_getElem?_getD, p.isLt]

private lemma list_ofFn_eq_ofFn_iff {m n : ℕ} {ps₁ ps₂ : Fin m → Fin n} :
    (List.ofFn fun i ↦ (ps₁ i).val) = (List.ofFn fun i ↦ (ps₂ i).val) ↔ ps₁ = ps₂ := by
  constructor
  · intro h; funext i; apply Fin.ext
    have := (List.ext_getElem_iff.1 h).2 i.val (by simp) (by simp)
    simpa [List.getElem_ofFn] using this
  · rintro rfl; rfl

private lemma toRaw_lookupFun {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces) :
    hasFunEntry I.toRaw m (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ (ps i).val) q.val = true ∧
      I.toRaw.lookupFunCode m (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ (ps i).val) q.val = encodeBoundedFormula (I.funFormula f ps q) := by
  let _ := Fintype.ofFinite (Σ n, L'.Functions n)
  let pFn : (ℕ × ℕ) × (List ℕ × ℕ × ℕ) → Bool := fun e ↦
    e.1 == (m, ComputableLanguage.encodeFunc f) &&
      e.2.1 == (List.ofFn fun i ↦ (ps i).val) && e.2.2.1 == q.val
  have hex : ∃ e ∈ I.toRaw.funEntries, pFn e = true := by
    refine ⟨((m, ComputableLanguage.encodeFunc f),
        ((List.ofFn fun i ↦ (ps i).val), q.val, encodeBoundedFormula (I.funFormula f ps q))),
      ?_, by simp [pFn]⟩
    change _ ∈ (Finset.univ : Finset (Σ n, L'.Functions n)).toList.flatMap _
    rw [List.mem_flatMap]
    refine ⟨⟨m, f⟩, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨ps, PiecewiseInterpretation.mem_allPieceTuples ps, ?_⟩
    rw [List.mem_map]
    exact ⟨q, List.mem_finRange q, rfl⟩
  have hall : ∀ e ∈ I.toRaw.funEntries, pFn e = true →
      e.2.2.2 = encodeBoundedFormula (I.funFormula f ps q) := by
    intro e he hpe
    change e ∈ (Finset.univ : Finset (Σ n, L'.Functions n)).toList.flatMap _ at he
    rw [List.mem_flatMap] at he; obtain ⟨⟨m', f'⟩, _, he⟩ := he
    rw [List.mem_flatMap] at he; obtain ⟨ps', _, he⟩ := he
    rw [List.mem_map] at he; obtain ⟨q', _, rfl⟩ := he
    simp only [pFn, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hpe
    rcases hpe with ⟨⟨⟨hm, hf⟩, hps⟩, hq⟩
    subst hm
    obtain rfl : f' = f := ComputableLanguage.encodeFunc_injective hf
    obtain rfl : ps' = ps := list_ofFn_eq_ofFn_iff.1 hps
    obtain rfl : q' = q := Fin.ext hq
    rfl
  exact ⟨(foldr_any_eq_true _ _).2 hex, foldr_eq_of_mem _ pFn (·.2.2.2) _ hall hex⟩

private lemma toRaw_lookupRel {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') {m : ℕ} (R : L'.Relations m)
    (ps : Fin m → Fin I.numPieces) :
    hasRelEntry I.toRaw m (ComputableLanguage.encodeRel R)
        (List.ofFn fun i ↦ (ps i).val) = true ∧
      I.toRaw.lookupRelCode m (ComputableLanguage.encodeRel R)
        (List.ofFn fun i ↦ (ps i).val) = encodeBoundedFormula (I.relFormula R ps) := by
  let _ := Fintype.ofFinite (Σ n, L'.Relations n)
  let pRel : (ℕ × ℕ) × (List ℕ × ℕ) → Bool := fun e ↦
    e.1 == (m, ComputableLanguage.encodeRel R) && e.2.1 == (List.ofFn fun i ↦ (ps i).val)
  have hex : ∃ e ∈ I.toRaw.relEntries, pRel e = true := by
    refine ⟨((m, ComputableLanguage.encodeRel R),
        ((List.ofFn fun i ↦ (ps i).val), encodeBoundedFormula (I.relFormula R ps))),
      ?_, by simp [pRel]⟩
    change _ ∈ (Finset.univ : Finset (Σ n, L'.Relations n)).toList.flatMap _
    rw [List.mem_flatMap]
    refine ⟨⟨m, R⟩, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    rw [List.mem_map]
    exact ⟨ps, PiecewiseInterpretation.mem_allPieceTuples ps, rfl⟩
  have hall : ∀ e ∈ I.toRaw.relEntries, pRel e = true →
      e.2.2 = encodeBoundedFormula (I.relFormula R ps) := by
    intro e he hpe
    change e ∈ (Finset.univ : Finset (Σ n, L'.Relations n)).toList.flatMap _ at he
    rw [List.mem_flatMap] at he; obtain ⟨⟨m', R'⟩, _, he⟩ := he
    rw [List.mem_map] at he; obtain ⟨ps', _, rfl⟩ := he
    simp only [pRel, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hpe
    rcases hpe with ⟨⟨hm, hR⟩, hps⟩
    subst hm
    obtain rfl : R' = R := ComputableLanguage.encodeRel_injective hR
    obtain rfl : ps' = ps := list_ofFn_eq_ofFn_iff.1 hps
    rfl
  exact ⟨(foldr_any_eq_true _ _).2 hex, foldr_eq_of_mem _ pRel (·.2.2) _ hall hex⟩

/-- Every `I.toRaw` is syntactically valid under `RawPiecewiseInterp.WellFormed L L'`. -/
theorem PiecewiseInterpretation.wellFormed_toRaw {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') : I.toRaw.WellFormed L L' := by
  refine ⟨by simp [toRaw], by simp [toRaw], ?_, ?_, by simp [toRaw], ?_, ?_, ?_⟩
  · exact (isOpenFormulaCode_iff (pParamVars_iff I.toRaw) _).2 ⟨I.paramFormula, rfl⟩
  · intro p hp
    have hp' : p < I.numPieces := List.mem_range.1 hp
    have hdim : I.toRaw.dimList.getD p 0 = I.dim ⟨p, hp'⟩ := list_ofFn_getD_eq I.dim ⟨p, hp'⟩
    have hdom : I.toRaw.domCodes.getD p 0 = encodeBoundedFormula (I.domFormula ⟨p, hp'⟩) := by
      simp [toRaw, List.getD_eq_getElem?_getD, hp']
    rw [hdom]
    exact (isOpenFormulaCode_iff
      (fun e ↦ by rw [pDomVars_iff, toRaw_paramDim, hdim]) _).2 ⟨I.domFormula ⟨p, hp'⟩, rfl⟩
  · intro p hp
    have hp' : p < I.numPieces := List.mem_range.1 hp
    refine ⟨by simp [toRaw, List.getD_eq_getElem?_getD, hp'], fun q hq ↦ ?_⟩
    have hq' : q < I.numPieces := List.mem_range.1 hq
    have hdp : I.toRaw.dimList.getD p 0 = I.dim ⟨p, hp'⟩ := list_ofFn_getD_eq I.dim ⟨p, hp'⟩
    have hdq : I.toRaw.dimList.getD q 0 = I.dim ⟨q, hq'⟩ := list_ofFn_getD_eq I.dim ⟨q, hq'⟩
    have heq : (I.toRaw.eqTable.getD p []).getD q 0 =
        encodeBoundedFormula (I.eqFormula ⟨p, hp'⟩ ⟨q, hq'⟩) := by
      simp [toRaw, List.getD_eq_getElem?_getD, hp', hq']
    rw [heq]
    exact (isOpenFormulaCode_iff
      (fun e ↦ by rw [pEqVars_iff, toRaw_paramDim, hdp, hdq]) _).2
      ⟨I.eqFormula ⟨p, hp'⟩ ⟨q, hq'⟩, rfl⟩
  · intro mf hmf ps hps q hq
    obtain ⟨f, hf⟩ := exists_of_mem_sigFuncList hmf
    have hq' : q < I.numPieces := List.mem_range.1 hq
    rw [allTupleLists_eq, toRaw_numPieces, List.mem_map] at hps
    obtain ⟨ps', _, rfl⟩ := hps
    obtain ⟨hhas, hcode⟩ := toRaw_lookupFun I f ps' ⟨q, hq'⟩
    rw [← hf]
    refine ⟨hhas, ?_⟩
    rw [hcode]
    have hds : ∀ i, I.toRaw.dimList.getD ((ps' i).cast I.toRaw_numPieces.symm).val 0 =
        I.dim (ps' i) := fun i ↦ list_ofFn_getD_eq I.dim (ps' i)
    have hdq : I.toRaw.dimList.getD q 0 = I.dim ⟨q, hq'⟩ := list_ofFn_getD_eq I.dim ⟨q, hq'⟩
    have hvar : ∀ e, pFunVars (I.toRaw, List.ofFn fun i ↦ (ps' i).val, q) e = true ↔
        ∃ x : Fin I.paramDim ⊕
          ((Σ i : Fin mf.1, Fin (I.dim (ps' i))) ⊕ Fin (I.dim ⟨q, hq'⟩)),
          Encodable.encode x = e := fun e ↦ by
      have hp := pFunVars_iff I.toRaw (fun i ↦ (ps' i).cast I.toRaw_numPieces.symm) q e
      change pFunVars (I.toRaw, List.ofFn fun i ↦ (ps' i).val, q) e = true ↔ _ at hp
      rw [hp]
      constructor
      · rintro ⟨w | (⟨i, j⟩ | j), rfl⟩
        · exact ⟨.inl (w.cast I.toRaw_paramDim), rfl⟩
        · exact ⟨.inr (.inl ⟨i, j.cast (hds i)⟩), rfl⟩
        · exact ⟨.inr (.inr (j.cast hdq)), rfl⟩
      · rintro ⟨w | (⟨i, j⟩ | j), rfl⟩
        · exact ⟨.inl (w.cast I.toRaw_paramDim.symm), rfl⟩
        · exact ⟨.inr (.inl ⟨i, j.cast (hds i).symm⟩), rfl⟩
        · exact ⟨.inr (.inr (j.cast hdq.symm)), rfl⟩
    exact (isOpenFormulaCode_iff hvar _).2 ⟨I.funFormula f ps' ⟨q, hq'⟩, rfl⟩
  · intro mr hmr ps hps
    obtain ⟨R, hR⟩ := exists_of_mem_sigRelList hmr
    rw [allTupleLists_eq, toRaw_numPieces, List.mem_map] at hps
    obtain ⟨ps', _, rfl⟩ := hps
    obtain ⟨hhas, hcode⟩ := toRaw_lookupRel I R ps'
    rw [← hR]
    refine ⟨hhas, ?_⟩
    rw [hcode]
    have hds : ∀ i, I.toRaw.dimList.getD ((ps' i).cast I.toRaw_numPieces.symm).val 0 =
        I.dim (ps' i) := fun i ↦ list_ofFn_getD_eq I.dim (ps' i)
    have hvar : ∀ e, pRelVars (I.toRaw, List.ofFn fun i ↦ (ps' i).val) e = true ↔
        ∃ x : Fin I.paramDim ⊕ (Σ i : Fin mr.1, Fin (I.dim (ps' i))),
          Encodable.encode x = e := fun e ↦ by
      have hp := pRelVars_iff I.toRaw (fun i ↦ (ps' i).cast I.toRaw_numPieces.symm) e
      change pRelVars (I.toRaw, List.ofFn fun i ↦ (ps' i).val) e = true ↔ _ at hp
      rw [hp]
      constructor
      · rintro ⟨w | ⟨i, j⟩, rfl⟩
        · exact ⟨.inl (w.cast I.toRaw_paramDim), rfl⟩
        · exact ⟨.inr ⟨i, j.cast (hds i)⟩, rfl⟩
      · rintro ⟨w | ⟨i, j⟩, rfl⟩
        · exact ⟨.inl (w.cast I.toRaw_paramDim.symm), rfl⟩
        · exact ⟨.inr ⟨i, j.cast (hds i).symm⟩, rfl⟩
    exact (isOpenFormulaCode_iff hvar _).2 ⟨I.relFormula R ps', rfl⟩

private lemma piecewiseInterp_ext {L L' : Language.{0, 0}}
    {n : ℕ} {pd : ℕ} {d₁ d₂ : Fin n → ℕ} (hd : d₁ = d₂)
    {pf₁ pf₂ : L.BoundedFormula (Fin pd) 0} (hpf : pf₁ = pf₂)
    {df₁ : ∀ p, L.BoundedFormula (Fin pd ⊕ Fin (d₁ p)) 0}
    {df₂ : ∀ p, L.BoundedFormula (Fin pd ⊕ Fin (d₂ p)) 0}
    (hdf : ∀ p, HEq (df₁ p) (df₂ p))
    {ef₁ : ∀ p q, L.BoundedFormula (Fin pd ⊕ (Fin (d₁ p) ⊕ Fin (d₁ q))) 0}
    {ef₂ : ∀ p q, L.BoundedFormula (Fin pd ⊕ (Fin (d₂ p) ⊕ Fin (d₂ q))) 0}
    (hef : ∀ p q, HEq (ef₁ p q) (ef₂ p q))
    {ff₁ : ∀ {m}, L'.Functions m → ∀ (ps : Fin m → Fin n) (q : Fin n),
      L.BoundedFormula (Fin pd ⊕ ((Σ i : Fin m, Fin (d₁ (ps i))) ⊕ Fin (d₁ q))) 0}
    {ff₂ : ∀ {m}, L'.Functions m → ∀ (ps : Fin m → Fin n) (q : Fin n),
      L.BoundedFormula (Fin pd ⊕ ((Σ i : Fin m, Fin (d₂ (ps i))) ⊕ Fin (d₂ q))) 0}
    (hff : ∀ {m} (f : L'.Functions m) ps q, HEq (ff₁ f ps q) (ff₂ f ps q))
    {rf₁ : ∀ {m}, L'.Relations m → ∀ (ps : Fin m → Fin n),
      L.BoundedFormula (Fin pd ⊕ (Σ i : Fin m, Fin (d₁ (ps i)))) 0}
    {rf₂ : ∀ {m}, L'.Relations m → ∀ (ps : Fin m → Fin n),
      L.BoundedFormula (Fin pd ⊕ (Σ i : Fin m, Fin (d₂ (ps i)))) 0}
    (hrf : ∀ {m} (R : L'.Relations m) ps, HEq (rf₁ R ps) (rf₂ R ps)) :
    (PiecewiseInterpretation.mk n d₁ pd pf₁ df₁ ef₁ @ff₁ @rf₁ : L.PiecewiseInterpretation L') =
      PiecewiseInterpretation.mk n d₂ pd pf₂ df₂ ef₂ @ff₂ @rf₂ := by
  subst hd hpf
  have hdf' : df₁ = df₂ := funext fun p ↦ eq_of_heq (hdf p)
  have hef' : ef₁ = ef₂ := funext fun p ↦ funext fun q ↦ eq_of_heq (hef p q)
  have hff' : @ff₁ = @ff₂ := funext fun m ↦ funext fun f ↦ funext fun ps ↦ funext fun q ↦
    eq_of_heq (hff f ps q)
  have hrf' : @rf₁ = @rf₂ := funext fun m ↦ funext fun R ↦ funext fun ps ↦
    eq_of_heq (hrf R ps)
  subst hdf' hef' hff' hrf'; rfl

private lemma heq_of_encode_dim {L : Language.{0, 0}} [ComputableLanguage L]
    {n : ℕ} {d₁ d₂ : Fin n → ℕ} (hd : d₁ = d₂) {F : (Fin n → ℕ) → Type*}
    {eF : ∀ d, Encodable (F d)} {φ₁ : L.BoundedFormula (F d₁) 0}
    {φ₂ : L.BoundedFormula (F d₂) 0}
    (h : @encodeBoundedFormula L _ _ (eF d₁) 0 φ₁ = @encodeBoundedFormula L _ _ (eF d₂) 0 φ₂) :
    HEq φ₁ φ₂ := by
  subst hd
  exact heq_of_eq (encodeBoundedFormula_injective h)

/-- Decoding `I.toRaw` recovers the original `PiecewiseInterpretation` `I` identically. -/
@[simp]
theorem PiecewiseInterpretation.toInterp_toRaw {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') :
    I.toRaw.toInterp I.wellFormed_toRaw = I := by
  let J := I.toRaw.toInterp I.wellFormed_toRaw
  have hd : J.dim = I.dim := funext fun p ↦ list_ofFn_getD_eq I.dim p
  have hpf : J.paramFormula = I.paramFormula := encodeBoundedFormula_injective
    (RawPiecewiseInterp.encode_toInterp_param I.toRaw I.wellFormed_toRaw)
  rcases I with ⟨n, d, pd, pf, df, ef, ff, rf⟩
  refine piecewiseInterp_ext (d₁ := J.dim) (d₂ := d) hd hpf ?_ ?_ ?_ ?_
  · intro p
    have hp' : p.val < n := p.isLt
    have h1 := RawPiecewiseInterp.encode_toInterp_dom
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).wellFormed_toRaw p
    have h2 : (PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw.domCodes.getD p.val 0 =
        encodeBoundedFormula (df p) := by
      simp [toRaw, List.getD_eq_getElem?_getD, hp']; rfl
    exact heq_of_encode_dim (F := fun d' ↦ Fin pd ⊕ Fin (d' p))
      (eF := fun d' ↦ inferInstance) hd (h1.trans h2)
  · intro p q
    have hp' : p.val < n := p.isLt
    have hq' : q.val < n := q.isLt
    have h1 := RawPiecewiseInterp.encode_toInterp_eq
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).wellFormed_toRaw p q
    have h2 : ((PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw.eqTable.getD p.val
        []).getD q.val 0 = encodeBoundedFormula (ef p q) := by
      simp [toRaw, List.getD_eq_getElem?_getD, hp', hq']; rfl
    exact heq_of_encode_dim (F := fun d' ↦ Fin pd ⊕ (Fin (d' p) ⊕ Fin (d' q)))
      (eF := fun d' ↦ inferInstance) hd (h1.trans h2)
  · intro m f ps q
    have h1 := RawPiecewiseInterp.encode_toInterp_fun
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).wellFormed_toRaw f ps q
    have h2 := (toRaw_lookupFun (PiecewiseInterpretation.mk n d pd pf df ef ff rf) f ps q).2
    exact heq_of_encode_dim
      (F := fun d' ↦ Fin pd ⊕ ((Σ i : Fin m, Fin (d' (ps i))) ⊕ Fin (d' q)))
      (eF := fun d' ↦ inferInstance) hd (h1.trans h2)
  · intro m R ps
    have h1 := RawPiecewiseInterp.encode_toInterp_rel
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).toRaw
      (PiecewiseInterpretation.mk n d pd pf df ef ff rf).wellFormed_toRaw R ps
    have h2 := (toRaw_lookupRel (PiecewiseInterpretation.mk n d pd pf df ef ff rf) R ps).2
    exact heq_of_encode_dim
      (F := fun d' ↦ Fin pd ⊕ (Σ i : Fin m, Fin (d' (ps i))))
      (eF := fun d' ↦ inferInstance) hd (h1.trans h2)

end RawPiecewise

/-! ### 2. Atomic Formula-Code Combinators -/

section AtomCodes

/-- Relabeled Gödel code of `domAt` for piece `p`. -/
def RawPiecewiseInterp.domAtCode (r : RawPiecewiseInterp) (p : ℕ) (fpw fpx : ℕ → ℕ) : ℕ :=
  relabelFreeCode (fun v ↦ if v % 2 = 0 then fpw (v / 2) else fpx (v / 2)) (r.domCodes.getD p 0)

/-- Relabeled Gödel code of `eqAt` for pieces `p, q`. -/
def RawPiecewiseInterp.eqAtCode (r : RawPiecewiseInterp) (p q : ℕ) (fpw fpx fqy : ℕ → ℕ) : ℕ :=
  relabelFreeCode
    (fun v ↦ if v % 2 = 0 then fpw (v / 2)
      else if (v / 2) % 2 = 0 then fpx (v / 4) else fqy (v / 4))
    ((r.eqTable.getD p []).getD q 0)

/-- Relabeled Gödel code of `funAt` for function symbol code `fCode` of arity `m`. -/
def RawPiecewiseInterp.funAtCode (r : RawPiecewiseInterp) (m fCode : ℕ) (ps : List ℕ) (q : ℕ)
    (fpw : ℕ → ℕ) (fpx : ℕ → ℕ → ℕ) (fqy : ℕ → ℕ) : ℕ :=
  relabelFreeCode
    (fun v ↦ if v % 2 = 0 then fpw (v / 2)
      else if (v / 2) % 2 = 0 then fpx (v / 4).unpair.1 (v / 4).unpair.2 else fqy (v / 4))
    (r.lookupFunCode m fCode ps q)

/-- Relabeled Gödel code of `relAt` for relation symbol code `rCode` of arity `m`. -/
def RawPiecewiseInterp.relAtCode (r : RawPiecewiseInterp) (m rCode : ℕ) (ps : List ℕ)
    (fpw : ℕ → ℕ) (fpx : ℕ → ℕ → ℕ) : ℕ :=
  relabelFreeCode
    (fun v ↦ if v % 2 = 0 then fpw (v / 2) else fpx (v / 2).unpair.1 (v / 2).unpair.2)
    (r.lookupRelCode m rCode ps)

/-- Gödel code combinator realizing `PiecewiseInterpretation.forallParam`. -/
def RawPiecewiseInterp.forallParamCode (r : RawPiecewiseInterp) (c : ℕ) : ℕ :=
  forallTupleCode r.paramDim (relabelFreeCode (fun w ↦ 2 * w + 1) (impCode r.paramCode c))

/-- Primitive recursiveness of `RawPiecewiseInterp.domAtCode`. -/
theorem RawPiecewiseInterp.primrec_domAtCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fp : α → ℕ} {fpw fpx : α → ℕ → ℕ} (hr : Primrec fr)
    (hp : Primrec fp) (hpw : Primrec₂ fpw) (hpx : Primrec₂ fpx) :
    Primrec fun a ↦ (fr a).domAtCode (fp a) (fpw a) (fpx a) := by
  have hvar : Primrec₂ fun (a : α) (v : ℕ) ↦
      if v % 2 = 0 then fpw a (v / 2) else fpx a (v / 2) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      (hpw.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (hpx.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))).to₂
  exact (primrec₂_relabelFreeCode hvar).comp Primrec.id
    ((Primrec.list_getD 0).comp (RawPiecewiseInterp.primrec_domCodes.comp hr) hp)

/-- Primitive recursiveness of `RawPiecewiseInterp.eqAtCode`. -/
theorem RawPiecewiseInterp.primrec_eqAtCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fp fq : α → ℕ} {fpw fpx fqy : α → ℕ → ℕ} (hr : Primrec fr)
    (hp : Primrec fp) (hq : Primrec fq) (hpw : Primrec₂ fpw) (hpx : Primrec₂ fpx)
    (hqy : Primrec₂ fqy) :
    Primrec fun a ↦ (fr a).eqAtCode (fp a) (fq a) (fpw a) (fpx a) (fqy a) := by
  have hvar : Primrec₂ fun (a : α) (v : ℕ) ↦
      if v % 2 = 0 then fpw a (v / 2)
      else if (v / 2) % 2 = 0 then fpx a (v / 4) else fqy a (v / 4) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      (hpw.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
          (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 2)) (Primrec.const 0))
        (hpx.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 4)))
        (hqy.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))))).to₂
  have hrow :=
    (Primrec.list_getD ([] : List ℕ)).comp (RawPiecewiseInterp.primrec_eqTable.comp hr) hp
  exact (primrec₂_relabelFreeCode hvar).comp Primrec.id ((Primrec.list_getD 0).comp hrow hq)

/-- Primitive recursiveness of `RawPiecewiseInterp.funAtCode`. -/
theorem RawPiecewiseInterp.primrec_funAtCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm ff fq : α → ℕ} {fps : α → List ℕ} {fpw fqy : α → ℕ → ℕ}
    {fpx : α → ℕ → ℕ → ℕ} (hr : Primrec fr) (hm : Primrec fm) (hf : Primrec ff) (hps : Primrec fps)
    (hq : Primrec fq) (hpw : Primrec₂ fpw)
    (hpx : Primrec fun p : (α × ℕ) × ℕ ↦ fpx p.1.1 p.1.2 p.2) (hqy : Primrec₂ fqy) :
    Primrec fun a ↦ (fr a).funAtCode (fm a) (ff a) (fps a) (fq a) (fpw a) (fpx a) (fqy a) := by
  have h4 : Primrec fun p : α × ℕ ↦ (p.2 / 4).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))
  have hvar : Primrec₂ fun (a : α) (v : ℕ) ↦
      if v % 2 = 0 then fpw a (v / 2)
      else if (v / 2) % 2 = 0 then fpx a (v / 4).unpair.1 (v / 4).unpair.2 else fqy a (v / 4) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      (hpw.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
          (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 2)) (Primrec.const 0))
        (hpx.comp ((Primrec.fst.pair (Primrec.fst.comp h4)).pair (Primrec.snd.comp h4)))
        (hqy.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))))).to₂
  exact (primrec₂_relabelFreeCode hvar).comp Primrec.id
    (RawPiecewiseInterp.primrec_lookupFunCode hr hm hf hps hq)

/-- Primitive recursiveness of `RawPiecewiseInterp.relAtCode`. -/
theorem RawPiecewiseInterp.primrec_relAtCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm frc : α → ℕ} {fps : α → List ℕ} {fpw : α → ℕ → ℕ}
    {fpx : α → ℕ → ℕ → ℕ} (hr : Primrec fr) (hm : Primrec fm) (hrc : Primrec frc)
    (hps : Primrec fps) (hpw : Primrec₂ fpw)
    (hpx : Primrec fun p : (α × ℕ) × ℕ ↦ fpx p.1.1 p.1.2 p.2) :
    Primrec fun a ↦ (fr a).relAtCode (fm a) (frc a) (fps a) (fpw a) (fpx a) := by
  have h2 : Primrec fun p : α × ℕ ↦ (p.2 / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))
  have hvar : Primrec₂ fun (a : α) (v : ℕ) ↦
      if v % 2 = 0 then fpw a (v / 2) else fpx a (v / 2).unpair.1 (v / 2).unpair.2 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      (hpw.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (hpx.comp ((Primrec.fst.pair (Primrec.fst.comp h2)).pair (Primrec.snd.comp h2)))).to₂
  exact (primrec₂_relabelFreeCode hvar).comp Primrec.id
    (RawPiecewiseInterp.primrec_lookupRelCode hr hm hrc hps)

/-- `RawPiecewiseInterp.forallParamCode` is binary primitive recursive. -/
theorem RawPiecewiseInterp.primrec₂_forallParamCode :
    Primrec₂ RawPiecewiseInterp.forallParamCode :=
  (primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec_paramDim.comp Primrec.fst)
    ((primrec₂_relabelFreeCode (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂).comp Primrec.fst
      (primrec₂_impCode.comp (RawPiecewiseInterp.primrec_paramCode.comp Primrec.fst)
        Primrec.snd))).to₂

/-- Correctness of `domAtCode` with respect to `(r.toInterp hr).domAt`. -/
theorem RawPiecewiseInterp.domAtCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {γ : Type*} [Encodable γ]
    (pw : Fin (r.toInterp hr).paramDim → γ) (p : Fin (r.toInterp hr).numPieces)
    (px : Fin ((r.toInterp hr).dim p) → γ) {fpw fpx : ℕ → ℕ}
    (hpw : ∀ w : Fin (r.toInterp hr).paramDim, fpw w.val = Encodable.encode (pw w))
    (hpx : ∀ j : Fin ((r.toInterp hr).dim p), fpx j.val = Encodable.encode (px j)) :
    r.domAtCode p.val fpw fpx = encodeBoundedFormula ((r.toInterp hr).domAt pw p px) := by
  rw [domAtCode, ← encode_toInterp_dom r hr p, PiecewiseInterpretation.domAt_def]
  refine relabelFreeCode_encode ?_ ((r.toInterp hr).domFormula p)
  rintro (w | j)
  · change (if (2 * w.val) % 2 = 0 then fpw (2 * w.val / 2) else _) = _
    have h0 : (2 * w.val) % 2 = 0 := by omega
    have h1 : (2 * w.val) / 2 = w.val := by omega
    rw [ite_eq_left h0, h1, hpw w]; rfl
  · change (if (2 * j.val + 1) % 2 = 0 then _ else fpx ((2 * j.val + 1) / 2)) = _
    have h0 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have h1 : (2 * j.val + 1) / 2 = j.val := by omega
    rw [ite_eq_right h0, h1, hpx j]; rfl

/-- Correctness of `eqAtCode` with respect to `(r.toInterp hr).eqAt`. -/
theorem RawPiecewiseInterp.eqAtCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {γ : Type*} [Encodable γ]
    (pw : Fin (r.toInterp hr).paramDim → γ) (p q : Fin (r.toInterp hr).numPieces)
    (px : Fin ((r.toInterp hr).dim p) → γ) (qy : Fin ((r.toInterp hr).dim q) → γ)
    {fpw fpx fqy : ℕ → ℕ}
    (hpw : ∀ w : Fin (r.toInterp hr).paramDim, fpw w.val = Encodable.encode (pw w))
    (hpx : ∀ j : Fin ((r.toInterp hr).dim p), fpx j.val = Encodable.encode (px j))
    (hqy : ∀ j : Fin ((r.toInterp hr).dim q), fqy j.val = Encodable.encode (qy j)) :
    r.eqAtCode p.val q.val fpw fpx fqy =
      encodeBoundedFormula ((r.toInterp hr).eqAt pw p q px qy) := by
  rw [eqAtCode, ← encode_toInterp_eq r hr p q, PiecewiseInterpretation.eqAt_def]
  refine relabelFreeCode_encode ?_ ((r.toInterp hr).eqFormula p q)
  rintro (w | (j | j))
  · change (if (2 * w.val) % 2 = 0 then fpw (2 * w.val / 2) else _) = _
    have h0 : (2 * w.val) % 2 = 0 := by omega
    have h1 : (2 * w.val) / 2 = w.val := by omega
    rw [ite_eq_left h0, h1, hpw w]; rfl
  · change (if (2 * (2 * j.val) + 1) % 2 = 0 then _ else
      if ((2 * (2 * j.val) + 1) / 2) % 2 = 0 then fpx ((2 * (2 * j.val) + 1) / 4) else _) = _
    have h0 : (2 * (2 * j.val) + 1) % 2 ≠ 0 := by omega
    have h1 : ((2 * (2 * j.val) + 1) / 2) % 2 = 0 := by omega
    have h2 : (2 * (2 * j.val) + 1) / 4 = j.val := by omega
    rw [ite_eq_right h0, ite_eq_left h1, h2, hpx j]; rfl
  · change (if (2 * (2 * j.val + 1) + 1) % 2 = 0 then _ else
      if ((2 * (2 * j.val + 1) + 1) / 2) % 2 = 0 then _ else fqy ((2 * (2 * j.val + 1) + 1) / 4))
      = _
    have h0 : (2 * (2 * j.val + 1) + 1) % 2 ≠ 0 := by omega
    have h1 : ((2 * (2 * j.val + 1) + 1) / 2) % 2 ≠ 0 := by omega
    have h2 : (2 * (2 * j.val + 1) + 1) / 4 = j.val := by omega
    rw [ite_eq_right h0, ite_eq_right h1, h2, hqy j]; rfl

/-- Correctness of `funAtCode` with respect to `(r.toInterp hr).funAt`. -/
theorem RawPiecewiseInterp.funAtCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {γ : Type*} [Encodable γ]
    (pw : Fin (r.toInterp hr).paramDim → γ) {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces) (q : Fin (r.toInterp hr).numPieces)
    (px : ∀ i : Fin m, Fin ((r.toInterp hr).dim (ps i)) → γ)
    (qy : Fin ((r.toInterp hr).dim q) → γ) {fpw fqy : ℕ → ℕ} {fpx : ℕ → ℕ → ℕ}
    (hpw : ∀ w : Fin (r.toInterp hr).paramDim, fpw w.val = Encodable.encode (pw w))
    (hpx : ∀ (i : Fin m) (j : Fin ((r.toInterp hr).dim (ps i))),
      fpx i.val j.val = Encodable.encode (px i j))
    (hqy : ∀ j : Fin ((r.toInterp hr).dim q), fqy j.val = Encodable.encode (qy j)) :
    r.funAtCode m (ComputableLanguage.encodeFunc f) (List.ofFn fun i ↦ (ps i).val) q.val
        fpw fpx fqy =
      encodeBoundedFormula ((r.toInterp hr).funAt pw f ps q px qy) := by
  rw [funAtCode, ← encode_toInterp_fun r hr f ps q, PiecewiseInterpretation.funAt_def]
  refine relabelFreeCode_encode ?_ ((r.toInterp hr).funFormula f ps q)
  rintro (w | (⟨i, j⟩ | j))
  · change (if (2 * w.val) % 2 = 0 then fpw (2 * w.val / 2) else _) = _
    have h0 : (2 * w.val) % 2 = 0 := by omega
    have h1 : (2 * w.val) / 2 = w.val := by omega
    rw [ite_eq_left h0, h1, hpw w]; rfl
  · change (if (2 * (2 * Nat.pair i.val j.val) + 1) % 2 = 0 then _ else
      if ((2 * (2 * Nat.pair i.val j.val) + 1) / 2) % 2 = 0 then
        fpx ((2 * (2 * Nat.pair i.val j.val) + 1) / 4).unpair.1
          ((2 * (2 * Nat.pair i.val j.val) + 1) / 4).unpair.2 else _) = _
    have h0 : (2 * (2 * Nat.pair i.val j.val) + 1) % 2 ≠ 0 := by omega
    have h1 : ((2 * (2 * Nat.pair i.val j.val) + 1) / 2) % 2 = 0 := by omega
    have h2 : (2 * (2 * Nat.pair i.val j.val) + 1) / 4 = Nat.pair i.val j.val := by omega
    rw [ite_eq_right h0, ite_eq_left h1, h2, Nat.unpair_pair, hpx i j]; rfl
  · change (if (2 * (2 * j.val + 1) + 1) % 2 = 0 then _ else
      if ((2 * (2 * j.val + 1) + 1) / 2) % 2 = 0 then _ else fqy ((2 * (2 * j.val + 1) + 1) / 4))
      = _
    have h0 : (2 * (2 * j.val + 1) + 1) % 2 ≠ 0 := by omega
    have h1 : ((2 * (2 * j.val + 1) + 1) / 2) % 2 ≠ 0 := by omega
    have h2 : (2 * (2 * j.val + 1) + 1) / 4 = j.val := by omega
    rw [ite_eq_right h0, ite_eq_right h1, h2, hqy j]; rfl

/-- Correctness of `relAtCode` with respect to `(r.toInterp hr).relAt`. -/
theorem RawPiecewiseInterp.relAtCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {γ : Type*} [Encodable γ]
    (pw : Fin (r.toInterp hr).paramDim → γ) {m : ℕ} (R : L'.Relations m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces)
    (px : ∀ i : Fin m, Fin ((r.toInterp hr).dim (ps i)) → γ)
    {fpw : ℕ → ℕ} {fpx : ℕ → ℕ → ℕ}
    (hpw : ∀ w : Fin (r.toInterp hr).paramDim, fpw w.val = Encodable.encode (pw w))
    (hpx : ∀ (i : Fin m) (j : Fin ((r.toInterp hr).dim (ps i))),
      fpx i.val j.val = Encodable.encode (px i j)) :
    r.relAtCode m (ComputableLanguage.encodeRel R) (List.ofFn fun i ↦ (ps i).val) fpw fpx =
      encodeBoundedFormula ((r.toInterp hr).relAt pw R ps px) := by
  rw [relAtCode, ← encode_toInterp_rel r hr R ps, PiecewiseInterpretation.relAt_def]
  refine relabelFreeCode_encode ?_ ((r.toInterp hr).relFormula R ps)
  rintro (w | ⟨i, j⟩)
  · change (if (2 * w.val) % 2 = 0 then fpw (2 * w.val / 2) else _) = _
    have h0 : (2 * w.val) % 2 = 0 := by omega
    have h1 : (2 * w.val) / 2 = w.val := by omega
    rw [ite_eq_left h0, h1, hpw w]; rfl
  · change (if (2 * Nat.pair i.val j.val + 1) % 2 = 0 then _ else
      fpx ((2 * Nat.pair i.val j.val + 1) / 2).unpair.1
        ((2 * Nat.pair i.val j.val + 1) / 2).unpair.2) = _
    have h0 : (2 * Nat.pair i.val j.val + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * Nat.pair i.val j.val + 1) / 2 = Nat.pair i.val j.val := by omega
    rw [ite_eq_right h0, h2, Nat.unpair_pair, hpx i j]; rfl

/-- Correctness of `forallParamCode` with respect to `(r.toInterp hr).forallParam`. -/
theorem RawPiecewiseInterp.forallParamCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L')
    (φ : L.BoundedFormula (Fin (r.toInterp hr).paramDim) 0) :
    r.forallParamCode (encodeBoundedFormula φ) =
      encodeSentence ((r.toInterp hr).forallParam φ) := by
  rw [forallParamCode, PiecewiseInterpretation.forallParam_def, encodeSentence_def,
    encodeFormula_def, ← encode_toInterp_param r hr, ← toInterp_paramDim r hr]
  have h1 : impCode (encodeBoundedFormula (r.toInterp hr).paramFormula) (encodeBoundedFormula φ) =
      encodeBoundedFormula ((r.toInterp hr).paramFormula ⟹ φ) := rfl
  rw [h1, relabelFreeCode_encode (g := (Sum.inr : _ → Empty ⊕ _)) (fun _ ↦ rfl),
    forallTupleCode_encode]

end AtomCodes

end FirstOrder.Language
