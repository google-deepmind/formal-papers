module

public import PaperLib.ModelTheory.SequentialTheory.Hierarchy

/-!
# Effective Gödel Coding for Bounded-Quantifier Formula Hierarchies

This module constructs primitive recursive Gödel-code evaluators and `ComputablePred` sentence-code
recognizers for bounded-quantifier syntactic hierarchies on `FirstOrder.Language.BoundedFormula`
introduced in `PaperLib.ModelTheory.SequentialTheory.Hierarchy`:

1. **Arithmetical hierarchy $\Sigma_n / \Pi_n$ over $\Delta_0$**: binary primitive recursive
   `arithDepthCode`, `arithSigmaDepthCode`, `arithPiDepthCode` recognizing bounded quantifiers
   `bdAllLe` and `bdExLe` at every bound-variable scope `k`, soundness theorem
   `arithDepthCode_encodeBoundedFormula`, and sentence-code computability theorems
   `computablePred_isArithSigma_codes_of`, `computablePred_isArithPi_codes_of`,
   `computablePred_isArithSigma_codes`, and `computablePred_isArithPi_codes`.
2. **Lévy hierarchy $\Sigma_n^{\mathrm{Levy}} / \Pi_n^{\mathrm{Levy}}$ over
   $\Delta_0^{\mathrm{Levy}}$**: binary primitive recursive `levyDepthCode`, `levySigmaDepthCode`,
   `levyPiDepthCode` recognizing `bdAllMem` at bound-variable scope `k`, soundness theorem
   `levyDepthCode_encodeBoundedFormula`, and sentence-code computability theorems
   `computablePred_isLevySigma_codes` and `computablePred_isLevyPi_codes`.
3. **Nontrivial Gödel-code separation witnesses**: level-by-level positive and negative sentence
   code witnesses `exists_mem_and_notMem_isSigmaStar_codes`,
   `exists_mem_and_notMem_isArithSigma_codes`, and `exists_mem_and_notMem_isLevySigma_codes` on
   `ℕ`.

## Main declarations

- `FirstOrder.Language.arithDepthCode`, `FirstOrder.Language.arithSigmaDepthCode`,
  `FirstOrder.Language.arithPiDepthCode`, `FirstOrder.Language.primrec₂_arithDepthCode`,
  `FirstOrder.Language.arithDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.arithSigmaDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.arithPiDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.computablePred_isArithSigma_codes_of`,
  `FirstOrder.Language.computablePred_isArithPi_codes_of`,
  `FirstOrder.Language.computablePred_isArithSigma_codes`,
  `FirstOrder.Language.computablePred_isArithPi_codes`: primitive recursive evaluators and
  computable sentence-code sets for the arithmetical hierarchy over `IsOrderDelta0`.
- `FirstOrder.Language.levyDepthCode`, `FirstOrder.Language.levySigmaDepthCode`,
  `FirstOrder.Language.levyPiDepthCode`, `FirstOrder.Language.primrec₂_levyDepthCode`,
  `FirstOrder.Language.levyDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.levySigmaDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.levyPiDepthCode_encodeBoundedFormula`,
  `FirstOrder.Language.computablePred_isLevySigma_codes`,
  `FirstOrder.Language.computablePred_isLevyPi_codes`: primitive recursive evaluators and
  computable sentence-code sets for the Lévy hierarchy on `Language.setTheory`.
- `FirstOrder.Language.exists_mem_and_notMem_isSigmaStar_codes`,
  `FirstOrder.Language.exists_mem_and_notMem_isArithSigma_codes`,
  `FirstOrder.Language.exists_mem_and_notMem_isLevySigma_codes`: strict sentence-code separation
  witnesses across every level `n : ℕ`.
-/

namespace FirstOrder.Language

open FirstOrder

section BoundedDepthCoding

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b ↦ by dsimp; split_ifs with h <;> simp [Nat.max_def, h]

private lemma primrec_unpair1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair

private lemma primrec_unpair2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair

private lemma primrec_if_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ if c a then f a else g a :=
  Primrec.ite (Primrec.eq.comp hc (Primrec.const true)) hf hg

private lemma list_getD_range_map {α : Type*} (f : ℕ → α) (d : α) (c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]

private lemma foldl_and_eq_true {α : Type*} (l : List α) (p : α → Bool) (b : Bool) :
    l.foldl (fun acc x ↦ acc && p x) b = true ↔ b = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

private lemma primrec_tableRec {β : Type*} [Primcodable β]
    (step : ℕ → ℕ → ℕ → List (List β) → β)
    (hstep : Primrec fun q : (ℕ × ℕ) × (ℕ × List (List β)) ↦ step q.1.1 q.1.2 q.2.1 q.2.2)
    (f : ℕ × ℕ → ℕ → List β)
    (hf : ∀ k₀ M c, f (k₀, M) c = (List.range (M + 1)).map fun j ↦
      step k₀ j c ((List.range c).map (f (k₀, M)))) : Primrec₂ f := by
  let P := (ℕ × ℕ) × List (List β)
  have hdom : Primrec fun p : P ↦ List.range (p.1.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ))))
  have harg : Primrec fun q : P × ℕ ↦
      ((q.1.1.1, q.2), (q.1.2.length, q.1.2)) :=
    ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := P)))).pair Primrec.snd).pair
      (((Primrec.list_length (α := List β)).comp (Primrec.snd.comp (Primrec.fst (α := P)))).pair
        (Primrec.snd.comp (Primrec.fst (α := P))))
  have hrec : Primrec₂ fun (p : ℕ × ℕ) (hist : List (List β)) ↦
      some ((List.range (p.2 + 1)).map fun j ↦ step p.1 j hist.length hist) :=
    (Primrec.option_some.comp (Primrec.list_map hdom (hstep.comp harg).to₂)).to₂
  refine Primrec.nat_strong_rec f hrec fun ⟨k₀, M⟩ c ↦ ?_
  simp only [List.length_map, List.length_range, Option.some.injEq]; exact (hf k₀ M c).symm

private def termBoundedStep (k c : ℕ) (hist : List Bool) : Bool :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 % 2 = 1 then decide (c.unpair.2 / 2 < k) else true
  | 1 => (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2).foldl
      (fun acc x ↦ acc && hist.getD x false) true
  | _ => false

private lemma primrec_termBoundedStep :
    Primrec fun q : (ℕ × ℕ) × List Bool ↦ termBoundedStep q.1.1 q.1.2 q.2 := by
  let Q := (ℕ × ℕ) × List Bool
  have hk := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool))
  have hc := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool))
  have hhist := Primrec.snd (α := ℕ × ℕ) (β := List Bool)
  have htag := primrec_unpair1.comp hc; have hbody := primrec_unpair2.comp hc
  have hvar := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2))
    (Primrec.const 1)) (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hbody (Primrec.const 2))
      hk) (Primrec.const true)
  have hl := (Primrec.ofNat (List ℕ)).comp
    (primrec_unpair2.comp (primrec_unpair2.comp hbody))
  have hfold := Primrec.list_foldl (α := Q) (β := ℕ) (σ := Bool) hl (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd (α := Q) (β := Bool × ℕ)))
      ((Primrec.list_getD false).comp (hhist.comp (Primrec.fst (α := Q)))
        (Primrec.snd.comp (Primrec.snd (α := Q) (β := Bool × ℕ))))).to₂
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfold (Primrec.const false))).of_eq
    fun q ↦ by rcases h : q.1.2.unpair.1 with _ | _ | _ <;> simp [termBoundedStep, h]

private def termBoundedCode (k c : ℕ) : Bool :=
  termBoundedStep k c ((List.range c).attach.map fun y ↦ termBoundedCode k y.val)
termination_by c
decreasing_by exact List.mem_range.mp y.property

private lemma termBoundedCode_eq (k c : ℕ) :
    termBoundedCode k c = termBoundedStep k c ((List.range c).map (termBoundedCode k)) := by
  conv_lhs => rw [termBoundedCode]; simp

private lemma primrec₂_termBoundedCode : Primrec₂ termBoundedCode := by
  have hstep : Primrec₂ fun (k : ℕ) (hist : List Bool) ↦
      some (termBoundedStep k hist.length hist) :=
    (Primrec.option_some.comp (primrec_termBoundedStep.comp
      ((Primrec.fst.pair ((Primrec.list_length (α := Bool)).comp Primrec.snd)).pair
        Primrec.snd))).to₂
  refine Primrec.nat_strong_rec termBoundedCode hstep fun k c ↦ ?_
  simp only [List.length_map, List.length_range, ← termBoundedCode_eq]

private lemma termBoundedCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (t : L.Term (α ⊕ Fin (k + 1))) :
    termBoundedCode k (encodeTerm t) = true ↔
      ∃ t₀ : L.Term (α ⊕ Fin k), t₀.relabel (Sum.map id Fin.castSucc) = t := by
  induction t with
  | var x =>
    rcases x with a | i
    · rw [termBoundedCode_eq, termBoundedStep, encodeTerm_var, varCode_def, Nat.unpair_pair]
      have he : Encodable.encode (Sum.inl a : α ⊕ Fin (k + 1)) % 2 = 0 := by
        change (2 * Encodable.encode a) % 2 = 0; omega
      simp only [he, zero_ne_one, ↓reduceIte, true_iff]; exact ⟨Term.var (Sum.inl a), rfl⟩
    · rw [termBoundedCode_eq, termBoundedStep, encodeTerm_var, varCode_def, Nat.unpair_pair]
      have ho : Encodable.encode (Sum.inr i : α ⊕ Fin (k + 1)) = 2 * i.val + 1 := rfl
      simp only [ho, Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
        show (2 * i.val + 1) / 2 = i.val by omega, decide_eq_true_eq]
      refine ⟨fun h ↦ ⟨Term.var (Sum.inr ⟨i.val, h⟩), rfl⟩, fun ⟨t₀, ht₀⟩ ↦ ?_⟩
      cases t₀ with
      | var y =>
        rcases y with _ | j
        · cases ht₀
        · simp only [Term.relabel, Sum.map_inr, Term.var.injEq, Sum.inr.injEq] at ht₀
          rw [← ht₀]; exact j.isLt
      | func _ _ => cases ht₀
  | @func l f ts ih =>
    have hlt (i : Fin l) : encodeTerm (ts i) < Nat.pair 1 (Nat.pair l (Nat.pair
        (ComputableLanguage.encodeFunc f)
        (Encodable.encode (List.ofFn fun j ↦ encodeTerm (ts j))))) := by
      have hm : encodeTerm (ts i) ∈ List.ofFn (fun j ↦ encodeTerm (ts j)) :=
        List.mem_ofFn.2 ⟨i, rfl⟩
      simpa [funcCode_def] using
        lt_funcCode_of_mem (n := l) (f := ComputableLanguage.encodeFunc f) hm
    rw [termBoundedCode_eq, termBoundedStep, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, foldl_and_eq_true,
      true_and, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, list_getD_range_map]
    refine ⟨fun h ↦ ?_, fun ⟨t₀, ht₀⟩ i ↦ ?_⟩
    · have h' : ∀ i, ∃ t₀ : L.Term (α ⊕ Fin k),
          t₀.relabel (Sum.map id Fin.castSucc) = ts i :=
        fun i ↦ (ih i).1 (by simpa [hlt i] using h i)
      exact ⟨Term.func f (fun i ↦ Classical.choose (h' i)),
        congrArg (Term.func f) (funext fun i ↦ Classical.choose_spec (h' i))⟩
    · cases t₀ with
      | var _ => cases ht₀
      | func g us => cases ht₀; simp only [hlt i, ↓reduceIte]; exact (ih i).2 ⟨us i, rfl⟩

private def isBdAtomCode (relTag k c : ℕ) : Bool :=
  let l := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
  decide (c.unpair.1 = 2) && decide (c.unpair.2.unpair.1 = 2) &&
    decide (c.unpair.2.unpair.2.unpair.1 = relTag) && decide (l.length = 2) &&
    decide (l.getD 0 0 = varCode (2 * k + 1)) && termBoundedCode k (l.getD 1 0)

private lemma primrec₂_isBdAtomCode (relTag : ℕ) : Primrec₂ (isBdAtomCode relTag) := by
  have hl : Primrec fun p : ℕ × ℕ ↦
      Denumerable.ofNat (List ℕ) p.2.unpair.2.unpair.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpair2.comp (primrec_unpair2.comp
      (primrec_unpair2.comp Primrec.snd)))
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (primrec_unpair1.comp Primrec.snd) (Primrec.const 2))
    (Primrec.eq.decide.comp (primrec_unpair1.comp (primrec_unpair2.comp Primrec.snd))
      (Primrec.const 2)))
    (Primrec.eq.decide.comp (primrec_unpair1.comp (primrec_unpair2.comp
      (primrec_unpair2.comp Primrec.snd))) (Primrec.const relTag)))
    (Primrec.eq.decide.comp ((Primrec.list_length (α := ℕ)).comp hl) (Primrec.const 2)))
    (Primrec.eq.decide.comp ((Primrec.list_getD 0).comp hl (Primrec.const 0))
      (primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp
        (Primrec.const 2) Primrec.fst)))))
    (primrec₂_termBoundedCode.comp Primrec.fst
      ((Primrec.list_getD 0).comp hl (Primrec.const 1)))).to₂

private lemma isBdAtomCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (R₀ : L.Relations 2) (φ : L.BoundedFormula α (k + 1)) :
    isBdAtomCode (ComputableLanguage.encodeRel R₀) k (encodeBoundedFormula φ) = true ↔
      ∃ t : L.Term (α ⊕ Fin k),
        φ = BoundedFormula.rel R₀ ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] := by
  have hlast : encodeTerm (&(Fin.last k) : L.Term (α ⊕ Fin (k + 1))) = varCode (2 * k + 1) := by
    change encodeTerm (Term.var (Sum.inr (Fin.last k))) = varCode (2 * k + 1)
    rw [encodeTerm_var]; rfl
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · cases φ with
    | falsum | equal _ _ | imp _ _ | all _ =>
      simp [isBdAtomCode, falsumCode_def, equalCode_def, impCode_def, allCode_def] at h
    | @rel _ l R ts =>
      simp only [isBdAtomCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair,
        Denumerable.ofNat_encode, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨_, rfl⟩, hR⟩, _⟩, h0⟩, h1⟩ := h
      obtain rfl : R = R₀ := ComputableLanguage.encodeRel_injective hR
      have hv0 : ts 0 = &(Fin.last k) := encodeTerm_injective (by simpa [← hlast] using h0)
      obtain ⟨t, ht⟩ := (termBoundedCode_encodeTerm (ts 1)).1 (by simpa using h1)
      have hts : ts = ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] :=
        funext fun i ↦ by fin_cases i <;> simp [hv0, ht]
      exact ⟨t, by rw [hts]⟩
  · subst ht
    have h1 := (termBoundedCode_encodeTerm (t.relabel (Sum.map id Fin.castSucc))).2 ⟨t, rfl⟩
    have hfin : Encodable.encode (Fin.last k) = k := rfl
    simp [isBdAtomCode, encodeBoundedFormula_rel, relCode_def, hfin, h1]

private def extractBdAllBody (relTag k b : ℕ) : Option ℕ :=
  let atm := b.unpair.2.unpair.1; let d := b.unpair.2.unpair.2
  if decide (b = impCode atm d) && isBdAtomCode relTag k atm then some d else none

private lemma primrec₂_extractBdAllBody (relTag : ℕ) : Primrec₂ (extractBdAllBody relTag) := by
  have hatm := primrec_unpair1.comp (primrec_unpair2.comp (Primrec.snd (α := ℕ) (β := ℕ)))
  have hd := primrec_unpair2.comp (primrec_unpair2.comp (Primrec.snd (α := ℕ) (β := ℕ)))
  exact (primrec_if_bool (Primrec.and.comp
      (Primrec.eq.decide.comp Primrec.snd (primrec₂_impCode.comp hatm hd))
      ((primrec₂_isBdAtomCode relTag).comp Primrec.fst hatm))
    (Primrec.option_some.comp hd) (Primrec.const none)).to₂

private lemma lt_of_extractBdAllBody {relTag k b d : ℕ}
    (h : extractBdAllBody relTag k b = some d) : d < b := by
  unfold extractBdAllBody at h; dsimp only at h; split_ifs at h with hc
  have hb : b = impCode b.unpair.2.unpair.1 b.unpair.2.unpair.2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  cases h; have hlt := lt_impCode_right b.unpair.2.unpair.1 b.unpair.2.unpair.2; omega

private lemma extractBdAllBody_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (R₀ : L.Relations 2) (φ : L.BoundedFormula α (k + 1))
    {d : ℕ} :
    extractBdAllBody (ComputableLanguage.encodeRel R₀) k (encodeBoundedFormula φ) = some d ↔
      ∃ (t : L.Term (α ⊕ Fin k)) (ψ : L.BoundedFormula α (k + 1)),
        φ = (BoundedFormula.rel R₀ ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)]).imp ψ ∧
          encodeBoundedFormula ψ = d := by
  cases φ with
  | falsum | equal _ _ | rel _ _ | all _ =>
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h, _⟩ ↦ by cases h⟩
    unfold extractBdAllBody at h; dsimp only at h; split_ifs at h with hc
    have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
    simp [falsumCode_def, equalCode_def, relCode_def, allCode_def, impCode_def] at hb
  | imp φ₁ φ₂ =>
    unfold extractBdAllBody
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair, decide_true, Bool.true_and]
    split_ifs with h
    · obtain ⟨t, rfl⟩ := (isBdAtomCode_encodeBoundedFormula R₀ φ₁).1 h
      refine ⟨fun hd ↦ ⟨t, φ₂, rfl, Option.some.inj hd⟩, fun ⟨_, _, hψ, hd⟩ ↦ ?_⟩
      simp only [BoundedFormula.imp.injEq] at hψ; exact hψ.2 ▸ hd ▸ rfl
    · refine ⟨fun hc ↦ ?_, fun ⟨t, _, hψ, _⟩ ↦ False.elim (h ?_)⟩
      · cases hc
      · simp only [BoundedFormula.imp.injEq] at hψ
        exact (isBdAtomCode_encodeBoundedFormula R₀ φ₁).2 ⟨t, hψ.1⟩

@[irreducible] private def bdExParts (c : ℕ) : ℕ × ℕ :=
  let core := c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1.unpair.2.unpair.1.unpair.2
  (core.unpair.1, core.unpair.2.unpair.2.unpair.1)

private lemma bdExParts_def (c : ℕ) :
    bdExParts c =
      let core := c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1.unpair.2.unpair.1.unpair.2
      (core.unpair.1, core.unpair.2.unpair.2.unpair.1) := by
  unfold bdExParts; rfl

private lemma primrec_bdExParts : Primrec bdExParts := by
  have hcore := primrec_unpair2.comp (primrec_unpair1.comp (primrec_unpair2.comp
    (primrec_unpair1.comp (primrec_unpair2.comp (primrec_unpair2.comp
      (primrec_unpair1.comp (primrec_unpair2.comp Primrec.id)))))))
  exact ((primrec_unpair1.comp hcore).pair
    (primrec_unpair1.comp (primrec_unpair2.comp (primrec_unpair2.comp hcore)))).of_eq
    fun c ↦ (bdExParts_def c).symm

private lemma bdExParts_exCode_andCode (a d : ℕ) : bdExParts (exCode (andCode a d)) = (a, d) := by
  rw [bdExParts_def]
  simp only [exCode_def, andCode_def, negCode_def, allCode_def, impCode_def, Nat.unpair_pair]

private def extractBdExCode (relTag k c : ℕ) : Option ℕ :=
  let p := bdExParts c
  if decide (c = exCode (andCode p.1 p.2)) && isBdAtomCode relTag k p.1 then some p.2 else none

private lemma primrec₂_extractBdExCode (relTag : ℕ) : Primrec₂ (extractBdExCode relTag) := by
  have hp := primrec_bdExParts.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have ha := Primrec.fst.comp hp; have hd := Primrec.snd.comp hp
  exact (primrec_if_bool (Primrec.and.comp
      (Primrec.eq.decide.comp Primrec.snd (primrec_exCode.comp (primrec₂_andCode.comp ha hd)))
      ((primrec₂_isBdAtomCode relTag).comp Primrec.fst ha))
    (Primrec.option_some.comp hd) (Primrec.const none)).to₂

private lemma lt_exCode_andCode (a d : ℕ) : d < exCode (andCode a d) :=
  (((lt_impCode_left d falsumCode).trans (lt_impCode_right _ _)).trans
    (lt_impCode_left _ _)).trans
    (((lt_impCode_left _ falsumCode).trans (lt_allCode _)).trans (lt_impCode_left _ _))

private lemma lt_of_extractBdExCode {relTag k c d : ℕ} (h : extractBdExCode relTag k c = some d) :
    d < c := by
  unfold extractBdExCode at h; dsimp only at h; split_ifs at h with hc
  have hEq := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  cases h; have hlt := lt_exCode_andCode (bdExParts c).1 (bdExParts c).2; omega

private lemma extractBdExCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsOrdered] {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α k) {d : ℕ} :
    extractBdExCode (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) k
        (encodeBoundedFormula φ) = some d ↔
      ∃ (t : L.Term (α ⊕ Fin k)) (ψ : L.BoundedFormula α (k + 1)),
        φ = BoundedFormula.bdExLe t ψ ∧ encodeBoundedFormula ψ = d := by
  unfold extractBdExCode; dsimp only
  refine ⟨fun h ↦ ?_, ?_⟩
  · split_ifs at h with hc
    have hEq := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
    have hatm := (Bool.and_eq_true_iff.mp hc).2
    cases h
    set p := bdExParts (encodeBoundedFormula φ)
    have hbot : ∀ {m : ℕ} {θ : L.BoundedFormula α m},
        encodeBoundedFormula θ = falsumCode → θ = ⊥ := fun h0 ↦
      encodeBoundedFormula_injective (h0.trans (encodeBoundedFormula_bot (L := L)).symm)
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ =>
      simp [falsumCode_def, equalCode_def, relCode_def, allCode_def, exCode_def, negCode_def,
        impCode_def] at hEq
    | imp φ₁ φ₂ =>
      simp only [encodeBoundedFormula_imp, exCode_def, negCode_def, impCode_def,
        Nat.pair_eq_pair, true_and] at hEq
      rcases hEq with ⟨hEq, h0⟩; obtain rfl := hbot h0
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | imp _ _ =>
        simp [allCode_def, falsumCode_def, equalCode_def, relCode_def, impCode_def] at hEq
      | all θ₁ =>
        simp only [encodeBoundedFormula_all, allCode_def, Nat.pair_eq_pair, true_and] at hEq
        cases θ₁ with
        | falsum | equal _ _ | rel _ _ | all _ =>
          simp [falsumCode_def, equalCode_def, relCode_def, allCode_def] at hEq
        | imp θ₂ θ₃ =>
          simp only [encodeBoundedFormula_imp, impCode_def, Nat.pair_eq_pair, true_and] at hEq
          rcases hEq with ⟨hEq, h0⟩; obtain rfl := hbot h0
          cases θ₂ with
          | falsum | equal _ _ | rel _ _ | all _ =>
            simp [andCode_def, negCode_def, impCode_def, falsumCode_def, equalCode_def,
              relCode_def, allCode_def] at hEq
          | imp θ₄ θ₅ =>
            simp only [andCode_def, negCode_def, encodeBoundedFormula_imp, impCode_def,
              Nat.pair_eq_pair, true_and] at hEq
            rcases hEq with ⟨hEq, h0⟩; obtain rfl := hbot h0
            cases θ₄ with
            | falsum | equal _ _ | rel _ _ | all _ =>
              simp [falsumCode_def, equalCode_def, relCode_def, allCode_def] at hEq
            | imp θa θb =>
              simp only [encodeBoundedFormula_imp, impCode_def, Nat.pair_eq_pair, true_and] at hEq
              rcases hEq with ⟨ha, hEq⟩
              cases θb with
              | falsum | equal _ _ | rel _ _ | all _ =>
                simp [falsumCode_def, equalCode_def, relCode_def, allCode_def] at hEq
              | imp ψ θf =>
                simp only [encodeBoundedFormula_imp, impCode_def, Nat.pair_eq_pair,
                  true_and] at hEq
                rcases hEq with ⟨hd, h0⟩; obtain rfl := hbot h0
                obtain ⟨t, rfl⟩ := (isBdAtomCode_encodeBoundedFormula leSymb θa).1 (ha ▸ hatm)
                exact ⟨t, ψ, rfl, hd⟩
  · rintro ⟨t, ψ, rfl, rfl⟩
    let relAtm : L.BoundedFormula α (k + 1) :=
      (Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))
    have ha := (isBdAtomCode_encodeBoundedFormula (α := α) leSymb relAtm).2 ⟨t, rfl⟩
    have hc : encodeBoundedFormula (BoundedFormula.bdExLe t ψ) =
        exCode (andCode (encodeBoundedFormula relAtm) (encodeBoundedFormula ψ)) := by
      simp [BoundedFormula.bdExLe_def, relAtm]
    rw [hc, bdExParts_exCode_andCode]; simp [ha]

private def collapseStep (relTag : ℕ) (hasBdEx : Bool) (k₀ j c : ℕ)
    (hist : List (List (Bool × ℕ × ℕ))) : Bool × ℕ × ℕ :=
  match c.unpair.1 with
  | 0 | 1 | 2 => (true, 0, 0)
  | 3 =>
    let p := (hist.getD c.unpair.2.unpair.1 []).getD j (false, 0, 0)
    let q := (hist.getD c.unpair.2.unpair.2 []).getD j (false, 0, 0)
    let isExD0 := if hasBdEx then
      match extractBdExCode relTag (k₀ + j) c with
      | some d => (hist.getD d []).getD (j + 1) (false, 0, 0) |>.1
      | none => false
    else false
    if isExD0 || (p.1 && q.1) then (true, 0, 0) else (false, max p.2.2 q.2.1, max p.2.1 q.2.2)
  | 4 =>
    let isAllD0 := match extractBdAllBody relTag (k₀ + j) c.unpair.2 with
      | some d => (hist.getD d []).getD (j + 1) (false, 0, 0) |>.1
      | none => false
    if isAllD0 = true then (true, 0, 0)
    else
      let p := (hist.getD c.unpair.2 []).getD (j + 1) (false, 0, 0)
      (false, max 1 p.2.2 + 1, max 1 p.2.2)
  | _ => (false, 0, 0)

private lemma primrec_collapseStep (relTag : ℕ) (hasBdEx : Bool) :
    Primrec fun q : (ℕ × ℕ) × (ℕ × List (List (Bool × ℕ × ℕ))) ↦
      collapseStep relTag hasBdEx q.1.1 q.1.2 q.2.1 q.2.2 := by
  let S := Bool × ℕ × ℕ
  let Q := (ℕ × ℕ) × (ℕ × List (List S))
  have hk₀ := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ × List (List S)))
  have hj := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ × List (List S)))
  have hc := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := ℕ × List (List S)))
  have hhist := Primrec.snd.comp (Primrec.snd (α := ℕ × ℕ) (β := ℕ × List (List S)))
  have htag := primrec_unpair1.comp hc; have hbody := primrec_unpair2.comp hc
  have hk := Primrec.nat_add.comp hk₀ hj
  have hget : ∀ {f g : Q → ℕ}, Primrec f → Primrec g →
      Primrec fun q : Q ↦ ((q.2.2.getD (f q) []).getD (g q) (false, 0, 0)) :=
    fun hf hg ↦ (Primrec.list_getD ((false, 0, 0) : S)).comp
      ((Primrec.list_getD ([] : List S)).comp hhist hf) hg
  have hp := hget (primrec_unpair1.comp hbody) hj; have hq := hget (primrec_unpair2.comp hbody) hj
  have hsubFst : Primrec fun p : Q × ℕ ↦
      ((p.1.2.2.getD p.2 []).getD (p.1.1.2 + 1) (false, 0, 0)).1 :=
    Primrec.fst.comp ((Primrec.list_getD ((false, 0, 0) : S)).comp
      ((Primrec.list_getD ([] : List S)).comp (hhist.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp (hj.comp Primrec.fst)))
  have hexD0 := primrec_if_bool (Primrec.const hasBdEx)
    (Primrec.option_casesOn ((primrec₂_extractBdExCode relTag).comp hk hc)
      (Primrec.const false) hsubFst.to₂) (Primrec.const false)
  have h3 := primrec_if_bool (Primrec.or.comp hexD0 (Primrec.and.comp
      (Primrec.fst.comp hp) (Primrec.fst.comp hq))) (Primrec.const (true, 0, 0))
    ((Primrec.const false).pair ((primrec_max.comp (Primrec.snd.comp (Primrec.snd.comp hp))
      (Primrec.fst.comp (Primrec.snd.comp hq))).pair (primrec_max.comp
        (Primrec.fst.comp (Primrec.snd.comp hp)) (Primrec.snd.comp (Primrec.snd.comp hq)))))
  have hallD0 := Primrec.option_casesOn ((primrec₂_extractBdAllBody relTag).comp hk hbody)
    (Primrec.const false) hsubFst.to₂
  have hp4 := Primrec.snd.comp (Primrec.snd.comp (hget hbody (Primrec.succ.comp hj)))
  have h4 := primrec_if_bool hallD0 (Primrec.const (true, 0, 0))
    ((Primrec.const false).pair ((Primrec.succ.comp (primrec_max.comp (Primrec.const 1) hp4)).pair
      (primrec_max.comp (Primrec.const 1) hp4)))
  exact (Primrec.ite (Primrec.nat_le.comp htag (Primrec.const 2)) (Primrec.const (true, 0, 0))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4
        (Primrec.const (false, 0, 0))))).of_eq fun q ↦ by
      rcases h : q.2.1.unpair.1 with _ | _ | _ | _ | _ | _ <;>
        simp [collapseStep, h] <;> cases extractBdExCode relTag (q.1.1 + q.1.2) q.2.1 <;>
        cases extractBdAllBody relTag (q.1.1 + q.1.2) q.2.1.unpair.2 <;> simp

private def collapseTable (relTag : ℕ) (hasBdEx : Bool) (k₀M : ℕ × ℕ) (c : ℕ) :
    List (Bool × ℕ × ℕ) :=
  (List.range (k₀M.2 + 1)).map fun j ↦
    collapseStep relTag hasBdEx k₀M.1 j c
      ((List.range c).attach.map fun x ↦ collapseTable relTag hasBdEx k₀M x.val)
termination_by c
decreasing_by exact List.mem_range.mp x.property

private lemma collapseTable_eq (relTag : ℕ) (hasBdEx : Bool) (k₀ M c : ℕ) :
    collapseTable relTag hasBdEx (k₀, M) c = (List.range (M + 1)).map fun j ↦
      collapseStep relTag hasBdEx k₀ j c
        ((List.range c).map (collapseTable relTag hasBdEx (k₀, M))) := by
  conv_lhs => rw [collapseTable]; simp

private lemma primrec₂_collapseTable (relTag : ℕ) (hasBdEx : Bool) :
    Primrec₂ (collapseTable relTag hasBdEx) :=
  primrec_tableRec (collapseStep relTag hasBdEx) (primrec_collapseStep relTag hasBdEx)
    (collapseTable relTag hasBdEx) (collapseTable_eq relTag hasBdEx)

private lemma collapseTable_correct {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] (relTag : ℕ) (hasBdEx : Bool)
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop)
    (h0 : ∀ {k}, C (BoundedFormula.falsum : L.BoundedFormula α k))
    (heq : ∀ {k} (t₁ t₂ : L.Term (α ⊕ Fin k)), C (BoundedFormula.equal t₁ t₂))
    (hrel : ∀ {k l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)),
      C (BoundedFormula.rel R ts))
    (himp : ∀ {k} {φ₁ φ₂ : L.BoundedFormula α k}, C φ₁ → C φ₂ → C (φ₁.imp φ₂))
    (himp_no : ∀ {k} {φ₁ φ₂ : L.BoundedFormula α k},
      (hasBdEx = true → extractBdExCode relTag k (encodeBoundedFormula (φ₁.imp φ₂)) = none) →
      C (φ₁.imp φ₂) → C φ₁ ∧ C φ₂)
    (himp_ex : ∀ {k d} {φ₁ φ₂ : L.BoundedFormula α k}, hasBdEx = true →
      extractBdExCode relTag k (encodeBoundedFormula (φ₁.imp φ₂)) = some d →
      ∃ ψ : L.BoundedFormula α (k + 1), encodeBoundedFormula ψ = d ∧ (C (φ₁.imp φ₂) ↔ C ψ))
    (hall_some : ∀ {k d} (θ : L.BoundedFormula α (k + 1)),
      extractBdAllBody relTag k (encodeBoundedFormula θ) = some d →
      ∃ ψ : L.BoundedFormula α (k + 1), encodeBoundedFormula ψ = d ∧ (C θ.all ↔ C ψ))
    (hall_none : ∀ {k} (θ : L.BoundedFormula α (k + 1)),
      extractBdAllBody relTag k (encodeBoundedFormula θ) = none → ¬ C θ.all)
    (k₀ M n : ℕ) : ∀ {j : ℕ} (φ : L.BoundedFormula α (k₀ + j)),
      j + encodeBoundedFormula φ ≤ M → encodeBoundedFormula φ = n →
      (collapseTable relTag hasBdEx (k₀, M) n).getD j (false, 0, 0) =
        (@decide (C φ) (Classical.propDecidable _), BoundedFormula.collapseDepth C φ) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j φ hle hcode
    have hj : j < M + 1 := by omega
    rw [collapseTable_eq, list_getD_range_map, ite_eq_left hj]
    cases φ with
    | falsum => rw [← hcode]; simp [collapseStep, falsumCode_def, h0]
    | equal t₁ t₂ => rw [← hcode]; simp [collapseStep, equalCode_def, heq]
    | rel R ts => rw [← hcode]; simp [collapseStep, relCode_def, hrel]
    | imp φ₁ φ₂ =>
      have hlt₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
      have hlt₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
      subst hcode; rw [encodeBoundedFormula_imp] at hle ih ⊢
      have ih₁ := ih _ hlt₁ φ₁ (by omega) rfl; have ih₂ := ih _ hlt₂ φ₂ (by omega) rfl
      have hu1 : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.1 = 3 := by
        simp [impCode_def]
      have hu21 : (impCode (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂)).unpair.2.unpair.1 = encodeBoundedFormula φ₁ := by
        simp [impCode_def]
      have hu22 : (impCode (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂)).unpair.2.unpair.2 = encodeBoundedFormula φ₂ := by
        simp [impCode_def]
      unfold collapseStep
      have hlookup₁ : (((List.range (impCode (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).map (collapseTable relTag hasBdEx (k₀, M))).getD
          (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.1 []).getD
          j (false, 0, 0) = (decide (C φ₁), BoundedFormula.collapseDepth C φ₁) := by
        rw [hu21, list_getD_range_map, ite_eq_left hlt₁, ih₁]
      have hlookup₂ : (((List.range (impCode (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).map (collapseTable relTag hasBdEx (k₀, M))).getD
          (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.2 []).getD
          j (false, 0, 0) = (decide (C φ₂), BoundedFormula.collapseDepth C φ₂) := by
        rw [hu22, list_getD_range_map, ite_eq_left hlt₂, ih₂]
      simp only [hu1, hlookup₁, hlookup₂]
      by_cases hbe : hasBdEx = true
      · subst hbe
        cases hex : extractBdExCode relTag (k₀ + j)
            (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) with
        | some d =>
          have hlt := lt_of_extractBdExCode hex
          obtain ⟨ψ, rfl, hiff⟩ := himp_ex rfl (by simpa [encodeBoundedFormula_imp] using hex)
          have ihψ := ih _ hlt (j := j + 1) ψ (by omega) rfl
          have hlookupψ : ((((List.range (impCode (encodeBoundedFormula φ₁)
              (encodeBoundedFormula φ₂))).map (collapseTable relTag true (k₀, M))).getD
              (encodeBoundedFormula ψ) []).getD (j + 1) (false, 0, 0)).1 = decide (C ψ) := by
            rw [list_getD_range_map, ite_eq_left hlt, ihψ]
          simp only [↓reduceIte, hlookupψ]
          by_cases hc : C (φ₁.imp φ₂)
          · have hψc := hiff.1 hc; simp [hc, hψc, BoundedFormula.collapseDepth_of C hc]
          · have hψc := hiff.not.1 hc
            have h12 : ¬ (C φ₁ ∧ C φ₂) := fun ⟨a, b⟩ ↦ hc (himp a b)
            simp [hc, hψc, h12, BoundedFormula.collapseDepth_imp_of_not C hc]
        | none =>
          simp only [↓reduceIte, Bool.false_or]
          by_cases hc : C (φ₁.imp φ₂)
          · have h12 := himp_no (fun _ ↦ by simpa [encodeBoundedFormula_imp] using hex) hc
            simp [hc, h12.1, h12.2, BoundedFormula.collapseDepth_of C hc]
          · have h12 : ¬ (C φ₁ ∧ C φ₂) := fun ⟨a, b⟩ ↦ hc (himp a b)
            simp [hc, h12, BoundedFormula.collapseDepth_imp_of_not C hc]
      · simp only [Bool.eq_false_iff.2 hbe, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        by_cases hc : C (φ₁.imp φ₂)
        · have h12 := himp_no (fun h ↦ absurd h hbe) hc
          simp [hc, h12.1, h12.2, BoundedFormula.collapseDepth_of C hc]
        · have h12 : ¬ (C φ₁ ∧ C φ₂) := fun ⟨a, b⟩ ↦ hc (himp a b)
          simp [hc, h12, BoundedFormula.collapseDepth_imp_of_not C hc]
    | all θ =>
      have hlt := lt_allCode (encodeBoundedFormula θ)
      subst hcode; rw [encodeBoundedFormula_all] at hle ih ⊢
      have ihθ := ih _ hlt (j := j + 1) θ (by omega) rfl
      have hu1 : (allCode (encodeBoundedFormula θ)).unpair.1 = 4 := by simp [allCode_def]
      have hu2 : (allCode (encodeBoundedFormula θ)).unpair.2 = encodeBoundedFormula θ := by
        simp [allCode_def]
      have hlookupθ : (((List.range (allCode (encodeBoundedFormula θ))).map
          (collapseTable relTag hasBdEx (k₀, M))).getD
          (allCode (encodeBoundedFormula θ)).unpair.2 []).getD (j + 1) (false, 0, 0) =
          (decide (C θ), BoundedFormula.collapseDepth C θ) := by
        rw [hu2, list_getD_range_map, ite_eq_left hlt, ihθ]
      unfold collapseStep; simp only [hu1, hlookupθ]
      rw [hu2]
      cases hall : extractBdAllBody relTag (k₀ + j) (encodeBoundedFormula θ) with
      | some d =>
        have hlt' : d < allCode (encodeBoundedFormula θ) :=
          (lt_of_extractBdAllBody hall).trans (lt_allCode _)
        obtain ⟨ψ, rfl, hiff⟩ := hall_some θ hall
        have ihψ := ih _ hlt' (j := j + 1) ψ (by omega) rfl
        have hlookupψ : ((((List.range (allCode (encodeBoundedFormula θ))).map
            (collapseTable relTag hasBdEx (k₀, M))).getD
            (encodeBoundedFormula ψ) []).getD (j + 1) (false, 0, 0)).1 = decide (C ψ) := by
          rw [list_getD_range_map, ite_eq_left hlt', ihψ]
        simp only [hlookupψ]
        by_cases hc : C θ.all
        · have hψc := hiff.1 hc; simp [hc, hψc, BoundedFormula.collapseDepth_of C hc]
        · have hψc := hiff.not.1 hc; simp [hc, hψc, BoundedFormula.collapseDepth_all_of_not C hc]
      | none =>
        have hnc := hall_none θ hall
        simp [hnc, BoundedFormula.collapseDepth_all_of_not C hnc]

private def collapseDepthAt (relTag : ℕ) (hasBdEx : Bool) (k c : ℕ) : ℕ × ℕ :=
  ((collapseTable relTag hasBdEx (k, c) c).getD 0 (false, 0, 0)).2

private lemma primrec₂_collapseDepthAt (relTag : ℕ) (hasBdEx : Bool) :
    Primrec₂ (collapseDepthAt relTag hasBdEx) :=
  (Primrec.snd.comp ((Primrec.list_getD ((false, 0, 0) : Bool × ℕ × ℕ)).comp
    ((primrec₂_collapseTable relTag hasBdEx).comp (Primrec.fst.pair Primrec.snd) Primrec.snd)
    (Primrec.const 0))).to₂

end BoundedDepthCoding

end FirstOrder.Language

public section

namespace FirstOrder.Language

/-! ### 1. Effective Coding of the Arithmetical Hierarchy over `IsOrderDelta0` -/

/-- Gödel-code computation of `arithDepth` given `relTag = encodeRel leSymb` and bound scope
`k`. -/
def arithDepthCode (relTag k c : ℕ) : ℕ × ℕ := collapseDepthAt relTag true k c

/-- Gödel-code computation of `arithSigmaDepth`. -/
@[expose] def arithSigmaDepthCode (relTag k c : ℕ) : ℕ := (arithDepthCode relTag k c).1

/-- Gödel-code computation of `arithPiDepth`. -/
@[expose] def arithPiDepthCode (relTag k c : ℕ) : ℕ := (arithDepthCode relTag k c).2

theorem arithSigmaDepthCode_def (relTag k c : ℕ) :
    arithSigmaDepthCode relTag k c = (arithDepthCode relTag k c).1 := rfl

theorem arithPiDepthCode_def (relTag k c : ℕ) :
    arithPiDepthCode relTag k c = (arithDepthCode relTag k c).2 := rfl

/-- `arithDepthCode relTag` is binary primitive recursive. -/
theorem primrec₂_arithDepthCode (relTag : ℕ) : Primrec₂ (arithDepthCode relTag) :=
  primrec₂_collapseDepthAt relTag true

/-- `arithDepthCode` computes `arithDepth` on encoded bounded formulas over `[L.IsOrdered]`. -/
@[simp, grind =] theorem arithDepthCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] [L.IsOrdered] {α : Type*} [Encodable α] {k : ℕ}
    (φ : L.BoundedFormula α k) :
    arithDepthCode (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) k
        (encodeBoundedFormula φ) =
      BoundedFormula.arithDepth φ := by
  rw [BoundedFormula.arithDepth_def]
  refine congrArg Prod.snd (collapseTable_correct _ true BoundedFormula.IsOrderDelta0
    .falsum (fun t₁ t₂ ↦ (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0)
    (fun R ts ↦ (BoundedFormula.IsAtomic.rel R ts).isOrderDelta0) (fun h₁ h₂ ↦ h₁.imp h₂)
    ?_ ?_ ?_ ?_ k (encodeBoundedFormula φ) (encodeBoundedFormula φ) (j := 0) φ (by omega) rfl)
  · intro _ φ₁ φ₂ hnone hc
    cases hc with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ => exact ⟨h₁, h₂⟩
    | @bdExLe _ t ψ₀ _ =>
      have hsome := (extractBdExCode_encodeBoundedFormula (BoundedFormula.bdExLe t ψ₀)).2
        ⟨t, ψ₀, rfl, rfl⟩
      have hnone' : extractBdExCode (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) _
          (encodeBoundedFormula (BoundedFormula.bdExLe t ψ₀)) = none := hnone rfl
      rw [hnone'] at hsome; cases hsome
  · intro _ _ φ₁ φ₂ _ hex
    obtain ⟨t, ψ, heq, rfl⟩ := (extractBdExCode_encodeBoundedFormula (φ₁.imp φ₂)).1 hex
    exact ⟨ψ, rfl, heq ▸ BoundedFormula.isOrderDelta0_bdExLe_iff t ψ⟩
  · intro _ _ θ hall
    obtain ⟨t, ψ, heq, rfl⟩ := (extractBdAllBody_encodeBoundedFormula leSymb θ).1 hall
    exact ⟨ψ, rfl, (congrArg BoundedFormula.all heq) ▸ BoundedFormula.isOrderDelta0_bdAllLe_iff t ψ⟩
  · intro _ θ hnone hc
    cases hc with
    | of_isAtomic ha => cases ha
    | @bdAllLe _ t ψ₀ _ =>
      have hsome := (extractBdAllBody_encodeBoundedFormula leSymb _).2 ⟨t, ψ₀, rfl, rfl⟩
      have hnone' : extractBdAllBody (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) _
          (encodeBoundedFormula (BoundedFormula.rel leSymb
            ![&(Fin.last _), t.relabel (Sum.map id Fin.castSucc)] ⟹ ψ₀)) = none := hnone
      rw [hnone'] at hsome; cases hsome

@[simp, grind =] theorem arithSigmaDepthCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] [L.IsOrdered] {α : Type*} [Encodable α] {k : ℕ}
    (φ : L.BoundedFormula α k) :
    arithSigmaDepthCode (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) k
        (encodeBoundedFormula φ) =
      BoundedFormula.arithSigmaDepth φ := by
  rw [arithSigmaDepthCode_def, arithDepthCode_encodeBoundedFormula,
    BoundedFormula.arithSigmaDepth_def]

@[simp, grind =] theorem arithPiDepthCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] [L.IsOrdered] {α : Type*} [Encodable α] {k : ℕ}
    (φ : L.BoundedFormula α k) :
    arithPiDepthCode (ComputableLanguage.encodeRel (leSymb : L.Relations 2)) k
        (encodeBoundedFormula φ) =
      BoundedFormula.arithPiDepth φ := by
  rw [arithPiDepthCode_def, arithDepthCode_encodeBoundedFormula,
    BoundedFormula.arithPiDepth_def]

/-- The set of Gödel codes of $\Sigma_n$-sentences over $\Delta_0$ in any ordered computable
language `L` is computable. -/
theorem computablePred_isArithSigma_codes_of (L : Language.{0, 0}) [ComputableLanguage L]
    [L.IsOrdered] (n : ℕ) :
    ComputablePred (theoryCodes L {σ : L.Sentence | σ.IsArithSigma n}) :=
  computablePred_theoryCodes_of_depth L
    ((Primrec.fst.comp ((primrec₂_arithDepthCode
      (ComputableLanguage.encodeRel (leSymb : L.Relations 2))).comp
        (Primrec.const 0) Primrec.id)).to_comp) n fun σ ↦ by
    simp [BoundedFormula.isArithSigma_iff, BoundedFormula.arithSigmaDepth_def]

/-- The set of Gödel codes of $\Pi_n$-sentences over $\Delta_0$ in any ordered computable
language `L` is computable. -/
theorem computablePred_isArithPi_codes_of (L : Language.{0, 0}) [ComputableLanguage L]
    [L.IsOrdered] (n : ℕ) :
    ComputablePred (theoryCodes L {σ : L.Sentence | σ.IsArithPi n}) :=
  computablePred_theoryCodes_of_depth L
    ((Primrec.snd.comp ((primrec₂_arithDepthCode
      (ComputableLanguage.encodeRel (leSymb : L.Relations 2))).comp
        (Primrec.const 0) Primrec.id)).to_comp) n fun σ ↦ by
    simp [BoundedFormula.isArithPi_iff, BoundedFormula.arithPiDepth_def]

/-- The set of Gödel codes of arithmetical $\Sigma_n$-sentences in `Language.arithmetic` is
computable. -/
theorem computablePred_isArithSigma_codes (n : ℕ) :
    ComputablePred (theoryCodes Language.arithmetic {σ : Language.arithmetic.Sentence |
      σ.IsArithSigma n}) :=
  computablePred_isArithSigma_codes_of Language.arithmetic n

/-- The set of Gödel codes of arithmetical $\Pi_n$-sentences in `Language.arithmetic` is
computable. -/
theorem computablePred_isArithPi_codes (n : ℕ) :
    ComputablePred (theoryCodes Language.arithmetic {σ : Language.arithmetic.Sentence |
      σ.IsArithPi n}) :=
  computablePred_isArithPi_codes_of Language.arithmetic n

/-! ### 2. Effective Coding of the Lévy Hierarchy on `Language.setTheory` -/

/-- Gödel-code computation of `levyDepth` at bound-variable scope `k`. -/
def levyDepthCode (k c : ℕ) : ℕ × ℕ := collapseDepthAt 0 false k c

/-- Gödel-code computation of `levySigmaDepth`. -/
@[expose] def levySigmaDepthCode (k c : ℕ) : ℕ := (levyDepthCode k c).1

/-- Gödel-code computation of `levyPiDepth`. -/
@[expose] def levyPiDepthCode (k c : ℕ) : ℕ := (levyDepthCode k c).2

theorem levySigmaDepthCode_def (k c : ℕ) : levySigmaDepthCode k c = (levyDepthCode k c).1 := rfl

theorem levyPiDepthCode_def (k c : ℕ) : levyPiDepthCode k c = (levyDepthCode k c).2 := rfl

/-- `levyDepthCode` is binary primitive recursive. -/
theorem primrec₂_levyDepthCode : Primrec₂ levyDepthCode := primrec₂_collapseDepthAt 0 false

/-- `levyDepthCode` computes `levyDepth` on encoded `Language.setTheory`-formulas. -/
@[simp, grind =] theorem levyDepthCode_encodeBoundedFormula {α : Type*} [Encodable α] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula α k) :
    levyDepthCode k (encodeBoundedFormula φ) = BoundedFormula.levyDepth φ := by
  rw [BoundedFormula.levyDepth_def]
  refine congrArg Prod.snd (collapseTable_correct 0 false BoundedFormula.IsLevyDelta0
    .falsum .equal .rel (fun h₁ h₂ ↦ h₁.imp h₂) ?_ ?_ ?_ ?_
    k (encodeBoundedFormula φ) (encodeBoundedFormula φ) (j := 0) φ (by omega) rfl)
  · intro _ _ _ _ hc; cases hc with | imp h₁ h₂ => exact ⟨h₁, h₂⟩
  · intro _ _ _ _ h; cases h
  · intro _ _ θ hall
    obtain ⟨t, ψ, heq, rfl⟩ :=
      (extractBdAllBody_encodeBoundedFormula Language.setTheory.memSymb θ).1 hall
    exact ⟨ψ, rfl, (congrArg BoundedFormula.all heq) ▸ BoundedFormula.isLevyDelta0_bdAllMem_iff t ψ⟩
  · intro _ θ hnone hc
    cases hc with
    | @bdAllMem _ t ψ₀ _ =>
      have := (extractBdAllBody_encodeBoundedFormula Language.setTheory.memSymb _).2
        ⟨t, ψ₀, rfl, rfl⟩
      rw [encodeRel_setTheory_memSymb, hnone] at this; cases this

@[simp, grind =] theorem levySigmaDepthCode_encodeBoundedFormula {α : Type*} [Encodable α] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula α k) :
    levySigmaDepthCode k (encodeBoundedFormula φ) = BoundedFormula.levySigmaDepth φ := by
  rw [levySigmaDepthCode_def, levyDepthCode_encodeBoundedFormula, BoundedFormula.levySigmaDepth_def]

@[simp, grind =] theorem levyPiDepthCode_encodeBoundedFormula {α : Type*} [Encodable α] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula α k) :
    levyPiDepthCode k (encodeBoundedFormula φ) = BoundedFormula.levyPiDepth φ := by
  rw [levyPiDepthCode_def, levyDepthCode_encodeBoundedFormula, BoundedFormula.levyPiDepth_def]

/-- The set of Gödel codes of $\Sigma_n^{\mathrm{Levy}}$-sentences in `Language.setTheory` is
computable. -/
theorem computablePred_isLevySigma_codes (n : ℕ) :
    ComputablePred (theoryCodes Language.setTheory {σ : Language.setTheory.Sentence |
      σ.IsLevySigma n}) :=
  computablePred_theoryCodes_of_depth Language.setTheory
    ((Primrec.fst.comp (primrec₂_levyDepthCode.comp (Primrec.const 0) Primrec.id)).to_comp)
    n fun σ ↦ by
    simp [BoundedFormula.isLevySigma_iff, BoundedFormula.levySigmaDepth_def]

/-- The set of Gödel codes of $\Pi_n^{\mathrm{Levy}}$-sentences in `Language.setTheory` is
computable. -/
theorem computablePred_isLevyPi_codes (n : ℕ) :
    ComputablePred (theoryCodes Language.setTheory {σ : Language.setTheory.Sentence |
      σ.IsLevyPi n}) :=
  computablePred_theoryCodes_of_depth Language.setTheory
    ((Primrec.snd.comp (primrec₂_levyDepthCode.comp (Primrec.const 0) Primrec.id)).to_comp)
    n fun σ ↦ by
    simp [BoundedFormula.isLevyPi_iff, BoundedFormula.levyPiDepth_def]

/-! ### 3. Nontrivial Sentence-Code Separation Witnesses -/

/-- For every computable language `L` and level `n : ℕ`, there exist a valid sentence code in
`theoryCodes L {σ | σ.IsSigmaStar n}` and a valid sentence code in
`theoryCodes L {σ | σ.IsSigmaStar (n + 1)}` outside `theoryCodes L {σ | σ.IsSigmaStar n}`. -/
theorem exists_mem_and_notMem_isSigmaStar_codes (L : Language.{0, 0}) [ComputableLanguage L]
    (n : ℕ) :
    (∃ c : ℕ, theoryCodes L {σ : L.Sentence | σ.IsSigmaStar n} c) ∧
      (∃ c : ℕ, isSentenceCode L c ∧
        theoryCodes L {σ : L.Sentence | σ.IsSigmaStar (n + 1)} c ∧
        ¬ theoryCodes L {σ : L.Sentence | σ.IsSigmaStar n} c) := by
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ, hnψ, _⟩⟩ :=
    BoundedFormula.exists_isSigmaStar_and_not_isSigmaStar L Empty n 0
  exact ⟨⟨encodeSentence φ, (theoryCodes_encodeSentence_iff _ φ).2 hφ⟩,
    ⟨encodeSentence ψ, (isSentenceCode_iff _).2 ⟨ψ, rfl⟩,
      (theoryCodes_encodeSentence_iff _ ψ).2 hψ,
      fun h ↦ hnψ ((theoryCodes_encodeSentence_iff _ ψ).1 h)⟩⟩

/-- For every `n : ℕ`, there exist a valid sentence code in
`theoryCodes Language.arithmetic {σ | σ.IsArithSigma n}` and a valid sentence code in
`theoryCodes Language.arithmetic {σ | σ.IsArithSigma (n + 1)}` outside level `n`. -/
theorem exists_mem_and_notMem_isArithSigma_codes (n : ℕ) :
    (∃ c : ℕ, theoryCodes Language.arithmetic
      {σ : Language.arithmetic.Sentence | σ.IsArithSigma n} c) ∧
      (∃ c : ℕ, isSentenceCode Language.arithmetic c ∧
        theoryCodes Language.arithmetic
          {σ : Language.arithmetic.Sentence | σ.IsArithSigma (n + 1)} c ∧
        ¬ theoryCodes Language.arithmetic
          {σ : Language.arithmetic.Sentence | σ.IsArithSigma n} c) := by
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ, hnψ, _⟩⟩ :=
    BoundedFormula.exists_isArithSigma_and_not_isArithSigma Language.arithmetic Empty n 0
  exact ⟨⟨encodeSentence φ, (theoryCodes_encodeSentence_iff _ φ).2 hφ⟩,
    ⟨encodeSentence ψ, (isSentenceCode_iff _).2 ⟨ψ, rfl⟩,
      (theoryCodes_encodeSentence_iff _ ψ).2 hψ,
      fun h ↦ hnψ ((theoryCodes_encodeSentence_iff _ ψ).1 h)⟩⟩

/-- For every `n : ℕ`, there exist a valid sentence code in
`theoryCodes Language.setTheory {σ | σ.IsLevySigma n}` and a valid sentence code in
`theoryCodes Language.setTheory {σ | σ.IsLevySigma (n + 1)}` outside level `n`. -/
theorem exists_mem_and_notMem_isLevySigma_codes (n : ℕ) :
    (∃ c : ℕ, theoryCodes Language.setTheory
      {σ : Language.setTheory.Sentence | σ.IsLevySigma n} c) ∧
      (∃ c : ℕ, isSentenceCode Language.setTheory c ∧
        theoryCodes Language.setTheory
          {σ : Language.setTheory.Sentence | σ.IsLevySigma (n + 1)} c ∧
        ¬ theoryCodes Language.setTheory
          {σ : Language.setTheory.Sentence | σ.IsLevySigma n} c) := by
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ, hnψ, _⟩⟩ :=
    BoundedFormula.exists_isLevySigma_and_not_isLevySigma Empty n 0
  exact ⟨⟨encodeSentence φ, (theoryCodes_encodeSentence_iff _ φ).2 hφ⟩,
    ⟨encodeSentence ψ, (isSentenceCode_iff _).2 ⟨ψ, rfl⟩,
      (theoryCodes_encodeSentence_iff _ ψ).2 hψ,
      fun h ↦ hnψ ((theoryCodes_encodeSentence_iff _ ψ).1 h)⟩⟩

end FirstOrder.Language

end
