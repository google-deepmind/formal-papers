module

public import PaperLib.Logic.Modal.TenseLogic
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Tabularity Criterion for Propositional Tense Logic

This module formalizes Chagrov–Shehtman's syntactic characterization of tabularity for normal
propositional tense logics (Chagrov–Shehtman 1995, Lemma 11), under standard Lean axioms.

For each $k \in \mathbb{N}$, let $\mathrm{tabFormula}(k)$ assert the impossibility of $k + 2$
distinct worlds pairwise separated by variables $p_0, \dots, p_{k+1}$ within undirected distance
$k + 1$ of the evaluation world. Then a consistent normal tense logic $L$ is tabular if and only
if $\mathrm{tabFormula}(k) \in L$ for some $k \in \mathbb{N}$.

## Main declarations

- `TenseLogic.stepDia`, `TenseLogic.iterStepDia`, `TenseLogic.conjList`, `TenseLogic.disjList`,
  `TenseLogic.uniqueAt`, `TenseLogic.tabFormula`: syntactic building blocks of the tabularity
  formulas $\mathrm{tabFormula}(k)$.
- `TenseLogic.primrec_encode_tabFormula`, `TenseLogic.primrec_tabFormula`: primitive
  recursiveness of the family $k \mapsto \mathrm{tabFormula}(k)$.
- `TenseLogic.tabFormula_mem_frameLogic`: forward direction showing $\mathrm{tabFormula}(k)$
  belongs to the logic of every finite frame of cardinality at most $k + 1$.
- `TenseLogic.LConsistent`, `TenseLogic.MaxConsistent`, `TenseLogic.lindenbaum`,
  `TenseLogic.canRel`, `TenseLogic.truth_lemma`: Lindenbaum extension and canonical frame theory
  for normal tense logics.
- `TenseLogic.SymmRel`, `TenseLogic.ReachN`, `TenseLogic.ConnComp`,
  `TenseLogic.finite_connComp_of_tabFormula_mem`, `TenseLogic.GoodFinFrames`: connected-component
  finiteness bound and finite-frame disjoint-union representation.
- `TenseLogic.isTabular_iff_exists_tabFormula_mem`: the tabularity equivalence
  `IsTabular L ↔ ∃ k : ℕ, tabFormula k ∈ L`.
- `TenseLogic.tabFormula_zero_mem_frameLogic_reflOne`, `TenseLogic.tabFormula_not_mem_ktLogic`,
  `TenseLogic.not_isTabular_ktLogic`: concrete base-case and non-tabularity witnesses.

## References

* Chagrov, A. & Zakharyaschev, M. (1997), 'Modal Logic', Oxford University Press (or Blackburn,
  P., de Rijke, M., & Venema, Y., 2001, 'Modal Logic') — standard reference for minimal tense
  logic K_t, Kripke semantics, tabularity, and pretabularity missing from TenseLogic.lean and
  JSONL metadata.
* Juan P. Aguilera, Nick Bezhanishvili, Tenyo Takahashi, *The Cardinalities of Intervals of
  Equational Theories and Logics*, arXiv:2603.27203 (2026) (source licensed under CC BY 4.0).
-/

public section

universe w

namespace TenseLogic

open TenseFormula

/-! ### Tabularity Formulas and Basic Combinators -/

/-- One-step symmetric modal reachability operator `φ ∨ ◇₀ φ ∨ ◇₁ φ`. -/
def stepDia (φ : TenseFormula ℕ) : TenseFormula ℕ := φ.or (φ.dia0.or φ.dia1)

theorem stepDia_def :
    (stepDia : TenseFormula ℕ → TenseFormula ℕ) = fun φ ↦ φ.or (φ.dia0.or φ.dia1) := by rfl

theorem stepDia_eq (φ : TenseFormula ℕ) : stepDia φ = φ.or (φ.dia0.or φ.dia1) := by rfl

@[simp, grind =] theorem subst_stepDia (σ : ℕ → TenseFormula ℕ) (φ : TenseFormula ℕ) :
    (stepDia φ).subst σ = stepDia (φ.subst σ) := by rw [stepDia_eq, stepDia_eq]; simp

@[simp, grind =] theorem satisfies_stepDia {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)
    (w : W) (φ : TenseFormula ℕ) :
    Satisfies R V w (stepDia φ) ↔ Satisfies R V w φ ∨
      (∃ u, R w u ∧ Satisfies R V u φ) ∨ (∃ u, R u w ∧ Satisfies R V u φ) := by
  rw [stepDia_eq]; simp

/-- Iterated one-step symmetric diamond operator `stepDia^[m] φ`. -/
def iterStepDia : ℕ → TenseFormula ℕ → TenseFormula ℕ
  | 0, φ => φ
  | m + 1, φ => stepDia (iterStepDia m φ)

theorem iterStepDia_def :
    iterStepDia = fun m φ ↦ Nat.rec φ (fun _ acc ↦ stepDia acc) m := by
  funext m φ; induction m with
  | zero => rfl
  | succ m ih => simpa [iterStepDia] using congrArg stepDia ih

@[simp, grind =] theorem iterStepDia_zero (φ : TenseFormula ℕ) : iterStepDia 0 φ = φ := by rfl

@[simp, grind =] theorem iterStepDia_succ (m : ℕ) (φ : TenseFormula ℕ) :
    iterStepDia (m + 1) φ = stepDia (iterStepDia m φ) := by rfl

@[simp, grind =] theorem subst_iterStepDia (σ : ℕ → TenseFormula ℕ) (m : ℕ)
    (φ : TenseFormula ℕ) : (iterStepDia m φ).subst σ = iterStepDia m (φ.subst σ) := by
  induction m with | zero => rfl | succ m ih => simp [ih]

private theorem iterStepDia_stepDia (m : ℕ) (φ : TenseFormula ℕ) :
    iterStepDia m (stepDia φ) = iterStepDia (m + 1) φ := by
  induction m with | zero => rfl | succ m ih => rw [iterStepDia_succ, ih, ← iterStepDia_succ]

private theorem satisfies_iterStepDia_mono {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}
    {w : W} {m₁ m₂ : ℕ} {φ : TenseFormula ℕ} (hm : m₁ ≤ m₂)
    (h : Satisfies R V w (iterStepDia m₁ φ)) : Satisfies R V w (iterStepDia m₂ φ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => simpa using h
  | succ d ih => rw [← Nat.add_assoc, iterStepDia_succ, satisfies_stepDia]; exact Or.inl ih

/-- Finite conjunction over a list of tense formulas, with empty conjunction `⊤`. -/
def conjList : List (TenseFormula ℕ) → TenseFormula ℕ
  | [] => top
  | φ :: rest => φ.and (conjList rest)

theorem conjList_def : conjList = fun Γ ↦ Γ.foldr TenseFormula.and top := by
  funext Γ; induction Γ with | nil => rfl | cons _ _ ih => simp [conjList, ih]

@[simp, grind =] theorem conjList_nil : conjList [] = top := by rfl

@[simp, grind =] theorem conjList_cons (φ : TenseFormula ℕ) (rest : List (TenseFormula ℕ)) :
    conjList (φ :: rest) = φ.and (conjList rest) := by rfl

theorem conjList_eq_foldr (Γ : List (TenseFormula ℕ)) :
    conjList Γ = Γ.foldr TenseFormula.and top := by rw [conjList_def]

@[simp, grind =] theorem subst_conjList (σ : ℕ → TenseFormula ℕ) (Γ : List (TenseFormula ℕ)) :
    (conjList Γ).subst σ = conjList (Γ.map (TenseFormula.subst σ)) := by
  induction Γ with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem satisfies_conjList {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)
    (w : W) (Γ : List (TenseFormula ℕ)) :
    Satisfies R V w (conjList Γ) ↔ ∀ γ ∈ Γ, Satisfies R V w γ := by
  induction Γ with | nil => simp | cons _ _ ih => simp [ih]

/-- Finite disjunction over a list of tense formulas, with empty disjunction `⊥`. -/
def disjList : List (TenseFormula ℕ) → TenseFormula ℕ
  | [] => .bot
  | φ :: rest => φ.or (disjList rest)

theorem disjList_def : disjList = fun Γ ↦ Γ.foldr TenseFormula.or .bot := by
  funext Γ; induction Γ with | nil => rfl | cons _ _ ih => simp [disjList, ih]

@[simp, grind =] theorem disjList_nil : disjList [] = .bot := by rfl

@[simp, grind =] theorem disjList_cons (φ : TenseFormula ℕ) (rest : List (TenseFormula ℕ)) :
    disjList (φ :: rest) = φ.or (disjList rest) := by rfl

theorem disjList_eq_foldr (Γ : List (TenseFormula ℕ)) :
    disjList Γ = Γ.foldr TenseFormula.or .bot := by rw [disjList_def]

@[simp, grind =] theorem subst_disjList (σ : ℕ → TenseFormula ℕ) (Γ : List (TenseFormula ℕ)) :
    (disjList Γ).subst σ = disjList (Γ.map (TenseFormula.subst σ)) := by
  induction Γ with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem satisfies_disjList {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)
    (w : W) (Γ : List (TenseFormula ℕ)) :
    Satisfies R V w (disjList Γ) ↔ ∃ γ ∈ Γ, Satisfies R V w γ := by
  induction Γ with | nil => simp | cons _ _ ih => simp [ih]

/-- Separating formula asserting that variable `pᵢ` holds and every `pⱼ` (`j ≠ i`, `j < k + 2`)
fails. -/
def uniqueAt (k i : ℕ) : TenseFormula ℕ :=
  conjList ((List.range (k + 2)).map (fun j ↦
    if j = i then TenseFormula.var j else (TenseFormula.var j).neg))

theorem uniqueAt_def :
    uniqueAt = fun k i ↦
      conjList ((List.range (k + 2)).map (fun j ↦
        if j = i then TenseFormula.var j else (TenseFormula.var j).neg)) := by
  rfl

theorem satisfies_uniqueAt_iff {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)
    (w : W) (k i : ℕ) :
    Satisfies R V w (uniqueAt k i) ↔
      ∀ j < k + 2, (j = i → w ∈ V j) ∧ (j ≠ i → w ∉ V j) := by
  rw [uniqueAt_def, satisfies_conjList]
  constructor
  · intro h j hj
    have hj' := h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    constructor
    · intro heq; subst heq; simpa using hj'
    · intro hne; simpa [hne] using hj'
  · intro h γ hγ
    rcases List.mem_map.mp hγ with ⟨j, hj, rfl⟩
    have hjj := h j (List.mem_range.mp hj)
    by_cases heq : j = i
    · simpa [heq] using hjj.1 heq
    · simpa [heq] using hjj.2 heq

/-- The $k$-th Chagrov–Shehtman tabularity formula, forbidding $k + 2$ pairwise separated points
within symmetric modal distance $k + 1$. -/
def tabFormula (k : ℕ) : TenseFormula ℕ :=
  (conjList ((List.range (k + 2)).map (fun i ↦ iterStepDia (k + 1) (uniqueAt k i)))).neg

theorem tabFormula_def :
    tabFormula = fun k ↦
      (conjList ((List.range (k + 2)).map (fun i ↦ iterStepDia (k + 1) (uniqueAt k i)))).neg := by
  rfl

/-! ### Primitive Recursiveness of `tabFormula` -/

private def encImp (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)

private def encAnd (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b)

private def encBot : ℕ := Nat.pair 1 0

private def encNeg (a : ℕ) : ℕ := encImp a encBot

private def encTop : ℕ := encNeg encBot

private def encOr (a b : ℕ) : ℕ := encImp (encNeg a) b

private def encDia0 (a : ℕ) : ℕ := encNeg (Nat.pair 4 (encNeg a))

private def encDia1 (a : ℕ) : ℕ := encNeg (Nat.pair 5 (encNeg a))

private def encStepDia (a : ℕ) : ℕ := encOr a (encOr (encDia0 a) (encDia1 a))

private def encIterStepDia (m a : ℕ) : ℕ :=
  Nat.rec a (fun _ acc ↦ encStepDia acc) m

private def encConjList (xs : List ℕ) : ℕ :=
  xs.foldr encAnd encTop

private theorem encode_neg (φ : TenseFormula ℕ) :
    encode φ.neg = encNeg (encode φ) := by
  rw [neg_eq, encode_imp, encode_bot]; rfl

private theorem encode_top : encode (top : TenseFormula ℕ) = encTop := by
  rw [top_def, encode_neg, encode_bot]; rfl

private theorem encode_or (φ ψ : TenseFormula ℕ) :
    encode (φ.or ψ) = encOr (encode φ) (encode ψ) := by
  rw [or_eq, encode_imp, encode_neg]; rfl

private theorem encode_dia0 (φ : TenseFormula ℕ) :
    encode φ.dia0 = encDia0 (encode φ) := by
  rw [dia0_eq, encode_neg, encode_box0, encode_neg]; rfl

private theorem encode_dia1 (φ : TenseFormula ℕ) :
    encode φ.dia1 = encDia1 (encode φ) := by
  rw [dia1_eq, encode_neg, encode_box1, encode_neg]; rfl

private theorem encode_stepDia (φ : TenseFormula ℕ) :
    encode (stepDia φ) = encStepDia (encode φ) := by
  rw [stepDia_eq, encode_or, encode_or, encode_dia0, encode_dia1]; rfl

private theorem encode_iterStepDia (m : ℕ) (φ : TenseFormula ℕ) :
    encode (iterStepDia m φ) = encIterStepDia m (encode φ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterStepDia_succ, encode_stepDia, ih]; rfl

private theorem encode_conjList (Γ : List (TenseFormula ℕ)) :
    encode (conjList Γ) = encConjList (Γ.map encode) := by
  induction Γ with
  | nil => simp [encConjList, encode_top]
  | cons φ rest ih => simp [encConjList, encode_and, ih, encAnd]

private theorem primrec₂_encImp : Primrec₂ encImp :=
  Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

private theorem primrec₂_encAnd : Primrec₂ encAnd :=
  Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

private theorem primrec_encNeg : Primrec encNeg :=
  primrec₂_encImp.comp Primrec.id (Primrec.const encBot)

private theorem primrec₂_encOr : Primrec₂ encOr :=
  primrec₂_encImp.comp (primrec_encNeg.comp Primrec.fst) Primrec.snd

private theorem primrec_encStepDia : Primrec encStepDia := by
  have h0 : Primrec encDia0 :=
    primrec_encNeg.comp (Primrec₂.natPair.comp (Primrec.const 4) primrec_encNeg)
  have h1 : Primrec encDia1 :=
    primrec_encNeg.comp (Primrec₂.natPair.comp (Primrec.const 5) primrec_encNeg)
  exact primrec₂_encOr.comp Primrec.id (primrec₂_encOr.comp h0 h1)

private theorem primrec₂_encIterStepDia : Primrec₂ (fun m a ↦ encIterStepDia m a) := by
  have h : Primrec₂ (fun a m ↦ encIterStepDia m a) :=
    Primrec.nat_rec (f := fun a : ℕ ↦ a) (g := fun _ p ↦ encStepDia p.2)
      Primrec.id (primrec_encStepDia.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.comp h (Primrec.pair Primrec.snd Primrec.fst)

private theorem primrec_encConjList : Primrec encConjList :=
  Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × ℕ) ↦ encAnd p.1 p.2)
    Primrec.id (Primrec.const encTop)
    (primrec₂_encAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- The Gödel encoding of `tabFormula k` is primitive recursive in `k`. -/
theorem primrec_encode_tabFormula :
    Primrec (fun k ↦ TenseFormula.encode (tabFormula k)) := by
  have hvar : Primrec (fun j : ℕ ↦ Nat.pair 0 j) :=
    Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  have hvarNeg : Primrec (fun j : ℕ ↦ encNeg (Nat.pair 0 j)) :=
    primrec_encNeg.comp hvar
  have hlit : Primrec₂ (fun (p : ℕ × ℕ) (j : ℕ) ↦
      if j = p.2 then Nat.pair 0 j else encNeg (Nat.pair 0 j)) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (hvar.comp Primrec.snd) (hvarNeg.comp Primrec.snd)
  have hrange : Primrec (fun p : ℕ × ℕ ↦ List.range (p.1 + 2)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.fst))
  have huniq : Primrec₂ (fun k i ↦ encode (uniqueAt k i)) := by
    have hu : Primrec (fun p : ℕ × ℕ ↦
        encConjList ((List.range (p.1 + 2)).map
          (fun j ↦ if j = p.2 then Nat.pair 0 j else encNeg (Nat.pair 0 j)))) :=
      primrec_encConjList.comp (Primrec.list_map hrange hlit)
    refine Primrec₂.unpaired.mp (Primrec.of_eq (hu.comp Primrec.unpair) fun n ↦ ?_)
    simp only [uniqueAt_def, encode_conjList, List.map_map, Function.comp_def]
    congr 2; funext j; split_ifs <;> simp [encode_neg, encode_var]
  have hstep : Primrec₂ (fun k i ↦ encIterStepDia (k + 1) (encode (uniqueAt k i))) :=
    primrec₂_encIterStepDia.comp
      (Primrec.succ.comp Primrec.fst) (huniq.comp Primrec.fst Primrec.snd)
  have hall : Primrec (fun k ↦
      encNeg (encConjList ((List.range (k + 2)).map
        (fun i ↦ encIterStepDia (k + 1) (encode (uniqueAt k i)))))) :=
    primrec_encNeg.comp (primrec_encConjList.comp
      (Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.id))) hstep))
  refine Primrec.of_eq hall fun k ↦ ?_
  simp only [tabFormula_def, encode_neg, encode_conjList, List.map_map, Function.comp_def,
    encode_iterStepDia]

/-- The tabularity formula sequence `tabFormula : ℕ → TenseFormula ℕ` is primitive recursive. -/
theorem primrec_tabFormula : Primrec tabFormula :=
  Primrec.encode_iff.mp primrec_encode_tabFormula

/-! ### Forward Direction: Small Finite Frames Validate `tabFormula` -/

private theorem exists_of_satisfies_iterStepDia {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}
    {w : W} {m : ℕ} {φ : TenseFormula ℕ} (h : Satisfies R V w (iterStepDia m φ)) :
    ∃ u : W, Satisfies R V u φ := by
  induction m generalizing w with
  | zero => exact ⟨w, h⟩
  | succ m ih =>
    rw [iterStepDia_succ, satisfies_stepDia] at h
    rcases h with h0 | ⟨u, _, hu⟩ | ⟨u, _, hu⟩
    · exact ih h0
    · exact ih hu
    · exact ih hu

/-- Every finite Kripke frame of cardinality at most `k + 1` validates `tabFormula k`. -/
theorem tabFormula_mem_frameLogic {W : Type w} [Finite W] (R : W → W → Prop)
    {k : ℕ} (hcard : Nat.card W ≤ k + 1) : tabFormula k ∈ frameLogic R := by
  let _ := Fintype.ofFinite W
  rw [mem_frameLogic_iff, frameValid_iff]
  intro V w
  rw [tabFormula_def, satisfies_neg]
  intro hsat
  rw [satisfies_conjList] at hsat
  have hex : ∀ i : Fin (k + 2), ∃ u : W, Satisfies R V u (uniqueAt k i.val) := fun i ↦
    exists_of_satisfies_iterStepDia
      (hsat _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))
  choose u hu using hex
  have hinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hneNat : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    have hi := ((satisfies_uniqueAt_iff R V (u i) k i.val).mp (hu i) i.val i.isLt).1 rfl
    have hj := ((satisfies_uniqueAt_iff R V (u j) k j.val).mp (hu j) i.val i.isLt).2 hneNat
    exact hj (hij ▸ hi)
  have hle : Fintype.card (Fin (k + 2)) ≤ Fintype.card W :=
    Fintype.card_le_of_injective u hinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
  omega

/-! ### Propositional Helpers, Lindenbaum's Lemma, and Canonical Frame -/

private theorem norm_taut {L : Set (TenseFormula ℕ)} (hL : IsNormal L) {φ : TenseFormula ℕ}
    (ht : φ.IsPropTautology) : φ ∈ L := ((isNormal_iff L).mp hL).1 φ ht

private theorem norm_K0 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) : axiomK0 ∈ L :=
  ((isNormal_iff L).mp hL).2.1

private theorem norm_K1 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) : axiomK1 ∈ L :=
  ((isNormal_iff L).mp hL).2.2.1

private theorem norm_T0 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) : axiomT0 ∈ L :=
  ((isNormal_iff L).mp hL).2.2.2.1

private theorem norm_T1 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) : axiomT1 ∈ L :=
  ((isNormal_iff L).mp hL).2.2.2.2.1

private theorem norm_mp {L : Set (TenseFormula ℕ)} (hL : IsNormal L) {φ ψ : TenseFormula ℕ}
    (h1 : φ.imp ψ ∈ L) (h2 : φ ∈ L) : ψ ∈ L := ((isNormal_iff L).mp hL).2.2.2.2.2.1 φ ψ h1 h2

private theorem norm_nec0 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) {φ : TenseFormula ℕ}
    (h : φ ∈ L) : φ.box0 ∈ L := ((isNormal_iff L).mp hL).2.2.2.2.2.2.1 φ h

private theorem norm_nec1 {L : Set (TenseFormula ℕ)} (hL : IsNormal L) {φ : TenseFormula ℕ}
    (h : φ ∈ L) : φ.box1 ∈ L := ((isNormal_iff L).mp hL).2.2.2.2.2.2.2.1 φ h

private theorem norm_subst {L : Set (TenseFormula ℕ)} (hL : IsNormal L) {φ : TenseFormula ℕ}
    (σ : ℕ → TenseFormula ℕ) (h : φ ∈ L) : φ.subst σ ∈ L :=
  ((isNormal_iff L).mp hL).2.2.2.2.2.2.2.2 φ σ h

private theorem boolEval_conjList {v : TenseFormula ℕ → Bool}
    (hbot : v .bot = false) (hand : ∀ ψ χ, v (ψ.and χ) = (v ψ && v χ))
    (himp : ∀ ψ χ, v (ψ.imp χ) = (!v ψ || v χ)) (Γ : List (TenseFormula ℕ)) :
    v (conjList Γ) = true ↔ ∀ γ ∈ Γ, v γ = true := by
  induction Γ with
  | nil => simp [top_def, neg_eq, himp, hbot]
  | cons φ rest ih => simp [hand, Bool.and_eq_true, ih]

private theorem mem_imp_of_mem_tautology {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {φ ψ : TenseFormula ℕ} (ht : (φ.imp ψ).IsPropTautology) (hφ : φ ∈ L) : ψ ∈ L :=
  norm_mp hL (norm_taut hL ht) hφ

private theorem mem_box0_imp_box0_of_imp {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {φ ψ : TenseFormula ℕ} (h : (φ.imp ψ) ∈ L) : φ.box0.imp ψ.box0 ∈ L := by
  have hK0 := norm_subst hL (fun n ↦ if n = 0 then φ else ψ) (norm_K0 hL)
  rw [axiomK0_def] at hK0
  simp only [subst_imp, subst_box0, subst_var, ↓reduceIte, Nat.one_ne_zero] at hK0
  exact norm_mp hL hK0 (norm_nec0 hL h)

private theorem mem_box1_imp_box1_of_imp {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {φ ψ : TenseFormula ℕ} (h : (φ.imp ψ) ∈ L) : φ.box1.imp ψ.box1 ∈ L := by
  have hK1 := norm_subst hL (fun n ↦ if n = 0 then φ else ψ) (norm_K1 hL)
  rw [axiomK1_def] at hK1
  simp only [subst_imp, subst_box1, subst_var, ↓reduceIte, Nat.one_ne_zero] at hK1
  exact norm_mp hL hK1 (norm_nec1 hL h)

private theorem mem_axiomT0_inst {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (φ : TenseFormula ℕ) : φ.imp φ.dia1.box0 ∈ L := by
  have hT0 := norm_subst hL (fun _ ↦ φ) (norm_T0 hL)
  rw [axiomT0_def] at hT0; simpa using hT0

private theorem mem_axiomT1_inst {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (φ : TenseFormula ℕ) : φ.imp φ.dia0.box1 ∈ L := by
  have hT1 := norm_subst hL (fun _ ↦ φ) (norm_T1 hL)
  rw [axiomT1_def] at hT1; simpa using hT1

private theorem tautology_conjList_neg_imp_filter {Γ : List (TenseFormula ℕ)}
    {φ : TenseFormula ℕ} :
    ((conjList Γ).neg.imp
      ((conjList (Γ.filter (fun γ ↦ decide (γ ≠ φ.neg)))).imp φ)).IsPropTautology := by
  rw [isPropTautology_iff]
  intro v hbot hand himp
  let Δ := Γ.filter (fun γ ↦ decide (γ ≠ φ.neg))
  simp only [neg_eq, himp, hbot, Bool.or_false, Bool.not_not]
  cases hφ : v φ with
  | true => simp
  | false =>
    cases hΔv : v (conjList Δ) with
    | false => simp only [Δ, neg_eq, decide_not] at hΔv; simp [hΔv]
    | true =>
      have hΔ := (boolEval_conjList hbot hand himp Δ).mp hΔv
      have hΓ : v (conjList Γ) = true :=
        (boolEval_conjList hbot hand himp Γ).mpr fun γ hγ ↦ by
          by_cases heq : γ = φ.neg
          · subst heq; simp [neg_eq, himp, hbot, hφ]
          · exact hΔ γ (List.mem_filter.mpr ⟨hγ, by simp [heq]⟩)
      simp [hΓ]

/-- Local `L`-consistency of a formula set `S`: no finite conjunction from `S` is refutable. -/
def LConsistent (L S : Set (TenseFormula ℕ)) : Prop :=
  ∀ Γ : List (TenseFormula ℕ), (∀ γ ∈ Γ, γ ∈ S) → (conjList Γ).neg ∉ L

theorem lConsistent_def :
    LConsistent = fun L S : Set (TenseFormula ℕ) ↦
      ∀ Γ : List (TenseFormula ℕ), (∀ γ ∈ Γ, γ ∈ S) → (conjList Γ).neg ∉ L := by rfl

theorem lConsistent_iff (L S : Set (TenseFormula ℕ)) :
    LConsistent L S ↔
      ∀ Γ : List (TenseFormula ℕ), (∀ γ ∈ Γ, γ ∈ S) → (conjList Γ).neg ∉ L := by rfl

private theorem lConsistent_empty {L : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hcons : IsConsistent L) : LConsistent L ∅ := by
  rw [isConsistent_iff] at hcons
  intro Γ hΓ hneg
  cases Γ with
  | nil =>
    have ht : ((conjList []).neg.imp .bot).IsPropTautology := by
      rw [isPropTautology_iff]; intro v hbot _ himp; simp [neg_eq, top_def, himp, hbot]
    exact hcons (mem_imp_of_mem_tautology hL ht hneg)
  | cons γ _ => exact hΓ γ (by simp)

private theorem lConsistent_singleton_neg {L : Set (TenseFormula ℕ)}
    (hL : IsNormal L) {φ : TenseFormula ℕ} (hn : φ ∉ L) :
    LConsistent L {φ.neg} := by
  intro Γ hΓ hneg
  have ht : ((conjList Γ).neg.imp φ).IsPropTautology := by
    rw [isPropTautology_iff]
    intro v hbot hand himp
    simp only [neg_eq, himp, hbot, Bool.or_false, Bool.not_not]
    cases hφ : v φ with
    | true => simp
    | false =>
      have hΓv : v (conjList Γ) = true :=
        (boolEval_conjList hbot hand himp Γ).mpr fun γ hγ ↦ by
          rw [hΓ γ hγ]; simp [neg_eq, himp, hbot, hφ]
      simp [hΓv]
  exact hn (mem_imp_of_mem_tautology hL ht hneg)

private theorem lConsistent_union_chain {L : Set (TenseFormula ℕ)}
    {S : ℕ → Set (TenseFormula ℕ)} (hmono : ∀ n, S n ⊆ S (n + 1))
    (hc : ∀ n, LConsistent L (S n)) : LConsistent L (⋃ n, S n) := by
  have hle : ∀ {m n}, m ≤ n → S m ⊆ S n := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => exact Set.Subset.rfl
    | succ _ ih => exact ih.trans (hmono _)
  intro Γ hΓ
  have hex : ∃ N : ℕ, ∀ γ ∈ Γ, γ ∈ S N := by
    induction Γ with
    | nil => exact ⟨0, fun _ h ↦ by simp at h⟩
    | cons φ rest ih =>
      rcases Set.mem_iUnion.mp (hΓ φ (by simp)) with ⟨n₁, hn₁⟩
      rcases ih (fun γ hγ ↦ hΓ γ (by simp [hγ])) with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, fun γ hγ ↦ ?_⟩
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hle (le_max_left _ _) hn₁
      · exact hle (le_max_right _ _) (hn₂ γ hγ)
  rcases hex with ⟨N, hN⟩; exact hc N Γ hN

private theorem lConsistent_insert_or_neg {L S : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hc : LConsistent L S) (φ : TenseFormula ℕ) :
    LConsistent L (insert φ S) ∨ LConsistent L (insert φ.neg S) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  rw [lConsistent_iff] at h1 h2; push Not at h1 h2
  rcases h1 with ⟨Γ₁, hΓ₁, hneg₁⟩
  rcases h2 with ⟨Γ₂, hΓ₂, hneg₂⟩
  let Δ₁ := Γ₁.filter (fun γ ↦ decide (γ ≠ φ))
  let Δ₂ := Γ₂.filter (fun γ ↦ decide (γ ≠ φ.neg))
  have hΔ₁ : ∀ γ ∈ Δ₁, γ ∈ S := fun γ hγ ↦ by
    have hf := List.mem_filter.mp hγ
    rcases hΓ₁ γ hf.1 with rfl | hmem
    · simp at hf
    · exact hmem
  have hΔ₂ : ∀ γ ∈ Δ₂, γ ∈ S := fun γ hγ ↦ by
    have hf := List.mem_filter.mp hγ
    rcases hΓ₂ γ hf.1 with rfl | hmem
    · simp at hf
    · exact hmem
  have ht : (((conjList Γ₁).neg).imp (((conjList Γ₂).neg).imp
      ((conjList (Δ₁ ++ Δ₂)).neg))).IsPropTautology := by
    rw [isPropTautology_iff]
    intro v hbot hand himp
    simp only [neg_eq, himp, hbot, Bool.or_false, Bool.not_not]
    cases h1v : v (conjList Γ₁)
    · cases h2v : v (conjList Γ₂)
      · cases h12v : v (conjList (Δ₁ ++ Δ₂))
        · simp
        · exfalso
          have h12 := (boolEval_conjList hbot hand himp _).mp h12v
          cases hφ : v φ
          · have h2f : v (conjList Γ₂) = true :=
              (boolEval_conjList hbot hand himp Γ₂).mpr fun γ hγ ↦ by
                by_cases heq : γ = φ.neg
                · subst heq; simp [neg_eq, himp, hbot, hφ]
                · exact h12 γ (List.mem_append_right _ (List.mem_filter.mpr ⟨hγ, by simp [heq]⟩))
            simp [h2f] at h2v
          · have h1f : v (conjList Γ₁) = true :=
              (boolEval_conjList hbot hand himp Γ₁).mpr fun γ hγ ↦ by
                by_cases heq : γ = φ
                · subst heq; exact hφ
                · exact h12 γ (List.mem_append_left _ (List.mem_filter.mpr ⟨hγ, by simp [heq]⟩))
            simp [h1f] at h1v
      · simp
    · simp
  have hstep := norm_mp hL (mem_imp_of_mem_tautology hL ht hneg₁) hneg₂
  refine hc (Δ₁ ++ Δ₂) (fun γ hγ ↦ ?_) hstep
  rcases List.mem_append.mp hγ with hγ | hγ
  · exact hΔ₁ γ hγ
  · exact hΔ₂ γ hγ

/-- Maximal `L`-consistent set of tense formulas. -/
def MaxConsistent (L w : Set (TenseFormula ℕ)) : Prop :=
  LConsistent L w ∧ ∀ φ : TenseFormula ℕ, φ ∈ w ∨ φ.neg ∈ w

theorem maxConsistent_def :
    MaxConsistent = fun L w : Set (TenseFormula ℕ) ↦
      LConsistent L w ∧ ∀ φ : TenseFormula ℕ, φ ∈ w ∨ φ.neg ∈ w := by rfl

theorem maxConsistent_iff (L w : Set (TenseFormula ℕ)) :
    MaxConsistent L w ↔ LConsistent L w ∧ ∀ φ : TenseFormula ℕ, φ ∈ w ∨ φ.neg ∈ w := by rfl

private noncomputable def lindenbaumSeq (L S : Set (TenseFormula ℕ)) : ℕ → Set (TenseFormula ℕ)
  | 0 => S
  | n + 1 =>
    match Encodable.decode (α := TenseFormula ℕ) n with
    | none => lindenbaumSeq L S n
    | some φ =>
      let prev := lindenbaumSeq L S n
      have := Classical.propDecidable (LConsistent L (insert φ prev))
      if LConsistent L (insert φ prev) then insert φ prev else insert φ.neg prev

private theorem lindenbaumSeq_mono (L S : Set (TenseFormula ℕ)) (n : ℕ) :
    lindenbaumSeq L S n ⊆ lindenbaumSeq L S (n + 1) := by
  dsimp only [lindenbaumSeq]
  cases Encodable.decode (α := TenseFormula ℕ) n with
  | none => exact Set.Subset.rfl
  | some φ => dsimp only; split_ifs <;> exact Set.subset_insert _ _

private theorem lindenbaumSeq_consistent {L S : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hc : LConsistent L S) (n : ℕ) : LConsistent L (lindenbaumSeq L S n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    dsimp only [lindenbaumSeq]
    cases Encodable.decode (α := TenseFormula ℕ) n with
    | none => exact ih
    | some φ =>
      dsimp only
      split_ifs with h1
      · exact h1
      · exact (lConsistent_insert_or_neg hL ih φ).resolve_left h1

/-- Lindenbaum's Lemma: every locally `L`-consistent set extends to a maximal `L`-consistent set.
-/
theorem lindenbaum {L S : Set (TenseFormula ℕ)} (hL : IsNormal L) (hc : LConsistent L S) :
    ∃ w : Set (TenseFormula ℕ), S ⊆ w ∧ MaxConsistent L w := by
  let w := ⋃ n, lindenbaumSeq L S n
  refine ⟨w, Set.subset_iUnion (lindenbaumSeq L S) 0, ?_, ?_⟩
  · exact lConsistent_union_chain (lindenbaumSeq_mono L S) (lindenbaumSeq_consistent hL hc)
  · intro φ
    have hd : Encodable.decode (α := TenseFormula ℕ) (Encodable.encode φ) = some φ :=
      Encodable.encodek φ
    have hstep : φ ∈ lindenbaumSeq L S (Encodable.encode φ + 1) ∨
        φ.neg ∈ lindenbaumSeq L S (Encodable.encode φ + 1) := by
      dsimp only [lindenbaumSeq]; rw [hd]; dsimp only
      split_ifs <;> [exact Or.inl (Set.mem_insert _ _); exact Or.inr (Set.mem_insert _ _)]
    exact hstep.imp (Set.mem_iUnion_of_mem _) (Set.mem_iUnion_of_mem _)

private theorem maxConsistent_mem_of_conjList_imp {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) {Γ : List (TenseFormula ℕ)} {ψ : TenseFormula ℕ}
    (hΓ : ∀ γ ∈ Γ, γ ∈ w) (himp : (conjList Γ).imp ψ ∈ L) : ψ ∈ w := by
  rcases hw.2 ψ with hψ | hneg
  · exact hψ
  · exfalso
    have ht : (((conjList Γ).imp ψ).imp ((conjList (ψ.neg :: Γ)).neg)).IsPropTautology := by
      rw [isPropTautology_iff]; intro v hbot hand himpB
      simp only [neg_eq, conjList_cons, himpB, hand, hbot, Bool.or_false]
      cases v ψ <;> cases v (conjList Γ) <;> simp
    refine hw.1 (ψ.neg :: Γ) (fun γ hγ ↦ ?_) (mem_imp_of_mem_tautology hL ht himp)
    rcases List.mem_cons.mp hγ with rfl | hγ
    · exact hneg
    · exact hΓ γ hγ

/-- Every maximal `L`-consistent set contains `L`. -/
theorem MaxConsistent.subset_of_isNormal {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) : L ⊆ w := by
  intro φ hφ
  have ht : (φ.imp ((conjList []).imp φ)).IsPropTautology := by
    rw [isPropTautology_iff]; intro v _ _ himp; rw [himp, himp]; cases v φ <;> simp
  exact maxConsistent_mem_of_conjList_imp hL hw (fun _ h ↦ by simp at h)
    (mem_imp_of_mem_tautology hL ht hφ)

/-- No maximal `L`-consistent set contains `⊥`. -/
theorem MaxConsistent.bot_not_mem {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) : (.bot : TenseFormula ℕ) ∉ w := by
  intro hbot
  have ht : ((conjList [(.bot : TenseFormula ℕ)]).neg).IsPropTautology := by
    rw [isPropTautology_iff]; intro v hbotB hand himp; simp [neg_eq, himp, hand, hbotB]
  exact hw.1 [.bot] (fun γ hγ ↦ by simp only [List.mem_singleton] at hγ; subst hγ; exact hbot)
    (norm_taut hL ht)

/-- Negation membership in a maximal `L`-consistent set is equivalent to non-membership. -/
theorem MaxConsistent.neg_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (φ : TenseFormula ℕ) : φ.neg ∈ w ↔ φ ∉ w := by
  constructor
  · intro hneg hφ
    have ht : ((conjList [φ, φ.neg]).neg).IsPropTautology := by
      rw [isPropTautology_iff]; intro v hbot hand himp
      simp only [neg_eq, conjList_cons, conjList_nil, top_def, himp, hand, hbot]
      cases v φ <;> simp
    refine hw.1 [φ, φ.neg] (fun γ hγ ↦ ?_) (norm_taut hL ht)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl <;> assumption
  · intro hn; exact (hw.2 φ).resolve_left hn

private theorem maxConsistent_mp {L w : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hw : MaxConsistent L w) {φ ψ : TenseFormula ℕ} (h1 : φ.imp ψ ∈ w) (h2 : φ ∈ w) :
    ψ ∈ w := by
  have ht : ((conjList [φ, φ.imp ψ]).imp ψ).IsPropTautology := by
    rw [isPropTautology_iff]; intro v hbot hand himp
    simp [himp, hand, top_def, neg_eq, hbot]; cases v φ <;> cases v ψ <;> simp
  refine maxConsistent_mem_of_conjList_imp hL hw ?_ (norm_taut hL ht)
  intro γ hγ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl <;> assumption

private theorem maxConsistent_mem_of_tautImp {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) {φ ψ : TenseFormula ℕ}
    (ht : (φ.imp ψ).IsPropTautology) (hφ : φ ∈ w) : ψ ∈ w :=
  maxConsistent_mp hL hw (hw.subset_of_isNormal hL (norm_taut hL ht)) hφ

/-- Conjunction membership in a maximal `L`-consistent set splits into both conjuncts. -/
theorem MaxConsistent.and_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (φ ψ : TenseFormula ℕ) :
    φ.and ψ ∈ w ↔ φ ∈ w ∧ ψ ∈ w := by
  constructor
  · intro handW
    have ht1 : ((φ.and ψ).imp φ).IsPropTautology := by
      rw [isPropTautology_iff]; intro v _ hand himp; simp [himp, hand]; cases v φ <;> simp
    have ht2 : ((φ.and ψ).imp ψ).IsPropTautology := by
      rw [isPropTautology_iff]; intro v _ hand himp
      simp [himp, hand]; cases v φ <;> cases v ψ <;> simp
    exact ⟨maxConsistent_mem_of_tautImp hL hw ht1 handW,
      maxConsistent_mem_of_tautImp hL hw ht2 handW⟩
  · rintro ⟨hφ, hψ⟩
    have ht : (φ.imp (ψ.imp (φ.and ψ))).IsPropTautology := by
      rw [isPropTautology_iff]; intro v _ hand himp
      simp [himp, hand]; cases v φ <;> cases v ψ <;> simp
    exact maxConsistent_mp hL hw (maxConsistent_mem_of_tautImp hL hw ht hφ) hψ

/-- Implication membership in a maximal `L`-consistent set matches classical implication. -/
theorem MaxConsistent.imp_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (φ ψ : TenseFormula ℕ) :
    φ.imp ψ ∈ w ↔ (φ ∈ w → ψ ∈ w) := by
  constructor
  · intro himpW hφ; exact maxConsistent_mp hL hw himpW hφ
  · intro h
    by_cases hφ : φ ∈ w
    · have ht : (ψ.imp (φ.imp ψ)).IsPropTautology := by
        rw [isPropTautology_iff]; intro v _ _ himp
        simp [himp]; cases v φ <;> cases v ψ <;> simp
      exact maxConsistent_mem_of_tautImp hL hw ht (h hφ)
    · have ht : (φ.neg.imp (φ.imp ψ)).IsPropTautology := by
        rw [isPropTautology_iff]; intro v hbot _ himp
        simp [himp, neg_eq, hbot]; cases v φ <;> cases v ψ <;> simp
      exact maxConsistent_mem_of_tautImp hL hw ht ((hw.neg_mem_iff hL φ).mpr hφ)

/-- Disjunction membership in a maximal `L`-consistent set matches classical disjunction. -/
theorem MaxConsistent.or_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (φ ψ : TenseFormula ℕ) :
    φ.or ψ ∈ w ↔ φ ∈ w ∨ ψ ∈ w := by
  rw [or_eq, hw.imp_mem_iff hL, hw.neg_mem_iff hL]; tauto

/-- List-conjunction membership in a maximal `L`-consistent set. -/
theorem MaxConsistent.conjList_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (Γ : List (TenseFormula ℕ)) :
    conjList Γ ∈ w ↔ ∀ γ ∈ Γ, γ ∈ w := by
  induction Γ with
  | nil =>
    have htop : (top : TenseFormula ℕ) ∈ L := norm_taut hL <| by
      rw [isPropTautology_iff]; intro v hbot _ himp; simp [top_def, neg_eq, himp, hbot]
    simpa using hw.subset_of_isNormal hL htop
  | cons φ rest ih => simp [hw.and_mem_iff hL, ih]

/-- List-disjunction membership in a maximal `L`-consistent set. -/
theorem MaxConsistent.disjList_mem_iff {L w : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (hw : MaxConsistent L w) (Γ : List (TenseFormula ℕ)) :
    disjList Γ ∈ w ↔ ∃ γ ∈ Γ, γ ∈ w := by
  induction Γ with
  | nil => simpa using hw.bot_not_mem hL
  | cons φ rest ih => simp [hw.or_mem_iff hL, ih]

private theorem maxConsistent_sep {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}} (hne : u ≠ v) :
    ∃ δ : TenseFormula ℕ, δ ∈ u.val ∧ δ ∉ v.val := by
  by_contra hnone; push Not at hnone; apply hne; apply Subtype.ext; ext φ
  refine ⟨hnone φ, fun hφv ↦ by_contra fun hφu ↦ ?_⟩
  exact (v.property.neg_mem_iff hL φ).mp (hnone φ.neg ((u.property.neg_mem_iff hL φ).mpr hφu)) hφv

/-- Canonical accessibility relation on maximal `L`-consistent sets. -/
def canRel (L : Set (TenseFormula ℕ))
    (u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) : Prop :=
  ∀ φ : TenseFormula ℕ, φ.box0 ∈ u.val → φ ∈ v.val

theorem canRel_def (L : Set (TenseFormula ℕ)) :
    canRel L = fun u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w} ↦
      ∀ φ : TenseFormula ℕ, φ.box0 ∈ u.val → φ ∈ v.val := by rfl

theorem canRel_iff (L : Set (TenseFormula ℕ))
    (u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    canRel L u v ↔ ∀ φ : TenseFormula ℕ, φ.box0 ∈ u.val → φ ∈ v.val := by rfl

/-- Symmetry characterization of the canonical relation via `□₁`. -/
theorem canRel_symm_box1 {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (u v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    canRel L v u ↔ ∀ ψ : TenseFormula ℕ, ψ.box1 ∈ u.val → ψ ∈ v.val := by
  have hdne : ∀ α : TenseFormula ℕ, (α.imp α.neg.neg).IsPropTautology := fun α ↦ by
    rw [isPropTautology_iff]; intro val hbot _ himp; simp [neg_eq, himp, hbot]
  constructor
  · intro hvu ψ hψ
    by_contra hnot
    have hneg : ψ.neg ∈ v.val := (v.property.neg_mem_iff hL ψ).mpr hnot
    have hdia0 : ψ.neg.dia1.box0 ∈ v.val :=
      (v.property.imp_mem_iff hL _ _).mp (v.property.subset_of_isNormal hL
        (mem_axiomT0_inst hL ψ.neg)) hneg
    have hdia : ψ.neg.dia1 ∈ u.val := hvu _ hdia0
    rw [dia1_eq, u.property.neg_mem_iff hL] at hdia
    have hbox :=
      u.property.subset_of_isNormal hL (mem_box1_imp_box1_of_imp hL (norm_taut hL (hdne ψ)))
    exact hdia ((u.property.imp_mem_iff hL _ _).mp hbox hψ)
  · intro huv φ hφ
    by_contra hnot
    have hneg : φ.neg ∈ u.val := (u.property.neg_mem_iff hL φ).mpr hnot
    have hdia1 : φ.neg.dia0.box1 ∈ u.val :=
      (u.property.imp_mem_iff hL _ _).mp (u.property.subset_of_isNormal hL
        (mem_axiomT1_inst hL φ.neg)) hneg
    have hdia : φ.neg.dia0 ∈ v.val := huv _ hdia1
    rw [dia0_eq, v.property.neg_mem_iff hL] at hdia
    have hbox :=
      v.property.subset_of_isNormal hL (mem_box0_imp_box0_of_imp hL (norm_taut hL (hdne φ)))
    exact hdia ((v.property.imp_mem_iff hL _ _).mp hbox hφ)

private theorem box0_conjList_mem {L w : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hw : MaxConsistent L w) {Δ : List (TenseFormula ℕ)} (hΔ : ∀ δ ∈ Δ, δ.box0 ∈ w) :
    (conjList Δ).box0 ∈ w := by
  induction Δ with
  | nil =>
    exact hw.subset_of_isNormal hL <| norm_nec0 hL <| norm_taut hL <| by
      rw [isPropTautology_iff]; intro v hbot _ himp; simp [top_def, neg_eq, himp, hbot]
  | cons δ rest ih =>
    have hδ : δ.box0 ∈ w := hΔ δ (by simp)
    have hrest : (conjList rest).box0 ∈ w := ih fun γ hγ ↦ hΔ γ (by simp [hγ])
    have ht : (δ.imp ((conjList rest).imp (δ.and (conjList rest)))).IsPropTautology := by
      rw [isPropTautology_iff]; intro v _ hand himp
      simp [himp, hand]; cases v δ <;> cases v (conjList rest) <;> simp
    have himpbox : ((conjList rest).imp (δ.and (conjList rest))).box0 ∈ w :=
      (hw.imp_mem_iff hL _ _).mp
        (hw.subset_of_isNormal hL (mem_box0_imp_box0_of_imp hL (norm_taut hL ht))) hδ
    have hK0 := norm_subst hL
      (fun n ↦ if n = 0 then conjList rest else δ.and (conjList rest)) (norm_K0 hL)
    rw [axiomK0_def] at hK0
    simp only [subst_imp, subst_box0, subst_var, ↓reduceIte, Nat.one_ne_zero] at hK0
    exact (hw.imp_mem_iff hL _ _).mp
      ((hw.imp_mem_iff hL _ _).mp (hw.subset_of_isNormal hL hK0) himpbox) hrest

private theorem box1_conjList_mem {L w : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hw : MaxConsistent L w) {Δ : List (TenseFormula ℕ)} (hΔ : ∀ δ ∈ Δ, δ.box1 ∈ w) :
    (conjList Δ).box1 ∈ w := by
  induction Δ with
  | nil =>
    exact hw.subset_of_isNormal hL <| norm_nec1 hL <| norm_taut hL <| by
      rw [isPropTautology_iff]; intro v hbot _ himp; simp [top_def, neg_eq, himp, hbot]
  | cons δ rest ih =>
    have hδ : δ.box1 ∈ w := hΔ δ (by simp)
    have hrest : (conjList rest).box1 ∈ w := ih fun γ hγ ↦ hΔ γ (by simp [hγ])
    have ht : (δ.imp ((conjList rest).imp (δ.and (conjList rest)))).IsPropTautology := by
      rw [isPropTautology_iff]; intro v _ hand himp
      simp [himp, hand]; cases v δ <;> cases v (conjList rest) <;> simp
    have himpbox : ((conjList rest).imp (δ.and (conjList rest))).box1 ∈ w :=
      (hw.imp_mem_iff hL _ _).mp
        (hw.subset_of_isNormal hL (mem_box1_imp_box1_of_imp hL (norm_taut hL ht))) hδ
    have hK1 := norm_subst hL
      (fun n ↦ if n = 0 then conjList rest else δ.and (conjList rest)) (norm_K1 hL)
    rw [axiomK1_def] at hK1
    simp only [subst_imp, subst_box1, subst_var, ↓reduceIte, Nat.one_ne_zero] at hK1
    exact (hw.imp_mem_iff hL _ _).mp
      ((hw.imp_mem_iff hL _ _).mp (hw.subset_of_isNormal hL hK1) himpbox) hrest

/-- Forward modal existence lemma for the canonical Kripke frame. -/
theorem exists_canRel_box0 {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (u : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) {φ : TenseFormula ℕ}
    (hnot : φ.box0 ∉ u.val) :
    ∃ v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}, canRel L u v ∧ φ ∉ v.val := by
  let S : Set (TenseFormula ℕ) := insert φ.neg {ψ | ψ.box0 ∈ u.val}
  have hc : LConsistent L S := by
    intro Γ hΓ hneg
    let Δ := Γ.filter (fun γ ↦ decide (γ ≠ φ.neg))
    have hΔ : ∀ δ ∈ Δ, δ.box0 ∈ u.val := fun δ hδ ↦ by
      have hf := List.mem_filter.mp hδ
      rcases hΓ δ hf.1 with rfl | hmem
      · simp at hf
      · exact hmem
    have himpL := mem_imp_of_mem_tautology hL
      (tautology_conjList_neg_imp_filter (Γ := Γ) (φ := φ)) hneg
    have hboxL := u.property.subset_of_isNormal hL (mem_box0_imp_box0_of_imp hL himpL)
    exact hnot ((u.property.imp_mem_iff hL _ _).mp hboxL (box0_conjList_mem hL u.property hΔ))
  obtain ⟨v, hSv, hv⟩ := lindenbaum hL hc
  exact ⟨⟨v, hv⟩, fun ψ hψ ↦ hSv (Set.mem_insert_of_mem _ hψ),
    (hv.neg_mem_iff hL φ).mp (hSv (Set.mem_insert _ _))⟩

/-- Backward modal existence lemma for the canonical Kripke frame. -/
theorem exists_canRel_box1 {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (u : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) {φ : TenseFormula ℕ}
    (hnot : φ.box1 ∉ u.val) :
    ∃ v : {w : Set (TenseFormula ℕ) // MaxConsistent L w}, canRel L v u ∧ φ ∉ v.val := by
  let S : Set (TenseFormula ℕ) := insert φ.neg {ψ | ψ.box1 ∈ u.val}
  have hc : LConsistent L S := by
    intro Γ hΓ hneg
    let Δ := Γ.filter (fun γ ↦ decide (γ ≠ φ.neg))
    have hΔ : ∀ δ ∈ Δ, δ.box1 ∈ u.val := fun δ hδ ↦ by
      have hf := List.mem_filter.mp hδ
      rcases hΓ δ hf.1 with rfl | hmem
      · simp at hf
      · exact hmem
    have himpL := mem_imp_of_mem_tautology hL
      (tautology_conjList_neg_imp_filter (Γ := Γ) (φ := φ)) hneg
    have hboxL := u.property.subset_of_isNormal hL (mem_box1_imp_box1_of_imp hL himpL)
    exact hnot ((u.property.imp_mem_iff hL _ _).mp hboxL (box1_conjList_mem hL u.property hΔ))
  obtain ⟨v, hSv, hv⟩ := lindenbaum hL hc
  exact ⟨⟨v, hv⟩,
    (canRel_symm_box1 hL u ⟨v, hv⟩).mpr fun ψ hψ ↦ hSv (Set.mem_insert_of_mem _ hψ),
    (hv.neg_mem_iff hL φ).mp (hSv (Set.mem_insert _ _))⟩

/-- Truth Lemma for the canonical Kripke model of a normal tense logic `L`. -/
theorem truth_lemma {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (w : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) (φ : TenseFormula ℕ) :
    Satisfies (canRel L) (fun p ↦ {u | .var p ∈ u.val}) w φ ↔ φ ∈ w.val := by
  induction φ generalizing w with
  | var p => rw [satisfies_var]; rfl
  | bot => rw [satisfies_bot]; exact ⟨False.elim, fun h ↦ absurd h (w.property.bot_not_mem hL)⟩
  | and ψ χ ih₁ ih₂ => rw [satisfies_and, ih₁, ih₂, w.property.and_mem_iff hL]
  | imp ψ χ ih₁ ih₂ => rw [satisfies_imp, ih₁, ih₂, w.property.imp_mem_iff hL]
  | box0 ψ ih =>
    rw [satisfies_box0]
    constructor
    · intro h
      by_contra hnot
      obtain ⟨v, huv, hv⟩ := exists_canRel_box0 hL w hnot
      exact hv ((ih v).mp (h v huv))
    · intro hbox v huv
      exact (ih v).mpr (huv _ hbox)
  | box1 ψ ih =>
    rw [satisfies_box1]
    constructor
    · intro h
      by_contra hnot
      obtain ⟨v, hvu, hv⟩ := exists_canRel_box1 hL w hnot
      exact hv ((ih v).mp (h v hvu))
    · intro hbox v hvu
      exact (ih v).mpr ((canRel_symm_box1 hL w v).mp hvu _ hbox)

/-! ### Bounded Reachability, Connected Components, and Finiteness -/

/-- Symmetric closure of a binary relation `R`. -/
def SymmRel {α : Type*} (R : α → α → Prop) (a b : α) : Prop := R a b ∨ R b a

theorem symmRel_def {α : Type*} (R : α → α → Prop) :
    SymmRel R = fun a b ↦ R a b ∨ R b a := by rfl

@[simp, grind =] theorem symmRel_iff {α : Type*} (R : α → α → Prop) (a b : α) :
    SymmRel R a b ↔ R a b ∨ R b a := by rfl

/-- Worlds reachable from `w₀` in at most `m` symmetric steps of `R`. -/
inductive ReachN {α : Type*} (R : α → α → Prop) (w₀ : α) : ℕ → α → Prop where
  | zero : ReachN R w₀ 0 w₀
  | stay {m : ℕ} {a : α} : ReachN R w₀ m a → ReachN R w₀ (m + 1) a
  | step {m : ℕ} {u a : α} : ReachN R w₀ m u → SymmRel R u a → ReachN R w₀ (m + 1) a

@[simp, grind =] theorem reachN_zero_iff {α : Type*} (R : α → α → Prop) (w₀ a : α) :
    ReachN R w₀ 0 a ↔ a = w₀ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .zero

@[grind =] theorem reachN_succ_iff {α : Type*} (R : α → α → Prop) (w₀ : α)
    (m : ℕ) (a : α) :
    ReachN R w₀ (m + 1) a ↔ ReachN R w₀ m a ∨ ∃ u, ReachN R w₀ m u ∧ SymmRel R u a := by
  constructor
  · intro h
    cases h with
    | stay hm => exact Or.inl hm
    | step hu hsymm => exact Or.inr ⟨_, hu, hsymm⟩
  · rintro (hm | ⟨u, hu, hsymm⟩)
    · exact .stay hm
    · exact .step hu hsymm

theorem reachN_mono {α : Type*} {R : α → α → Prop} {w₀ a : α} {m n : ℕ}
    (hmn : m ≤ n) (h : ReachN R w₀ m a) : ReachN R w₀ n a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simpa using h
  | succ _ ih => rw [← Nat.add_assoc]; exact .stay ih

/-- Bounded symmetric reachability pulls formula membership back along `iterStepDia`. -/
theorem iterStepDia_mem_of_reachN {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {w₀ u : {w : Set (TenseFormula ℕ) // MaxConsistent L w}} {m : ℕ} {γ : TenseFormula ℕ}
    (hreach : ReachN (canRel L) w₀ m u) (hγ : γ ∈ u.val) :
    iterStepDia m γ ∈ w₀.val := by
  induction m generalizing u γ with
  | zero => rw [reachN_zero_iff] at hreach; subst hreach; exact hγ
  | succ m ih =>
    rw [reachN_succ_iff] at hreach
    rw [← iterStepDia_stepDia]
    have ht_self : ∀ ψ : TenseFormula ℕ, (ψ.imp (stepDia ψ)).IsPropTautology := fun ψ ↦ by
      rw [isPropTautology_iff]; intro v hbot _ himp
      rw [stepDia_eq]; simp [or_eq, neg_eq, himp, hbot]; cases v ψ <;> simp
    rcases hreach with hstay | ⟨v, hv, hsymm⟩
    · exact ih hstay (maxConsistent_mem_of_tautImp hL u.property (ht_self γ) hγ)
    · refine ih hv ?_
      rcases hsymm with hvu | huv
      · have hdia0 : γ.dia0 ∈ v.val := by
          by_contra hnot
          rw [dia0_eq, v.property.neg_mem_iff hL] at hnot
          exact (u.property.neg_mem_iff hL γ).mp (hvu _ (not_not.mp hnot)) hγ
        have ht0 : (γ.dia0.imp (stepDia γ)).IsPropTautology := by
          rw [isPropTautology_iff]; intro val hbot _ himp
          rw [stepDia_eq]; simp [or_eq, neg_eq, himp, hbot]; cases val γ.dia0 <;> simp
        exact maxConsistent_mem_of_tautImp hL v.property ht0 hdia0
      · have hdia1 : γ.dia1 ∈ v.val := by
          by_contra hnot
          rw [dia1_eq, v.property.neg_mem_iff hL] at hnot
          exact (u.property.neg_mem_iff hL γ).mp ((canRel_symm_box1 hL v u).mp huv _
            (not_not.mp hnot))
            hγ
        have ht1 : (γ.dia1.imp (stepDia γ)).IsPropTautology := by
          rw [isPropTautology_iff]; intro val hbot _ himp
          rw [stepDia_eq]; simp [or_eq, neg_eq, himp, hbot]; cases val γ.dia1 <;> simp
        exact maxConsistent_mem_of_tautImp hL v.property ht1 hdia1

private theorem exists_point_sep_of_list {α : Type*} {L : Set (TenseFormula ℕ)}
    (hL : IsNormal L) (l : List α)
    (f : α → {w : Set (TenseFormula ℕ) // MaxConsistent L w}) (hf : Function.Injective f) :
    ∃ pt : α → TenseFormula ℕ,
      (∀ x : α, pt x ∈ (f x).val) ∧ (∀ {x y : α}, y ∈ l → x ≠ y → pt x ∉ (f y).val) := by
  classical
  have hsep : ∀ x y : α, ∃ δ : TenseFormula ℕ, δ ∈ (f x).val ∧ (x ≠ y → δ ∉ (f y).val) :=
    fun x y ↦ by
      by_cases hxy : x = y
      · refine ⟨top, ?_, fun hne ↦ (hne hxy).elim⟩
        exact (f x).property.subset_of_isNormal hL (norm_taut hL <| by
          rw [isPropTautology_iff]; intro v hbot _ himp; simp [top_def, neg_eq, himp, hbot])
      · obtain ⟨δ, hδx, hδy⟩ := maxConsistent_sep hL (fun heq ↦ hxy (hf heq))
        exact ⟨δ, hδx, fun _ ↦ hδy⟩
  choose δ hδx hδy using hsep
  refine ⟨fun x ↦ conjList (l.map (δ x)), fun x ↦ ?_, fun {x y} hy hxy hmem ↦ ?_⟩
  · rw [(f x).property.conjList_mem_iff hL]
    intro γ hγ; rcases List.mem_map.mp hγ with ⟨y, _, rfl⟩; exact hδx x y
  · rw [(f y).property.conjList_mem_iff hL] at hmem
    exact hδy x y hxy (hmem _ (List.mem_map.mpr ⟨y, hy, rfl⟩))

private theorem no_inj_reachN_of_tabFormula_mem {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    ¬ ∃ f : Fin (k + 2) → {w : Set (TenseFormula ℕ) // MaxConsistent L w},
      Function.Injective f ∧ ∀ i, ReachN (canRel L) w₀ (k + 1) (f i) := by
  rintro ⟨f, hinj, hreach⟩
  obtain ⟨sep, hsep_self, hsep_ne⟩ := exists_point_sep_of_list hL (List.finRange (k + 2)) f hinj
  let σ : ℕ → TenseFormula ℕ := fun p ↦ if h : p < k + 2 then sep ⟨p, h⟩ else .bot
  have huniq : ∀ i : Fin (k + 2), (uniqueAt k i.val).subst σ ∈ (f i).val := fun i ↦ by
    rw [uniqueAt_def, subst_conjList, (f i).property.conjList_mem_iff hL]
    intro γ hγ
    rcases List.mem_map.mp hγ with ⟨φ, hφ, rfl⟩
    rcases List.mem_map.mp hφ with ⟨j, hj, rfl⟩
    have hjlt : j < k + 2 := List.mem_range.mp hj
    by_cases heq : j = i.val
    · subst heq
      simp only [↓reduceIte, subst_var, σ, i.isLt, ↓reduceDIte, Fin.eta]
      exact hsep_self i
    · have hne : i ≠ ⟨j, hjlt⟩ := fun h ↦ heq (congrArg Fin.val h).symm
      simp only [heq, ↓reduceIte, subst_neg, subst_var, σ, hjlt, ↓reduceDIte]
      exact ((f i).property.neg_mem_iff hL _).mpr (hsep_ne (List.mem_finRange i) hne.symm)
  have hconj :
      (conjList ((List.range (k + 2)).map
        (fun i ↦ iterStepDia (k + 1) (uniqueAt k i)))).subst σ ∈ w₀.val := by
    rw [subst_conjList, w₀.property.conjList_mem_iff hL]
    intro γ hγ
    rcases List.mem_map.mp hγ with ⟨φ, hφ, rfl⟩
    rcases List.mem_map.mp hφ with ⟨i, hi, rfl⟩
    rw [subst_iterStepDia]
    exact iterStepDia_mem_of_reachN hL (hreach ⟨i, List.mem_range.mp hi⟩)
      (huniq ⟨i, List.mem_range.mp hi⟩)
  have htab_subst : (tabFormula k).subst σ ∈ w₀.val :=
    w₀.property.subset_of_isNormal hL (norm_subst hL σ htab)
  rw [tabFormula_def, subst_neg, w₀.property.neg_mem_iff hL] at htab_subst
  exact htab_subst hconj

private theorem reachN_stabilizes_of_no_inj {α : Type*} {R : α → α → Prop} {w₀ : α} {k : ℕ}
    (hno : ¬ ∃ f : Fin (k + 2) → α, Function.Injective f ∧ ∀ i, ReachN R w₀ (k + 1) (f i)) :
    ∀ u : α, Relation.ReflTransGen (SymmRel R) w₀ u → ReachN R w₀ (k + 1) u := by
  classical
  have hstab : ∃ m ≤ k, ∀ u : α, ReachN R w₀ (m + 1) u → ReachN R w₀ m u := by
    by_contra hnot; push Not at hnot
    have hex : ∀ m : ℕ, m ≤ k → ∃ u : α, ReachN R w₀ (m + 1) u ∧ ¬ ReachN R w₀ m u := hnot
    let g : Fin (k + 2) → α := fun i ↦
      if hi : i.val = 0 then w₀ else Classical.choose (hex (i.val - 1) (by omega))
    have hgi : ∀ i : Fin (k + 2), ReachN R w₀ i.val (g i) := fun i ↦ by
      dsimp only [g]; split_ifs with hi
      · rw [hi]; exact .zero
      · have hs := (Classical.choose_spec (hex (i.val - 1) (by omega))).1
        convert hs using 2; omega
    have hgn : ∀ (i : Fin (k + 2)) (hi : i.val ≠ 0), ¬ ReachN R w₀ (i.val - 1) (g i) :=
      fun i hi ↦ by
      dsimp only [g]; simp only [hi, ↓reduceDIte]
      exact (Classical.choose_spec (hex (i.val - 1) (by omega))).2
    refine hno ⟨g, fun i j hij ↦ ?_, fun i ↦ reachN_mono (Nat.le_of_lt_succ i.isLt) (hgi i)⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hgn j (by omega) (hij ▸ reachN_mono (by omega : i.val ≤ j.val - 1) (hgi i))
    · exact hgn i (by omega) (hij.symm ▸ reachN_mono (by omega : j.val ≤ i.val - 1) (hgi j))
  rcases hstab with ⟨m, hm, hstep⟩
  intro u hu
  have hrm : ReachN R w₀ m u := by
    induction hu with
    | refl => exact reachN_mono (Nat.zero_le m) .zero
    | tail _ hsymm ih => exact hstep _ (.step ih hsymm)
  exact reachN_mono (by omega : m ≤ k + 1) hrm

private theorem exists_nodup_list_of_no_fin_inj {α : Type*} {n : ℕ}
    (hno : ¬ ∃ f : Fin n → α, Function.Injective f) :
    ∃ l : List α, l.Nodup ∧ (∀ a : α, a ∈ l) ∧ l.length < n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact False.elim (hno ⟨Fin.elim0, fun i ↦ i.elim0⟩)
  · let P : ℕ → Prop := fun m ↦ ∃ l : List α, l.Nodup ∧ l.length = m
    have hnotn : ¬ P n := by
      rintro ⟨l, hnd, hlen⟩
      exact hno ⟨fun i : Fin n ↦ l[i.val]'(hlen ▸ i.isLt),
        fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)⟩
    let hex : ∃ m : ℕ, ¬ P m := ⟨n, hnotn⟩
    let m₀ := Nat.find hex
    have hm₀_spec : ¬ P m₀ := Nat.find_spec hex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0; have hz : m₀ = 0 := by omega
      rw [hz] at hm₀_spec; exact hm₀_spec ⟨[], List.nodup_nil, rfl⟩
    have hpm : P (m₀ - 1) := by
      by_contra hnotm
      exact Nat.lt_le_asymm (Nat.sub_lt hm₀_pos Nat.one_pos) (Nat.find_min' hex hnotm)
    rcases hpm with ⟨l, hnd, hlen⟩
    have hm₀_le : m₀ ≤ n := Nat.find_min' hex hnotn
    refine ⟨l, hnd, fun a ↦ ?_, by omega⟩
    by_contra hanot
    exact hm₀_spec ⟨a :: l, List.nodup_cons.mpr ⟨hanot, hnd⟩, by simp [hlen]; omega⟩

/-- Connected component of `w₀` in the canonical frame under symmetric reachability. -/
@[expose] def ConnComp (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) : Type :=
  {u : {w : Set (TenseFormula ℕ) // MaxConsistent L w} //
    Relation.ReflTransGen (SymmRel (canRel L)) w₀ u}

theorem connComp_def (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    ConnComp L w₀ =
      {u : {w : Set (TenseFormula ℕ) // MaxConsistent L w} //
        Relation.ReflTransGen (SymmRel (canRel L)) w₀ u} := by rfl

/-- Every connected component `ConnComp L w₀` is nonempty via `w₀` itself. -/
instance instNonemptyConnComp (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    Nonempty (ConnComp L w₀) :=
  ⟨⟨w₀, .refl⟩⟩

/-- Canonical accessibility relation restricted to `ConnComp L w₀`. -/
def connRel (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w})
    (u v : ConnComp L w₀) : Prop :=
  canRel L u.val v.val

theorem connRel_def (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    connRel L w₀ = fun u v : ConnComp L w₀ ↦ canRel L u.val v.val := by rfl

@[simp, grind =] theorem connRel_iff (L : Set (TenseFormula ℕ))
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) (u v : ConnComp L w₀) :
    connRel L w₀ u v ↔ canRel L u.val v.val := by rfl

/-- When `tabFormula k ∈ L`, every connected component of the canonical frame admits a
duplicate-free exhaustive list of length at most `k + 1`. -/
theorem nodup_list_connComp_of_tabFormula_mem {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    ∃ l : List (ConnComp L w₀), l.Nodup ∧ (∀ u : ConnComp L w₀, u ∈ l) ∧ l.length ≤ k + 1 := by
  have hnoR := no_inj_reachN_of_tabFormula_mem hL htab w₀
  have hcomp := reachN_stabilizes_of_no_inj hnoR
  have hno : ¬ ∃ f : Fin (k + 2) → ConnComp L w₀, Function.Injective f := by
    rintro ⟨f, hinj⟩
    exact hnoR ⟨fun i ↦ (f i).val, fun i j hij ↦ hinj (Subtype.ext hij),
      fun i ↦ hcomp _ (f i).property⟩
  obtain ⟨l, hnd, hmem, hlen⟩ := exists_nodup_list_of_no_fin_inj hno
  exact ⟨l, hnd, hmem, Nat.le_of_lt_succ hlen⟩

/-- When `tabFormula k ∈ L`, every connected component of the canonical frame is finite of
cardinality at most `k + 1`. -/
theorem finite_connComp_of_tabFormula_mem {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    Finite (ConnComp L w₀) ∧ Nat.card (ConnComp L w₀) ≤ k + 1 := by
  classical
  obtain ⟨l, hnd, hmem, hlen⟩ := nodup_list_connComp_of_tabFormula_mem hL htab w₀
  let _ : Fintype (ConnComp L w₀) := ⟨l.toFinset, fun u ↦ List.mem_toFinset.mpr (hmem u)⟩
  refine ⟨Finite.of_fintype _, ?_⟩
  rw [Nat.card_eq_fintype_card]
  change l.toFinset.card ≤ k + 1
  rw [List.toFinset_card_of_nodup hnd]; exact hlen

private theorem satisfies_connRel_eq_canonical {L : Set (TenseFormula ℕ)}
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w})
    (u : ConnComp L w₀) (φ : TenseFormula ℕ) :
    Satisfies (connRel L w₀) (fun p ↦ {x : ConnComp L w₀ | .var p ∈ x.val.val}) u φ ↔
      Satisfies (canRel L) (fun p ↦ {x | .var p ∈ x.val}) u.val φ := by
  induction φ generalizing u with
  | var p => rw [satisfies_var, satisfies_var]; rfl
  | bot => rw [satisfies_bot, satisfies_bot]
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih =>
    simp only [satisfies_box0, connRel_iff]
    refine ⟨fun h v huv ↦ ?_, fun h v huv ↦ (ih v).mpr (h v.val huv)⟩
    exact (ih ⟨v, Relation.ReflTransGen.tail u.property (Or.inl huv)⟩).mp (h _ huv)
  | box1 _ ih =>
    simp only [satisfies_box1, connRel_iff]
    refine ⟨fun h v hvu ↦ ?_, fun h v hvu ↦ (ih v).mpr (h v.val hvu)⟩
    exact (ih ⟨v, Relation.ReflTransGen.tail u.property (Or.inr hvu)⟩).mp (h _ hvu)

/-- Component Truth Lemma: truth on `ConnComp L w₀` coincides with formula membership. -/
theorem satisfies_connRel_iff {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w})
    (u : ConnComp L w₀) (φ : TenseFormula ℕ) :
    Satisfies (connRel L w₀) (fun p ↦ {x : ConnComp L w₀ | TenseFormula.var p ∈ x.val.val}) u φ ↔
      φ ∈ u.val.val := by
  rw [satisfies_connRel_eq_canonical, truth_lemma hL]

/-- Every formula of `L` is valid on every finite connected component of the canonical frame. -/
theorem subset_frameLogic_connRel {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    L ⊆ frameLogic (connRel L w₀) := by
  classical
  obtain ⟨l, _, hmem, _⟩ := nodup_list_connComp_of_tabFormula_mem hL htab w₀
  obtain ⟨pointFml, hpt_self, hpt_ne⟩ :=
    exists_point_sep_of_list hL l Subtype.val Subtype.val_injective
  intro φ hφ
  rw [mem_frameLogic_iff, frameValid_iff]
  intro V u
  let σ : ℕ → TenseFormula ℕ := fun p ↦
    disjList ((l.filter (fun x ↦ decide (x ∈ V p))).map pointFml)
  have hsat : Satisfies (connRel L w₀)
      (fun p ↦ {x : ConnComp L w₀ | .var p ∈ x.val.val}) u (φ.subst σ) :=
    (satisfies_connRel_iff hL w₀ u (φ.subst σ)).mpr
      (u.val.property.subset_of_isNormal hL (norm_subst hL σ hφ))
  rw [satisfies_subst] at hsat
  have hV : (fun p ↦ {x : ConnComp L w₀ |
      Satisfies (connRel L w₀) (fun q ↦ {z : ConnComp L w₀ | .var q ∈ z.val.val}) x (σ p)}) =
        V := by
    funext p; ext x
    simp only [Set.mem_ofPred_eq, satisfies_connRel_iff hL w₀]
    rw [x.val.property.disjList_mem_iff hL]
    constructor
    · rintro ⟨γ, hγ, hγx⟩
      rcases List.mem_map.mp hγ with ⟨y, hy, rfl⟩
      have hyeq : y = x := by by_contra hne; exact hpt_ne (hmem x) hne hγx
      subst hyeq; simpa using (List.mem_filter.mp hy).2
    · intro hxV
      refine ⟨pointFml x, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hmem x, ?_⟩, rfl⟩,
        hpt_self x⟩
      simp [hxV]
  rwa [hV] at hsat

/-! ### Finite Frame Disjoint Union and Main Tabularity Equivalence -/

/-- The finite collection of Kripke frames on `Fin (m + 1)` (`m ≤ k`) validating `L`. -/
@[expose] def GoodFinFrames (L : Set (TenseFormula ℕ)) (k : ℕ) : Type :=
  {p : (m : Fin (k + 1)) × (Fin (m.val + 1) → Fin (m.val + 1) → Bool) //
    L ⊆ frameLogic (fun x y ↦ p.2 x y = true)}

theorem goodFinFrames_def (L : Set (TenseFormula ℕ)) (k : ℕ) :
    GoodFinFrames L k =
      {p : (m : Fin (k + 1)) × (Fin (m.val + 1) → Fin (m.val + 1) → Bool) //
        L ⊆ frameLogic (fun x y ↦ p.2 x y = true)} := by rfl

/-- The collection `GoodFinFrames L k` is finite. -/
instance instFiniteGoodFinFrames (L : Set (TenseFormula ℕ)) (k : ℕ) :
    Finite (GoodFinFrames L k) := by
  rw [goodFinFrames_def]; exact inferInstance

/-- Accessibility relation on the disjoint union of all frames in `GoodFinFrames L k`. -/
def disjointUnionRel (L : Set (TenseFormula ℕ)) (k : ℕ)
    (a b : (p : GoodFinFrames L k) × Fin (p.val.1.val + 1)) : Prop :=
  ∃ (p : GoodFinFrames L k) (x y : Fin (p.val.1.val + 1)),
    a = ⟨p, x⟩ ∧ b = ⟨p, y⟩ ∧ p.val.2 x y = true

theorem disjointUnionRel_def (L : Set (TenseFormula ℕ)) (k : ℕ) :
    disjointUnionRel L k = fun a b : (p : GoodFinFrames L k) × Fin (p.val.1.val + 1) ↦
      ∃ (p : GoodFinFrames L k) (x y : Fin (p.val.1.val + 1)),
        a = ⟨p, x⟩ ∧ b = ⟨p, y⟩ ∧ p.val.2 x y = true := by rfl

/-- Satisfaction on the disjoint union of `GoodFinFrames L k` reduces to the component frame. -/
theorem satisfies_disjointUnionRel_iff {L : Set (TenseFormula ℕ)} {k : ℕ}
    (p : GoodFinFrames L k) (V : ℕ → Set ((q : GoodFinFrames L k) × Fin (q.val.1.val + 1)))
    (x : Fin (p.val.1.val + 1)) (φ : TenseFormula ℕ) :
    Satisfies (disjointUnionRel L k) V ⟨p, x⟩ φ ↔
      Satisfies (fun u v ↦ p.val.2 u v = true)
        (fun n ↦ {z : Fin (p.val.1.val + 1) | ⟨p, z⟩ ∈ V n}) x φ := by
  induction φ generalizing x with
  | var _ => rw [satisfies_var, satisfies_var]; rfl
  | bot => rw [satisfies_bot, satisfies_bot]
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih =>
    simp only [satisfies_box0]
    refine ⟨fun h y hy ↦ (ih y).mp (h ⟨p, y⟩ ⟨p, x, y, rfl, rfl, hy⟩), ?_⟩
    rintro h ⟨q, y⟩ ⟨r, x', y', hpx, hqy, hr⟩
    rcases Sigma.ext_iff.mp hpx with ⟨rfl, hx⟩
    rcases Sigma.ext_iff.mp hqy with ⟨rfl, hy⟩
    cases eq_of_heq hx; cases eq_of_heq hy; exact (ih y).mpr (h y hr)
  | box1 _ ih =>
    simp only [satisfies_box1]
    refine ⟨fun h y hy ↦ (ih y).mp (h ⟨p, y⟩ ⟨p, y, x, rfl, rfl, hy⟩), ?_⟩
    rintro h ⟨q, y⟩ ⟨r, y', x', hqy, hpx, hr⟩
    rcases Sigma.ext_iff.mp hpx with ⟨rfl, hx⟩
    rcases Sigma.ext_iff.mp hqy with ⟨rfl, hy⟩
    cases eq_of_heq hx; cases eq_of_heq hy; exact (ih y).mpr (h y hr)

private theorem goodFinFrame_of_maxConsistent {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L)
    (w₀ : {w : Set (TenseFormula ℕ) // MaxConsistent L w}) :
    ∃ (p : GoodFinFrames L k) (e : ConnComp L w₀ ≃ Fin (p.val.1.val + 1)),
      ∀ x y : ConnComp L w₀, connRel L w₀ x y ↔ p.val.2 (e x) (e y) = true := by
  classical
  have ⟨_, hcard⟩ := finite_connComp_of_tabFormula_mem hL htab w₀
  let _ := Fintype.ofFinite (ConnComp L w₀)
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨m, hm⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := ConnComp L w₀)))
  let mfin : Fin (k + 1) := ⟨m, by omega⟩
  let e : ConnComp L w₀ ≃ Fin (mfin.val + 1) := Fintype.equivFinOfCardEq hm
  let r : Fin (mfin.val + 1) → Fin (mfin.val + 1) → Bool := fun x y ↦
    decide (connRel L w₀ (e.symm x) (e.symm y))
  have he : ∀ x y : ConnComp L w₀, connRel L w₀ x y ↔ r (e x) (e y) = true :=
    fun x y ↦ by simp [r]
  have hsub : L ⊆ frameLogic (fun x y ↦ r x y = true) := by
    rw [← frameLogic_eq_of_relIso e he]; exact subset_frameLogic_connRel hL htab w₀
  exact ⟨⟨⟨mfin, r⟩, hsub⟩, e, he⟩

/-- If `tabFormula k ∈ L` and `χ ∉ L`, some small validating frame in `GoodFinFrames L k`
refutes `χ`. -/
theorem goodFinFrame_of_not_mem {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L) {χ : TenseFormula ℕ} (hχ : χ ∉ L) :
    ∃ p : GoodFinFrames L k, χ ∉ frameLogic (fun x y ↦ p.val.2 x y = true) := by
  obtain ⟨w, hSw, hw⟩ := lindenbaum hL (lConsistent_singleton_neg hL hχ)
  obtain ⟨p, e, he⟩ := goodFinFrame_of_maxConsistent hL htab ⟨w, hw⟩
  refine ⟨p, fun hmem ↦ ?_⟩
  let V₂ : ℕ → Set (Fin (p.val.1.val + 1)) := fun n ↦ {z | .var n ∈ (e.symm z).val.val}
  let wComp : ConnComp L ⟨w, hw⟩ := ⟨⟨w, hw⟩, .refl⟩
  have hsat : Satisfies (fun u v ↦ p.val.2 u v = true) V₂ (e wComp) χ :=
    (frameValid_iff _ _).mp ((mem_frameLogic_iff _ _).mp hmem) V₂ (e wComp)
  have hVp : (fun n ↦ e ⁻¹' V₂ n) =
      (fun n ↦ {u : ConnComp L ⟨w, hw⟩ | .var n ∈ u.val.val}) := by
    funext n; ext u; simp [V₂]
  have hsatC := (satisfies_of_relIso e he V₂ wComp χ).mpr hsat
  rw [hVp, satisfies_connRel_iff hL ⟨w, hw⟩ wComp χ] at hsatC
  exact (hw.neg_mem_iff hL χ).mp (hSw rfl) hsatC

/-- Exact disjoint-union characterization: any consistent normal tense logic containing
`tabFormula k` equals `frameLogic (disjointUnionRel L k)`. -/
theorem frameLogic_disjointUnionRel_eq {L : Set (TenseFormula ℕ)} (hnorm : IsNormal L)
    {k : ℕ} (htab : tabFormula k ∈ L) : L = frameLogic (disjointUnionRel L k) := by
  apply Set.Subset.antisymm
  · intro φ hφ
    rw [mem_frameLogic_iff, frameValid_iff]
    intro V ⟨p, x⟩
    rw [satisfies_disjointUnionRel_iff]
    exact (frameValid_iff _ _).mp ((mem_frameLogic_iff _ _).mp (p.property hφ)) _ x
  · intro φ hφ
    by_contra hnot
    obtain ⟨w, hSw, hw⟩ := lindenbaum hnorm (lConsistent_singleton_neg hnorm hnot)
    obtain ⟨p, e, he⟩ := goodFinFrame_of_maxConsistent hnorm htab ⟨w, hw⟩
    let V : ℕ → Set ((q : GoodFinFrames L k) × Fin (q.val.1.val + 1)) := fun n ↦
      {a | ∃ x : Fin (p.val.1.val + 1), a = ⟨p, x⟩ ∧ .var n ∈ (e.symm x).val.val}
    let wComp : ConnComp L ⟨w, hw⟩ := ⟨⟨w, hw⟩, .refl⟩
    have hsat : Satisfies (disjointUnionRel L k) V ⟨p, e wComp⟩ φ :=
      (frameValid_iff _ _).mp ((mem_frameLogic_iff _ _).mp hφ) V ⟨p, e wComp⟩
    rw [satisfies_disjointUnionRel_iff] at hsat
    let V₂ : ℕ → Set (Fin (p.val.1.val + 1)) := fun n ↦ {z | ⟨p, z⟩ ∈ V n}
    have hVp : (fun n ↦ e ⁻¹' V₂ n) =
        (fun n ↦ {u : ConnComp L ⟨w, hw⟩ | .var n ∈ u.val.val}) := by
      funext n; ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, V₂, V]
      constructor
      · rintro ⟨x, hx, hvar⟩
        have hux : e u = x := eq_of_heq (Sigma.ext_iff.mp hx).2
        subst hux; simpa using hvar
      · intro hvar; exact ⟨e u, rfl, by simpa using hvar⟩
    have hsatC := (satisfies_of_relIso e he V₂ wComp φ).mpr hsat
    rw [hVp, satisfies_connRel_iff hnorm ⟨w, hw⟩ wComp φ] at hsatC
    exact (hw.neg_mem_iff hnorm φ).mp (hSw rfl) hsatC

/-- Backward direction of Chagrov–Shehtman's tabularity theorem: every consistent normal tense
logic containing some `tabFormula k` is tabular. -/
theorem isTabular_of_tabFormula_mem {L : Set (TenseFormula ℕ)} (hnorm : IsNormal L)
    (hcons : IsConsistent L) {k : ℕ} (htab : tabFormula k ∈ L) : IsTabular L := by
  classical
  let _ := Fintype.ofFinite (GoodFinFrames L k)
  have _ : Finite ((p : GoodFinFrames L k) × Fin (p.val.1.val + 1)) := inferInstance
  obtain ⟨w₀, _, hw₀⟩ := lindenbaum hnorm (lConsistent_empty hnorm hcons)
  obtain ⟨p₀, _, _⟩ := goodFinFrame_of_maxConsistent hnorm htab ⟨w₀, hw₀⟩
  have _ : Nonempty ((p : GoodFinFrames L k) × Fin (p.val.1.val + 1)) := ⟨⟨p₀, 0⟩⟩
  rw [frameLogic_disjointUnionRel_eq hnorm htab]
  exact isTabular_frameLogic (disjointUnionRel L k)

/-- Chagrov–Shehtman tabularity theorem (Chagrov–Shehtman 1995, Lemma 11): a consistent normal
tense logic is tabular if and only if it contains `tabFormula k` for some `k : ℕ`. -/
theorem isTabular_iff_exists_tabFormula_mem {L : Set (TenseFormula ℕ)} (hnorm : IsNormal L)
    (hcons : IsConsistent L) : IsTabular L ↔ ∃ k : ℕ, tabFormula k ∈ L := by
  constructor
  · intro htab
    rw [isTabular_iff_exists_fin] at htab
    rcases htab with ⟨k, R, rfl⟩
    exact ⟨k, tabFormula_mem_frameLogic R (by rw [Nat.card_fin])⟩
  · rintro ⟨k, hmem⟩
    exact isTabular_of_tabFormula_mem hnorm hcons hmem

/-- Every consistent normal extension of a tabular tense logic is tabular. -/
theorem IsTabular.of_subset {L L' : Set (TenseFormula ℕ)} (htab : IsTabular L)
    (hL' : IsNormal L') (hsub : L ⊆ L') (hcons' : IsConsistent L') : IsTabular L' := by
  obtain ⟨k, hk⟩ := (isTabular_iff_exists_tabFormula_mem htab.isNormal htab.isConsistent).mp htab
  exact isTabular_of_tabFormula_mem hL' hcons' (hsub hk)

/-! ### Base-Case and Sharpness Theorems -/

/-- The one-point reflexive frame validates `tabFormula 0`. -/
theorem tabFormula_zero_mem_frameLogic_reflOne : tabFormula 0 ∈ frameLogic reflOneFrame :=
  tabFormula_mem_frameLogic reflOneFrame (by simp)

/-- The one-point irreflexive frame validates `tabFormula 0`. -/
theorem tabFormula_zero_mem_frameLogic_irreflOne : tabFormula 0 ∈ frameLogic irreflOneFrame :=
  tabFormula_mem_frameLogic irreflOneFrame (by simp)

/-- No tabularity formula belongs to the minimal tense logic $\mathbf{K}_t$. -/
theorem tabFormula_not_mem_ktLogic (k : ℕ) : tabFormula k ∉ ktLogic := by
  let R : Fin (k + 2) → Fin (k + 2) → Prop := fun x y ↦ x.val + 1 = y.val
  intro hmem
  have hval := (frameValid_iff _ _).mp
    ((mem_frameLogic_iff _ _).mp (ktLogic_subset_of_isNormal (isNormal_frameLogic R) hmem))
  let V : ℕ → Set (Fin (k + 2)) := fun p ↦ {x | x.val = p}
  have h0 : Satisfies R V ⟨0, Nat.zero_lt_succ _⟩ (tabFormula k) := hval V ⟨0, Nat.zero_lt_succ _⟩
  rw [tabFormula_def, satisfies_neg, satisfies_conjList] at h0
  apply h0
  intro γ hγ
  rcases List.mem_map.mp hγ with ⟨i, hi, rfl⟩
  have hilt : i < k + 2 := List.mem_range.mp hi
  have huniq : Satisfies R V ⟨i, hilt⟩ (uniqueAt k i) := by
    rw [satisfies_uniqueAt_iff]; intro j _; exact ⟨fun h ↦ h.symm, fun h hmemV ↦ h hmemV.symm⟩
  have hback : ∀ (d : ℕ) (hd : d ≤ i),
      Satisfies R V ⟨i - d, by omega⟩ (iterStepDia d (uniqueAt k i)) := by
    intro d hd; induction d with
    | zero => simpa using huniq
    | succ d ih =>
      rw [iterStepDia_succ, satisfies_stepDia]
      refine Or.inr (Or.inl ⟨⟨i - d, by omega⟩, by dsimp only [R]; omega, ih (by omega)⟩)
  have hfull := hback i le_rfl; simp only [Nat.sub_self] at hfull
  exact satisfies_iterStepDia_mono (by omega : i ≤ k + 1) hfull

/-- The minimal tense logic $\mathbf{K}_t$ is not tabular. -/
theorem not_isTabular_ktLogic : ¬ IsTabular ktLogic := by
  intro htab
  rw [isTabular_iff_exists_tabFormula_mem isNormal_ktLogic isConsistent_ktLogic] at htab
  rcases htab with ⟨k, hk⟩; exact tabFormula_not_mem_ktLogic k hk

end TenseLogic
