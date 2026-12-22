/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.ParameterizedComplexity.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Red-Blue Dominating Set: Kernelization and Compression Lower Bound

Textbook definition and compression lower bound for **Red-Blue Dominating Set** (`RBDS`)
parameterized by `|T|`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Dom–Lokshtanov–Saurabh (2014),
Bodlaender–Jansen–Kratsch (2014), and Fomin–Lokshtanov–Saurabh–Zehavi (2019, Theorem 15.18).
-/

public section

namespace PaperLib.Computability
open _root_.Computability PolyCombinators

/-! ### 1. Complexity Model, Framed Pairs, and Yap's Collapse Theorem -/
namespace RBDSModel
/-- Prefix-framed binary pair embedding built on `encodeFramedBoolLists`. -/
@[expose] def encPairF {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    α × β ↪ List Bool where
  toFun p := encodeFramedBoolLists [encA p.fst, encB p.snd]
  inj' p₁ p₂ h := by
    have hl := encodeFramedBoolLists_injective h; simp only [List.cons.injEq, and_true] at hl
    exact Prod.ext (encA.injective hl.1) (encB.injective hl.2)
/-- Polynomial growth predicate on `ℕ → ℕ`. -/
@[expose] def PolynomiallyBounded (g : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, g n ≤ p.eval n
/-- Polynomial-time equivalence relation with polynomially many classes per input length. -/
structure IsPolyEquivRel {α : Type} (encA : α ↪ List Bool) (r : α → α → Prop) : Prop where
  /-- Equivalence relation proof. -/ equiv : Equivalence r
  /-- Polynomial-time decidability on pairs. -/ decidable_polyTime : ∃ d : α × α → Bool,
    (∀ p, r p.fst p.snd ↔ d p = true) ∧ ComputableInPolyTime (encodeProdList encA encA) encodeBool d
  /-- Polynomial bound on equivalence classes of length `≤ n`. -/
  poly_classes : ∃ p : Polynomial ℕ, ∀ n : ℕ, ∃ reps : Finset α,
    reps.card ≤ p.eval n ∧ ∀ a : α, (encA a).length ≤ n → ∃ b ∈ reps, r a b
/-- OR-cross-composition from `A` into `(B, κB)` over doubly-terminated framed lists. -/
structure IsORCrossComposition {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (κB : β → ℕ) (B : Set β) (r : α → α → Prop) (F : List α → β) (gF : ℕ → ℕ) :
    Prop where
  /-- `F` runs in polynomial time. -/ polyTime :
    ComputableInPolyTime (fun l : List α ↦ encodeFramedBoolLists (l.map encA)) encB F
  /-- Membership characterization on `r`-equivalent lists. -/ mem_iff :
    ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r a b) → (F l ∈ B ↔ ∃ a ∈ l, a ∈ A)
  /-- Parameter bound in terms of max length and `log₂ |l|`. -/ parameter_le :
    ∀ (n : ℕ) (l : List α), l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r a b) →
      (∀ a ∈ l, (encA a).length ≤ n) → κB (F l) ≤ gF (n + Nat.log 2 l.length)
/-- Existence of an OR-cross-composition from `A` into `(B, κB)`. -/
@[expose] def ORCrossComposes {α β : Type} (encA : α ↪ List Bool) (A : Set α) (encB : β ↪ List Bool)
    (κB : β → ℕ) (B : Set β) : Prop := ∃ (r : α → α → Prop) (F : List α → β) (gF : ℕ → ℕ),
  IsPolyEquivRel encA r ∧ PolynomiallyBounded gF ∧ IsORCrossComposition encA encB A κB B r F gF
/-- A polynomial compression of `(A, κA)` into an unparameterized binary language `Z`. -/
structure IsPolyCompression {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α)
    (Z : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ) : Prop where
  /-- `K` runs in time polynomial in `|encA a| + κA a`. -/ polyTime : ∃ T : ℕ → ℕ,
    PolynomiallyBounded T ∧ Nonempty (Turing.TM2ComputableInParamTime encA
      (id : List Bool → List Bool) (fun a ↦ T ((encA a).length + κA a)) K)
  /-- `K` preserves and reflects membership. -/ mem_iff : ∀ a, K a ∈ Z ↔ a ∈ A
  /-- Compressed output length is bounded by `h (κA a)`. -/ length_le : ∀ a, (K a).length ≤ h (κA a)
/-- `(A, κA)` admits a polynomial compression. -/
@[expose] def HasPolyCompression {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) :
    Prop := ∃ (Z : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ),
  PolynomiallyBounded h ∧ IsPolyCompression encA κA A Z K h
/-- `(A, κA)` admits a polynomial kernel. -/
@[expose] def HasPolyKernel {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) : Prop :=
  ∃ (K : α → α) (h : ℕ → ℕ), PolynomiallyBounded h ∧ (∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
    Nonempty (Turing.TM2ComputableInParamTime encA encA (fun a ↦ T ((encA a).length + κA a)) K)) ∧
    (∀ a, K a ∈ A ↔ a ∈ A) ∧ (∀ a, (encA (K a)).length + κA (K a) ≤ h (κA a))
/-- Every polynomial kernel yields a polynomial compression. -/
theorem HasPolyKernel.hasPolyCompression {α : Type} {encA : α ↪ List Bool} {κA : α → ℕ}
    {A : Set α} (hK : HasPolyKernel encA κA A) : HasPolyCompression encA κA A := by
  rcases hK with ⟨K, h, hh, ⟨T, hT, ⟨M⟩⟩, hmem, hlen⟩
  exact ⟨encA '' A, fun a ↦ encA (K a), h, hh, ⟨T, hT, ⟨{ M with outputsFun := M.outputsFun }⟩⟩,
    fun a ↦ ⟨fun ⟨b, hb, hba⟩ ↦ (hmem a).mp (encA.injective hba ▸ hb),
      fun ha ↦ ⟨K a, (hmem a).mpr ha, rfl⟩⟩, fun a ↦ (Nat.le_add_right _ _).trans (hlen a)⟩
/-- Deterministic polynomial time. -/
@[expose] def P {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InP enc A}
/-- Nondeterministic polynomial time. -/
@[expose] def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InNP enc A}
/-- Co-nondeterministic polynomial time. -/
@[expose] def coNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InCoNP enc A}
/-- Non-uniform nondeterministic polynomial time (`NP/poly`). -/
@[expose] def NPPoly {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p q : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool) (adv : ℕ → List Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList enc id) id) encodeBool V ∧
    (∀ n, (adv n).length ≤ p.eval n) ∧ ∀ x, x ∈ L ↔ ∃ w : List Bool,
      w.length ≤ q.eval (enc x).length ∧ V ((x, adv (enc x).length), w) = true}
/-- The `k`-th existential level `Σₖᴾ` of the polynomial-time hierarchy. -/
@[expose] def SigmaP : ℕ → ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)
  | 0, _, enc => P enc
  | k + 1, α, enc => {A | ∃ (q : Polynomial ℕ) (B : Set (α × List Bool)),
      Bᶜ ∈ SigmaP k (encPairF enc (Function.Embedding.refl _)) ∧
      ∀ x : α, x ∈ A ↔ ∃ w : List Bool, w.length ≤ q.eval (enc x).length ∧ (x, w) ∈ B}
/-- The `k`-th universal level `Πₖᴾ` of `PH`. -/
@[expose] def PiP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | Aᶜ ∈ SigmaP k enc}
/-- The polynomial-time hierarchy `PH = ⋃ k, Σₖᴾ`. -/
@[expose] def PH {α : Type} (enc : α ↪ List Bool) : Set (Set α) := ⋃ k : ℕ, SigmaP k enc
end RBDSModel
open RBDSModel
open Finset (mem_filter mem_image mem_attach mem_singleton mem_biUnion mem_insert mem_sdiff
  card_filter_le card_image_le card_biUnion_le card_attach card_insert_le)
open Bool (and_eq_true or_eq_true not_eq_true')
open List (getElem_map getElem_range getElem_ofFn getElem_mem getD_cons_zero getD_cons_succ
  length_map length_range length_ofFn length_cons length_append length_nil map_cons map_nil
  map_map sum_cons sum_nil flatMap_cons flatMap_nil flatMap_assoc append_assoc drop_succ_cons
  drop_zero cons_append nil_append all_eq_true any_eq_true)
open Function.Embedding (refl_apply)
private abbrev gD := @List.getD_eq_getElem
private lemma det {p : Prop} [Decidable p] : (decide p = true) ↔ p := decide_eq_true_iff
private lemma cApp {α β γ : Type*} (f : β → γ) (g : α → β) (x : α) : (f ∘ g) x = f (g x) := rfl
private abbrev encN := encodeBinaryNat
private abbrev encNL := encodeBinaryNatList
private abbrev cTriLen := computableInPolyTime_numTriples_exactThreeCover
private abbrev cAppNL := computableInPolyTime_append_binNatList
private abbrev Pℕ := Polynomial ℕ
private noncomputable abbrev pC (n : ℕ) : Pℕ := Polynomial.C n
private noncomputable abbrev pX : Pℕ := Polynomial.X
private abbrev CPT {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ComputableInPolyTime ea eb f
private abbrev eProd {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) :=
  encodeProdList ea eb
private abbrev encFBL := encodeFramedBoolLists
private abbrev LB : List Bool → List Bool := id
private abbrev E3Of {α : Type} (enc : α ↪ List Bool) := eProd (eProd (eProd enc LB) LB) LB
private abbrev pmono {p : Pℕ} {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  Polynomial.monotone_eval_nat p h
private lemma eAdd (p q : Pℕ) (x : ℕ) : (p + q).eval x = p.eval x + q.eval x := Polynomial.eval_add
private lemma eMul (p q : Pℕ) (x : ℕ) : (p * q).eval x = p.eval x * q.eval x := Polynomial.eval_mul
private lemma eC (c x : ℕ) : (pC c).eval x = c := Polynomial.eval_C
private lemma eX (x : ℕ) : pX.eval x = x := Polynomial.eval_X
private lemma ePow (p : Pℕ) (k x : ℕ) : (p ^ k).eval x = p.eval x ^ k := Polynomial.eval_pow k
private lemma eComp (p q : Pℕ) (x : ℕ) : (p.comp q).eval x = p.eval (q.eval x) := by simp
private abbrev pite := @ComputableInPolyTime.ite
private abbrev cptEq := @computableInPolyTime_of_encode_eq
private abbrev cptRe := @computableInPolyTime_reencode_along
private abbrev lenFBL := length_encodeFramedBoolLists
private abbrev pBuild := @computableInPolyTime_build_binNatList
private abbrev pFlat := @computableInPolyTime_build_flatMap_binNatList
private def rawGetD (L : List Bool) (idx : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then [L.getD (2 * p + 1) false]
    else []
private lemma rawFBL (ls : List (List Bool)) (idx : ℕ) : rawGetD (encFBL ls) idx = ls.getD idx [] :=
  framedGetD_encodeFramedBoolLists ls idx
private lemma sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have := h a List.mem_cons_self; have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [map_cons, sum_cons, length_cons]; nlinarith
private lemma le_eval_comp {p q : Pℕ} {x n m : ℕ} (h1 : x ≤ q.eval m) (h2 : m ≤ p.eval n) :
    x ≤ (q.comp p).eval n := h1.trans (by rw [eComp]; exact pmono h2)
private lemma len_framed2 (u v : List Bool) :
    (encFBL [u, v]).length = 2 * u.length + 2 * v.length + 4 := by simp; omega
private lemma len_framed4 (a b c d : List Bool) : (encFBL [a, b, c, d]).length =
    2 * (a.length + b.length + c.length + d.length) + 8 := by simp; omega
private lemma encPairF_len {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (a : α)
    (b : β) : (encPairF encA encB (a, b)).length = 2 * (encA a).length + 2 * (encB b).length + 4 :=
  len_framed2 (encA a) (encB b)
private lemma encPairF_mono_l {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (a : α)
    (b : β) : (encA a).length ≤ (encPairF encA encB (a, b)).length := by rw [encPairF_len]; omega
private lemma cptRaw : CPT (eProd LB unaryUnit) LB (fun p ↦ rawGetD p.fst p.snd) := by
  let enc := eProd LB unaryUnit; let enc1 := eProd enc unaryUnit
  have hL0 : CPT enc LB Prod.fst := pfst
  have hL1 : CPT enc1 LB (fun q ↦ q.fst.fst) := pfst.comp hL0
  have hdelim : CPT enc1 unaryUnit (fun q ↦ framedDelimCount q.fst.fst q.snd) :=
    (psnd.count_lt (pget_d (pfst.comp hL1) (pmul (pconst 2) psnd)).not).of_eq fun _ ↦ by
      dsimp only [cApp]; rw [← framedDelimCount_def]
  have hbit := (pget_d hL1 (padd (pmul (pconst 2) psnd) (pconst 1))).comp
    (pite (computableInPolyTime_id encodeBool) (pconst (eb := LB) [true])
      (pconst (eb := LB) [false]))
  exact ((pdiv (plen hL0) (pconst 2)).build_flatMap_bool
    (pite ((pget_d hL1 (pmul (pconst 2) psnd)).and (peq hdelim (pfst.comp psnd))) hbit
      (pconst []))).of_eq fun ⟨L, idx⟩ ↦ List.flatMap_congr fun p _ ↦ by
        dsimp only [cApp, id_eq]; split_ifs <;> cases h : L.getD (2 * p + 1) false <;> simp_all
private lemma cptEqL :
    CPT (eProd LB LB) encodeBool (fun p : List Bool × List Bool ↦ decide (p.fst = p.snd)) := by
  have hb1 := pget_d (pfst.comp (pfst : CPT (eProd LB LB) LB _)) psnd
  have hb2 := pget_d (pfst.comp (psnd : CPT (eProd LB LB) LB _)) psnd
  exact ((peq (plen pfst) (plen psnd)).and ((plen pfst).forall_lt ((hb1.and hb2).or
    (hb1.not.and hb2.not)))).of_eq fun ⟨u, v⟩ ↦ Bool.eq_iff_iff.mpr <| by
      simp only [and_eq_true, det, all_eq_true, List.mem_range, or_eq_true, not_eq_true', cApp]
      refine ⟨fun ⟨hl, ha⟩ ↦ List.ext_getElem hl fun i h1 h2 ↦ ?_,
        fun h ↦ h ▸ ⟨rfl, fun i _ ↦ by cases u.getD i false <;> simp⟩⟩
      have hi := ha i h1; rw [gD _ _ h1, gD _ _ h2] at hi
      cases hu : u[i] <;> cases hv : v[i] <;> simp [hu, hv] at hi ⊢
private lemma encPF {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    CPT (eProd encA encB) (encPairF encA encB) id :=
  cptEq (((pfst.comp ((computableInPolyTime_id LB).reencode (ea := encA) (eb := LB) fun _ ↦ rfl) :
    CPT (eProd encA encB) LB (fun p ↦ encA p.fst)).prodMk
    (((psnd.comp ((computableInPolyTime_id LB).reencode (ea := encB) (eb := LB) fun _ ↦ rfl) :
      CPT (eProd encA encB) LB (fun p ↦ encB p.snd)).prodMk
      (pconst (eb := encFBL) ([] : List (List Bool)))).comp
      computableInPolyTime_framedBoolLists_cons)).comp computableInPolyTime_framedBoolLists_cons)
    fun _ ↦ rfl
private lemma decPF {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    CPT (encPairF encA encB) (eProd encA encB) id := by
  have hraw : CPT (encPairF encA encB) LB (fun p ↦ encPairF encA encB p) :=
    (computableInPolyTime_id LB).reencode fun _ ↦ rfl
  exact (cptEq (ec := encA) ((hraw.prodMk (pconst 0)).comp cptRaw) fun p ↦ by
    change encA p.fst = rawGetD (encFBL [encA p.fst, encB p.snd]) 0; rw [rawFBL]; rfl).prodMk
    (cptEq (ec := encB) ((hraw.prodMk (pconst 1)).comp cptRaw) fun p ↦ by
      change encB p.snd = rawGetD (encFBL [encA p.fst, encB p.snd]) 1; rw [rawFBL]; rfl)
private lemma encPairF_12 {α : Type} (enc : α ↪ List Bool) :
    CPT (eProd (eProd enc LB) LB) (encPairF (encPairF enc (.refl _)) (.refl _)) id :=
  ((pfst.comp (encPF enc (.refl _))).prodMk psnd).comp (encPF (encPairF enc (.refl _)) (.refl _))
private lemma cptParam {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {Q : Pℕ}
    (M : Turing.TM2ComputableInParamTime ea eb (fun a ↦ Q.eval (ea a).length) f) : CPT ea eb f :=
  computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := Q, outputsFun := M.outputsFun }⟩
private lemma cptPoly {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (p : Pℕ) :
    CPT ea unaryUnit (fun x ↦ p.eval (ea x).length) := by
  refine (computableInPolyTime_length ea).comp (?_ : CPT unaryUnit unaryUnit (fun n ↦ p.eval n))
  induction p using Polynomial.induction_on' with
  | add _ _ ihr ihs => exact (padd ihr ihs).of_eq fun _ ↦ by simp
  | monomial k c =>
    have hpow : ∀ m, CPT unaryUnit unaryUnit (fun n ↦ n ^ m) := fun m ↦ by
      induction m with
      | zero => exact (pconst 1).of_eq fun _ ↦ by simp
      | succ _ ih =>
        exact (pmul ih (computableInPolyTime_id unaryUnit)).of_eq fun _ ↦ by simp [pow_succ]
    exact (pmul (pconst c) (hpow k)).of_eq fun _ ↦ by simp [Polynomial.eval_monomial]
private lemma rawAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : CPT ea LB f) (k : ℕ) : CPT ea LB (fun x ↦ rawGetD (f x) k) :=
  (hf.prodMk (pconst k)).comp cptRaw
private lemma evalAt {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (eb : β ↪ List Bool)
    {f : α → β} (hf : CPT ea eb f) (q : Pℕ) : CPT ea unaryUnit (fun x ↦ q.eval (eb (f x)).length) :=
  hf.comp (cptPoly eb q)
private lemma SigmaP_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : Type} (enc : α ↪ List Bool) :
    SigmaP k₁ enc ⊆ SigmaP k₂ enc := by
  have hstep : ∀ (m : ℕ) {β : Type} {eB : β ↪ List Bool} {C : Set β},
      C ∈ SigmaP m eB → C ∈ SigmaP (m + 1) eB := fun m ↦ by
    induction m with
    | zero =>
      intro β eB C hC; rcases inP_iff.mp hC with ⟨d, hd, hdP⟩
      exact ⟨0, {p | p.fst ∈ C}, inP_iff.mpr ⟨fun p ↦ !(d p.fst), fun _ ↦ by simp [hd],
        ((decPF eB (.refl _)).comp (pfst.comp hdP)).not⟩,
        fun _ ↦ ⟨fun hx ↦ ⟨[], Nat.zero_le _, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩⟩
    | succ _ ih => intro _ _ _ ⟨q, B, hBc, hCB⟩; exact ⟨q, B, ih hBc, hCB⟩
  induction hk with | refl => exact Set.Subset.rfl | @step m _ ih => exact fun _ h ↦ hstep m (ih h)
private lemma SigmaP_one_eq_NP {α : Type} (enc : α ↪ List Bool) : SigmaP 1 enc = NP enc := by
  ext A; constructor
  · rintro ⟨q, B, hBc, hAB⟩; rcases inP_iff.mp hBc with ⟨d, hd, hdP⟩
    refine inNP_iff.mpr ⟨q, fun p ↦ !(d p), ((encPF enc (.refl _)).comp hdP).not, fun x ↦ ?_⟩
    rw [hAB x]; exact exists_congr fun w ↦ and_congr_right fun _ ↦ by
      have h1 := hd (x, w); cases h2 : d (x, w) <;> simp [h2] at h1 ⊢ <;> tauto
  · intro hA; rcases inNP_iff.mp hA with ⟨q, V, hVP, hVA⟩
    exact ⟨q, {p | V p = true}, inP_iff.mpr ⟨fun p ↦ !(V p), fun _ ↦ by simp,
      ((decPF enc (.refl _)).comp hVP).not⟩, hVA⟩
private lemma SigmaP_three_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SigmaP 3 enc ↔ ∃ (q₁ q₂ q₃ : Pℕ) (V : ((α × List Bool) × List Bool) × List Bool → Bool),
      CPT (E3Of enc) encodeBool V ∧ ∀ x : α, x ∈ A ↔
        ∃ w₁ : List Bool, w₁.length ≤ q₁.eval (enc x).length ∧
          ∀ w₂ : List Bool, w₂.length ≤ q₂.eval (encPairF enc (.refl _) (x, w₁)).length →
            ∃ w₃ : List Bool, w₃.length ≤
              q₃.eval (encPairF (encPairF enc (.refl _)) (.refl _) ((x, w₁), w₂)).length ∧
              V (((x, w₁), w₂), w₃) = true := by
  let e1 := encPairF enc (.refl _); let e2 := encPairF e1 (.refl _); let e3 := encPairF e2 (.refl _)
  have h13 : CPT (E3Of enc) e3 id :=
    ((pfst.comp (encPairF_12 enc)).prodMk psnd).comp (encPF e2 (.refl _))
  have h31 : CPT e3 (E3Of enc) id := (decPF e2 (.refl _)).comp ((pfst.comp
    ((decPF e1 (.refl _)).comp ((pfst.comp (decPF enc (.refl _))).prodMk psnd))).prodMk psnd)
  constructor
  · rintro ⟨q₁, B₁, ⟨q₂, B₂, ⟨q₃, B₃, hB₃c, hB₂⟩, hB₁c⟩, hA⟩
    rcases inP_iff.mp hB₃c with ⟨d, hd, hdP⟩
    refine ⟨q₁, q₂, q₃, fun z ↦ !(d z), (h13.comp hdP).not, fun x ↦ ?_⟩
    rw [hA x]; refine exists_congr fun w₁ ↦ and_congr_right fun _ ↦ ?_
    rw [← Set.notMem_compl_iff, hB₁c]; push Not
    refine forall_congr' fun w₂ ↦ imp_congr_right fun _ ↦ ?_
    rw [show ((x, w₁), w₂) ∉ B₂ ↔ ((x, w₁), w₂) ∈ B₂ᶜ from Iff.rfl, hB₂]
    exact exists_congr fun w₃ ↦ and_congr_right fun _ ↦ by
      have h3 := hd (((x, w₁), w₂), w₃); cases h4 : d (((x, w₁), w₂), w₃) <;>
        simp [h4] at h3 ⊢ <;> tauto
  · rintro ⟨q₁, q₂, q₃, V, hVP, hA⟩
    let B₃ : Set (((α × List Bool) × List Bool) × List Bool) := {z | V z = true}
    let B₂ := {p : (α × List Bool) × List Bool | ¬ ∃ w₃, w₃.length ≤ q₃.eval (e2 p).length ∧
      (p, w₃) ∈ B₃}
    let B₁ := {p : α × List Bool | ∀ w₂, w₂.length ≤ q₂.eval (e1 p).length → (p, w₂) ∉ B₂}
    exact ⟨q₁, B₁, ⟨q₂, B₂, ⟨q₃, B₃,
        inP_iff.mpr ⟨fun z ↦ !(V z), fun _ ↦ by simp [B₃], (h31.comp hVP).not⟩,
        fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B₂, not_not]; rfl⟩,
        fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B₁, not_forall, not_not,
          exists_prop]; rfl⟩,
      fun x ↦ by rw [hA x]; simp only [Set.mem_ofPred_eq, B₁, B₂, B₃, not_not]; rfl⟩
private lemma PiP_three_subset_SigmaP_three_of_coNP_subset_NPPoly
    (hsub : ∀ {γ : Type} (encG : γ ↪ List Bool), coNP encG ⊆ NPPoly encG)
    {α : Type} (enc : α ↪ List Bool) : PiP 3 enc ⊆ SigmaP 3 enc := by
  intro A ⟨q₁, B₁, ⟨q₂, B₂, hB₂c, hB₁c⟩, hAc⟩
  let e1 := encPairF enc (.refl _); let e2 := encPairF e1 (.refl _); rw [SigmaP_one_eq_NP] at hB₂c
  rcases hsub e2 (inCoNP_iff_compl_inNP.mpr hB₂c) with ⟨pA, qA, V, adv, hVP, hadvLen, hVB₂⟩
  rcases inNP_iff.mp hB₂c with ⟨qCo, VCo, hVCoP, hVCo⟩; let s1 := pC 2 * pX + pC 2 * q₁ + pC 4
  let q₂' := q₂.comp s1; let s2 := pC 2 * s1 + pC 2 * q₂' + pC 4
  let pA' := pA.comp s2; let qA' := qA.comp s2; let qCo' := qCo.comp s2
  let Qadv := (s2 + pC 1) * (pC 2 * pA' + pC 2)
  let Quni := pC 1 + pC 2 * (q₁ + q₂' + qA' + qCo') + pC 8; let Qex := pC 2 * (q₂' + qA') + pC 4
  let Vchk : ((α × List Bool) × List Bool) × List Bool → Bool := fun ⟨⟨⟨x, a⟩, u⟩, e⟩ ↦
    match u with
    | [] => true
    | true :: y1 => if y1.length ≤ q₁.eval (enc x).length then
        let y2 := rawGetD e 0; let w := rawGetD e 1; let p2 := (e2 ((x, y1), y2)).length
        decide (y2.length ≤ q₂.eval (e1 (x, y1)).length) && decide (w.length ≤ qA.eval p2) &&
          V ((((x, y1), y2), rawGetD a p2), w) else true
    | false :: r =>
      let y1 := rawGetD r 0; let y2 := rawGetD r 1; let w := rawGetD r 2; let wC := rawGetD r 3
      let p2 := (e2 ((x, y1), y2)).length
      if (decide (p2 ≤ s2.eval (enc x).length) && decide (w.length ≤ qA.eval p2) &&
          decide (wC.length ≤ qCo.eval p2) && V ((((x, y1), y2), rawGetD a p2), w)) = true
      then !(VCo (((x, y1), y2), wC)) else true
  have hVchkP : CPT (E3Of enc) encodeBool Vchk := by
    have hx : CPT (E3Of enc) enc (fun z ↦ z.fst.fst.fst) := pfst.comp (pfst.comp pfst)
    have ha : CPT (E3Of enc) LB (fun z ↦ z.fst.fst.snd) := pfst.comp (pfst.comp psnd)
    have hu : CPT (E3Of enc) LB (fun z ↦ z.fst.snd) := pfst.comp psnd
    have hrest := polyTime_list_drop hu (pconst 1); have he : CPT (E3Of enc) LB Prod.snd := psnd
    have hy2T := rawAt he 0; have hwT := rawAt he 1
    have hp1T := (hx.prodMk hrest).comp (encPF enc (.refl _))
    have hp2T := ((hx.prodMk hrest).prodMk hy2T).comp (encPairF_12 enc)
    have hbrT := pite (ple (plen hrest) (evalAt enc hx q₁))
      (((ple (plen hy2T) (evalAt e1 hp1T q₂)).and (ple (plen hwT) (evalAt e2 hp2T qA))).and
        (((hp2T.prodMk ((ha.prodMk (hp2T.comp (computableInPolyTime_length e2))).comp
          cptRaw)).prodMk hwT).comp hVP)) (pconst true)
    have hy1F := rawAt hrest 0; have hy2F := rawAt hrest 1
    have hwF := rawAt hrest 2; have hwCoF := rawAt hrest 3
    have hp2F := ((hx.prodMk hy1F).prodMk hy2F).comp (encPairF_12 enc)
    have hpl2F := hp2F.comp (computableInPolyTime_length e2)
    have hbrF := pite ((((ple hpl2F (evalAt enc hx s2)).and
      (ple (plen hwF) (evalAt e2 hp2F qA))).and (ple (plen hwCoF) (evalAt e2 hp2F qCo))).and
      (((hp2F.prodMk ((ha.prodMk hpl2F).comp cptRaw)).prodMk hwF).comp hVP))
      (((hp2F.prodMk hwCoF).comp hVCoP).not) (pconst true)
    exact (pite (peq (plen hu) (pconst 0)) (pconst true)
      (pite (pget_d hu (pconst 0)) hbrT hbrF)).of_eq fun ⟨⟨⟨_, _⟩, u⟩, _⟩ ↦ by
      cases u with | nil => simp [Vchk] | cons b _ => cases b <;> simp [Vchk]
  refine SigmaP_three_iff.mpr ⟨Qadv, Quni, Qex, Vchk, hVchkP, fun x ↦ ?_⟩; set n := (enc x).length
  have hle1 (y1 : List Bool) (h : y1.length ≤ q₁.eval n) : (e1 (x, y1)).length ≤ s1.eval n := by
    simp only [e1, encPairF_len, refl_apply, s1, eAdd, eMul, eC, eX, n] at h ⊢; omega
  have hle2 (y1 y2 : List Bool) (h1 : y1.length ≤ q₁.eval n) (h2 : y2.length ≤ q₂'.eval n) :
      (e2 ((x, y1), y2)).length ≤ s2.eval n := by
    have := hle1 y1 h1; simp only [e2, encPairF_len, refl_apply, s2, eAdd, eMul, eC] at h2 ⊢; omega
  have hn1 (a : List Bool) : n ≤ (e1 (x, a)).length := encPairF_mono_l enc (.refl _) x a
  have hn2 (a u : List Bool) : n ≤ (e2 ((x, a), u)).length :=
    (hn1 a).trans (encPairF_mono_l e1 (.refl _) (x, a) u)
  constructor
  · intro hxA; set M := s2.eval n; let a := encFBL ((List.range (M + 1)).map adv)
    have ha_len : a.length ≤ Qadv.eval n := by
      rw [lenFBL, map_map, length_map, length_range]
      have := sum_map_le_mul (List.range (M + 1)) (List.length ∘ adv) (pA'.eval n) fun i hi ↦
        le_eval_comp (hadvLen i) (by simp at hi; omega)
      simp only [length_range, Qadv, eMul, eAdd, eC] at this ⊢; nlinarith
    have hgetA (idx : ℕ) (hidx : idx ≤ M) : rawGetD a idx = adv idx := by
      rw [rawFBL, gD _ _ (by simp; omega), getElem_map, getElem_range]
    refine ⟨a, ha_len, fun u _ ↦ ?_⟩; cases u with
    | nil => exact ⟨[], Nat.zero_le _, rfl⟩
    | cons b rest => cases b with
      | false =>
        refine ⟨[], Nat.zero_le _, ?_⟩; dsimp only [Vchk]; split_ifs with hc
        · simp only [and_eq_true, det] at hc; rcases hc with ⟨⟨⟨hM, hw⟩, hC⟩, hV⟩
          rw [hgetA _ hM] at hV
          simp [Bool.eq_false_iff.mpr fun ht ↦ ((hVCo _).mpr ⟨_, hC, ht⟩)
            ((hVB₂ _).mpr ⟨_, hw, hV⟩)]
        · rfl
      | true =>
        by_cases hy1 : rest.length ≤ q₁.eval n
        · obtain ⟨y2, hy2, hy2B⟩ := (hB₁c (x, rest)).mp (fun h ↦ ((hAc x).mpr ⟨rest, hy1, h⟩) hxA)
          obtain ⟨w, hw, hVw⟩ := (hVB₂ ((x, rest), y2)).mp hy2B
          have hy2' : y2.length ≤ q₂'.eval n := le_eval_comp hy2 (hle1 rest hy1)
          have hM : (e2 ((x, rest), y2)).length ≤ M := hle2 rest y2 hy1 hy2'
          have hw' : w.length ≤ qA'.eval n := le_eval_comp hw hM
          refine ⟨encFBL [y2, w], (show (encFBL [y2, w]).length ≤ Qex.eval n by
            rw [len_framed2]; simp only [Qex, eAdd, eMul, eC]; omega).trans (pmono (hn2 a _)), ?_⟩
          simp only [Vchk, hy1, ↓reduceIte, rawFBL, getD_cons_zero, getD_cons_succ, and_eq_true,
            det, n]; exact ⟨⟨hy2, hw⟩, by rw [hgetA _ hM]; exact hVw⟩
        · exact ⟨[], Nat.zero_le _, by simp only [Vchk, hy1, ↓reduceIte, n]⟩
  · rintro ⟨a, _, hall⟩; by_contra hxAc; obtain ⟨y1, hy1, hy1B1⟩ := (hAc x).mp hxAc
    have hy1n : y1.length ≤ q₁.eval n := hy1
    obtain ⟨e, _, he⟩ := hall (true :: y1) ((show (true :: y1).length ≤ Quni.eval n by
      simp only [length_cons, Quni, eAdd, eMul, eC]; omega).trans (pmono (hn1 a)))
    simp only [Vchk, hy1, ↓reduceIte, and_eq_true, det] at he
    rcases he with ⟨⟨hy2, hw⟩, hVt⟩; set y2 := rawGetD e 0; set w := rawGetD e 1
    have hy2' : y2.length ≤ q₂'.eval n := le_eval_comp hy2 (hle1 y1 hy1n)
    have hpl2M : (e2 ((x, y1), y2)).length ≤ s2.eval n := hle2 y1 y2 hy1n hy2'
    have hw' : w.length ≤ qA'.eval n := le_eval_comp hw hpl2M
    have hmemB2 : ((x, y1), y2) ∈ B₂ := by
      by_contra hnotB2; obtain ⟨wCo, hwCo, hVCoT⟩ := (hVCo ((x, y1), y2)).mp hnotB2
      have hwCo' : wCo.length ≤ qCo'.eval n := le_eval_comp hwCo hpl2M
      let rest := encFBL [y1, y2, w, wCo]
      obtain ⟨_, _, hchk⟩ := hall (false :: rest) ((show (false :: rest).length ≤ Quni.eval n by
        rw [length_cons, len_framed4]; simp only [Quni, eAdd, eMul, eC]; omega).trans
        (pmono (hn1 a)))
      have hpl2M' : (e2 ((x, y1), y2)).length ≤ s2.eval (enc x).length := hpl2M
      have hwCo2 : wCo.length ≤ qCo.eval (e2 ((x, y1), y2)).length := hwCo
      simp only [Vchk, rest, rawFBL, getD_cons_zero, getD_cons_succ, hpl2M', hw, hwCo2, hVt, hVCoT,
        decide_true, Bool.true_and, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hchk
    exact (hB₁c (x, y1)).mpr ⟨y2, hy2, hmemB2⟩ hy1B1
private lemma SigmaP_three_collapse_step
    (h3 : ∀ {γ : Type} (encG : γ ↪ List Bool), PiP 3 encG ⊆ SigmaP 3 encG)
    {k : ℕ} (hih : ∀ {γ : Type} (encG : γ ↪ List Bool), SigmaP k encG ⊆ SigmaP 3 encG)
    {α : Type} (enc : α ↪ List Bool) : SigmaP (k + 1) enc ⊆ SigmaP 3 enc := by
  intro A ⟨q, B, hBc, hAB⟩
  rcases SigmaP_three_iff.mp (h3 _ (hih _ hBc)) with ⟨q₁, q₂, q₃, V, hVP, hBV⟩
  let e1 := encPairF enc (.refl _); let e1' := encPairF e1 (.refl _)
  let e2' := encPairF e1' (.refl _)
  let s := pC 2 * pX + pC 2 * q + pC 4; let q₁' := q₁.comp s; let qz := pC 2 * (q + q₁') + pC 4
  let s' := pC 2 * s + pC 2 * q₁' + pC 4; let q₂' := q₂.comp s'
  let s2' := pC 2 * s' + pC 2 * q₂' + pC 4; let q₃' := q₃.comp s2'
  let V' : ((α × List Bool) × List Bool) × List Bool → Bool := fun ⟨⟨⟨x, wc⟩, w2⟩, w3⟩ ↦
    let w := rawGetD wc 0; let u := rawGetD wc 1
    decide (w.length ≤ q.eval (enc x).length) && decide (u.length ≤ q₁.eval (e1 (x, w)).length) &&
      if w2.length ≤ q₂.eval (e1' ((x, w), u)).length then
        decide (w3.length ≤ q₃.eval (e2' (((x, w), u), w2)).length) && V ((((x, w), u), w2), w3)
      else true
  have hV'P : CPT (E3Of enc) encodeBool V' := by
    have hx : CPT (E3Of enc) enc (fun z ↦ z.fst.fst.fst) := pfst.comp (pfst.comp pfst)
    have hwc : CPT (E3Of enc) LB (fun z ↦ z.fst.fst.snd) := pfst.comp (pfst.comp psnd)
    have hw2 : CPT (E3Of enc) LB (fun z ↦ z.fst.snd) := pfst.comp psnd
    have hw := rawAt hwc 0; have hu := rawAt hwc 1
    have hp1 := (hx.prodMk hw).comp (encPF enc (.refl _))
    have hp1' := (hp1.prodMk hu).comp (encPF e1 (.refl _))
    have hp2' := (hp1'.prodMk hw2).comp (encPF e1' (.refl _))
    exact (((ple (plen hw) (evalAt enc hx q)).and (ple (plen hu) (evalAt e1 hp1 q₁))).and
      (pite (ple (plen hw2) (evalAt e1' hp1' q₂)) ((ple (plen psnd) (evalAt e2' hp2' q₃)).and
          ((((hp1.prodMk hu).prodMk hw2).prodMk psnd).comp hVP)) (pconst true))).of_eq fun _ ↦ by
      dsimp only [V', cApp, id_eq]; simp only [det]
  refine SigmaP_three_iff.mpr ⟨qz, q₂', q₃', V', hV'P, fun x ↦ ?_⟩; set n := (enc x).length
  have hs_le (w : List Bool) (hw : w.length ≤ q.eval n) : (e1 (x, w)).length ≤ s.eval n := by
    simp only [e1, encPairF_len, refl_apply, s, eAdd, eMul, eC, eX, n] at hw ⊢; omega
  have hs'_le (w u : List Bool) (hw : w.length ≤ q.eval n) (hu : u.length ≤ q₁'.eval n) :
      (e1' ((x, w), u)).length ≤ s'.eval n := by
    have := hs_le w hw; simp only [e1', encPairF_len, refl_apply, s', eAdd, eMul, eC] at hu ⊢; omega
  have hn1 (wc : List Bool) : n ≤ (e1 (x, wc)).length := encPairF_mono_l enc (.refl _) x wc
  have hn2 (wc w2 : List Bool) : n ≤ (e1' ((x, wc), w2)).length :=
    (hn1 wc).trans (encPairF_mono_l e1 (.refl _) (x, wc) w2)
  rw [hAB x]; constructor
  · rintro ⟨w, hw, hwB⟩; have hwn : w.length ≤ q.eval n := hw
    obtain ⟨u, hu, huV⟩ := (hBV (x, w)).mp hwB
    have hu' : u.length ≤ q₁'.eval n := le_eval_comp hu (hs_le w hwn); let wc := encFBL [w, u]
    refine ⟨wc, by rw [len_framed2]; simp only [qz, eAdd, eMul, eC]; omega, fun w2 _ ↦ ?_⟩
    by_cases hw2 : w2.length ≤ q₂.eval (e1' ((x, w), u)).length
    · obtain ⟨w3, hw3, hVw3⟩ := huV w2 hw2
      have hw2' : w2.length ≤ q₂'.eval n := le_eval_comp hw2 (hs'_le w u hwn hu')
      have he2'_le : (e2' (((x, w), u), w2)).length ≤ s2'.eval n := by
        have := hs'_le w u hwn hu'
        simp only [e2', encPairF_len, refl_apply, s2', eAdd, eMul, eC] at hw2' ⊢; omega
      refine ⟨w3, (le_eval_comp hw3 he2'_le).trans (pmono (hn2 wc w2)), ?_⟩
      simp only [V', wc, rawFBL, getD_cons_zero, getD_cons_succ, hw2, ↓reduceIte, and_eq_true, det]
      exact ⟨⟨hw, hu⟩, hw3, hVw3⟩
    · exact ⟨[], Nat.zero_le _, by simp only [V', wc, rawFBL, getD_cons_zero, getD_cons_succ, hw2,
        ↓reduceIte, Bool.and_true, and_eq_true, det]; exact ⟨hw, hu⟩⟩
  · rintro ⟨wc, _, hall⟩; obtain ⟨_, _, hnil⟩ := hall [] (Nat.zero_le _); dsimp only [V'] at hnil
    have hwu := ((and_eq_true _ _).mp hnil).1; simp only [and_eq_true, det] at hwu
    let w := rawGetD wc 0; let u := rawGetD wc 1; have hwn : w.length ≤ q.eval n := hwu.1
    have hu' : u.length ≤ q₁'.eval n := le_eval_comp hwu.2 (hs_le w hwn)
    refine ⟨w, hwu.1, (hBV (x, w)).mpr ⟨u, hwu.2, fun w2 hw2 ↦ ?_⟩⟩
    obtain ⟨w3, _, hV'⟩ := hall w2
      ((le_eval_comp hw2 (hs'_le w u hwn hu')).trans (pmono (hn1 wc)))
    dsimp only [V'] at hV'; have h2 := ((and_eq_true _ _).mp hV').2
    have hw2' : w2.length ≤ q₂.eval (e1' ((x, rawGetD wc 0), rawGetD wc 1)).length := hw2
    simp only [hw2', ↓reduceIte, and_eq_true, det] at h2; exact ⟨w3, h2.1, h2.2⟩
private theorem PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (hsub : ∀ {γ : Type} (encG : γ ↪ List Bool), coNP encG ⊆ NPPoly encG)
    {α : Type} (enc : α ↪ List Bool) : PH enc = SigmaP 3 enc := by
  have hall : ∀ (k : ℕ) {γ : Type} (e : γ ↪ List Bool), SigmaP k e ⊆ SigmaP 3 e := by
    intro k; induction k with
    | zero => exact SigmaP_mono (Nat.zero_le 3)
    | succ k ih =>
      intro _ e; by_cases hk : 3 ≤ k
      · exact SigmaP_three_collapse_step (PiP_three_subset_SigmaP_three_of_coNP_subset_NPPoly hsub)
          ih e
      · exact SigmaP_mono (show k + 1 ≤ 3 by omega) e
  exact Set.Subset.antisymm (Set.iUnion_subset fun k ↦ hall k enc)
    (Set.subset_iUnion (fun k ↦ SigmaP k enc) 3)

/-! ### 2. Distillation Lemma and Unary-Token X3C Decoder -/
private lemma card_bool_lists_le (m : ℕ) :
    ∃ S : Finset (List Bool), (∀ w : List Bool, w.length ≤ m ↔ w ∈ S) ∧ S.card < 2 ^ (m + 1) := by
  classical
  induction m with
  | zero => exact ⟨{[]}, fun w ↦ by simp [List.length_eq_zero_iff], by decide⟩
  | succ m ih =>
    obtain ⟨S, hS, hcard⟩ := ih; let A := S.image (List.cons false)
    let B := S.image (List.cons true); let S' := insert [] (A ∪ B)
    refine ⟨S', fun w ↦ by cases w with | nil => simp [S'] | cons b _ => cases b <;>
      simp [S', A, B, hS], ?_⟩
    have h1 : S'.card ≤ A.card + B.card + 1 :=
      (card_insert_le [] (A ∪ B)).trans (Nat.add_le_add_right (Finset.card_union_le A B) 1)
    have h2 : A.card ≤ S.card := card_image_le; have h3 : B.card ≤ S.card := card_image_le
    rw [pow_succ]; omega
private lemma exists_distill_advice_lt {α : Type} {Z : Set (List Bool)} {t L : ℕ}
    (hLt : L + 1 ≤ t) {E : Finset α} {g : List α → List Bool}
    (hg : ∀ u : Fin t → α, (∀ i, u i ∈ E) → g (List.ofFn u) ∉ Z ∧ (g (List.ofFn u)).length ≤ L) :
    ∀ {k : ℕ} (U : Finset α), U ⊆ E → U.card < 2 ^ k →
      ∃ S : Finset (List Bool), S.card ≤ k ∧ (∀ z ∈ S, z ∉ Z ∧ z.length ≤ L) ∧
        ∀ a ∈ U, ∃ u : Fin t → α, (∀ i, u i ∈ E) ∧ (∃ i, u i = a) ∧ g (List.ofFn u) ∈ S := by
  classical
  intro k; induction k with
  | zero =>
    intro U _ hc; have h0 : U = ∅ := Finset.card_eq_zero.mp (by simp only [pow_zero] at hc; omega)
    subst h0; exact ⟨∅, le_rfl, by simp, by simp⟩
  | succ k ih =>
    intro U hUE hcard; rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, Nat.zero_le _, by simp, by simp⟩
    obtain ⟨B, hBmem, hBcard⟩ := card_bool_lists_le L
    let F : Finset (Fin t → {a // a ∈ U}) := Finset.univ
    let φ (f : Fin t → {a // a ∈ U}) := g (List.ofFn fun i ↦ (f i).val)
    have hsum : ∑ z ∈ B, (F.filter fun f ↦ φ f = z).card = F.card := by
      rw [← Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun f h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
      congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦
        ⟨φ f, (hBmem _).mp (hg (fun i ↦ (f i).val) (fun i ↦ hUE (f i).property)).2, hf, rfl⟩⟩
    have hexZ : ∃ z₀ ∈ B, U.card ^ t ≤ B.card * (F.filter fun f ↦ φ f = z₀).card := by
      by_contra hnone; push Not at hnone
      have hlt : ∑ z ∈ B, (F.filter fun f ↦ φ f = z).card * B.card < B.card * U.card ^ t :=
        (Finset.sum_lt_sum_of_nonempty ⟨[], (hBmem []).mp (Nat.zero_le _)⟩ fun z hz ↦ by
          rw [Nat.mul_comm]; exact hnone z hz).trans_eq (by simp)
      rw [← Finset.sum_mul, hsum, show F.card = U.card ^ t by simp [F, Fintype.card_fin],
        Nat.mul_comm] at hlt; exact lt_irrefl _ hlt
    obtain ⟨z₀, _, hz₀card⟩ := hexZ; let Fib := F.filter fun f ↦ φ f = z₀
    have hFib_pos : 0 < Fib.card := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [show (F.filter fun f ↦ φ f = z₀).card = 0 from h0, mul_zero] at hz₀card
      have := Nat.pow_pos (Finset.card_pos.mpr hUne) (n := t); omega
    obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hFib_pos
    have hz₀_spec : z₀ ∉ Z ∧ z₀.length ≤ L :=
      (mem_filter.mp hf₀).2 ▸ hg (fun i ↦ (f₀ i).val) (fun i ↦ hUE (f₀ i).property)
    let G := U.filter fun a ↦ ∃ f ∈ Fib, ∃ i, (f i).val = a
    have hFib_le_G : Fib.card ≤ G.card ^ t := by
      let mapG : {f // f ∈ Fib} → (Fin t → {a // a ∈ G}) := fun f i ↦
        ⟨(f.val i).val, mem_filter.mpr ⟨(f.val i).property, f.val, f.property, i, rfl⟩⟩
      simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective mapG
        fun _ _ h ↦ Subtype.ext <| funext fun i ↦ Subtype.ext (congrArg (fun fn ↦ (fn i).val) h)
    have h2G_gt : U.card < 2 * G.card := by
      have hpow : U.card ^ t < (2 * G.card) ^ t := (hz₀card.trans_lt (Nat.mul_lt_mul_of_pos_right
        (hBcard.trans_le (Nat.pow_le_pow_right (by decide) hLt)) hFib_pos)).trans_le
        ((Nat.mul_le_mul_left _ hFib_le_G).trans_eq (Nat.mul_pow 2 G.card t).symm)
      by_contra hle; exact not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) t) hpow
    have hrem : (U \ G).card < 2 ^ k := by
      have := Finset.card_sdiff_of_subset (show G ⊆ U from Finset.filter_subset _ U)
      rw [pow_succ] at hcard; omega
    obtain ⟨S', hS'card, hS'spec, hS'cov⟩ := ih (U \ G) (Finset.sdiff_subset.trans hUE) hrem
    refine ⟨insert z₀ S', (card_insert_le z₀ S').trans (by omega),
      fun z hz ↦ (mem_insert.mp hz).elim (· ▸ hz₀_spec) (hS'spec z), fun a haU ↦ ?_⟩
    by_cases haG : a ∈ G
    · obtain ⟨f, hf, i, hi⟩ := (mem_filter.mp haG).2
      exact ⟨fun j ↦ (f j).val, fun j ↦ hUE (f j).property, ⟨i, hi⟩,
        (mem_filter.mp hf).2 ▸ Finset.mem_insert_self z₀ S'⟩
    · obtain ⟨u, huE, hui, huS'⟩ := hS'cov a (mem_sdiff.mpr ⟨haU, haG⟩)
      exact ⟨u, huE, hui, Finset.mem_insert_of_mem huS'⟩
/-- Canonical injective binary embedding of `ExactThreeCoverInstance`. -/
def encExactThreeCover : ExactThreeCoverInstance ↪ List Bool where
  toFun := encodeExactThreeCover; inj' := encodeExactThreeCover_injective
private def okX (s : List Bool) : Bool :=
  decide (0 < s.length) && !(s.getD (s.length - 1) true) && decide ((s.count false) % 3 = 1)
private def splitUnaryToks : List Bool → ℕ → List ℕ
  | [], _ => [] | true :: bs, acc => splitUnaryToks bs (acc + 1)
  | false :: bs, acc => acc :: splitUnaryToks bs 0
private lemma splitUnaryToks_flatMap (s : List Bool) (acc : ℕ) : s ≠ [] → s.getLast? = some false →
    (splitUnaryToks s acc).flatMap encodeUnaryNat = List.replicate acc true ++ s := by
  induction s generalizing acc with
  | nil => intro h; exact (h rfl).elim
  | cons b bs ih =>
    intro _ hl; cases b <;> cases bs
    · simp [splitUnaryToks, encodeUnaryNat_def]
    · rw [splitUnaryToks, flatMap_cons, encodeUnaryNat_def, ih 0 (List.cons_ne_nil _ _)
        (by simpa using hl)]; simp [append_assoc]
    · simp at hl
    · rw [splitUnaryToks, ih (acc + 1) (List.cons_ne_nil _ _) (by simpa using hl),
        List.replicate_succ', append_assoc]; rfl
private lemma length_splitUnaryToks (s : List Bool) (acc : ℕ) :
    (splitUnaryToks s acc).length = s.count false := by
  induction s generalizing acc with
  | nil => simp [splitUnaryToks] | cons b _ ih => cases b <;> simp [splitUnaryToks, ih]
private def groupTriples : List ℕ → List ExactThreeCoverTriple
  | a :: b :: c :: rest => ⟨a, b, c⟩ :: groupTriples rest | _ => []
private lemma flatMap_groupTriples (xs : List ℕ) (hdiv : xs.length % 3 = 0) :
    (groupTriples xs).flatMap (fun t ↦ encodeUnaryNat t.a₁ ++ encodeUnaryNat t.a₂ ++
      encodeUnaryNat t.a₃) = xs.flatMap encodeUnaryNat := by
  match xs with
  | [] => rfl | [_] => simp at hdiv | [_, _] => simp at hdiv
  | a :: b :: c :: rest =>
    simp only [groupTriples, flatMap_cons]
    rw [flatMap_groupTriples rest (by simp at hdiv; omega)]; simp only [append_assoc]
private def decX (s : List Bool) : ExactThreeCoverInstance :=
  match splitUnaryToks s 0 with | [] => ⟨0, []⟩ | n :: rest => ⟨n, groupTriples rest⟩
private lemma okX_enc (I : ExactThreeCoverInstance) : okX (encodeExactThreeCover I) = true := by
  have htok : encodeExactThreeCover I =
      (I.numElts :: I.triples.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃]).flatMap encodeUnaryNat := by
    rw [encodeExactThreeCover_def, flatMap_cons, flatMap_assoc]
    exact congrArg _ (List.flatMap_congr fun _ _ ↦ by simp [append_assoc])
  have hcl : ∀ (a : ℕ) (L : List ℕ), ((a :: L).flatMap encodeUnaryNat).count false = L.length + 1 ∧
      ((a :: L).flatMap encodeUnaryNat).getLast? = some false := fun a L ↦ by
    induction L generalizing a with
    | nil => simp [encodeUnaryNat_def, List.count_replicate]
    | cons b bs ih =>
      obtain ⟨hc, hl⟩ := ih b; rw [flatMap_cons]; refine ⟨?_, ?_⟩
      · rw [List.count_append, encodeUnaryNat_def, List.count_append, List.count_replicate, hc]
        simp; omega
      · rw [List.getLast?_append_of_ne_nil _ (by rw [flatMap_cons]; simp [encodeUnaryNat_def])]
        exact hl
  obtain ⟨hcnt', hlast'⟩ := hcl I.numElts (I.triples.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃])
  rw [← htok] at hcnt' hlast'
  have hlen : 0 < (encodeExactThreeCover I).length :=
    List.length_pos_of_ne_nil (by rw [htok, flatMap_cons]; simp [encodeUnaryNat_def])
  have hget : (encodeExactThreeCover I).getD ((encodeExactThreeCover I).length - 1) true =
      false := by
    rw [gD _ _ (by omega)]; have h1 := List.getLast?_eq_getElem? (l := encodeExactThreeCover I)
    rw [hlast', List.getElem?_eq_getElem (by omega)] at h1; exact (Option.some.inj h1).symm
  have hcnt : (encodeExactThreeCover I).count false = 1 + 3 * I.triples.length := by
    rw [hcnt', List.length_flatMap]; simp [List.map_const']; omega
  simp only [okX, hget, hcnt, hlen, decide_true, Bool.not_false, Bool.true_and, det]; omega
private lemma enc_decX {s : List Bool} (hs : okX s = true) :
    encodeExactThreeCover (decX s) = s := by
  simp only [okX, and_eq_true, det, not_eq_true'] at hs; rcases hs with ⟨⟨hlen, hget⟩, hcnt⟩
  have hlast : s.getLast? = some false := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← gD _ _ (by omega), hget]
  have hflat := splitUnaryToks_flatMap s 0 (List.ne_nil_of_length_pos hlen) hlast
  simp only [List.replicate_zero, nil_append] at hflat; have htl := length_splitUnaryToks s 0
  unfold decX; cases hsp : splitUnaryToks s 0 with
  | nil => rw [hsp] at htl; simp at htl; omega
  | cons n rest =>
    rw [encodeExactThreeCover_def,
      flatMap_groupTriples rest (by rw [hsp, length_cons] at htl; omega),
      ← flatMap_cons, ← hsp, hflat]
private lemma decX_enc (I : ExactThreeCoverInstance) : decX (encodeExactThreeCover I) = I :=
  encodeExactThreeCover_injective (enc_decX (okX_enc I))
private lemma cptOkX : CPT LB encodeBool okX := by
  have hlen : CPT LB unaryUnit List.length := computableInPolyTime_length LB
  have hlast := (pget_d (computableInPolyTime_id LB) (psub hlen (pconst 1))).not
  have hcnt : CPT LB unaryUnit (fun s : List Bool ↦ s.count false) :=
    (hlen.count_lt computableInPolyTime_list_getD.not).of_eq fun s ↦ by
      induction s with
      | nil => simp
      | cons b bs ih =>
        rw [length_cons, show List.range (bs.length + 1) = 0 :: (List.range bs.length).map (· + 1)
          from List.ext_getElem (by simp) fun k _ _ ↦ by cases k <;> simp, List.filter_cons,
          List.count_cons]
        have hflt : ((List.range bs.length).map (· + 1)).filter (fun i ↦ !((b :: bs).getD i false))
            = ((List.range bs.length).filter fun i ↦ !(bs.getD i false)).map (· + 1) := by
          rw [List.filter_map]; rfl
        have ih' : ((List.range bs.length).filter fun i ↦ !bs[i]?.getD false).length =
            bs.count false := by simpa [List.getD_eq_getElem?_getD] using ih
        cases b <;> (rw [hflt]; simp [ih'])
  exact (((plt (pconst 0) hlen).and hlast).and (peq (pmod hcnt (pconst 3)) (pconst 1))).of_eq
    fun s ↦ by cases h0 : s.length with
      | zero => simp [okX, h0]
      | succ m => simp only [okX, h0, Nat.zero_lt_succ, decide_true, Bool.true_and,
          Nat.add_sub_cancel, id_eq, gD _ _ (by omega : m < s.length)]

/-! ### 3. Red-Blue Dominating Set (`RBDS`) Problem and Encoding -/
/-- An instance `(terminals, sources, edges, k)` of **Red-Blue Dominating Set** (`RBDS`). -/
@[ext] structure RBDSInstance where
  /-- Terminal vertices `T`. -/ terminals : List ℕ
  /-- Source vertices `S`. -/ sources : List ℕ
  /-- Bipartite edges `(t, s) ∈ T × S`. -/ edges : List (ℕ × ℕ)
  /-- Source budget `k`. -/ k : ℕ
  deriving DecidableEq, Repr, Inhabited
private def encodeEdgeList (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e ↦ [e.fst, e.snd]
private lemma encodeEdgeList_injective : Function.Injective encodeEdgeList := by
  intro e₁ e₂ h; induction e₁ generalizing e₂ with
  | nil => cases e₂ with | nil => rfl | cons _ _ => simp [encodeEdgeList] at h
  | cons a as ih => cases e₂ with | nil => simp [encodeEdgeList] at h | cons b bs =>
    simp only [encodeEdgeList, flatMap_cons, cons_append, nil_append, List.cons.injEq] at h
    exact congrArg₂ List.cons (Prod.ext h.1 h.2.1) (ih h.2.2)
private abbrev encNatListEmb : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
private abbrev encNatEmb : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
private abbrev encEdgeListEmb : List (ℕ × ℕ) ↪ List Bool :=
  ⟨fun es ↦ encodeBinaryNatList (encodeEdgeList es),
    encodeBinaryNatList_injective.comp encodeEdgeList_injective⟩
private abbrev encRBDSRaw :=
  encPairF encNatListEmb (encPairF encNatListEmb (encPairF encEdgeListEmb encNatEmb))
/-- Canonical injective binary encoding of `RBDSInstance`. -/
def encRBDS : RBDSInstance ↪ List Bool where
  toFun I := encRBDSRaw (I.terminals, I.sources, I.edges, I.k)
  inj' I₁ I₂ h := by
    rcases I₁; rcases I₂; rcases Prod.mk.inj (encRBDSRaw.injective h) with ⟨rfl, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
/-- The terminal-set cardinality parameter `|T|` of an `RBDSInstance`. -/
@[expose] def RBDSInstance.terminalCard (I : RBDSInstance) : ℕ := I.terminals.toFinset.card
/-- Bipartite adjacency predicate of `I : RBDSInstance`. -/
def RBDSInstance.Adj (I : RBDSInstance) (t s : ℕ) : Prop :=
  t ∈ I.terminals ∧ s ∈ I.sources ∧ ((t, s) ∈ I.edges ∨ (s, t) ∈ I.edges)
/-- **Red-Blue Dominating Set** (`RBDS`). -/
def RBDS : Set RBDSInstance := {I | Disjoint I.terminals.toFinset I.sources.toFinset ∧
      ∃ X : Finset ℕ, (∀ s ∈ X, s ∈ I.sources) ∧ X.card ≤ I.k ∧
        ∀ t ∈ I.terminals, ∃ s ∈ X, I.Adj t s}
theorem mem_rbds_iff {I : RBDSInstance} :
    I ∈ RBDS ↔ Disjoint I.terminals.toFinset I.sources.toFinset ∧
      ∃ X : Finset ℕ, (∀ s ∈ X, s ∈ I.sources) ∧ X.card ≤ I.k ∧
        ∀ t ∈ I.terminals, ∃ s ∈ X, I.Adj t s := Iff.rfl
/-- Canonical yes-instance of `RBDS`. -/
def rbdsYesInstance : RBDSInstance := ⟨[], [], [], 0⟩
/-- Canonical no-instance of `RBDS`. -/
def rbdsNoInstance : RBDSInstance := ⟨[0], [1], [], 0⟩
theorem rbdsYesInstance_mem : rbdsYesInstance ∈ RBDS :=
  ⟨by decide, ∅, by simp [rbdsYesInstance], by decide, by simp [rbdsYesInstance]⟩
theorem rbdsNoInstance_not_mem : rbdsNoInstance ∉ RBDS := by
  rintro ⟨_, X, _, _, hdom⟩; obtain ⟨_, _, hadj⟩ := hdom 0 (by simp [rbdsNoInstance])
  simp [rbdsNoInstance, RBDSInstance.Adj] at hadj

/-! ### 4. OR-Cross-Composition from `exactThreeCoverLanguage` into `(RBDS, |T|)` -/
private def cantorPair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b
private lemma cantorPair_injective {a₁ b₁ a₂ b₂ : ℕ} (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlt (s₁ s₂ x y : ℕ) (hs : s₁ < s₂) (hx : x ≤ s₁) :
      s₁ * (s₁ + 1) / 2 + x < s₂ * (s₂ + 1) / 2 + y := by
    have h1 : (s₁ + 1) * (s₁ + 2) / 2 ≤ s₂ * (s₂ + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have h2 : s₁ * (s₁ + 1) + 2 * (s₁ + 1) = (s₁ + 1) * (s₁ + 2) := by ring
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self s₁).two_dvd
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self (s₁ + 1)).two_dvd; omega
  have hs : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact (ne_of_lt (hlt _ _ b₁ b₂ h1 (Nat.le_add_left ..))) h
    · exact (ne_of_gt (hlt _ _ b₂ b₁ h2 (Nat.le_add_left ..))) h
  dsimp [cantorPair] at h; rw [hs] at h; omega
private def uTerm (u : ℕ) : ℕ := 4 * u
private def bTerm (uSize b a c p : ℕ) : ℕ := 4 * ((a * uSize + c) * b + p) + 2
private def srcVert (i j : ℕ) : ℕ := 2 * cantorPair i j + 1
private lemma uTerm_injective : Function.Injective uTerm := fun _ _ h ↦ by dsimp [uTerm] at h; omega
private lemma bTerm_injective {uSize b a₁ c₁ p₁ a₂ c₂ p₂ : ℕ} (hc₁ : c₁ < uSize) (hc₂ : c₂ < uSize)
    (hp₁ : p₁ < b) (hp₂ : p₂ < b) (h : bTerm uSize b a₁ c₁ p₁ = bTerm uSize b a₂ c₂ p₂) :
    a₁ = a₂ ∧ c₁ = c₂ ∧ p₁ = p₂ := by
  dsimp [bTerm] at h; have h1 : (a₁ * uSize + c₁) * b + p₁ = (a₂ * uSize + c₂) * b + p₂ := by omega
  have hp : p₁ = p₂ := by
    have := congrArg (· % b) h1
    rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁,
      Nat.mod_eq_of_lt hp₂] at this
  subst hp; have h2 : a₁ * uSize + c₁ = a₂ * uSize + c₂ :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) (by omega)
  have hc : c₁ = c₂ := by
    have := congrArg (· % uSize) h2
    rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc₁,
      Nat.mod_eq_of_lt hc₂] at this
  subst hc; exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < uSize) (by omega), rfl, rfl⟩
private lemma uTerm_ne_bTerm (u uSize b a c p : ℕ) : uTerm u ≠ bTerm uSize b a c p := by
  dsimp [uTerm, bTerm]; omega
private lemma uTerm_ne_srcVert (u i j : ℕ) : uTerm u ≠ srcVert i j := by
  dsimp [uTerm, srcVert]; omega
private lemma bTerm_ne_srcVert (uSize b a c p i j : ℕ) : bTerm uSize b a c p ≠ srcVert i j := by
  dsimp [bTerm, srcVert]; omega
private lemma srcVert_injective {i₁ j₁ i₂ j₂ : ℕ} (h : srcVert i₁ j₁ = srcVert i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := cantorPair_injective (by dsimp [srcVert] at h; omega)
private def bitCount (len : ℕ) : ℕ := (encodeBinaryNat len).length
private lemma lt_two_pow_bitCount (len : ℕ) : len < 2 ^ bitCount len := by
  rcases Nat.eq_zero_or_pos len with rfl | h; · simp [bitCount]
  rw [bitCount, length_encodeBinaryNat_of_pos h]; exact Nat.lt_pow_succ_log_self (by decide) _
private lemma bitCount_le_log_add_one (len : ℕ) : bitCount len ≤ Nat.log 2 len + 1 := by
  rcases Nat.eq_zero_or_pos len with rfl | h; · simp [bitCount]
  rw [bitCount, length_encodeBinaryNat_of_pos h]
private lemma eq_of_testBit_lt_bitCount {len i₁ i₂ : ℕ} (h1 : i₁ < len) (h2 : i₂ < len)
    (hbits : ∀ p < bitCount len, i₁.testBit p = i₂.testBit p) : i₁ = i₂ :=
  Nat.eq_of_testBit_eq fun p ↦ if hp : p < bitCount len then hbits p hp else by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show bitCount len ≤ p by omega)
    have := lt_two_pow_bitCount len
    rw [Nat.testBit_lt_two_pow (by omega : i₁ < 2 ^ p),
      Nat.testBit_lt_two_pow (by omega : i₂ < 2 ^ p)]
private def tripleEdges (uSize b i j : ℕ) (t : ExactThreeCoverTriple) : List (ℕ × ℕ) :=
  let s := srcVert i j
  [(uTerm t.a₁, s), (uTerm t.a₂, s), (uTerm t.a₃, s)] ++
    (List.range (uSize * uSize * b)).flatMap fun idx ↦
      let a := idx / (uSize * b); let c := (idx / b) % uSize; let p := idx % b
      if ((a == t.a₁ || a == t.a₂ || a == t.a₃) && i.testBit p) ||
         ((c == t.a₁ || c == t.a₂ || c == t.a₃) && !i.testBit p) then [(bTerm uSize b a c p, s)]
      else []
private def crossRBDSMain (l : List ExactThreeCoverInstance) : RBDSInstance :=
  let uSize := (l.headD ⟨0, []⟩).numElts; let b := bitCount l.length
  ⟨((List.range uSize).map uTerm) ++ ((List.range (uSize * uSize * b)).map fun idx ↦
      bTerm uSize b (idx / (uSize * b)) ((idx / b) % uSize) (idx % b)),
    (List.range l.length).flatMap fun i ↦
      (List.range (l.getD i ⟨0, []⟩).triples.length).map fun j ↦ srcVert i j,
    (List.range l.length).flatMap fun i ↦ let I := l.getD i ⟨0, []⟩
      (List.range I.triples.length).flatMap fun j ↦
        tripleEdges uSize b i j (I.triples.getD j ⟨0, 0, 0⟩),
    uSize / 3⟩
/-- **OR-cross-composition from `exactThreeCoverLanguage` into `RBDS` parameterized by `|T|`**
(Fomin, Lokshtanov, Saurabh, and Zehavi 2019, Theorem 15.18). -/
def threeExactCoverToRBDS (l : List ExactThreeCoverInstance) : RBDSInstance :=
  let I0 := l.headD ⟨0, []⟩
  if !decide I0.IsWellFormed then rbdsNoInstance
  else if I0.numElts == 0 then rbdsYesInstance else crossRBDSMain l
theorem threeExactCoverToRBDS_terminalCard_le (n : ℕ) (l : List ExactThreeCoverInstance)
    (hl : l ≠ []) (hlen : ∀ I ∈ l, (encExactThreeCover I).length ≤ n) :
    (threeExactCoverToRBDS l).terminalCard ≤ 12 * (n + Nat.log 2 l.length + 1) ^ 3 := by
  obtain ⟨I0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  have huLe := (le_length_encodeExactThreeCover I0).trans (hlen I0 List.mem_cons_self)
  have hbLe := bitCount_le_log_add_one (I0 :: rest).length
  set M := n + Nat.log 2 (I0 :: rest).length + 1
  have h1M3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
  have h1M : M ≤ M ^ 3 := by nlinarith [Nat.one_le_pow 2 M (by omega)]
  have hmul : I0.numElts * I0.numElts * bitCount (I0 :: rest).length ≤ M ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega : I0.numElts ≤ M) (by omega : I0.numElts ≤ M))
      (by omega : bitCount (I0 :: rest).length ≤ M)).trans_eq (by ring)
  unfold threeExactCoverToRBDS; rw [List.headD_cons]; dsimp only; split_ifs
  · change 1 ≤ 12 * M ^ 3; omega
  · exact Nat.zero_le _
  · refine (List.toFinset_card_le _).trans ?_
    simp only [crossRBDSMain, List.headD_cons, length_append, length_map, length_range]; omega
private lemma idx_decomp {uSize b a c p : ℕ} (ha : a < uSize) (hc : c < uSize) (hp : p < b) :
    let idx := (a * uSize + c) * b + p
    idx < uSize * uSize * b ∧ idx / (uSize * b) = a ∧ (idx / b) % uSize = c ∧ idx % b = p := by
  have h1 : a * uSize + c < uSize * uSize := ((Nat.add_lt_add_left hc _).trans_eq
    (by ring : a * uSize + uSize = (a + 1) * uSize)).trans_le (Nat.mul_le_mul_right uSize ha)
  have h2 : (a * uSize + c) * b + p < uSize * uSize * b := ((Nat.add_lt_add_left hp _).trans_eq
    (by ring : (a * uSize + c) * b + b = (a * uSize + c + 1) * b)).trans_le
    (Nat.mul_le_mul_right b h1)
  have ⟨hb0, hu0⟩ : 0 < b ∧ 0 < uSize := by omega
  have hdiv_b : ((a * uSize + c) * b + p) / b = a * uSize + c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt hp, zero_add]
  refine ⟨h2, by rw [Nat.mul_comm uSize b, ← Nat.div_div_eq_div_mul, hdiv_b, Nat.add_comm,
    Nat.add_mul_div_right _ _ hu0, Nat.div_eq_of_lt hc, zero_add],
    by rw [hdiv_b, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]⟩
private lemma crossRBDSMain_mem_iff {I0 : ExactThreeCoverInstance}
    {rest : List ExactThreeCoverInstance} (hwfAll : ∀ I ∈ I0 :: rest, I.IsWellFormed)
    (huAll : ∀ I ∈ I0 :: rest, I.numElts = I0.numElts) (hu0 : I0.numElts ≠ 0) :
    crossRBDSMain (I0 :: rest) ∈ RBDS ↔ ∃ I ∈ I0 :: rest, I ∈ exactThreeCoverLanguage := by
  classical
  set L := I0 :: rest; set uSize := I0.numElts; set m := uSize / 3
  have hu_eq : uSize = 3 * m := by
    obtain ⟨k, hk⟩ := (ExactThreeCoverInstance.isWellFormed_iff.mp (hwfAll I0 List.mem_cons_self)).1
    dsimp [m]; omega
  set G := crossRBDSMain L; set b := bitCount L.length; have hu_pos : 0 < uSize := by omega
  have hb_pos : 0 < b := by
    have hlt : L.length < 2 ^ b := lt_two_pow_bitCount L.length
    by_contra h0; rw [show b = 0 by omega, pow_zero] at hlt; simp [L] at hlt
  have hmemTerm {t : ℕ} : t ∈ G.terminals ↔ (∃ u < uSize, t = uTerm u) ∨
      (∃ a < uSize, ∃ c < uSize, ∃ p < b, t = bTerm uSize b a c p) := by
    simp only [G, crossRBDSMain, L, List.headD_cons, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨idx, hidx, rfl⟩)
      · exact .inl ⟨u, hu, rfl⟩
      · exact .inr ⟨idx / (uSize * b), Nat.div_lt_of_lt_mul (by
          rw [show uSize * uSize * b = uSize * b * uSize by ring] at hidx; exact hidx),
          (idx / b) % uSize, Nat.mod_lt _ hu_pos, idx % b, Nat.mod_lt _ hb_pos, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl⟩)
      · exact .inl ⟨u, hu, rfl⟩
      · obtain ⟨hidx, h1, h2, h3⟩ := idx_decomp ha hc hp
        exact .inr ⟨(a * uSize + c) * b + p, hidx, by rw [h1, h2, h3]⟩
  have hmemSrc {s : ℕ} : s ∈ G.sources ↔
      ∃ (i : ℕ) (hi : i < L.length) (j : ℕ), j < (L[i]'hi).triples.length ∧ s = srcVert i j := by
    simp only [G, crossRBDSMain, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, hi, j, by rwa [gD _ _ hi] at hj, h.symm⟩,
      fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, hi, j, by rwa [gD _ _ hi], h.symm⟩⟩
  have hdisjTS : Disjoint G.terminals.toFinset G.sources.toFinset :=
    Finset.disjoint_left.mpr fun x hxT hxS ↦ by
      obtain ⟨i, _, j, _, rfl⟩ := hmemSrc.mp (List.mem_toFinset.mp hxS)
      rcases hmemTerm.mp (List.mem_toFinset.mp hxT) with ⟨u, _, h⟩ | ⟨a, _, c, _, p, _, h⟩
      · exact uTerm_ne_srcVert u i j h.symm
      · exact bTerm_ne_srcVert uSize b a c p i j h.symm
  have hmemEdge {t s : ℕ} : (t, s) ∈ G.edges ↔
      ∃ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (L[i]'hi).triples.length),
        let tr := (L[i]'hi).triples[j]'hj
        s = srcVert i j ∧ ((∃ u, (u = tr.a₁ ∨ u = tr.a₂ ∨ u = tr.a₃) ∧ t = uTerm u) ∨
          (∃ a < uSize, ∃ c < uSize, ∃ p < b, t = bTerm uSize b a c p ∧
            (((a = tr.a₁ ∨ a = tr.a₂ ∨ a = tr.a₃) ∧ i.testBit p = true) ∨
             ((c = tr.a₁ ∨ c = tr.a₂ ∨ c = tr.a₃) ∧ i.testBit p = false)))) := by
    simp only [G, crossRBDSMain, L, List.headD_cons, List.mem_flatMap, List.mem_range, tripleEdges,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.mem_ite_nil_right, or_eq_true, and_eq_true, beq_iff_eq, not_eq_true', or_assoc]
    constructor
    · rintro ⟨i, hi, j, hj, h⟩; rw [gD _ _ hi] at hj h; rw [gD _ _ hj] at h
      refine ⟨i, hi, j, hj, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨idx, hidx, hc, h1, h2⟩
      · exact ⟨rfl, .inl ⟨_, .inl rfl, rfl⟩⟩
      · exact ⟨rfl, .inl ⟨_, .inr (.inl rfl), rfl⟩⟩
      · exact ⟨rfl, .inl ⟨_, .inr (.inr rfl), rfl⟩⟩
      · exact ⟨h2, .inr ⟨idx / (uSize * b), Nat.div_lt_of_lt_mul (by
          rw [show uSize * uSize * b = uSize * b * uSize by ring] at hidx; exact hidx),
          (idx / b) % uSize, Nat.mod_lt _ hu_pos, idx % b, Nat.mod_lt _ hb_pos, h1, hc⟩⟩
    · rintro ⟨i, hi, j, hj, rfl, ⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl, hcond⟩⟩
      · refine ⟨i, hi, j, by rwa [gD _ _ hi], ?_⟩; rw [gD _ _ hi, gD _ _ hj]
        rcases hu with rfl | rfl | rfl <;> simp
      · refine ⟨i, hi, j, by rwa [gD _ _ hi], .inr (.inr (.inr ?_))⟩; rw [gD _ _ hi, gD _ _ hj]
        obtain ⟨hidx, h1, h2, h3⟩ := idx_decomp ha hc hp
        exact ⟨(a * uSize + c) * b + p, hidx, by simpa only [uSize, b, L, h1, h2, h3] using hcond,
          by simp only [uSize, b, L, h1, h2, h3], rfl⟩
  have hnotRev {t s : ℕ} (hs : s ∈ G.sources) : (s, t) ∉ G.edges := fun hrev ↦ by
    obtain ⟨i, _, j, _, rfl⟩ := hmemSrc.mp hs
    obtain ⟨_, _, _, _, _, ⟨u, _, h⟩ | ⟨a, _, c, _, p, _, h, _⟩⟩ := hmemEdge.mp hrev
    · exact uTerm_ne_srcVert u i j h.symm
    · exact bTerm_ne_srcVert uSize b a c p i j h.symm
  rw [mem_rbds_iff]; simp only [hdisjTS, true_and]; constructor
  · rintro ⟨X, hXsrc, hXcard, hXdom⟩
    choose fi hfi fj hfj hfs using fun s (hs : s ∈ X) ↦ hmemSrc.mp (hXsrc s hs)
    let TX := {x // x ∈ X}
    let fI (s : TX) := fi s.val s.property; let hI (s : TX) := hfi s.val s.property
    let fJ (s : TX) := fj s.val s.property; let hJ (s : TX) := hfj s.val s.property
    let hS (s : TX) := hfs s.val s.property
    let trOf (s : {x // x ∈ X}) := (L[fI s]'(hI s)).triples[fJ s]'(hJ s)
    let ef (s : {x // x ∈ X}) : Finset ℕ := {(trOf s).a₁, (trOf s).a₂, (trOf s).a₃}
    have htr_wf (s : {x // x ∈ X}) : (trOf s).a₁ < (trOf s).a₂ ∧ (trOf s).a₂ < (trOf s).a₃ ∧
        (trOf s).a₃ < uSize := by
      have hlt := (ExactThreeCoverInstance.isWellFormed_iff.mp
        (hwfAll _ (getElem_mem (hI s)))).2 (trOf s) (getElem_mem _)
      rwa [ExactThreeCoverTriple.wellFormed_iff, huAll _ (getElem_mem _)] at hlt
    have hef_card (s : {x // x ∈ X}) : (ef s).card = 3 := by
      have hw := htr_wf s; rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hef_sub (s : {x // x ∈ X}) : ef s ⊆ Finset.range uSize := fun u hu ↦ by
      have hw := htr_wf s; simp only [ef, mem_insert, mem_singleton] at hu
      exact Finset.mem_range.mpr (by omega)
    have hadj_u (u : ℕ) (hu : u < uSize) (s : {x // x ∈ X}) : G.Adj (uTerm u) s.val ↔ u ∈ ef s := by
      simp only [RBDSInstance.Adj, hmemTerm.mpr (.inl ⟨u, hu, rfl⟩), hXsrc s.val s.property,
        hnotRev (hXsrc s.val s.property), or_false, true_and, hmemEdge, ef, mem_insert,
        mem_singleton]
      refine ⟨fun ⟨_, _, _, _, hse, h⟩ ↦ ?_, fun hum ↦ ⟨fI s, hI s, fJ s, hJ s, hS s, .inl ⟨u, hum,
        rfl⟩⟩⟩
      rcases h with ⟨u', hu', huEq⟩ | ⟨a, _, c, _, p, _, hbEq, _⟩
      · obtain ⟨rfl, rfl⟩ := srcVert_injective ((hS s).symm.trans hse)
        obtain rfl := uTerm_injective huEq; exact hu'
      · exact (uTerm_ne_bTerm u uSize b a c p hbEq).elim
    have hadj_b (a c p : ℕ) (ha : a < uSize) (hc : c < uSize) (hp : p < b) (s : {x // x ∈ X}) :
        G.Adj (bTerm uSize b a c p) s.val ↔
          (a ∈ ef s ∧ (fI s).testBit p = true) ∨ (c ∈ ef s ∧ (fI s).testBit p = false) := by
      simp only [RBDSInstance.Adj, hmemTerm.mpr (.inr ⟨a, ha, c, hc, p, hp, rfl⟩),
        hXsrc s.val s.property, hnotRev (hXsrc s.val s.property), or_false, true_and, hmemEdge,
        ef, mem_insert, mem_singleton]
      refine ⟨fun ⟨_, _, _, _, hse, h⟩ ↦ ?_,
        fun hcnd ↦ ⟨fI s, hI s, fJ s, hJ s, hS s, .inr ⟨a, ha, c, hc, p, hp, rfl, hcnd⟩⟩⟩
      rcases h with ⟨u', _, huEq⟩ | ⟨a', _, c', hc', p', hp', hbEq, hcnd⟩
      · exact (uTerm_ne_bTerm u' uSize b a c p huEq.symm).elim
      · obtain ⟨rfl, rfl⟩ := srcVert_injective ((hS s).symm.trans hse)
        obtain ⟨rfl, rfl, rfl⟩ := bTerm_injective hc hc' hp hp' hbEq; exact hcnd
    have hcov : Finset.range uSize = X.attach.biUnion ef := by
      ext u; simp only [Finset.mem_range, mem_biUnion, mem_attach, true_and, Subtype.exists]
      refine ⟨fun hu ↦ ?_, fun ⟨s, hs, hum⟩ ↦ Finset.mem_range.mp (hef_sub ⟨s, hs⟩ hum)⟩
      obtain ⟨s, hsX, hadj⟩ := hXdom (uTerm u) (hmemTerm.mpr (.inl ⟨u, hu, rfl⟩))
      exact ⟨s, hsX, (hadj_u u hu ⟨s, hsX⟩).mp hadj⟩
    have hsum_eq : ∑ s ∈ X.attach, (ef s).card = 3 * X.card := by simp [hef_card, Nat.mul_comm]
    have hXcard_eq : X.card = m := by
      have := card_biUnion_le (s := X.attach) (t := ef)
      rw [← hcov, Finset.card_range, hu_eq] at this; have : X.card ≤ m := hXcard; omega
    have huniq (u : ℕ) (hu : u < uSize) : (X.attach.filter fun s ↦ u ∈ ef s).card = 1 := by
      have hsumF : ∑ v ∈ Finset.range uSize, (X.attach.filter fun s ↦ v ∈ ef s).card =
          ∑ s ∈ X.attach, (ef s).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hef_sub s)]
      have hge1 : ∀ v ∈ Finset.range uSize, 1 ≤ (X.attach.filter fun s ↦ v ∈ ef s).card :=
        fun v hv ↦ by obtain ⟨s, _, hsv⟩ := mem_biUnion.mp (hcov ▸ hv)
                      exact Finset.one_le_card.mpr ⟨s, mem_filter.mpr ⟨mem_attach _ _, hsv⟩⟩
      by_contra hne1; have hlt := Finset.sum_lt_sum hge1 ⟨u, Finset.mem_range.mpr hu,
        by have := hge1 u (Finset.mem_range.mpr hu); omega⟩
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsumF, hsum_eq, hXcard_eq,
        hu_eq] at hlt; omega
    have hbit_or {a c p : ℕ} {sa sc : {x // x ∈ X}} (ha : a < uSize) (hc : c < uSize) (hp : p < b)
        (hsa : X.attach.filter (fun s ↦ a ∈ ef s) = {sa})
        (hsc : X.attach.filter (fun s ↦ c ∈ ef s) = {sc}) :
        (fI sa).testBit p = true ∨ (fI sc).testBit p = false := by
      obtain ⟨w, hwX, hadj⟩ := hXdom _ (hmemTerm.mpr (.inr ⟨a, ha, c, hc, p, hp, rfl⟩))
      exact ((hadj_b a c p ha hc hp ⟨w, hwX⟩).mp hadj).imp
        (fun ⟨haw, hbt⟩ ↦ congrArg fI (mem_singleton.mp (hsa ▸ mem_filter.mpr ⟨mem_attach _ _,
          haw⟩)) ▸ hbt)
        (fun ⟨hcw, hbf⟩ ↦ congrArg fI (mem_singleton.mp (hsc ▸ mem_filter.mpr ⟨mem_attach _ _,
          hcw⟩)) ▸ hbf)
    obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp (huniq 0 hu_pos)
    let iStar := fI s0; have hiStar : iStar < L.length := hI s0; let IStar := L[iStar]'hiStar
    have hall_eq (s : {x // x ∈ X}) : fI s = iStar := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hef_card s]; decide)
      have hc_lt : c < uSize := Finset.mem_range.mp (hef_sub s hc)
      obtain ⟨sc, hsc⟩ := Finset.card_eq_one.mp (huniq c hc_lt)
      obtain rfl : s = sc := mem_singleton.mp (hsc ▸ mem_filter.mpr ⟨mem_attach _ _, hc⟩)
      refine eq_of_testBit_lt_bitCount (hI s) hiStar fun p hp ↦ ?_
      have h1 := hbit_or hu_pos hc_lt hp hs0 hsc; have h2 := hbit_or hc_lt hu_pos hp hsc hs0
      cases hb1 : (fI s).testBit p <;> cases hb2 : (fI s0).testBit p <;> simp [hb1, hb2] at h1 h2 ⊢
    have hIStar_mem : IStar ∈ L := getElem_mem hiStar; have hIStar_num := huAll IStar hIStar_mem
    refine ⟨IStar, hIStar_mem, hwfAll IStar hIStar_mem,
      X.attach.image fun s ↦ (trOf s).toFinset IStar.numElts, fun S hS ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨s, _, rfl⟩ := mem_image.mp hS
      refine ExactThreeCoverInstance.mem_collection_iff.mpr ⟨trOf s, ?_, rfl⟩
      have heq := hall_eq s; dsimp [trOf, IStar]; simp only [heq]; exact getElem_mem _
    · obtain ⟨sx, hsx⟩ := Finset.card_eq_one.mp (huniq x.val (hIStar_num ▸ x.isLt))
      have hsx_mem : x.val ∈ ef sx :=
        (mem_filter.mp (show sx ∈ X.attach.filter (fun s ↦ x.val ∈ ef s) by
          rw [hsx]; exact Finset.mem_singleton_self sx)).2
      refine ⟨(trOf sx).toFinset IStar.numElts, ⟨Finset.mem_image_of_mem _ (mem_attach _ _),
        ExactThreeCoverTriple.mem_toFinset_iff.mpr (by simpa [ef] using hsx_mem)⟩,
        fun S ⟨hSC, hxS⟩ ↦ ?_⟩
      obtain ⟨s, _, rfl⟩ := mem_image.mp hSC
      have hmem : x.val ∈ ef s := by simpa [ef] using ExactThreeCoverTriple.mem_toFinset_iff.mp hxS
      exact congrArg (fun z ↦ (trOf z).toFinset IStar.numElts) (mem_singleton.mp (by
        rw [← hsx]; exact mem_filter.mpr ⟨mem_attach _ _, hmem⟩))
  · rintro ⟨I, hIL, _, C, hCsub, hCuniq⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hIL
    have hInum : (L[i]'hi).numElts = uSize := huAll _ (getElem_mem hi)
    have hj_of (S : {T // T ∈ C}) : ∃ j, ∃ hj : j < (L[i]'hi).triples.length,
        ((L[i]'hi).triples[j]'hj).toFinset (L[i]'hi).numElts = S.val := by
      obtain ⟨t, ht, hteq⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hCsub S.property)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht; exact ⟨j, hj, hteq⟩
    choose gj hgj hgj_eq using hj_of
    have hCcard : C.card = m := by
      have hcard3 : ∀ S ∈ C, S.card = 3 := fun S hS ↦ by
        obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hCsub hS)
        exact ExactThreeCoverTriple.card_toFinset_of_wellFormed
          ((ExactThreeCoverInstance.isWellFormed_iff.mp (hwfAll _ (getElem_mem hi))).2 t ht)
      have hchar := (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion
        (L[i]'hi) C).mp ⟨hCsub, hCuniq⟩
      have hsum := congrArg Finset.card hchar.2.2
      rw [Finset.card_biUnion hchar.2.1] at hsum; simp only [id_eq] at hsum
      have huniv : (Finset.univ : Finset (Fin (L[i]'hi).numElts)).card = uSize := by simp [hInum]
      rw [Finset.sum_congr rfl fun S hS ↦ hcard3 S hS, Finset.sum_const, smul_eq_mul, huniv,
        hu_eq] at hsum; omega
    have hcov_u (u : ℕ) (hu : u < uSize) : ∃ S : {T // T ∈ C},
        u = ((L[i]'hi).triples[gj S]'(hgj S)).a₁ ∨ u = ((L[i]'hi).triples[gj S]'(hgj S)).a₂ ∨
        u = ((L[i]'hi).triples[gj S]'(hgj S)).a₃ := by
      obtain ⟨S, ⟨hSC, huS⟩, _⟩ := hCuniq ⟨u, hInum.symm ▸ hu⟩
      exact ⟨⟨S, hSC⟩, ExactThreeCoverTriple.mem_toFinset_iff.mp (by rwa [hgj_eq ⟨S, hSC⟩])⟩
    refine ⟨C.attach.image fun S ↦ srcVert i (gj S), fun s hs ↦ ?_,
      card_image_le.trans (by rw [card_attach, hCcard]; rfl), fun t ht ↦ ?_⟩
    · obtain ⟨S, _, rfl⟩ := mem_image.mp hs; exact hmemSrc.mpr ⟨i, hi, gj S, hgj S, rfl⟩
    · have hdom (S : {T // T ∈ C}) (hE) : ∃ s ∈ C.attach.image (fun S ↦ srcVert i (gj S)),
          G.Adj t s := ⟨srcVert i (gj S), mem_image.mpr ⟨S, mem_attach _ _, rfl⟩, ht,
        hmemSrc.mpr ⟨i, hi, gj S, hgj S, rfl⟩, .inl (hmemEdge.mpr ⟨i, hi, gj S, hgj S, rfl, hE⟩)⟩
      rcases hmemTerm.mp ht with ⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl⟩
      · obtain ⟨S, huS⟩ := hcov_u u hu; exact hdom S (.inl ⟨u, huS, rfl⟩)
      · cases hbp : i.testBit p
        · obtain ⟨Sc, hcS⟩ := hcov_u c hc
          exact hdom Sc (.inr ⟨a, ha, c, hc, p, hp, rfl, .inr ⟨hcS, hbp⟩⟩)
        · obtain ⟨Sa, haS⟩ := hcov_u a ha
          exact hdom Sa (.inr ⟨a, ha, c, hc, p, hp, rfl, .inl ⟨haS, hbp⟩⟩)
theorem threeExactCoverToRBDS_mem_iff {l : List ExactThreeCoverInstance} (hl : l ≠ [])
    (hrel : ∀ A ∈ l, ∀ B ∈ l, (A.IsWellFormed ↔ B.IsWellFormed) ∧ A.numElts = B.numElts) :
    threeExactCoverToRBDS l ∈ RBDS ↔ ∃ I ∈ l, I ∈ exactThreeCoverLanguage := by
  obtain ⟨I0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  unfold threeExactCoverToRBDS; rw [List.headD_cons]; dsimp only
  by_cases hwf0 : I0.IsWellFormed
  · have hwfAll : ∀ I ∈ I0 :: rest, I.IsWellFormed := fun I hI ↦
      (hrel I hI I0 List.mem_cons_self).1.mpr hwf0
    have huAll : ∀ I ∈ I0 :: rest, I.numElts = I0.numElts := fun I hI ↦
      (hrel I hI I0 List.mem_cons_self).2
    simp only [hwf0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : I0.numElts = 0
    · simp only [hu0, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨I0, List.mem_cons_self, hwf0, ∅, by simp, fun x ↦ by have := x.isLt; omega⟩,
        fun _ ↦ rbdsYesInstance_mem⟩
    · simp only [beq_iff_eq, hu0, ↓reduceIte]; exact crossRBDSMain_mem_iff hwfAll huAll hu0
  · simp only [hwf0, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨fun h ↦ (rbdsNoInstance_not_mem h).elim,
      fun ⟨I, hIL, hI⟩ ↦ (hwf0 ((hrel I hIL I0 List.mem_cons_self).1.mp hI.1)).elim⟩
private lemma cptCantor {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : CPT ea unaryUnit fa) (hb : CPT ea unaryUnit fb) :
    CPT ea unaryUnit (fun x ↦ cantorPair (fa x) (fb x)) :=
  padd (pdiv (pmul (padd ha hb) (padd (padd ha hb) (pconst 1))) (pconst 2)) hb
private lemma cptToRBDS : CPT (fun l : List ExactThreeCoverInstance ↦
      encFBL (l.map encExactThreeCover)) encRBDS threeExactCoverToRBDS := by
  let EL := fun l : List ExactThreeCoverInstance ↦ encFBL (l.map encodeExactThreeCover)
  let u2b := computableInPolyTime_unaryUnit_to_binaryNat
  have hlen : CPT EL unaryUnit List.length := cptRe computableInPolyTime_framedBoolLists_length
    (List.map encodeExactThreeCover) (fun _ ↦ rfl) (fun l ↦ by simp)
  have hget : CPT (eProd EL unaryUnit) encodeExactThreeCover
      (fun p : List ExactThreeCoverInstance × ℕ ↦ p.fst.getD p.snd ⟨0, []⟩) := by
    have h1 : CPT (eProd EL unaryUnit) (eProd encFBL unaryUnit)
        (fun p : List ExactThreeCoverInstance × ℕ ↦ (p.fst.map encodeExactThreeCover, p.snd)) :=
      (pfst.comp (cptRe (computableInPolyTime_id encFBL) (List.map encodeExactThreeCover)
        (fun _ ↦ rfl) (fun _ ↦ rfl))).prodMk psnd
    refine cptEq (pite (plt psnd (pfst.comp hlen))
      (h1.comp computableInPolyTime_framedBoolLists_getD)
      (pconst (encodeExactThreeCover ⟨0, []⟩))) fun p ↦ ?_
    dsimp only [cApp, id_eq]; by_cases h : p.snd < p.fst.length
    · simp only [h, decide_true, ↓reduceIte, gD _ _ h]; rw [gD _ _ (by simp [h]), getElem_map]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  have hI0 : CPT EL encodeExactThreeCover
      (fun l : List ExactThreeCoverInstance ↦ l.headD ⟨0, []⟩) :=
    (((computableInPolyTime_id EL).prodMk (pconst 0)).comp hget).of_eq fun l ↦ by cases l <;> rfl
  have huSize := hI0.comp computableInPolyTime_numElts_exactThreeCover
  have hb := (hlen.comp u2b).comp computableInPolyTime_binaryNat_bitLen
  have htot := pmul (pmul huSize huSize) hb
  have hterms1 := pBuild huSize ((pmul (pconst 4) psnd).comp u2b)
  have hu1 : CPT (eProd EL unaryUnit) unaryUnit (fun q ↦ (q.fst.headD ⟨0, []⟩).numElts) :=
    pfst.comp huSize
  have hb1 : CPT (eProd EL unaryUnit) unaryUnit (fun q ↦ bitCount q.fst.length) := pfst.comp hb
  have hterms2 := pBuild htot ((padd (pmul (pconst 4) (padd (pmul (padd (pmul (pdiv psnd
    (pmul hu1 hb1)) hu1) (pmod (pdiv psnd hb1) hu1)) hb1) (pmod psnd hb1))) (pconst 2)).comp u2b)
  have hterms := (hterms1.prodMk hterms2).comp cAppNL
  have hsrcs := pFlat hlen (pBuild (hget.comp cTriLen)
    ((padd (pmul (pconst 2) (cptCantor (pfst.comp psnd) psnd)) (pconst 1)).comp u2b))
  have hedgs : CPT EL encNL (fun l ↦ encodeEdgeList ((List.range l.length).flatMap fun i ↦
      (List.range (l.getD i ⟨0, []⟩).triples.length).flatMap fun j ↦
        tripleEdges (l.headD ⟨0, []⟩).numElts (bitCount l.length) i j
          ((l.getD i ⟨0, []⟩).triples.getD j ⟨0, 0, 0⟩))) := by
    let EI := eProd EL unaryUnit; let EIJ := eProd EI unaryUnit; let EIJK := eProd EIJ unaryUnit
    have hIj : CPT EIJ (eProd encodeExactThreeCover unaryUnit)
        (fun q ↦ (q.fst.fst.getD q.fst.snd ⟨0, []⟩, q.snd)) := (pfst.comp hget).prodMk psnd
    have ha1 := hIj.comp computableInPolyTime_tripleA1
    have ha2 := hIj.comp computableInPolyTime_tripleA2
    have ha3 := hIj.comp computableInPolyTime_tripleA3
    have hs : CPT EIJ encN (fun q ↦ srcVert q.fst.snd q.snd) :=
      (padd (pmul (pconst 2) (cptCantor (pfst.comp psnd) psnd)) (pconst 1)).comp u2b
    have pconsN {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} {g : α → List ℕ} (hf : CPT ea encN f)
        (hg : CPT ea encNL g) := (hf.prodMk hg).comp computableInPolyTime_cons_binNatList
    have huE := pconsN ((pmul (pconst 4) ha1).comp u2b) (pconsN hs (pconsN ((pmul (pconst 4)
      ha2).comp u2b) (pconsN hs (pconsN ((pmul (pconst 4) ha3).comp u2b) (pconsN hs (pconst []))))))
    have hqFst : CPT EIJK EIJ Prod.fst := pfst; have hidx : CPT EIJK unaryUnit Prod.snd := psnd
    have huK := hqFst.comp (pfst.comp (pfst.comp huSize))
    have hbK := hqFst.comp (pfst.comp (pfst.comp hb)); have hiK := hqFst.comp (pfst.comp psnd)
    have haK := pdiv hidx (pmul huK hbK); have hcK := pmod (pdiv hidx hbK) huK
    have hpK := pmod hidx hbK
    have hiBits : CPT EIJK LB (fun r ↦ encN r.fst.fst.snd) := cptEq (hiK.comp u2b) fun _ ↦ rfl
    have hbitK : CPT EIJK encodeBool
        (fun r ↦ r.fst.fst.snd.testBit (r.snd % bitCount r.fst.fst.fst.length)) :=
      (pget_d hiBits hpK).of_eq fun _ ↦ getD_encodeBinaryNat _ _
    have hmem3 {g : _ → ℕ} (hg : CPT EIJK unaryUnit g) :=
      (peq hg (hqFst.comp ha1)).or ((peq hg (hqFst.comp ha2)).or (peq hg (hqFst.comp ha3)))
    have hbtK := (padd (pmul (pconst 4) (padd (pmul (padd (pmul haK huK) hcK) hbK) hpK))
      (pconst 2)).comp u2b
    have hbE := pFlat (pfst.comp (pfst.comp htot))
      (pite (((hmem3 haK).and hbitK).or ((hmem3 hcK).and hbitK.not))
        (pconsN hbtK (pconsN (hqFst.comp hs) (pconst []))) (pconst []))
    refine (pFlat hlen (pFlat (hget.comp cTriLen) ((huE.prodMk hbE).comp cAppNL))).of_eq fun l ↦ ?_
    simp only [encodeEdgeList, flatMap_assoc]
    refine List.flatMap_congr fun i _ ↦ List.flatMap_congr fun j hj ↦ ?_
    have hjl : j < (l.getD i ⟨0, []⟩).triples.length := List.mem_range.mp hj
    simp only [tripleEdges, uTerm, bTerm, bitCount, flatMap_cons, cons_append, nil_append,
      tripleA1_of_lt hjl, tripleA2_of_lt hjl, tripleA3_of_lt hjl,
      gD (l.getD i ⟨0, []⟩).triples ⟨0, 0, 0⟩ hjl, cApp, id_eq, List.cons.injEq, true_and]
    rw [flatMap_assoc]; refine List.flatMap_congr fun _ _ ↦ ?_
    have hceq : ∀ x y z w : ℕ, (decide (x = y) || (decide (x = z) || decide (x = w))) =
        (x == y || x == z || x == w) := fun _ _ _ _ ↦ by simp only [Bool.or_assoc]; rfl
    rw [hceq, hceq]; split_ifs <;> rfl
  have hmain : CPT EL encRBDS crossRBDSMain :=
    cptEq (((cptEq (ec := encNatListEmb) hterms fun _ ↦ rfl).prodMk (((cptEq (ec := encNatListEmb)
      hsrcs fun _ ↦ rfl).prodMk (((cptEq (ec := encEdgeListEmb) hedgs fun _ ↦ rfl).prodMk
      (cptEq (ec := encNatEmb) ((pdiv huSize (pconst 3)).comp u2b) fun _ ↦ rfl)).comp
      (encPF encEdgeListEmb encNatEmb))).comp (encPF encNatListEmb _))).comp
      (encPF encNatListEmb _)) fun _ ↦ rfl
  exact (pite (hI0.comp computableInPolyTime_isWellFormed_exactThreeCover).not
    (pconst rbdsNoInstance) (pite (peq huSize (pconst 0)) (pconst rbdsYesInstance) hmain)).of_eq
      (g := threeExactCoverToRBDS) fun _ ↦ by
        dsimp only [threeExactCoverToRBDS, cApp]; simp only [not_eq_true', det, beq_iff_eq]
private def rbdsCrossKey (I : ExactThreeCoverInstance) : ℕ :=
  2 * I.numElts + if decide I.IsWellFormed then 1 else 0
/-- `exactThreeCoverLanguage` OR-cross-composes into `RBDS` parameterized by `|T|`. -/
theorem orCrossComposes_threeExactCover_rbds :
    ORCrossComposes encExactThreeCover exactThreeCoverLanguage
      encRBDS RBDSInstance.terminalCard RBDS := by
  let r (A B : ExactThreeCoverInstance) : Prop := rbdsCrossKey A = rbdsCrossKey B
  have hkey : CPT encExactThreeCover unaryUnit rbdsCrossKey :=
    padd (pmul (pconst 2) computableInPolyTime_numElts_exactThreeCover)
      (pite computableInPolyTime_isWellFormed_exactThreeCover (pconst 1) (pconst 0))
  have hr : IsPolyEquivRel encExactThreeCover r := by
    refine ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩,
      ⟨fun p ↦ decide (rbdsCrossKey p.fst = rbdsCrossKey p.snd), fun _ ↦ by simp [r],
        peq (pfst.comp hkey) (psnd.comp hkey)⟩, ⟨pC 2 * pX + pC 2, fun n ↦ ?_⟩⟩
    classical
    let img := (Finset.range (2 * n + 2)).filter fun k ↦
      ∃ a : ExactThreeCoverInstance, (encExactThreeCover a).length ≤ n ∧ rbdsCrossKey a = k
    choose rep hrep using fun k (hk : k ∈ img) ↦ (mem_filter.mp hk).2
    refine ⟨img.attach.image fun k ↦ rep k.val k.property, card_image_le.trans (by
      rw [card_attach]; exact (card_filter_le _ _).trans
        (by simp only [Finset.card_range, eAdd, eMul, eC, eX]; omega)), fun a ha ↦ ?_⟩
    have hkin : rbdsCrossKey a ∈ img := mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (le_length_encodeExactThreeCover a).trans ha; dsimp [rbdsCrossKey]
      split_ifs <;> omega), a, ha, rfl⟩
    exact ⟨rep _ hkin, mem_image.mpr ⟨⟨_, hkin⟩, mem_attach _ _, rfl⟩, (hrep _ hkin).2.symm⟩
  refine ⟨r, threeExactCoverToRBDS, fun m ↦ 12 * (m + 1) ^ 3, hr,
    ⟨pC 12 * (pX + pC 1) ^ 3, fun _ ↦ by simp⟩, cptToRBDS,
    fun l hl hrel ↦ threeExactCoverToRBDS_mem_iff hl fun A hA B hB ↦ ?_,
    fun n l hl _ hlen ↦ threeExactCoverToRBDS_terminalCard_le n l hl hlen⟩
  have heq : rbdsCrossKey A = rbdsCrossKey B := hrel A hA B hB
  dsimp only [rbdsCrossKey] at heq; split_ifs at heq with hAw hBw hBw' <;> try omega
  · exact ⟨iff_of_true (det.mp hAw) (det.mp hBw), by omega⟩
  · exact ⟨iff_of_false (mt det.mpr hAw) (mt det.mpr hBw'), by omega⟩

/-! ### 5. Compression Lower Bounds (`coNP ⊆ NP/poly` and `PH = Σ₃^p`) -/
/-- A polynomial compression for `RBDS` parameterized by `|T|` implies `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_hasPolyCompression_rbds
    (h : HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS) {δ : Type}
    (encC : δ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  classical
  obtain ⟨Z, K, hBnd, ⟨ph, hph⟩, ⟨T, ⟨pT, hpT⟩, ⟨MK⟩⟩, hKmem, hKlen⟩ := h
  obtain ⟨r, F, gF, hr, ⟨pg, hpg⟩, hFpoly, hFmem, hFpar⟩ := orCrossComposes_threeExactCover_rbds
  intro C hC
  obtain ⟨red, hredP, hredIff⟩ := polyTimeManyOneReducible_iff.mp
    ((polyTimeManyOneReducible_of_inNP_threeSAT (inCoNP_iff_compl_inNP.mp hC)).trans
      polyTimeManyOneReducible_threeSAT_exactThreeCover)
  obtain ⟨Mred⟩ := computableInPolyTime_iff.mp hredP
  obtain ⟨dR, hdRIff, hdRP⟩ := hr.decidable_polyTime; obtain ⟨pCls, hpCls⟩ := hr.poly_classes
  let Pout := ph.comp pg; let C₀ := Pout.eval 1 + 1; let D₀ := Pout.natDegree + 1
  have hPout_le (m : ℕ) : Pout.eval m ≤ C₀ * (m + 1) ^ D₀ := by
    have h1 : Pout.eval m ≤ Pout.eval 1 * (m + 1) ^ Pout.natDegree := by
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ by
        simpa only [one_pow, mul_one] using Nat.mul_le_mul_left (Pout.coeff i)
          ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos m) (Polynomial.le_natDegree_of_mem_supp i hi)))
    exact h1.trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _)))
  obtain ⟨K₀, hK₀⟩ := exists_poly_lt_two_pow (pC C₀ * (pX + pC (D₀ + 2)) ^ D₀ + pC 1)
  have hK : C₀ * (K₀ + D₀ + 2) ^ D₀ + 1 ≤ 2 ^ K₀ := by
    have := hK₀ K₀ le_rfl; simp only [eAdd, eMul, ePow, eC, eX] at this; rw [← add_assoc] at this
    omega
  let tPoly := pC (2 ^ K₀) * (pX + pC 2) ^ (D₀ + 1)
  have ht_pos (n : ℕ) : 1 ≤ tPoly.eval n := by
    simp only [tPoly, eMul, eC, ePow, eAdd, eX]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have ht_gt_L (n : ℕ) : Pout.eval (n + Nat.log 2 (tPoly.eval n)) + 1 ≤ tPoly.eval n := by
    have hlog_le : Nat.log 2 (tPoly.eval n) ≤ K₀ + (D₀ + 1) * (n + 2) := (Nat.log_mono_right
      (show tPoly.eval n ≤ 2 ^ (K₀ + (D₀ + 1) * (n + 2)) by
        simp only [tPoly, eMul, eC, ePow, eAdd, eX]
        rw [pow_add 2 K₀, Nat.mul_comm (D₀ + 1), pow_mul 2]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))).trans
      (by rw [Nat.log_pow (by decide)])
    have hP := (hPout_le _).trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left
      (show n + Nat.log 2 (tPoly.eval n) + 1 ≤ (K₀ + D₀ + 2) * (n + 2) by nlinarith) D₀))
    rw [Nat.mul_pow, ← mul_assoc] at hP; simp only [tPoly, eMul, eC, ePow, eAdd, eX] at hP ⊢
    have h1 := Nat.mul_le_mul_left (C₀ * (K₀ + D₀ + 2) ^ D₀)
      (Nat.pow_le_pow_right (show 0 < n + 2 by omega) (show D₀ ≤ D₀ + 1 by omega))
    have h2 := Nat.one_le_pow (D₀ + 1) (n + 2) (by omega)
    have h3 := Nat.mul_le_mul_right ((n + 2) ^ (D₀ + 1)) hK; nlinarith
  let nPoly := Mred.outputBoundPoly; let tM := tPoly.comp nPoly; let LPoly := Pout.comp (nPoly + tM)
  let MAdvPoly := pCls.comp nPoly * (nPoly + pC 2)
  let pAdv := pC 1 + MAdvPoly * (pC 2 * LPoly + pC 2); let qWit := tM * (pC 2 * nPoly + pC 2)
  let E1 := eProd encC LB; let E2 := eProd E1 LB
  let okWit (p : (δ × List Bool) × List Bool) : Bool :=
    let x := p.fst.fst; let w := p.snd; let n := nPoly.eval (encC x).length
    let t := tM.eval (encC x).length
    ((List.range t).all fun j ↦ decide ((rawGetD w j).length ≤ n) && okX (rawGetD w j)) &&
    ((List.range t).any fun j ↦ decide (rawGetD w j = encExactThreeCover (red x))) &&
    ((List.range t).all fun j ↦ dR (decX (rawGetD w 0), decX (rawGetD w j)))
  let buildList (p : (δ × List Bool) × List Bool) : List ExactThreeCoverInstance :=
    (List.range (tM.eval (encC p.fst.fst).length)).map fun j ↦ decX (rawGetD p.snd j)
  let toRBDS (p : (δ × List Bool) × List Bool) : RBDSInstance :=
    if okWit p then F (buildList p) else rbdsNoInstance
  have hx2 : CPT E2 encC (fun p ↦ p.fst.fst) := pfst.comp pfst
  have hw2 : CPT E2 LB Prod.snd := psnd; let E2J := eProd E2 unaryUnit
  have hslot : CPT E2J LB (fun q ↦ rawGetD q.fst.snd q.snd) :=
    ((pfst.comp hw2).prodMk psnd).comp cptRaw
  have hokWitP : CPT E2 encodeBool okWit := by
    have hn := evalAt encC hx2 nPoly; have ht := evalAt encC hx2 tM
    have hvalid := ht.forall_lt ((ple (plen hslot) (pfst.comp hn)).and (hslot.comp cptOkX))
    have hredRaw : CPT E2J LB (fun q ↦ encExactThreeCover (red q.fst.fst.fst)) :=
      cptEq (pfst.comp (hx2.comp hredP)) fun _ ↦ rfl
    have hmem := ht.exists_lt ((hslot.prodMk hredRaw).comp cptEqL)
    have hdR_raw : CPT (eProd LB LB) encodeBool (fun q : List Bool × List Bool ↦
        if okX q.fst && okX q.snd then dR (decX q.fst, decX q.snd) else false) := by
      let hok2 := (pfst.comp cptOkX).and (psnd.comp cptOkX)
      have hto : CPT (eProd LB LB) (eProd encExactThreeCover encExactThreeCover)
          (fun q : List Bool × List Bool ↦ if okX q.fst && okX q.snd then (decX q.fst, decX q.snd)
            else (⟨0, []⟩, ⟨0, []⟩)) :=
        cptEq (pite hok2 (computableInPolyTime_id (eProd LB LB)) (pconst (eb := eProd LB LB)
            (encodeExactThreeCover ⟨0, []⟩, encodeExactThreeCover ⟨0, []⟩))) fun q ↦ by
          dsimp only [cApp, id_eq]; split_ifs with hok
          · dsimp only [eProd]; rw [encodeProdList_def, encodeProdList_def]
            change (encodeExactThreeCover (decX q.fst)).map Sum.inl ++
              (encodeExactThreeCover (decX q.snd)).map Sum.inr = _
            rw [enc_decX ((and_eq_true _ _).mp hok).1, enc_decX ((and_eq_true _ _).mp hok).2]; rfl
          · dsimp only [eProd]; rw [encodeProdList_def, encodeProdList_def]; rfl
      exact (pite hok2 (hto.comp hdRP) (pconst false)).of_eq fun _ ↦ by
        dsimp only [cApp]; split_ifs <;> simp
    exact ((hvalid.and hmem).and (ht.forall_lt
      (((rawAt (pfst.comp hw2) 0).prodMk hslot).comp hdR_raw))).of_eq fun p ↦ by
        dsimp only [okWit, cApp]
        by_cases hv : ((List.range (tM.eval (encC p.fst.fst).length)).all fun j ↦ decide ((rawGetD
          p.snd j).length ≤ nPoly.eval (encC p.fst.fst).length) && okX (rawGetD p.snd j)) = true
        · simp only [hv, Bool.true_and]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [all_eq_true]
          refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
          have h0 := ((and_eq_true _ _).mp (all_eq_true.mp hv 0
            (List.mem_range.mpr (by rw [eComp]; exact ht_pos _)))).2
          have hjv := ((and_eq_true _ _).mp (all_eq_true.mp hv j hj)).2; simp [h0, hjv]
        · simp [hv]
  have htoRBDSP : CPT E2 encRBDS toRBDS := by
    have hbuilt := computableInPolyTime_framedBoolLists_build (evalAt encC hx2 tM) hslot
    have hvalid_in : CPT E2
        (fun l : List ExactThreeCoverInstance ↦ encFBL (l.map encExactThreeCover))
        (fun p ↦ if okWit p then buildList p else []) :=
      cptEq (pite hokWitP hbuilt (pconst ([] : List Bool))) fun p ↦ by
        by_cases hok : okWit p = true
        · simp only [hok, ↓reduceIte, buildList, map_map]; congr 1
          have hv := ((and_eq_true _ _).mp ((and_eq_true _ _).mp hok).1).1
          exact List.map_congr_left fun j hj ↦
            enc_decX ((and_eq_true _ _).mp (all_eq_true.mp hv j hj)).2
        · simp [hok, encodeFramedBoolLists_nil]
    exact (pite hokWitP (hvalid_in.comp hFpoly) (pconst rbdsNoInstance)).of_eq fun p ↦ by
      dsimp only [toRBDS, cApp]; split_ifs <;> simp
  obtain ⟨Mto⟩ := computableInPolyTime_iff.mp htoRBDSP
  have hKtoRBDSP : CPT E2 LB (fun p ↦ K (toRBDS p)) := by
    let B := Mto.outputBoundPoly; let Pkap := pg.comp (nPoly + tM) + pC rbdsNoInstance.terminalCard
    let Q := Mto.time + pC 2 * B + pC 2 + pT.comp (B + Pkap)
    refine cptParam (Q := Q)
      (((Turing.TM2ComputableInParamTime.of_polyTime Mto).comp MK).mono fun p ↦ ?_)
    have hElen : (encC p.fst.fst).length ≤ (E2 p).length := by
      rw [show E2 p = eProd E1 LB p from rfl, length_encodeProdList,
        show E1 p.fst = eProd encC LB p.fst from rfl, length_encodeProdList]; omega
    have hkap : (toRBDS p).terminalCard ≤ Pkap.eval (E2 p).length := by
      dsimp only [toRBDS]; split_ifs with hok
      · have hv := ((and_eq_true _ _).mp ((and_eq_true _ _).mp hok).1).1
        have heq := ((and_eq_true _ _).mp hok).2
        have hne : buildList p ≠ [] := by
          simp only [buildList, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
          have := ht_pos (nPoly.eval (encC p.fst.fst).length); rw [show tM.eval _ = _ from
            Polynomial.eval_comp]; omega
        have hrel_u : ∀ a ∈ buildList p, ∀ b ∈ buildList p, r a b := fun _ ha _ hb ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
          exact hr.equiv.trans (hr.equiv.symm ((hdRIff _).mpr (all_eq_true.mp heq i hi)))
            ((hdRIff _).mpr (all_eq_true.mp heq j hj))
        have hlen_u : ∀ a ∈ buildList p,
            (encExactThreeCover a).length ≤ nPoly.eval (encC p.fst.fst).length := fun _ ha ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
          have hp := (and_eq_true _ _).mp (all_eq_true.mp hv j hj)
          change (encodeExactThreeCover (decX _)).length ≤ _; rw [enc_decX hp.2]; exact det.mp hp.1
        have hlog : Nat.log 2 (buildList p).length ≤ tM.eval (encC p.fst.fst).length := by
          simp only [buildList, length_map, length_range]; exact Nat.log_le_self 2 _
        exact (hFpar _ _ hne hrel_u hlen_u).trans ((le_eval_comp (hpg _)
          (show nPoly.eval (encC p.fst.fst).length + Nat.log 2 (buildList p).length ≤
            (nPoly + tM).eval (E2 p).length by
            simp only [eAdd]; exact Nat.add_le_add (pmono hElen) (hlog.trans (pmono hElen)))).trans
          (by simp [Pkap]))
      · simp [Pkap]
    have hBlen : (encRBDS (toRBDS p)).length ≤ B.eval (E2 p).length := Mto.length_output_le p
    have hTle := le_eval_comp (hpT _) (show (encRBDS (toRBDS p)).length + (toRBDS p).terminalCard ≤
      (B + Pkap).eval (E2 p).length by simp only [eAdd]; omega)
    simp only [Q, eAdd, eMul, eC]; omega
  let Vfin : (δ × List Bool) × List Bool → Bool := fun p ↦
    p.fst.snd.getD 0 false && okWit p && (List.range (MAdvPoly.eval (encC p.fst.fst).length)).any
      fun idx ↦ decide (K (toRBDS p) = rawGetD (p.fst.snd.drop 1) idx)
  have hVfinP : CPT E2 encodeBool Vfin := by
    have hadv : CPT E2 LB (fun p ↦ p.fst.snd) := pfst.comp psnd
    have hslotAdv := ((pfst.comp (polyTime_list_drop hadv (pconst 1))).prodMk psnd).comp cptRaw
    exact ((pget_d hadv (pconst 0)).and hokWitP).and ((evalAt encC hx2 MAdvPoly).exists_lt
      (((pfst.comp hKtoRBDSP).prodMk hslotAdv).comp cptEqL))
  have hexAdv (m : ℕ) : ∃ S : Finset (List Bool),
      S.card ≤ MAdvPoly.eval m ∧ (∀ z ∈ S, z ∉ Z ∧ z.length ≤ LPoly.eval m) ∧
      ∀ a : ExactThreeCoverInstance, (encExactThreeCover a).length ≤ nPoly.eval m →
        a ∉ exactThreeCoverLanguage → ∃ u : Fin (tM.eval m) → ExactThreeCoverInstance,
          (∀ i, (encExactThreeCover (u i)).length ≤ nPoly.eval m) ∧
          (∀ i j, r (u i) (u j)) ∧ (∃ i, u i = a) ∧ K (F (List.ofFn u)) ∈ S := by
    let n := nPoly.eval m; let t := tM.eval m; let L := LPoly.eval m
    have ht_eq : t = tPoly.eval n := Polynomial.eval_comp
    obtain ⟨reps, hrepsCard, hrepsCov⟩ := hpCls n
    obtain ⟨B_n, hB_n_mem, hB_n_card⟩ := card_bool_lists_le n
    let allA := (B_n.filter fun s ↦ okX s = true).image decX
    have hallA_mem (a : ExactThreeCoverInstance) (ha : (encExactThreeCover a).length ≤ n) :
        a ∈ allA := mem_image.mpr ⟨encodeExactThreeCover a,
      mem_filter.mpr ⟨(hB_n_mem _).mp ha, okX_enc a⟩, decX_enc a⟩
    have hallA_len : ∀ a ∈ allA, (encExactThreeCover a).length ≤ n := fun a ha ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ha; obtain ⟨hsB, hsV⟩ := mem_filter.mp hs
      change (encodeExactThreeCover (decX s)).length ≤ n; rw [enc_decX hsV]
      exact (hB_n_mem s).mpr hsB
    have hclass : ∀ b ∈ reps, ∃ Sb : Finset (List Bool),
        Sb.card ≤ n + 2 ∧ (∀ z ∈ Sb, z ∉ Z ∧ z.length ≤ L) ∧
        ∀ a ∈ allA.filter fun a ↦ r a b ∧ a ∉ exactThreeCoverLanguage,
          ∃ u : Fin t → ExactThreeCoverInstance,
            (∀ i, u i ∈ allA.filter fun a ↦ r a b ∧ a ∉ exactThreeCoverLanguage) ∧
            (∃ i, u i = a) ∧ K (F (List.ofFn u)) ∈ Sb := fun b _ ↦ by
      let Eb := allA.filter fun a ↦ r a b ∧ a ∉ exactThreeCoverLanguage
      have hEb_card : Eb.card < 2 ^ (n + 2) := (card_filter_le _ _).trans_lt <|
        (card_image_le.trans (card_filter_le _ _)).trans_lt <|
          hB_n_card.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hL_ge : Pout.eval (n + Nat.log 2 t) ≤ L := by
        rw [show L = Pout.eval (n + t) by simp only [L, LPoly, eComp, eAdd, n, t]]
        exact pmono (Nat.add_le_add_left (Nat.log_le_self 2 t) n)
      obtain ⟨Sb, hSbCard, hSbSpec, hSbCov⟩ := exists_distill_advice_lt (ht_eq ▸ ht_gt_L n)
        (E := Eb) (g := fun l ↦ K (F l)) (fun u hu ↦ by
          have hne : List.ofFn u ≠ [] := by
            simp only [ne_eq, List.ofFn_eq_nil_iff]; have := ht_pos n; omega
          have hrel_u : ∀ x ∈ List.ofFn u, ∀ y ∈ List.ofFn u, r x y := fun _ hx _ hy ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
            exact hr.equiv.trans (mem_filter.mp (hu i)).2.1
              (hr.equiv.symm (mem_filter.mp (hu j)).2.1)
          have hlen_u : ∀ x ∈ List.ofFn u, (encExactThreeCover x).length ≤ n := fun _ hx ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hallA_len _ (mem_filter.mp (hu i)).1
          refine ⟨fun hZ ↦ ?_, ?_⟩
          · obtain ⟨_, hx, hxA⟩ := (hFmem _ hne hrel_u).mp ((hKmem _).mp hZ)
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (mem_filter.mp (hu i)).2.2 hxA
          · have h2 := hFpar n (List.ofFn u) hne hrel_u hlen_u; rw [length_ofFn] at h2
            exact le_eval_comp ((hKlen _).trans (hph _)) (h2.trans (hpg _)))
        Eb Finset.Subset.rfl hEb_card
      exact ⟨Sb, hSbCard, fun z hz ↦ ⟨(hSbSpec z hz).1, (hSbSpec z hz).2.trans hL_ge⟩, hSbCov⟩
    choose fS hfScard hfSspec hfScov using hclass
    refine ⟨reps.attach.biUnion fun b ↦ fS b.val b.property, ?_, fun z hz ↦ ?_, fun a ha haNot ↦ ?_⟩
    · exact card_biUnion_le.trans <| (Finset.sum_le_sum fun b _ ↦ hfScard b.val b.property).trans <|
        by simp only [Finset.sum_const, card_attach, smul_eq_mul, MAdvPoly, eMul, eComp, eAdd, eC,
          n]; exact Nat.mul_le_mul_right _ hrepsCard
    · obtain ⟨b, _, hzS⟩ := mem_biUnion.mp hz; exact hfSspec b.val b.property z hzS
    · obtain ⟨b, hbReps, hab⟩ := hrepsCov a ha
      obtain ⟨u, huE, hui, huS⟩ := hfScov b hbReps a (mem_filter.mpr ⟨hallA_mem a ha, hab, haNot⟩)
      exact ⟨u, fun i ↦ hallA_len _ (mem_filter.mp (huE i)).1, fun i j ↦
        hr.equiv.trans (mem_filter.mp (huE i)).2.1 (hr.equiv.symm (mem_filter.mp (huE j)).2.1),
        hui, mem_biUnion.mpr ⟨⟨b, hbReps⟩, mem_attach _ _, huS⟩⟩
  choose Sadv hSadvCard hSadvSpec hSadvCov using hexAdv
  let advStr (m : ℕ) : List Bool := match (Sadv m).toList with
    | [] => []
    | z0 :: zs => true :: encFBL ((List.range (MAdvPoly.eval m)).map ((z0 :: zs).getD · z0))
  have hgetSadv (m idx : ℕ) (z0 : List Bool) (zs : List (List Bool))
      (hxs : (Sadv m).toList = z0 :: zs) : (z0 :: zs).getD idx z0 ∈ Sadv m :=
    Finset.mem_toList.mp (hxs.symm ▸ if hk : idx < (z0 :: zs).length then by
      rw [gD _ _ hk]; exact getElem_mem hk else by
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact List.mem_cons_self)
  have hadvStr_len (m : ℕ) : (advStr m).length ≤ pAdv.eval m := by
    dsimp only [advStr]; split; · exact Nat.zero_le _
    rename_i z0 zs hxs; rw [length_cons, lenFBL, map_map, length_map, length_range]
    have := sum_map_le_mul (List.range (MAdvPoly.eval m))
      (List.length ∘ fun idx ↦ (z0 :: zs).getD idx z0) (LPoly.eval m) fun idx _ ↦
      (hSadvSpec m _ (hgetSadv m idx z0 zs hxs)).2
    simp only [length_range, pAdv, eAdd, eMul, eC] at this ⊢; nlinarith
  refine ⟨pAdv, qWit, Vfin, advStr, hVfinP, hadvStr_len, fun x ↦ ?_⟩
  set m := (encC x).length; set n := nPoly.eval m; set t := tM.eval m; set MAdv := MAdvPoly.eval m
  have ht_pos_m : 0 < t := by change 0 < (tPoly.comp nPoly).eval m; rw [eComp]; exact ht_pos _
  constructor
  · intro hxC; have hredNot : red x ∉ exactThreeCoverLanguage := fun hA ↦ ((hredIff x).mpr hA) hxC
    obtain ⟨u, huLen, huRel, ⟨i₀, hi₀⟩, huS⟩ := hSadvCov m (red x) (Mred.length_output_le x) hredNot
    let ul := List.ofFn u; let w' := encFBL (ul.map encExactThreeCover)
    have hw'_len : w'.length ≤ qWit.eval m := by
      rw [lenFBL, map_map, length_map, length_ofFn]
      have hsum := sum_map_le_mul ul (List.length ∘ encExactThreeCover) n fun a ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact huLen i
      simp only [ul, length_ofFn, qWit, eMul, eAdd, eC] at hsum ⊢; dsimp only [t, n] at hsum ⊢
      nlinarith
    have hslot_eq (j : ℕ) (hj : j < t) : rawGetD w' j = encExactThreeCover (u ⟨j, hj⟩) := by
      rw [rawFBL, gD _ _ (by rw [length_map, length_ofFn]; exact hj), getElem_map, getElem_ofFn]
    have hbuild : buildList ((x, advStr m), w') = ul :=
      List.ext_getElem (by simp [buildList, ul, m]) fun j hj₁ _ ↦ by
        have hjt : j < t := by simpa [buildList, m, t] using hj₁
        simp only [buildList, getElem_map, getElem_range, hslot_eq j hjt, ul, getElem_ofFn]
        exact decX_enc _
    have hok : okWit ((x, advStr m), w') = true := by
      simp only [okWit, and_eq_true, all_eq_true, any_eq_true, List.mem_range, det]
      refine ⟨⟨fun j hj ↦ by rw [hslot_eq j hj]; exact ⟨huLen _, okX_enc _⟩,
        ⟨i₀.val, i₀.isLt, by rw [hslot_eq i₀.val i₀.isLt, hi₀]⟩⟩, fun j hj ↦ ?_⟩
      rw [hslot_eq 0 ht_pos_m, hslot_eq j hj]
      change dR (decX (encodeExactThreeCover _), decX (encodeExactThreeCover _)) = _
      rw [decX_enc, decX_enc, ← hdRIff]; exact huRel _ _
    refine ⟨w', hw'_len, ?_⟩
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr huS)
    have hidxM : idx < MAdv := hidx.trans_le (by rw [Finset.length_toList]; exact hSadvCard m)
    cases hxs : (Sadv m).toList with
    | nil => simp [hxs] at hidx
    | cons z0 zs =>
      simp only [Vfin, and_eq_true, any_eq_true, List.mem_range, det]
      refine ⟨⟨by simp [advStr, hxs], hok⟩, idx, hidxM, ?_⟩
      rw [show toRBDS ((x, advStr m), w') = F ul by simp [toRBDS, hok, hbuild]]
      simp only [advStr, hxs, drop_succ_cons, drop_zero, rawFBL]
      rw [gD _ _ (by rw [length_map, length_range]; exact hidxM), getElem_map, getElem_range,
        gD _ _ (by rwa [← hxs])]; simp only [hxs] at hidx_eq; exact hidx_eq.symm
  · rintro ⟨w, _, hVw⟩; simp only [Vfin, and_eq_true, any_eq_true, List.mem_range, det] at hVw
    rcases hVw with ⟨⟨hhead, hok⟩, idx, hidxM, hKeq⟩; simp only [toRBDS, hok, ↓reduceIte] at hKeq
    have hmem := ((and_eq_true _ _).mp ((and_eq_true _ _).mp hok).1).2
    have hequiv := ((and_eq_true _ _).mp hok).2
    have hnotZ : K (F (buildList ((x, advStr m), w))) ∉ Z := by
      cases hxs : (Sadv m).toList with | nil => simp [advStr, hxs] at hhead | cons z0 zs =>
        rw [hKeq]; simp only [advStr, hxs, drop_succ_cons, drop_zero, rawFBL]
        rw [gD _ _ (by rw [length_map, length_range]; exact hidxM), getElem_map, getElem_range]
        exact (hSadvSpec m _ (hgetSadv m idx z0 zs hxs)).1
    have hne : buildList ((x, advStr m), w) ≠ [] := by
      simp only [buildList, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; change t ≠ 0; omega
    have hrel_u : ∀ a ∈ buildList ((x, advStr m), w), ∀ b ∈ buildList ((x, advStr m), w), r a b :=
      fun _ ha _ hb ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        exact hr.equiv.trans (hr.equiv.symm ((hdRIff _).mpr (all_eq_true.mp hequiv i hi)))
          ((hdRIff _).mpr (all_eq_true.mp hequiv j hj))
    have hred_mem : red x ∈ buildList ((x, advStr m), w) := by
      obtain ⟨j, hj, hjeq⟩ := any_eq_true.mp hmem; simp only [det] at hjeq
      exact List.mem_map.mpr ⟨j, hj, by rw [hjeq]; exact decX_enc _⟩
    by_contra hxNotC
    exact hnotZ ((hKmem _).mpr ((hFmem _ hne hrel_u).mpr ⟨red x, hred_mem, (hredIff x).mp hxNotC⟩))
/-- **Red-Blue Dominating Set compression lower bound** (Fomin et al. 2019, Theorem 15.18):
`RBDS` parameterized by `|T|` admits no polynomial compression unless `coNP ⊆ NP/poly`. -/
theorem not_hasPolyCompression_rbds {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS :=
  fun h ↦ hcoNP (coNP_subset_NPPoly_of_hasPolyCompression_rbds h encC)
/-- `RBDS` parameterized by `|T|` admits no polynomial kernel unless `coNP ⊆ NP/poly`. -/
theorem not_hasPolyKernel_rbds {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) : ¬ HasPolyKernel encRBDS RBDSInstance.terminalCard RBDS :=
  fun h ↦ not_hasPolyCompression_rbds hcoNP h.hasPolyCompression
/-- `RBDS` parameterized by `|T|` admits no polynomial compression unless `PH = Σ₃^p`. -/
theorem not_hasPolyCompression_rbds_of_PH_ne_SigmaP_three {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) : ¬ HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS :=
  fun h ↦ hPH (PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (fun encG ↦ coNP_subset_NPPoly_of_hasPolyCompression_rbds h encG) encC)

end PaperLib.Computability
