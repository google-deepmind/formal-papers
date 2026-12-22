module

public import PaperLib.Computability.Automata.Diagnosability.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Finite Complete DFA Families and Canonical Injective Binary Instance Encodings

This module defines finite families of complete deterministic finite automata (`FinDFAFamily`) and
their intersection-emptiness decision language (`finDFAIntersectionEmptyLanguage`), constructs
canonical injective binary encodings for `FinCoDiagInstance` and `FinDFAFamily` via prefix-free
unary natural-number headers (`encodeUnaryNat`, `encodeUnaryNatList`), and establishes
polynomial-time builders (`computableInPolyTime_encode_finCoDiagInstance`,
`computableInPolyTime_encode_finDFAFamily`) over finite-alphabet multi-stack Turing machines.

## Main declarations

- **Finite DFA families and intersection emptiness**: `Diagnosability.FinDFAFamily`,
  `Diagnosability.FinDFAFamily.run`, `Diagnosability.FinDFAFamily.Accepts`,
  `Diagnosability.FinDFAFamily.accepts_def`, `Diagnosability.FinDFAFamily.accepts_iff`,
  `Diagnosability.FinDFAFamily.IsIntersectionEmpty`,
  `Diagnosability.FinDFAFamily.isIntersectionEmpty_def`,
  `Diagnosability.FinDFAFamily.isIntersectionEmpty_iff`,
  `Diagnosability.finDFAIntersectionEmptyLanguage`,
  `Diagnosability.mem_finDFAIntersectionEmptyLanguage_iff`.
- **Canonical injective binary encodings**: `Diagnosability.encodeUnaryNat`,
  `Diagnosability.encodeUnaryNatList`, `Diagnosability.FinCoDiagInstance.encode`,
  `Diagnosability.FinCoDiagInstance.encode_injective`,
  `Diagnosability.FinDFAFamily.encodeAutomaton`, `Diagnosability.FinDFAFamily.encode`,
  `Diagnosability.FinDFAFamily.encode_injective`.
- **Polynomial-time encoding builders**: `Diagnosability.computableInPolyTime_fin_nat`,
  `Diagnosability.computableInPolyTime_fin_bool`, `Diagnosability.computableInPolyTime_sum_lt`,
  `Diagnosability.computableInPolyTime_encodeUnaryNat`,
  `Diagnosability.computableInPolyTime_encode_finCoDiagInstance`,
  `Diagnosability.computableInPolyTime_encode_finDFAFamily`.
-/

@[expose] public section

namespace Diagnosability

open Computability

/-! ### Finite Families of Complete Deterministic Finite Automata -/

/-- A finite family of complete deterministic finite automata over a common nonempty finite
alphabet `Fin (nSymPred + 1)`. -/
structure FinDFAFamily where
  /-- Number of automata in the family. -/
  numAutomata : ℕ
  /-- Predecessor of the common alphabet size (`alphabetSize = nSymPred + 1 > 0`). -/
  nSymPred : ℕ
  /-- Number of states in each automaton `i`. -/
  stateCount : Fin numAutomata → ℕ
  /-- Deterministic transition function of automaton `i`. -/
  step : ∀ i : Fin numAutomata, Fin (stateCount i) → Fin (nSymPred + 1) → Fin (stateCount i)
  /-- Initial state of automaton `i` (witnessing `0 < stateCount i`). -/
  init : ∀ i : Fin numAutomata, Fin (stateCount i)
  /-- Boolean accepting-state predicate of automaton `i`. -/
  accept : ∀ i : Fin numAutomata, Fin (stateCount i) → Bool

namespace FinDFAFamily

/-- Execute automaton `i` of `F` from state `q` along word `w`. -/
def run (F : FinDFAFamily) (i : Fin F.numAutomata) (q : Fin (F.stateCount i)) :
    List (Fin (F.nSymPred + 1)) → Fin (F.stateCount i)
  | [] => q
  | a :: w => F.run i (F.step i q a) w

@[simp]
lemma run_nil (F : FinDFAFamily) (i : Fin F.numAutomata) (q : Fin (F.stateCount i)) :
    F.run i q [] = q := rfl

@[simp]
lemma run_cons (F : FinDFAFamily) (i : Fin F.numAutomata) (q : Fin (F.stateCount i))
    (a : Fin (F.nSymPred + 1)) (w : List (Fin (F.nSymPred + 1))) :
    F.run i q (a :: w) = F.run i (F.step i q a) w := rfl

@[simp]
lemma run_append (F : FinDFAFamily) (i : Fin F.numAutomata) (q : Fin (F.stateCount i))
    (w₁ w₂ : List (Fin (F.nSymPred + 1))) :
    F.run i q (w₁ ++ w₂) = F.run i (F.run i q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a w₁ ih => simp [ih]

/-- Acceptance predicate for automaton `i` of `F` on word `w`. -/
def Accepts (F : FinDFAFamily) (i : Fin F.numAutomata) (w : List (Fin (F.nSymPred + 1))) : Prop :=
  F.accept i (F.run i (F.init i) w) = true

/-- Definitional unfolding of `FinDFAFamily.Accepts`. -/
lemma accepts_def (F : FinDFAFamily) (i : Fin F.numAutomata) (w : List (Fin (F.nSymPred + 1))) :
    F.Accepts i w = (F.accept i (F.run i (F.init i) w) = true) := rfl

@[simp, grind =]
lemma accepts_iff (F : FinDFAFamily) (i : Fin F.numAutomata) (w : List (Fin (F.nSymPred + 1))) :
    F.Accepts i w ↔ F.accept i (F.run i (F.init i) w) = true := Iff.rfl

/-- The DFA family `F` has empty intersection if no finite word is accepted by all automata. -/
def IsIntersectionEmpty (F : FinDFAFamily) : Prop :=
  ∀ w : List (Fin (F.nSymPred + 1)), ∃ i : Fin F.numAutomata, ¬ F.Accepts i w

/-- Definitional unfolding of `FinDFAFamily.IsIntersectionEmpty`. -/
lemma isIntersectionEmpty_def (F : FinDFAFamily) :
    F.IsIntersectionEmpty =
      (∀ w : List (Fin (F.nSymPred + 1)), ∃ i : Fin F.numAutomata, ¬ F.Accepts i w) := rfl

@[simp, grind =]
lemma isIntersectionEmpty_iff (F : FinDFAFamily) :
    F.IsIntersectionEmpty ↔
      ∀ w : List (Fin (F.nSymPred + 1)), ∃ i : Fin F.numAutomata, ¬ F.Accepts i w := Iff.rfl

end FinDFAFamily

/-- The decision language of finite DFA families whose intersection language is empty. -/
def finDFAIntersectionEmptyLanguage : Set FinDFAFamily :=
  {F | F.IsIntersectionEmpty}

@[simp, grind =]
lemma mem_finDFAIntersectionEmptyLanguage_iff {F : FinDFAFamily} :
    F ∈ finDFAIntersectionEmptyLanguage ↔ F.IsIntersectionEmpty := Iff.rfl

/-! ### Prefix-Free Unary Natural-Number Encoding and Injective Binary Encodings -/

/-- Prefix-free unary binary encoding of `n : ℕ` (`n` copies of `true` terminated by `false`). -/
def encodeUnaryNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

@[simp]
lemma encodeUnaryNat_zero : encodeUnaryNat 0 = [false] := rfl

@[simp]
lemma encodeUnaryNat_succ (n : ℕ) : encodeUnaryNat (n + 1) = true :: encodeUnaryNat n := rfl

/-- Prefix-free binary encoding of a list of natural numbers via `encodeUnaryNat`. -/
def encodeUnaryNatList (ns : List ℕ) : List Bool :=
  ns.flatMap encodeUnaryNat

@[simp]
lemma encodeUnaryNatList_nil : encodeUnaryNatList [] = [] := rfl

@[simp]
lemma encodeUnaryNatList_cons (n : ℕ) (ns : List ℕ) :
    encodeUnaryNatList (n :: ns) = encodeUnaryNat n ++ encodeUnaryNatList ns := rfl

lemma encodeUnaryNat_prefix_inj {n₁ n₂ : ℕ} {rest₁ rest₂ : List Bool}
    (h : encodeUnaryNat n₁ ++ rest₁ = encodeUnaryNat n₂ ++ rest₂) :
    n₁ = n₂ ∧ rest₁ = rest₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero =>
      simp only [encodeUnaryNat_zero, List.singleton_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | succ n₂ =>
      simp [encodeUnaryNat_succ] at h
  | succ n₁ ih =>
    cases n₂ with
    | zero =>
      simp [encodeUnaryNat_succ] at h
    | succ n₂ =>
      simp only [encodeUnaryNat_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hn, hr⟩ := ih h
      exact ⟨congrArg Nat.succ hn, hr⟩

lemma encodeUnaryNatList_prefix_inj {ns₁ ns₂ : List ℕ} (hlen : ns₁.length = ns₂.length)
    {rest₁ rest₂ : List Bool}
    (h : encodeUnaryNatList ns₁ ++ rest₁ = encodeUnaryNatList ns₂ ++ rest₂) :
    ns₁ = ns₂ ∧ rest₁ = rest₂ := by
  induction ns₁ generalizing ns₂ with
  | nil =>
    cases ns₂ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons a₁ as₁ ih =>
    cases ns₂ with
    | nil => simp at hlen
    | cons a₂ as₂ =>
      simp only [encodeUnaryNatList_cons, List.append_assoc] at h
      obtain ⟨ha, hrest⟩ := encodeUnaryNat_prefix_inj h
      obtain ⟨has, hr⟩ := ih (by simpa using hlen) hrest
      exact ⟨congrArg₂ List.cons ha has, hr⟩

private lemma flatMap_range_eq_iff {α : Type*} (n K : ℕ) (f₁ f₂ : ℕ → List α)
    (h₁ : ∀ i < n, (f₁ i).length = K) (h₂ : ∀ i < n, (f₂ i).length = K) :
    (List.range n).flatMap f₁ = (List.range n).flatMap f₂ ↔ ∀ i < n, f₁ i = f₂ i := by
  constructor
  · intro heq
    induction n with
    | zero => intro i hi; simp at hi
    | succ n ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at heq
      have hlen1 : ((List.range n).flatMap f₁).length = n * K := by
        rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ K)
          (fun i hi ↦ h₁ i (by simp only [List.mem_range] at hi; omega))]
        simp
      have hlen2 : ((List.range n).flatMap f₂).length = n * K := by
        rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ K)
          (fun i hi ↦ h₂ i (by simp only [List.mem_range] at hi; omega))]
        simp
      obtain ⟨hpref, hlast⟩ := List.append_inj heq (hlen1.trans hlen2.symm)
      have hprev := ih (fun i hi ↦ h₁ i (by omega)) (fun i hi ↦ h₂ i (by omega)) hpref
      intro i hi
      by_cases hin : i = n
      · subst hin; exact hlast
      · exact hprev i (by omega)
  · intro h
    refine List.flatMap_congr fun i hi ↦ ?_
    simp only [List.mem_range] at hi
    exact h i hi

/-- Canonical injective binary encoding of a `FinCoDiagInstance`. -/
def FinCoDiagInstance.encode (I : FinCoDiagInstance) : List Bool :=
  encodeUnaryNatList [I.stateCount, I.eventCount, I.numAgents, I.init.val] ++
    ((List.range I.stateCount).flatMap fun x ↦
      (List.range I.eventCount).flatMap fun e ↦
        (List.range I.stateCount).map fun y ↦
          if hx : x < I.stateCount then
            if he : e < I.eventCount then
              if hy : y < I.stateCount then I.step ⟨x, hx⟩ ⟨e, he⟩ ⟨y, hy⟩
              else false
            else false
          else false) ++
    ((List.range I.eventCount).map fun e ↦
      if he : e < I.eventCount then I.isFault ⟨e, he⟩ else false) ++
    ((List.range I.numAgents).flatMap fun i ↦
      (List.range I.eventCount).map fun e ↦
        if hi : i < I.numAgents then
          if he : e < I.eventCount then I.isObs ⟨i, hi⟩ ⟨e, he⟩ else false
        else false)

/-- Injectivity of the canonical binary encoding `FinCoDiagInstance.encode`. -/
theorem FinCoDiagInstance.encode_injective : Function.Injective FinCoDiagInstance.encode := by
  intro I₁ I₂ heq
  rcases I₁ with ⟨sc₁, ec₁, na₁, step₁, init₁, fault₁, obs₁⟩
  rcases I₂ with ⟨sc₂, ec₂, na₂, step₂, init₂, fault₂, obs₂⟩
  dsimp only [FinCoDiagInstance.encode] at heq
  simp only [List.append_assoc] at heq
  obtain ⟨hhdr, hrest⟩ := encodeUnaryNatList_prefix_inj (by simp) heq
  simp only [List.cons.injEq, and_true] at hhdr
  rcases hhdr with ⟨rfl, rfl, rfl, hinit⟩
  have hinit_eq : init₁ = init₂ := Fin.ext hinit
  subst hinit_eq
  let s₁ := (List.range sc₁).flatMap fun x ↦
    (List.range ec₁).flatMap fun e ↦
      (List.range sc₁).map fun y ↦
        if hx : x < sc₁ then if he : e < ec₁ then if hy : y < sc₁ then
          step₁ ⟨x, hx⟩ ⟨e, he⟩ ⟨y, hy⟩ else false else false else false
  let s₂ := (List.range sc₁).flatMap fun x ↦
    (List.range ec₁).flatMap fun e ↦
      (List.range sc₁).map fun y ↦
        if hx : x < sc₁ then if he : e < ec₁ then if hy : y < sc₁ then
          step₂ ⟨x, hx⟩ ⟨e, he⟩ ⟨y, hy⟩ else false else false else false
  let f₁ := (List.range ec₁).map fun e ↦ if he : e < ec₁ then fault₁ ⟨e, he⟩ else false
  let f₂ := (List.range ec₁).map fun e ↦ if he : e < ec₁ then fault₂ ⟨e, he⟩ else false
  let o₁ := (List.range na₁).flatMap fun i ↦
    (List.range ec₁).map fun e ↦
      if hi : i < na₁ then if he : e < ec₁ then obs₁ ⟨i, hi⟩ ⟨e, he⟩ else false else false
  let o₂ := (List.range na₁).flatMap fun i ↦
    (List.range ec₁).map fun e ↦
      if hi : i < na₁ then if he : e < ec₁ then obs₂ ⟨i, hi⟩ ⟨e, he⟩ else false else false
  change s₁ ++ (f₁ ++ o₁) = s₂ ++ (f₂ ++ o₂) at hrest
  have hs_len : s₁.length = s₂.length := by
    simp [s₁, s₂, List.length_flatMap, List.map_const']
  obtain ⟨hs_eq, hfo⟩ := List.append_inj hrest hs_len
  have hf_len : f₁.length = f₂.length := by simp [f₁, f₂]
  obtain ⟨hf_eq, ho_eq⟩ := List.append_inj hfo hf_len
  have hstep_fun : step₁ = step₂ := by
    funext x e y
    have hx := (flatMap_range_eq_iff sc₁ (ec₁ * sc₁) _ _
      (fun _ _ ↦ by simp [List.length_flatMap, List.map_const'])
      (fun _ _ ↦ by simp [List.length_flatMap, List.map_const'])).mp hs_eq x.val x.isLt
    have he := (flatMap_range_eq_iff ec₁ sc₁ _ _
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).mp hx e.val e.isLt
    have hy := congrArg (·[y.val]?) he
    simp only [List.getElem?_map, List.getElem?_range y.isLt, Option.map_some,
      dite_eq_left x.isLt, dite_eq_left e.isLt, dite_eq_left y.isLt, Option.some.injEq] at hy
    exact hy
  have hfault_fun : fault₁ = fault₂ := by
    funext e
    have he := congrArg (·[e.val]?) hf_eq
    simp only [f₁, f₂, List.getElem?_map, List.getElem?_range e.isLt, Option.map_some,
      dite_eq_left e.isLt, Option.some.injEq] at he
    exact he
  have hobs_fun : obs₁ = obs₂ := by
    funext i e
    have hi := (flatMap_range_eq_iff na₁ ec₁ _ _
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).mp ho_eq i.val i.isLt
    have he := congrArg (·[e.val]?) hi
    simp only [List.getElem?_map, List.getElem?_range e.isLt, Option.map_some,
      dite_eq_left i.isLt, dite_eq_left e.isLt, Option.some.injEq] at he
    exact he
  subst hstep_fun hfault_fun hobs_fun
  rfl

/-- Encode a single automaton `i` inside `FinDFAFamily.encode`. -/
def FinDFAFamily.encodeAutomaton (F : FinDFAFamily) (i : ℕ) : List Bool :=
  if hi : i < F.numAutomata then
    let idx : Fin F.numAutomata := ⟨i, hi⟩
    encodeUnaryNat (F.stateCount idx) ++
      encodeUnaryNat (F.init idx).val ++
      ((List.range (F.stateCount idx)).flatMap fun q ↦
        (List.range (F.nSymPred + 1)).flatMap fun a ↦
          encodeUnaryNat (if hq : q < F.stateCount idx then
            if ha : a < F.nSymPred + 1 then (F.step idx ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)) ++
      ((List.range (F.stateCount idx)).map fun q ↦
        if hq : q < F.stateCount idx then F.accept idx ⟨q, hq⟩ else false)
  else []

/-- Canonical injective binary encoding of a `FinDFAFamily`. -/
def FinDFAFamily.encode (F : FinDFAFamily) : List Bool :=
  encodeUnaryNatList [F.numAutomata, F.nSymPred] ++
    (List.range F.numAutomata).flatMap F.encodeAutomaton

private lemma flatMap_range_offset_inj {m : ℕ} {f₁ f₂ : ℕ → List Bool} (R : ℕ → Prop)
    {rest₁ rest₂ : List Bool}
    (hstep : ∀ k < m, ∀ r₁ r₂ : List Bool,
      f₁ k ++ r₁ = f₂ k ++ r₂ → R k ∧ r₁ = r₂)
    (h : (List.range m).flatMap f₁ ++ rest₁ = (List.range m).flatMap f₂ ++ rest₂) :
    (∀ k < m, R k) ∧ rest₁ = rest₂ := by
  suffices aux : ∀ (n d : ℕ) (hnd : d + n = m) (r₁ r₂ : List Bool),
      ((List.range n).map (fun j ↦ d + j)).flatMap f₁ ++ r₁ =
        ((List.range n).map (fun j ↦ d + j)).flatMap f₂ ++ r₂ →
      (∀ j < n, R (d + j)) ∧ r₁ = r₂ by
    have h0 := aux m 0 (Nat.zero_add m) rest₁ rest₂ (by simpa using h)
    exact ⟨fun k hk ↦ by simpa using h0.1 k hk, h0.2⟩
  intro n; induction n with
  | zero =>
    intro d _ r₁ r₂ heq
    exact ⟨fun j hj ↦ by simp at hj, heq⟩
  | succ n ih =>
    intro d hnd r₁ r₂ heq
    simp only [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.append_assoc,
      Nat.add_zero] at heq
    obtain ⟨hd, htail⟩ := hstep d (by omega) _ _ heq
    have hmap : ∀ f : ℕ → List Bool,
        (((List.range n).map Nat.succ).map (fun j ↦ d + j)).flatMap f =
        ((List.range n).map (fun j ↦ (d + 1) + j)).flatMap f := by
      intro f; congr 1; rw [List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply]; omega
    rw [hmap f₁, hmap f₂] at htail
    obtain ⟨hj_all, hr⟩ := ih (d + 1) (by omega) r₁ r₂ htail
    refine ⟨fun j hj ↦ ?_, hr⟩
    cases j with
    | zero => simpa using hd
    | succ j => simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj_all j (by omega)

/-- Injectivity of the canonical binary encoding `FinDFAFamily.encode`. -/
theorem FinDFAFamily.encode_injective : Function.Injective FinDFAFamily.encode := by
  intro F₁ F₂ heq
  rcases F₁ with ⟨m₁, nS₁, sc₁, step₁, init₁, acc₁⟩
  rcases F₂ with ⟨m₂, nS₂, sc₂, step₂, init₂, acc₂⟩
  dsimp only [FinDFAFamily.encode] at heq
  obtain ⟨hhdr, hbody⟩ := encodeUnaryNatList_prefix_inj (by simp) heq
  simp only [List.cons.injEq, and_true] at hhdr
  rcases hhdr with ⟨rfl, rfl⟩
  let F₁ : FinDFAFamily := ⟨m₁, nS₁, sc₁, step₁, init₁, acc₁⟩
  let F₂ : FinDFAFamily := ⟨m₁, nS₁, sc₂, step₂, init₂, acc₂⟩
  have hbody' : (List.range m₁).flatMap F₁.encodeAutomaton ++ [] =
      (List.range m₁).flatMap F₂.encodeAutomaton ++ [] := by simpa using hbody
  have hchunk : ∀ (k : ℕ) (hk : k < m₁) (r₁ r₂ : List Bool),
      F₁.encodeAutomaton k ++ r₁ = F₂.encodeAutomaton k ++ r₂ →
        (sc₁ ⟨k, hk⟩ = sc₂ ⟨k, hk⟩ ∧
          (∀ hsc : sc₁ ⟨k, hk⟩ = sc₂ ⟨k, hk⟩,
            (init₁ ⟨k, hk⟩).val = (init₂ ⟨k, hk⟩).val ∧
            (∀ (q : Fin (sc₁ ⟨k, hk⟩)) (a : Fin (nS₁ + 1)),
              (step₁ ⟨k, hk⟩ q a).val = (step₂ ⟨k, hk⟩ (Fin.cast hsc q) a).val) ∧
            (∀ q : Fin (sc₁ ⟨k, hk⟩),
              acc₁ ⟨k, hk⟩ q = acc₂ ⟨k, hk⟩ (Fin.cast hsc q)))) ∧
        r₁ = r₂ := by
    intro k hk r₁ r₂ hcr
    dsimp only [FinDFAFamily.encodeAutomaton, F₁, F₂] at hcr
    rw [dite_eq_left hk, dite_eq_left hk] at hcr
    simp only [List.append_assoc] at hcr
    obtain ⟨hsc_eq, hcr1⟩ := encodeUnaryNat_prefix_inj hcr
    obtain ⟨hinit_eq, hcr2⟩ := encodeUnaryNat_prefix_inj hcr1
    let s₁ := (List.range (sc₁ ⟨k, hk⟩)).flatMap fun q ↦
      (List.range (nS₁ + 1)).flatMap fun a ↦
        encodeUnaryNat (if hq : q < sc₁ ⟨k, hk⟩ then
          if ha : a < nS₁ + 1 then (step₁ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)
    let s₂ := (List.range (sc₂ ⟨k, hk⟩)).flatMap fun q ↦
      (List.range (nS₁ + 1)).flatMap fun a ↦
        encodeUnaryNat (if hq : q < sc₂ ⟨k, hk⟩ then
          if ha : a < nS₁ + 1 then (step₂ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)
    let a₁ := (List.range (sc₁ ⟨k, hk⟩)).map fun q ↦
      if hq : q < sc₁ ⟨k, hk⟩ then acc₁ ⟨k, hk⟩ ⟨q, hq⟩ else false
    let a₂ := (List.range (sc₂ ⟨k, hk⟩)).map fun q ↦
      if hq : q < sc₂ ⟨k, hk⟩ then acc₂ ⟨k, hk⟩ ⟨q, hq⟩ else false
    change s₁ ++ (a₁ ++ r₁) = s₂ ++ (a₂ ++ r₂) at hcr2
    have hq_all : (∀ q < sc₁ ⟨k, hk⟩,
        ((List.range (nS₁ + 1)).flatMap fun a ↦
          encodeUnaryNat (if hq : q < sc₁ ⟨k, hk⟩ then
            if ha : a < nS₁ + 1 then (step₁ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)) =
        ((List.range (nS₁ + 1)).flatMap fun a ↦
          encodeUnaryNat (if hq : q < sc₂ ⟨k, hk⟩ then
            if ha : a < nS₁ + 1 then (step₂ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0))) ∧
        (a₁ ++ r₁ = a₂ ++ r₂) := by
      have hcr2' : (List.range (sc₁ ⟨k, hk⟩)).flatMap (fun q ↦
          (List.range (nS₁ + 1)).flatMap fun a ↦
            encodeUnaryNat (if hq : q < sc₁ ⟨k, hk⟩ then
              if ha : a < nS₁ + 1 then (step₁ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)) ++
          (a₁ ++ r₁) =
        (List.range (sc₁ ⟨k, hk⟩)).flatMap (fun q ↦
          (List.range (nS₁ + 1)).flatMap fun a ↦
            encodeUnaryNat (if hq : q < sc₂ ⟨k, hk⟩ then
              if ha : a < nS₁ + 1 then (step₂ ⟨k, hk⟩ ⟨q, hq⟩ ⟨a, ha⟩).val else 0 else 0)) ++
          (a₂ ++ r₂) := by
        simpa [s₁, s₂, hsc_eq] using hcr2
      refine flatMap_range_offset_inj _ (fun q hq u₁ u₂ hu ↦ ?_) hcr2'
      have hu' := flatMap_range_offset_inj _ (fun a ha v₁ v₂ hv ↦ by
        obtain ⟨hn, hr⟩ := encodeUnaryNat_prefix_inj hv
        exact ⟨congrArg encodeUnaryNat hn, hr⟩) hu
      exact ⟨List.flatMap_congr fun a ha ↦ hu'.1 a (by simp only [List.mem_range] at ha; omega),
        hu'.2⟩
    have ha_len : a₁.length = a₂.length := by simp [a₁, a₂, hsc_eq]
    obtain ⟨ha_eq, hr_eq⟩ := List.append_inj hq_all.2 ha_len
    refine ⟨⟨hsc_eq, fun hsc ↦ ⟨hinit_eq, fun q a ↦ ?_, fun q ↦ ?_⟩⟩, hr_eq⟩
    · have hrow := hq_all.1 q.val q.isLt
      have hrow' : (List.range (nS₁ + 1)).flatMap (fun a' ↦
          encodeUnaryNat (if hq : q.val < sc₁ ⟨k, hk⟩ then
            if ha : a' < nS₁ + 1 then
              (step₁ ⟨k, hk⟩ ⟨q.val, hq⟩ ⟨a', ha⟩).val else 0 else 0)) ++ [] =
        (List.range (nS₁ + 1)).flatMap (fun a' ↦
          encodeUnaryNat (if hq : q.val < sc₂ ⟨k, hk⟩ then
            if ha : a' < nS₁ + 1 then
              (step₂ ⟨k, hk⟩ ⟨q.val, hq⟩ ⟨a', ha⟩).val else 0 else 0)) ++ [] := by
        simpa using hrow
      have hval := (flatMap_range_offset_inj _ (fun a' ha' v₁ v₂ hv ↦ by
        obtain ⟨hn, hr⟩ := encodeUnaryNat_prefix_inj hv
        exact ⟨hn, hr⟩) hrow').1 a.val a.isLt
      have hq2 : q.val < sc₂ ⟨k, hk⟩ := hsc ▸ q.isLt
      have hq_cast : (⟨q.val, hq2⟩ : Fin (sc₂ ⟨k, hk⟩)) = Fin.cast hsc q := Fin.ext rfl
      simpa [dite_eq_left q.isLt, dite_eq_left hq2, dite_eq_left a.isLt, hq_cast] using hval
    · have hget := congrArg (·[q.val]?) ha_eq
      have hq2 : q.val < sc₂ ⟨k, hk⟩ := hsc ▸ q.isLt
      have hq_cast : (⟨q.val, hq2⟩ : Fin (sc₂ ⟨k, hk⟩)) = Fin.cast hsc q := Fin.ext rfl
      simp only [a₁, a₂, List.getElem?_map, List.getElem?_range q.isLt,
        List.getElem?_range hq2, Option.map_some, dite_eq_left q.isLt,
        dite_eq_left hq2, Option.some.injEq] at hget
      simpa [hq_cast] using hget
  have hall := (flatMap_range_offset_inj
    (fun k ↦ ∀ hk : k < m₁, sc₁ ⟨k, hk⟩ = sc₂ ⟨k, hk⟩ ∧
      (∀ hsc : sc₁ ⟨k, hk⟩ = sc₂ ⟨k, hk⟩,
        (init₁ ⟨k, hk⟩).val = (init₂ ⟨k, hk⟩).val ∧
        (∀ (q : Fin (sc₁ ⟨k, hk⟩)) (a : Fin (nS₁ + 1)),
          (step₁ ⟨k, hk⟩ q a).val = (step₂ ⟨k, hk⟩ (Fin.cast hsc q) a).val) ∧
        (∀ q : Fin (sc₁ ⟨k, hk⟩),
          acc₁ ⟨k, hk⟩ q = acc₂ ⟨k, hk⟩ (Fin.cast hsc q))))
    (fun k hk r₁ r₂ hcr ↦ by
      obtain ⟨h1, h2⟩ := hchunk k hk r₁ r₂ hcr
      exact ⟨fun _ ↦ h1, h2⟩) hbody').1
  clear hchunk hbody' hbody F₁ F₂
  have hsc_eq : sc₁ = sc₂ := funext fun i ↦ (hall i.val i.isLt i.isLt).1
  subst hsc_eq
  have hinit_eq : init₁ = init₂ := funext fun i ↦ Fin.ext ((hall i.val i.isLt i.isLt).2 rfl).1
  have hstep_eq : step₁ = step₂ :=
    funext fun i ↦ funext fun q ↦ funext fun a ↦ Fin.ext
        (((hall i.val i.isLt i.isLt).2 rfl).2.1 q a)
  have hacc_eq : acc₁ = acc₂ :=
    funext fun i ↦ funext fun q ↦ ((hall i.val i.isLt i.isLt).2 rfl).2.2 q
  subst hinit_eq hstep_eq hacc_eq
  rfl

/-! ### Polynomial-Time Encoding Builders -/

section PolyTimeBuilders

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-- Replace an encoding-level polynomial-time builder `g : α → List βΓ` with `f : α → β` when
`eb (f x) = g x` for all `x`. -/
private theorem computableInPolyTime_of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩

/-- Any function from a fixed finite index type `Fin K` into `ℕ` is computable in polynomial time
in unary. -/
theorem computableInPolyTime_fin_nat (K : ℕ) (g : Fin K → ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ if h : n < K then g ⟨n, h⟩ else 0) := by
  induction K with
  | zero =>
    exact (pconst 0).of_eq fun n ↦ by simp
  | succ K ih =>
    let g' : Fin K → ℕ := fun i ↦ g i.castSucc
    have heq : (fun n ↦ if h : n < K + 1 then g ⟨n, h⟩ else 0) =
        (fun n ↦ if decide (n = K) then g (Fin.last K)
          else if h : n < K then g' ⟨n, h⟩ else 0) := by
      funext n
      by_cases hK : n = K
      · subst hK; simp [Fin.last]
      · simp only [decide_eq_false hK, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : n < K
        · rw [dite_eq_left (by omega), dite_eq_left hlt]; rfl
        · rw [dite_eq_right (by omega), dite_eq_right hlt]
    rw [heq]
    exact ComputableInPolyTime.ite
      (((computableInPolyTime_id unaryUnit).prodMk (pconst K)).comp computableInPolyTime_eq_unary)
      (pconst (g (Fin.last K))) (ih g')

/-- Any Boolean predicate on a fixed finite index type `Fin K` is computable in polynomial time. -/
theorem computableInPolyTime_fin_bool (K : ℕ) (g : Fin K → Bool) :
    ComputableInPolyTime unaryUnit encodeBool (fun n ↦ if h : n < K then g ⟨n, h⟩ else false) := by
  induction K with
  | zero =>
    exact (pconst false).of_eq fun n ↦ by simp
  | succ K ih =>
    let g' : Fin K → Bool := fun i ↦ g i.castSucc
    have heq : (fun n ↦ if h : n < K + 1 then g ⟨n, h⟩ else false) =
        (fun n ↦ if decide (n = K) then g (Fin.last K)
          else if h : n < K then g' ⟨n, h⟩ else false) := by
      funext n
      by_cases hK : n = K
      · subst hK; simp [Fin.last]
      · simp only [decide_eq_false hK, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : n < K
        · rw [dite_eq_left (by omega), dite_eq_left hlt]; rfl
        · rw [dite_eq_right (by omega), dite_eq_right hlt]
    rw [heq]
    exact ComputableInPolyTime.ite
      (((computableInPolyTime_id unaryUnit).prodMk (pconst K)).comp computableInPolyTime_eq_unary)
      (pconst (g (Fin.last K))) (ih g')

/-- Bounded unary summation `(List.range (bound x)).map (fun i ↦ g (x, i)) |>.sum` in FP. -/
theorem computableInPolyTime_sum_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {g : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hg : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit g) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).map (fun i ↦ g (x, i))).sum) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ List.replicate (g p.1) true ++ p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((List.range k).map (fun i ↦ g (x, i))).sum := fun x k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ]; simp [step, List.range_succ, ih, Nat.add_comm]
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hg.exists_output_length_poly with ⟨Bg, hBg⟩
  let C : Polynomial ℕ := Bg.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      (iterUnary step (fun _ ↦ []) x j).length ≤ j * C.eval (ea x).length := fun x j hj ↦ by
    rw [hinv x j]
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      have h1 := ih (by omega)
      have hbg := hBg (x, j); simp only [length_unaryUnit, length_encodeProdList] at hbg
      have hbj : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : g (x, j) ≤ C.eval (ea x).length := hbg.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bg.monotone_eval_nat (by omega))
      rw [Nat.add_one_mul]; omega
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((pfst.comp hg).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate).prodMk psnd).comp computableInPolyTime_list_append
  have hiter := hbound.iterate_unary (pconst []) (step := step) hstep (Bb * C) fun x j hj ↦ by
    rw [Polynomial.eval_mul]
    exact (hlen x j hj).trans (Nat.mul_le_mul_right _
      (hj.trans (by simpa [length_unaryUnit] using hBb x)))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

/-- `encodeUnaryNat` is computable in polynomial time from `unaryUnit`. -/
theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  ((((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
    computableInPolyTime_list_replicate).prodMk (pconst [false])).comp
    computableInPolyTime_list_append

/-- Build `FinCoDiagInstance.encode (f x)` in polynomial time from unary dimensions and Boolean
transition/fault/observation tables. -/
theorem computableInPolyTime_encode_finCoDiagInstance {α αΓ : Type} {ea : α → List αΓ}
    (f : α → FinCoDiagInstance)
    (hsc : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).stateCount))
    (hec : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).eventCount))
    (hna : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).numAgents))
    (hinit : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).init.val))
    (stepFn : ((α × ℕ) × ℕ) × ℕ → Bool)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit)
      encodeBool stepFn)
    (hstep_eq : ∀ (x : α) (q : Fin (f x).stateCount) (e : Fin (f x).eventCount)
      (q' : Fin (f x).stateCount), stepFn (((x, q.val), e.val), q'.val) = (f x).step q e q')
    (faultFn : α × ℕ → Bool)
    (hfault : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool faultFn)
    (hfault_eq : ∀ (x : α) (e : Fin (f x).eventCount), faultFn (x, e.val) = (f x).isFault e)
    (obsFn : (α × ℕ) × ℕ → Bool)
    (hobs : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool obsFn)
    (hobs_eq : ∀ (x : α) (i : Fin (f x).numAgents) (e : Fin (f x).eventCount),
      obsFn ((x, i.val), e.val) = (f x).isObs i e) :
    ComputableInPolyTime ea FinCoDiagInstance.encode f := by
  rcases computableInPolyTime_iff.mp hsc with ⟨Msc⟩
  let _ := Msc.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Msc.inputAlphabet
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have h1 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (f x).stateCount) := hsc.comp computableInPolyTime_encodeUnaryNat
  have h2 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (f x).eventCount) := hec.comp computableInPolyTime_encodeUnaryNat
  have h3 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (f x).numAgents) := hna.comp computableInPolyTime_encodeUnaryNat
  have h4 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (f x).init.val) := hinit.comp computableInPolyTime_encodeUnaryNat
  have hhdr : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNatList [(f x).stateCount, (f x).eventCount, (f x).numAgents,
        (f x).init.val]) :=
    (((h1.prodMk h2).comp computableInPolyTime_list_append).prodMk
      ((h3.prodMk h4).comp computableInPolyTime_list_append)).comp
      computableInPolyTime_list_append |>.of_eq fun x ↦ by
        simp [encodeUnaryNatList, List.append_assoc]
  have hstep_inner : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun p ↦ (List.range (f p.1.1).stateCount).map fun q' ↦ stepFn (p, q')) :=
    ((pfst.comp pfst).comp hsc).build_bool_list hstep
  have hstep_mid : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (f p.1).eventCount).flatMap fun e ↦
        (List.range (f p.1).stateCount).map fun q' ↦ stepFn ((p, e), q')) :=
    (pfst.comp hec).build_flatMap_bool hstep_inner
  have hstep_out : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (f x).stateCount).flatMap fun q ↦
        (List.range (f x).eventCount).flatMap fun e ↦
          (List.range (f x).stateCount).map fun q' ↦ stepFn (((x, q), e), q')) :=
    hsc.build_flatMap_bool hstep_mid
  have hfault_out : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (f x).eventCount).map fun e ↦ faultFn (x, e)) :=
    hec.build_bool_list hfault
  have hobs_inner : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (f p.1).eventCount).map fun e ↦ obsFn (p, e)) :=
    (pfst.comp hec).build_bool_list hobs
  have hobs_out : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (f x).numAgents).flatMap fun i ↦
        (List.range (f x).eventCount).map fun e ↦ obsFn ((x, i), e)) :=
    hna.build_flatMap_bool hobs_inner
  have hall := (((hhdr.prodMk hstep_out).comp computableInPolyTime_list_append).prodMk
    ((hfault_out.prodMk hobs_out).comp computableInPolyTime_list_append)).comp
    computableInPolyTime_list_append
  refine computableInPolyTime_of_encode_eq hall fun x ↦ ?_
  dsimp only [Function.comp_apply, FinCoDiagInstance.encode]
  simp only [List.append_assoc]
  congr 1; congr 1
  · refine List.flatMap_congr fun q hq ↦ List.flatMap_congr fun e he ↦
      List.map_congr_left fun q' hq' ↦ ?_
    simp only [List.mem_range] at hq he hq'
    rw [dite_eq_left hq, dite_eq_left he, dite_eq_left hq', hstep_eq x ⟨q, hq⟩ ⟨e, he⟩ ⟨q', hq'⟩]
  · congr 1
    · refine List.map_congr_left fun e he ↦ ?_
      simp only [List.mem_range] at he
      rw [dite_eq_left he, hfault_eq x ⟨e, he⟩]
    · refine List.flatMap_congr fun i hi ↦ List.map_congr_left fun e he ↦ ?_
      simp only [List.mem_range] at hi he
      rw [dite_eq_left hi, dite_eq_left he, hobs_eq x ⟨i, hi⟩ ⟨e, he⟩]

/-- Build `FinDFAFamily.encode (F x)` in polynomial time from unary dimensions and transition/accept
functions. -/
theorem computableInPolyTime_encode_finDFAFamily {α αΓ : Type} {ea : α → List αΓ}
    (F : α → FinDFAFamily)
    (hna : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).numAutomata))
    (hns : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).nSymPred))
    (scFn : α × ℕ → ℕ)
    (hsc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit scFn)
    (hsc_eq : ∀ (x : α) (i : Fin (F x).numAutomata), scFn (x, i.val) = (F x).stateCount i)
    (initFn : α × ℕ → ℕ)
    (hinit : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit initFn)
    (hinit_eq : ∀ (x : α) (i : Fin (F x).numAutomata), initFn (x, i.val) = ((F x).init i).val)
    (stepFn : ((α × ℕ) × ℕ) × ℕ → ℕ)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit)
      unaryUnit stepFn)
    (hstep_eq : ∀ (x : α) (i : Fin (F x).numAutomata) (q : Fin ((F x).stateCount i))
      (a : Fin ((F x).nSymPred + 1)), stepFn (((x, i.val), q.val), a.val) = ((F x).step i q a).val)
    (accFn : (α × ℕ) × ℕ → Bool)
    (hacc : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool accFn)
    (hacc_eq : ∀ (x : α) (i : Fin (F x).numAutomata) (q : Fin ((F x).stateCount i)),
      accFn ((x, i.val), q.val) = (F x).accept i q) :
    ComputableInPolyTime ea FinDFAFamily.encode F := by
  rcases computableInPolyTime_iff.mp hna with ⟨Mna⟩
  let _ := Mna.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mna.inputAlphabet
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hhdr : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNatList [(F x).numAutomata, (F x).nSymPred]) :=
    ((hna.comp computableInPolyTime_encodeUnaryNat).prodMk
      (hns.comp computableInPolyTime_encodeUnaryNat)).comp
      computableInPolyTime_list_append |>.of_eq fun x ↦ by simp [encodeUnaryNatList]
  have h1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (scFn p)) := hsc.comp computableInPolyTime_encodeUnaryNat
  have h2 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (initFn p)) := hinit.comp computableInPolyTime_encodeUnaryNat
  have hns1 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ (F q.1.1).nSymPred + 1) :=
    ((pfst.comp pfst).comp hns).comp computableInPolyTime_succ_unary
  have hstep_inner : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ (List.range ((F q.1.1).nSymPred + 1)).flatMap fun a ↦
        encodeUnaryNat (stepFn (q, a))) :=
    hns1.build_flatMap_bool (hstep.comp computableInPolyTime_encodeUnaryNat)
  have hstep_mid : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (scFn p)).flatMap fun q ↦
        (List.range ((F p.1).nSymPred + 1)).flatMap fun a ↦
          encodeUnaryNat (stepFn ((p, q), a))) :=
    hsc.build_flatMap_bool hstep_inner
  have hacc_mid : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (scFn p)).map fun q ↦ accFn (p, q)) :=
    hsc.build_bool_list hacc
  have haut : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (scFn p) ++ encodeUnaryNat (initFn p) ++
        ((List.range (scFn p)).flatMap fun q ↦
          (List.range ((F p.1).nSymPred + 1)).flatMap fun a ↦
            encodeUnaryNat (stepFn ((p, q), a))) ++
        ((List.range (scFn p)).map fun q ↦ accFn (p, q))) :=
    (((h1.prodMk h2).comp computableInPolyTime_list_append).prodMk
      ((hstep_mid.prodMk hacc_mid).comp computableInPolyTime_list_append)).comp
      computableInPolyTime_list_append |>.of_eq fun p ↦ by simp [List.append_assoc]
  have hbody := hna.build_flatMap_bool haut
  refine computableInPolyTime_of_encode_eq
    ((hhdr.prodMk hbody).comp computableInPolyTime_list_append) fun x ↦ ?_
  dsimp only [Function.comp_apply, FinDFAFamily.encode]
  congr 1
  refine List.flatMap_congr fun i hi ↦ ?_
  simp only [List.mem_range] at hi
  dsimp only [FinDFAFamily.encodeAutomaton]
  rw [dite_eq_left hi]
  let idx : Fin (F x).numAutomata := ⟨i, hi⟩
  have hsc_i : scFn (x, i) = (F x).stateCount idx := hsc_eq x idx
  have hinit_i : initFn (x, i) = ((F x).init idx).val := hinit_eq x idx
  simp only [hsc_i, hinit_i]
  congr 1
  · congr 1
    refine List.flatMap_congr fun q hq ↦ List.flatMap_congr fun a ha ↦ ?_
    simp only [List.mem_range] at hq ha
    rw [dite_eq_left hq, dite_eq_left ha, hstep_eq x idx ⟨q, hq⟩ ⟨a, ha⟩]
  · refine List.map_congr_left fun q hq ↦ ?_
    simp only [List.mem_range] at hq
    rw [dite_eq_left hq, hacc_eq x idx ⟨q, hq⟩]

end PolyTimeBuilders

end Diagnosability
