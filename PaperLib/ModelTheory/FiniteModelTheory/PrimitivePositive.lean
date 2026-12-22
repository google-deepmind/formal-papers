module

public import PaperLib.ModelTheory.FiniteModelTheory.PosetStructure

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Primitive-Positive Definability and Computable Gadget Contraction

This module develops primitive-positive (`pp`) formulas over finite relational signatures, tuple
satisfaction, preservation under relational homomorphisms, primitive-positive definability
`PaperLib.RelStruct.PPDefines`, deterministic connected-component minimum representatives
`PaperLib.compRep` on `Fin N`, and the deterministic gadget-contraction reduction
`PaperLib.ppContract` establishing
`Nonempty (B'.struct.Hom A') ↔ Nonempty ((ppContract F B').struct.Hom A)`.

## Main definitions

* `PaperLib.PPAtom`, `PaperLib.PPFormula`, `PaperLib.PPFormula.Eval`: atomic relational formulas,
  existential-conjunctive formulas with explicit variable equalities, and satisfaction in Boolean
  structures.
* `PaperLib.RelStruct.PPDefines`, `PaperLib.PPFamily`, `PaperLib.IsPPDefinition`: primitive-positive
  definability and explicit defining formula families.
* `PaperLib.compMinStep`, `PaperLib.compRep`, `PaperLib.compRoots`, `PaperLib.compToNew`,
  `PaperLib.compFromNew`: bounded-relaxation connected-component quotient on `Fin N`.
* `PaperLib.allTuples`, `PaperLib.activeGadgets`, `PaperLib.ppContract`: deterministic gadget
  contraction of finite Boolean relational structures.

## Main results

* `PaperLib.PPFormula.Eval.map_hom`: primitive-positive formulas are preserved by homomorphisms.
* `PaperLib.compRep_eq_iff_eqvGen`: `N`-step label minimization computes exact equivalence-closure
  connected components on `Fin N`.
* `PaperLib.ppContract_hom_iff`, `PaperLib.ppContract_hom_iff_of_numVerts_eq`: whenever `F`
  pp-defines `A'` from `A`, `B'` maps homomorphically to `A'` if and only if `ppContract F B'` maps
  homomorphically to `A`.

## References

* P. Jeavons, *On the algebraic structure of combinatorial problems*, Theoretical Computer Science
  200(1--2):185--204, 1998, doi:10.1016/S0304-3975(97)00230-2.
* L. Barto and M. Kozik, *Absorption in universal algebra and CSP*, in *The Constraint Satisfaction
  Problem: Complexity and Approximability*, Dagstuhl Follow-Ups, vol. 7, pp. 45--77, 2017,
  doi:10.4230/DFU.Vol7.15301.2.
* Alexey Barsukov, Mamadou Moustapha Kanté, *Generalisations of Matrix Partitions : Complexity
  and Obstructions*, arXiv:2107.13809 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Function

/-! ### 1. Primitive-Positive Formulas and Definability -/

/-- An atomic relational formula `rel(vars₀, ..., vars_{k-1})` over signature `σ` using variable
indices in `Fin totalVars`. -/
@[ext]
structure PPAtom (σ : FinSignature) (totalVars : ℕ) where
  /-- Relation symbol index in `Fin σ.numRels`. -/
  rel : Fin σ.numRels
  /-- Tuple of variable indices assigned to arguments of `rel`. -/
  vars : Fin (σ.arity rel) → Fin totalVars

/-- A primitive-positive (`pp`) formula over signature `σ` with `numFree` free variables, consisting
of `numExist` existentially quantified variables, a list `eqs` of variable equalities, and a list
`atoms` of relational atoms (with `true` represented by the empty conjunction). -/
@[ext]
structure PPFormula (σ : FinSignature) (numFree : ℕ) where
  /-- Number of existentially quantified variables. -/
  numExist : ℕ
  /-- Equality constraints between variable indices in `Fin (numFree + numExist)`. -/
  eqs : List (Fin (numFree + numExist) × Fin (numFree + numExist))
  /-- Relational atoms over the combined variable scope `Fin (numFree + numExist)`. -/
  atoms : List (PPAtom σ (numFree + numExist))

namespace PPFormula

/-- Satisfaction of a `PPFormula` `φ` in a Boolean relational structure `G` at a free-variable tuple
`xs : Fin n → V`. -/
@[expose] def Eval {σ : FinSignature} {n : ℕ} {V : Type*} (φ : PPFormula σ n)
    (G : RelStruct σ.arity Bool V) (xs : Fin n → V) : Prop :=
  ∃ ext : Fin φ.numExist → V,
    let env := Fin.append xs ext
    (∀ p ∈ φ.eqs, env p.1 = env p.2) ∧
    (∀ a ∈ φ.atoms, G.interp a.rel (env ∘ a.vars) = true)

/-- Characterization of `PPFormula.Eval`. -/
theorem eval_iff {σ : FinSignature} {n : ℕ} {V : Type*} (φ : PPFormula σ n)
    (G : RelStruct σ.arity Bool V) (xs : Fin n → V) :
    φ.Eval G xs ↔ ∃ ext : Fin φ.numExist → V,
      let env := Fin.append xs ext
      (∀ p ∈ φ.eqs, env p.1 = env p.2) ∧
      (∀ a ∈ φ.atoms, G.interp a.rel (env ∘ a.vars) = true) := .rfl

/-- Primitive-positive formulas are preserved forward along relational homomorphisms. -/
theorem Eval.map_hom {σ : FinSignature} {n : ℕ} {V W : Type*} {φ : PPFormula σ n}
    {G : RelStruct σ.arity Bool V} {H : RelStruct σ.arity Bool W}
    (h : G.Hom H) {xs : Fin n → V} (hx : φ.Eval G xs) :
    φ.Eval H (h ∘ xs) := by
  obtain ⟨ext, heqs, hatoms⟩ := hx
  have happ : Fin.append (h ∘ xs) (h ∘ ext) = h ∘ Fin.append xs ext := by
    ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  refine ⟨h ∘ ext, fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · rw [happ]; exact congrArg h (heqs p hp)
  · rw [happ]; exact h.map_bool (hatoms a ha)

end PPFormula

/-- A Boolean `σ`-structure `A` **pp-defines** a Boolean `σ'`-structure `A'` on the same domain `V`
if every relation of `A'` is defined by a `PPFormula` over `σ`. -/
@[expose] def RelStruct.PPDefines {σ σ' : FinSignature} {V : Type*}
    (A : RelStruct σ.arity Bool V) (A' : RelStruct σ'.arity Bool V) : Prop :=
  ∀ j : Fin σ'.numRels, ∃ φ : PPFormula σ (σ'.arity j),
    ∀ t : Fin (σ'.arity j) → V, A'.interp j t = true ↔ φ.Eval A t

/-- An explicit family of primitive-positive formulas defining each symbol of `σ'` in terms of `σ`.
-/
@[ext]
structure PPFamily (σ σ' : FinSignature) where
  /-- Primitive-positive defining formula for each relation symbol `j : Fin σ'.numRels`. -/
  formulas : (j : Fin σ'.numRels) → PPFormula σ (σ'.arity j)

/-- Predicate asserting that `F : PPFamily σ σ'` is a primitive-positive definition of `A'` from
`A`. -/
@[expose] def IsPPDefinition {σ σ' : FinSignature} {V : Type*}
    (A : RelStruct σ.arity Bool V) (A' : RelStruct σ'.arity Bool V)
    (F : PPFamily σ σ') : Prop :=
  ∀ (j : Fin σ'.numRels) (t : Fin (σ'.arity j) → V),
    A'.interp j t = true ↔ (F.formulas j).Eval A t

/-- `A.PPDefines A'` holds iff there exists an explicit `PPFamily` witnessing `IsPPDefinition`. -/
theorem RelStruct.ppDefines_iff_exists_ppFamily {σ σ' : FinSignature} {V : Type*}
    (A : RelStruct σ.arity Bool V) (A' : RelStruct σ'.arity Bool V) :
    A.PPDefines A' ↔ ∃ F : PPFamily σ σ', IsPPDefinition A A' F :=
  ⟨fun h ↦ ⟨⟨fun j ↦ (h j).choose⟩, fun j t ↦ (h j).choose_spec t⟩,
    fun ⟨F, hF⟩ j ↦ ⟨F.formulas j, fun t ↦ hF j t⟩⟩

/-! ### 2. Deterministic Connected-Component Minimum Representative -/

section CompRep

/-- One relaxation step replacing `label u` by the minimum of `label u` and the current labels of
all undirected neighbors of `u` in `pairs`. -/
@[expose] def compMinStep {N : ℕ} (pairs : List (Fin N × Fin N)) (label : Fin N → Fin N)
    (u : Fin N) : Fin N :=
  pairs.foldl
    (fun acc p ↦ if p.1 = u then min acc (label p.2)
      else if p.2 = u then min acc (label p.1) else acc)
    (label u)

/-- Deterministic connected-component minimum representative on `Fin N` obtained by `N`-fold
iteration of `compMinStep` from `id`. -/
@[expose] def compRep {N : ℕ} (pairs : List (Fin N × Fin N)) : Fin N → Fin N :=
  (compMinStep pairs)^[N] id

/-- Unfolding lemma for `compMinStep`. -/
theorem compMinStep_apply {N : ℕ} (pairs : List (Fin N × Fin N)) (label : Fin N → Fin N)
    (u : Fin N) :
    compMinStep pairs label u = pairs.foldl (fun acc p ↦
      if p.1 = u then min acc (label p.2)
      else if p.2 = u then min acc (label p.1) else acc) (label u) := rfl

/-- Unfolding lemma for `compRep`. -/
theorem compRep_eq_iterate {N : ℕ} (pairs : List (Fin N × Fin N)) :
    compRep pairs = (compMinStep pairs)^[N] id := rfl

private def stepFun {N : ℕ} (label : Fin N → Fin N) (u acc : Fin N) (p : Fin N × Fin N) : Fin N :=
  if p.1 = u then min acc (label p.2)
  else if p.2 = u then min acc (label p.1) else acc

private theorem stepFun_le {N : ℕ} (label : Fin N → Fin N) (u acc : Fin N) (p : Fin N × Fin N) :
    stepFun label u acc p ≤ acc := by
  dsimp [stepFun]; split_ifs <;> simp

private theorem foldl_stepFun_le {N : ℕ} (l : List (Fin N × Fin N)) (label : Fin N → Fin N)
    (u init : Fin N) : l.foldl (stepFun label u) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simpa [List.foldl_cons] using (ih (stepFun label u init a)).trans (stepFun_le label u init a)

private theorem foldl_stepFun_le_of_mem {N : ℕ} {l : List (Fin N × Fin N)}
    {label : Fin N → Fin N} {u y : Fin N} {p : Fin N × Fin N} (hp : p ∈ l)
    (hadj : (p.1 = u ∧ p.2 = y) ∨ (p.2 = u ∧ p.1 = y)) (init : Fin N) :
    l.foldl (stepFun label u) init ≤ label y := by
  induction l generalizing init with
  | nil => cases hp
  | cons a t ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine (foldl_stepFun_le t label u (stepFun label u init p)).trans ?_
      dsimp [stepFun]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · split_ifs with h1'
        · exact (min_le_right _ _).trans_eq (congrArg label (h1.trans (h1'.symm.trans h2)))
        · rw [h2]; exact min_le_right _ _
    · exact ih hmem (stepFun label u init a)

private theorem foldl_stepFun_eqv {N : ℕ} (pairs l : List (Fin N × Fin N))
    (hl : ∀ p ∈ l, p ∈ pairs) (label : Fin N → Fin N)
    (hlabel : ∀ x, Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) x (label x))
    {u init : Fin N} (hinit : Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u init) :
    Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u (l.foldl (stepFun label u) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih (fun p hp ↦ hl p (List.mem_cons_of_mem a hp))
    have ha : a ∈ pairs := hl a List.mem_cons_self
    dsimp [stepFun]
    split_ifs with h1 h2
    · rcases min_choice init (label a.2) with hmin | hmin <;> rw [hmin]
      · exact hinit
      · exact .trans _ a.2 _ (.rel _ _ (h1 ▸ ha)) (hlabel a.2)
    · rcases min_choice init (label a.1) with hmin | hmin <;> rw [hmin]
      · exact hinit
      · exact .trans _ a.1 _ (.symm _ _ (.rel _ _ (h2 ▸ ha))) (hlabel a.1)
    · exact hinit

/-- `compMinStep` never increases any label. -/
theorem compMinStep_le {N : ℕ} (pairs : List (Fin N × Fin N)) (label : Fin N → Fin N) (u : Fin N) :
    compMinStep pairs label u ≤ label u :=
  foldl_stepFun_le pairs label u (label u)

/-- Iterating `compMinStep` is antitone in the step count. -/
theorem iterate_compMinStep_antitone {N : ℕ} (pairs : List (Fin N × Fin N))
    (label : Fin N → Fin N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : Fin N) :
    (compMinStep pairs)^[m₂] label u ≤ (compMinStep pairs)^[m₁] label u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    calc (compMinStep pairs)^[m₁ + (k + 1)] label u
        = compMinStep pairs ((compMinStep pairs)^[m₁ + k] label) u := by
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
      _ ≤ (compMinStep pairs)^[m₁ + k] label u := compMinStep_le pairs _ u
      _ ≤ (compMinStep pairs)^[m₁] label u := ih

/-- `compMinStep` bounds `u`'s label by every undirected neighbor's previous label. -/
theorem compMinStep_le_edge {N : ℕ} (pairs : List (Fin N × Fin N)) (label : Fin N → Fin N)
    {u v : Fin N} (huv : (u, v) ∈ pairs ∨ (v, u) ∈ pairs) :
    compMinStep pairs label u ≤ label v := by
  rcases huv with h | h
  · exact foldl_stepFun_le_of_mem h (.inl ⟨rfl, rfl⟩) (label u)
  · exact foldl_stepFun_le_of_mem h (.inr ⟨rfl, rfl⟩) (label u)

/-- Every iterate `(compMinStep pairs)^[m] id u` remains in the connected component of `u`. -/
theorem eqvGen_iterate_compMinStep {N : ℕ} (pairs : List (Fin N × Fin N)) (m : ℕ) (u : Fin N) :
    Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u ((compMinStep pairs)^[m] id u) := by
  induction m generalizing u with
  | zero => exact .refl u
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact foldl_stepFun_eqv pairs pairs (fun _ h ↦ h) _ ih (ih u)

private inductive SymWalk {N : ℕ} (pairs : List (Fin N × Fin N)) : ℕ → Fin N → Fin N → Prop
  | zero (x : Fin N) : SymWalk pairs 0 x x
  | succ {k : ℕ} {x y z : Fin N} :
      SymWalk pairs k x y → ((y, z) ∈ pairs ∨ (z, y) ∈ pairs) → SymWalk pairs (k + 1) x z

private theorem symWalk_le_iterate {N : ℕ} (pairs : List (Fin N × Fin N))
    {k : ℕ} {v u : Fin N} (hw : SymWalk pairs k v u) :
    (compMinStep pairs)^[k] id u ≤ v := by
  induction hw with
  | zero _ => exact le_rfl
  | succ _ hadj ih =>
    rw [Function.iterate_succ_apply']
    exact (compMinStep_le_edge pairs _ (Or.symm hadj)).trans ih

private theorem symWalk_trans {N : ℕ} {pairs : List (Fin N × Fin N)} {k₁ k₂ : ℕ}
    {x y z : Fin N} (h₁ : SymWalk pairs k₁ x y) (h₂ : SymWalk pairs k₂ y z) :
    SymWalk pairs (k₁ + k₂) x z := by
  induction h₂ with
  | zero => exact h₁
  | succ _ hadj ih => exact .succ (ih h₁) hadj

private theorem symWalk_symm {N : ℕ} {pairs : List (Fin N × Fin N)} {k : ℕ} {x y : Fin N}
    (h : SymWalk pairs k x y) : SymWalk pairs k y x := by
  induction h with
  | zero a => exact .zero a
  | @succ _ _ _ c _ hbc ih =>
    simpa [Nat.add_comm] using symWalk_trans (.succ (.zero c) (Or.symm hbc)) ih

private theorem eqvGen_iff_exists_symWalk {N : ℕ} (pairs : List (Fin N × Fin N)) (u v : Fin N) :
    Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u v ↔ ∃ k, SymWalk pairs k u v := by
  constructor
  · intro h
    induction h with
    | rel a _ hab => exact ⟨1, .succ (.zero a) (.inl hab)⟩
    | refl a => exact ⟨0, .zero a⟩
    | symm _ _ _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k, symWalk_symm hk⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂; exact ⟨k₁ + k₂, symWalk_trans hk₁ hk₂⟩
  · rintro ⟨_, hk⟩
    induction hk with
    | zero a => exact .refl a
    | succ _ hadj ih =>
      rcases hadj with h | h
      · exact .trans _ _ _ ih (.rel _ _ h)
      · exact .trans _ _ _ ih (.symm _ _ (.rel _ _ h))

private theorem symWalk_iff_exists_fn {N : ℕ} (pairs : List (Fin N × Fin N)) (k : ℕ)
    (u v : Fin N) :
    SymWalk pairs k u v ↔ ∃ w : Fin (k + 1) → Fin N,
      w 0 = u ∧ w ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ i : Fin k, (w i.castSucc, w i.succ) ∈ pairs ∨ (w i.succ, w i.castSucc) ∈ pairs := by
  constructor
  · intro hw
    induction hw with
    | zero x => exact ⟨fun _ ↦ x, rfl, rfl, fun i ↦ i.elim0⟩
    | @succ k _ y z _ hyz ih =>
      obtain ⟨w, hw0, hwk, hwadj⟩ := ih
      let w' : Fin (k + 2) → Fin N := fun i ↦ if hi : i.val < k + 1 then w ⟨i.val, hi⟩ else z
      refine ⟨w', by simp [w', hw0], by simp [w'], fun i ↦ ?_⟩
      by_cases hi : i.val < k
      · have hi1 : i.val + 1 < k + 1 := by omega
        have hi0 : i.val < k + 1 := by omega
        simpa [w', hi0, hi1] using hwadj ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        have hi0 : i.val < k + 1 := by omega
        have hnot : ¬ i.val + 1 < k + 1 := by omega
        have hwi : w ⟨i.val, hi0⟩ = y := by
          have : (⟨i.val, hi0⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
          rw [this, hwk]
        simp [w', hi0, hnot, hwi, hyz]
  · rintro ⟨w, hw0, hwk, hwadj⟩
    suffices h : ∀ (m : ℕ) (hm : m ≤ k), SymWalk pairs m u (w ⟨m, Nat.lt_succ_of_le hm⟩) by
      simpa [hwk] using h k le_rfl
    intro m hm
    induction m with
    | zero => simpa [hw0] using SymWalk.zero u
    | succ m ih => exact .succ (ih (Nat.le_of_succ_le hm)) (hwadj ⟨m, hm⟩)

private theorem exists_symWalk_lt_of_exists {N : ℕ} (pairs : List (Fin N × Fin N))
    {u v : Fin N} (hex : ∃ k, SymWalk pairs k u v) : ∃ k < N, SymWalk pairs k u v := by
  classical
  let k₀ := Nat.find hex
  have hk₀ : SymWalk pairs k₀ u v := Nat.find_spec hex
  by_cases hlt : k₀ < N
  · exact ⟨k₀, hlt, hk₀⟩
  · exfalso
    obtain ⟨w, hw0, hwk, hwadj⟩ := (symWalk_iff_exists_fn pairs k₀ u v).mp hk₀
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (k₀ + 1)) := by simp; omega
    obtain ⟨i, j, hij_ne, hwij⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hwij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    let d := j.val - i.val
    let k' := k₀ - d
    have hk'_lt : k' < k₀ := by dsimp [k', d]; omega
    let w' : Fin (k' + 1) → Fin N := fun t ↦
      if ht : t.val ≤
          i.val then w ⟨t.val, by omega⟩ else w ⟨t.val + d, by dsimp [k', d] at *; omega⟩
    have hw'_le : ∀ (s : Fin (k' + 1)) (hs : s.val ≤ i.val),
        w' s = w ⟨s.val, by dsimp only [k', d] at *; omega⟩ :=
      fun s hs ↦ by simp only [w', hs, ↓reduceDIte]
    have hw'_gt : ∀ (s : Fin (k' + 1)) (hs : ¬ s.val ≤ i.val),
        w' s = w ⟨s.val + d, by dsimp only [k', d] at *; omega⟩ :=
      fun s hs ↦ by simp only [w', hs, ↓reduceDIte]
    have hw'0 : w' 0 = u := (hw'_le 0 (Nat.zero_le _)).trans hw0
    have hw'k : w' ⟨k', Nat.lt_succ_self k'⟩ = v := by
      by_cases hk'i : k' ≤ i.val
      · have hij_eq : j.val = k₀ := by dsimp only [k', d] at *; omega
        have hi_eq : i.val = k' := by dsimp only [k', d] at *; omega
        rw [hw'_le _ hk'i, show (⟨k', by omega⟩ : Fin (k₀ + 1)) = i from Fin.ext hi_eq.symm,
          hwij, show j = ⟨k₀, Nat.lt_succ_self k₀⟩ from Fin.ext hij_eq, hwk]
      · have hk'd : k' + d = k₀ := by dsimp only [k', d] at *; omega
        rw [hw'_gt _ hk'i,
          show (⟨k' + d, by omega⟩ : Fin (k₀ + 1)) = ⟨k₀, Nat.lt_succ_self k₀⟩ from Fin.ext hk'd,
          hwk]
    have hw'adj : ∀ t : Fin k',
        (w' t.castSucc, w' t.succ) ∈ pairs ∨ (w' t.succ, w' t.castSucc) ∈ pairs := fun t ↦ by
      by_cases ht1 : t.val + 1 ≤ i.val
      · rw [hw'_le t.castSucc (by simp; omega), hw'_le t.succ (by simp; omega)]
        exact hwadj ⟨t.val, by omega⟩
      · by_cases ht0 : t.val ≤ i.val
        · have hti : t.val = i.val := by omega
          rw [hw'_le t.castSucc ht0, hw'_gt t.succ ht1]
          have hw_l : w ⟨t.castSucc.val, by dsimp only [k', d] at *; omega⟩ =
              w ⟨j.val, by omega⟩ := by
            rw [show (⟨t.castSucc.val, by dsimp only [k', d] at *; omega⟩ : Fin (k₀ + 1)) = i
              from Fin.ext hti]
            exact hwij
          have hj_lt : j.val < k₀ := by dsimp only [k', d] at *; omega
          have hw_r : (⟨t.succ.val + d, by dsimp only [k', d] at *; omega⟩ : Fin (k₀ + 1)) =
              ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only [Fin.val_succ, d] at *; omega)
          rw [hw_l, hw_r]
          exact hwadj ⟨j.val, hj_lt⟩
        · have htd_lt : t.val + d < k₀ := by dsimp only [k', d] at *; omega
          rw [hw'_gt t.castSucc (by simp; omega), hw'_gt t.succ (by simp; omega)]
          have hw_l : (⟨t.castSucc.val + d, by dsimp only [k', d] at *; omega⟩ : Fin (k₀ + 1)) =
              (⟨t.val + d, htd_lt⟩ : Fin k₀).castSucc := rfl
          have hw_r : (⟨t.succ.val + d, by dsimp only [k', d] at *; omega⟩ : Fin (k₀ + 1)) =
              (⟨t.val + d, htd_lt⟩ : Fin k₀).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hw_l, hw_r]
          exact hwadj ⟨t.val + d, htd_lt⟩
    exact Nat.find_min hex hk'_lt ((symWalk_iff_exists_fn pairs k' u v).mpr ⟨w', hw'0, hw'k,
      hw'adj⟩)

/-- `compRep pairs u` is at most every vertex in `u`'s connected component. -/
theorem compRep_le_of_eqvGen {N : ℕ} (pairs : List (Fin N × Fin N)) {u v : Fin N}
    (h : Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u v) : compRep pairs u ≤ v := by
  obtain ⟨k, hk⟩ := (eqvGen_iff_exists_symWalk pairs v u).mp (.symm _ _ h)
  obtain ⟨k', hk'lt, hk'⟩ := exists_symWalk_lt_of_exists pairs ⟨k, hk⟩
  exact (iterate_compMinStep_antitone pairs id (Nat.le_of_lt hk'lt) u).trans
    (symWalk_le_iterate pairs hk')

/-- Two vertices share the same `compRep` representative iff they lie in the same connected
component of the equivalence closure of `pairs`. -/
theorem compRep_eq_iff_eqvGen {N : ℕ} (pairs : List (Fin N × Fin N)) (u v : Fin N) :
    compRep pairs u = compRep pairs v ↔ Relation.EqvGen (fun a b ↦ (a, b) ∈ pairs) u v := by
  refine ⟨fun h ↦ .trans _ (compRep pairs u) _ (eqvGen_iterate_compMinStep pairs N u)
    (h ▸ .symm _ _ (eqvGen_iterate_compMinStep pairs N v)), fun h ↦ le_antisymm ?_ ?_⟩
  · exact compRep_le_of_eqvGen pairs (.trans _ v _ h (eqvGen_iterate_compMinStep pairs N v))
  · exact compRep_le_of_eqvGen pairs
      (.trans _ u _ (.symm _ _ h) (eqvGen_iterate_compMinStep pairs N u))

/-- `compRep pairs` is idempotent. -/
@[simp] theorem compRep_idem {N : ℕ} (pairs : List (Fin N × Fin N)) (u : Fin N) :
    compRep pairs (compRep pairs u) = compRep pairs u :=
  (compRep_eq_iff_eqvGen pairs _ _).mpr (.symm _ _ (eqvGen_iterate_compMinStep pairs N u))

/-- Every edge in `pairs` receives equal `compRep` representatives at both endpoints. -/
theorem compRep_eq_of_mem {N : ℕ} (pairs : List (Fin N × Fin N)) {p : Fin N × Fin N}
    (hp : p ∈ pairs) : compRep pairs p.1 = compRep pairs p.2 :=
  (compRep_eq_iff_eqvGen pairs p.1 p.2).mpr (.rel _ _ hp)

/-- Sorted list of component-minimum root representatives for `pairs`. -/
@[expose] def compRoots {N : ℕ} (pairs : List (Fin N × Fin N)) : List (Fin N) :=
  (List.finRange N).filter fun u ↦ decide (compRep pairs u = u)

/-- A vertex belongs to `compRoots pairs` iff it is a fixed point of `compRep pairs`. -/
@[simp] theorem mem_compRoots_iff {N : ℕ} (pairs : List (Fin N × Fin N)) (u : Fin N) :
    u ∈ compRoots pairs ↔ compRep pairs u = u := by
  simp [compRoots]

/-- Unfolding lemma for `compRoots`. -/
theorem compRoots_eq_filter {N : ℕ} (pairs : List (Fin N × Fin N)) :
    compRoots pairs = (List.finRange N).filter fun u ↦ decide (compRep pairs u = u) := rfl

/-- `compRoots pairs` is duplicate-free. -/
theorem nodup_compRoots {N : ℕ} (pairs : List (Fin N × Fin N)) : (compRoots pairs).Nodup :=
  (List.nodup_finRange N).filter _

/-- Every representative `compRep pairs u` belongs to `compRoots pairs`. -/
theorem compRep_mem_compRoots {N : ℕ} (pairs : List (Fin N × Fin N)) (u : Fin N) :
    compRep pairs u ∈ compRoots pairs :=
  (mem_compRoots_iff pairs _).mpr (compRep_idem pairs u)

/-- Deterministic quotient projection `Fin N → Fin (compRoots pairs).length`. -/
@[expose] def compToNew {N : ℕ} (pairs : List (Fin N × Fin N)) (u : Fin N) :
    Fin (compRoots pairs).length :=
  ⟨(compRoots pairs).idxOf (compRep pairs u),
    List.idxOf_lt_length_iff.mpr (compRep_mem_compRoots pairs u)⟩

/-- Canonical section `Fin (compRoots pairs).length → Fin N` returning component roots. -/
@[expose] def compFromNew {N : ℕ} (pairs : List (Fin N × Fin N))
    (k : Fin (compRoots pairs).length) : Fin N :=
  (compRoots pairs)[k]

/-- `compFromNew` composed with `compToNew` recovers `compRep`. -/
@[simp] theorem compFromNew_compToNew {N : ℕ} (pairs : List (Fin N × Fin N)) (u : Fin N) :
    compFromNew pairs (compToNew pairs u) = compRep pairs u :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (compRep_mem_compRoots pairs u))

/-- `compFromNew` is a right inverse to `compToNew`. -/
@[simp] theorem compToNew_compFromNew {N : ℕ} (pairs : List (Fin N × Fin N))
    (k : Fin (compRoots pairs).length) : compToNew pairs (compFromNew pairs k) = k := by
  ext; dsimp [compToNew, compFromNew]
  rw [(mem_compRoots_iff pairs _).mp (List.getElem_mem k.isLt)]
  exact (nodup_compRoots pairs).idxOf_getElem k.val k.isLt

/-- `compToNew` identifies two vertices iff they share the same `compRep`. -/
theorem compToNew_eq_iff {N : ℕ} (pairs : List (Fin N × Fin N)) (u v : Fin N) :
    compToNew pairs u = compToNew pairs v ↔ compRep pairs u = compRep pairs v :=
  ⟨fun h ↦ by simpa using congrArg (compFromNew pairs) h, fun h ↦ by ext; simp [compToNew, h]⟩

/-- Every pair in `pairs` is collapsed to the same quotient vertex by `compToNew`. -/
theorem compToNew_eq_of_mem {N : ℕ} (pairs : List (Fin N × Fin N)) {p : Fin N × Fin N}
    (hp : p ∈ pairs) : compToNew pairs p.1 = compToNew pairs p.2 :=
  (compToNew_eq_iff pairs p.1 p.2).mpr (compRep_eq_of_mem pairs hp)

/-- Any map `f : Fin N → V` constant across `pairs` factors through `compToNew` via `compFromNew`.
-/
theorem compToNew_factor {N : ℕ} {V : Type*} (pairs : List (Fin N × Fin N)) (f : Fin N → V)
    (hf : ∀ p ∈ pairs, f p.1 = f p.2) (u : Fin N) :
    f (compFromNew pairs (compToNew pairs u)) = f u := by
  rw [compFromNew_compToNew]
  suffices h : ∀ a b, Relation.EqvGen (fun x y ↦ (x, y) ∈ pairs) a b → f a = f b from
    (h u (compRep pairs u) (eqvGen_iterate_compMinStep pairs N u)).symm
  intro a b hab
  induction hab with
  | rel x y hxy => exact hf (x, y) hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CompRep

/-! ### 3. Computable Gadget Contraction (`ppContract`) -/

section PPContract

/-- Deterministic enumeration of all tuples `Fin k → Fin n`. -/
@[expose] def allTuples : (k n : ℕ) → List (Fin k → Fin n)
  | 0, _ => [Fin.elim0]
  | k + 1, n => (List.finRange n).flatMap fun x ↦ (allTuples k n).map (Fin.cons x)

/-- Base case of `allTuples` for arity `0`. -/
@[simp] theorem allTuples_zero (n : ℕ) : allTuples 0 n = [Fin.elim0] := rfl

/-- Recursive step of `allTuples` for arity `k + 1`. -/
@[simp] theorem allTuples_succ (k n : ℕ) :
    allTuples (k + 1) n = (List.finRange n).flatMap fun x ↦ (allTuples k n).map (Fin.cons x) := rfl

/-- Every tuple `t : Fin k → Fin n` appears in `allTuples k n`. -/
theorem mem_allTuples (k n : ℕ) (t : Fin k → Fin n) : t ∈ allTuples k n := by
  induction k with
  | zero => rw [Subsingleton.elim t Fin.elim0]; simp [allTuples]
  | succ k ih =>
    have ht : t = Fin.cons (t 0) (Fin.tail t) := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [ht, allTuples, List.mem_flatMap]
    exact ⟨t 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail t, ih _, rfl⟩⟩

/-- Length of `allTuples k n` is `n ^ k`. -/
@[simp] theorem length_allTuples (k n : ℕ) : (allTuples k n).length = n ^ k := by
  induction k with
  | zero => simp [allTuples]
  | succ k ih => simp [allTuples, ih, Nat.pow_succ']

/-- Deterministic list of all active relation-tuple pairs `⟨j, t⟩` of `B'`. -/
@[expose] def activeGadgets {σ' : FinSignature} (B' : FinRelStruct σ' Bool) :
    List (Σ j : Fin σ'.numRels, Fin (σ'.arity j) → Fin B'.numVerts) :=
  (List.finRange σ'.numRels).flatMap fun j ↦
    ((allTuples (σ'.arity j) B'.numVerts).filter fun t ↦ B'.struct.interp j t).map fun t ↦ ⟨j, t⟩

/-- Unfolding lemma for `activeGadgets`. -/
theorem activeGadgets_eq {σ' : FinSignature} (B' : FinRelStruct σ' Bool) :
    activeGadgets B' = (List.finRange σ'.numRels).flatMap fun j ↦
      ((allTuples (σ'.arity j) B'.numVerts).filter fun t ↦ B'.struct.interp j t).map
        fun t ↦ ⟨j, t⟩ := rfl

/-- A tagged tuple belongs to `activeGadgets B'` iff it holds in `B'`. -/
@[simp] theorem mem_activeGadgets_iff {σ' : FinSignature} (B' : FinRelStruct σ' Bool)
    (g : Σ j : Fin σ'.numRels, Fin (σ'.arity j) → Fin B'.numVerts) :
    g ∈ activeGadgets B' ↔ B'.struct.interp g.1 g.2 = true := by
  rcases g with ⟨j, t⟩
  simp only [activeGadgets, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, Sigma.mk.inj_iff]
  refine ⟨?_, fun ht ↦ ⟨j, t, ⟨mem_allTuples _ _ t, ht⟩, rfl, .rfl⟩⟩
  rintro ⟨_, t', ⟨_, ht'⟩, rfl, hteq⟩
  simpa [eq_of_heq hteq] using ht'

/-- Starting vertex offset in the uncontracted gadget union for gadget index `idx`. -/
@[expose] def gadgetOffset {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool)
    (idx : ℕ) : ℕ :=
  B'.numVerts + (((activeGadgets B').take idx).map fun g ↦ (F.formulas g.1).numExist).sum

/-- Total number of vertices in the uncontracted gadget union for `F` and `B'`. -/
@[expose] def rawN {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) : ℕ :=
  gadgetOffset F B' (activeGadgets B').length

/-- Unfolding lemma for `gadgetOffset`. -/
theorem gadgetOffset_eq {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool)
    (idx : ℕ) : gadgetOffset F B' idx = B'.numVerts +
      (((activeGadgets B').take idx).map fun g ↦ (F.formulas g.1).numExist).sum := rfl

/-- Unfolding lemma for `rawN`. -/
theorem rawN_eq {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) :
    rawN F B' = gadgetOffset F B' (activeGadgets B').length := rfl

/-- The initial gadget offset equals `B'.numVerts`. -/
@[simp] theorem gadgetOffset_zero {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) : gadgetOffset F B' 0 = B'.numVerts := by
  simp [gadgetOffset]

/-- Step formula for `gadgetOffset` at `k < (activeGadgets B').length`. -/
theorem gadgetOffset_succ_of_lt {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) {k : ℕ} (hk : k < (activeGadgets B').length) :
    gadgetOffset F B' (k + 1) =
      gadgetOffset F B' k + (F.formulas (activeGadgets B')[k].1).numExist := by
  simp only [gadgetOffset, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Stabilization of `gadgetOffset` for `(activeGadgets B').length ≤ k`. -/
theorem gadgetOffset_succ_of_ge {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) {k : ℕ} (hk : (activeGadgets B').length ≤ k) :
    gadgetOffset F B' (k + 1) = gadgetOffset F B' k := by
  simp only [gadgetOffset, List.take_of_length_le hk,
    List.take_of_length_le (hk.trans (Nat.le_succ k))]

/-- Monotonicity of `gadgetOffset`. -/
theorem gadgetOffset_mono {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) {a b : ℕ} (hab : a ≤ b) :
    gadgetOffset F B' a ≤ gadgetOffset F B' b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc]
    by_cases hlt : a + d < (activeGadgets B').length
    · rw [gadgetOffset_succ_of_lt F B' hlt]; exact Nat.le_add_right _ _
    · rw [gadgetOffset_succ_of_ge F B' (not_lt.mp hlt)]

/-- `B'.numVerts` is bounded by `rawN F B'`. -/
theorem numVerts_le_rawN {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) : B'.numVerts ≤ rawN F B' :=
  (gadgetOffset_zero F B').symm ▸ gadgetOffset_mono F B' (Nat.zero_le _)

/-- Map sending local variables of active gadget `idx` into `Fin (rawN F B')`. -/
@[expose] def gadgetVar {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool)
    (idx : Fin (activeGadgets B').length) :
    Fin (σ'.arity (activeGadgets B')[idx].1 + (F.formulas (activeGadgets B')[idx].1).numExist) →
      Fin (rawN F B') :=
  Fin.addCases
    (fun i ↦ Fin.castLE (numVerts_le_rawN F B') ((activeGadgets B')[idx].2 i))
    (fun k ↦ ⟨gadgetOffset F B' idx + k.val, by
      have hsucc : gadgetOffset F B' (idx.val + 1) ≤ rawN F B' := gadgetOffset_mono F B' idx.isLt
      rw [gadgetOffset_succ_of_lt F B' idx.isLt] at hsucc
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hsucc⟩)

/-- On free variables, `gadgetVar` embeds the active gadget's tuple into `Fin (rawN F B')`. -/
@[simp] theorem gadgetVar_castAdd {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (idx : Fin (activeGadgets B').length)
    (i : Fin (σ'.arity (activeGadgets B')[idx].1)) :
    gadgetVar F B' idx (Fin.castAdd (F.formulas (activeGadgets B')[idx.val].1).numExist i) =
      Fin.castLE (numVerts_le_rawN F B') ((activeGadgets B')[idx].2 i) :=
  Fin.addCases_left _

/-- On existential variables, `gadgetVar` shifts by `gadgetOffset F B' idx`. -/
@[simp] theorem gadgetVar_natAdd {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (idx : Fin (activeGadgets B').length)
    (k : Fin (F.formulas (activeGadgets B')[idx].1).numExist) :
    (gadgetVar F B' idx (Fin.natAdd (σ'.arity (activeGadgets B')[idx.val].1) k) : ℕ) =
      gadgetOffset F B' idx + k.val := by
  simp [gadgetVar]

/-- Value of `gadgetVar` on indices at or above the relation arity. -/
theorem gadgetVar_val_of_ge {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (idx : Fin (activeGadgets B').length)
    (v : Fin (σ'.arity (activeGadgets B')[idx].1 + (F.formulas (activeGadgets B')[idx].1).numExist))
    (hv : ¬ v.val < σ'.arity (activeGadgets B')[idx].1) :
    (gadgetVar F B' idx v).val =
      gadgetOffset F B' idx + (v.val - σ'.arity (activeGadgets B')[idx].1) := by
  have hvle : σ'.arity (activeGadgets B')[idx].1 ≤ v.val := not_lt.mp hv
  have hvlt := v.isLt
  have heq : v = Fin.natAdd (σ'.arity (activeGadgets B')[idx].1)
      ⟨v.val - σ'.arity (activeGadgets B')[idx].1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  rw [heq]
  simpa using gadgetVar_natAdd F B' idx ⟨v.val - σ'.arity (activeGadgets B')[idx].1, by omega⟩

private def assignUpTo {σ σ' : FinSignature} {V : Type*} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (h : Fin B'.numVerts → V)
    (ext : ∀ idx : Fin (activeGadgets B').length,
      Fin (F.formulas (activeGadgets B')[idx].1).numExist → V) :
    (k u : ℕ) → u < gadgetOffset F B' k → V
  | 0, u, hu => h ⟨u, by simpa using hu⟩
  | k + 1, u, hu =>
    if hk : k < (activeGadgets B').length then
      if hlt : u < gadgetOffset F B' k then assignUpTo F B' h ext k u hlt
      else ext ⟨k, hk⟩ ⟨u - gadgetOffset F B' k, by
        rw [gadgetOffset_succ_of_lt F B' hk] at hu
        exact Nat.sub_lt_left_of_lt_add (not_lt.mp hlt) hu⟩
    else assignUpTo F B' h ext k u (by rwa [gadgetOffset_succ_of_ge F B' (not_lt.mp hk)] at hu)

private theorem assignUpTo_eq_of_le {σ σ' : FinSignature} {V : Type*} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (h : Fin B'.numVerts → V)
    (ext : ∀ idx : Fin (activeGadgets B').length,
      Fin (F.formulas (activeGadgets B')[idx].1).numExist → V)
    {k m u : ℕ} (hkm : k ≤ m) (hu : u < gadgetOffset F B' k) :
    assignUpTo F B' h ext m u (lt_of_lt_of_le hu (gadgetOffset_mono F B' hkm)) =
      assignUpTo F B' h ext k u hu := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hkm; rfl
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hkm' : k ≤ m := by omega
      have hum : u < gadgetOffset F B' m := lt_of_lt_of_le hu (gadgetOffset_mono F B' hkm')
      by_cases hmk : m < (activeGadgets B').length
      · change (if hk' : m < (activeGadgets B').length then
          if hlt' : u < gadgetOffset F B' m then assignUpTo F B' h ext m u hlt'
          else ext ⟨m, hk'⟩ _ else _) = _
        simp only [hmk, hum, ↓reduceDIte]
        exact ih hkm'
      · change (if hk' : m < (activeGadgets B').length then _ else _) = _
        simp only [hmk, ↓reduceDIte]
        exact ih hkm'

private def rawAssign {σ σ' : FinSignature} {V : Type*} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (h : Fin B'.numVerts → V)
    (ext : ∀ idx : Fin (activeGadgets B').length,
      Fin (F.formulas (activeGadgets B')[idx].1).numExist → V)
    (u : Fin (rawN F B')) : V :=
  assignUpTo F B' h ext (activeGadgets B').length u.val u.isLt

private theorem rawAssign_comp_gadgetVar {σ σ' : FinSignature} {V : Type*} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (h : Fin B'.numVerts → V)
    (ext : ∀ idx : Fin (activeGadgets B').length,
      Fin (F.formulas (activeGadgets B')[idx].1).numExist → V)
    (idx : Fin (activeGadgets B').length) :
    rawAssign F B' h ext ∘ gadgetVar F B' idx =
      Fin.append (h ∘ (activeGadgets B')[idx].2) (ext idx) := by
  ext v
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) v
  · dsimp only [Function.comp_apply]
    rw [Fin.append_left]
    have hg := gadgetVar_castAdd F B' idx i
    simp only [Fin.getElem_fin] at hg ⊢
    rw [hg]
    have hv : ((activeGadgets B')[idx.val].2 i).val < gadgetOffset F B' 0 := by simp
    exact assignUpTo_eq_of_le F B' h ext (Nat.zero_le _) hv
  · dsimp only [Function.comp_apply]
    rw [Fin.append_right]
    set u := gadgetVar F B' idx (Fin.natAdd (σ'.arity (activeGadgets B')[idx.val].1) k)
    have hu : u.val < gadgetOffset F B' (idx.val + 1) := by
      rw [gadgetVar_natAdd, gadgetOffset_succ_of_lt F B' idx.isLt]
      exact Nat.add_lt_add_left k.isLt _
    have hnot : ¬ u.val < gadgetOffset F B' idx.val := by rw [gadgetVar_natAdd]; omega
    change assignUpTo F B' h ext (activeGadgets B').length u.val _ = ext idx k
    rw [assignUpTo_eq_of_le F B' h ext idx.isLt hu]
    change (if hk' : idx.val < (activeGadgets B').length then
      if hlt' : u.val < gadgetOffset F B' idx.val then _ else ext ⟨idx.val, hk'⟩ _ else _) = _
    simp only [idx.isLt, hnot, ↓reduceDIte]
    congr 1; ext; dsimp only; rw [gadgetVar_natAdd, Nat.add_sub_cancel_left]

/-- Equality constraints collected across all active gadgets of `B'`. -/
@[expose] def rawEqPairs {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) :
    List (Fin (rawN F B') × Fin (rawN F B')) :=
  (List.finRange (activeGadgets B').length).flatMap fun idx ↦
    (F.formulas (activeGadgets B')[idx].1).eqs.map fun p ↦
      (gadgetVar F B' idx p.1, gadgetVar F B' idx p.2)

/-- Number of vertices in the contracted structure `ppContract F B'`. -/
@[expose] def ppNewN {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) : ℕ :=
  (compRoots (rawEqPairs F B')).length

/-- Quotient projection `Fin (rawN F B') → Fin (ppNewN F B')`. -/
@[expose] def ppToNew {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) :
    Fin (rawN F B') → Fin (ppNewN F B') :=
  compToNew (rawEqPairs F B')

theorem rawEqPairs_eq {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) :
    rawEqPairs F B' = (List.finRange (activeGadgets B').length).flatMap fun idx ↦
      (F.formulas (activeGadgets B')[idx].1).eqs.map fun p ↦
        (gadgetVar F B' idx p.1, gadgetVar F B' idx p.2) := rfl

theorem ppNewN_eq {σ σ' : FinSignature} (F : PPFamily σ σ') (B' : FinRelStruct σ' Bool) :
    ppNewN F B' = (compRoots (rawEqPairs F B')).length := rfl

/-- Boolean test checking whether `a : PPAtom σ totalVars` projects onto `(r, s)` along `q`. -/
@[expose] def atomMatchesTuple {σ : FinSignature} {totalVars newVerts : ℕ}
    (a : PPAtom σ totalVars) (q : Fin totalVars → Fin newVerts)
    (r : Fin σ.numRels) (s : Fin (σ.arity r) → Fin newVerts) : Bool :=
  if h : a.rel = r then
    (List.finRange (σ.arity r)).all fun i ↦
      decide (q (a.vars (Fin.cast (congrArg σ.arity h.symm) i)) = s i)
  else false

/-- Characterization of `atomMatchesTuple = true`. -/
theorem atomMatchesTuple_eq_true_iff {σ : FinSignature} {totalVars newVerts : ℕ}
    (a : PPAtom σ totalVars) (q : Fin totalVars → Fin newVerts)
    (r : Fin σ.numRels) (s : Fin (σ.arity r) → Fin newVerts) :
    atomMatchesTuple a q r s = true ↔
      ∃ h : a.rel = r, ∀ i : Fin (σ.arity r),
        q (a.vars (Fin.cast (congrArg σ.arity h.symm) i)) = s i := by
  dsimp [atomMatchesTuple]
  split_ifs with h <;> simp [h, List.all_eq_true]

/-- Deterministic gadget-contraction reduction sending a Boolean `σ'`-structure `B'` and a
PP-definition family `F : PPFamily σ σ'` to a Boolean `σ`-structure `ppContract F B'`. -/
@[expose] def ppContract {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) : FinRelStruct σ Bool where
  numVerts := ppNewN F B'
  struct :=
    { interp := fun r s ↦
        (List.finRange (activeGadgets B').length).any fun idx ↦
          (F.formulas (activeGadgets B')[idx].1).atoms.any fun a ↦
            atomMatchesTuple a (fun v ↦ ppToNew F B' (gadgetVar F B' idx v)) r s }

@[simp] theorem ppContract_numVerts {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) : (ppContract F B').numVerts = ppNewN F B' := rfl

theorem atomMatchesTuple_eq {σ : FinSignature} {totalVars newVerts : ℕ}
    (a : PPAtom σ totalVars) (q : Fin totalVars → Fin newVerts)
    (r : Fin σ.numRels) (s : Fin (σ.arity r) → Fin newVerts) :
    atomMatchesTuple a q r s = if h : a.rel = r then
      (List.finRange (σ.arity r)).all fun i ↦
        decide (q (a.vars (Fin.cast (congrArg σ.arity h.symm) i)) = s i)
      else false := rfl

theorem ppContract_interp {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (r : Fin σ.numRels) (s : Fin (σ.arity r) → Fin (ppNewN F B')) :
    (ppContract F B').struct.interp r s =
      (List.finRange (activeGadgets B').length).any fun idx ↦
        (F.formulas (activeGadgets B')[idx].1).atoms.any fun a ↦
          atomMatchesTuple a (fun v ↦ ppToNew F B' (gadgetVar F B' idx v)) r s := rfl

/-- Characterization of `true` tuples in `ppContract F B'`. -/
theorem ppContract_interp_iff {σ σ' : FinSignature} (F : PPFamily σ σ')
    (B' : FinRelStruct σ' Bool) (r : Fin σ.numRels) (s : Fin (σ.arity r) → Fin (ppNewN F B')) :
    (ppContract F B').struct.interp r s = true ↔
      ∃ (idx : Fin (activeGadgets B').length)
        (a : PPAtom σ (σ'.arity (activeGadgets B')[idx].1 +
          (F.formulas (activeGadgets B')[idx].1).numExist)),
        a ∈ (F.formulas (activeGadgets B')[idx].1).atoms ∧
          ∃ h : a.rel = r, ∀ i : Fin (σ.arity r),
            ppToNew F B' (gadgetVar F B' idx (a.vars (Fin.cast (congrArg σ.arity h.symm) i))) =
              s i := by
  dsimp [ppContract]
  simp only [List.any_eq_true, List.mem_finRange, true_and, atomMatchesTuple_eq_true_iff]

/-- **Primitive-positive gadget contraction theorem**: whenever `F` pp-defines `A'` from `A` on
`V`, a finite Boolean `σ'`-structure `B'` admits a homomorphism to `A'` if and only if
`ppContract F B'` admits a homomorphism to `A`. -/
theorem ppContract_hom_iff {σ σ' : FinSignature} {V : Type*}
    (A : RelStruct σ.arity Bool V) (A' : RelStruct σ'.arity Bool V)
    (F : PPFamily σ σ') (hdef : IsPPDefinition A A' F) (B' : FinRelStruct σ' Bool) :
    Nonempty (B'.struct.Hom A') ↔ Nonempty ((ppContract F B').struct.Hom A) := by
  classical
  constructor
  · -- Forward: extend `h : B' → A'` across existential witnesses and factor through `ppToNew`.
    rintro ⟨h⟩
    have hex : ∀ idx : Fin (activeGadgets B').length,
        (F.formulas (activeGadgets B')[idx].1).Eval A (h ∘ (activeGadgets B')[idx].2) :=
      fun idx ↦ (hdef _ _).mp (h.map_bool
        ((mem_activeGadgets_iff B' (activeGadgets B')[idx]).mp (List.getElem_mem idx.isLt)))
    let ext := fun idx : Fin (activeGadgets B').length ↦ (hex idx).choose
    let rawH : Fin (rawN F B') → V := rawAssign F B' h ext
    have hraw_eq : ∀ p ∈ rawEqPairs F B', rawH p.1 = rawH p.2 := fun p hp ↦ by
      rw [rawEqPairs, List.mem_flatMap] at hp
      rcases hp with ⟨idx, _, hp'⟩
      rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
      have hc := rawAssign_comp_gadgetVar F B' h ext idx
      exact (congrFun hc q.1).trans (((hex idx).choose_spec.1 q hq).trans (congrFun hc q.2).symm)
    refine ⟨⟨fun k ↦ rawH (compFromNew (rawEqPairs F B') k), fun r s ↦ ?_⟩⟩
    rw [Bool.le_iff_imp]
    intro hs
    obtain ⟨idx, a, ha, hrel, hvars⟩ := (ppContract_interp_iff F B' r s).mp hs
    subst hrel
    have htuple : ((fun k ↦ rawH (compFromNew (rawEqPairs F B') k)) ∘ s) =
        (Fin.append (h ∘ (activeGadgets B')[idx].2) (ext idx) ∘ a.vars) := funext fun i ↦ by
      change rawH (compFromNew (rawEqPairs F B') (s i)) =
        Fin.append (h ∘ (activeGadgets B')[idx].2) (ext idx) (a.vars i)
      have hsi : s i = ppToNew F B' (gadgetVar F B' idx (a.vars i)) := by
        simpa using (hvars i).symm
      rw [hsi, ppToNew, compToNew_factor _ rawH hraw_eq]
      exact congrFun (rawAssign_comp_gadgetVar F B' h ext idx) (a.vars i)
    exact htuple.symm ▸ (hex idx).choose_spec.2 a ha
  · -- Backward: restrict `h' : ppContract F B' → A` to original vertices and read off witnesses.
    rintro ⟨h'⟩
    let h : Fin B'.numVerts → V := fun v ↦ h' (ppToNew F B' (Fin.castLE (numVerts_le_rawN F B') v))
    refine ⟨⟨h, fun j t ↦ ?_⟩⟩
    rw [Bool.le_iff_imp]
    intro ht
    obtain ⟨idx_n, hidx_lt, hidx_eq⟩ :=
      List.getElem_of_mem ((mem_activeGadgets_iff B' ⟨j, t⟩).mpr ht)
    let idx : Fin (activeGadgets B').length := ⟨idx_n, hidx_lt⟩
    have hj : (activeGadgets B')[idx].1 = j := congrArg Sigma.fst hidx_eq
    have hteq_h : HEq (activeGadgets B')[idx].2 t := (Sigma.ext_iff.mp hidx_eq).2
    clear ht hidx_eq
    cases hj
    have hteq : (activeGadgets B')[idx].2 = t := eq_of_heq hteq_h
    rw [hdef _ (h ∘ t)]
    let ext : Fin (F.formulas (activeGadgets B')[idx].1).numExist → V := fun k ↦
      h' (ppToNew F B' (gadgetVar F B' idx (Fin.natAdd _ k)))
    have hgen : ∀ v, Fin.append (h ∘ t) ext v = h' (ppToNew F B' (gadgetVar F B' idx v)) :=
      Fin.addCases
        (fun i ↦ by
          have hg := gadgetVar_castAdd F B' idx i
          simp only [Fin.append_left, Function.comp_apply, h, Fin.getElem_fin] at hg hteq ⊢
          rw [hg, hteq])
        (fun k ↦ by simp only [Fin.append_right, ext])
    refine ⟨ext, fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · rw [hgen p.1, hgen p.2]
      have hmem : (gadgetVar F B' idx p.1, gadgetVar F B' idx p.2) ∈ rawEqPairs F B' :=
        List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
      exact congrArg h' (compToNew_eq_of_mem (rawEqPairs F B') hmem)
    · let s : Fin (σ.arity a.rel) → Fin (ppNewN F B') :=
        fun i ↦ ppToNew F B' (gadgetVar F B' idx (a.vars i))
      have hs : (ppContract F B').struct.interp a.rel s = true :=
        (ppContract_interp_iff F B' a.rel s).mpr ⟨idx, a, ha, rfl, fun _ ↦ rfl⟩
      have hcomp : Fin.append (h ∘ t) ext ∘ a.vars = h' ∘ s := funext fun i ↦ hgen (a.vars i)
      rw [hcomp]
      exact h'.map_bool hs

/-- Specialization of `ppContract_hom_iff` to `FinRelStruct`s `A` and `A'` of equal vertex count. -/
theorem ppContract_hom_iff_of_numVerts_eq {σ σ' : FinSignature}
    (A : FinRelStruct σ Bool) (A' : FinRelStruct σ' Bool) (hV : A.numVerts = A'.numVerts)
    (F : PPFamily σ σ')
    (hdef : IsPPDefinition A.struct ⟨fun j t ↦ A'.struct.interp j (Fin.cast hV ∘ t)⟩ F)
    (B' : FinRelStruct σ' Bool) :
    Nonempty (B'.struct.Hom A'.struct) ↔ Nonempty ((ppContract F B').struct.Hom A.struct) := by
  let A'cast : RelStruct σ'.arity Bool (Fin A.numVerts) :=
    ⟨fun j t ↦ A'.struct.interp j (Fin.cast hV ∘ t)⟩
  have hiso : A'cast.Iso A'.struct := ⟨finCongr hV, fun _ _ ↦ rfl⟩
  rw [← RelStruct.hom_iff_of_iso_right hiso]
  exact ppContract_hom_iff A.struct A'cast F hdef B'

-- Private non-vacuity check: 2-step directed path PP-definition and contraction.
private theorem pp_two_step_sanity :
    let A : FinRelStruct FinSignature.dirGraphSig Bool :=
      ⟨3, ⟨fun _ t ↦ decide ((t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 2))⟩⟩
    let F : PPFamily FinSignature.dirGraphSig FinSignature.dirGraphSig :=
      ⟨fun _ ↦ ⟨1, [], [⟨0, ![0, 2]⟩, ⟨0, ![2, 1]⟩]⟩⟩
    let B' : FinRelStruct FinSignature.dirGraphSig Bool :=
      ⟨2, ⟨fun _ t ↦ decide (t 0 = 0 ∧ t 1 = 1)⟩⟩
    (ppContract F B').numVerts = 3 ∧ Nonempty ((ppContract F B').struct.Hom A.struct) := by
  intro A F B'
  let A' : FinRelStruct FinSignature.dirGraphSig Bool :=
    ⟨3, ⟨fun _ t ↦ decide (t 0 = 0 ∧ t 1 = 2)⟩⟩
  have hdef : IsPPDefinition A.struct A'.struct F := fun j t ↦ by
    obtain rfl := Fin.eq_zero j
    simp only [F, PPFormula.eval_iff, List.not_mem_nil, false_implies, implies_true, true_and,
      List.mem_cons, forall_eq_or_imp, and_true]
    constructor
    · intro ht
      have ht' : t 0 = 0 ∧ t 1 = 2 := by simpa [A'] using ht
      refine ⟨fun _ ↦ 1, ?_, ?_⟩
      · have : Fin.append t (fun (_ : Fin 1) ↦ (1 : Fin 3)) ∘ ![0, 2] = ![t 0, 1] := by
          ext i; fin_cases i <;> rfl
        rw [this]; simp [A, ht'.1]
      · have : Fin.append t (fun (_ : Fin 1) ↦ (1 : Fin 3)) ∘ ![2, 1] = ![1, t 1] := by
          ext i; fin_cases i <;> rfl
        rw [this]; simp [A, ht'.2]
    · rintro ⟨ext, h1, h2⟩
      have ha : Fin.append t ext ∘ ![0, 2] = ![t 0, ext 0] := by ext i; fin_cases i <;> rfl
      have hb : Fin.append t ext ∘ ![2, 1] = ![ext 0, t 1] := by ext i; fin_cases i <;> rfl
      rw [ha] at h1; rw [hb] at h2
      have h1' : (t 0 = 0 ∧ ext 0 = 1) ∨ (t 0 = 1 ∧ ext 0 = 2) := by simpa [A] using h1
      have h2' : (ext 0 = 0 ∧ t 1 = 1) ∨ (ext 0 = 1 ∧ t 1 = 2) := by simpa [A] using h2
      have hgoal : t 0 = 0 ∧ t 1 = 2 := by
        rcases h1' with ⟨ha0, he1⟩ | ⟨_, he2⟩ <;> rcases h2' with ⟨he0, _⟩ | ⟨he1', hb2⟩
        · rw [he1] at he0; exact absurd he0 (by decide)
        · exact ⟨ha0, hb2⟩
        · rw [he2] at he0; exact absurd he0 (by decide)
        · rw [he2] at he1'; exact absurd he1' (by decide)
      simpa [A'] using hgoal
  have hhom : Nonempty (B'.struct.Hom A'.struct) :=
    ⟨⟨fun x ↦ if x = 0 then 0 else 2, fun r t ↦ by
      obtain rfl := Fin.eq_zero r; rw [Bool.le_iff_imp]
      simp only [B', A', decide_eq_true_eq, Function.comp_apply]
      rintro ⟨ht0, ht1⟩; simp [ht0, ht1]⟩⟩
  exact ⟨by dsimp [F, B']; decide, (ppContract_hom_iff A.struct A'.struct F hdef B').mp hhom⟩

end PPContract

end PaperLib
