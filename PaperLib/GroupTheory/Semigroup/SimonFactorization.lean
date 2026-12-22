/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

import PaperLib.GroupTheory.Semigroup.FiniteStructure

/-!
# Simon's Factorization Forest Theorem

Word evaluation, binary and unranked factorizations, and factorization height on
`FreeSemigroup S`, culminating in Simon's Factorization Forest Theorem
(`factorizationHeight_le_three_mul_card`): every nonempty word over a finite semigroup `S` has
factorization height at most `3 * Fintype.card S` under standard Lean axioms.

## Main definitions

* `FreeSemigroup.eval`: evaluation homomorphism `FreeSemigroup S →ₙ* S`.
* `FreeSemigroup.IsBinaryFactorization`: binary factorization predicate `u * v = w`.
* `FreeSemigroup.IsUnrankedFactorization`: idempotent unranked factorization predicate.
* `FreeSemigroup.factorizationHeight`: minimum factorization forest height on `FreeSemigroup S`.
* `FreeSemigroup.maxFactorHeight`: maximum factorization height across a list of words.

## Main results

* `FreeSemigroup.factorizationHeight_of`, `FreeSemigroup.one_le_factorizationHeight`,
  `FreeSemigroup.factorizationHeight_eq_one_iff`, `FreeSemigroup.factorizationHeight_of_mul_of`,
  `FreeSemigroup.factorizationHeight_mul_le`,
  `FreeSemigroup.factorizationHeight_eval_le_of_idempotent`,
  `FreeSemigroup.exists_factorization_witness`: basic API and attainment of minimal factorizations.
* `FreeSemigroup.factorizationHeight_le_three_mul_card`,
  `FreeSemigroup.factorizationHeight_le_three_mul_natCard`: Simon's `3 * |S|` height bound.
* `FreeSemigroup.factorizationHeight_bool_true_false`,
  `FreeSemigroup.factorizationHeight_bool_true_cubed`,
  `FreeSemigroup.factorizationHeight_bool_true_false_true`: exact heights over `InfSemigroup Bool`.

## References

* I. Simon, *Factorization forests of finite height*, Theoretical Computer Science **72**
  (1990), 65–94, `doi:10.1016/0304-3975(90)90047-l`.
* J. Rhodes and B. Steinberg, *The $q$-theory of Finite Semigroups*, Springer, 2009,
  `doi:10.1007/b104443`.
* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, `ISBN 0-19-851194-9`.
* Romain Bourneuf, Gwenaël Joret, Piotr Micek, Martin Milanič, Michał Pilipczuk, *Tree
  decompositions whose trees are subgraphs: An application of Simon's factorization*,
  arXiv:2602.24270 (2026) (source licensed under CC BY 4.0).

## Tags

semigroup, free semigroup, factorization forest, Green's relations, Simon's theorem
-/

public section

namespace FreeSemigroup

section BinaryFactorization
variable {α : Type*}

/-- A pair `(u, v)` is a binary factorization of `w` if `u * v = w`. -/
def IsBinaryFactorization (w u v : FreeSemigroup α) : Prop := u * v = w

lemma isBinaryFactorization_def (w u v : FreeSemigroup α) :
    IsBinaryFactorization w u v = (u * v = w) := by unfold IsBinaryFactorization; rfl

@[simp, grind =] lemma isBinaryFactorization_iff {w u v : FreeSemigroup α} :
    IsBinaryFactorization w u v ↔ u * v = w := Iff.rfl

private lemma one_le_length (w : FreeSemigroup α) : 1 ≤ w.length :=
  Nat.succ_le_succ (Nat.zero_le _)

private lemma eq_of_of_length_eq_one {w : FreeSemigroup α} (hw : w.length = 1) :
    w = FreeSemigroup.of w.head := by
  rcases w with ⟨_, _ | _⟩ <;> [rfl; simp [FreeSemigroup.length] at hw]

private lemma length_lt_of_mul_left (u v : FreeSemigroup α) : u.length < (u * v).length := by
  rw [FreeSemigroup.length_mul]
  have := one_le_length v
  omega

private lemma length_lt_of_mul_right (u v : FreeSemigroup α) : v.length < (u * v).length := by
  rw [FreeSemigroup.length_mul]
  have := one_le_length u
  omega

private lemma lift_id_cons (f₀ f₁ : FreeSemigroup α) (fs : List (FreeSemigroup α)) :
    FreeSemigroup.lift id ⟨f₀, f₁ :: fs⟩ = f₀ * FreeSemigroup.lift id ⟨f₁, fs⟩ := by
  change FreeSemigroup.lift id (FreeSemigroup.of f₀ * ⟨f₁, fs⟩) = _
  simp only [map_mul, FreeSemigroup.lift_of, id_eq]

private lemma length_lift_id (F : FreeSemigroup (FreeSemigroup α)) :
    (FreeSemigroup.lift id F).length = F.head.length + (F.tail.map FreeSemigroup.length).sum := by
  rcases F with ⟨f₀, fs⟩
  induction fs generalizing f₀ with
  | nil => simp [FreeSemigroup.lift_mk_eq_foldl]
  | cons f₁ _ ih =>
    rw [lift_id_cons, FreeSemigroup.length_mul, ih f₁]
    simp only [List.map_cons, List.sum_cons]

private lemma head_lift_id (F : FreeSemigroup (FreeSemigroup α)) :
    (FreeSemigroup.lift id F).head = F.head.head := by
  rcases F with ⟨f₀, _ | ⟨f₁, fs⟩⟩ <;> [rfl; rw [lift_id_cons, FreeSemigroup.head_mul]]

private lemma length_lt_of_mem_unranked {F : FreeSemigroup (FreeSemigroup α)}
    (hlen : 2 ≤ F.length) {u : FreeSemigroup α} (hu : u ∈ F.head :: F.tail) :
    u.length < (FreeSemigroup.lift id F).length := by
  rcases F with ⟨f₀, fs⟩
  rw [length_lift_id]
  rcases List.mem_cons.mp hu with rfl | hu
  · cases fs with
    | nil => simp [FreeSemigroup.length] at hlen
    | cons f₁ _ =>
      have := one_le_length f₁
      simp only [List.map_cons, List.sum_cons]
      omega
  · have := one_le_length f₀
    have hle : u.length ≤ (fs.map FreeSemigroup.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
    dsimp only
    omega

private lemma exists_binary_of_two_le_length {w : FreeSemigroup α} (hw : 2 ≤ w.length) :
    ∃ u v : FreeSemigroup α, u * v = w := by
  rcases w with ⟨a, _ | ⟨b, bs⟩⟩ <;>
    [simp [FreeSemigroup.length] at hw; exact ⟨FreeSemigroup.of a, ⟨b, bs⟩, rfl⟩]

private lemma map_ne_nil {β : Type*} (f : β → FreeSemigroup α) {l : List β} (hl : l ≠ []) :
    l.map f ≠ [] := fun h ↦ hl (List.map_eq_nil_iff.mp h)

private def ofNonemptyList : (ws : List (FreeSemigroup α)) → ws ≠ [] →
    FreeSemigroup (FreeSemigroup α) | w :: ws, _ => ⟨w, ws⟩

private def prodList (ws : List (FreeSemigroup α)) (hws : ws ≠ []) : FreeSemigroup α :=
  FreeSemigroup.lift id (ofNonemptyList ws hws)

private lemma prodList_singleton (w : FreeSemigroup α) :
    prodList [w] (List.cons_ne_nil w []) = w := rfl

private lemma prodList_congr {xs ys : List (FreeSemigroup α)} (h : xs = ys) (hx : xs ≠ [])
    (hy : ys ≠ []) : prodList xs hx = prodList ys hy := by subst h; rfl

private lemma foldl_mul_left_assoc (a b : FreeSemigroup α) (l : List (FreeSemigroup α)) :
    l.foldl (· * ·) (a * b) = a * l.foldl (· * ·) b := by
  induction l generalizing a b with
  | nil => rfl
  | cons c _ ih =>
    simp only [List.foldl_cons]
    rw [mul_assoc, ih a (b * c)]

private lemma prodList_append (L R : List (FreeSemigroup α)) (hL : L ≠ []) (hR : R ≠ []) :
    prodList (L ++ R) (List.append_ne_nil_of_left_ne_nil hL R) =
      prodList L hL * prodList R hR := by
  rcases L with _ | ⟨l₀, ls⟩; · exact absurd rfl hL
  rcases R with _ | ⟨r₀, rs⟩; · exact absurd rfl hR
  change (ls ++ r₀ :: rs).foldl (· * ·) l₀ = (ls.foldl (· * ·) l₀) * (rs.foldl (· * ·) r₀)
  rw [List.foldl_append, List.foldl_cons, foldl_mul_left_assoc]

private lemma prodList_cons (u : FreeSemigroup α) (us : List (FreeSemigroup α)) (hus : us ≠ []) :
    prodList (u :: us) (List.cons_ne_nil u us) = u * prodList us hus :=
  prodList_append [u] us (List.cons_ne_nil u []) hus

private def optAppend (w : FreeSemigroup α) : Option (FreeSemigroup α) → FreeSemigroup α
  | none => w | some r => w * r

private lemma optAppend_mul (u v : FreeSemigroup α) (rem : Option (FreeSemigroup α)) :
    optAppend (u * v) rem = u * optAppend v rem := by
  cases rem <;> [rfl; exact mul_assoc u v _]

end BinaryFactorization

section EvaluationAndHeight
variable {S : Type*} [Semigroup S]

/-- Evaluation homomorphism `[w]_S : FreeSemigroup S →ₙ* S` multiplying the letters of `w`. -/
def eval : FreeSemigroup S →ₙ* S := FreeSemigroup.lift id

lemma eval_def : (eval : FreeSemigroup S →ₙ* S) = FreeSemigroup.lift id := by unfold eval; rfl

lemma eval_apply (w : FreeSemigroup S) : eval w = FreeSemigroup.lift id w := by unfold eval; rfl

@[simp, grind =] lemma eval_of (s : S) : eval (FreeSemigroup.of s) = s := by
  unfold eval; exact FreeSemigroup.lift_of id s

@[simp, grind =] lemma eval_mul (u v : FreeSemigroup S) : eval (u * v) = eval u * eval v :=
  map_mul eval u v

/-- A word of words `F : FreeSemigroup (FreeSemigroup S)` is an unranked factorization of `w` if
`F` has length at least `2`, concatenates to `w`, and all factors evaluate to an idempotent. -/
def IsUnrankedFactorization (w : FreeSemigroup S) (F : FreeSemigroup (FreeSemigroup S)) : Prop :=
  2 ≤ F.length ∧ FreeSemigroup.lift id F = w ∧
    ∃ e : S, IsIdempotentElem e ∧ ∀ u ∈ F.head :: F.tail, eval u = e

lemma isUnrankedFactorization_def (w : FreeSemigroup S) (F : FreeSemigroup (FreeSemigroup S)) :
    IsUnrankedFactorization w F = (2 ≤ F.length ∧ FreeSemigroup.lift id F = w ∧
      ∃ e : S, IsIdempotentElem e ∧ ∀ u ∈ F.head :: F.tail, eval u = e) := by
  unfold IsUnrankedFactorization; rfl

@[simp, grind =] lemma isUnrankedFactorization_iff {w : FreeSemigroup S}
    {F : FreeSemigroup (FreeSemigroup S)} : IsUnrankedFactorization w F ↔
      2 ≤ F.length ∧ FreeSemigroup.lift id F = w ∧
        ∃ e : S, IsIdempotentElem e ∧ ∀ u ∈ F.head :: F.tail, eval u = e := Iff.rfl

/-- Minimum factorization forest height of `w : FreeSemigroup S`, recursive on `w.length`. -/
noncomputable def factorizationHeight (w : FreeSemigroup S) : ℕ :=
  if hw : w.length = 1 then 1 else 1 + sInf {m : ℕ |
    (∃ (u v : FreeSemigroup S) (_ : u * v = w),
      max u.factorizationHeight v.factorizationHeight = m) ∨
    (∃ (F : FreeSemigroup (FreeSemigroup S)) (_ : 2 ≤ F.length) (_ : FreeSemigroup.lift id F = w),
      (∃ e : S, IsIdempotentElem e ∧ ∀ u ∈ F.head :: F.tail, eval u = e) ∧
      (F.head :: F.tail).attach.foldr (fun u acc ↦ max u.val.factorizationHeight acc) 0 = m)}
termination_by w.length
decreasing_by
  · exact ‹u * v = w› ▸ length_lt_of_mul_left u v
  · exact ‹u * v = w› ▸ length_lt_of_mul_right u v
  · exact ‹FreeSemigroup.lift id F = w› ▸ length_lt_of_mem_unranked ‹2 ≤ F.length› u.property

/-- Maximum factorization height across a list of words `ws : List (FreeSemigroup S)`. -/
noncomputable def maxFactorHeight (ws : List (FreeSemigroup S)) : ℕ :=
  ws.foldr (fun u acc ↦ max u.factorizationHeight acc) 0

lemma maxFactorHeight_def (ws : List (FreeSemigroup S)) :
    maxFactorHeight ws = ws.foldr (fun u acc ↦ max u.factorizationHeight acc) 0 := by
  unfold maxFactorHeight; rfl

@[simp, grind =] lemma maxFactorHeight_nil :
    maxFactorHeight ([] : List (FreeSemigroup S)) = 0 := by unfold maxFactorHeight; rfl

@[simp, grind =] lemma maxFactorHeight_cons (u : FreeSemigroup S) (ws : List (FreeSemigroup S)) :
    maxFactorHeight (u :: ws) = max u.factorizationHeight (maxFactorHeight ws) := by
  unfold maxFactorHeight; rfl

/-- Every member of `ws` has factorization height at most `maxFactorHeight ws`. -/
theorem le_maxFactorHeight_of_mem {u : FreeSemigroup S} {ws : List (FreeSemigroup S)}
    (hu : u ∈ ws) : u.factorizationHeight ≤ maxFactorHeight ws := by
  induction ws with
  | nil => cases hu
  | cons _ _ ih =>
    rw [maxFactorHeight_cons]
    rcases List.mem_cons.mp hu with rfl | hu' <;>
      [exact le_max_left _ _; exact (ih hu').trans (le_max_right _ _)]

/-- Upper-bound characterization of `FreeSemigroup.maxFactorHeight`. -/
theorem maxFactorHeight_le_iff {ws : List (FreeSemigroup S)} {B : ℕ} :
    maxFactorHeight ws ≤ B ↔ ∀ u ∈ ws, u.factorizationHeight ≤ B := by
  refine ⟨fun h u hu ↦ (le_maxFactorHeight_of_mem hu).trans h, fun h ↦ ?_⟩
  induction ws with
  | nil => simp
  | cons u _ ih =>
    exact (maxFactorHeight_cons u _).symm ▸
      max_le (h u List.mem_cons_self) (ih fun v hv ↦ h v (List.mem_cons_of_mem u hv))

private lemma foldr_attach_factorizationHeight (ws : List (FreeSemigroup S)) :
    ws.attach.foldr (fun u acc ↦ max u.val.factorizationHeight acc) 0 = maxFactorHeight ws := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.attach_cons, List.foldr_cons, List.foldr_map, maxFactorHeight_cons, ← ih]

/-- Definitional unfolding of `FreeSemigroup.factorizationHeight`. -/
lemma factorizationHeight_def (w : FreeSemigroup S) :
    factorizationHeight w = if w.length = 1 then 1 else 1 + sInf {m : ℕ |
      (∃ u v : FreeSemigroup S, IsBinaryFactorization w u v ∧
        max u.factorizationHeight v.factorizationHeight = m) ∨
      (∃ F : FreeSemigroup (FreeSemigroup S), IsUnrankedFactorization w F ∧
        maxFactorHeight (F.head :: F.tail) = m)} := by
  rw [factorizationHeight]; split_ifs; · rfl
  congr 2; ext m; simp only [isBinaryFactorization_iff, isUnrankedFactorization_iff,
    foldr_attach_factorizationHeight, exists_prop, and_assoc]

/-- Every generator word `of s` has factorization height `1`. -/
@[simp, grind =] theorem factorizationHeight_of (s : S) :
    factorizationHeight (FreeSemigroup.of s) = 1 := by rw [factorizationHeight_def]; simp

/-- Every nonempty word has factorization height at least `1`. -/
theorem one_le_factorizationHeight (w : FreeSemigroup S) : 1 ≤ w.factorizationHeight := by
  rw [factorizationHeight_def]; split_ifs <;> omega

/-- Binary factorization upper bound on `(u * v).factorizationHeight`. -/
theorem factorizationHeight_mul_le (u v : FreeSemigroup S) :
    (u * v).factorizationHeight ≤ max u.factorizationHeight v.factorizationHeight + 1 := by
  have hlen : (u * v).length ≠ 1 := by
    rw [FreeSemigroup.length_mul]
    have := one_le_length u
    have := one_le_length v
    omega
  rw [factorizationHeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlen, Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.sInf_le (Or.inl ⟨u, v, rfl, rfl⟩)) 1

/-- Unranked factorization upper bound on `w.factorizationHeight`. -/
theorem factorizationHeight_eval_le_of_idempotent {w : FreeSemigroup S}
    {F : FreeSemigroup (FreeSemigroup S)} (hF : IsUnrankedFactorization w F) :
    w.factorizationHeight ≤ maxFactorHeight (F.head :: F.tail) + 1 := by
  have hlen : w.length ≠ 1 := by
    obtain ⟨hFlen, rfl, _⟩ := isUnrankedFactorization_iff.mp hF
    rcases F with ⟨f₀, _ | ⟨f₁, _⟩⟩; · simp [FreeSemigroup.length] at hFlen
    rw [length_lift_id]
    have := one_le_length f₀
    have := one_le_length f₁
    simp only [List.map_cons, List.sum_cons]
    omega
  rw [factorizationHeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlen, Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.sInf_le (Or.inr ⟨F, hF, rfl⟩)) 1

/-- Every word `w` of length at least `2` admits a binary or unranked factorization witness. -/
theorem exists_factorization_witness {w : FreeSemigroup S} (hw : 2 ≤ w.length) :
    (∃ u v : FreeSemigroup S, IsBinaryFactorization w u v ∧
      w.factorizationHeight = max u.factorizationHeight v.factorizationHeight + 1) ∨
    (∃ F : FreeSemigroup (FreeSemigroup S), IsUnrankedFactorization w F ∧
      w.factorizationHeight = maxFactorHeight (F.head :: F.tail) + 1) := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_binary_of_two_le_length hw
  have hmem := Nat.sInf_mem (s := {m : ℕ |
      (∃ u v : FreeSemigroup S, IsBinaryFactorization w u v ∧
        max u.factorizationHeight v.factorizationHeight = m) ∨
      (∃ F : FreeSemigroup (FreeSemigroup S), IsUnrankedFactorization w F ∧
        maxFactorHeight (F.head :: F.tail) = m)})
    ⟨_, Or.inl ⟨u₀, v₀, isBinaryFactorization_iff.mpr huv₀, rfl⟩⟩
  rw [factorizationHeight_def, ite_eq_right_iff.mpr fun h ↦ by omega]
  rcases hmem with ⟨u, v, huv, _⟩ | ⟨F, hF, _⟩ <;>
    [exact Or.inl ⟨u, v, huv, by omega⟩; exact Or.inr ⟨F, hF, by omega⟩]

/-- A word has factorization height `1` if and only if its length is `1`. -/
theorem factorizationHeight_eq_one_iff {w : FreeSemigroup S} :
    w.factorizationHeight = 1 ↔ w.length = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_of_length_eq_one h ▸ factorizationHeight_of _⟩
  by_contra hne
  have := one_le_length w
  rcases exists_factorization_witness (w := w) (by omega) with ⟨u, _, _, _⟩ | ⟨F, _, _⟩
  · have := one_le_factorizationHeight u; omega
  · have := (one_le_factorizationHeight F.head).trans
      (le_maxFactorHeight_of_mem (ws := F.head :: F.tail) List.mem_cons_self)
    omega

/-- Every two-letter word `of a * of b` has factorization height `2`. -/
@[simp, grind =] theorem factorizationHeight_of_mul_of (a b : S) :
    (FreeSemigroup.of a * FreeSemigroup.of b).factorizationHeight = 2 := by
  refine le_antisymm (by simpa using factorizationHeight_mul_le (.of a) (.of b)) ?_
  have := one_le_factorizationHeight (FreeSemigroup.of a * FreeSemigroup.of b)
  have hne : (FreeSemigroup.of a * FreeSemigroup.of b).factorizationHeight ≠ 1 := by
    simp [factorizationHeight_eq_one_iff, FreeSemigroup.length_mul]
  omega

private lemma factorizationHeight_prodList_le_of_idempotent {ws : List (FreeSemigroup S)}
    (hws : ws ≠ []) (hlen : 2 ≤ ws.length) {e : S} (he : IsIdempotentElem e)
    (heval : ∀ u ∈ ws, eval u = e) :
    (prodList ws hws).factorizationHeight ≤ maxFactorHeight ws + 1 := by
  rcases ws with _ | ⟨w₀, ws'⟩; · exact absurd rfl hws
  exact factorizationHeight_eval_le_of_idempotent (F := ⟨w₀, ws'⟩)
    (isUnrankedFactorization_iff.mpr ⟨hlen, rfl, e, he, heval⟩)

private lemma factorizationHeight_prodList_blocks_le
    {Bs : List { B : List (FreeSemigroup S) // B ≠ [] }} (hBs : Bs ≠ []) {e : S}
    (he : IsIdempotentElem e) (heval : ∀ B ∈ Bs, eval (prodList B.val B.property) = e)
    {K : ℕ} (hht : ∀ B ∈ Bs, (prodList B.val B.property).factorizationHeight ≤ K) :
    (prodList (Bs.map fun B ↦ prodList B.val B.property) (map_ne_nil _ hBs)).factorizationHeight ≤
      K + 1 := by
  rcases Bs with _ | ⟨B₁, _ | ⟨_, _⟩⟩
  · exact absurd rfl hBs
  · simp only [List.map_cons, List.map_nil, prodList_singleton]
    exact (hht B₁ List.mem_cons_self).trans (Nat.le_succ K)
  · refine (factorizationHeight_prodList_le_of_idempotent _ (by simp) he ?_).trans ?_
    · intro w₀ hw₀
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw₀
      exact heval B hB
    · refine Nat.add_le_add_right (maxFactorHeight_le_iff.mpr fun w₀ hw₀ ↦ ?_) 1
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hw₀
      exact hht B hB

end EvaluationAndHeight

section GreenHelpers
open Semigroup
variable {S : Type*} [Semigroup S]

private lemma greenR_of_greenJ_of_greenRLE [Finite S] {a b : S} (hJ : GreenJ a b)
    (hR : GreenRLE a b) : GreenR a b := by
  obtain ⟨u, hu⟩ := greenRLE_iff.mp hR
  have hSt := isStable_iff.mp (isStable_of_finite (S := S))
  cases u using WithOne.cases_on with
  | one =>
    rw [mul_one, WithOne.coe_inj] at hu
    exact hu ▸ GreenR.refl b
  | coe s =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    subst hu
    exact (@hSt b s).1 hJ

private lemma greenL_of_greenJ_of_greenLLE [Finite S] {a b : S} (hJ : GreenJ a b)
    (hL : GreenLLE a b) : GreenL a b := by
  obtain ⟨u, hu⟩ := greenLLE_iff.mp hL
  have hSt := isStable_iff.mp (isStable_of_finite (S := S))
  cases u using WithOne.cases_on with
  | one =>
    rw [one_mul, WithOne.coe_inj] at hu
    exact hu ▸ GreenL.refl b
  | coe s =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    subst hu
    exact (@hSt b s).2 hJ

private lemma isIdempotentElem_of_greenJ_mul_eq_left [Finite S] {x y : S}
    (hJ : GreenJ x y) (hxy : x * y = x) : IsIdempotentElem y := by
  have hLx : GreenLLE x y := greenLLE_iff.mpr ⟨x, by rw [← WithOne.coe_mul, hxy]⟩
  obtain ⟨u, hu⟩ := greenLLE_iff.mp (greenL_iff.mp (greenL_of_greenJ_of_greenLLE hJ hLx)).2
  apply WithOne.coe_injective
  calc ((y * y : S) : WithOne S) = u * ((x : WithOne S) * (y : WithOne S)) := by
         rw [WithOne.coe_mul, ← hu, mul_assoc]
    _ = (y : WithOne S) := by rw [← WithOne.coe_mul, hxy, hu]

private noncomputable def jUpperFinset [Fintype S] (s₀ : S) : Finset S := by
  classical exact Finset.univ.filter (fun s ↦ GreenJLE s₀ s)

private noncomputable def jClassFinset [Fintype S] (s₀ : S) : Finset S := by
  classical exact Finset.univ.filter (fun s ↦ GreenJ s s₀)

private noncomputable def rClassFinset [Fintype S] (a : S) : Finset S := by
  classical exact Finset.univ.filter (fun s ↦ GreenR s a)

private noncomputable def rClassesInJFinset [Fintype S] (s₀ : S) : Finset (Finset S) := by
  classical exact (jClassFinset s₀).image rClassFinset

private lemma mem_jUpperFinset [Fintype S] {s₀ s : S} :
    s ∈ jUpperFinset s₀ ↔ GreenJLE s₀ s := by classical simp [jUpperFinset]

private lemma mem_jClassFinset [Fintype S] {s₀ s : S} :
    s ∈ jClassFinset s₀ ↔ GreenJ s s₀ := by classical simp [jClassFinset]

private lemma mem_rClassFinset [Fintype S] {a s : S} :
    s ∈ rClassFinset a ↔ GreenR s a := by classical simp [rClassFinset]

private lemma jClassFinset_subset_jUpperFinset [Fintype S] (s₀ : S) :
    jClassFinset s₀ ⊆ jUpperFinset s₀ := fun _ hs ↦
  mem_jUpperFinset.mpr (greenJ_iff.mp (mem_jClassFinset.mp hs)).2

private lemma one_le_card_jClassFinset [Fintype S] (s₀ : S) : 1 ≤ (jClassFinset s₀).card :=
  Finset.card_pos.mpr ⟨s₀, mem_jClassFinset.mpr (GreenJ.refl s₀)⟩

private lemma one_le_card_jUpperFinset [Fintype S] (s₀ : S) : 1 ≤ (jUpperFinset s₀).card :=
  Finset.card_pos.mpr ⟨s₀, mem_jUpperFinset.mpr (GreenJLE.refl s₀)⟩

private lemma card_jUpperFinset_le_sub [Fintype S] {s₀ s : S} (hle : GreenJLE s₀ s)
    (hnotJ : s ∉ jClassFinset s₀) :
    (jUpperFinset s).card ≤ (jUpperFinset s₀).card - (jClassFinset s₀).card := by
  classical
  have hsub : jUpperFinset s ⊆ jUpperFinset s₀ \ jClassFinset s₀ := fun t ht ↦
    Finset.mem_sdiff.mpr ⟨mem_jUpperFinset.mpr (hle.trans (mem_jUpperFinset.mp ht)), fun htJ ↦
      hnotJ (mem_jClassFinset.mpr (greenJ_iff.mpr
        ⟨(mem_jUpperFinset.mp ht).trans (greenJ_iff.mp (mem_jClassFinset.mp htJ)).1, hle⟩))⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (jClassFinset_subset_jUpperFinset s₀)]

private lemma rClassFinset_eq_iff [Fintype S] {a b : S} :
    rClassFinset a = rClassFinset b ↔ GreenR a b :=
  ⟨fun h ↦ mem_rClassFinset.mp (h ▸ mem_rClassFinset.mpr (GreenR.refl a)), fun h ↦ by
    ext z
    simp only [mem_rClassFinset]
    exact ⟨fun hz ↦ hz.trans h, fun hz ↦ hz.trans h.symm⟩⟩

private lemma injOn_mul_left_rClassFinset [Fintype S] {s₀ r p : S} (hr : GreenJ r s₀)
    (hpr : GreenJ (p * r) s₀) : Set.InjOn (fun z ↦ p * z) (rClassFinset r : Set S) := by
  obtain ⟨_, hLr⟩ := greenL_iff.mp
    (greenL_of_greenJ_of_greenLLE (hpr.trans hr.symm) (greenLLE_mul_left p r))
  obtain ⟨q, hq⟩ := greenLLE_iff.mp hLr
  intro z₁ hz₁ z₂ hz₂ heq
  exact congrArg Subtype.val ((greenRClassEquiv (WithOne.coe_mul p r).symm hq).injective
    (a₁ := ⟨z₁, mem_rClassFinset.mp hz₁⟩) (a₂ := ⟨z₂, mem_rClassFinset.mp hz₂⟩) (Subtype.ext heq))

private lemma card_rClassFinset_eq_of_greenJ [Fintype S] {r₁ r₂ : S} (hJ : GreenJ r₁ r₂) :
    (rClassFinset r₁).card = (rClassFinset r₂).card := by
  classical
  obtain ⟨c, hLc, hRc⟩ := greenD_iff.mp (isStable_of_finite.greenD_iff_greenJ.mpr hJ)
  obtain ⟨p, hp⟩ := greenLLE_iff.mp (greenL_iff.mp hLc).1
  obtain ⟨q, hq⟩ := greenLLE_iff.mp (greenL_iff.mp hLc).2
  have hcard : ∀ a : S, (rClassFinset a).card = Fintype.card (greenRClass a) := fun a ↦
    (Fintype.card_coe _).symm.trans (Fintype.card_congr
      (Equiv.subtypeEquivRight fun _ ↦ mem_rClassFinset.trans mem_greenRClass_iff.symm))
  rw [hcard r₁, Fintype.card_congr (greenRClassEquiv hq hp), ← hcard c,
    rClassFinset_eq_iff.mpr hRc]

private lemma card_product_rClassesInJFinset [Fintype S] {s₀ r₁ : S} (hr₁ : GreenJ r₁ s₀) :
    (rClassFinset r₁ ×ˢ rClassesInJFinset s₀).card = (jClassFinset s₀).card := by
  classical
  have hbi : (rClassesInJFinset s₀).biUnion id = jClassFinset s₀ := by
    ext z
    simp only [rClassesInJFinset, Finset.mem_biUnion, Finset.mem_image, id_eq, mem_jClassFinset]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hzr⟩ ↦ (mem_rClassFinset.mp hzr).greenD.greenJ.trans hr,
      fun hz ↦ ⟨rClassFinset z, ⟨z, hz, rfl⟩, mem_rClassFinset.mpr (GreenR.refl z)⟩⟩
  have hdisj : Set.PairwiseDisjoint (rClassesInJFinset s₀ : Set (Finset S)) id := by
    intro R₁ hR₁ R₂ hR₂ hne
    simp only [rClassesInJFinset, Finset.coe_image, Set.mem_image] at *
    rcases hR₁ with ⟨a₁, _, rfl⟩
    rcases hR₂ with ⟨a₂, _, rfl⟩
    exact Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (rClassFinset_eq_iff.mpr
      ((mem_rClassFinset.mp hz₁).symm.trans (mem_rClassFinset.mp hz₂)))
  have hconst : ∀ R₀ ∈ rClassesInJFinset s₀, (id R₀).card = (rClassFinset r₁).card := by
    intro R₀ hR₀
    simp only [rClassesInJFinset, Finset.mem_image, mem_jClassFinset] at hR₀
    rcases hR₀ with ⟨r, hr, rfl⟩
    exact card_rClassFinset_eq_of_greenJ (hr.trans hr₁.symm)
  rw [Finset.card_product, ← hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hconst,
    Finset.sum_const, smul_eq_mul, mul_comm]

end GreenHelpers

section PrefixDecomposition
open Semigroup
variable {S : Type*} [Semigroup S] [Fintype S]

private lemma exists_minimal_factor_in_jClass (s₀ : S) (y : FreeSemigroup S) :
    ∀ x : FreeSemigroup S, eval x ∉ jClassFinset s₀ → eval (x * y) ∈ jClassFinset s₀ →
      ∃ (p : FreeSemigroup S) (b : S) (r : Option (FreeSemigroup S)),
        x * y = optAppend (p * FreeSemigroup.of b) r ∧
        eval p ∉ jClassFinset s₀ ∧ eval (p * FreeSemigroup.of b) ∈ jClassFinset s₀ := by
  induction y using FreeSemigroup.recOnMul with
  | ih1 b => exact fun x hx hxy ↦ ⟨x, b, none, rfl, hx, hxy⟩
  | ih2 b y' _ ih =>
    intro x hx hxy
    by_cases hxb : eval (x * FreeSemigroup.of b) ∈ jClassFinset s₀
    · exact ⟨x, b, some y', (mul_assoc _ _ _).symm, hx, hxb⟩
    · obtain ⟨p, b', r, heq, hp, hpb⟩ := ih (x * FreeSemigroup.of b) hxb (by rwa [mul_assoc])
      exact ⟨p, b', r, (mul_assoc _ _ _).symm.trans heq, hp, hpb⟩

private lemma exists_prefix_decomp_aux (s₀ : S) :
    ∀ (n : ℕ) (w : FreeSemigroup S), w.length ≤ n → eval w ∈ jClassFinset s₀ →
      ∃ (us : List (FreeSemigroup S)) (hus : us ≠ []) (rem : Option (FreeSemigroup S)),
        w = optAppend (prodList us hus) rem ∧ (∀ u ∈ us, eval u ∈ jClassFinset s₀) ∧
        (∀ u ∈ us, u.length = 1 ∨ ∃ p b, u = p * FreeSemigroup.of b ∧ eval p ∉ jClassFinset s₀) ∧
        (∀ r₀, rem = some r₀ → eval r₀ ∉ jClassFinset s₀) := by
  intro n
  induction n with
  | zero => intro w hlen _; have := one_le_length w; omega
  | succ n ih =>
    intro w hlen hw
    have hex_first : ∃ (u : FreeSemigroup S) (rem : Option (FreeSemigroup S)),
        w = optAppend u rem ∧ eval u ∈ jClassFinset s₀ ∧
        (u.length = 1 ∨ ∃ p b, u = p * FreeSemigroup.of b ∧ eval p ∉ jClassFinset s₀) := by
      rcases w with ⟨a, _ | ⟨b, bs⟩⟩
      · exact ⟨FreeSemigroup.of a, none, rfl, hw, Or.inl rfl⟩
      · by_cases ha : eval (FreeSemigroup.of a) ∈ jClassFinset s₀
        · exact ⟨FreeSemigroup.of a, some ⟨b, bs⟩, rfl, ha, Or.inl rfl⟩
        · have heq_mul : (⟨a, b :: bs⟩ : FreeSemigroup S) = FreeSemigroup.of a * ⟨b, bs⟩ := rfl
          rw [heq_mul] at hw ⊢
          obtain ⟨p, b', r, heq, hp, hpb⟩ :=
            exists_minimal_factor_in_jClass s₀ ⟨b, bs⟩ (FreeSemigroup.of a) ha hw
          exact ⟨p * FreeSemigroup.of b', r, heq, hpb, Or.inr ⟨p, b', rfl, hp⟩⟩
    obtain ⟨u, rem, hdecomp, huJ, hu_min⟩ := hex_first
    by_cases hrem_J : ∃ w₁, rem = some w₁ ∧ eval w₁ ∈ jClassFinset s₀
    · obtain ⟨w₁, rfl, hw₁J⟩ := hrem_J
      have hw₁_len : w₁.length ≤ n := by
        have h1 : w.length = u.length + w₁.length := hdecomp ▸ FreeSemigroup.length_mul u w₁
        have := one_le_length u
        omega
      obtain ⟨us₁, hus₁, rem', hdecomp₁, hus₁J, hus₁_min, hrem'⟩ := ih w₁ hw₁_len hw₁J
      refine ⟨u :: us₁, List.cons_ne_nil u us₁, rem', ?_, ?_, ?_, hrem'⟩
      · rw [prodList_cons u us₁ hus₁, optAppend_mul, ← hdecomp₁]; exact hdecomp
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv <;> [exact huJ; exact hus₁J v hv]
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv <;> [exact hu_min; exact hus₁_min v hv]
    · exact ⟨[u], List.cons_ne_nil u [], rem, hdecomp,
        fun _ hv ↦ List.mem_singleton.mp hv ▸ huJ,
        fun _ hv ↦ List.mem_singleton.mp hv ▸ hu_min, fun r₀ hr₀ hv ↦ hrem_J ⟨r₀, hr₀, hv⟩⟩

end PrefixDecomposition

section PairSplitting
open Semigroup

private lemma foldl_eval_mul_assoc {S : Type*} [Semigroup S] (a b : S)
    (us : List (FreeSemigroup S)) :
    a * us.foldl (fun x u ↦ x * eval u) b = us.foldl (fun x u ↦ x * eval u) (a * b) := by
  induction us generalizing a b with
  | nil => rfl
  | cons u _ ih =>
    simp only [List.foldl_cons]
    rw [ih a (b * eval u), mul_assoc]

private lemma eval_prodList_eq_foldl {S : Type*} [Semigroup S] (u₀ : FreeSemigroup S)
    (us : List (FreeSemigroup S)) : eval (prodList (u₀ :: us) (List.cons_ne_nil u₀ us)) =
      us.foldl (fun a u ↦ a * eval u) (eval u₀) := by
  induction us generalizing u₀ with
  | nil => rfl
  | cons u₁ us ih =>
    rw [prodList_cons u₀ (u₁ :: us) (List.cons_ne_nil u₁ us), eval_mul, ih u₁,
      List.foldl_cons, foldl_eval_mul_assoc]

private lemma map_fst_mul_eq_self {S : Type*} [Semigroup S] (e : S) (l : List (S × Finset S))
    (hl : ∀ x ∈ l, e * x.1 = x.1) : l.map (fun x ↦ (e * x.1, x.2)) = l := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp [hl x List.mem_cons_self, ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]

private lemma getLast_map_eq {α β : Type*} (f : α → β) (l : List α) (hl : l ≠ [])
    (hfl : l.map f ≠ []) : (l.map f).getLast hfl = f (l.getLast hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons _ as ih => cases as <;> [rfl; exact ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

section FinitePairs
variable {S : Type*} [Semigroup S] [Fintype S]

private noncomputable def cutPairsAux (acc : S) : List (FreeSemigroup S) → List (S × Finset S)
  | [] => [] | u :: us => (acc, rClassFinset (eval u)) :: cutPairsAux (acc * eval u) us

private noncomputable def cutPairs : List (FreeSemigroup S) → List (S × Finset S)
  | [] => [] | u :: us => cutPairsAux (eval u) us

private noncomputable def pairFinset (us : List (FreeSemigroup S)) : Finset (S × Finset S) := by
  classical exact (cutPairs us).toFinset

private lemma mem_pairFinset {us : List (FreeSemigroup S)} {x : S × Finset S} :
    x ∈ pairFinset us ↔ x ∈ cutPairs us := by classical simp [pairFinset]

private lemma eq_singleton_of_cutPairs_eq_nil {us : List (FreeSemigroup S)} (hus : us ≠ [])
    (hcp : cutPairs us = []) : ∃ u₀, us = [u₀] := by
  rcases us with _ | ⟨u₀, _ | _⟩ <;> [exact absurd rfl hus; exact ⟨u₀, rfl⟩; cases hcp]

private lemma cutPairsAux_append (acc : S) (ls : List (FreeSemigroup S)) (r₀ : FreeSemigroup S)
    (rs : List (FreeSemigroup S)) : cutPairsAux acc (ls ++ r₀ :: rs) = cutPairsAux acc ls ++
      (ls.foldl (fun a u ↦ a * eval u) acc, rClassFinset (eval r₀)) ::
      cutPairsAux (ls.foldl (fun a u ↦ a * eval u) acc * eval r₀) rs := by
  induction ls generalizing acc <;> [rfl; simp [cutPairsAux, *]]

private lemma cutPairsAux_map_mul (p acc : S) (rs : List (FreeSemigroup S)) :
    cutPairsAux (p * acc) rs = (cutPairsAux acc rs).map (fun x ↦ (p * x.1, x.2)) := by
  induction rs generalizing acc <;> [rfl; simp only [cutPairsAux, List.map_cons, mul_assoc, *]]

private lemma greenJ_prodList_of_mem {s₀ : S} {us : List (FreeSemigroup S)} (hus : us ≠ [])
    (huJ : ∀ u ∈ us, eval u ∈ jClassFinset s₀) : GreenJLE (eval (prodList us hus)) s₀ := by
  rcases us with _ | ⟨u₀, us⟩; · exact absurd rfl hus
  have hu₀ := (greenJ_iff.mp (mem_jClassFinset.mp (huJ u₀ List.mem_cons_self))).1
  rw [eval_prodList_eq_foldl]
  suffices ∀ (acc : S) (vs : List (FreeSemigroup S)), GreenJLE acc s₀ →
      GreenJLE (vs.foldl (fun a u ↦ a * eval u) acc) s₀ from this (eval u₀) us hu₀
  intro acc vs hacc
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v _ ih => exact ih (acc * eval v) ((greenJLE_mul_right acc (eval v)).trans hacc)

private lemma greenJ_prefix_of_prodList_in_jClass {s₀ : S} {L R : List (FreeSemigroup S)}
    (hL : L ≠ []) (hR : R ≠ []) (hLR_mem : ∀ u ∈ L ++ R, eval u ∈ jClassFinset s₀)
    (hprod : eval (prodList (L ++ R)
      (List.append_ne_nil_of_left_ne_nil hL R)) ∈ jClassFinset s₀) :
    eval (prodList L hL) ∈ jClassFinset s₀ ∧ eval (prodList R hR) ∈ jClassFinset s₀ := by
  have hprodJ := greenJ_iff.mp (mem_jClassFinset.mp hprod)
  have heq := (congrArg eval (prodList_append L R hL hR)).trans (eval_mul _ _)
  exact ⟨mem_jClassFinset.mpr (greenJ_iff.mpr
      ⟨greenJ_prodList_of_mem hL fun u hu ↦ hLR_mem u (List.mem_append_left R hu),
       hprodJ.2.trans (heq ▸ greenJLE_mul_right _ _)⟩),
    mem_jClassFinset.mpr (greenJ_iff.mpr
      ⟨greenJ_prodList_of_mem hR fun u hu ↦ hLR_mem u (List.mem_append_right L hu),
       hprodJ.2.trans (heq ▸ greenJLE_mul_left _ _)⟩)⟩

private lemma greenR_prodList_head {s₀ : S} {u₀ : FreeSemigroup S} {us : List (FreeSemigroup S)}
    (huJ : ∀ u ∈ u₀ :: us, eval u ∈ jClassFinset s₀)
    (hprod : eval (prodList (u₀ :: us) (List.cons_ne_nil u₀ us)) ∈ jClassFinset s₀) :
    GreenR (eval (prodList (u₀ :: us) (List.cons_ne_nil u₀ us))) (eval u₀) := by
  have hu₀ := mem_jClassFinset.mp (huJ u₀ List.mem_cons_self)
  have hRle : GreenRLE (eval (prodList (u₀ :: us) (List.cons_ne_nil u₀ us))) (eval u₀) := by
    cases us with
    | nil => exact GreenRLE.refl _
    | cons u₁ us' =>
      rw [prodList_cons u₀ (u₁ :: us') (List.cons_ne_nil u₁ us'), eval_mul]
      exact greenRLE_mul_right _ _
  exact greenR_of_greenJ_of_greenRLE ((mem_jClassFinset.mp hprod).trans hu₀.symm) hRle

private lemma exists_first_split_cutPairsAux {acc : S} {vs : List (FreeSemigroup S)}
    {π : S × Finset S} (hπ : π ∈ cutPairsAux acc vs) :
    ∃ (ls : List (FreeSemigroup S)) (r₀ : FreeSemigroup S) (rs : List (FreeSemigroup S)),
      vs = ls ++ r₀ :: rs ∧ π ∉ cutPairsAux acc ls ∧
      (ls.foldl (fun a u ↦ a * eval u) acc, rClassFinset (eval r₀)) = π := by
  classical
  induction vs generalizing acc with
  | nil => cases hπ
  | cons w ws ih =>
    by_cases hhead : (acc, rClassFinset (eval w)) = π
    · exact ⟨[], w, ws, rfl, List.not_mem_nil, hhead⟩
    · obtain ⟨ls, r₀, rs, rfl, hnot, hp⟩ :=
        ih ((List.mem_cons.mp hπ).resolve_left fun h ↦ hhead h.symm)
      refine ⟨w :: ls, r₀, rs, rfl, ?_, hp⟩
      simp only [cutPairsAux, List.mem_cons, not_or]
      exact ⟨fun h ↦ hhead h.symm, hnot⟩

private lemma mem_cutPairs_mem_rClass {s₀ : S} {u₀ : FreeSemigroup S}
    {us : List (FreeSemigroup S)} (huJ : ∀ u ∈ u₀ :: us, eval u ∈ jClassFinset s₀)
    (hprod : eval (prodList (u₀ :: us) (List.cons_ne_nil u₀ us)) ∈ jClassFinset s₀)
    {x : S × Finset S} (hx : x ∈ cutPairs (u₀ :: us)) :
    x.1 ∈ rClassFinset (eval u₀) ∧ x.2 ∈ rClassesInJFinset s₀ := by
  classical
  obtain ⟨ls, r₀, rs, rfl, _, rfl⟩ := exists_first_split_cutPairsAux hx
  have hLR_mem : ∀ u ∈ (u₀ :: ls) ++ (r₀ :: rs), eval u ∈ jClassFinset s₀ := huJ
  obtain ⟨hL_in, _⟩ := greenJ_prefix_of_prodList_in_jClass
    (List.cons_ne_nil u₀ ls) (List.cons_ne_nil r₀ rs) hLR_mem hprod
  rw [← eval_prodList_eq_foldl u₀ ls]
  exact ⟨mem_rClassFinset.mpr (greenR_prodList_head
      (fun u hu ↦ hLR_mem u (List.mem_append_left _ hu)) hL_in),
    Finset.mem_image.mpr ⟨eval r₀, hLR_mem r₀ (List.mem_append_right _ List.mem_cons_self), rfl⟩⟩

private lemma exists_first_split_at_pair {us : List (FreeSemigroup S)} (hus : us ≠ [])
    {π : S × Finset S} (hπ : π ∈ cutPairs us) :
    ∃ (L : List (FreeSemigroup S)) (hL : L ≠ []) (r₀ : FreeSemigroup S)
      (rs : List (FreeSemigroup S)), us = L ++ r₀ :: rs ∧ π ∉ cutPairs L ∧
      eval (prodList L hL) = π.1 ∧ rClassFinset (eval r₀) = π.2 ∧
      cutPairs us = cutPairs L ++ π :: (cutPairs (r₀ :: rs)).map (fun x ↦ (π.1 * x.1, x.2)) := by
  rcases us with _ | ⟨u₀, vs⟩; · exact absurd rfl hus
  obtain ⟨ls, r₀, rs, rfl, hnot, hp⟩ := exists_first_split_cutPairsAux hπ
  have hL : u₀ :: ls ≠ [] := List.cons_ne_nil u₀ ls
  have hp1 : eval (prodList (u₀ :: ls) hL) = π.1 :=
    (eval_prodList_eq_foldl u₀ ls).trans (congrArg Prod.fst hp)
  refine ⟨u₀ :: ls, hL, r₀, rs, rfl, hnot, hp1, congrArg Prod.snd hp, ?_⟩
  simp only [cutPairs]
  rw [cutPairsAux_append, hp, ← eval_prodList_eq_foldl u₀ ls, hp1, cutPairsAux_map_mul]

private lemma exists_idempotent_pair_blocks {s₀ : S} :
    ∀ (n : ℕ) (ws : List (FreeSemigroup S)) (hws : ws ≠ []), ws.length ≤ n →
      (∀ u ∈ ws, eval u ∈ jClassFinset s₀) → eval (prodList ws hws) ∈ jClassFinset s₀ →
      ∀ (e : S) (R₀ : Finset S), IsIdempotentElem e → e ∈ R₀ →
        rClassFinset (eval (ws.head hws)) = R₀ →
        ∃ (Bs : List { B : List (FreeSemigroup S) // B ≠ [] }) (R : List (FreeSemigroup S))
          (hR : R ≠ []), (∀ B ∈ Bs, (∀ u ∈ B.val, u ∈ ws) ∧ eval (prodList B.val B.property) = e ∧
            rClassFinset (eval (B.val.head B.property)) = R₀ ∧
                (∀ x ∈ cutPairs B.val, x ∈ cutPairs ws) ∧
            (e, R₀) ∉ pairFinset B.val) ∧ (∀ u ∈ R, u ∈ ws) ∧
          eval (prodList R hR) ∈ jClassFinset s₀ ∧
          rClassFinset (eval (R.head hR)) = R₀ ∧ (∀ x ∈ cutPairs R, x ∈ cutPairs ws) ∧
          (e, R₀) ∉ pairFinset R ∧ ((Bs = [] ∧ R = ws) ∨ ∃ hBs : Bs ≠ [], prodList ws hws =
            prodList (Bs.map fun B ↦ prodList B.val B.property) (map_ne_nil _ hBs) * prodList R hR ∧
            ∃ pref, cutPairs ws = pref ++ (e, R₀) :: cutPairs R) := by
  classical
  intro n
  induction n with
  | zero => intro ws hws hlen; rcases ws with _ | ⟨_, _⟩ <;> [exact absurd rfl hws; simp at hlen]
  | succ n ih =>
    intro ws hws hlen hwsJ hprod e R₀ he_idem he_mem hheadR₀
    by_cases hmem : (e, R₀) ∈ cutPairs ws
    · -- Step 1: Split `ws` at the first occurrence of `(e, R₀)` into block `B₀` and suffix `ws'`.
      obtain ⟨B₀, hB₀, r₀, rs, hcat, hnotB₀, hevB₀, hr₀, hcp⟩ :=
        exists_first_split_at_pair hws hmem
      dsimp only at hr₀ hevB₀ hcp
      let ws' := r₀ :: rs
      have hws' : ws' ≠ [] := List.cons_ne_nil r₀ rs
      have hB₀_head : rClassFinset (eval (B₀.head hB₀)) = R₀ := by
        rcases B₀ with _ | ⟨b₀, _⟩; · exact absurd rfl hB₀
        rcases ws with _ | ⟨w₀, _⟩; · exact absurd rfl hws
        injection hcat with hw₀ _
        subst hw₀
        simpa only [List.head_cons] using hheadR₀
      have hws'_mem : ∀ u ∈ ws', eval u ∈ jClassFinset s₀ := fun u hu ↦
        hwsJ u (hcat ▸ List.mem_append_right B₀ hu)
      have hws'_prod := (greenJ_prefix_of_prodList_in_jClass hB₀ hws' (hcat ▸ hwsJ)
        (prodList_congr hcat.symm _ hws ▸ hprod)).2
      -- Step 2: Left action by idempotent `e` fixes `R₀`, preserving `cutPairs ws'`.
      have hmap_id : (cutPairs ws').map (fun x ↦ (e * x.1, x.2)) = cutPairs ws' :=
        map_fst_mul_eq_self e (cutPairs ws') fun x hx ↦ by
          have hxR := (mem_cutPairs_mem_rClass hws'_mem hws'_prod hx).1
          have hRxe := (mem_rClassFinset.mp hxR).trans
            (mem_rClassFinset.mp (hr₀.symm ▸ he_mem)).symm
          exact he_idem.mul_eq_right_of_greenRLE (greenR_iff.mp hRxe).1
      rw [hmap_id] at hcp
      -- Step 3: Recurse on `ws'` and prepend `B₀` to the idempotent block decomposition.
      have hws'_len : ws'.length ≤ n := by
        have := hcat ▸ List.length_append (as := B₀) (bs := ws')
        have := List.length_pos_of_ne_nil hB₀
        omega
      obtain ⟨Bs', R, hR, hBs', hR_sub, hR_prod, hR_head, hR_cp, hR_not, hcomb⟩ :=
        ih ws' hws' hws'_len hws'_mem hws'_prod e R₀ he_idem he_mem hr₀
      let B₀_sub : { B : List (FreeSemigroup S) // B ≠ [] } := ⟨B₀, hB₀⟩
      refine ⟨B₀_sub :: Bs', R, hR, ?_, fun u hu ↦ hcat ▸ List.mem_append_right B₀ (hR_sub u hu),
        hR_prod, hR_head,
        fun x hx ↦ hcp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (hR_cp x hx)),
        hR_not, Or.inr ⟨List.cons_ne_nil B₀_sub Bs', ?_⟩⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact ⟨fun u hu ↦ hcat ▸ List.mem_append_left ws' hu, hevB₀, hB₀_head,
            fun x hx ↦ hcp ▸ List.mem_append_left _ hx, fun hx ↦ hnotB₀ (mem_pairFinset.mp hx)⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hBs' B hB'
          exact ⟨fun u hu ↦ hcat ▸ List.mem_append_right B₀ (h1 u hu), h2, h3,
            fun x hx ↦ hcp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (h4 x hx)), h5⟩
      · have hws_prod_eq : prodList ws hws = prodList B₀ hB₀ * prodList ws' hws' :=
          (prodList_congr hcat hws _).trans (prodList_append B₀ ws' hB₀ hws')
        rcases hcomb with ⟨rfl, rfl⟩ | ⟨hBs'_ne, hprod_ws', pref', hcp_ws'⟩
        · simpa only [List.map_cons, List.map_nil, prodList_singleton] using
            ⟨hws_prod_eq, cutPairs B₀, hcp⟩
        · refine ⟨?_, cutPairs B₀ ++ (e, R₀) :: pref', ?_⟩
          · simp only [List.map_cons]
            rw [prodList_cons _ _ (map_ne_nil _ hBs'_ne), mul_assoc, ← hprod_ws', hws_prod_eq]
          · rw [hcp, hcp_ws']
            simp [List.append_assoc]
    · exact ⟨[], ws, hws, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ h, hprod, hheadR₀,
        fun _ h ↦ h, fun h ↦ hmem (mem_pairFinset.mp h), Or.inl ⟨rfl, rfl⟩⟩

private lemma factorizationHeight_prodList_le_add_three_mul {s₀ : S} {H : ℕ} :
    ∀ (k : ℕ) (us : List (FreeSemigroup S)) (hus : us ≠ []),
      (pairFinset us).card ≤ k → (∀ u ∈ us, eval u ∈ jClassFinset s₀) →
      eval (prodList us hus) ∈ jClassFinset s₀ → (∀ u ∈ us, u.factorizationHeight ≤ H) →
      (prodList us hus).factorizationHeight ≤ H + 3 * k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro us hus hk huJ hprod huH
    by_cases hcp_nil : cutPairs us = []
    · -- Base case: no cut-pairs means `us` is a singleton.
      obtain ⟨u₀, rfl⟩ := eq_singleton_of_cutPairs_eq_nil hus hcp_nil
      rw [prodList_singleton]
      exact (huH u₀ List.mem_cons_self).trans (by omega)
    · -- Step 1: Split `us = L ++ R'` at the first occurrence of its last cut-pair `π`.
      have hk_pos : 1 ≤ k := by
        rcases hx : cutPairs us with _ | ⟨x, _⟩; · exact absurd hx hcp_nil
        exact (Finset.card_pos.mpr ⟨x, mem_pairFinset.mpr (hx ▸ List.mem_cons_self)⟩).trans_le hk
      let π : S × Finset S := (cutPairs us).getLast hcp_nil
      have hπ_mem : π ∈ cutPairs us := List.getLast_mem hcp_nil
      obtain ⟨L, hL, r₀, rs, hcat, hnotL, hevL, hr₀, hcp_us⟩ :=
        exists_first_split_at_pair hus hπ_mem
      let R' := r₀ :: rs
      have hR' : R' ≠ [] := List.cons_ne_nil r₀ rs
      have hcat_mem : ∀ u ∈ L ++ R', eval u ∈ jClassFinset s₀ := hcat ▸ huJ
      obtain ⟨hL_in, hR'_in⟩ := greenJ_prefix_of_prodList_in_jClass hL hR' hcat_mem
        (prodList_congr hcat.symm _ hus ▸ hprod)
      have hL_card : (pairFinset L).card ≤ k - 1 := by
        have hsub : pairFinset L ⊆ (pairFinset us).erase π := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hnotL (heq ▸ mem_pairFinset.mp hx),
            mem_pairFinset.mpr (hcp_us ▸ List.mem_append_left _ (mem_pairFinset.mp hx))⟩
        have := Finset.card_le_card hsub
        have := Finset.card_erase_of_mem (mem_pairFinset.mpr hπ_mem)
        omega
      have hL_ht : (prodList L hL).factorizationHeight ≤ H + 3 * (k - 1) :=
        ih (k - 1) (by omega) L hL hL_card (fun u hu ↦ hcat_mem u (List.mem_append_left R' hu))
          hL_in (fun u hu ↦ huH u (hcat ▸ List.mem_append_left R' hu))
      have hus_prod : prodList us hus = prodList L hL * prodList R' hR' :=
        (prodList_congr hcat hus _).trans (prodList_append L R' hL hR')
      let tail := (cutPairs R').map (fun x ↦ (π.1 * x.1, x.2))
      by_cases htail_nil : tail = []
      · -- Step 2a: If `R'` is a singleton, a single binary multiplication suffices.
        obtain ⟨_, hu_r⟩ := eq_singleton_of_cutPairs_eq_nil hR' (List.map_eq_nil_iff.mp htail_nil)
        injection hu_r with _ hrs
        subst hrs
        rw [hus_prod, prodList_singleton]
        have := huH r₀ (hcat ▸ List.mem_append_right L List.mem_cons_self)
        exact (factorizationHeight_mul_le _ _).trans (by omega)
      · -- Step 2b: Extract idempotent `e` from the last cut-pair of `R'` and prove left-mul inj.
        have hlast_tail : tail.getLast htail_nil = π := by
          have h1 : (cutPairs us).getLast hcp_nil =
              (cutPairs L ++ π :: tail).getLast (hcp_us ▸ hcp_nil) := by congr 1
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil π tail),
            List.getLast_cons htail_nil] at h1
          exact h1.symm
        have hcpR'_ne : cutPairs R' ≠ [] := fun h ↦ htail_nil (by simp [tail, h])
        let x_last := (cutPairs R').getLast hcpR'_ne
        have hx_last_mem : x_last ∈ cutPairs R' := List.getLast_mem hcpR'_ne
        have hx_last_map : (π.1 * x_last.1, x_last.2) = π :=
          (getLast_map_eq _ (cutPairs R') hcpR'_ne htail_nil).symm.trans hlast_tail
        let e := x_last.1
        have hpe : π.1 * e = π.1 := congrArg Prod.fst hx_last_map
        have hx_last_snd := congrArg Prod.snd hx_last_map
        have hx_last_eq : x_last = (e, π.2) := Prod.ext rfl hx_last_snd
        have hR'_mem : ∀ u ∈ R', eval u ∈ jClassFinset s₀ := fun u hu ↦
          hcat_mem u (List.mem_append_right L hu)
        have mem_R₀_of_cp : ∀ {x : S × Finset S}, x ∈ cutPairs R' → x.1 ∈ π.2 := fun hx ↦ by
          simpa only [hr₀] using (mem_cutPairs_mem_rClass hR'_mem hR'_in hx).1
        have he_mem_R₀ : e ∈ π.2 := mem_R₀_of_cp hx_last_mem
        have hp_J : GreenJ π.1 s₀ := mem_jClassFinset.mp (hevL ▸ hL_in)
        have hr₀_J : GreenJ (eval r₀) s₀ := mem_jClassFinset.mp (hR'_mem r₀ List.mem_cons_self)
        have he_J : GreenJ e s₀ :=
          (mem_rClassFinset.mp (hr₀ ▸ he_mem_R₀)).greenD.greenJ.trans hr₀_J
        have he_idem : IsIdempotentElem e :=
          isIdempotentElem_of_greenJ_mul_eq_left (hp_J.trans he_J.symm) hpe
        have hinj : Set.InjOn (fun z ↦ π.1 * z) (π.2 : Set S) := by
          rw [← hr₀]
          have hRmul := (mem_rClassFinset.mp (hr₀ ▸ he_mem_R₀)).symm.mul_left π.1
          rw [hpe] at hRmul
          exact injOn_mul_left_rClassFinset hr₀_J (hRmul.greenD.greenJ.trans hp_J)
        -- Step 3: Split `R'` at `(e, π.2)` into `e`-blocks `Bs` and singleton suffix `R`.
        obtain ⟨Bs, R, hR, hBs, hR_sub, _, _, _, hR_not, hcomb⟩ :=
          exists_idempotent_pair_blocks R'.length R' hR' le_rfl hR'_mem hR'_in
            e π.2 he_idem he_mem_R₀ hr₀
        rcases hcomb with ⟨_, rfl⟩ | ⟨hBs_ne, hR'_prod_eq, pref, hcp_R'⟩
        · exact absurd (mem_pairFinset.mpr (hx_last_eq ▸ hx_last_mem)) hR_not
        · have hcp_R_nil : cutPairs R = [] := by
            by_contra hR_ne
            have h1 : x_last = (pref ++ (e, π.2) :: cutPairs R).getLast (hcp_R' ▸ hcpR'_ne) := by
              dsimp only [x_last]; congr 1
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast_cons hR_ne] at h1
            exact hR_not (mem_pairFinset.mpr (hx_last_eq ▸ h1 ▸ List.getLast_mem hR_ne))
          have hR_ht : (prodList R hR).factorizationHeight ≤ H := by
            obtain ⟨u_last, rfl⟩ := eq_singleton_of_cutPairs_eq_nil hR hcp_R_nil
            rw [prodList_singleton]
            exact huH u_last (hcat ▸ List.mem_append_right L (hR_sub u_last List.mem_cons_self))
          -- Step 4: Bound each block `B ∈ Bs` by the IH (`≤ k - 1` cut-pairs) and combine.
          have hB_ht : ∀ B ∈ Bs, (prodList B.val B.property).factorizationHeight ≤
              H + 3 * (k - 1) := by
            intro B hB
            obtain ⟨hB_sub, hB_ev, _, hB_cp, hB_not⟩ := hBs B hB
            let f : S × Finset S → S × Finset S := fun x ↦ (π.1 * x.1, x.2)
            have hf_inj : Set.InjOn f (pairFinset B.val : Set (S × Finset S)) := by
              intro x₁ hx₁ x₂ hx₂ hf_eq
              have hsnd := congrArg Prod.snd hf_eq
              exact Prod.ext (hinj (mem_R₀_of_cp (hB_cp x₁ (mem_pairFinset.mp hx₁)))
                (mem_R₀_of_cp (hB_cp x₂ (mem_pairFinset.mp hx₂))) (congrArg Prod.fst hf_eq)) hsnd
            have hf_sub : (pairFinset B.val).image f ⊆ (pairFinset us).erase π := by
              intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              have hx_R' := hB_cp x (mem_pairFinset.mp hx)
              refine Finset.mem_erase.mpr ⟨fun hfeq ↦ hB_not ?_,
                mem_pairFinset.mpr (hcp_us ▸ List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx_R', rfl⟩)))⟩
              have hx1 := hinj (mem_R₀_of_cp hx_R') he_mem_R₀
                ((congrArg Prod.fst hfeq).trans hpe.symm)
              have hx2 := congrArg Prod.snd hfeq
              exact (Prod.ext hx1 hx2 : x = (e, π.2)) ▸ hx
            have hB_card : (pairFinset B.val).card ≤ k - 1 := by
              have := Finset.card_image_of_injOn hf_inj
              have := Finset.card_le_card hf_sub
              have := Finset.card_erase_of_mem (mem_pairFinset.mpr hπ_mem)
              omega
            exact ih (k - 1) (by omega) B.val B.property hB_card (fun u hu ↦ hR'_mem u
                (hB_sub u hu))
              (hB_ev ▸ mem_jClassFinset.mpr he_J)
              (fun u hu ↦ huH u (hcat ▸ List.mem_append_right L (hB_sub u hu)))
          rw [hus_prod, hR'_prod_eq, ← mul_assoc]
          have hM_ht := factorizationHeight_prodList_blocks_le hBs_ne he_idem
            (fun B hB ↦ (hBs B hB).2.1) hB_ht
          have hLM_ht := (factorizationHeight_mul_le (prodList L hL) _).trans
            (Nat.add_le_add_right (max_le (hL_ht.trans (Nat.le_succ _)) hM_ht) 1)
          exact (factorizationHeight_mul_le _ _).trans (by omega)

private lemma factorizationHeight_prodList_le_of_not_mem_pairFinset {s₀ e₀ : S} {H : ℕ}
    {Z : List (FreeSemigroup S)} (hZ : Z ≠ []) (hZ_J : ∀ u ∈ Z, eval u ∈ jClassFinset s₀)
    (hZ_prod : eval (prodList Z hZ) ∈ jClassFinset s₀)
    (hZ_H : ∀ u ∈ Z, u.factorizationHeight ≤ H) {r₁ : S} (hr₁ : r₁ ∈ jClassFinset s₀)
    (he₀_mem : e₀ ∈ rClassFinset r₁)
    (hZ_head : rClassFinset (eval (Z.head hZ)) = rClassFinset r₁)
    (hZ_not : (e₀, rClassFinset r₁) ∉ pairFinset Z) :
    (prodList Z hZ).factorizationHeight ≤ H + 3 * ((jClassFinset s₀).card - 1) := by
  classical
  rcases Z with _ | ⟨z₀, zs⟩; · exact absurd rfl hZ
  have hπ₀ : (e₀, rClassFinset r₁) ∈ rClassFinset r₁ ×ˢ rClassesInJFinset s₀ :=
    Finset.mem_product.mpr ⟨he₀_mem, Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩⟩
  have hsub : pairFinset (z₀ :: zs) ⊆
      (rClassFinset r₁ ×ˢ rClassesInJFinset s₀).erase (e₀, rClassFinset r₁) := fun x hx ↦ by
    obtain ⟨hx1, hx2⟩ := mem_cutPairs_mem_rClass hZ_J hZ_prod (mem_pairFinset.mp hx)
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hZ_not (heq ▸ hx),
      Finset.mem_product.mpr ⟨hZ_head ▸ hx1, hx2⟩⟩
  have hcard : (pairFinset (z₀ :: zs)).card ≤ (jClassFinset s₀).card - 1 := by
    have := Finset.card_le_card hsub
    have := Finset.card_erase_of_mem hπ₀
    have := card_product_rClassesInJFinset (mem_jClassFinset.mp hr₁)
    omega
  exact factorizationHeight_prodList_le_add_three_mul _ (z₀ :: zs) hZ hcard hZ_J hZ_prod hZ_H

end FinitePairs
end PairSplitting

section MainTheorems
open Semigroup

private lemma factorizationHeight_le_three_mul_jUpper {S : Type*} [Semigroup S] [Fintype S] :
    ∀ (d : ℕ) (w : FreeSemigroup S),
      (jUpperFinset (eval w)).card ≤ d → w.factorizationHeight ≤ 3 * d := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hd
    let s₀ := eval w
    have hd' : (jUpperFinset s₀).card ≤ d := hd
    let c := (jClassFinset s₀).card
    have hc_pos : 1 ≤ c := one_le_card_jClassFinset s₀
    have hc_le_d : c ≤ d := (Finset.card_le_card (jClassFinset_subset_jUpperFinset s₀)).trans hd'
    have hs₀_mem : s₀ ∈ jClassFinset s₀ := mem_jClassFinset.mpr (GreenJ.refl s₀)
    -- Step 1: Decompose `w` into minimal prefixes evaluating into `J(s₀)` and optional remainder.
    obtain ⟨us, hus, rem, hw_eq, huJ, hu_min, hrem_notJ⟩ :=
      exists_prefix_decomp_aux s₀ w.length w le_rfl hs₀_mem
    have hout_bound : ∀ z : FreeSemigroup S, GreenJLE s₀ (eval z) →
        eval z ∉ jClassFinset s₀ → 1 ≤ d - c ∧ z.factorizationHeight ≤ 3 * (d - c) := by
      intro z hz_le hz_notJ
      have hcard_z := (card_jUpperFinset_le_sub hz_le hz_notJ).trans (Nat.sub_le_sub_right hd' c)
      have := one_le_card_jUpperFinset (eval z)
      exact ⟨by omega, ih (d - c) (by omega) z hcard_z⟩
    let H := 3 * (d - c) + 1
    have huH : ∀ u ∈ us, u.factorizationHeight ≤ H := by
      intro u hu
      have hu_in := greenJ_iff.mp (mem_jClassFinset.mp (huJ u hu))
      rcases hu_min u hu with hlen1 | ⟨p, b, rfl, hp_notJ⟩
      · have := factorizationHeight_eq_one_iff.mpr hlen1
        omega
      · obtain ⟨_, _⟩ := hout_bound p
          (hu_in.2.trans (eval_mul p (FreeSemigroup.of b) ▸ greenJLE_mul_right _ _)) hp_notJ
        have hpb := factorizationHeight_mul_le p (FreeSemigroup.of b)
        rw [factorizationHeight_of] at hpb
        omega
    have hprod_in : eval (prodList us hus) ∈ jClassFinset s₀ := by
      have hle2 : GreenJLE s₀ (eval (prodList us hus)) := by
        cases rem with
        | none => exact (congrArg eval hw_eq : s₀ = _) ▸ GreenJLE.refl s₀
        | some r₀ =>
          have heq : s₀ = eval (prodList us hus) * eval r₀ := by
            simpa only [optAppend, eval_mul] using congrArg eval hw_eq
          exact heq ▸ greenJLE_mul_right _ _
      exact mem_jClassFinset.mpr (greenJ_iff.mpr ⟨greenJ_prodList_of_mem hus huJ, hle2⟩)
    have optAppend_ht : ∀ (x : FreeSemigroup S) (B : ℕ), x.factorizationHeight ≤ B → H - 1 ≤ B →
        (optAppend x rem).factorizationHeight ≤ B + 1 := fun x B hxB hHB ↦ by
      cases rem with
      | none => dsimp only [optAppend]; omega
      | some r₀ =>
        have heq : s₀ = eval (prodList us hus) * eval r₀ := by
          simpa only [optAppend, eval_mul] using congrArg eval hw_eq
        obtain ⟨_, _⟩ := hout_bound r₀ (heq ▸ greenJLE_mul_left _ _) (hrem_notJ r₀ rfl)
        exact (factorizationHeight_mul_le x r₀).trans (by omega)
    -- Step 2: Handle `us` of length `1` or singleton `J`-class (`c = 1`).
    rw [hw_eq]
    rcases us with _ | ⟨u₁, _ | ⟨u₂, us_rest⟩⟩
    · exact absurd rfl hus
    · rw [prodList_singleton]
      exact (optAppend_ht u₁ H (huH u₁ List.mem_cons_self) (by omega)).trans (by omega)
    · have hprod12_in : eval (prodList [u₁, u₂] (List.cons_ne_nil _ _)) ∈ jClassFinset s₀ := by
        cases us_rest with
        | nil => exact hprod_in
        | cons u₃ us_more =>
          exact (greenJ_prefix_of_prodList_in_jClass
            (List.cons_ne_nil u₁ [u₂]) (List.cons_ne_nil u₃ us_more) huJ hprod_in).1
      by_cases hc1 : c = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        have hall_s₀ : ∀ z ∈ jClassFinset s₀, z = s₀ := fun z hz ↦
          (Finset.mem_singleton.mp (ha ▸ hz)).trans (Finset.mem_singleton.mp (ha ▸ hs₀_mem)).symm
        have hs₀_idem : IsIdempotentElem s₀ := by
          have heq12 : eval (prodList [u₁, u₂] (List.cons_ne_nil _ _)) = s₀ * s₀ := by
            change eval (u₁ * u₂) = s₀ * s₀
            rw [eval_mul, hall_s₀ _ (huJ u₁ List.mem_cons_self),
              hall_s₀ _ (huJ u₂ (List.mem_cons_of_mem u₁ List.mem_cons_self))]
          exact heq12.symm.trans (hall_s₀ _ hprod12_in)
        have hv_ht := (factorizationHeight_prodList_le_of_idempotent hus (by simp) hs₀_idem
          fun u hu ↦ hall_s₀ _ (huJ u hu)).trans
          (Nat.add_le_add_right (maxFactorHeight_le_iff.mpr huH) 1)
        exact (optAppend_ht _ (H + 1) hv_ht (by omega)).trans (by omega)
      · -- Step 3: For `c ≥ 2`, choose idempotent `e₀ ∈ R(eval u₁)` and split via `c - 1` bound.
        have hc2 : 2 ≤ c := by omega
        have hu₁_in := huJ u₁ List.mem_cons_self
        have hu₁_J := mem_jClassFinset.mp hu₁_in
        have hu₂_J := mem_jClassFinset.mp (huJ u₂ (List.mem_cons_of_mem u₁ List.mem_cons_self))
        have h12 : eval (u₁ * u₂) ∈ jClassFinset s₀ := hprod12_in
        rw [eval_mul] at h12
        obtain ⟨e₀, he₀_idem, hRe₀⟩ := (isStable_of_finite.isVonNeumannRegularElem_of_greenJ_mul
          (hu₁_J.trans hu₂_J.symm) ((mem_jClassFinset.mp h12).trans hu₁_J.symm)
          ).exists_isIdempotentElem_greenR
        have he₀_mem : e₀ ∈ rClassFinset (eval u₁) := mem_rClassFinset.mpr hRe₀
        obtain ⟨Bs, R, hR, hBs, hR_sub, hR_prod, hR_head, _, hR_not, hcomb⟩ :=
          exists_idempotent_pair_blocks (u₁ :: u₂ :: us_rest).length (u₁ :: u₂ :: us_rest) hus
            le_rfl huJ hprod_in e₀ (rClassFinset (eval u₁)) he₀_idem he₀_mem rfl
        have hR_ht := factorizationHeight_prodList_le_of_not_mem_pairFinset hR
          (fun u hu ↦ huJ u (hR_sub u hu)) hR_prod (fun u hu ↦ huH u (hR_sub u hu))
          hu₁_in he₀_mem hR_head hR_not
        have hR_rem_ht := optAppend_ht (prodList R hR) (H + 3 * (c - 1)) hR_ht (by omega)
        rcases hcomb with ⟨_, hR_eq⟩ | ⟨hBs_ne, hus_prod, _⟩
        · rw [prodList_congr hR_eq.symm hus hR]; exact hR_rem_ht.trans (by omega)
        · rw [hus_prod, optAppend_mul]
          have he₀_in_J := mem_jClassFinset.mpr (hRe₀.greenD.greenJ.trans hu₁_J)
          have hM_ht := factorizationHeight_prodList_blocks_le hBs_ne he₀_idem
            (fun B hB ↦ (hBs B hB).2.1) fun B hB ↦
              factorizationHeight_prodList_le_of_not_mem_pairFinset B.property
                (fun u hu ↦ huJ u ((hBs B hB).1 u hu)) ((hBs B hB).2.1 ▸ he₀_in_J)
                (fun u hu ↦ huH u ((hBs B hB).1 u hu)) hu₁_in he₀_mem
                (hBs B hB).2.2.1 (hBs B hB).2.2.2.2
          exact (factorizationHeight_mul_le _ _).trans (by omega)

/-- **Simon's Factorization Forest Theorem** (`Fintype` form): for any finite semigroup `S` and
any nonempty word `w : FreeSemigroup S`, `w.factorizationHeight ≤ 3 * Fintype.card S`. -/
theorem factorizationHeight_le_three_mul_card {S : Type*} [Semigroup S] [Fintype S]
    (w : FreeSemigroup S) : w.factorizationHeight ≤ 3 * Fintype.card S :=
  factorizationHeight_le_three_mul_jUpper (Fintype.card S) w (Finset.card_le_univ _)

/-- **Simon's Factorization Forest Theorem** (`Finite` / `Nat.card` form): for any finite
semigroup `S` and any nonempty word `w : FreeSemigroup S`,
`w.factorizationHeight ≤ 3 * Nat.card S`. -/
theorem factorizationHeight_le_three_mul_natCard {S : Type*} [Semigroup S] [Finite S]
    (w : FreeSemigroup S) : w.factorizationHeight ≤ 3 * Nat.card S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  exact factorizationHeight_le_three_mul_card w

/-- Exact factorization height `2` for `of ⟨true⟩ * of ⟨false⟩` over
`Semigroup.InfSemigroup Bool`. -/
theorem factorizationHeight_bool_true_false :
    (FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool) *
      FreeSemigroup.of (⟨false⟩ : Semigroup.InfSemigroup Bool)).factorizationHeight = 2 :=
  factorizationHeight_of_mul_of _ _

/-- Exact factorization height `2` for `of ⟨true⟩ * of ⟨true⟩ * of ⟨true⟩` over
`Semigroup.InfSemigroup Bool`, witnessing unranked height collapse below word length. -/
theorem factorizationHeight_bool_true_cubed :
    (FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool) *
      FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool) *
      FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool)).factorizationHeight = 2 := by
  let t : Semigroup.InfSemigroup Bool := ⟨true⟩
  let w : FreeSemigroup (Semigroup.InfSemigroup Bool) := .of t * .of t * .of t
  change w.factorizationHeight = 2
  apply le_antisymm
  · have hF : IsUnrankedFactorization w ⟨.of t, [.of t, .of t]⟩ := isUnrankedFactorization_iff.mpr
      ⟨by decide, rfl, t, Semigroup.InfSemigroup.isIdempotentElem t, fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | hu; · exact eval_of t
        rcases List.mem_cons.mp hu with rfl | hu; · exact eval_of t
        exact (List.mem_singleton.mp hu) ▸ eval_of t⟩
    simpa using factorizationHeight_eval_le_of_idempotent hF
  · have := one_le_factorizationHeight w
    have hne : w.factorizationHeight ≠ 1 := by
      rw [ne_eq, factorizationHeight_eq_one_iff]
      decide
    omega

/-- Exact factorization height `3` for `of ⟨true⟩ * of ⟨false⟩ * of ⟨true⟩` over
`Semigroup.InfSemigroup Bool`. -/
theorem factorizationHeight_bool_true_false_true :
    (FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool) *
      FreeSemigroup.of (⟨false⟩ : Semigroup.InfSemigroup Bool) *
      FreeSemigroup.of (⟨true⟩ : Semigroup.InfSemigroup Bool)).factorizationHeight = 3 := by
  let t : Semigroup.InfSemigroup Bool := ⟨true⟩
  let f : Semigroup.InfSemigroup Bool := ⟨false⟩
  let w : FreeSemigroup (Semigroup.InfSemigroup Bool) := .of t * .of f * .of t
  change w.factorizationHeight = 3
  apply le_antisymm
  · have hle := factorizationHeight_mul_le (.of t * .of f) (.of t)
    rw [factorizationHeight_of_mul_of, factorizationHeight_of] at hle
    change w.factorizationHeight ≤ _ at hle
    omega
  · by_contra hlt
    have hw_len : w.length = 3 := rfl
    rcases exists_factorization_witness (w := w) (by omega) with ⟨u, v, huv, _⟩ | ⟨F, hF, _⟩
    · rw [isBinaryFactorization_iff] at huv
      have := one_le_factorizationHeight u
      have := one_le_factorizationHeight v
      have hulen := factorizationHeight_eq_one_iff.mp (by omega : u.factorizationHeight = 1)
      have hvlen := factorizationHeight_eq_one_iff.mp (by omega : v.factorizationHeight = 1)
      have hsum : (u * v).length = 3 := huv.symm ▸ hw_len
      rw [FreeSemigroup.length_mul, hulen, hvlen] at hsum
      omega
    · obtain ⟨hFlen, hFlift, e, _, heval⟩ := isUnrankedFactorization_iff.mp hF
      have hall1 : ∀ u ∈ F.head :: F.tail, u.length = 1 := fun u hu ↦ by
        have := le_maxFactorHeight_of_mem hu
        have := one_le_factorizationHeight u
        exact factorizationHeight_eq_one_iff.mp (by omega)
      rcases F with ⟨⟨a₀, _ | _⟩, fs⟩
      · rcases fs with _ | ⟨⟨a₁, _ | _⟩, _⟩
        · simp [FreeSemigroup.length] at hFlen
        · rw [lift_id_cons] at hFlift
          have ha₀ : a₀ = t := congrArg FreeSemigroup.head hFlift
          have ha₁ : a₁ = f :=
            (head_lift_id _).symm.trans (List.cons.inj (congrArg FreeSemigroup.tail hFlift)).1
          have he0 : a₀ = e := heval ⟨a₀, []⟩ List.mem_cons_self
          have he1 : a₁ = e := heval ⟨a₁, []⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact Bool.noConfusion (congrArg Semigroup.InfSemigroup.val
            ((ha₀.symm.trans he0).trans (he1.symm.trans ha₁)))
        · have := hall1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp [FreeSemigroup.length] at this
      · have := hall1 _ List.mem_cons_self
        simp [FreeSemigroup.length] at this

end MainTheorems
end FreeSemigroup
