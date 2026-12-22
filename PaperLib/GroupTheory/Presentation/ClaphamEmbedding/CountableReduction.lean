module

public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import Mathlib.GroupTheory.Subgroup.Center

import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Center-Preserving Reduction to 4-Generator Groups with Solvable Word Problem

This module proves Ould Houcine's countable-to-4-generator center-preserving embedding theorem
(Theorem I of Ould Houcine, *Embeddings in finitely presented groups which preserve the center*,
J. Algebra 307 (2007), 1--23): every countably presented group `PresentedGroup rels` over a
`[Primcodable α]` generator alphabet with solvable word problem and decidable center embeds
computably into a 4-generator presented group `PresentedGroup rels₁` with solvable word problem
whose center is precisely the image of the center of `PresentedGroup rels`.

## Main declarations

* `ClaphamEmbedding.oddConj`, `ClaphamEmbedding.evenConj`, `ClaphamEmbedding.oddHom`,
  `ClaphamEmbedding.evenHom`: odd and even conjugate free subgroups of rank $\aleph_0$ in
  `FreeGroup (Fin 3)`.
* `ClaphamEmbedding.oddDecode`, `ClaphamEmbedding.evenDecode`: computable partial inverses
  deciding membership in `oddHom.range` and `evenHom.range` and recovering preimages.
* `ClaphamEmbedding.exists_fin_four_embedding_preserving_center`: Ould Houcine's Theorem I,
  embedding any `[Primcodable α]`-presented group with solvable word problem and decidable center
  into a 4-generator group with solvable word problem while preserving the center.
-/

public section

universe u

namespace PaperLib.ClaphamEmbedding

/-! ### 1. Odd and Even Conjugate Free Subgroups of `FreeGroup (Fin 3)` -/

section ConjugateSubgroups

private def conjOffset (isOdd : Bool) (n : ℕ) : ℕ :=
  if isOdd then 2 * n + 1 else 2 * n + 2

private def matchOffset (isOdd : Bool) (k : ℕ) : Option ℕ :=
  if isOdd then if k % 2 = 1 then some (k / 2) else none
  else if k ≠ 0 ∧ k % 2 = 0 then some (k / 2 - 1) else none

private lemma matchOffset_eq_some_iff (isOdd : Bool) (k n : ℕ) :
    matchOffset isOdd k = some n ↔ k = conjOffset isOdd n := by
  cases isOdd <;> dsimp only [matchOffset, conjOffset]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ by split_ifs at h with hk; injection h with hn; omega,
      fun h ↦ by subst h; split_ifs with hk <;> [ (congr 1; omega); omega ]⟩
  · simp only [↓reduceIte]
    exact ⟨fun h ↦ by split_ifs at h with hk; injection h with hn; omega,
      fun h ↦ by subst h; split_ifs with hk <;> [ (congr 1; omega); omega ]⟩

private def conjGen (isOdd : Bool) (n : ℕ) : FreeGroup (Fin 3) :=
  (FreeGroup.of 1) ^ conjOffset isOdd n * FreeGroup.of 0 *
    ((FreeGroup.of 1) ^ conjOffset isOdd n)⁻¹

private def conjHom (isOdd : Bool) : FreeGroup ℕ →* FreeGroup (Fin 3) :=
  FreeGroup.lift (conjGen isOdd)

/-- The `n`-th odd conjugate generator `b^(2n+1) * a * b^(-(2n+1))` in `FreeGroup (Fin 3)`,
where `a = of 0` and `b = of 1`. -/
def oddConj (n : ℕ) : FreeGroup (Fin 3) := conjGen true n

/-- Definitional unfolding of `ClaphamEmbedding.oddConj`. -/
theorem oddConj_def (n : ℕ) :
    oddConj n = (FreeGroup.of 1) ^ (2 * n + 1) * FreeGroup.of 0 *
      ((FreeGroup.of 1) ^ (2 * n + 1))⁻¹ := (rfl)

/-- The `n`-th even conjugate generator `b^(2n+2) * a * b^(-(2n+2))` in `FreeGroup (Fin 3)`,
where `a = of 0` and `b = of 1`. -/
def evenConj (n : ℕ) : FreeGroup (Fin 3) := conjGen false n

/-- Definitional unfolding of `ClaphamEmbedding.evenConj`. -/
theorem evenConj_def (n : ℕ) :
    evenConj n = (FreeGroup.of 1) ^ (2 * n + 2) * FreeGroup.of 0 *
      ((FreeGroup.of 1) ^ (2 * n + 2))⁻¹ := (rfl)

/-- The homomorphism `FreeGroup ℕ →* FreeGroup (Fin 3)` sending `of n` to `oddConj n`. -/
def oddHom : FreeGroup ℕ →* FreeGroup (Fin 3) := conjHom true

/-- Definitional unfolding of `ClaphamEmbedding.oddHom`. -/
theorem oddHom_def : oddHom = FreeGroup.lift oddConj := (rfl)

/-- Evaluation of `oddHom` on a generator `FreeGroup.of n`. -/
@[simp]
theorem oddHom_of (n : ℕ) : oddHom (FreeGroup.of n) = oddConj n := by simp [oddHom_def]

/-- The homomorphism `FreeGroup ℕ →* FreeGroup (Fin 3)` sending `of n` to `evenConj n`. -/
def evenHom : FreeGroup ℕ →* FreeGroup (Fin 3) := conjHom false

/-- Definitional unfolding of `ClaphamEmbedding.evenHom`. -/
theorem evenHom_def : evenHom = FreeGroup.lift evenConj := (rfl)

/-- Evaluation of `evenHom` on a generator `FreeGroup.of n`. -/
@[simp]
theorem evenHom_of (n : ℕ) : evenHom (FreeGroup.of n) = evenConj n := by simp [evenHom_def]

private def scanLetter (isOdd : Bool) (st : ℕ × FreeGroup ℕ) (c : Fin 3 × Bool) :
    Option (ℕ × FreeGroup ℕ) :=
  match c.1 with
  | ⟨0, _⟩ =>
    (matchOffset isOdd st.1).map fun n ↦
      (st.1, st.2 * cond c.2 (FreeGroup.of n) (FreeGroup.of n)⁻¹)
  | ⟨1, _⟩ =>
    if c.2 then some (st.1 + 1, st.2)
    else match st.1 with | 0 => none | k + 1 => some (k, st.2)
  | ⟨2, _⟩ => none

private def scanList (isOdd : Bool) (st : Option (ℕ × FreeGroup ℕ))
    (l : List (Fin 3 × Bool)) : Option (ℕ × FreeGroup ℕ) :=
  l.foldl (fun o c ↦ o.bind fun s ↦ scanLetter isOdd s c) st

private def conjDecode (isOdd : Bool) (v : FreeGroup (Fin 3)) : Option (FreeGroup ℕ) :=
  match scanList isOdd (some (0, 1)) v.primToWord with
  | some (0, w) => some w
  | _ => none

/-- Computable partial inverse to `oddHom`, returning `some w` iff `v = oddHom w`. -/
def oddDecode (v : FreeGroup (Fin 3)) : Option (FreeGroup ℕ) := conjDecode true v

/-- Computable partial inverse to `evenHom`, returning `some w` iff `v = evenHom w`. -/
def evenDecode (v : FreeGroup (Fin 3)) : Option (FreeGroup ℕ) := conjDecode false v

private lemma scanList_none (isOdd : Bool) (l : List (Fin 3 × Bool)) :
    scanList isOdd none l = none := by
  induction l with | nil => rfl | cons _ _ ih => simpa [scanList] using ih

private lemma scanList_append (isOdd : Bool) (st : Option (ℕ × FreeGroup ℕ))
    (l₁ l₂ : List (Fin 3 × Bool)) :
    scanList isOdd st (l₁ ++ l₂) = scanList isOdd (scanList isOdd st l₁) l₂ := by
  simp [scanList, List.foldl_append]

private lemma scanLetter_sound (isOdd : Bool) {k k' : ℕ} {acc acc' : FreeGroup ℕ}
    {c : Fin 3 × Bool} (h : scanLetter isOdd (k, acc) c = some (k', acc')) :
    conjHom isOdd acc * (FreeGroup.of (1 : Fin 3)) ^ k * FreeGroup.mk [c] =
      conjHom isOdd acc' * (FreeGroup.of (1 : Fin 3)) ^ k' := by
  rcases c with ⟨i, sgn⟩; fin_cases i
  · dsimp only [scanLetter] at h
    cases hm : matchOffset isOdd k with
    | none => rw [hm] at h; cases h
    | some n =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [(matchOffset_eq_some_iff isOdd k n).mp hm]; cases sgn
      · change _ * (FreeGroup.of 0)⁻¹ = conjHom isOdd (acc * (FreeGroup.of n)⁻¹) * _
        simp [conjHom, conjGen, mul_assoc]
      · change _ * FreeGroup.of 0 = conjHom isOdd (acc * FreeGroup.of n) * _
        simp [conjHom, conjGen, mul_assoc]
  · cases sgn with
    | true =>
      simp only [scanLetter, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      change _ * FreeGroup.of 1 = _; rw [pow_succ, mul_assoc]
    | false =>
      dsimp only [scanLetter] at h
      cases k with
      | zero => simp at h
      | succ m =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        change _ * (FreeGroup.of 1)⁻¹ = _
        rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  · simp [scanLetter] at h

private lemma scanList_sound (isOdd : Bool) {k k' : ℕ} {acc acc' : FreeGroup ℕ}
    {l : List (Fin 3 × Bool)} (h : scanList isOdd (some (k, acc)) l = some (k', acc')) :
    conjHom isOdd acc * (FreeGroup.of (1 : Fin 3)) ^ k * FreeGroup.mk l =
      conjHom isOdd acc' * (FreeGroup.of (1 : Fin 3)) ^ k' := by
  induction l generalizing k acc with
  | nil =>
    simp only [scanList, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact mul_one _
  | cons c cs ih =>
    change scanList isOdd (scanLetter isOdd (k, acc) c) cs = some (k', acc') at h
    cases hstep : scanLetter isOdd (k, acc) c with
    | none => rw [hstep, scanList_none] at h; cases h
    | some st₁ =>
      rcases st₁ with ⟨k₁, acc₁⟩; rw [hstep] at h
      have hmk : FreeGroup.mk (c :: cs) = FreeGroup.mk [c] * FreeGroup.mk cs := rfl
      rw [hmk, ← mul_assoc, scanLetter_sound isOdd hstep, ih h]

private lemma conjHom_eq_of_conjDecode_eq_some (isOdd : Bool) {v : FreeGroup (Fin 3)}
    {w : FreeGroup ℕ} (h : conjDecode isOdd v = some w) : conjHom isOdd w = v := by
  dsimp only [conjDecode] at h
  cases hs : scanList isOdd (some (0, 1)) v.primToWord with
  | none => rw [hs] at h; cases h
  | some st =>
    rcases st with ⟨k, acc⟩; rw [hs] at h
    cases k with
    | zero =>
      simp only [Option.some.injEq] at h; subst h
      have hsound := scanList_sound isOdd hs
      simp only [map_one, pow_zero, mul_one, one_mul, FreeGroup.mk_primToWord] at hsound
      exact hsound.symm
    | succ _ => cases h

private lemma scanList_cancel_pair (isOdd : Bool) (st : ℕ × FreeGroup ℕ)
    (x : Fin 3) (b : Bool) (res : ℕ × FreeGroup ℕ)
    (h : scanList isOdd (some st) [(x, b), (x, !b)] = some res) : res = st := by
  rcases st with ⟨k, acc⟩
  simp only [scanList, List.foldl_cons, List.foldl_nil, Option.bind_some] at h
  fin_cases x
  · dsimp only [scanLetter] at h
    cases hm : matchOffset isOdd k with
    | none => rw [hm] at h; simp at h
    | some n =>
      simp only [hm, Option.map_some, Option.bind_some, Option.some.injEq] at h
      rw [← h]; cases b <;> simp [mul_assoc]
  · cases b with
    | true =>
      simp only [scanLetter, ↓reduceIte, Option.bind_some, Bool.not_true,
        Bool.false_eq_true, Option.some.injEq] at h
      exact h.symm
    | false =>
      cases k with
      | zero => simp [scanLetter] at h
      | succ m =>
        simp only [scanLetter, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
          Bool.not_false, Option.some.injEq] at h
        exact h.symm
  · simp [scanLetter] at h

private lemma scanList_red (isOdd : Bool) {l₁ l₂ : List (Fin 3 × Bool)}
    (hred : FreeGroup.Red l₁ l₂) {st : Option (ℕ × FreeGroup ℕ)} {res : ℕ × FreeGroup ℕ}
    (h : scanList isOdd st l₁ = some res) : scanList isOdd st l₂ = some res := by
  induction hred with
  | refl => exact h
  | tail _ hstep ih =>
    cases hstep with
    | @not L₁ L₂ x b =>
      have hsplit : L₁ ++ (x, b) :: (x, !b) :: L₂ = L₁ ++ [(x, b), (x, !b)] ++ L₂ := by simp
      rw [hsplit, scanList_append, scanList_append] at ih
      cases h1 : scanList isOdd st L₁ with
      | none => rw [h1, scanList_none, scanList_none] at ih; cases ih
      | some st₁ =>
        rw [h1] at ih
        cases h2 : scanList isOdd (some st₁) [(x, b), (x, !b)] with
        | none => rw [h2, scanList_none] at ih; cases ih
        | some st₂ =>
          have heq := scanList_cancel_pair isOdd st₁ x b st₂ h2
          subst heq; rw [h2] at ih; rw [scanList_append, h1]; exact ih

private lemma scanList_replicate_one_true (isOdd : Bool) (k m : ℕ) (acc : FreeGroup ℕ) :
    scanList isOdd (some (k, acc)) (List.replicate m (1, true)) = some (k + m, acc) := by
  induction m generalizing k with
  | zero => simp [scanList]
  | succ m ih =>
    rw [List.replicate_succ]
    change scanList isOdd (scanLetter isOdd (k, acc) (1, true)) (List.replicate m (1, true)) = _
    have hs : scanLetter isOdd (k, acc) (1, true) = some (k + 1, acc) := rfl
    rw [hs, ih (k + 1)]; congr 1; congr 1; omega

private lemma scanList_replicate_one_false (isOdd : Bool) (k m : ℕ) (acc : FreeGroup ℕ) :
    scanList isOdd (some (k + m, acc)) (List.replicate m (1, false)) = some (k, acc) := by
  induction m generalizing k with
  | zero => simp [scanList]
  | succ m ih =>
    rw [List.replicate_succ]
    change scanList isOdd (scanLetter isOdd (k + (m + 1), acc) (1, false))
      (List.replicate m (1, false)) = _
    have hs : scanLetter isOdd (k + (m + 1), acc) (1, false) = some (k + m, acc) := by
      have hkm : k + (m + 1) = (k + m) + 1 := by omega
      rw [hkm]; rfl
    rw [hs, ih k]

private def expandLetter (isOdd : Bool) (p : ℕ × Bool) : List (Fin 3 × Bool) :=
  List.replicate (conjOffset isOdd p.1) (1, true) ++ [(0, p.2)] ++
    List.replicate (conjOffset isOdd p.1) (1, false)

private def expandWord (isOdd : Bool) (l : List (ℕ × Bool)) : List (Fin 3 × Bool) :=
  l.flatMap (expandLetter isOdd)

private lemma mk_replicate_one_true (m : ℕ) :
    FreeGroup.mk (List.replicate m ((1 : Fin 3), true)) = (FreeGroup.of 1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, pow_succ']; exact congrArg (FreeGroup.of 1 * ·) ih

private lemma mk_replicate_one_false (m : ℕ) :
    FreeGroup.mk (List.replicate m ((1 : Fin 3), false)) = ((FreeGroup.of 1) ^ m)⁻¹ := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [List.replicate_succ, pow_succ, mul_inv_rev]; exact congrArg ((FreeGroup.of 1)⁻¹ * ·) ih

private lemma mk_expandWord (isOdd : Bool) (l : List (ℕ × Bool)) :
    FreeGroup.mk (expandWord isOdd l) = conjHom isOdd (FreeGroup.mk l) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨n, sgn⟩
    have hcons : expandWord isOdd ((n, sgn) :: ps) =
        expandLetter isOdd (n, sgn) ++ expandWord isOdd ps := rfl
    have hmk : FreeGroup.mk ((n, sgn) :: ps) = FreeGroup.mk [(n, sgn)] * FreeGroup.mk ps := rfl
    rw [hcons, ← FreeGroup.mul_mk, ih, hmk, map_mul]; congr 1
    simp only [expandLetter, ← FreeGroup.mul_mk, mk_replicate_one_true, mk_replicate_one_false]
    cases sgn
    · change (FreeGroup.of 1) ^ conjOffset isOdd n * (FreeGroup.of 0)⁻¹ *
        ((FreeGroup.of 1) ^ conjOffset isOdd n)⁻¹ = conjHom isOdd (FreeGroup.of n)⁻¹
      simp [conjHom, conjGen, mul_assoc]
    · change (FreeGroup.of 1) ^ conjOffset isOdd n * FreeGroup.of 0 *
        ((FreeGroup.of 1) ^ conjOffset isOdd n)⁻¹ = conjHom isOdd (FreeGroup.of n)
      simp [conjHom, conjGen, mul_assoc]

private lemma scanList_expandWord (isOdd : Bool) (acc : FreeGroup ℕ) (l : List (ℕ × Bool)) :
    scanList isOdd (some (0, acc)) (expandWord isOdd l) = some (0, acc * FreeGroup.mk l) := by
  induction l generalizing acc with
  | nil => change scanList isOdd (some (0, acc)) [] = some (0, acc * 1); simp [scanList]
  | cons p ps ih =>
    rcases p with ⟨n, sgn⟩
    have hcons : expandWord isOdd ((n, sgn) :: ps) =
        expandLetter isOdd (n, sgn) ++ expandWord isOdd ps := rfl
    have hmk : FreeGroup.mk ((n, sgn) :: ps) = FreeGroup.mk [(n, sgn)] * FreeGroup.mk ps := rfl
    have hlet : scanList isOdd (some (0, acc)) (expandLetter isOdd (n, sgn)) =
        some (0, acc * FreeGroup.mk [(n, sgn)]) := by
      simp only [expandLetter, scanList_append, scanList_replicate_one_true, Nat.zero_add]
      have hm : matchOffset isOdd (conjOffset isOdd n) = some n :=
        (matchOffset_eq_some_iff isOdd (conjOffset isOdd n) n).mpr rfl
      have hmid : scanList isOdd (some (conjOffset isOdd n, acc)) [(0, sgn)] =
          some (conjOffset isOdd n, acc * FreeGroup.mk [(n, sgn)]) := by
        simp only [scanList, List.foldl_cons, List.foldl_nil, Option.bind_some, scanLetter, hm,
          Option.map_some]
        cases sgn <;> rfl
      rw [hmid]
      simpa using scanList_replicate_one_false isOdd 0 (conjOffset isOdd n)
        (acc * FreeGroup.mk [(n, sgn)])
    rw [hcons, scanList_append, hlet, ih, hmk, mul_assoc]

private lemma conjDecode_conjHom (isOdd : Bool) (w : FreeGroup ℕ) :
    conjDecode isOdd (conjHom isOdd w) = some w := by
  let L := expandWord isOdd w.primToWord
  have hmkL : FreeGroup.mk L = conjHom isOdd w := by rw [mk_expandWord, FreeGroup.mk_primToWord]
  have hred : FreeGroup.Red L (conjHom isOdd w).primToWord := by
    rw [FreeGroup.primToWord_eq_toWord, ← hmkL, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
  have hscanL : scanList isOdd (some (0, 1)) L = some (0, w) := by
    have h := scanList_expandWord isOdd 1 w.primToWord
    rw [one_mul, FreeGroup.mk_primToWord] at h; exact h
  dsimp only [conjDecode]; rw [scanList_red isOdd hred hscanL]; rfl

private lemma mem_conjHom_range_iff (isOdd : Bool) {v : FreeGroup (Fin 3)} :
    v ∈ (conjHom isOdd).range ↔ (conjDecode isOdd v).isSome := by
  constructor
  · rintro ⟨w, rfl⟩; simp [conjDecode_conjHom]
  · intro h
    cases hd : conjDecode isOdd v with
    | none => simp [hd] at h
    | some w => exact ⟨w, conjHom_eq_of_conjDecode_eq_some isOdd hd⟩

/-- `oddDecode` is a left inverse to `oddHom`. -/
@[simp]
theorem oddDecode_oddHom (w : FreeGroup ℕ) : oddDecode (oddHom w) = some w :=
  conjDecode_conjHom true w

/-- `evenDecode` is a left inverse to `evenHom`. -/
@[simp]
theorem evenDecode_evenHom (w : FreeGroup ℕ) : evenDecode (evenHom w) = some w :=
  conjDecode_conjHom false w

/-- `oddHom` is injective. -/
theorem oddHom_injective : Function.Injective oddHom := fun _ _ h ↦ by
  have := congrArg oddDecode h; simpa using this

/-- `evenHom` is injective. -/
theorem evenHom_injective : Function.Injective evenHom := fun _ _ h ↦ by
  have := congrArg evenDecode h; simpa using this

/-- Soundness of `oddDecode`: any decoded element satisfies `oddHom w = v`. -/
theorem oddHom_eq_of_oddDecode_eq_some {v : FreeGroup (Fin 3)} {w : FreeGroup ℕ}
    (h : oddDecode v = some w) : oddHom w = v :=
  conjHom_eq_of_conjDecode_eq_some true h

/-- Soundness of `evenDecode`: any decoded element satisfies `evenHom w = v`. -/
theorem evenHom_eq_of_evenDecode_eq_some {v : FreeGroup (Fin 3)} {w : FreeGroup ℕ}
    (h : evenDecode v = some w) : evenHom w = v :=
  conjHom_eq_of_conjDecode_eq_some false h

/-- `v` lies in `oddHom.range` iff `oddDecode v` succeeds. -/
theorem mem_oddHom_range_iff {v : FreeGroup (Fin 3)} :
    v ∈ oddHom.range ↔ (oddDecode v).isSome := mem_conjHom_range_iff true

/-- `v` lies in `evenHom.range` iff `evenDecode v` succeeds. -/
theorem mem_evenHom_range_iff {v : FreeGroup (Fin 3)} :
    v ∈ evenHom.range ↔ (evenDecode v).isSome := mem_conjHom_range_iff false

private lemma computable_pow_freeGroup {α : Type*} [Primcodable α] (g : FreeGroup α) :
    Computable fun n : ℕ ↦ g ^ n := by
  have hrep : Computable fun n : ℕ ↦ List.replicate n g := by
    have hrec : Primrec fun n : ℕ ↦
        Nat.rec (motive := fun _ ↦ List (FreeGroup α)) [] (fun _ ih ↦ g :: ih) n :=
      (Primrec.nat_rec (Primrec.const ([] : List (FreeGroup α)))
        (Primrec.list_cons.comp (Primrec.const g)
          (Primrec.snd.comp Primrec.snd)).to₂).comp Primrec.id Primrec.id
    refine hrec.to_comp.of_eq fun n ↦ ?_
    induction n with | zero => rfl | succ _ ih => exact congrArg (g :: ·) ih
  exact (Computable.list_prod hrep).of_eq fun n ↦ by simp

private lemma computable_conjGen (isOdd : Bool) : Computable (conjGen isOdd) := by
  have hoff : Computable (conjOffset isOdd) := by
    cases isOdd
    · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 2)).to_comp
    · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 1)).to_comp
  have hpow : Computable fun n : ℕ ↦ (FreeGroup.of (1 : Fin 3)) ^ conjOffset isOdd n :=
    (computable_pow_freeGroup (FreeGroup.of (1 : Fin 3))).comp hoff
  exact (hpow.mul (Computable.const (FreeGroup.of (0 : Fin 3)))).mul hpow.inv

/-- `oddHom` is computable. -/
theorem computable_oddHom : Computable oddHom := FreeGroup.computable_lift (computable_conjGen true)

/-- `evenHom` is computable. -/
theorem computable_evenHom : Computable evenHom :=
  FreeGroup.computable_lift (computable_conjGen false)

private lemma computable_matchOffset (isOdd : Bool) : Computable (matchOffset isOdd) := by
  have hdiv : Computable fun k : ℕ ↦ k / 2 :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  have hmod : Computable fun k : ℕ ↦ k % 2 :=
    Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)
  cases isOdd with
  | true =>
    exact (Computable.cond (Computable.computablePred_eq hmod (Computable.const 1)).decide
      (Computable.option_some.comp hdiv) (Computable.const none)).of_eq fun k ↦ by
        dsimp only [matchOffset]; by_cases h : k % 2 = 1 <;> simp [h]
  | false =>
    have hcond : Computable fun k : ℕ ↦ decide (k ≠ 0 ∧ k % 2 = 0) :=
      ((Computable.computablePred_eq Computable.id (Computable.const 0)).not.and
        (Computable.computablePred_eq hmod (Computable.const 0))).decide
    have hval : Computable fun k : ℕ ↦ some (k / 2 - 1) :=
      Computable.option_some.comp (Primrec.nat_sub.to_comp.comp hdiv (Computable.const 1))
    exact (Computable.cond hcond hval (Computable.const none)).of_eq fun k ↦ by
      dsimp only [matchOffset]; by_cases h : k ≠ 0 ∧ k % 2 = 0 <;> simp [h]

private lemma computable_scanLetter (isOdd : Bool) :
    Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦ scanLetter isOdd p.1 p.2 := by
  have hk : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hacc : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦ p.1.2 :=
    Computable.snd.comp Computable.fst
  have hi : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦ (p.2.1 : ℕ) :=
    (Primrec.dom_finite (fun x : Fin 3 ↦ (x : ℕ))).to_comp.comp
      (Computable.fst.comp Computable.snd)
  have hsgn : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦ p.2.2 :=
    Computable.snd.comp Computable.snd
  have hcase0 : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦
      (matchOffset isOdd p.1.1).map fun n ↦
        (p.1.1, p.1.2 * cond p.2.2 (FreeGroup.of n) (FreeGroup.of n)⁻¹) :=
    Computable.option_map ((computable_matchOffset isOdd).comp hk)
      ((hk.comp Computable.fst).pair
        ((hacc.comp Computable.fst).mul
          (Computable.cond (hsgn.comp Computable.fst)
            (FreeGroup.computable_of.comp Computable.snd)
            (FreeGroup.computable_of.comp Computable.snd).inv)))
  have hcase1 : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦
      if p.2.2 then some (p.1.1 + 1, p.1.2)
      else match p.1.1 with | 0 => none | k + 1 => some (k, p.1.2) := by
    have hplus := Computable.option_some.comp ((Primrec.succ.to_comp.comp hk).pair hacc)
    have hpred : Computable fun p : (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦
        match p.1.1 with | 0 => none | k + 1 => some (k, p.1.2) :=
      (Computable.cond (Computable.computablePred_eq hk (Computable.const 0)).decide
        (Computable.const none)
        (Computable.option_some.comp ((Primrec.pred.to_comp.comp hk).pair hacc))).of_eq fun p ↦ by
          cases p.1.1 <;> simp
    exact (Computable.cond hsgn hplus hpred).of_eq fun p ↦ by cases p.2.2 <;> rfl
  refine (Computable.cond (Computable.computablePred_eq hi (Computable.const 0)).decide hcase0
    (Computable.cond (Computable.computablePred_eq hi (Computable.const 1)).decide hcase1
      (Computable.const none))).of_eq fun p ↦ ?_
  rcases p with ⟨st, i, sgn⟩; fin_cases i <;> rfl

private lemma computable_conjDecode (isOdd : Bool) : Computable (conjDecode isOdd) := by
  have hstep : Computable fun q :
      FreeGroup (Fin 3) × Option (ℕ × FreeGroup ℕ) × (Fin 3 × Bool) ↦
      q.2.1.bind fun s ↦ scanLetter isOdd s q.2.2 :=
    Computable.option_bind (Computable.fst.comp Computable.snd)
      ((computable_scanLetter isOdd).comp
        (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂
  have hfold : Computable fun v : FreeGroup (Fin 3) ↦
      scanList isOdd (some (0, 1)) v.primToWord :=
    Computable.list_foldl FreeGroup.computable_primToWord
      (Computable.const (some (0, (1 : FreeGroup ℕ)))) hstep.to₂
  have hout : Computable₂ fun (_ : FreeGroup (Fin 3)) (s : ℕ × FreeGroup ℕ) ↦
      if s.1 = 0 then some s.2 else none :=
    Computable₂.mk <| (Computable.cond
        (Computable.computablePred_eq
          (Computable.fst.comp Computable.snd) (Computable.const 0)).decide
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const none)).of_eq fun q ↦ by by_cases h : q.2.1 = 0 <;> simp [h]
  refine (Computable.option_bind hfold hout).of_eq fun v ↦ ?_
  dsimp only [conjDecode]
  cases scanList isOdd (some (0, 1)) v.primToWord with
  | none => rfl
  | some s => rcases s with ⟨k, w⟩; cases k <;> rfl

/-- `oddDecode` is computable. -/
theorem computable_oddDecode : Computable oddDecode := computable_conjDecode true

/-- `evenDecode` is computable. -/
theorem computable_evenDecode : Computable evenDecode := computable_conjDecode false

end ConjugateSubgroups

/-! ### 2. Center of Free Groups and Products -/

section CenterHelpers

private lemma mulEquiv_map_center {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext y; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ z ↦ by subst hxy; simpa [map_mul] using congrArg e (hx (e.symm z)),
    fun hy ↦ ⟨e.symm y, fun g ↦ e.injective (by simpa [map_mul] using hy (e g)),
      e.apply_symm_apply y⟩⟩

private lemma mul_inv_eq_of_mem_center {G : Type*} [Group G] {g₁ g₂ a₁ a₂ : G}
    (h₂ : g₂ * a₂⁻¹ ∈ Subgroup.center G) :
    (g₁ * g₂) * (a₁ * a₂)⁻¹ = (g₁ * a₁⁻¹) * (g₂ * a₂⁻¹) := by
  have hc := Subgroup.mem_center_iff.mp h₂ a₁
  calc (g₁ * g₂) * (a₁ * a₂)⁻¹
      = g₁ * a₁⁻¹ * (a₁ * (g₂ * a₂⁻¹)) * a₁⁻¹ := by simp [mul_inv_rev, mul_assoc]
    _ = g₁ * a₁⁻¹ * ((g₂ * a₂⁻¹) * a₁) * a₁⁻¹ := by rw [hc]
    _ = (g₁ * a₁⁻¹) * (g₂ * a₂⁻¹) := by simp [mul_assoc]

private lemma inv_mul_eq_of_mem_center {G : Type*} [Group G] {g a : G}
    (h : g * a⁻¹ ∈ Subgroup.center G) : g⁻¹ * a = (g * a⁻¹)⁻¹ := by
  have hc := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ h) a
  calc g⁻¹ * a = a⁻¹ * (g * a⁻¹)⁻¹ * a := by simp [mul_inv_rev]
    _ = a⁻¹ * (a * (g * a⁻¹)⁻¹) := by rw [mul_assoc, ← hc]
    _ = (g * a⁻¹)⁻¹ := by simp

private lemma reduce_append_singleton_eq_nil_or_head {ι : Type*} [DecidableEq ι]
    (l : List (ι × Bool)) (c : ι × Bool) (hl : FreeGroup.IsReduced l) :
    ∀ a rest, l = a :: rest →
      FreeGroup.reduce (l ++ [c]) = [] ∨ (FreeGroup.reduce (l ++ [c])).head? = some a := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro a rest h; injection h with hxa hxs; subst hxa hxs
    cases xs with
    | nil =>
      change FreeGroup.reduce [x, c] = [] ∨ (FreeGroup.reduce [x, c]).head? = some x
      rw [FreeGroup.reduce.cons, show FreeGroup.reduce [c] = [c] from rfl]
      by_cases hxc : x.1 = c.1 ∧ x.2 = !c.2 <;> simp [hxc]
    | cons y ys =>
      have hred_y : FreeGroup.IsReduced (y :: ys) := (List.isChain_cons_cons.mp hl).2
      have hxy : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := fun ⟨h1, h2⟩ ↦ by
        have h3 := (List.isChain_cons_cons.mp hl).1 h1
        rw [h2] at h3; exact Bool.not_ne_self y.2 h3
      rw [List.cons_append, FreeGroup.reduce.cons]
      rcases ih hred_y y ys rfl with hnil | hhd
      · rw [hnil]; exact Or.inr rfl
      · cases hred : FreeGroup.reduce ((y :: ys) ++ [c]) with
        | nil => exact Or.inr rfl
        | cons u us =>
          rw [hred] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd; simp [hxy]

private lemma center_freeGroup_fin3_eq_bot : Subgroup.center (FreeGroup (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]; by_contra hne
  cases hw : x.toWord with
  | nil => exact hne (FreeGroup.toWord_eq_nil_iff.mp hw)
  | cons a rest =>
    have hred : FreeGroup.IsReduced (a :: rest) := hw ▸ FreeGroup.isReduced_toWord
    let j : Fin 3 := if a.1 = 0 then 1 else 0
    have hjne : a.1 ≠ j := by dsimp only [j]; split_ifs with h0 <;> [ (rw [h0]; decide); exact h0 ]
    have hcomm := Subgroup.mem_center_iff.mp hx (FreeGroup.of j)
    have h1 : (FreeGroup.of j * x).toWord.head? = some (j, true) := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hw]
      change (FreeGroup.reduce ((j, true) :: a :: rest)).head? = some (j, true)
      rw [FreeGroup.reduce.cons, FreeGroup.isReduced_iff_reduce_eq.mp hred]
      have hne' : j ≠ a.1 := hjne.symm
      simp [hne']
    rw [hcomm, FreeGroup.toWord_mul, FreeGroup.toWord_of, hw] at h1
    rcases reduce_append_singleton_eq_nil_or_head (a :: rest) (j, true) hred a rest rfl with
      hnil | hhd
    · rw [hnil] at h1; cases h1
    · rw [hhd] at h1; simp only [Option.some.injEq] at h1
      exact hjne (congrArg Prod.fst h1)

end CenterHelpers

/-! ### 3. 4-Generator HNN Embedding for Presentations over `ℕ` -/

section NatCase

private lemma exists_fin_four_embedding_preserving_center_nat
    (rels : Set (FreeGroup ℕ))
    (hWP : PresentedGroup.HasSolvableWordProblem rels)
    (hCenter : ComputablePred fun w : FreeGroup ℕ ↦
      PresentedGroup.mk rels w ∈ Subgroup.center (PresentedGroup rels)) :
    ∃ (rels₁ : Set (FreeGroup (Fin 4)))
      (φ : FreeGroup ℕ →* FreeGroup (Fin 4))
      (ι : PresentedGroup rels →* PresentedGroup rels₁),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup ℕ,
        ι (PresentedGroup.mk rels w) = PresentedGroup.mk rels₁ (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup rels₁) ∧
      PresentedGroup.HasSolvableWordProblem rels₁ := by
  let G := PresentedGroup rels
  let G₀ := G × FreeGroup (Fin 3)
  let A : Subgroup G₀ :=
    { carrier := {p : G₀ | ∃ w : FreeGroup ℕ,
        p.2 = oddHom w ∧ p.1 * (PresentedGroup.mk rels w)⁻¹ ∈ Subgroup.center G}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨w₁, hv₁, h₁⟩ ⟨w₂, hv₂, h₂⟩
        dsimp only at hv₁ hv₂ h₁ h₂
        refine ⟨w₁ * w₂, by rw [map_mul, ← hv₁, ← hv₂]; rfl, ?_⟩
        change (g₁ * g₂) * (PresentedGroup.mk rels (w₁ * w₂))⁻¹ ∈ Subgroup.center G
        rw [map_mul, mul_inv_eq_of_mem_center h₂]; exact Subgroup.mul_mem _ h₁ h₂
      inv_mem' := by
        rintro ⟨g, v⟩ ⟨w, hv, h⟩
        dsimp only at hv h
        refine ⟨w⁻¹, by rw [map_inv, ← hv]; rfl, ?_⟩
        change g⁻¹ * (PresentedGroup.mk rels w⁻¹)⁻¹ ∈ Subgroup.center G
        rw [map_inv, inv_inv, inv_mul_eq_of_mem_center h]; exact Subgroup.inv_mem _ h }
  let B : Subgroup G₀ := (Subgroup.center G).prod evenHom.range
  have hA_decode : ∀ x : A, oddHom ((oddDecode x.val.2).getD 1) = x.val.2 ∧
      x.val.1 * (PresentedGroup.mk rels ((oddDecode x.val.2).getD 1))⁻¹ ∈ Subgroup.center G := by
    rintro ⟨⟨g, v⟩, ⟨w, hv, hw⟩⟩; dsimp only at hv hw
    change oddHom ((oddDecode v).getD 1) = v ∧
      g * (PresentedGroup.mk rels ((oddDecode v).getD 1))⁻¹ ∈ Subgroup.center G
    rw [hv]; simp [oddDecode_oddHom, hw]
  have hB_decode : ∀ y : B, evenHom ((evenDecode y.val.2).getD 1) = y.val.2 ∧
      y.val.1 ∈ Subgroup.center G := by
    rintro ⟨⟨g, v⟩, ⟨hg, ⟨w, hw⟩⟩⟩; dsimp only at hg hw
    change evenHom ((evenDecode v).getD 1) = v ∧ g ∈ Subgroup.center G
    rw [← hw]; exact ⟨by simp [evenDecode_evenHom], hg⟩
  let e : A ≃* B :=
    { toFun := fun x ↦
        ⟨(x.val.1 * (PresentedGroup.mk rels ((oddDecode x.val.2).getD 1))⁻¹,
          evenHom ((oddDecode x.val.2).getD 1)), ⟨(hA_decode x).2, ⟨_, rfl⟩⟩⟩
      invFun := fun y ↦
        ⟨(y.val.1 * PresentedGroup.mk rels ((evenDecode y.val.2).getD 1),
          oddHom ((evenDecode y.val.2).getD 1)),
         ⟨(evenDecode y.val.2).getD 1, rfl, by simpa [mul_assoc] using (hB_decode y).2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, hv, _⟩⟩ ↦ by
        dsimp only at hv; ext <;> simp [hv, oddDecode_oddHom, evenDecode_evenHom, mul_assoc]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, hw⟩⟩⟩ ↦ by
        dsimp only at hw; ext <;> simp [← hw, oddDecode_oddHom, evenDecode_evenHom, mul_assoc]
      map_mul' := fun ⟨⟨g₁, v₁⟩, ⟨w₁, hv₁, h₁⟩⟩ ⟨⟨g₂, v₂⟩, ⟨w₂, hv₂, h₂⟩⟩ ↦ by
        dsimp only at hv₁ hv₂ h₁ h₂
        ext
        · change (g₁ * g₂) * (PresentedGroup.mk rels ((oddDecode (v₁ * v₂)).getD 1))⁻¹ =
            g₁ * (PresentedGroup.mk rels ((oddDecode v₁).getD 1))⁻¹ *
              (g₂ * (PresentedGroup.mk rels ((oddDecode v₂).getD 1))⁻¹)
          rw [hv₁, hv₂, ← map_mul, oddDecode_oddHom, oddDecode_oddHom, oddDecode_oddHom]
          simp only [Option.getD_some, map_mul]; exact mul_inv_eq_of_mem_center h₂
        · change evenHom ((oddDecode (v₁ * v₂)).getD 1) =
            evenHom ((oddDecode v₁).getD 1) * evenHom ((oddDecode v₂).getD 1)
          rw [hv₁, hv₂, ← map_mul, oddDecode_oddHom, oddDecode_oddHom, oddDecode_oddHom]
          simp [map_mul] }
  let G₁ := HNNExtension G₀ A B e
  -- Center preservation in G₁
  have hZG₀ : Subgroup.center G₀ =
      (Subgroup.center G).map (MonoidHom.inl G (FreeGroup (Fin 3))) := by
    rw [Subgroup.center_prod, center_freeGroup_fin3_eq_bot]
    ext ⟨g, v⟩; simp [Subgroup.mem_prod, Subgroup.mem_map, eq_comm]
  have hZA : Subgroup.center G₀ ≤ A := fun ⟨_, _⟩ hp ↦ by
    rw [hZG₀] at hp; rcases hp with ⟨z, hz, hEq⟩; cases hEq; exact ⟨1, by simp, by simpa using hz⟩
  have hZfix : ∀ (z : G₀) (hz : z ∈ Subgroup.center G₀), (e ⟨z, hZA hz⟩ : G₀) = z := by
    intro ⟨g, v⟩ hz; rw [hZG₀] at hz; rcases hz with ⟨_, _, hEq⟩
    have h1 : oddDecode (1 : FreeGroup (Fin 3)) = some 1 := by simpa using oddDecode_oddHom 1
    cases hEq
    change (g * (PresentedGroup.mk rels ((oddDecode (1 : FreeGroup (Fin 3))).getD 1))⁻¹,
      evenHom ((oddDecode (1 : FreeGroup (Fin 3))).getD 1)) = (g, 1)
    simp [h1]
  have hgap : ∃ g : G₀, ∀ x : G₀, x * g * x⁻¹ ∉ A ∧ x * g * x⁻¹ ∉ B := by
    let cCount : FreeGroup (Fin 3) →* Multiplicative ℤ :=
      FreeGroup.lift fun i : Fin 3 ↦ if i = 2 then Multiplicative.ofAdd 1 else 1
    have hc_conj : ∀ isOdd w, cCount (conjHom isOdd w) = 1 := fun isOdd w ↦
      DFunLike.congr_fun (by ext n; simp [conjHom, conjGen, cCount] : cCount.comp _ = 1) w
    refine ⟨(1, FreeGroup.of 2), fun ⟨xg, xv⟩ ↦ ?_⟩
    have hc_ne : cCount (xv * FreeGroup.of 2 * xv⁻¹) ≠ 1 := by
      have heq : cCount (xv * FreeGroup.of 2 * xv⁻¹) = Multiplicative.ofAdd 1 := by
        rw [map_mul, map_mul, map_inv, mul_comm (cCount xv * _), ← mul_assoc,
          mul_comm (cCount xv)⁻¹]
        simp [cCount]
      rw [heq]; decide
    refine ⟨fun ⟨w, hw, _⟩ ↦ hc_ne ?_, fun ⟨_, ⟨w, hw⟩⟩ ↦ hc_ne ?_⟩
    · have hv : xv * FreeGroup.of 2 * xv⁻¹ = oddHom w := hw
      rw [hv]; exact hc_conj true w
    · have hv : evenHom w = xv * FreeGroup.of 2 * xv⁻¹ := hw
      rw [← hv]; exact hc_conj false w
  have hZG₁ : Subgroup.center G₁ = (Subgroup.center G₀).map HNNExtension.of :=
    center_hnnExtension_eq_map_of A B e hZA hZfix hgap
  let ι₀ : G →* G₁ := HNNExtension.of.comp (MonoidHom.inl G (FreeGroup (Fin 3)))
  have hι₀_inj : Function.Injective ι₀ :=
    (HNNExtension.of_injective e).comp (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hZG₁_map : (Subgroup.center G).map ι₀ = Subgroup.center G₁ := by
    rw [hZG₁, hZG₀, Subgroup.map_map]
  -- 4-generator surjection ψ₄ : FreeGroup (Fin 4) →* G₁ and computable lift φ
  let ι₃₄ : FreeGroup (Fin 3) →* FreeGroup (Fin 4) := FreeGroup.map Fin.castSucc
  let ψ₄ : FreeGroup (Fin 4) →* G₁ :=
    FreeGroup.lift fun i : Fin 4 ↦ match i with
      | ⟨0, _⟩ => HNNExtension.of (1, FreeGroup.of 0)
      | ⟨1, _⟩ => HNNExtension.of (1, FreeGroup.of 1)
      | ⟨2, _⟩ => HNNExtension.of (1, FreeGroup.of 2)
      | ⟨3, _⟩ => HNNExtension.t
  have hψ₄_ι₃₄ : ∀ v : FreeGroup (Fin 3), ψ₄ (ι₃₄ v) = HNNExtension.of (1, v) := fun v ↦
    DFunLike.congr_fun
      (by ext j; fin_cases j <;> simp [ψ₄, ι₃₄] :
        ψ₄.comp ι₃₄ = HNNExtension.of.comp (MonoidHom.inr G (FreeGroup (Fin 3)))) v
  let φ : FreeGroup ℕ →* FreeGroup (Fin 4) :=
    FreeGroup.lift fun n ↦
      (FreeGroup.of (3 : Fin 4))⁻¹ * ι₃₄ (evenConj n) * FreeGroup.of (3 : Fin 4) *
        (ι₃₄ (oddConj n))⁻¹
  have hφ_comp : Computable φ := by
    have hι₃₄_comp : Computable ι₃₄ :=
      FreeGroup.computable_map (Primrec.dom_finite (Fin.castSucc : Fin 3 → Fin 4)).to_comp
    exact FreeGroup.computable_lift <|
      (((Computable.const (FreeGroup.of (3 : Fin 4))⁻¹).mul
          (hι₃₄_comp.comp (computable_conjGen false))).mul
        (Computable.const (FreeGroup.of (3 : Fin 4)))).mul
        (hι₃₄_comp.comp (computable_conjGen true)).inv
  have hψ₄_φ : ∀ w : FreeGroup ℕ, ψ₄ (φ w) = ι₀ (PresentedGroup.mk rels w) := fun w ↦ by
    have h : ψ₄.comp φ = ι₀.comp (PresentedGroup.mk rels) := by
      ext n
      simp only [MonoidHom.comp_apply, φ, FreeGroup.lift_apply_of, map_mul, map_inv, hψ₄_ι₃₄]
      rw [show ψ₄ (FreeGroup.of (3 : Fin 4)) = HNNExtension.t by simp [ψ₄]]
      let bElem : B := ⟨(1, evenConj n), ⟨Subgroup.one_mem _, ⟨FreeGroup.of n, by simp⟩⟩⟩
      have hesymm : (e.symm bElem : G₀) = (PresentedGroup.mk rels (FreeGroup.of n), oddConj n) := by
        have hd : evenDecode (evenConj n) = some (FreeGroup.of n) := by
          rw [← evenHom_of n, evenDecode_evenHom]
        change (1 * PresentedGroup.mk rels ((evenDecode (evenConj n)).getD 1),
          oddHom ((evenDecode (evenConj n)).getD 1)) = _; simp [hd]
      change HNNExtension.t⁻¹ * HNNExtension.of (bElem : G₀) * HNNExtension.t *
          (HNNExtension.of (1, oddConj n))⁻¹ = ι₀ (PresentedGroup.mk rels (FreeGroup.of n))
      rw [← HNNExtension.equiv_symm_eq_conj (φ := e) bElem, hesymm,
        show (PresentedGroup.mk rels (FreeGroup.of n), oddConj n) =
          (PresentedGroup.mk rels (FreeGroup.of n), (1 : FreeGroup (Fin 3))) *
            ((1 : G), oddConj n) by ext <;> simp, map_mul, mul_inv_cancel_right]; rfl
    exact DFunLike.congr_fun h w
  have hψ₄_surj : Function.Surjective ψ₄ := fun x ↦ by
    induction x using HNNExtension.induction_on with
    | of p =>
      rcases p with ⟨g, v⟩; obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective g
      refine ⟨φ w * ι₃₄ v, ?_⟩
      rw [map_mul, hψ₄_φ w, hψ₄_ι₃₄ v]
      change HNNExtension.of (PresentedGroup.mk rels w, 1) * HNNExtension.of (1, v) = _
      rw [← map_mul]; congr 1; exact Prod.ext ((mul_one _).trans hw) (one_mul v)
    | t => exact ⟨FreeGroup.of 3, by simp [ψ₄]⟩
    | mul _ _ ihx ihy =>
      obtain ⟨ux, rfl⟩ := ihx; obtain ⟨uy, rfl⟩ := ihy; exact ⟨ux * uy, map_mul _ _ _⟩
    | inv _ ihx => obtain ⟨ux, rfl⟩ := ihx; exact ⟨ux⁻¹, map_inv _ _⟩
  let φG₀ : FreeGroup ℕ →* G₀ :=
    FreeGroup.lift fun n : ℕ ↦
      if h : n < 3 then (1, FreeGroup.of ⟨n, h⟩)
      else (PresentedGroup.mk rels (FreeGroup.of (n - 3)), 1)
  let projL : FreeGroup ℕ →* FreeGroup ℕ :=
    FreeGroup.lift fun n : ℕ ↦ if n < 3 then 1 else FreeGroup.of (n - 3)
  let projR : FreeGroup ℕ →* FreeGroup (Fin 3) :=
    FreeGroup.lift fun n : ℕ ↦ if h : n < 3 then FreeGroup.of ⟨n, h⟩ else 1
  have hφG₀_eq : ∀ w : FreeGroup ℕ, φG₀ w = (PresentedGroup.mk rels (projL w), projR w) :=
    fun w ↦ DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun n ↦ by
      rw [MonoidHom.prod_apply]; by_cases h : n < 3 <;> simp [φG₀, projL, projR, h] :
        φG₀ = MonoidHom.prod ((PresentedGroup.mk rels).comp projL) projR) w
  have hprojL_comp : Computable projL := FreeGroup.computable_lift <|
    (Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const 3))
      (Computable.const 1) (FreeGroup.computable_of.comp (Primrec.nat_sub.to_comp.comp
        Computable.id (Computable.const 3)))).of_eq fun n ↦ by by_cases h : n < 3 <;> simp [h]
  have hprojR_comp : Computable projR := FreeGroup.computable_lift <|
    (Computable.cond (Computable.computablePred_eq Computable.id (Computable.const 0)).decide
      (Computable.const (FreeGroup.of (0 : Fin 3)))
      (Computable.cond (Computable.computablePred_eq Computable.id (Computable.const 1)).decide
        (Computable.const (FreeGroup.of (1 : Fin 3)))
        (Computable.cond (Computable.computablePred_eq Computable.id (Computable.const 2)).decide
          (Computable.const (FreeGroup.of (2 : Fin 3))) (Computable.const 1)))).of_eq fun n ↦ by
            match n with
            | 0 | 1 | 2 => rfl
            | m + 3 =>
              simp [show ¬ (m + 3 = 1) by omega, show ¬ (m + 3 = 2) by omega,
                show ¬ (m + 3 < 3) by omega]
  let shiftL : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.map (· + 3)
  let embedR : FreeGroup (Fin 3) →* FreeGroup ℕ := FreeGroup.map Fin.val
  have hshiftL_comp : Computable shiftL :=
    FreeGroup.computable_map (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3))
  have hembedR_comp : Computable embedR :=
    FreeGroup.computable_map (Primrec.dom_finite (Fin.val : Fin 3 → ℕ)).to_comp
  have hφG₀_shiftL : ∀ u : FreeGroup ℕ, φG₀ (shiftL u) = (PresentedGroup.mk rels u, 1) := fun u ↦
    DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun n ↦ by
      have hlt : ¬ (n + 3 < 3) := by omega
      simp [φG₀, shiftL, hlt] :
        φG₀.comp shiftL = (MonoidHom.inl G (FreeGroup (Fin 3))).comp (PresentedGroup.mk rels)) u
  have hφG₀_embedR : ∀ v : FreeGroup (Fin 3), φG₀ (embedR v) = (1, v) := fun v ↦
    DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun j ↦ by simp [φG₀, embedR, j.isLt]; rfl :
      φG₀.comp embedR = MonoidHom.inr G (FreeGroup (Fin 3))) v
  have hWP₀ : ComputablePred fun w : FreeGroup ℕ ↦ φG₀ w = 1 :=
    ((ComputablePred.computable_of_manyOneReducible ⟨projL, hprojL_comp, fun _ ↦ Iff.rfl⟩
        (PresentedGroup.hasSolvableWordProblem_iff.mp hWP)).and
      (Computable.computablePred_eq hprojR_comp (Computable.const 1))).of_eq fun w ↦ by
        rw [hφG₀_eq w, Prod.mk_eq_one]
  have hA_pred : ComputablePred fun w : FreeGroup ℕ ↦ φG₀ w ∈ A := by
    let qA : FreeGroup ℕ → FreeGroup ℕ → Prop := fun w u ↦
      PresentedGroup.mk rels (projL w * u⁻¹) ∈ Subgroup.center G
    have hmatch : ComputablePred fun q : FreeGroup ℕ × FreeGroup ℕ ↦ qA q.1 q.2 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun q ↦ projL q.1 * q.2⁻¹,
          (hprojL_comp.comp Computable.fst).mul Computable.snd.inv, fun _ ↦ Iff.rfl⟩ hCenter
    refine (ComputablePred.exists_eq_some_and (q := qA) (computable_oddDecode.comp hprojR_comp)
      hmatch).of_eq fun w ↦ ?_
    rw [hφG₀_eq w]
    exact ⟨fun ⟨u, hdec, hmem⟩ ↦
        ⟨u, (oddHom_eq_of_oddDecode_eq_some hdec).symm, by simpa [qA, map_mul, map_inv] using hmem⟩,
      fun ⟨u, hu, hmem⟩ ↦ by
        dsimp only at hu hmem
        exact ⟨u, by rw [hu, oddDecode_oddHom], by simpa [qA, map_mul, map_inv] using hmem⟩⟩
  have hB_pred : ComputablePred fun w : FreeGroup ℕ ↦ φG₀ w ∈ B := by
    have h1 : ComputablePred fun w : FreeGroup ℕ ↦
        PresentedGroup.mk rels (projL w) ∈ Subgroup.center G :=
      ComputablePred.computable_of_manyOneReducible ⟨projL, hprojL_comp, fun _ ↦ Iff.rfl⟩ hCenter
    have htrue : ComputablePred fun _ : FreeGroup ℕ × FreeGroup ℕ ↦ True :=
      (Computable.computablePred (p := fun _ : FreeGroup ℕ × FreeGroup ℕ ↦ True)
        (Computable.const true)).of_eq fun _ ↦ by simp
    have h2 : ComputablePred fun w : FreeGroup ℕ ↦ projR w ∈ evenHom.range :=
      (ComputablePred.exists_eq_some_and (q := fun _ _ ↦ True)
        (computable_evenDecode.comp hprojR_comp) htrue).of_eq fun w ↦ by
          simp only [and_true, ← Option.isSome_iff_exists, ← mem_evenHom_range_iff]
    exact (h1.and h2).of_eq fun w ↦ by rw [hφG₀_eq w]; rfl
  let fA : FreeGroup ℕ → FreeGroup ℕ := fun w ↦
    let u := (oddDecode (projR w)).getD 1; shiftL (projL w * u⁻¹) * embedR (evenHom u)
  let fB : FreeGroup ℕ → FreeGroup ℕ := fun w ↦
    let u := (evenDecode (projR w)).getD 1; shiftL (projL w * u) * embedR (oddHom u)
  have hfA : Computable fA := by
    have hu := Computable.option_getD (computable_oddDecode.comp hprojR_comp) (Computable.const 1)
    exact (hshiftL_comp.comp (hprojL_comp.mul hu.inv)).mul
      (hembedR_comp.comp (computable_evenHom.comp hu))
  have hfB : Computable fB := by
    have hu := Computable.option_getD (computable_evenDecode.comp hprojR_comp) (Computable.const 1)
    exact (hshiftL_comp.comp (hprojL_comp.mul hu)).mul
      (hembedR_comp.comp (computable_oddHom.comp hu))
  have hspecA : ∀ (w : FreeGroup ℕ) (h : φG₀ w ∈ A), φG₀ (fA w) = (e ⟨φG₀ w, h⟩ : G₀) := by
    intro w h; dsimp only [fA]
    rw [map_mul, hφG₀_shiftL, hφG₀_embedR, Prod.mk_mul_mk, mul_one, one_mul]
    change (PresentedGroup.mk rels (projL w * ((oddDecode (projR w)).getD 1)⁻¹),
      evenHom ((oddDecode (projR w)).getD 1)) =
      ((φG₀ w).1 * (PresentedGroup.mk rels ((oddDecode (φG₀ w).2).getD 1))⁻¹,
      evenHom ((oddDecode (φG₀ w).2).getD 1))
    rw [hφG₀_eq w]; simp [map_mul, map_inv]
  have hspecB : ∀ (w : FreeGroup ℕ) (h : φG₀ w ∈ B), φG₀ (fB w) = (e.symm ⟨φG₀ w, h⟩ : G₀) := by
    intro w h; dsimp only [fB]
    rw [map_mul, hφG₀_shiftL, hφG₀_embedR, Prod.mk_mul_mk, mul_one, one_mul]
    change (PresentedGroup.mk rels (projL w * (evenDecode (projR w)).getD 1),
      oddHom ((evenDecode (projR w)).getD 1)) =
      ((φG₀ w).1 * PresentedGroup.mk rels ((evenDecode (φG₀ w).2).getD 1),
      oddHom ((evenDecode (φG₀ w).2).getD 1))
    rw [hφG₀_eq w]; simp [map_mul]
  have hHNN_WP := computablePred_hnnWordHom_eq_one φG₀ A B e hWP₀ hA_pred hB_pred
    fA fB hfA hfB hspecA hspecB
  let lift4 : FreeGroup (Fin 4) →* FreeGroup (Option ℕ) :=
    FreeGroup.lift fun i : Fin 4 ↦ match i with
      | ⟨0, _⟩ => FreeGroup.of (some 0) | ⟨1, _⟩ => FreeGroup.of (some 1)
      | ⟨2, _⟩ => FreeGroup.of (some 2) | ⟨3, _⟩ => FreeGroup.of none
  have hlift4_eq : ∀ u : FreeGroup (Fin 4), hnnWordHom φG₀ e (lift4 u) = ψ₄ u := fun u ↦
    DFunLike.congr_fun
      (by ext i; fin_cases i <;> simp [lift4, ψ₄, φG₀] : (hnnWordHom φG₀ e).comp lift4 = ψ₄) u
  have hψ₄_WP : ComputablePred fun u : FreeGroup (Fin 4) ↦ ψ₄ u = 1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨lift4, FreeGroup.computable_lift (Primrec.dom_finite _).to_comp,
        fun u ↦ by rw [hlift4_eq u]⟩ hHNN_WP
  -- Package G₁ as PresentedGroup rels₁ with rels₁ := ψ₄.ker
  let rels₁ : Set (FreeGroup (Fin 4)) := (ψ₄.ker : Set (FreeGroup (Fin 4)))
  let qEquiv : PresentedGroup rels₁ ≃* G₁ :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.normalClosure_eq_self ψ₄.ker)).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ₄ hψ₄_surj)
  have hqEquiv_mk : ∀ u : FreeGroup (Fin 4), qEquiv (PresentedGroup.mk rels₁ u) = ψ₄ u := fun _ ↦
    rfl
  let ι : G →* PresentedGroup rels₁ := qEquiv.symm.toMonoidHom.comp ι₀
  refine ⟨rels₁, φ, ι, hφ_comp, qEquiv.symm.injective.comp hι₀_inj, ?_, ?_, ?_⟩
  · intro w
    change qEquiv.symm (ι₀ (PresentedGroup.mk rels w)) = PresentedGroup.mk rels₁ (φ w)
    rw [← hψ₄_φ w, ← hqEquiv_mk (φ w), MulEquiv.symm_apply_apply]
  · change (Subgroup.center G).map (qEquiv.symm.toMonoidHom.comp ι₀) =
      Subgroup.center (PresentedGroup rels₁)
    rw [← Subgroup.map_map, hZG₁_map]; exact mulEquiv_map_center qEquiv.symm
  · exact PresentedGroup.hasSolvableWordProblem_iff.mpr <| hψ₄_WP.of_eq fun u ↦ by
      rw [← hqEquiv_mk u]; exact map_eq_one_iff qEquiv.toMonoidHom qEquiv.injective

end NatCase

/-! ### 4. Ould Houcine's Theorem I: Reduction from Any `[Primcodable α]` to `Fin 4` -/

section MainTheorem

/-- **Ould Houcine's Center-Preserving Reduction to 4-Generator Groups** (Theorem I of
Ould Houcine, *Embeddings in finitely presented groups which preserve the center*, J. Algebra 307
(2007), 1--23): every group `PresentedGroup rels` over a `[Primcodable α]` generator alphabet with
solvable word problem and decidable center embeds computably into a 4-generator presented group
`PresentedGroup rels₁` with solvable word problem whose center is precisely the image of
`Subgroup.center (PresentedGroup rels)`. -/
theorem exists_fin_four_embedding_preserving_center
    {α : Type u} [Primcodable α] (rels : Set (FreeGroup α))
    (hWP : PresentedGroup.HasSolvableWordProblem rels)
    (hCenter : ComputablePred fun w : FreeGroup α ↦
      PresentedGroup.mk rels w ∈ Subgroup.center (PresentedGroup rels)) :
    ∃ (rels₁ : Set (FreeGroup (Fin 4)))
      (φ : FreeGroup α →* FreeGroup (Fin 4))
      (ι : PresentedGroup rels →* PresentedGroup rels₁),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup α,
        ι (PresentedGroup.mk rels w) = PresentedGroup.mk rels₁ (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup rels₁) ∧
      PresentedGroup.HasSolvableWordProblem rels₁ := by
  let encHom : FreeGroup α →* FreeGroup ℕ := FreeGroup.map (Encodable.encode : α → ℕ)
  let ret : FreeGroup ℕ →* FreeGroup α :=
    FreeGroup.lift fun n : ℕ ↦ match Encodable.decode (α := α) n with
      | some a => FreeGroup.of a | none => 1
  have henc_comp : Computable encHom := FreeGroup.computable_map Primrec.encode.to_comp
  have hret_comp : Computable ret := FreeGroup.computable_lift <|
    (Computable.option_casesOn Primrec.decode.to_comp (Computable.const 1)
      (FreeGroup.computable_of.comp Computable.snd).to₂).of_eq fun n ↦ by
        cases Encodable.decode (α := α) n <;> rfl
  have hret_enc : ∀ w : FreeGroup α, ret (encHom w) = w := fun w ↦
    DFunLike.congr_fun
      (by ext a; simp [ret, encHom, Encodable.encodek] : ret.comp encHom = MonoidHom.id _) w
  let relsNat : Set (FreeGroup ℕ) :=
    (encHom '' rels) ∪ Set.range fun n : ℕ ↦ FreeGroup.of n * (encHom (ret (FreeGroup.of n)))⁻¹
  let toNat : PresentedGroup rels →* PresentedGroup relsNat :=
    QuotientGroup.lift (Subgroup.normalClosure rels) ((PresentedGroup.mk relsNat).comp encHom) <|
      Subgroup.normalClosure_le_normal fun r hr ↦
        PresentedGroup.one_of_mem (Or.inl ⟨r, hr, rfl⟩)
  let ofNat : PresentedGroup relsNat →* PresentedGroup rels :=
    QuotientGroup.lift (Subgroup.normalClosure relsNat) ((PresentedGroup.mk rels).comp ret) <|
      Subgroup.normalClosure_le_normal fun w hw ↦ by
        rcases hw with ⟨r, hr, rfl⟩ | ⟨n, rfl⟩
        · change PresentedGroup.mk rels (ret (encHom r)) = 1
          rw [hret_enc r]; exact PresentedGroup.one_of_mem hr
        · change PresentedGroup.mk rels
            (ret (FreeGroup.of n * (encHom (ret (FreeGroup.of n)))⁻¹)) = 1
          rw [map_mul, map_inv, hret_enc, mul_inv_cancel, map_one]
  let eNat : PresentedGroup rels ≃* PresentedGroup relsNat :=
    { toFun := toNat
      invFun := ofNat
      left_inv := fun x ↦ by
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
        change PresentedGroup.mk rels (ret (encHom w)) = PresentedGroup.mk rels w
        rw [hret_enc w]
      right_inv := fun y ↦ by
        have hcomp : (toNat.comp ofNat).comp (PresentedGroup.mk relsNat) =
            PresentedGroup.mk relsNat := by
          ext n
          have hrel := PresentedGroup.one_of_mem (rels := relsNat) (Or.inr ⟨n, rfl⟩)
          rw [map_mul, map_inv, mul_inv_eq_one] at hrel; exact hrel.symm
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y; exact DFunLike.congr_fun hcomp u
      map_mul' := toNat.map_mul }
  have hWP_nat : PresentedGroup.HasSolvableWordProblem relsNat :=
    PresentedGroup.hasSolvableWordProblem_iff.mpr <|
      ComputablePred.computable_of_manyOneReducible
        ⟨ret, hret_comp, fun u ↦ (map_eq_one_iff eNat.symm.toMonoidHom eNat.symm.injective).symm⟩
        (PresentedGroup.hasSolvableWordProblem_iff.mp hWP)
  have hCenter_nat : ComputablePred fun u : FreeGroup ℕ ↦
      PresentedGroup.mk relsNat u ∈ Subgroup.center (PresentedGroup relsNat) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨ret, hret_comp, fun u ↦ by
        change _ ↔ eNat.symm (PresentedGroup.mk relsNat u) ∈ _
        rw [← mulEquiv_map_center eNat.symm, Subgroup.mem_map_equiv]; simp⟩ hCenter
  obtain ⟨rels₁, φNat, ιNat, hφNat_comp, hιNat_inj, hcommNat, hZNat, hWP₁⟩ :=
    exists_fin_four_embedding_preserving_center_nat relsNat hWP_nat hCenter_nat
  exact ⟨rels₁, φNat.comp encHom, ιNat.comp eNat.toMonoidHom,
    hφNat_comp.comp henc_comp, hιNat_inj.comp eNat.injective, fun w ↦ hcommNat (encHom w),
    by rw [← Subgroup.map_map, mulEquiv_map_center eNat, hZNat], hWP₁⟩

end MainTheorem

end PaperLib.ClaphamEmbedding

end
