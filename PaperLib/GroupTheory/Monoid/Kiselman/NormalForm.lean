module

public import PaperLib.GroupTheory.Monoid.Kiselman.Basic
public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import Mathlib.Data.Finset.Sort

/-!
# Convergent Deletion Rewriting, Canonical Words, and Content in Kiselman Monoids

Convergence of the Kudryavtseva–Mazorchuk right/left deletion string rewriting system on
`FreeMonoid α` for an arbitrary linearly ordered alphabet `α`, normal-form theory of canonical
words, unique minimal-length representatives, scattered-subword bounds, the content homomorphism to
`(Finset α, ∪)`, injectivity of functorial maps along order embeddings, parabolic submonoid
isomorphisms, and canonical-word symmetry under order reversal.

## Main declarations

* `PaperLib.KiselmanMonoid.RightDelRule`, `PaperLib.KiselmanMonoid.LeftDelRule`,
  `PaperLib.KiselmanMonoid.StepRule`, `PaperLib.KiselmanMonoid.RightStep`,
  `PaperLib.KiselmanMonoid.LeftStep`, `PaperLib.KiselmanMonoid.Step`,
  `PaperLib.KiselmanMonoid.StepsTo`, `PaperLib.KiselmanMonoid.IsCanonicalWord`,
  `PaperLib.KiselmanMonoid.equivClass`.
* `PaperLib.KiselmanMonoid.isCanonicalWord_iff_isRewriteIrreducible`,
  `PaperLib.KiselmanMonoid.isLengthReducing_stepRule`,
  `PaperLib.KiselmanMonoid.isTerminatingSystem_stepRule`,
  `PaperLib.KiselmanMonoid.isLocallyConfluentSystem_stepRule`,
  `PaperLib.KiselmanMonoid.isConvergentSystem_stepRule`,
  `PaperLib.KiselmanMonoid.conGen_stepRule_eq`,
  `PaperLib.KiselmanMonoid.mk_eq_mk_iff_thueEquiv`.
* `PaperLib.KiselmanMonoid.can`, `PaperLib.KiselmanMonoid.toCanonicalWord`,
  `PaperLib.KiselmanMonoid.canonicalEquiv`,
  `PaperLib.KiselmanMonoid.existsUnique_minimal_length_mem_equivClass`,
  `PaperLib.KiselmanMonoid.can_sublist`.
* `PaperLib.KiselmanMonoid.content`, `PaperLib.KiselmanMonoid.mapEmb_injective`,
  `PaperLib.KiselmanMonoid.mem_closure_image_of_iff`,
  `PaperLib.KiselmanMonoid.submonoidClosureEquiv`,
  `PaperLib.KiselmanMonoid.finsetClosureEquiv`,
  `PaperLib.KiselmanMonoid.isCanonicalWord_map_orderDual_iff`,
  `PaperLib.KiselmanMonoid.isCanonicalWord_map_finRev_iff`.

## References

* C. O. Kiselman, *A semigroup of operators in convexity theory*, Trans. Amer. Math. Soc. 354
  (2002), 2035–2053, doi:10.1090/s0002-9947-02-02915-x.
* G. Kudryavtseva and V. Mazorchuk, *On Kiselman's semigroup*, Yokohama Math. J. 55 (2009),
  21–46.
* D. F. Holt, S. Rees, and C. E. Röver, *Groups, Languages and Automata*, London Mathematical
  Society Student Texts 88, Cambridge University Press, 2017, doi:10.1017/9781316588246.
* Luka Andrenšek, *Zero Cancellation and Equation Structure in Kiselman's Semigroup*,
  arXiv:2604.22007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.KiselmanMonoid

open scoped List

universe u v

/-! ### Section 1: Deletion Rewriting Rules & Canonical Words -/

section RuleDefs
variable (α : Type u) [LinearOrder α]

/-- Right-deletion rule `i * s * i → i * s` on `FreeMonoid α` when every letter in `s` is `< i`. -/
@[expose]
def RightDelRule (l r : FreeMonoid α) : Prop :=
  ∃ (i : α) (s : FreeMonoid α), (∀ k ∈ s.toList, k < i) ∧
    l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = FreeMonoid.of i * s

/-- Left-deletion rule `i * s * i → s * i` on `FreeMonoid α` when every letter in `s` is `> i`. -/
@[expose]
def LeftDelRule (l r : FreeMonoid α) : Prop :=
  ∃ (i : α) (s : FreeMonoid α), (∀ j ∈ s.toList, i < j) ∧
    l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = s * FreeMonoid.of i

/-- Combined Kiselman deletion rule relation `RightDelRule α ∪ LeftDelRule α` on `FreeMonoid α`. -/
@[expose]
def StepRule (l r : FreeMonoid α) : Prop := RightDelRule α l r ∨ LeftDelRule α l r

/-- Single-step right deletion `u →_R v` on `FreeMonoid α`. -/
@[expose]
def RightStep : FreeMonoid α → FreeMonoid α → Prop :=
  PaperLib.FreeMonoid.RewriteStep (RightDelRule α)

/-- Single-step left deletion `u →_L v` on `FreeMonoid α`. -/
@[expose]
def LeftStep : FreeMonoid α → FreeMonoid α → Prop :=
  PaperLib.FreeMonoid.RewriteStep (LeftDelRule α)

/-- Single-step Kiselman deletion `u → v` on `FreeMonoid α`. -/
@[expose]
def Step : FreeMonoid α → FreeMonoid α → Prop := PaperLib.FreeMonoid.RewriteStep (StepRule α)

/-- Multi-step Kiselman deletion derivation `u →^* v` on `FreeMonoid α`. -/
@[expose]
def StepsTo : FreeMonoid α → FreeMonoid α → Prop := PaperLib.FreeMonoid.RewritesTo (StepRule α)
end RuleDefs

section RewritingAndCanonicalWords
variable {α : Type u} [LinearOrder α]

/-- Definitional unfolding of `KiselmanMonoid.RightDelRule`. -/
theorem rightDelRule_def (l r : FreeMonoid α) :
    RightDelRule α l r = ∃ (i : α) (s : FreeMonoid α), (∀ k ∈ s.toList, k < i) ∧
      l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = FreeMonoid.of i * s := rfl

/-- Characterization of `KiselmanMonoid.RightDelRule`. -/
@[grind =] theorem rightDelRule_iff {l r : FreeMonoid α} :
    RightDelRule α l r ↔ ∃ (i : α) (s : FreeMonoid α), (∀ k ∈ s.toList, k < i) ∧
      l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = FreeMonoid.of i * s := Iff.rfl

/-- Definitional unfolding of `KiselmanMonoid.LeftDelRule`. -/
theorem leftDelRule_def (l r : FreeMonoid α) :
    LeftDelRule α l r = ∃ (i : α) (s : FreeMonoid α), (∀ j ∈ s.toList, i < j) ∧
      l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = s * FreeMonoid.of i := rfl

/-- Characterization of `KiselmanMonoid.LeftDelRule`. -/
@[grind =] theorem leftDelRule_iff {l r : FreeMonoid α} :
    LeftDelRule α l r ↔ ∃ (i : α) (s : FreeMonoid α), (∀ j ∈ s.toList, i < j) ∧
      l = FreeMonoid.of i * s * FreeMonoid.of i ∧ r = s * FreeMonoid.of i := Iff.rfl

/-- Definitional unfolding of `KiselmanMonoid.StepRule`. -/
theorem stepRule_def (l r : FreeMonoid α) :
    StepRule α l r = (RightDelRule α l r ∨ LeftDelRule α l r) := rfl

/-- Characterization of `KiselmanMonoid.StepRule`. -/
@[grind =] theorem stepRule_iff {l r : FreeMonoid α} :
    StepRule α l r ↔ RightDelRule α l r ∨ LeftDelRule α l r := Iff.rfl

/-- Definitional unfolding of `KiselmanMonoid.RightStep`. -/
theorem rightStep_def : RightStep α = PaperLib.FreeMonoid.RewriteStep (RightDelRule α) := rfl

/-- Definitional unfolding of `KiselmanMonoid.LeftStep`. -/
theorem leftStep_def : LeftStep α = PaperLib.FreeMonoid.RewriteStep (LeftDelRule α) := rfl

/-- Definitional unfolding of `KiselmanMonoid.Step`. -/
theorem step_def : Step α = PaperLib.FreeMonoid.RewriteStep (StepRule α) := rfl

/-- Definitional unfolding of `KiselmanMonoid.StepsTo`. -/
theorem stepsTo_def : StepsTo α = PaperLib.FreeMonoid.RewritesTo (StepRule α) := rfl

/-- Every single-step Kiselman deletion is either a right deletion or a left deletion. -/
theorem step_iff_rightStep_or_leftStep {u v : FreeMonoid α} :
    Step α u v ↔ RightStep α u v ∨ LeftStep α u v := by
  simp only [step_def, rightStep_def, leftStep_def, PaperLib.FreeMonoid.rewriteStep_iff,
    stepRule_iff]
  exact ⟨fun ⟨p, q, l, r, hlr, hu, hv⟩ ↦
      hlr.elim (fun h ↦ .inl ⟨p, q, l, r, h, hu, hv⟩) (fun h ↦ .inr ⟨p, q, l, r, h, hu, hv⟩),
    fun h ↦ h.elim (fun ⟨p, q, l, r, hlr, hu, hv⟩ ↦ ⟨p, q, l, r, .inl hlr, hu, hv⟩)
      (fun ⟨p, q, l, r, hlr, hu, hv⟩ ↦ ⟨p, q, l, r, .inr hlr, hu, hv⟩)⟩

/-- Explicit word-context characterization of a right deletion `RightStep α u v`. -/
theorem rightStep_iff {u v : FreeMonoid α} :
    RightStep α u v ↔ ∃ (i : α) (p s q : FreeMonoid α), (∀ k ∈ s.toList, k < i) ∧
      u = p * (FreeMonoid.of i * s * FreeMonoid.of i) * q ∧
      v = p * (FreeMonoid.of i * s) * q := by
  simp only [rightStep_def, PaperLib.FreeMonoid.rewriteStep_iff, rightDelRule_iff]
  exact ⟨by rintro ⟨p, q, _, _, ⟨i, s, hs, rfl, rfl⟩, rfl, rfl⟩; exact ⟨i, p, s, q, hs, rfl, rfl⟩,
    by rintro ⟨i, p, s, q, hs, rfl, rfl⟩; exact ⟨p, q, _, _, ⟨i, s, hs, rfl, rfl⟩, rfl, rfl⟩⟩

/-- Explicit word-context characterization of a left deletion `LeftStep α u v`. -/
theorem leftStep_iff {u v : FreeMonoid α} :
    LeftStep α u v ↔ ∃ (i : α) (p s q : FreeMonoid α), (∀ j ∈ s.toList, i < j) ∧
      u = p * (FreeMonoid.of i * s * FreeMonoid.of i) * q ∧
      v = p * (s * FreeMonoid.of i) * q := by
  simp only [leftStep_def, PaperLib.FreeMonoid.rewriteStep_iff, leftDelRule_iff]
  exact ⟨by rintro ⟨p, q, _, _, ⟨i, s, hs, rfl, rfl⟩, rfl, rfl⟩; exact ⟨i, p, s, q, hs, rfl, rfl⟩,
    by rintro ⟨i, p, s, q, hs, rfl, rfl⟩; exact ⟨p, q, _, _, ⟨i, s, hs, rfl, rfl⟩, rfl, rfl⟩⟩

/-- Explicit word-context characterization of a single deletion step `Step α u v`. -/
theorem step_iff {u v : FreeMonoid α} :
    Step α u v ↔ ∃ (i : α) (p s q : FreeMonoid α),
      u = p * (FreeMonoid.of i * s * FreeMonoid.of i) * q ∧
      (((∀ k ∈ s.toList, k < i) ∧ v = p * (FreeMonoid.of i * s) * q) ∨
        ((∀ j ∈ s.toList, i < j) ∧ v = p * (s * FreeMonoid.of i) * q)) := by
  rw [step_iff_rightStep_or_leftStep, rightStep_iff, leftStep_iff]
  exact ⟨by rintro (⟨i, p, s, q, hs, hu, hv⟩ | ⟨i, p, s, q, hs, hu, hv⟩)
            exacts [⟨i, p, s, q, hu, .inl ⟨hs, hv⟩⟩, ⟨i, p, s, q, hu, .inr ⟨hs, hv⟩⟩],
    by rintro ⟨i, p, s, q, hu, ⟨hs, hv⟩ | ⟨hs, hv⟩⟩
       exacts [.inl ⟨i, p, s, q, hs, hu, hv⟩, .inr ⟨i, p, s, q, hs, hu, hv⟩]⟩

/-- A word `w : FreeMonoid α` is **canonical** (in the sense of Kudryavtseva–Mazorchuk) if for
every factor `of i * u * of i` of `w`, `u` contains both a letter `j > i` and a letter `k < i`. -/
@[expose]
def IsCanonicalWord (w : FreeMonoid α) : Prop :=
  ∀ (i : α) (p u q : FreeMonoid α), w = p * (FreeMonoid.of i * u * FreeMonoid.of i) * q →
    (∃ j ∈ u.toList, i < j) ∧ (∃ k ∈ u.toList, k < i)

/-- Definitional unfolding of `KiselmanMonoid.IsCanonicalWord`. -/
theorem isCanonicalWord_def (w : FreeMonoid α) :
    IsCanonicalWord w = ∀ (i : α) (p u q : FreeMonoid α),
      w = p * (FreeMonoid.of i * u * FreeMonoid.of i) * q →
        (∃ j ∈ u.toList, i < j) ∧ (∃ k ∈ u.toList, k < i) := rfl

/-- Characterization of `KiselmanMonoid.IsCanonicalWord`. -/
@[grind =] theorem isCanonicalWord_iff {w : FreeMonoid α} :
    IsCanonicalWord w ↔ ∀ (i : α) (p u q : FreeMonoid α),
      w = p * (FreeMonoid.of i * u * FreeMonoid.of i) * q →
        (∃ j ∈ u.toList, i < j) ∧ (∃ k ∈ u.toList, k < i) := Iff.rfl

/-- The empty word `1 : FreeMonoid α` is canonical. -/
@[simp] theorem isCanonicalWord_one : IsCanonicalWord (1 : FreeMonoid α) := by
  intro i p u q h
  have hlen := congr_arg (fun x : FreeMonoid α ↦ x.toList.length) h
  simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, List.length_append, List.length_singleton] at hlen; omega

/-- Every single-letter word `FreeMonoid.of i` is canonical. -/
@[simp] theorem isCanonicalWord_of (i : α) : IsCanonicalWord (FreeMonoid.of i) := by
  intro a p u q h
  have hlen := congr_arg (fun x : FreeMonoid α ↦ x.toList.length) h
  simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
    List.length_append] at hlen; omega

/-- Factor heredity of canonical words for middle factors. -/
theorem IsCanonicalWord.of_mul_mid {p u q : FreeMonoid α}
    (h : IsCanonicalWord (p * u * q)) : IsCanonicalWord u := by
  rintro i p' s q' rfl; exact h i (p * p') s (q' * q) (by simp only [mul_assoc])

/-- Factor heredity of canonical words for prefixes. -/
theorem IsCanonicalWord.of_mul_left {p q : FreeMonoid α}
    (h : IsCanonicalWord (p * q)) : IsCanonicalWord p :=
  (show IsCanonicalWord (1 * p * q) by simpa only [one_mul] using h).of_mul_mid

/-- Factor heredity of canonical words for suffixes. -/
theorem IsCanonicalWord.of_mul_right {p q : FreeMonoid α}
    (h : IsCanonicalWord (p * q)) : IsCanonicalWord q :=
  (show IsCanonicalWord (p * q * 1) by simpa only [mul_one] using h).of_mul_mid

/-- Every word whose underlying list has no duplicate letters (`List.Nodup`) is canonical. -/
theorem isCanonicalWord_of_nodup {w : FreeMonoid α} (hw : w.toList.Nodup) : IsCanonicalWord w := by
  intro i p u q h; exfalso
  have hlist : w.toList = p.toList ++ (i :: (u.toList ++ (i :: q.toList))) := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList h
  rw [hlist] at hw
  exact (List.nodup_cons.mp (List.nodup_append.mp hw).2.1).1
    (List.mem_append_right _ List.mem_cons_self)

/-- Equivalence class `w̄ = {v : FreeMonoid α | mk v = mk w}` representing the same element of
`KiselmanMonoid α` as `w`. -/
@[expose]
def equivClass (w : FreeMonoid α) : Set (FreeMonoid α) := {v : FreeMonoid α | mk v = mk w}

/-- Definitional unfolding of `KiselmanMonoid.equivClass`. -/
theorem equivClass_def (w : FreeMonoid α) : equivClass w = {v : FreeMonoid α | mk v = mk w} := rfl

/-- Membership characterization for `KiselmanMonoid.equivClass`. -/
@[simp, grind =] theorem mem_equivClass_iff {w v : FreeMonoid α} :
    v ∈ equivClass w ↔ mk v = mk w := Iff.rfl

/-- Every word belongs to its own equivalence class. -/
theorem self_mem_equivClass (w : FreeMonoid α) : w ∈ equivClass w := rfl
end RewritingAndCanonicalWords

/-! ### Section 2: Convergence & Normal Form Theorem -/

section ListEraseHelpers
variable {α : Type u}

private lemma eraseIdx_append_cons : ∀ (xs : List α) (a : α) (ys : List α),
    (xs ++ a :: ys).eraseIdx xs.length = xs ++ ys
  | [], _, _ => rfl
  | x :: tl, a, ys => by
    simpa only [List.cons_append, List.length_cons, List.eraseIdx_cons_succ] using
      congr_arg (x :: ·) (eraseIdx_append_cons tl a ys)

private lemma eraseIdx_comm : ∀ {L : List α} {i j : ℕ}, i < j →
    (L.eraseIdx j).eraseIdx i = (L.eraseIdx i).eraseIdx (j - 1)
  | [], _, _, _ => by simp
  | _ :: _, 0, _ + 1, _ => rfl
  | x :: xs, i' + 1, k + 2, hij => by
    change x :: (xs.eraseIdx (k + 1)).eraseIdx i' = x :: (xs.eraseIdx i').eraseIdx k
    exact congr_arg (x :: ·) (eraseIdx_comm (L := xs) (by omega : i' < k + 1))

private lemma eraseIdx_succ_eq_of_getElem?_eq : ∀ {L : List α} {l : ℕ} {a : α},
    L[l]? = some a → L[l + 1]? = some a → L.eraseIdx l = L.eraseIdx (l + 1)
  | x :: y :: _, 0, a, h1, h2 => by
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h1 h2
    simp [h1, h2]
  | x :: y :: tl, l' + 1, _, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simpa only [List.eraseIdx_cons_succ] using
      congr_arg (x :: ·) (eraseIdx_succ_eq_of_getElem?_eq (L := y :: tl) h1 h2)

private lemma length_eraseIdx_of_lt : ∀ {L : List α} {k : ℕ},
    k < L.length → (L.eraseIdx k).length = L.length - 1
  | _ :: _, 0, _ => by simp
  | _ :: xs, k' + 1, hk => by
    have ih := length_eraseIdx_of_lt (L := xs) (Nat.lt_of_succ_lt_succ hk)
    simp only [List.eraseIdx_cons_succ, List.length_cons] at hk ⊢; omega

private lemma getElem?_eraseIdx : ∀ (L : List α) (k n : ℕ),
    (L.eraseIdx k)[n]? = if n < k then L[n]? else L[n + 1]?
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: _, _ + 1, 0 => by simp
  | _ :: xs, k' + 1, n' + 1 => by
    simpa only [List.eraseIdx_cons_succ, List.getElem?_cons_succ, Nat.succ_lt_succ_iff] using
      getElem?_eraseIdx xs k' n'

private lemma getElem?_eraseIdx_pred_ite {L : List α} {k n : ℕ} {a : α}
    (hkn : k ≠ n) (hna : L[n]? = some a) :
    (L.eraseIdx k)[if n < k then n else n - 1]? = some a := by
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte, getElem?_eraseIdx]; exact hna
  · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.not_lt.mp hnk) hkn
    have hnot : ¬ (n - 1 < k) := by omega
    have hsub : n - 1 + 1 = n := by omega
    simp only [hnk, ↓reduceIte, getElem?_eraseIdx, hnot, hsub]; exact hna

private lemma map_eq_append_split {β : Type v} {f : β → α} {L : List β} {A B : List α}
    (h : L.map f = A ++ B) :
    ∃ L₁ L₂ : List β, L = L₁ ++ L₂ ∧ L₁.map f = A ∧ L₂.map f = B :=
  ⟨L.take A.length, L.drop A.length, (List.take_append_drop A.length L).symm,
    by rw [List.map_take, h, List.take_left], by rw [List.map_drop, h, List.drop_left]⟩

private lemma list_split_two_getElem? {L : List α} {l r : ℕ} {i : α}
    (hl : l < r) (hr : r < L.length) (hli : L[l]? = some i) (hri : L[r]? = some i) :
    L = L.take l ++ [i] ++ (L.drop (l + 1)).take (r - (l + 1)) ++ [i] ++ L.drop (r + 1) := by
  have hl' : l < L.length := Nat.lt_trans hl hr
  have hget_l : L[l]'hl' = i := Option.some.inj ((List.getElem?_eq_getElem hl').symm.trans hli)
  have hget_r : L[r]'hr = i := Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans hri)
  have h1 : L = L.take l ++ [i] ++ L.drop (l + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hget_l,
      ← List.drop_eq_getElem_cons hl', List.take_append_drop]
  have h2 : L.drop (l + 1) = (L.drop (l + 1)).take (r - (l + 1)) ++ [i] ++ L.drop (r + 1) := by
    have hdrop : (L.drop (l + 1)).drop (r - (l + 1)) = L.drop r := by
      rw [List.drop_drop]; congr 1; omega
    rw [List.append_assoc, List.singleton_append, ← hget_r,
      ← List.drop_eq_getElem_cons hr, ← hdrop, List.take_append_drop]
  conv_lhs => rw [h1, h2]
  simp only [List.append_assoc]
end ListEraseHelpers

section ConvergenceAndNormalForm
variable {α : Type u} [LinearOrder α]

private lemma split_first_eq (i : α) :
    ∀ xs : List α, ∃ s rest : List α, xs ++ [i] = s ++ i :: rest ∧ i ∉ s
  | [] => ⟨[], [], rfl, by simp⟩
  | a :: tl => by
    by_cases hai : a = i
    · subst hai; exact ⟨[], tl ++ [a], rfl, by simp⟩
    · rcases split_first_eq i tl with ⟨s, rest, hEq, hnot⟩
      refine ⟨a :: s, rest, ?_, by simp [Ne.symm hai, hnot]⟩
      simpa only [List.cons_append] using congr_arg (a :: ·) hEq

/-- A word `w : FreeMonoid α` is canonical if and only if it is irreducible under `StepRule α`. -/
theorem isCanonicalWord_iff_isRewriteIrreducible (w : FreeMonoid α) :
    IsCanonicalWord w ↔ PaperLib.FreeMonoid.IsRewriteIrreducible (StepRule α) w := by
  rw [PaperLib.FreeMonoid.isRewriteIrreducible_iff_forall_ne_mul]
  constructor
  · rintro hw p q l r (⟨i, s, hs, rfl, rfl⟩ | ⟨i, s, hs, rfl, rfl⟩) rfl
    · rcases (hw i p s q rfl).1 with ⟨j, hj, hij⟩; exact lt_asymm hij (hs j hj)
    · rcases (hw i p s q rfl).2 with ⟨k, hk, hki⟩; exact lt_asymm hki (hs k hk)
  · intro hirr i p u q hw
    rcases split_first_eq i u.toList with ⟨sList, restList, hsplit, hnot⟩
    have hfactor : u * FreeMonoid.of i =
        FreeMonoid.ofList sList * FreeMonoid.of i * FreeMonoid.ofList restList :=
      FreeMonoid.ext (by
        simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
          List.singleton_append, List.append_assoc] using hsplit)
    have hw' : w = p * (FreeMonoid.of i * FreeMonoid.ofList sList * FreeMonoid.of i) *
        (FreeMonoid.ofList restList * q) := by
      calc w = p * (FreeMonoid.of i * (u * FreeMonoid.of i)) * q := by simp only [hw, mul_assoc]
        _ = p * (FreeMonoid.of i * FreeMonoid.ofList sList * FreeMonoid.of i) *
              (FreeMonoid.ofList restList * q) := by rw [hfactor]; simp only [mul_assoc]
    have hs_sub : ∀ x ∈ sList, x ∈ u.toList ∧ x ≠ i := by
      intro x hx
      have hx' : x ∈ u.toList ++ [i] := hsplit ▸ List.mem_append_left _ hx
      have hne : x ≠ i := fun hxi ↦ hnot (hxi ▸ hx)
      exact (List.mem_append.mp hx').elim (fun hxu ↦ ⟨hxu, hne⟩)
        (fun hxi ↦ absurd (List.mem_singleton.mp hxi) hne)
    constructor
    · by_contra! hle
      refine hirr p (FreeMonoid.ofList restList * q)
        (FreeMonoid.of i * FreeMonoid.ofList sList * FreeMonoid.of i)
        (FreeMonoid.of i * FreeMonoid.ofList sList)
        (Or.inl ⟨i, FreeMonoid.ofList sList, ?_, rfl, rfl⟩) hw'
      intro k hk; rw [FreeMonoid.toList_ofList] at hk
      exact lt_of_le_of_ne (hle k (hs_sub k hk).1) (hs_sub k hk).2
    · by_contra! hge
      refine hirr p (FreeMonoid.ofList restList * q)
        (FreeMonoid.of i * FreeMonoid.ofList sList * FreeMonoid.of i)
        (FreeMonoid.ofList sList * FreeMonoid.of i)
        (Or.inr ⟨i, FreeMonoid.ofList sList, ?_, rfl, rfl⟩) hw'
      intro j hj; rw [FreeMonoid.toList_ofList] at hj
      exact lt_of_le_of_ne (hge j (hs_sub j hj).1) (hs_sub j hj).2.symm

/-- Every rule in `StepRule α` strictly decreases word length (`|r| + 1 = |l|`). -/
theorem isLengthReducing_stepRule : PaperLib.FreeMonoid.IsLengthReducing (StepRule α) := by
  rintro _ _ (⟨i, s, _, rfl, rfl⟩ | ⟨i, s, _, rfl, rfl⟩) <;> simp

/-- The deletion rewriting system `StepRule α` is terminating on `FreeMonoid α`. -/
theorem isTerminatingSystem_stepRule : PaperLib.FreeMonoid.IsTerminatingSystem (StepRule α) :=
  isLengthReducing_stepRule.isTerminatingSystem

private def IsIdxDel (dir : Bool) (L : List α) (l r : ℕ) : Prop :=
  l < r ∧ r < L.length ∧ ∃ i : α, L[l]? = some i ∧ L[r]? = some i ∧
    ∀ m x, l < m → m < r → L[m]? = some x → (if dir then x < i else i < x)

private def delIdx (dir : Bool) (l r : ℕ) : ℕ := if dir then r else l

private lemma factor_isIdxDel (dir : Bool) (i : α) (p s q : List α)
    (hs : ∀ x ∈ s, if dir then x < i else i < x) :
    IsIdxDel dir (p ++ [i] ++ s ++ [i] ++ q) p.length (p.length + 1 + s.length) := by
  set L := p ++ [i] ++ s ++ [i] ++ q
  have hr : p.length + 1 + s.length < L.length := by simp [L]; omega
  refine ⟨by omega, hr, i, ?_, ?_, ?_⟩
  · have h1 : L = p ++ i :: (s ++ [i] ++ q) := by simp [L]
    rw [h1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · have h2 : L = (p ++ [i] ++ s) ++ i :: q := by simp [L]
    have hlen : p.length + 1 + s.length = (p ++ [i] ++ s).length := by simp; omega
    rw [h2, hlen, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · intro m x hml hmr hmx; have h3 : L = (p ++ [i]) ++ (s ++ ([i] ++ q)) := by simp [L]
    rw [h3, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)] at hmx
    exact hs x (List.mem_of_getElem? hmx)

private lemma step_to_isIdxDel {u v : FreeMonoid α} (h : Step α u v) :
    ∃ (dir : Bool) (l r : ℕ),
      IsIdxDel dir u.toList l r ∧ v.toList = u.toList.eraseIdx (delIdx dir l r) := by
  rw [step_iff] at h; rcases h with ⟨i, p, s, q, rfl, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩
  · refine ⟨true, p.toList.length, p.toList.length + 1 + s.toList.length,
      by simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] using
        factor_isIdxDel true i p.toList s.toList q.toList (by simpa using hs), ?_⟩
    have hL : (p * (FreeMonoid.of i * s * FreeMonoid.of i) * q).toList =
        (p.toList ++ [i] ++ s.toList) ++ i :: q.toList := by
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.append_assoc]
    have hidx : delIdx true p.toList.length (p.toList.length + 1 + s.toList.length) =
        (p.toList ++ [i] ++ s.toList).length := by simp [delIdx]; omega
    rw [hL, hidx, eraseIdx_append_cons]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]
  · refine ⟨false, p.toList.length, p.toList.length + 1 + s.toList.length,
      by simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] using
        factor_isIdxDel false i p.toList s.toList q.toList (by simpa using hs), ?_⟩
    have hL : (p * (FreeMonoid.of i * s * FreeMonoid.of i) * q).toList =
        p.toList ++ i :: (s.toList ++ ([i] ++ q.toList)) := by
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hL]; simpa only [delIdx, Bool.false_eq_true, ↓reduceIte, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, List.append_assoc] using
        (eraseIdx_append_cons p.toList i (s.toList ++ ([i] ++ q.toList))).symm

private lemma isIdxDel_to_step {dir : Bool} {L : List α} {l r : ℕ} (h : IsIdxDel dir L l r) :
    Step α (FreeMonoid.ofList L) (FreeMonoid.ofList (L.eraseIdx (delIdx dir l r))) := by
  rcases h with ⟨hl, hr, i, hli, hri, hmid⟩
  set p := L.take l; set s := (L.drop (l + 1)).take (r - (l + 1)); set q := L.drop (r + 1)
  have hL : L = p ++ [i] ++ s ++ [i] ++ q := list_split_two_getElem? hl hr hli hri
  have hp_len : p.length = l := List.length_take_of_le (Nat.le_of_lt (Nat.lt_trans hl hr))
  have hs_len : s.length = r - (l + 1) := by rw [List.length_take_of_le]; simp; omega
  have hs_cond : ∀ x ∈ s, if dir then x < i else i < x := by
    intro x hx; rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    apply hmid (l + 1 + k) s[k] (by omega) (by omega)
    have h1 : L = (p ++ [i]) ++ (s ++ ([i] ++ q)) := by simpa only [List.append_assoc] using hL
    rw [h1, List.getElem?_append_right (by simp [hp_len]),
      List.getElem?_append_left (by simp [hp_len, hs_len]; omega)]
    have hsub : l + 1 + k - (p ++ [i]).length = k := by simp [hp_len]
    rw [hsub, List.getElem?_eq_getElem hk]
  rw [step_iff]; refine ⟨i, FreeMonoid.ofList p, FreeMonoid.ofList s, FreeMonoid.ofList q,
    FreeMonoid.ext (by simpa only [FreeMonoid.toList_ofList, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, List.append_assoc] using hL), ?_⟩
  cases dir with
  | true =>
    refine Or.inl ⟨fun x hx ↦ by rw [FreeMonoid.toList_ofList] at hx; simpa using hs_cond x hx,
      FreeMonoid.ext ?_⟩
    have hidx : delIdx true l r = (p ++ [i] ++ s).length := by simp [delIdx, hp_len, hs_len]; omega
    have hL2 : L = (p ++ [i] ++ s) ++ i :: q := by
      simpa only [List.append_assoc, List.singleton_append] using hL
    rw [FreeMonoid.toList_ofList, hidx, hL2, eraseIdx_append_cons]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]
  | false =>
    refine Or.inr ⟨fun x hx ↦ by rw [FreeMonoid.toList_ofList] at hx; simpa using hs_cond x hx,
      FreeMonoid.ext ?_⟩
    have hidx : delIdx false l r = p.length := by simp [delIdx, hp_len]
    have hL2 : L = p ++ i :: (s ++ ([i] ++ q)) := by
      rw [hL]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [FreeMonoid.toList_ofList, hidx, hL2, eraseIdx_append_cons]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]

private lemma isIdxDel_eraseIdx_of_ne {dir : Bool} {L : List α} {l r k : ℕ}
    (h : IsIdxDel dir L l r) (hk : k < L.length) (hkl : k ≠ l) (hkr : k ≠ r) :
    IsIdxDel dir (L.eraseIdx k) (if l < k then l else l - 1) (if r < k then r else r - 1) ∧
      delIdx dir (if l < k then l else l - 1) (if r < k then r else r - 1) =
        if delIdx dir l r < k then delIdx dir l r else delIdx dir l r - 1 := by
  rcases h with ⟨hl, hr, i, hli, hri, hmid⟩; have hlen := length_eraseIdx_of_lt hk
  refine ⟨⟨by split_ifs <;> omega, by rw [hlen]; split_ifs <;> omega, i,
      getElem?_eraseIdx_pred_ite hkl hli, getElem?_eraseIdx_pred_ite hkr hri, ?_⟩,
    by cases dir <;> simp [delIdx]⟩
  intro m' x hml' hmr' hm'; rw [getElem?_eraseIdx] at hm'; split_ifs at hm' with hmk
  · exact hmid m' x (by split_ifs at hml' <;> omega) (by split_ifs at hmr' <;> omega) hm'
  · exact hmid (m' + 1) x (by split_ifs at hml' <;> omega) (by split_ifs at hmr' <;> omega) hm'

private lemma isIdxDel_middle_ne {dir : Bool} {L : List α} {l r m : ℕ} {i : α}
    (h : IsIdxDel dir L l r) (hli : L[l]? = some i) (hml : l < m) (hmr : m < r) :
    L[m]? ≠ some i := by
  rcases h with ⟨_, _, i', hli', _, hmid⟩
  obtain rfl : i' = i := Option.some.inj (hli'.symm.trans hli)
  intro hmi; have hlt := hmid m i' hml hmr hmi
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt <;> exact lt_irrefl _ hlt

private lemma isIdxDel_erase_mid {dir : Bool} {L : List α} {l₁ m r₂ : ℕ}
    (h₁ : IsIdxDel dir L l₁ m) (h₂ : IsIdxDel dir L m r₂) :
    IsIdxDel dir (L.eraseIdx m) l₁ (r₂ - 1) := by
  rcases h₁ with ⟨hl₁, hm, i₁, hl₁i, hmi₁, hmid₁⟩
  rcases h₂ with ⟨hmr₂, hr₂, i₂, hmi₂, hr₂i, hmid₂⟩
  obtain rfl : i₂ = i₁ := Option.some.inj (hmi₂.symm.trans hmi₁)
  have hlen := length_eraseIdx_of_lt hm
  refine ⟨by omega, by omega, i₂, by simp only [getElem?_eraseIdx, hl₁, ↓reduceIte]; exact hl₁i,
    ?_, ?_⟩
  · have hnot : ¬ (r₂ - 1 < m) := by omega
    simp only [getElem?_eraseIdx, hnot, ↓reduceIte]; convert hr₂i using 2; omega
  · intro k x hkl hkr hk; rw [getElem?_eraseIdx] at hk; split_ifs at hk with hkm
    exacts [hmid₁ k x hkl hkm hk, hmid₂ (k + 1) x (by omega) (by omega) hk]

private lemma join_overlap_chain {dir₁ dir₂ : Bool} {L : List α} {l₁ m r₂ : ℕ}
    (h₁ : IsIdxDel dir₁ L l₁ m) (h₂ : IsIdxDel dir₂ L m r₂)
    (hneq : delIdx dir₁ l₁ m ≠ delIdx dir₂ m r₂)
    (hov : delIdx dir₁ l₁ m = m ∨ delIdx dir₂ m r₂ = m) :
    PaperLib.FreeMonoid.RewriteJoinable (StepRule α)
      (FreeMonoid.ofList (L.eraseIdx (delIdx dir₁ l₁ m)))
      (FreeMonoid.ofList (L.eraseIdx (delIdx dir₂ m r₂))) := by
  cases dir₁ <;> cases dir₂
  · have hl₁ : l₁ < m := h₁.1; have hmr₂ : m < r₂ := h₂.1
    rcases isIdxDel_eraseIdx_of_ne h₂ (Nat.lt_trans hl₁ h₁.2.1) (ne_of_lt hl₁)
      (ne_of_lt (Nat.lt_trans hl₁ hmr₂)) with ⟨hd, heq⟩
    have hs₁ := isIdxDel_to_step hd; rw [heq] at hs₁
    simp only [delIdx, Bool.false_eq_true, ↓reduceIte, not_lt_of_gt hl₁,
      ← eraseIdx_comm hl₁] at hs₁
    have hs₂ := isIdxDel_to_step (isIdxDel_erase_mid h₁ h₂)
    simp only [delIdx, Bool.false_eq_true, ↓reduceIte] at hs₂
    exact ⟨_, .single hs₁, .single hs₂⟩
  · simp only [delIdx, Bool.false_eq_true, ↓reduceIte] at hov
    have := h₁.1; have := h₂.1; omega
  · simp only [delIdx, Bool.false_eq_true, ↓reduceIte] at hneq; exact absurd rfl hneq
  · have hl₁ : l₁ < m := h₁.1; have hmr₂ : m < r₂ := h₂.1
    rcases isIdxDel_eraseIdx_of_ne h₁ h₂.2.1
      (ne_of_gt (Nat.lt_trans hl₁ hmr₂)) (ne_of_gt hmr₂) with ⟨hd, heq⟩
    have hs₂ := isIdxDel_to_step hd; rw [heq] at hs₂
    simp only [delIdx, ↓reduceIte, hmr₂] at hs₂
    have hs₁ := isIdxDel_to_step (isIdxDel_erase_mid h₁ h₂)
    simp only [delIdx, ↓reduceIte, ← eraseIdx_comm hmr₂] at hs₁
    exact ⟨_, .single hs₁, .single hs₂⟩

private lemma join_of_lt_left {dir₁ dir₂ : Bool} {L : List α} {l₁ r₁ l₂ r₂ : ℕ} {i : α}
    (h₁ : IsIdxDel dir₁ L l₁ r₁) (h₂ : IsIdxDel dir₂ L l₂ r₂)
    (hl₁i : L[l₁]? = some i) (hl₂i : L[l₂]? = some i) (hlt : l₁ < l₂)
    (hidx : delIdx dir₁ l₁ r₁ ≠ delIdx dir₂ l₂ r₂)
    (hdisj : ¬ ((delIdx dir₁ l₁ r₁ ≠ l₂ ∧ delIdx dir₁ l₁ r₁ ≠ r₂) ∧
      (delIdx dir₂ l₂ r₂ ≠ l₁ ∧ delIdx dir₂ l₂ r₂ ≠ r₁))) :
    PaperLib.FreeMonoid.RewriteJoinable (StepRule α)
      (FreeMonoid.ofList (L.eraseIdx (delIdx dir₁ l₁ r₁)))
      (FreeMonoid.ofList (L.eraseIdx (delIdx dir₂ l₂ r₂))) := by
  have hend₁ : delIdx dir₁ l₁ r₁ = l₁ ∨ delIdx dir₁ l₁ r₁ = r₁ := by cases dir₁ <;> simp [delIdx]
  have hend₂ : delIdx dir₂ l₂ r₂ = l₂ ∨ delIdx dir₂ l₂ r₂ = r₂ := by cases dir₂ <;> simp [delIdx]
  have hr₁_le : r₁ ≤ l₂ := by
    by_contra! hlt'; exact isIdxDel_middle_ne h₁ hl₁i hlt hlt' hl₂i
  rcases lt_or_eq_of_le hr₁_le with hr₁_lt | rfl
  · exfalso; apply hdisj
    rcases hend₁ with h1 | h1 <;> rcases hend₂ with h2 | h2 <;>
      have := h₁.1 <;> have := h₂.1 <;> omega
  · refine join_overlap_chain h₁ h₂ hidx ?_
    by_contra! hno; apply hdisj
    rcases hend₁ with h1 | h1 <;> rcases hend₂ with h2 | h2 <;>
      have := h₁.1 <;> have := h₂.1 <;> omega

/-- **Local confluence of Kiselman deletion**: any two single-step deletions from the same word
`u : FreeMonoid α` are joinable in at most one step on each side. -/
theorem isLocallyConfluentSystem_stepRule :
    PaperLib.FreeMonoid.IsLocallyConfluentSystem (StepRule α) := by
  intro u v₁ v₂ hs₁ hs₂
  rcases step_to_isIdxDel hs₁ with ⟨dir₁, l₁, r₁, h₁, hv₁⟩
  rcases step_to_isIdxDel hs₂ with ⟨dir₂, l₂, r₂, h₂, hv₂⟩
  set L := u.toList; set idx₁ := delIdx dir₁ l₁ r₁; set idx₂ := delIdx dir₂ l₂ r₂
  rw [FreeMonoid.ext (hv₁.trans (FreeMonoid.toList_ofList _).symm),
    FreeMonoid.ext (hv₂.trans (FreeMonoid.toList_ofList _).symm)]
  by_cases hidx : idx₁ = idx₂
  · rw [hidx]; exact PaperLib.FreeMonoid.RewriteJoinable.refl _
  · by_cases hdisj : (idx₁ ≠ l₂ ∧ idx₁ ≠ r₂) ∧ (idx₂ ≠ l₁ ∧ idx₂ ≠ r₁)
    · have hk₁ : idx₁ < L.length := by
        cases dir₁ <;> simp only [idx₁, delIdx, ↓reduceIte, Bool.false_eq_true]
        exacts [Nat.lt_trans h₁.1 h₁.2.1, h₁.2.1]
      have hk₂ : idx₂ < L.length := by
        cases dir₂ <;> simp only [idx₂, delIdx, ↓reduceIte, Bool.false_eq_true]
        exacts [Nat.lt_trans h₂.1 h₂.2.1, h₂.2.1]
      rcases isIdxDel_eraseIdx_of_ne h₂ hk₁ hdisj.1.1 hdisj.1.2 with ⟨hd₂, heq₂⟩
      rcases isIdxDel_eraseIdx_of_ne h₁ hk₂ hdisj.2.1 hdisj.2.2 with ⟨hd₁, heq₁⟩
      have hstep₁ : Step α (FreeMonoid.ofList (L.eraseIdx idx₁))
          (FreeMonoid.ofList ((L.eraseIdx idx₁).eraseIdx
            (if idx₂ < idx₁ then idx₂ else idx₂ - 1))) := by
        simpa only [heq₂] using isIdxDel_to_step hd₂
      have hstep₂ : Step α (FreeMonoid.ofList (L.eraseIdx idx₂))
          (FreeMonoid.ofList ((L.eraseIdx idx₂).eraseIdx
            (if idx₁ < idx₂ then idx₁ else idx₁ - 1))) := by
        simpa only [heq₁] using isIdxDel_to_step hd₁
      rcases lt_or_gt_of_ne hidx with hlt | hgt
      · simp only [not_lt_of_gt hlt, ↓reduceIte, ← eraseIdx_comm hlt] at hstep₁
        simp only [hlt, ↓reduceIte] at hstep₂
        exact ⟨_, .single hstep₁, .single hstep₂⟩
      · simp only [hgt, ↓reduceIte] at hstep₁
        simp only [not_lt_of_gt hgt, ↓reduceIte, ← eraseIdx_comm hgt] at hstep₂
        exact ⟨_, .single hstep₁, .single hstep₂⟩
    · rcases h₁.2.2 with ⟨i₁, hl₁i, hr₁i, hmid₁⟩
      rcases h₂.2.2 with ⟨i₂, hl₂i, hr₂i, hmid₂⟩
      have hend₁ : idx₁ = l₁ ∨ idx₁ = r₁ := by cases dir₁ <;> simp [idx₁, delIdx]
      have hend₂ : idx₂ = l₂ ∨ idx₂ = r₂ := by cases dir₂ <;> simp [idx₂, delIdx]
      have hi_eq : i₁ = i₂ := by
        have hhit : idx₁ = l₂ ∨ idx₁ = r₂ ∨ idx₂ = l₁ ∨ idx₂ = r₁ := by tauto
        have hget₁ : L[idx₁]? = some i₁ := hend₁.elim (· ▸ hl₁i) (· ▸ hr₁i)
        have hget₂ : L[idx₂]? = some i₂ := hend₂.elim (· ▸ hl₂i) (· ▸ hr₂i)
        rcases hhit with h | h | h | h
        exacts [Option.some.inj ((h ▸ hget₁).symm.trans hl₂i),
          Option.some.inj ((h ▸ hget₁).symm.trans hr₂i),
          Option.some.inj (hl₁i.symm.trans (h ▸ hget₂)),
          Option.some.inj (hr₁i.symm.trans (h ▸ hget₂))]
      subst hi_eq
      rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
      · exact join_of_lt_left h₁ h₂ hl₁i hl₂i hlt hidx hdisj
      · have hr_eq : r₁ = r₂ := by
          rcases lt_trichotomy r₁ r₂ with hrt | hrt | hrt
          · exact absurd hr₁i (isIdxDel_middle_ne h₂ hl₂i h₁.1 hrt)
          · exact hrt
          · exact absurd hr₂i (isIdxDel_middle_ne h₁ hl₁i h₂.1 hrt)
        subst hr_eq
        have h_adj : r₁ = l₁ + 1 := by
          by_contra! hgap
          have hmid_lt : l₁ + 1 < r₁ := by have := h₁.1; omega
          have hm_len : l₁ + 1 < L.length := Nat.lt_trans hmid_lt h₁.2.1
          have hsome : L[l₁ + 1]? = some (L[l₁ + 1]'hm_len) := List.getElem?_eq_getElem hm_len
          have hc₁ := hmid₁ (l₁ + 1) _ (by omega) hmid_lt hsome
          have hc₂ := hmid₂ (l₁ + 1) _ (by omega) hmid_lt hsome
          cases dir₁ <;> cases dir₂
          exacts [hidx rfl, lt_asymm (by simpa using hc₁) (by simpa using hc₂),
            lt_asymm (by simpa using hc₁) (by simpa using hc₂), hidx rfl]
        subst h_adj
        have herase : L.eraseIdx idx₁ = L.eraseIdx idx₂ := by
          cases dir₁ <;> cases dir₂
          exacts [absurd rfl hidx, eraseIdx_succ_eq_of_getElem?_eq hl₁i hr₁i,
            (eraseIdx_succ_eq_of_getElem?_eq hl₁i hr₁i).symm, absurd rfl hidx]
        rw [herase]; exact PaperLib.FreeMonoid.RewriteJoinable.refl _
      · exact (join_of_lt_left h₂ h₁ hl₂i hl₁i hgt (Ne.symm hidx) (by tauto)).symm

/-- **Convergence of Kiselman deletion**: `StepRule α` is a convergent string rewriting system on
`FreeMonoid α`. -/
theorem isConvergentSystem_stepRule : PaperLib.FreeMonoid.IsConvergentSystem (StepRule α) :=
  .of_isLocallyConfluentSystem isTerminatingSystem_stepRule isLocallyConfluentSystem_stepRule

private lemma kiselmanRel_imp_stepRule {l r : FreeMonoid α}
    (h : KiselmanRel α l r) : StepRule α l r := by
  cases h with
  | idem i => exact Or.inl ⟨i, 1, by simp, by simp, by simp⟩
  | aba_of_gt hji => exact Or.inl ⟨_, FreeMonoid.of _, by simpa using hji, rfl, rfl⟩
  | bab_of_gt hji => exact Or.inr ⟨_, FreeMonoid.of _, by simpa using hji, rfl, rfl⟩

/-- The congruence on `FreeMonoid α` generated by `StepRule α` coincides identically with
`conGen (KiselmanRel α)`. -/
theorem conGen_stepRule_eq : conGen (StepRule α) = conGen (KiselmanRel α) := by
  refine le_antisymm (Con.conGen_le.mpr ?_)
    (Con.conGen_le.mpr fun l r h ↦ .of l r (kiselmanRel_imp_stepRule h))
  rintro _ _ (⟨i, s, hs, rfl, rfl⟩ | ⟨i, s, hs, rfl, rfl⟩)
  · rw [← mk_eq_mk_iff_conGen]; simpa only [map_mul, mk_of] using of_mul_mk_mul_of_of_forall_lt hs
  · rw [← mk_eq_mk_iff_conGen]; simpa only [map_mul, mk_of] using of_mul_mk_mul_of_of_forall_gt hs

/-- Equality in `KiselmanMonoid α` coincides with Thue equivalence under `StepRule α`. -/
theorem mk_eq_mk_iff_thueEquiv {u v : FreeMonoid α} :
    mk u = mk v ↔ PaperLib.FreeMonoid.ThueEquiv (StepRule α) u v := by
  rw [mk_eq_mk_iff_conGen, ← conGen_stepRule_eq, PaperLib.FreeMonoid.thueEquiv_iff_conGen]

/-- Single-step deletion preserves the quotient image in `KiselmanMonoid α`. -/
theorem mk_eq_of_step {u v : FreeMonoid α} (h : Step α u v) : mk u = mk v :=
  mk_eq_mk_iff_thueEquiv.mpr (.of_rewriteStep h)

/-- Multi-step deletion derivation preserves the quotient image in `KiselmanMonoid α`. -/
theorem mk_eq_of_stepsTo {u v : FreeMonoid α} (h : StepsTo α u v) : mk u = mk v :=
  mk_eq_mk_iff_thueEquiv.mpr (.of_rewritesTo h)

/-- Canonical normal-form word `can(w)` of `w : FreeMonoid α` under Kiselman deletion. -/
@[expose]
noncomputable def can (w : FreeMonoid α) : FreeMonoid α :=
  (isConvergentSystem_stepRule (α := α)).normalForm w

/-- Definitional unfolding of `KiselmanMonoid.can`. -/
theorem can_def (w : FreeMonoid α) :
    can w = (isConvergentSystem_stepRule (α := α)).normalForm w := rfl

/-- For every word `w : FreeMonoid α`, `can w` is canonical. -/
theorem isCanonicalWord_can (w : FreeMonoid α) : IsCanonicalWord (can w) :=
  (isCanonicalWord_iff_isRewriteIrreducible (can w)).mpr
    (isConvergentSystem_stepRule.isRewriteIrreducible_normalForm w)

/-- Every word `w : FreeMonoid α` rewrites in zero or more deletion steps to `can w`. -/
theorem stepsTo_can (w : FreeMonoid α) : StepsTo α w (can w) :=
  isConvergentSystem_stepRule.rewritesTo_normalForm w

/-- A word `w` equals its canonical form `can w` if and only if `w` is canonical. -/
theorem can_eq_self_iff_isCanonicalWord {w : FreeMonoid α} : can w = w ↔ IsCanonicalWord w :=
  isConvergentSystem_stepRule.normalForm_eq_self_iff.trans
    (isCanonicalWord_iff_isRewriteIrreducible w).symm

/-- Every canonical word is fixed by `can`. -/
theorem IsCanonicalWord.can_eq_self {w : FreeMonoid α} (hw : IsCanonicalWord w) : can w = w :=
  can_eq_self_iff_isCanonicalWord.mpr hw

/-- Idempotence `can (can w) = can w` of the canonical-form operator. -/
@[simp, grind =] theorem can_idem (w : FreeMonoid α) : can (can w) = can w :=
  isConvergentSystem_stepRule.normalForm_idem w

/-- Every word `w` represents the same element of `KiselmanMonoid α` as `can w`. -/
@[simp, grind =] theorem mk_can (w : FreeMonoid α) : mk (can w) = mk w :=
  (mk_eq_of_stepsTo (stepsTo_can w)).symm

/-- **Word problem via canonical words**: `mk u = mk v ↔ can u = can v`. -/
theorem mk_eq_mk_iff_can_eq {u v : FreeMonoid α} : mk u = mk v ↔ can u = can v :=
  mk_eq_mk_iff_thueEquiv.trans isConvergentSystem_stepRule.thueEquiv_iff_normalForm_eq

/-- Symmetric form `can u = can v ↔ mk u = mk v`. -/
theorem can_eq_can_iff_mk_eq_mk {u v : FreeMonoid α} : can u = can v ↔ mk u = mk v :=
  mk_eq_mk_iff_can_eq.symm

/-- Left multiplicative absorption `can (can u * v) = can (u * v)`. -/
@[simp, grind =] theorem can_mul_can_left (u v : FreeMonoid α) : can (can u * v) = can (u * v) :=
  isConvergentSystem_stepRule.normalForm_mul_left u v

/-- Right multiplicative absorption `can (u * can v) = can (u * v)`. -/
@[simp, grind =] theorem can_mul_can_right (u v : FreeMonoid α) : can (u * can v) = can (u * v) :=
  isConvergentSystem_stepRule.normalForm_mul_right u v

/-- Canonical form of the empty word `1` is `1`. -/
@[simp, grind =] theorem can_one : can (1 : FreeMonoid α) = 1 := isCanonicalWord_one.can_eq_self

/-- Canonical form of a single generator `FreeMonoid.of i` is itself. -/
@[simp, grind =] theorem can_of (i : α) : can (FreeMonoid.of i) = FreeMonoid.of i :=
  (isCanonicalWord_of i).can_eq_self

/-- Length bound `|can w| ≤ |w|` for every word `w : FreeMonoid α`. -/
theorem can_length_le (w : FreeMonoid α) : (can w).toList.length ≤ w.toList.length :=
  isLengthReducing_stepRule.length_le_of_rewritesTo (stepsTo_can w)

/-- Strict length decrease `|can w| < |w|` whenever `w` is not canonical. -/
theorem can_length_lt_of_not_isCanonicalWord {w : FreeMonoid α}
    (hw : ¬ IsCanonicalWord w) : (can w).toList.length < w.toList.length := by
  rcases PaperLib.FreeMonoid.RewritesTo.cases_head (stepsTo_can w) with heq | ⟨u, hstep, hrest⟩
  · exact absurd (can_eq_self_iff_isCanonicalWord.mp heq.symm) hw
  · exact Nat.lt_of_le_of_lt (isLengthReducing_stepRule.length_le_of_rewritesTo hrest)
      (isLengthReducing_stepRule.length_lt_of_rewriteStep hstep)

/-- A word `v ∈ equivClass w` has minimal length in `equivClass w` if and only if `v = can w`. -/
theorem minimal_length_mem_equivClass_iff_eq_can {w v : FreeMonoid α} (hv : v ∈ equivClass w) :
    (∀ u ∈ equivClass w, v.toList.length ≤ u.toList.length) ↔ v = can w := by
  have hcan_eq : can v = can w := mk_eq_mk_iff_can_eq.mp hv
  refine ⟨fun hmin ↦ ?_,
    by rintro rfl u hu; rw [← mk_eq_mk_iff_can_eq.mp hu]; exact can_length_le u⟩
  by_contra hne
  have hnot : ¬ IsCanonicalWord v := fun hcan ↦ hne (hcan.can_eq_self.symm.trans hcan_eq)
  have hlt : (can w).toList.length < v.toList.length :=
    hcan_eq ▸ can_length_lt_of_not_isCanonicalWord hnot
  have hle := hmin (can w) (by simp); omega

/-- A word `v ∈ equivClass w` has minimal length in `equivClass w` iff `v` is canonical. -/
theorem minimal_length_mem_equivClass_iff_isCanonicalWord {w v : FreeMonoid α}
    (hv : v ∈ equivClass w) :
    (∀ u ∈ equivClass w, v.toList.length ≤ u.toList.length) ↔ IsCanonicalWord v := by
  rw [minimal_length_mem_equivClass_iff_eq_can hv]
  have hcan_eq : can v = can w := mk_eq_mk_iff_can_eq.mp hv
  exact ⟨fun h ↦ h ▸ isCanonicalWord_can w, fun hc ↦ hc.can_eq_self.symm.trans hcan_eq⟩

/-- **Kudryavtseva–Mazorchuk Unique Minimal-Length Theorem**: every equivalence class
`equivClass w` contains a unique word of minimal length (namely `can w`). -/
theorem existsUnique_minimal_length_mem_equivClass (w : FreeMonoid α) :
    ∃! v : FreeMonoid α,
      v ∈ equivClass w ∧ ∀ u ∈ equivClass w, v.toList.length ≤ u.toList.length :=
  ⟨can w, ⟨by simp, (minimal_length_mem_equivClass_iff_eq_can (by simp)).mpr rfl⟩,
    fun _ ⟨hv, hmin⟩ ↦ (minimal_length_mem_equivClass_iff_eq_can hv).mp hmin⟩

/-- Canonical-word representative `ζ(x) : FreeMonoid α` of an element `x : KiselmanMonoid α`. -/
@[expose]
noncomputable def toCanonicalWord (x : KiselmanMonoid α) : FreeMonoid α :=
  liftQuot can (fun _ _ h ↦ mk_eq_mk_iff_can_eq.mp h) x

/-- Definitional unfolding of `KiselmanMonoid.toCanonicalWord`. -/
theorem toCanonicalWord_def (x : KiselmanMonoid α) :
    x.toCanonicalWord = liftQuot can (fun _ _ h ↦ mk_eq_mk_iff_can_eq.mp h) x := rfl

/-- `toCanonicalWord` of `mk w` equals `can w`. -/
@[simp, grind =] theorem toCanonicalWord_mk (w : FreeMonoid α) :
    (mk w).toCanonicalWord = can w := rfl

/-- Quotient projection `mk` is a left inverse to `toCanonicalWord`. -/
@[simp, grind =] theorem mk_toCanonicalWord (x : KiselmanMonoid α) : mk x.toCanonicalWord = x := by
  induction x with | _ w => exact mk_can w

/-- Canonical word of `1 : KiselmanMonoid α` is `1`. -/
@[simp, grind =] theorem toCanonicalWord_one : (1 : KiselmanMonoid α).toCanonicalWord = 1 := can_one

/-- Canonical word of `of i : KiselmanMonoid α` is `FreeMonoid.of i`. -/
@[simp, grind =] theorem toCanonicalWord_of (i : α) :
    (of i).toCanonicalWord = FreeMonoid.of i := can_of i

/-- For every `x : KiselmanMonoid α`, `x.toCanonicalWord` is a canonical word. -/
theorem isCanonicalWord_toCanonicalWord (x : KiselmanMonoid α) :
    IsCanonicalWord x.toCanonicalWord := by
  induction x with | _ w => exact isCanonicalWord_can w

/-- Injectivity of `toCanonicalWord : KiselmanMonoid α → FreeMonoid α`. -/
theorem toCanonicalWord_injective : Function.Injective (toCanonicalWord (α := α)) := by
  intro x y h; rw [← mk_toCanonicalWord x, ← mk_toCanonicalWord y, h]

/-- Equality characterization via `toCanonicalWord`. -/
@[simp, grind =] theorem toCanonicalWord_inj {x y : KiselmanMonoid α} :
    x.toCanonicalWord = y.toCanonicalWord ↔ x = y := toCanonicalWord_injective.eq_iff

/-- Bijection between the subtype `{w : FreeMonoid α // IsCanonicalWord w}` of canonical words and
`KiselmanMonoid α`. -/
@[expose]
noncomputable def canonicalEquiv :
    {w : FreeMonoid α // IsCanonicalWord w} ≃ KiselmanMonoid α where
  toFun w := mk w.val
  invFun x := ⟨x.toCanonicalWord, isCanonicalWord_toCanonicalWord x⟩
  left_inv w := Subtype.ext w.property.can_eq_self
  right_inv x := mk_toCanonicalWord x

/-- Definitional unfolding of `KiselmanMonoid.canonicalEquiv`. -/
theorem canonicalEquiv_def (w : {w : FreeMonoid α // IsCanonicalWord w}) :
    canonicalEquiv w = mk w.val := rfl

/-- Evaluation of `KiselmanMonoid.canonicalEquiv` on a canonical word. -/
@[simp, grind =] theorem canonicalEquiv_apply (w : {w : FreeMonoid α // IsCanonicalWord w}) :
    canonicalEquiv w = mk w.val := rfl

/-- Underlying word of `(KiselmanMonoid.canonicalEquiv).symm x` is `x.toCanonicalWord`. -/
@[simp, grind =] theorem canonicalEquiv_symm_apply (x : KiselmanMonoid α) :
    (canonicalEquiv.symm x).val = x.toCanonicalWord := rfl

/-- Every single-step deletion produces a scattered subword (`List.Sublist`). -/
theorem sublist_of_step {u v : FreeMonoid α} (h : Step α u v) : v.toList <+ u.toList := by
  rw [step_iff] at h; rcases h with ⟨i, p, s, q, rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]
    exact List.Sublist.append_left
      (List.Sublist.cons_cons i (List.Sublist.append_left (List.sublist_cons_self i q.toList) _)) _
  · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]
    exact List.Sublist.append_left (List.sublist_cons_self i (s.toList ++ ([i] ++ q.toList))) _

/-- Multi-step deletion derivations produce scattered subwords (`List.Sublist`). -/
theorem sublist_of_stepsTo {u v : FreeMonoid α} (h : StepsTo α u v) : v.toList <+ u.toList := by
  induction h with | refl => exact List.Sublist.refl _ | tail _ hs ih =>
    exact (sublist_of_step hs).trans ih

/-- For every word `w : FreeMonoid α`, `(can w).toList` is a scattered subword of `w.toList`. -/
theorem can_sublist (w : FreeMonoid α) : (can w).toList <+ w.toList :=
  sublist_of_stepsTo (stepsTo_can w)
end ConvergenceAndNormalForm

/-! ### Section 3: Content Homomorphism, Order-Embedding Injectivity & Dual Canonical Words -/

section ContentAndSubmonoids
variable {α : Type u} [LinearOrder α]

private lemma mem_toList_iff_of_step {u v : FreeMonoid α} (h : Step α u v) (a : α) :
    a ∈ v.toList ↔ a ∈ u.toList := by
  rw [step_iff] at h; rcases h with ⟨i, p, s, q, rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append, List.mem_singleton] <;>
    tauto

/-- Single-step deletion preserves the `Finset` of occurring letters. -/
theorem toFinset_eq_of_step {u v : FreeMonoid α} (h : Step α u v) :
    v.toList.toFinset = u.toList.toFinset := by
  ext a; simp only [List.mem_toFinset]; exact mem_toList_iff_of_step h a

/-- Multi-step deletion derivations preserve the `Finset` of occurring letters. -/
theorem toFinset_eq_of_stepsTo {u v : FreeMonoid α} (h : StepsTo α u v) :
    v.toList.toFinset = u.toList.toFinset := by
  induction h with | refl => rfl | tail _ hstep ih => exact (toFinset_eq_of_step hstep).trans ih

/-- Canonical reduction preserves the `Finset` of occurring letters. -/
@[simp, grind =] theorem toFinset_can (w : FreeMonoid α) :
    (can w).toList.toFinset = w.toList.toFinset := toFinset_eq_of_stepsTo (stepsTo_can w)

/-- A letter occurs in `can w` if and only if it occurs in `w`. -/
@[simp, grind =] theorem mem_can_toList_iff {w : FreeMonoid α} {i : α} :
    i ∈ (can w).toList ↔ i ∈ w.toList := by
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp (toFinset_can w) i

/-- **Content** `c(x) : Finset α` of an element `x : KiselmanMonoid α`, defined as the finite set
of generators occurring in `x.toCanonicalWord`. -/
@[expose]
noncomputable def content (x : KiselmanMonoid α) : Finset α := x.toCanonicalWord.toList.toFinset

/-- Definitional unfolding of `KiselmanMonoid.content`. -/
theorem content_def (x : KiselmanMonoid α) : x.content = x.toCanonicalWord.toList.toFinset := rfl

/-- Content of `mk w` equals `w.toList.toFinset`. -/
@[simp, grind =] theorem content_mk (w : FreeMonoid α) : (mk w).content = w.toList.toFinset := by
  rw [content_def, toCanonicalWord_mk, toFinset_can]

/-- Content of the identity element `1` is `∅`. -/
@[simp, grind =] theorem content_one : (1 : KiselmanMonoid α).content = ∅ := by
  rw [content_def, toCanonicalWord_one]; simp

/-- Content of a generator `of i` is `{i}`. -/
@[simp, grind =] theorem content_of (i : α) : (of i).content = {i} := by
  rw [content_def, toCanonicalWord_of]; simp

/-- **Content homomorphism property**: `(x * y).content = x.content ∪ y.content`. -/
@[simp, grind =] theorem content_mul (x y : KiselmanMonoid α) :
    (x * y).content = x.content ∪ y.content := by
  induction x with | _ u => induction y with | _ v =>
    rw [← map_mul, content_mk, content_mk, content_mk, FreeMonoid.toList_mul, List.toFinset_append]

/-- An element `x : KiselmanMonoid α` has empty content if and only if `x = 1`. -/
@[simp, grind =] theorem content_eq_empty_iff {x : KiselmanMonoid α} : x.content = ∅ ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ content_one⟩
  rw [content_def, List.toFinset_eq_empty_iff] at h
  have hw : x.toCanonicalWord = 1 := FreeMonoid.ext h
  rw [← mk_toCanonicalWord x, hw, map_one]

/-- Membership in `x.content` coincides with letter occurrence in `x.toCanonicalWord.toList`. -/
theorem mem_content_iff {x : KiselmanMonoid α} {i : α} :
    i ∈ x.content ↔ i ∈ x.toCanonicalWord.toList := List.mem_toFinset

/-- Surjectivity of `content : KiselmanMonoid α → Finset α`. -/
theorem content_surjective : Function.Surjective (content (α := α)) := fun s ↦
  ⟨mk (FreeMonoid.ofList s.toList), by simp⟩

/-- Mapping a word along an order embedding `e : β ↪o α` preserves and reflects canonical words. -/
theorem isCanonicalWord_map_iff {β : Type v} [LinearOrder β] (e : β ↪o α) {w : FreeMonoid β} :
    IsCanonicalWord (FreeMonoid.map e w) ↔ IsCanonicalWord w := by
  constructor
  · rintro hw b p u q rfl
    have hmap : FreeMonoid.map e (p * (FreeMonoid.of b * u * FreeMonoid.of b) * q) =
        FreeMonoid.map e p *
          (FreeMonoid.of (e b) * FreeMonoid.map e u * FreeMonoid.of (e b)) *
          FreeMonoid.map e q := by simp only [map_mul, FreeMonoid.map_of]
    rcases hw (e b) (FreeMonoid.map e p) (FreeMonoid.map e u) (FreeMonoid.map e q) hmap with
      ⟨⟨j', hj', hij'⟩, ⟨k', hk', hki'⟩⟩
    rw [FreeMonoid.toList_map, List.mem_map] at hj' hk'
    rcases hj' with ⟨j, hj, rfl⟩; rcases hk' with ⟨k, hk, rfl⟩
    exact ⟨⟨j, hj, e.lt_iff_lt.mp hij'⟩, ⟨k, hk, e.lt_iff_lt.mp hki'⟩⟩
  · intro hw i P U Q hP
    have hlist : w.toList.map e = P.toList ++ ([i] ++ (U.toList ++ ([i] ++ Q.toList))) := by
      simpa only [FreeMonoid.toList_map, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.append_assoc] using congr_arg FreeMonoid.toList hP
    rcases map_eq_append_split hlist with ⟨pL, rest1, hwL, _, hrest1⟩
    rcases map_eq_append_split hrest1 with ⟨b1L, rest2, rfl, hb1L, hrest2⟩
    rcases map_eq_append_split hrest2 with ⟨uL, rest3, rfl, huL, hrest3⟩
    rcases map_eq_append_split hrest3 with ⟨b2L, qL, rfl, hb2L, _⟩
    rcases List.map_eq_singleton_iff.mp hb1L with ⟨b₁, rfl, hb₁⟩
    rcases List.map_eq_singleton_iff.mp hb2L with ⟨b₂, rfl, hb₂⟩
    obtain rfl : b₁ = b₂ := e.injective (hb₁.trans hb₂.symm)
    have hw_eq : w = FreeMonoid.ofList pL *
        (FreeMonoid.of b₁ * FreeMonoid.ofList uL * FreeMonoid.of b₁) * FreeMonoid.ofList qL :=
      FreeMonoid.ext (by simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
        FreeMonoid.toList_of, List.append_assoc] using hwL)
    rcases hw b₁ (FreeMonoid.ofList pL) (FreeMonoid.ofList uL) (FreeMonoid.ofList qL) hw_eq with
      ⟨⟨j, hj, hbj⟩, ⟨k, hk, hkb⟩⟩
    rw [FreeMonoid.toList_ofList] at hj hk
    exact ⟨⟨e j, huL ▸ List.mem_map_of_mem hj, hb₁ ▸ e.lt_iff_lt.mpr hbj⟩,
      ⟨e k, huL ▸ List.mem_map_of_mem hk, hb₁ ▸ e.lt_iff_lt.mpr hkb⟩⟩

private lemma step_map_orderEmb {β : Type v} [LinearOrder β] (e : β ↪o α)
    {u v : FreeMonoid β} (h : Step β u v) : Step α (FreeMonoid.map e u) (FreeMonoid.map e v) := by
  rw [step_iff] at h ⊢; rcases h with ⟨b, p, s, q, rfl, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩
  · refine ⟨e b, FreeMonoid.map e p, FreeMonoid.map e s, FreeMonoid.map e q,
      by simp only [map_mul, FreeMonoid.map_of],
      Or.inl ⟨?_, by simp only [map_mul, FreeMonoid.map_of]⟩⟩
    intro k hk; rw [FreeMonoid.toList_map, List.mem_map] at hk
    rcases hk with ⟨b', hb', rfl⟩; exact e.lt_iff_lt.mpr (hs b' hb')
  · refine ⟨e b, FreeMonoid.map e p, FreeMonoid.map e s, FreeMonoid.map e q,
      by simp only [map_mul, FreeMonoid.map_of],
      Or.inr ⟨?_, by simp only [map_mul, FreeMonoid.map_of]⟩⟩
    intro j hj; rw [FreeMonoid.toList_map, List.mem_map] at hj
    rcases hj with ⟨b', hb', rfl⟩; exact e.lt_iff_lt.mpr (hs b' hb')

private lemma stepsTo_map_orderEmb {β : Type v} [LinearOrder β] (e : β ↪o α)
    {u v : FreeMonoid β} (h : StepsTo β u v) :
    StepsTo α (FreeMonoid.map e u) (FreeMonoid.map e v) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail (step_map_orderEmb e hs)

/-- Canonical reduction commutes with `FreeMonoid.map e` for any order embedding `e : β ↪o α`. -/
@[simp, grind =] theorem can_map {β : Type v} [LinearOrder β] (e : β ↪o α) (w : FreeMonoid β) :
    can (FreeMonoid.map e w) = FreeMonoid.map e (can w) :=
  (isConvergentSystem_stepRule.eq_normalForm_of_rewritesTo_of_isRewriteIrreducible
    (stepsTo_map_orderEmb e (stepsTo_can w))
    ((isCanonicalWord_iff_isRewriteIrreducible _).mp
      ((isCanonicalWord_map_iff e).mpr (isCanonicalWord_can w)))).symm

/-- `toCanonicalWord` intertwines `mapEmb e` with `FreeMonoid.map e` for any `e : β ↪o α`. -/
@[simp, grind =] theorem toCanonicalWord_mapEmb {β : Type v} [LinearOrder β] (e : β ↪o α)
    (x : KiselmanMonoid β) : (mapEmb e x).toCanonicalWord = FreeMonoid.map e x.toCanonicalWord := by
  induction x with | _ w => simp

/-- **Injectivity of functorial maps along order embeddings**: for every `e : β ↪o α`,
`mapEmb e : KiselmanMonoid β →* KiselmanMonoid α` is injective. -/
theorem mapEmb_injective {β : Type v} [LinearOrder β] (e : β ↪o α) :
    Function.Injective (mapEmb e) := by
  intro x y h; apply toCanonicalWord_injective
  have hmap : FreeMonoid.map e x.toCanonicalWord = FreeMonoid.map e y.toCanonicalWord := by
    rw [← toCanonicalWord_mapEmb, ← toCanonicalWord_mapEmb, h]
  exact FreeMonoid.ext ((List.map_injective_iff.mpr e.injective)
    (by simpa only [FreeMonoid.toList_map] using congr_arg FreeMonoid.toList hmap))

private lemma mk_mem_closure_image_of_of_forall_mem {S : Set α} {w : FreeMonoid α}
    (hw : ∀ a ∈ w.toList, a ∈ S) : mk w ∈ Submonoid.closure (of '' S) := by
  induction w with
  | one => exact Submonoid.one_mem _
  | of a => exact Submonoid.subset_closure ⟨a, hw a (by simp), rfl⟩
  | mul u v hu hv =>
    simp only [FreeMonoid.toList_mul, List.mem_append] at hw; rw [map_mul]
    exact Submonoid.mul_mem _ (hu fun a ha ↦ hw a (Or.inl ha)) (hv fun a ha ↦ hw a (Or.inr ha))

/-- An element `x : KiselmanMonoid α` belongs to the submonoid generated by `of '' S` (`S : Set α`)
if and only if `(x.content : Set α) ⊆ S`. -/
theorem mem_closure_image_of_iff {S : Set α} {x : KiselmanMonoid α} :
    x ∈ Submonoid.closure (of '' S) ↔ (x.content : Set α) ⊆ S := by
  constructor
  · refine Submonoid.closure_induction ?_ (by simp) ?_
    · rintro _ ⟨a, ha, rfl⟩ b hb
      rw [Finset.mem_coe, content_of, Finset.mem_singleton] at hb; exact hb ▸ ha
    · intro y z _ _ hy hz b hb
      rw [Finset.mem_coe, content_mul, Finset.mem_union] at hb
      exact hb.elim (fun h ↦ hy h) (fun h ↦ hz h)
  · intro hsub; rw [← mk_toCanonicalWord x]
    exact mk_mem_closure_image_of_of_forall_mem fun a ha ↦
      hsub (Finset.mem_coe.mpr (mem_content_iff.mpr ha))

/-- Every image under `mapEmb (OrderEmbedding.subtype (· ∈ S))` lies in
`Submonoid.closure (of '' S)`. -/
theorem mapEmb_subtype_mem_closure (S : Set α) (y : KiselmanMonoid ↥S) :
    mapEmb (OrderEmbedding.subtype (· ∈ S)) y ∈ Submonoid.closure (of '' S) := by
  rw [mem_closure_image_of_iff]; induction y with | _ w =>
  intro a ha
  rw [mapEmb_mk, Finset.mem_coe, content_mk, List.mem_toFinset, FreeMonoid.toList_map,
    List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩; exact b.property

/-- Canonical monoid isomorphism between the submonoid of `KiselmanMonoid α` generated by
`of '' S` and `KiselmanMonoid ↥S` for any subset `S : Set α`. -/
@[expose]
noncomputable def submonoidClosureEquiv (S : Set α) :
    ↥(Submonoid.closure (of '' S)) ≃* KiselmanMonoid ↥S :=
  (MulEquiv.ofBijective
    ((mapEmb (OrderEmbedding.subtype (· ∈ S))).codRestrict (Submonoid.closure (of '' S))
      (mapEmb_subtype_mem_closure S))
    ⟨fun _ _ h ↦ mapEmb_injective (OrderEmbedding.subtype (· ∈ S)) (congr_arg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨y, rfl⟩ : ∃ y : KiselmanMonoid ↥S,
            mapEmb (OrderEmbedding.subtype (· ∈ S)) y = x := by
          refine Submonoid.closure_induction ?_ ⟨1, map_one _⟩ ?_ hx
          · rintro _ ⟨a, ha, rfl⟩; exact ⟨of ⟨a, ha⟩, rfl⟩
          · rintro _ _ _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, map_mul _ y₁ y₂⟩
        exact ⟨y, rfl⟩⟩).symm

/-- Coercion of `(submonoidClosureEquiv S).symm y` into `KiselmanMonoid α` is `mapEmb`. -/
@[simp, grind =] theorem coe_submonoidClosureEquiv_symm (S : Set α) (y : KiselmanMonoid ↥S) :
    ((submonoidClosureEquiv S).symm y : KiselmanMonoid α) =
      mapEmb (OrderEmbedding.subtype (· ∈ S)) y := rfl

/-- `submonoidClosureEquiv S` sends generator `of a` (`a ∈ S`) to `of ⟨a, ha⟩`. -/
@[simp, grind =] theorem submonoidClosureEquiv_of (S : Set α) (a : α) (ha : a ∈ S) :
    submonoidClosureEquiv S ⟨of a, Submonoid.subset_closure ⟨a, ha, rfl⟩⟩ = of ⟨a, ha⟩ := by
  apply (submonoidClosureEquiv S).symm.injective; rw [MulEquiv.symm_apply_apply]; ext; simp

/-- Canonical monoid isomorphism between the submonoid of `KiselmanMonoid α` generated by a finite
subset `I : Finset α` and `KiselmanMonoid (Fin I.card)`. -/
@[expose]
noncomputable def finsetClosureEquiv (I : Finset α) :
    ↥(Submonoid.closure (of '' (I : Set α))) ≃* KiselmanMonoid (Fin I.card) :=
  (submonoidClosureEquiv (I : Set α)).trans (mapOrderIso (I.orderIsoOfFin rfl).symm)

/-- Definitional unfolding of `KiselmanMonoid.finsetClosureEquiv`. -/
theorem finsetClosureEquiv_def (I : Finset α) :
    finsetClosureEquiv I =
      (submonoidClosureEquiv (I : Set α)).trans (mapOrderIso (I.orderIsoOfFin rfl).symm) := rfl

/-- Inverse of `finsetClosureEquiv I` sends `of i` to `of (I.orderEmbOfFin rfl i)`. -/
@[simp, grind =] theorem coe_finsetClosureEquiv_symm_of (I : Finset α) (i : Fin I.card) :
    (((finsetClosureEquiv I).symm (of i) : ↥(Submonoid.closure (of '' (I : Set α)))) :
      KiselmanMonoid α) = of (I.orderEmbOfFin rfl i) := by
  rw [finsetClosureEquiv_def, MulEquiv.symm_trans_apply, mapOrderIso_symm, OrderIso.symm_symm,
    mapOrderIso_of, coe_submonoidClosureEquiv_symm, mapEmb_of]; rfl

private lemma isCanonicalWord_of_map_anti {γ δ : Type*} [LinearOrder γ] [LinearOrder δ]
    (f : γ → δ) (hf : ∀ x y : γ, f x < f y ↔ y < x) {w : FreeMonoid γ}
    (hw : IsCanonicalWord (FreeMonoid.map f w)) : IsCanonicalWord w := by
  rintro c p u q rfl
  have hmap : FreeMonoid.map f (p * (FreeMonoid.of c * u * FreeMonoid.of c) * q) =
      FreeMonoid.map f p *
        (FreeMonoid.of (f c) * FreeMonoid.map f u * FreeMonoid.of (f c)) *
        FreeMonoid.map f q := by simp only [map_mul, FreeMonoid.map_of]
  rcases hw (f c) (FreeMonoid.map f p) (FreeMonoid.map f u) (FreeMonoid.map f q) hmap with
    ⟨⟨j', hj', hij'⟩, ⟨k', hk', hki'⟩⟩
  rw [FreeMonoid.toList_map, List.mem_map] at hj' hk'
  rcases hj' with ⟨k, hk, rfl⟩; rcases hk' with ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj, (hf j c).mp hki'⟩, ⟨k, hk, (hf c k).mp hij'⟩⟩

private lemma isCanonicalWord_map_ofDual_iff {β : Type v} [LinearOrder β] {w : FreeMonoid βᵒᵈ} :
    IsCanonicalWord (FreeMonoid.map OrderDual.ofDual w) ↔ IsCanonicalWord w := by
  have hinv : FreeMonoid.map OrderDual.toDual (FreeMonoid.map OrderDual.ofDual w) = w := by
    induction w with | one => rfl | of _ => rfl | mul _ _ hx hy => simp [hx, hy]
  exact ⟨isCanonicalWord_of_map_anti OrderDual.ofDual fun _ _ ↦ Iff.rfl,
    fun hw ↦ isCanonicalWord_of_map_anti OrderDual.toDual (fun _ _ ↦ Iff.rfl) (hinv.symm ▸ hw)⟩

/-- Mapping a word along an order-reversing bijection `e : α ≃o βᵒᵈ` preserves and reflects
canonical words. -/
theorem isCanonicalWord_map_orderDual_iff {β : Type v} [LinearOrder β] (e : α ≃o βᵒᵈ)
    {w : FreeMonoid α} :
    IsCanonicalWord (FreeMonoid.map (fun a ↦ OrderDual.ofDual (e a)) w) ↔ IsCanonicalWord w := by
  have hcomp : FreeMonoid.map (fun a ↦ OrderDual.ofDual (e a)) w =
      FreeMonoid.map OrderDual.ofDual (FreeMonoid.map e.toOrderEmbedding w) := by
    induction w with | one => rfl | of _ => rfl | mul _ _ hu hv => simp [hu, hv]
  rw [hcomp, isCanonicalWord_map_ofDual_iff, isCanonicalWord_map_iff e.toOrderEmbedding]

/-- Letterwise reversal `Fin.rev` on `FreeMonoid (Fin n)` preserves and reflects canonical words. -/
theorem isCanonicalWord_map_finRev_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    IsCanonicalWord (FreeMonoid.map Fin.rev w) ↔ IsCanonicalWord w :=
  isCanonicalWord_map_orderDual_iff (finRevOrderIso n).symm
end ContentAndSubmonoids
end PaperLib.KiselmanMonoid
