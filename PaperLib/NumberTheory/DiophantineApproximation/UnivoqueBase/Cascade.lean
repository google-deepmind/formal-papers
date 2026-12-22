module

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Components
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Thue–Morse Cascade Sequences and Zero Hausdorff Dimension

Defines the generalized Thue–Morse cascade predicate `IsCascadeSeq` associated with an admissible
block `t`, establishes closure under digitwise reflection together with the cascade property for
`gtmLimit t` and for code sequences in `univoqueCodeSet M (univoqueComponentRight M t)` starting
with `gtmPrefix t 0` below `gtmLimit t`, and proves that the base-`(M + 1)` projection of all
cascade sequences and their finite pre-shifts has Hausdorff dimension zero (under standard Lean
axioms).

## Main declarations

* `PaperLib.Real.BetaExpansion.IsCascadeSeq`, `PaperLib.Real.BetaExpansion.isCascadeSeq_def`,
  `PaperLib.Real.BetaExpansion.isCascadeSeq_iff`: generalized Thue–Morse cascade predicate with the
  preceding-digit guard.
* `PaperLib.Real.BetaExpansion.IsCascadeSeq.reflectSeq`: reflection invariance of `IsCascadeSeq`.
* `PaperLib.Real.BetaExpansion.isCascadeSeq_gtmLimit`: witness that `gtmLimit t` is a cascade
  sequence for every admissible block `t`.
* `PaperLib.Real.BetaExpansion.isCascadeSeq_of_mem_univoqueCodeSet_univoqueComponentRight`: cascade
  membership criterion at a component right endpoint `univoqueComponentRight M t`.
* `PaperLib.Real.BetaExpansion.dimH_piBase_isCascadeSeq`,
  `PaperLib.Real.BetaExpansion.dimH_piBase_exists_shift_isCascadeSeq`: zero Hausdorff dimension of
  cascade sequences and eventually cascade sequences under `piBase ((M : ℝ) + 1)`.

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

open scoped ENNReal NNReal

/-! ### Generalized Thue–Morse Cascade Predicate and Membership Criteria -/

section CascadeDef

/-- Generalized Thue–Morse cascade predicate for a digit sequence `d : ℕ → Fin (M + 1)` relative
to a finite block `t`, guarding the step rule at positive offsets `v` by `d (v - 1) < Fin.last M`
when `b = true` and `0 < d (v - 1)` when `b = false`. -/
def IsCascadeSeq {M : ℕ} (t : List (Fin (M + 1))) (d : ℕ → Fin (M + 1)) : Prop :=
  (∃ b₀ : Bool, List.ofFn (fun j : Fin t.length ↦ d j) =
      if b₀ then gtmPrefix t 0 else reflectWord (gtmPrefix t 0)) ∧
    ∀ (n v : ℕ) (b : Bool),
      (0 < v → if b then d (v - 1) < Fin.last M else 0 < d (v - 1)) →
      List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + j)) =
        (if b then gtmPrefix t n else reflectWord (gtmPrefix t n)) →
      List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + 2 ^ n * t.length + j)) =
        (if !b then gtmPrefix t n else reflectWord (gtmPrefix t n)) ∨
      List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d (v + j)) =
        (if b then gtmPrefix t (n + 1) else reflectWord (gtmPrefix t (n + 1)))

/-- Definitional unfolding of `IsCascadeSeq`. -/
lemma isCascadeSeq_def {M : ℕ} (t : List (Fin (M + 1))) (d : ℕ → Fin (M + 1)) :
    IsCascadeSeq t d ↔
      (∃ b₀ : Bool, List.ofFn (fun j : Fin t.length ↦ d j) =
          if b₀ then gtmPrefix t 0 else reflectWord (gtmPrefix t 0)) ∧
        ∀ (n v : ℕ) (b : Bool),
          (0 < v → if b then d (v - 1) < Fin.last M else 0 < d (v - 1)) →
          List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + j)) =
            (if b then gtmPrefix t n else reflectWord (gtmPrefix t n)) →
          List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + 2 ^ n * t.length + j)) =
            (if !b then gtmPrefix t n else reflectWord (gtmPrefix t n)) ∨
          List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d (v + j)) =
            (if b then gtmPrefix t (n + 1) else reflectWord (gtmPrefix t (n + 1))) :=
  Iff.rfl

/-- Simp-normal characterization of `IsCascadeSeq`. -/
@[grind =]
lemma isCascadeSeq_iff {M : ℕ} {t : List (Fin (M + 1))} {d : ℕ → Fin (M + 1)} :
    IsCascadeSeq t d ↔
      (∃ b₀ : Bool, List.ofFn (fun j : Fin t.length ↦ d j) =
          if b₀ then gtmPrefix t 0 else reflectWord (gtmPrefix t 0)) ∧
        ∀ (n v : ℕ) (b : Bool),
          (0 < v → if b then d (v - 1) < Fin.last M else 0 < d (v - 1)) →
          List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + j)) =
            (if b then gtmPrefix t n else reflectWord (gtmPrefix t n)) →
          List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + 2 ^ n * t.length + j)) =
            (if !b then gtmPrefix t n else reflectWord (gtmPrefix t n)) ∨
          List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d (v + j)) =
            (if b then gtmPrefix t (n + 1) else reflectWord (gtmPrefix t (n + 1))) :=
  isCascadeSeq_def t d

private def cascadeBlock {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (b : Bool) :
    List (Fin (M + 1)) :=
  if b then gtmPrefix t n else reflectWord (gtmPrefix t n)

@[simp] private lemma cascadeBlock_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (b : Bool) :
    (cascadeBlock t n b).length = 2 ^ n * t.length := by cases b <;> simp [cascadeBlock]

private lemma cascadeBlock_ne_nil {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ)
    (b : Bool) : cascadeBlock t n b ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, cascadeBlock_length]
  exact Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)

private lemma list_ofFn_reflectSeq {M : ℕ} (d : ℕ → Fin (M + 1)) (L v : ℕ) :
    List.ofFn (fun j : Fin L ↦ reflectSeq d (v + j)) =
      reflectWord (List.ofFn (fun j : Fin L ↦ d (v + j))) :=
  List.ext_getElem (by simp) fun j hj _ ↦ by
    simp [List.getElem_ofFn, reflectWord_getElem, reflectSeq_apply]

private lemma reflectWord_cascadeBlock {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (b : Bool) :
    reflectWord (cascadeBlock t n b) = cascadeBlock t n (!b) := by
  cases b <;> simp [cascadeBlock, reflectWord_reflectWord]

/-- Digitwise reflection preserves the generalized Thue–Morse cascade property. -/
theorem IsCascadeSeq.reflectSeq {M : ℕ} {t : List (Fin (M + 1))} {d : ℕ → Fin (M + 1)}
    (hd : IsCascadeSeq t d) : IsCascadeSeq t (reflectSeq d) := by
  obtain ⟨⟨b₀, hb₀⟩, hstep⟩ := hd
  refine ⟨⟨!b₀, ?_⟩, fun n v b hprev hpre ↦ ?_⟩
  · have hfn := list_ofFn_reflectSeq d t.length 0
    simp only [zero_add] at hfn
    rw [hfn, hb₀]
    exact reflectWord_cascadeBlock t 0 b₀
  · have hprev' : 0 < v → if !b then d (v - 1) < Fin.last M else 0 < d (v - 1) := fun hv ↦ by
      have hp := hprev hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, reflectSeq_apply,
          Fin.lt_def, Fin.val_zero, Fin.val_rev, Fin.val_last] at hp ⊢
        have := (d (v - 1)).isLt
        omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, reflectSeq_apply,
          Fin.lt_def, Fin.val_rev, Fin.val_last, Fin.val_zero] at hp ⊢
        omega
    have hpre' : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ d (v + j)) =
        cascadeBlock t n (!b) := by
      rw [← reflectWord_reflectWord (List.ofFn _), ← list_ofFn_reflectSeq, hpre]
      exact reflectWord_cascadeBlock t n b
    rcases hstep n v (!b) hprev' hpre' with h1 | h2
    · left
      rw [list_ofFn_reflectSeq, h1]
      simpa [cascadeBlock] using reflectWord_cascadeBlock t n (!!b)
    · right
      rw [list_ofFn_reflectSeq, h2]
      simpa [cascadeBlock] using reflectWord_cascadeBlock t (n + 1) (!b)

private lemma list_ofFn_eq_iff {α : Type*} {L : ℕ} {f : ℕ → α} {v : ℕ} {w : List α}
    (hw : w.length = L) :
    List.ofFn (fun j : Fin L ↦ f (v + j)) = w ↔
      ∀ j (hj : j < L), f (v + j) = w[j]'(hw ▸ hj) := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ List.ext_getElem (by simp [hw]) fun j hj _ ↦ ?_⟩
  · have hget := congrArg (fun l ↦ l[j]?) h
    rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hj),
      List.getElem?_eq_getElem (by rw [hw]; exact hj), List.getElem_ofFn] at hget
    exact Option.some.inj hget
  · rw [List.getElem_ofFn]; exact h j (by simp only [List.length_ofFn] at hj; exact hj)

private lemma list_ofFn_pow_succ_eq {α : Type*} (f : ℕ → α) (v n p : ℕ) :
    List.ofFn (fun j : Fin (2 ^ (n + 1) * p) ↦ f (v + j)) =
      List.ofFn (fun j : Fin (2 ^ n * p) ↦ f (v + j)) ++
        List.ofFn (fun j : Fin (2 ^ n * p) ↦ f (v + 2 ^ n * p + j)) := by
  have hlen : 2 ^ (n + 1) * p = 2 ^ n * p + 2 ^ n * p := by rw [pow_succ']; ring
  refine List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hjL : j < 2 ^ n * p
  · rw [List.getElem_append_left (by simp [hjL]), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; congr 1; simp; omega

private lemma gtmPrefix_eq_wordSucc_gtmIter {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n : ℕ) : gtmPrefix t n = wordSucc (gtmIter t n) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < 2 ^ n * t.length := by simpa using hi
  have h1 := congrFun (gtmLimit_eq_prependWord_gtmPrefix ht n) i
  rw [prependWord_of_lt _ _ (by simpa using hi')] at h1
  exact h1.symm.trans (gtmLimit_eq_wordSucc_gtmIter ht n i hi')

private lemma gtmPrefix_getLast_pos {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    (n : ℕ) : 0 < (gtmPrefix t n).getLast (cascadeBlock_ne_nil ht.ne_nil n true) := by
  have hn_ne := gtmIter_ne_nil ht.ne_nil n
  have hlast := gtmIter_getLast_lt ht.ne_nil ht.getLast_lt n
  have hM : 0 < M := by have : ((gtmIter t n).getLast hn_ne : ℕ) < M := hlast; omega
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)
  have hget : (gtmPrefix t n).getLast (cascadeBlock_ne_nil ht.ne_nil n true) =
      (gtmIter t n).getLast hn_ne + 1 := by
    have heq := gtmPrefix_eq_wordSucc_gtmIter ht.ne_nil n
    have hws_ne : wordSucc (gtmIter t n) ≠ [] := by simpa using hn_ne
    have hgl : (gtmPrefix t n).getLast (cascadeBlock_ne_nil ht.ne_nil n true) =
        (wordSucc (gtmIter t n)).getLast hws_ne := by simp only [heq]
    rw [hgl, wordSucc_getLast hn_ne]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hlast h
  rw [hget, Fin.lt_def, Fin.val_zero, Fin.val_add, h1]
  have hltM : ((gtmIter t n).getLast hn_ne : ℕ) + 1 < M + 1 := by
    have : ((gtmIter t n).getLast hn_ne : ℕ) < M := hlast; omega
  rw [Nat.mod_eq_of_lt hltM]; omega

private lemma reflect_gtmPrefix_getLast_lt {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    (reflectWord (gtmPrefix t n)).getLast (cascadeBlock_ne_nil ht.ne_nil n false) <
      Fin.last M := by
  have hp : 0 < (gtmPrefix t n).length := by
    rw [gtmPrefix_length]; exact Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hne : gtmPrefix t n ≠ [] := cascadeBlock_ne_nil ht.ne_nil n true
  have href : reflectWord (gtmPrefix t n) ≠ [] := cascadeBlock_ne_nil ht.ne_nil n false
  have hpos := gtmPrefix_getLast_pos ht n
  rw [List.getLast_eq_getElem hne] at hpos
  rw [List.getLast_eq_getElem href]
  simp only [reflectWord_length, reflectWord_getElem, Fin.lt_def, Fin.val_rev, Fin.val_last]
  have : 0 < ((gtmPrefix t n)[(gtmPrefix t n).length - 1]'(Nat.sub_lt hp zero_lt_one) : ℕ) := hpos
  omega

private lemma cascadeBlock_getElem_eq {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) (b : Bool) {j : ℕ} (hj : j < 2 ^ n * t.length) :
    (cascadeBlock t n b)[j]'(by rw [cascadeBlock_length]; exact hj) =
      if b then gtmLimit t j else reflectSeq (gtmLimit t) j := by
  have h1 : (gtmPrefix t n)[j]'(by rw [gtmPrefix_length]; exact hj) = gtmLimit t j := by
    have hp := congrFun (gtmLimit_eq_prependWord_gtmPrefix ht.ne_nil n) j
    rw [prependWord_of_lt _ _ (by rw [gtmPrefix_length]; exact hj)] at hp
    exact hp.symm
  cases b <;> simp [cascadeBlock, h1, reflectSeq_apply]

private lemma cascadeBlock_getElem_last_pos {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    0 < (cascadeBlock t n true)[2 ^ n * t.length - 1]'(by
      rw [cascadeBlock_length]
      exact Nat.sub_lt (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos) zero_lt_one) := by
  have hne : gtmPrefix t n ≠ [] := cascadeBlock_ne_nil ht.ne_nil n true
  have hpos := gtmPrefix_getLast_pos ht n
  rw [List.getLast_eq_getElem hne] at hpos
  exact lt_of_lt_of_eq hpos (by dsimp [cascadeBlock]; congr 1; simp [gtmPrefix_length])

private lemma cascadeBlock_getElem_last_lt {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    (cascadeBlock t n false)[2 ^ n * t.length - 1]'(by
      rw [cascadeBlock_length]
      exact Nat.sub_lt (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos) zero_lt_one) <
      Fin.last M := by
  have href : reflectWord (gtmPrefix t n) ≠ [] := cascadeBlock_ne_nil ht.ne_nil n false
  have hlt := reflect_gtmPrefix_getLast_lt ht n
  rw [List.getLast_eq_getElem href] at hlt
  exact lt_of_eq_of_lt (by dsimp [cascadeBlock]; congr 1; simp [gtmPrefix_length]) hlt

private lemma word_eq_or_wordSucc_of_sandwich {M : ℕ} {u x : List (Fin (M + 1))} (hu : u ≠ [])
    (hlen : u.length = x.length) (hlast : u.getLast hu < Fin.last M)
    (h1 : wordLe u x) (h2 : wordLe x (wordSucc u)) : x = u ∨ x = wordSucc u := by
  rcases (wordLe_iff_eq_or_wordLt hlen).mp h1 with rfl | hlt
  · exact Or.inl rfl
  · right
    have heq_seq := toLex.injective
      (le_antisymm ((wordLe_def _ _).mp h2)
        ((wordLe_def _ _).mp ((wordSucc_le_iff_wordLt hu hlen hlast).mpr hlt)))
    refine List.ext_getElem (hlen.symm.trans (wordSucc_length u).symm) fun i hi _ ↦ ?_
    simpa only [appendZeroSeq_of_lt _ hi,
      appendZeroSeq_of_lt _ (by rw [wordSucc_length, hlen]; exact hi)] using congrFun heq_seq i

private lemma wordLe_ofFn_of_toLex_le {M : ℕ} {α β : ℕ → Fin (M + 1)} {k : ℕ}
    (h : toLex α ≤ toLex β) :
    wordLe (List.ofFn fun i : Fin k ↦ α i) (List.ofFn fun i : Fin k ↦ β i) := by
  rw [wordLe_def, lexLe_iff_prefix]
  intro n hpre
  by_cases hn : n < k
  · rw [appendZeroSeq_of_lt _ (by simp [hn]), appendZeroSeq_of_lt _ (by simp [hn]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact Pi.apply_le_of_toLex h fun i hi ↦ by
      have h1 := hpre i hi
      rwa [appendZeroSeq_of_lt _ (by simp [hi.trans hn]),
        appendZeroSeq_of_lt _ (by simp [hi.trans hn]), List.getElem_ofFn, List.getElem_ofFn] at h1
  · rw [appendZeroSeq_of_le _ (by simp; omega), appendZeroSeq_of_le _ (by simp; omega)]

private lemma cascade_step_of_lex_bounds_true {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n v : ℕ} {e : ℕ → Fin (M + 1)}
    (hpre : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ e (v + j)) = cascadeBlock t n true)
    (hle1 : toLex (shiftSeq^[v] e) ≤ toLex (gtmLimit t))
    (hle2 : toLex (reflectSeq (gtmLimit t)) ≤ toLex (shiftSeq^[v + 2 ^ n * t.length] e)) :
    List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ e (v + 2 ^ n * t.length + j)) =
        cascadeBlock t n false ∨
      List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ e (v + j)) =
        cascadeBlock t (n + 1) true := by
  let x := List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ e (v + 2 ^ n * t.length + j))
  have hα_next : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦
      shiftSeq^[2 ^ n * t.length] (gtmLimit t) j) = wordSucc (reflectWord (gtmPrefix t n)) := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hjL : j < 2 ^ n * t.length := by simpa using hj
    have hpow : 2 ^ (n + 1) * t.length = 2 ^ n * t.length + 2 ^ n * t.length := by
      rw [pow_succ']; ring
    rw [List.getElem_ofFn, shiftSeq_iterate, Nat.add_comm j (2 ^ n * t.length)]
    have hget := (cascadeBlock_getElem_eq ht (n + 1) true (by omega :
      2 ^ n * t.length + j < 2 ^ (n + 1) * t.length)).symm
    simp only [cascadeBlock, ↓reduceIte] at hget
    rw [hget]
    simp_rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt n]
    rw [List.getElem_append_right (by rw [gtmPrefix_length]; exact Nat.le_add_right _ _)]
    congr 1; simp [gtmPrefix_length]
  have href_pref : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ reflectSeq (gtmLimit t) j) =
      reflectWord (gtmPrefix t n) :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      have hj' : j < 2 ^ n * t.length := by simpa using hj
      simpa [List.getElem_ofFn, cascadeBlock] using (cascadeBlock_getElem_eq ht n false hj').symm
  have hpre_eq : ∀ j < 2 ^ n * t.length, shiftSeq^[v] e j = gtmLimit t j := fun j hj ↦ by
    rw [shiftSeq_iterate, Nat.add_comm j v,
      (list_ofFn_eq_iff (cascadeBlock_length t n true)).mp hpre j hj]
    exact cascadeBlock_getElem_eq ht n true hj
  have hshift_le : toLex (shiftSeq^[v + 2 ^ n * t.length] e) ≤
      toLex (shiftSeq^[2 ^ n * t.length] (gtmLimit t)) := by
    rcases eq_or_lt_of_le hle1 with heq | hlt
    · rw [Nat.add_comm v _, Function.iterate_add_apply, toLex.injective heq]
    · have hlt' := shiftSeq_lexLt_of_eq_prefix hpre_eq hlt
      rw [← Function.iterate_add_apply, Nat.add_comm (2 ^ n * t.length) v] at hlt'
      exact hlt'.le
  have h_ub : wordLe x (wordSucc (reflectWord (gtmPrefix t n))) := by
    rw [← hα_next]; simpa only [x, shiftSeq_iterate, Nat.add_assoc, Nat.add_comm] using
      wordLe_ofFn_of_toLex_le (k := 2 ^ n * t.length) hshift_le
  have h_lb : wordLe (reflectWord (gtmPrefix t n)) x := by
    rw [← href_pref]; simpa only [x, shiftSeq_iterate, Nat.add_assoc, Nat.add_comm] using
      wordLe_ofFn_of_toLex_le (k := 2 ^ n * t.length) hle2
  rcases word_eq_or_wordSucc_of_sandwich (cascadeBlock_ne_nil ht.ne_nil n false) (by simp [x])
      (reflect_gtmPrefix_getLast_lt ht n) h_lb h_ub with hx | hx
  · left; simpa [cascadeBlock] using hx
  · right; dsimp only [x] at hx
    rw [list_ofFn_pow_succ_eq, hpre, hx]; exact (gtmPrefix_succ ht.ne_nil ht.getLast_lt n).symm

private lemma cascade_step_of_lex_bounds {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n v : ℕ} {b : Bool} {e : ℕ → Fin (M + 1)}
    (hpre : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ e (v + j)) = cascadeBlock t n b)
    (hle : b = true → toLex (shiftSeq^[v] e) ≤ toLex (gtmLimit t) ∧
      toLex (reflectSeq (gtmLimit t)) ≤ toLex (shiftSeq^[v + 2 ^ n * t.length] e))
    (hgt : b = false → toLex (reflectSeq (gtmLimit t)) ≤ toLex (shiftSeq^[v] e) ∧
      toLex (shiftSeq^[v + 2 ^ n * t.length] e) ≤ toLex (gtmLimit t)) :
    List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ e (v + 2 ^ n * t.length + j)) =
        cascadeBlock t n (!b) ∨
      List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ e (v + j)) =
        cascadeBlock t (n + 1) b := by
  cases b with
  | true => exact cascade_step_of_lex_bounds_true ht hpre (hle rfl).1 (hle rfl).2
  | false =>
    obtain ⟨hgt1, hgt2⟩ := hgt rfl
    have hpre_ref : List.ofFn (fun j : Fin (2 ^ n * t.length) ↦ reflectSeq e (v + j)) =
        cascadeBlock t n true := by
      rw [list_ofFn_reflectSeq, hpre]; exact reflectWord_cascadeBlock t n false
    have h1 : toLex (shiftSeq^[v] (reflectSeq e)) ≤ toLex (gtmLimit t) := by
      rw [← reflectSeq_shift_iterate]
      nth_rw 1 [← reflectSeq_reflectSeq (gtmLimit t)]
      rwa [toLex_reflectSeq_le_iff]
    have h2 : toLex (reflectSeq (gtmLimit t)) ≤
        toLex (shiftSeq^[v + 2 ^ n * t.length] (reflectSeq e)) := by
      rw [← reflectSeq_shift_iterate, toLex_reflectSeq_le_iff]
      exact hgt2
    rcases cascade_step_of_lex_bounds_true ht hpre_ref h1 h2 with hx | hx
    · left; rw [← reflectWord_reflectWord (List.ofFn _), ← list_ofFn_reflectSeq, hx]
      exact reflectWord_cascadeBlock t n false
    · right; rw [← reflectWord_reflectWord (List.ofFn _), ← list_ofFn_reflectSeq, hx]
      exact reflectWord_cascadeBlock t (n + 1) true

/-- Every generalized Thue–Morse limit sequence `gtmLimit t` of an admissible block `t` satisfies
`IsCascadeSeq t (gtmLimit t)`. -/
theorem isCascadeSeq_gtmLimit {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) :
    IsCascadeSeq t (gtmLimit t) := by
  refine ⟨⟨true, ?_⟩, fun n v b _ hpre ↦ ?_⟩
  · refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [↓reduceIte, List.getElem_ofFn]
    rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 0 j (by simpa using hj)]
    simp only [gtmIter_zero, gtmPrefix_zero]
  · refine cascade_step_of_lex_bounds ht hpre (fun _ ↦ ⟨?_, ?_⟩) (fun _ ↦ ⟨?_, ?_⟩)
    · rcases Nat.eq_zero_or_pos v with rfl | hv
      · exact le_rfl
      · exact (gtmLimit_shift_lt ht hv).le
    · exact (reflectSeq_lt_gtmLimit_shift ht _).le
    · exact (reflectSeq_lt_gtmLimit_shift ht _).le
    · exact (gtmLimit_shift_lt ht (Nat.add_pos_right _
        (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos))).le

/-- Every sequence `e ∈ univoqueCodeSet M (univoqueComponentRight M t)` for an admissible block `t`
that begins with `gtmPrefix t 0` and satisfies `toLex e ≤ toLex (gtmLimit t)` is a generalized
Thue–Morse cascade sequence associated with `t`. -/
theorem isCascadeSeq_of_mem_univoqueCodeSet_univoqueComponentRight {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) {e : ℕ → Fin (M + 1)}
    (he : e ∈ univoqueCodeSet M (univoqueComponentRight M t))
    (h0 : List.ofFn (fun j : Fin t.length ↦ e j) = gtmPrefix t 0)
    (hle : toLex e ≤ toLex (gtmLimit t)) :
    IsCascadeSeq t e := by
  have hmem_ub := univoqueComponentRight_mem_univoqueBases hM ht
  have hqIoc := univoqueBases_subset_Ioc M hmem_ub
  have he_code := (mem_univoqueCodeSet_iff_shift hM hqIoc.1 hqIoc.2 e).mp he
  rw [univoqueComponentRight_quasiGreedyExp hM ht] at he_code
  refine ⟨⟨true, by simpa using h0⟩, fun n v b hprev hpre ↦ ?_⟩
  let L := 2 ^ n * t.length
  have hL_pos : 0 < L := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  refine cascade_step_of_lex_bounds ht hpre (fun hb ↦ ?_) (fun hb ↦ ?_)
  · subst hb
    have hlast : 0 < e (v + L - 1) := by
      have h1 := (list_ofFn_eq_iff (cascadeBlock_length t n true)).mp hpre (L - 1)
        (Nat.sub_lt hL_pos zero_lt_one)
      rw [show v + (L - 1) = v + L - 1 by omega] at h1
      rw [h1]; exact cascadeBlock_getElem_last_pos ht n
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos v with rfl | hv
      · exact hle
      · have hp : e (v - 1) < Fin.last M := by simpa using hprev hv
        have h1 := (he_code.1 (v - 1) hp).le
        rwa [Nat.sub_add_cancel hv] at h1
    · have h1 := (he_code.2 (v + L - 1) hlast).le
      rwa [Nat.sub_add_cancel (by omega)] at h1
  · subst hb
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · exfalso
        have he0_true : e 0 = gtmLimit t 0 := by
          have h0' : List.ofFn (fun j : Fin (2 ^ 0 * t.length) ↦ e (0 + j)) =
              cascadeBlock t 0 true := by simpa [cascadeBlock] using h0
          have hget := (list_ofFn_eq_iff (cascadeBlock_length t 0 true)).mp h0' 0
            (by simpa using ht.length_pos)
          rw [zero_add] at hget
          exact hget.trans (cascadeBlock_getElem_eq ht 0 true (by simpa using ht.length_pos))
        have he0_false : e 0 = Fin.rev (gtmLimit t 0) := by
          have hget := (list_ofFn_eq_iff (cascadeBlock_length t n false)).mp hpre 0 hL_pos
          rw [zero_add] at hget
          simpa [reflectSeq_apply] using hget.trans (cascadeBlock_getElem_eq ht n false hL_pos)
        exact (gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht).ne (he0_false.symm.trans he0_true)
      · exact hv
    have hp : 0 < e (v - 1) := by simpa using hprev hv_pos
    have hlast : e (v + L - 1) < Fin.last M := by
      have h1 := (list_ofFn_eq_iff (cascadeBlock_length t n false)).mp hpre (L - 1)
        (Nat.sub_lt hL_pos zero_lt_one)
      rw [show v + (L - 1) = v + L - 1 by omega] at h1
      rw [h1]; exact cascadeBlock_getElem_last_lt ht n
    refine ⟨?_, ?_⟩
    · have h1 := (he_code.2 (v - 1) hp).le
      rwa [Nat.sub_add_cancel hv_pos] at h1
    · have h1 := (he_code.1 (v + L - 1) hlast).le
      rwa [Nat.sub_add_cancel (by omega)] at h1

end CascadeDef

/-! ### Hausdorff Dimension Zero for Generalized Thue–Morse Cascades -/

section CascadeDimension

private def altBlocks {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    ℕ → Bool → List (Fin (M + 1)) × Bool
  | 0, b => ([], b)
  | k + 1, b =>
    let res := altBlocks t n k b
    (res.1 ++ cascadeBlock t n res.2, !res.2)

private lemma altBlocks_snd {M : ℕ} (t : List (Fin (M + 1))) (n k : ℕ) (b : Bool) :
    (altBlocks t n k b).2 = Bool.not^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [altBlocks, ih, Function.iterate_succ_apply']

private lemma altBlocks_length {M : ℕ} (t : List (Fin (M + 1))) (n k : ℕ) (b : Bool) :
    (altBlocks t n k b).1.length = k * (2 ^ n * t.length) := by
  induction k with
  | zero => simp [altBlocks]
  | succ k ih => simp [altBlocks, ih, cascadeBlock_length, Nat.succ_mul]

private lemma altBlocks_agree {M : ℕ} {t : List (Fin (M + 1))} {d : ℕ → Fin (M + 1)}
    {n v₀ k : ℕ} {b : Bool}
    (h : ∀ j < k, List.ofFn (fun r : Fin (2 ^ n * t.length) ↦
      d (v₀ + j * (2 ^ n * t.length) + r)) = cascadeBlock t n (Bool.not^[j] b)) :
    ∀ i (hi : i < (altBlocks t n k b).1.length), d (v₀ + i) = (altBlocks t n k b).1[i] := by
  induction k with
  | zero => intro i hi; simp [altBlocks] at hi
  | succ k ih =>
    intro i hi
    have hk_len : (altBlocks t n k b).1.length = k * (2 ^ n * t.length) := altBlocks_length t n k b
    by_cases hik : i < k * (2 ^ n * t.length)
    · have ih' := ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))) i (by rwa [hk_len])
      simp only [altBlocks]; rwa [List.getElem_append_left (by rwa [hk_len])]
    · have hi_lt : i < (k + 1) * (2 ^ n * t.length) := by rwa [altBlocks_length] at hi
      have hr_lt : i - k * (2 ^ n * t.length) < 2 ^ n * t.length := by
        rw [Nat.succ_mul] at hi_lt; omega
      have h_get := (list_ofFn_eq_iff (cascadeBlock_length t n (Bool.not^[k] b))).mp
        (h k (Nat.lt_succ_self k)) (i - k * (2 ^ n * t.length)) hr_lt
      rw [show v₀ + k * (2 ^ n * t.length) + (i - k * (2 ^ n * t.length)) = v₀ + i by omega]
        at h_get
      simp only [altBlocks]
      rw [List.getElem_append_right (by rw [hk_len]; exact Nat.le_of_not_lt hik)]
      have h_el : ∀ {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
          {h₁ : k₁ < (cascadeBlock t n b₁).length} {h₂ : k₂ < (cascadeBlock t n b₂).length},
          b₁ = b₂ → k₁ = k₂ → (cascadeBlock t n b₁)[k₁] = (cascadeBlock t n b₂)[k₂] :=
        fun hb hk ↦ by subst hb hk; rfl
      exact h_get.trans (h_el (altBlocks_snd t n k b).symm (congrArg (i - ·) hk_len.symm))

private def GoodLastDigit {M : ℕ} (p : List (Fin (M + 1)) × Bool) : Prop :=
  ∀ h : 0 < p.1.length,
    if p.2 then p.1[p.1.length - 1]'(Nat.sub_lt h zero_lt_one) < Fin.last M
    else 0 < p.1[p.1.length - 1]'(Nat.sub_lt h zero_lt_one)

private lemma goodLastDigit_append_cascadeBlock {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (w : List (Fin (M + 1))) (n : ℕ) (b : Bool) :
    GoodLastDigit (w ++ cascadeBlock t n b, !b) := by
  intro hlen
  have hL : 0 < 2 ^ n * t.length := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hcb : 0 < (cascadeBlock t n b).length := by rw [cascadeBlock_length]; exact hL
  have hge : w.length ≤ (w ++ cascadeBlock t n b).length - 1 := by simp; omega
  have hidx : (w ++ cascadeBlock t n b).length - 1 - w.length = 2 ^ n * t.length - 1 := by
    simp [cascadeBlock_length]; omega
  have h_el : (cascadeBlock t n b)[(w ++ cascadeBlock t n b).length - 1 - w.length]'(by
      rw [hidx, cascadeBlock_length]; exact Nat.sub_lt hL zero_lt_one) =
      (cascadeBlock t n b)[2 ^ n * t.length - 1]'(by
        rw [cascadeBlock_length]; exact Nat.sub_lt hL zero_lt_one) := by
    congr 1
  cases b
  · simp only [Bool.not_false, ↓reduceIte, List.getElem_append_right hge, h_el]
    exact cascadeBlock_getElem_last_lt ht n
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.getElem_append_right hge, h_el]
    exact cascadeBlock_getElem_last_pos ht n

private lemma goodLastDigit_append_altBlocks {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {w : List (Fin (M + 1))} {b : Bool} (hw : GoodLastDigit (w, b))
    (n k : ℕ) :
    GoodLastDigit (w ++ (altBlocks t n k b).1, (altBlocks t n k b).2) := by
  induction k with
  | zero => simpa [altBlocks] using hw
  | succ k _ =>
    simp only [altBlocks, ← List.append_assoc]
    exact goodLastDigit_append_cascadeBlock ht _ n _

private def cascadeWord {M : ℕ} (t : List (Fin (M + 1))) :
    (N : ℕ) → Bool → (Fin N → ℕ) → List (Fin (M + 1)) × Bool
  | 0, b₀, _ => ([], b₀)
  | N + 1, b₀, m =>
    let prev := cascadeWord t N b₀ fun i : Fin N ↦ m i.castSucc
    let step := altBlocks t N (m (Fin.last N)) prev.2
    (prev.1 ++ step.1, step.2)

private lemma goodLastDigit_cascadeWord {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (N : ℕ) (b₀ : Bool) (m : Fin N → ℕ) :
    GoodLastDigit (cascadeWord t N b₀ m) := by
  induction N with
  | zero => intro h; simp [cascadeWord] at h
  | succ N ih =>
    simp only [cascadeWord]
    exact goodLastDigit_append_altBlocks ht (ih _) N (m (Fin.last N))

private lemma cascadeWord_length {M : ℕ} (t : List (Fin (M + 1))) (N : ℕ) (b₀ : Bool)
    (m : Fin N → ℕ) :
    (cascadeWord t N b₀ m).1.length = ∑ i : Fin N, m i * (2 ^ (i : ℕ) * t.length) := by
  induction N with
  | zero => simp [cascadeWord]
  | succ N ih =>
    simp only [cascadeWord, List.length_append, ih, altBlocks_length, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last]

private def cascadePrefix {M : ℕ} (t : List (Fin (M + 1))) (N : ℕ) (b₀ : Bool)
    (m : Fin N → ℕ) : List (Fin (M + 1)) :=
  let cw := cascadeWord t N b₀ m
  cw.1 ++ cascadeBlock t N cw.2

private lemma cascadePrefix_length {M : ℕ} (t : List (Fin (M + 1))) (N : ℕ) (b₀ : Bool)
    (m : Fin N → ℕ) :
    (cascadePrefix t N b₀ m).length =
      (∑ i : Fin N, m i * (2 ^ (i : ℕ) * t.length)) + 2 ^ N * t.length := by
  simp [cascadePrefix, cascadeWord_length, cascadeBlock_length]

private def EventuallyCascadePeriodic {M : ℕ} (t : List (Fin (M + 1))) :
    Set (ℕ → Fin (M + 1)) :=
  {d | ∃ (w : List (Fin (M + 1))) (n : ℕ) (b : Bool)
    (hp : 0 < (cascadeBlock t n b ++ cascadeBlock t n (!b)).length),
    d = prependWord w (periodicSeq (cascadeBlock t n b ++ cascadeBlock t n (!b)) hp)}

private lemma countable_eventuallyCascadePeriodic {M : ℕ} (t : List (Fin (M + 1))) :
    (EventuallyCascadePeriodic t).Countable := by
  let f : List (Fin (M + 1)) × ℕ × Bool → ℕ → Fin (M + 1) := fun p ↦
    if hp : 0 < (cascadeBlock t p.2.1 p.2.2 ++ cascadeBlock t p.2.1 (!p.2.2)).length then
      prependWord p.1 (periodicSeq (cascadeBlock t p.2.1 p.2.2 ++
        cascadeBlock t p.2.1 (!p.2.2)) hp)
    else 0
  refine (Set.countable_range f).mono ?_
  rintro d ⟨w, n, b, hp, rfl⟩
  exact ⟨(w, n, b), by simp only [f, hp, ↓reduceDIte]⟩

private lemma bool_not_iterate (k : ℕ) (b : Bool) :
    Bool.not^[k] b = if k % 2 = 0 then b else !b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

private lemma nat_mul_add_mod_two_mul {L q rem : ℕ} (hrem : rem < L) :
    (q * L + rem) % (L + L) = if q % 2 = 0 then rem else L + rem := by
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hmul : q * L + rem = rem + (q / 2) * (L + L) := by
      have hq : q = 2 * (q / 2) := by omega
      nth_rw 1 [hq]; ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hq0]; rfl
  · have hmul : q * L + rem = (L + rem) + (q / 2) * (L + L) := by
      have hq : q = 2 * (q / 2) + 1 := by omega
      nth_rw 1 [hq]; ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hq1]; rfl

private lemma mem_eventuallyCascadePeriodic_of_forall_alt {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {d : ℕ → Fin (M + 1)} (w : List (Fin (M + 1))) (N : ℕ) (b : Bool)
    (hw_ag : ∀ i (hi : i < w.length), d i = w[i])
    (hAll : ∀ k, List.ofFn (fun r : Fin (2 ^ N * t.length) ↦
      d (w.length + k * (2 ^ N * t.length) + r)) = cascadeBlock t N (Bool.not^[k] b)) :
    d ∈ EventuallyCascadePeriodic t := by
  let v₀ := w.length
  let L := 2 ^ N * t.length
  have hL_pos : 0 < L := Nat.mul_pos (pow_pos zero_lt_two N) ht.length_pos
  let per := cascadeBlock t N b ++ cascadeBlock t N (!b)
  have hper_len : per.length = L + L := by simp [per, cascadeBlock_length, L]
  refine ⟨w, N, b, by rw [hper_len]; omega, ?_⟩
  ext i
  by_cases hiw : i < v₀
  · rw [prependWord_of_lt _ _ hiw, hw_ag i hiw]
  · rw [prependWord_of_le _ _ (Nat.le_of_not_lt hiw), periodicSeq_apply]
    have hrem_lt : (i - v₀) % L < L := Nat.mod_lt _ hL_pos
    have hr_eq : i - v₀ = ((i - v₀) / L) * L + (i - v₀) % L := (Nat.div_add_mod' _ L).symm
    have hPq := (list_ofFn_eq_iff
      (cascadeBlock_length t N (Bool.not^[(i - v₀) / L] b))).mp
      (hAll ((i - v₀) / L)) ((i - v₀) % L) hrem_lt
    rw [show v₀ + (i - v₀) / L * L + (i - v₀) % L = i by omega] at hPq
    have hget_elem : ∀ {a c : ℕ} {ha : a < per.length} {hc : c < per.length},
        a = c → per[a] = per[c] := fun h ↦ by subst h; rfl
    have hc_get : ∀ {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
        {h₁ : k₁ < (cascadeBlock t N b₁).length} {h₂ : k₂ < (cascadeBlock t N b₂).length},
        b₁ = b₂ → k₁ = k₂ → (cascadeBlock t N b₁)[k₁] = (cascadeBlock t N b₂)[k₂] :=
      fun hb hk ↦ by subst hb hk; rfl
    have hmod_r : (i - v₀) % per.length =
        if ((i - v₀) / L) % 2 = 0 then (i - v₀) % L else L + (i - v₀) % L := by
      rw [hper_len]; nth_rw 1 [hr_eq]; exact nat_mul_add_mod_two_mul hrem_lt
    rw [hPq]
    rcases Nat.mod_two_eq_zero_or_one ((i - v₀) / L) with hq0 | hq1
    · have hb_eq : Bool.not^[(i - v₀) / L] b = b := by
        rw [bool_not_iterate]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq0 h
      have hi_eq : (i - v₀) % per.length = (i - v₀) % L := by
        rw [hmod_r]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq0 h
      rw [hget_elem (hc := by rw [hper_len]; omega) hi_eq]
      dsimp only [per]; rw [List.getElem_append_left (by rw [cascadeBlock_length]; exact hrem_lt)]
      exact congrArg Fin.val (hc_get hb_eq rfl)
    · have hb_eq : Bool.not^[(i - v₀) / L] b = !b := by
        rw [bool_not_iterate]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hq1) zero_ne_one
      have hi_eq : (i - v₀) % per.length = L + (i - v₀) % L := by
        rw [hmod_r]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hq1) zero_ne_one
      rw [hget_elem (hc := by rw [hper_len]; omega) hi_eq]
      dsimp only [per]; rw [List.getElem_append_right (by rw [cascadeBlock_length]; omega)]
      exact congrArg Fin.val (hc_get hb_eq (by simp [cascadeBlock_length, L]))

private lemma cascadeSeq_periodic_or_prefix {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {d : ℕ → Fin (M + 1)} (hd : IsCascadeSeq t d) (N : ℕ) :
    d ∈ EventuallyCascadePeriodic t ∨
      ∃ (b₀ : Bool) (m : Fin N → ℕ),
        ∀ i (hi : i < (cascadePrefix t N b₀ m).length), d i = (cascadePrefix t N b₀ m)[i] := by
  induction N with
  | zero =>
    obtain ⟨b₀, hb₀⟩ := hd.1
    refine Or.inr ⟨b₀, Fin.elim0, fun i hi ↦ ?_⟩
    have h_eq : cascadePrefix t 0 b₀ Fin.elim0 = cascadeBlock t 0 b₀ := by
      simp [cascadePrefix, cascadeWord]
    have hi_t : i < t.length := by simpa [cascadePrefix_length] using hi
    have hb₀' : List.ofFn (fun j : Fin t.length ↦ d (0 + j)) = cascadeBlock t 0 b₀ := by
      simpa [cascadeBlock] using hb₀
    have hget := (list_ofFn_eq_iff (by simp [cascadeBlock_length] :
      (cascadeBlock t 0 b₀).length = t.length)).mp hb₀' i hi_t
    simpa [List.getElem_of_eq h_eq] using hget
  | succ N ih =>
    rcases ih with hper | ⟨b₀, m, hpref⟩
    · exact Or.inl hper
    · let cw := cascadeWord t N b₀ m
      let w := cw.1
      let b_cur := cw.2
      let v₀ := w.length
      let L := 2 ^ N * t.length
      have hlen_p : (cascadePrefix t N b₀ m).length = v₀ + L := by
        simp [cascadePrefix, cw, w, v₀, cascadeBlock_length, L]
      have hw_ag : ∀ i (hi : i < v₀), d i = w[i] := fun i hi ↦ by
        rw [hpref i (by rw [hlen_p]; omega)]
        simp [cascadePrefix, cw, w, List.getElem_append_left hi]
      have hb_ag : List.ofFn (fun r : Fin L ↦ d (v₀ + r)) = cascadeBlock t N b_cur := by
        refine (list_ofFn_eq_iff (cascadeBlock_length t N b_cur)).mpr fun r hr ↦ ?_
        rw [hpref (v₀ + r) (by rw [hlen_p]; omega)]
        simp [cascadePrefix, cw, w, b_cur, v₀, List.getElem_append_right (Nat.le_add_right v₀ r)]
      let P (k : ℕ) : Prop :=
        List.ofFn (fun r : Fin L ↦ d (v₀ + k * L + r)) = cascadeBlock t N (Bool.not^[k] b_cur)
      by_cases hAll : ∀ k, P k
      · exact Or.inl (mem_eventuallyCascadePeriodic_of_forall_alt ht w N b_cur hw_ag hAll)
      · classical
        push Not at hAll
        let k₀ := Nat.find hAll
        have hk₀_not : ¬ P k₀ := Nat.find_spec hAll
        have hk₀_pos : 0 < k₀ := by
          by_contra hk0
          rw [(by omega : k₀ = 0)] at hk₀_not; exact hk₀_not (by simpa [P] using hb_ag)
        let k := k₀ - 1
        have hk_succ : k + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
        have hk_lt : k < k₀ := by omega
        let comb := w ++ (altBlocks t N k b_cur).1
        have hlen_alt : (altBlocks t N k b_cur).1.length = k * L := altBlocks_length t N k b_cur
        have hlen_comb : comb.length = v₀ + k * L := by simp [comb, v₀, hlen_alt]
        have hcomb_ag : ∀ i (hi : i < comb.length), d i = comb[i] := fun i hi ↦ by
          by_cases hiw : i < v₀
          · rw [hw_ag i hiw]; exact (List.getElem_append_left hiw).symm
          · have halt_ag := altBlocks_agree (t := t) (d := d) (n := N) (v₀ := v₀) (k := k)
              (b := b_cur) (fun j hj ↦ not_not.mp (Nat.find_min hAll (hj.trans hk_lt)))
              (i - v₀) (by rw [hlen_alt]; omega)
            rw [Nat.add_sub_cancel' (by omega)] at halt_ag
            exact halt_ag.trans (List.getElem_append_right (Nat.le_of_not_lt hiw)).symm
        have hguard : 0 < v₀ + k * L →
            if Bool.not^[k] b_cur then d (v₀ + k * L - 1) < Fin.last M
            else 0 < d (v₀ + k * L - 1) := fun hpos ↦ by
          have hpos_c : 0 < comb.length := by rwa [hlen_comb]
          have hg := goodLastDigit_append_altBlocks ht (goodLastDigit_cascadeWord ht N b₀ m) N k
            hpos_c
          rw [altBlocks_snd] at hg
          have hlast := hcomb_ag (comb.length - 1) (Nat.sub_lt hpos_c zero_lt_one)
          rwa [← hlast, hlen_comb] at hg
        have h_next : List.ofFn (fun j : Fin (2 ^ (N + 1) * t.length) ↦ d (v₀ + k * L + j)) =
            cascadeBlock t (N + 1) (Bool.not^[k] b_cur) := by
          rcases hd.2 N (v₀ + k * L) (Bool.not^[k] b_cur) hguard
              (not_not.mp (Nat.find_min hAll hk_lt)) with h1 | h2
          · exfalso; apply hk₀_not; rw [← hk_succ]
            simpa [P, cascadeBlock, Function.iterate_succ_apply', Nat.succ_mul, Nat.add_assoc, L]
              using h1
          · exact h2
        let m' : Fin (N + 1) → ℕ := Fin.snoc m k
        refine Or.inr ⟨b₀, m', fun i hi ↦ ?_⟩
        have hpre' : cascadePrefix t (N + 1) b₀ m' =
            comb ++ cascadeBlock t (N + 1) (Bool.not^[k] b_cur) := by
          simp only [cascadePrefix, cascadeWord, m', Fin.snoc_castSucc, Fin.snoc_last, cw, w, b_cur,
            altBlocks_snd, comb]
        by_cases hic : i < v₀ + k * L
        · rw [List.getElem_of_eq hpre', List.getElem_append_left (by rwa [hlen_comb])]
          exact hcomb_ag i (by rwa [hlen_comb])
        · rw [List.getElem_of_eq hpre', List.getElem_append_right (by rw [hlen_comb]; omega)]
          have hi_lt2 : i - (v₀ + k * L) < 2 ^ (N + 1) * t.length := by
            have : (cascadePrefix t (N + 1) b₀ m').length =
                v₀ + k * L + 2 ^ (N + 1) * t.length := by
              rw [hpre']; simp [hlen_comb, cascadeBlock_length]
            omega
          have h2_get := (list_ofFn_eq_iff (cascadeBlock_length t (N + 1)
            (Bool.not^[k] b_cur))).mp h_next (i - (v₀ + k * L)) hi_lt2
          rw [show v₀ + k * L + (i - (v₀ + k * L)) = i by omega] at h2_get
          simpa [hlen_comb] using h2_get

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (h a (Finset.mem_insert_self a s)))

private lemma tsum_fin_prod_ennreal (N : ℕ) (f : Fin N → ℕ → ℝ≥0∞) :
    (∑' m : Fin N → ℕ, ∏ i : Fin N, f i (m i)) = ∏ i : Fin N, ∑' k : ℕ, f i k := by
  induction N with
  | zero =>
    rw [tsum_eq_single Fin.elim0 fun x hx ↦ absurd (Subsingleton.elim x Fin.elim0) hx]
    simp
  | succ N ih =>
    let e : ℕ × (Fin N → ℕ) ≃ (Fin (N + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun g ↦ (g 0, fun i ↦ g i.succ),
        fun _ ↦ rfl, fun g ↦ funext (Fin.cases rfl fun _ ↦ rfl)⟩
    rw [← e.tsum_eq]
    have hfunc : (fun p : ℕ × (Fin N → ℕ) ↦ ∏ i : Fin (N + 1), f i (e p i)) =
        fun p : ℕ × (Fin N → ℕ) ↦ f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; rfl
    rw [hfunc, tsum_prod']; dsimp only; simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, Fin.prod_univ_succ]

private lemma inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) :=
  ((inv_le_iff_one_le_mul₀ (b := 1 + 2 * x) (by linarith)).mpr (by nlinarith)).trans
    (by simpa [add_comm] using Real.add_one_le_exp (2 * x))

private lemma exists_dimH_zero_of_forall_le {S : Set ℝ}
    (h : ∀ s : ℝ, 0 < s → dimH S ≤ ENNReal.ofReal s) : dimH S = 0 := by
  by_contra hne
  obtain ⟨r, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hne)
  have hle := h r (by exact_mod_cast hr0); rw [ENNReal.ofReal_coe_nnreal] at hle
  exact not_lt_of_ge hle hr_lt

private lemma geom_prod_tail_bound {x₀ : ℝ} (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) {N₁ : ℕ}
    (hN₁ : ∀ n ≥ N₁, x₀ ^ n ≤ 1 / 2) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹ ≤
      (∏ i ∈ Finset.range (max 1 N₁), (1 - x₀ ^ (2 ^ i))⁻¹) * Real.exp (2 * x₀ / (1 - x₀)) := by
  let N₀ := max 1 N₁
  have hfac_ge_one : ∀ i, 1 ≤ (1 - x₀ ^ (2 ^ i))⁻¹ := fun i ↦
    (one_le_inv₀ (sub_pos.mpr (pow_lt_one₀ hx₀0.le hx₀1 (pow_ne_zero _ two_ne_zero)))).mpr
      (sub_le_self _ (pow_nonneg hx₀0.le _))
  have hprod_nn : ∀ s : Finset ℕ, 0 ≤ ∏ i ∈ s, (1 - x₀ ^ (2 ^ i))⁻¹ := fun s ↦
    Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hfac_ge_one i)
  by_cases hN : N ≤ N₀
  · have h_ico : 1 ≤ ∏ i ∈ Finset.Ico N N₀, (1 - x₀ ^ (2 ^ i))⁻¹ := by
      simpa using finset_prod_le_prod_nonneg (Finset.Ico N N₀)
        (fun _ _ ↦ zero_le_one) fun i _ ↦ hfac_ge_one i
    have hle_N0 : ∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹ ≤
        ∏ i ∈ Finset.range N₀, (1 - x₀ ^ (2 ^ i))⁻¹ := by
      rw [← Finset.prod_range_mul_prod_Ico _ hN]; exact le_mul_of_one_le_right (hprod_nn _) h_ico
    exact hle_N0.trans (le_mul_of_one_le_right (hprod_nn _)
      (Real.one_le_exp (div_nonneg (by positivity) (sub_nonneg.mpr hx₀1.le))))
  · rw [← Finset.prod_range_mul_prod_Ico _ (Nat.le_of_not_ge hN)]
    refine mul_le_mul_of_nonneg_left ?_ (hprod_nn _)
    have h_ico : ∏ i ∈ Finset.Ico N₀ N, (1 - x₀ ^ (2 ^ i))⁻¹ ≤
        ∏ i ∈ Finset.Ico N₀ N, Real.exp (2 * x₀ ^ i) := by
      refine finset_prod_le_prod_nonneg (Finset.Ico N₀ N)
        (fun i _ ↦ zero_le_one.trans (hfac_ge_one i)) fun i hi ↦ ?_
      have h2i : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
      exact (inv_one_sub_le_exp (pow_nonneg hx₀0.le _)
        ((pow_le_pow_of_le_one hx₀0.le hx₀1.le h2i).trans
          (hN₁ i ((le_max_right 1 N₁).trans (Finset.mem_Ico.mp hi).1)))).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hx₀0.le hx₀1.le h2i) zero_le_two))
    refine h_ico.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum,
      show 2 * x₀ / (1 - x₀) = 2 * (x₀ * (1 - x₀)⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hsum_ico : ∑ i ∈ Finset.Ico N₀ N, x₀ ^ i ≤ ∑ i ∈ Finset.Ico 1 (N + 1), x₀ ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (le_max_left 1 N₁) (Nat.le_succ N)) fun i _ _ ↦ pow_nonneg hx₀0.le i
    have hshift : ∑ i ∈ Finset.Ico 1 (N + 1), x₀ ^ i = x₀ * ∑ j ∈ Finset.range N, x₀ ^ j := by
      have h1 := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N) (fun i ↦ x₀ ^ i)
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ', pow_zero] at h1
      rw [show ∑ i ∈ Finset.Ico 1 (N + 1), x₀ ^ i =
          ∑ j ∈ Finset.range N, x₀ ^ (j + 1) by linarith, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    refine (hsum_ico.trans_eq hshift).trans (mul_le_mul_of_nonneg_left ?_ hx₀0.le)
    rw [← tsum_geometric_of_lt_one hx₀0.le hx₀1]
    exact (summable_geometric_of_lt_one hx₀0.le hx₀1).sum_le_tsum
      (Finset.range N) fun _ _ ↦ pow_nonneg hx₀0.le _

/-- The base-`(M + 1)` projection of the set of all generalized Thue–Morse cascade sequences
associated with an admissible block `t` has Hausdorff dimension `0`. -/
theorem dimH_piBase_isCascadeSeq {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) :
    dimH (piBase ((M : ℝ) + 1) '' {d : ℕ → Fin (M + 1) | IsCascadeSeq t d}) = 0 := by
  let q : ℝ := (M : ℝ) + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hqM_val : (M : ℝ) / (q - 1) = 1 := by simp [q, div_self hM_pos.ne']
  let S_nonper : Set ℝ :=
    piBase q '' {d : ℕ → Fin (M + 1) | IsCascadeSeq t d ∧ d ∉ EventuallyCascadePeriodic t}
  have hsub : piBase q '' {d : ℕ → Fin (M + 1) | IsCascadeSeq t d} ⊆
      (piBase q '' EventuallyCascadePeriodic t) ∪ S_nonper := by
    rintro x ⟨d, hd, rfl⟩
    by_cases hper : d ∈ EventuallyCascadePeriodic t
    · exact Or.inl ⟨d, hper, rfl⟩
    · exact Or.inr ⟨d, ⟨hd, hper⟩, rfl⟩
  have hdim_per : dimH (piBase q '' EventuallyCascadePeriodic t) = 0 :=
    ((countable_eventuallyCascadePeriodic t).image (piBase q)).dimH_zero
  have hdim_nonper : dimH S_nonper = 0 := by
    refine exists_dimH_zero_of_forall_le fun s hs ↦ ?_
    let p := t.length
    have hp : 0 < p := ht.length_pos
    let C (N : ℕ) (idx : Bool × (Fin N → ℕ)) : Set ℝ :=
      {x : ℝ | ∃ d : ℕ → Fin (M + 1),
        (∀ i (hi : i < (cascadePrefix t N idx.1 idx.2).length),
          d i = (cascadePrefix t N idx.1 idx.2)[i]) ∧ piBase q d = x}
    have hdiam_exact : ∀ N idx, Metric.ediam (C N idx) ≤
        ENNReal.ofReal ((q⁻¹) ^ (cascadePrefix t N idx.1 idx.2).length) := by
      intro N idx
      refine Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_
      rcases hx with ⟨d, hd, rfl⟩; rcases hy with ⟨e, he, rfl⟩
      set L := (cascadePrefix t N idx.1 idx.2).length
      have hsum_eq : ∑ i ∈ Finset.range L, (d i : ℝ) / q ^ (i + 1) =
          ∑ i ∈ Finset.range L, (e i : ℝ) / q ^ (i + 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hd i (Finset.mem_range.mp hi), he i (Finset.mem_range.mp hi)]
      have hdiff : piBase q d - piBase q e =
          (piBase q (shiftSeq^[L] d) - piBase q (shiftSeq^[L] e)) / q ^ L := by
        rw [piBase_eq_sum_add_shift hq1 d L, piBase_eq_sum_add_shift hq1 e L, hsum_eq]; ring
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hdiff, abs_div, abs_of_pos (pow_pos hq0 L), div_eq_mul_inv, ← inv_pow]
      refine mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [piBase_nonneg hq0.le (shiftSeq^[L] d), hqM_val ▸ piBase_le hq1 (shiftSeq^[L] e)]
      · linarith [hqM_val ▸ piBase_le hq1 (shiftSeq^[L] d), piBase_nonneg hq0.le (shiftSeq^[L] e)]
    let r : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((q⁻¹) ^ (2 ^ N * p))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hpow_at : Tendsto (fun N : ℕ ↦ 2 ^ N * p) atTop atTop :=
        tendsto_atTop_mono (fun N ↦ by
          have : N ≤ 2 ^ N := Nat.lt_two_pow_self.le; nlinarith) tendsto_natCast_atTop_atTop
      simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hq1)).comp hpow_at)
    have hdiam_r : ∀ N idx, Metric.ediam (C N idx) ≤ r N := fun N idx ↦
      (hdiam_exact N idx).trans (ENNReal.ofReal_le_ofReal
        (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hq1).le
          (by rw [cascadePrefix_length]; exact Nat.le_add_left _ _)))
    have hcov : ∀ N, S_nonper ⊆ ⋃ idx : Bool × (Fin N → ℕ), C N idx := fun N x ⟨d, hd, hx⟩ ↦
      (cascadeSeq_periodic_or_prefix ht hd.1 N).elim (fun h ↦ (hd.2 h).elim)
        fun ⟨b₀, m, hm⟩ ↦ Set.mem_iUnion.mpr ⟨(b₀, m), ⟨d, hm, hx⟩⟩
    let u : ℝ := (q⁻¹) ^ s
    have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) s
    have hu1 : u < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1) hs
    let x₀ : ℝ := u ^ p
    have hx₀0 : 0 < x₀ := pow_pos hu0 p
    have hx₀1 : x₀ < 1 := pow_lt_one₀ hu0.le hu1 hp.ne'
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hx₀0.le hx₀1).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let M_real : ℝ :=
      2 * (∏ i ∈ Finset.range (max 1 N₁), (1 - x₀ ^ (2 ^ i))⁻¹) * Real.exp (2 * x₀ / (1 - x₀))
    have hsum_bound : ∀ N : ℕ,
        (∑' idx : Bool × (Fin N → ℕ), Metric.ediam (C N idx) ^ s) ≤ ENNReal.ofReal M_real := by
      intro N
      have hterm_le : ∀ idx : Bool × (Fin N → ℕ),
          Metric.ediam (C N idx) ^ s ≤ ENNReal.ofReal (u ^ (2 ^ N * p)) *
            ∏ i : Fin N, (ENNReal.ofReal (u ^ (2 ^ (i : ℕ) * p))) ^ (idx.2 i) := fun idx ↦ by
        have h2 : (ENNReal.ofReal ((q⁻¹) ^ (cascadePrefix t N idx.1 idx.2).length)) ^ s =
            ENNReal.ofReal (u ^ (cascadePrefix t N idx.1 idx.2).length) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]; congr 1
          rw [← Real.rpow_natCast (q⁻¹), ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
        have h3 : u ^ (cascadePrefix t N idx.1 idx.2).length =
            u ^ (2 ^ N * p) * ∏ i : Fin N, (u ^ (2 ^ (i : ℕ) * p)) ^ (idx.2 i) := by
          rw [cascadePrefix_length, add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
        refine (ENNReal.rpow_le_rpow (hdiam_exact N idx) hs.le).trans_eq ?_
        rw [h2, h3, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
        congr 1; exact Finset.prod_congr rfl fun _ _ ↦ ENNReal.ofReal_pow (by positivity) _
      calc
        (∑' idx : Bool × (Fin N → ℕ), Metric.ediam (C N idx) ^ s) ≤
            ∑' idx : Bool × (Fin N → ℕ), ENNReal.ofReal (u ^ (2 ^ N * p)) *
              ∏ i : Fin N, (ENNReal.ofReal (u ^ (2 ^ (i : ℕ) * p))) ^ (idx.2 i) :=
          tsum_le_tsum hterm_le
        _ = 2 * ENNReal.ofReal (u ^ (2 ^ N * p)) *
              ∏ i : Fin N, ∑' k : ℕ, (ENNReal.ofReal (u ^ (2 ^ (i : ℕ) * p))) ^ k := by
          rw [tsum_prod', tsum_bool]; simp only [ENNReal.tsum_mul_left, tsum_fin_prod_ennreal]; ring
        _ = ENNReal.ofReal (2 * u ^ (2 ^ N * p) *
              ∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹) := by
          have hgeom : ∀ i : Fin N,
              (∑' k : ℕ, (ENNReal.ofReal (u ^ (2 ^ (i : ℕ) * p))) ^ k) =
                ENNReal.ofReal ((1 - x₀ ^ (2 ^ (i : ℕ)))⁻¹) := fun i ↦ by
            rw [ENNReal.tsum_geometric,
              show u ^ (2 ^ (i : ℕ) * p) = x₀ ^ (2 ^ (i : ℕ)) by simp [x₀, mul_comm, pow_mul],
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hx₀0.le _),
              ENNReal.ofReal_inv_of_pos (sub_pos.mpr
                (pow_lt_one₀ hx₀0.le hx₀1 (pow_ne_zero _ two_ne_zero)))]
          simp_rw [hgeom]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
              inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hx₀0.le hx₀1.le))),
            Fin.prod_univ_eq_prod_range (fun i ↦ (1 - x₀ ^ (2 ^ i))⁻¹) N,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal M_real := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hprod_nn : 0 ≤ ∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹ :=
            Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
              (sub_nonneg.mpr (pow_le_one₀ hx₀0.le hx₀1.le))
          calc
            2 * u ^ (2 ^ N * p) * ∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹ ≤
                2 * (∏ i ∈ Finset.range N, (1 - x₀ ^ (2 ^ i))⁻¹) := by
              nlinarith [pow_le_one₀ (n := 2 ^ N * p) hu0.le hu1.le]
            _ ≤ M_real := by
              rw [show M_real = 2 * ((∏ i ∈ Finset.range (max 1 N₁), (1 - x₀ ^ (2 ^ i))⁻¹) *
                Real.exp (2 * x₀ / (1 - x₀))) by dsimp only [M_real]; ring]
              exact mul_le_mul_of_nonneg_left (geom_prod_tail_bound hx₀0 hx₀1 hN₁ N) zero_le_two
    exact Dynamics.dimH_le_of_forall_ediam_le_tsum hs.le hr_tend C ENNReal.ofReal_ne_top
      hdiam_r hcov hsum_bound
  exact nonpos_iff_eq_zero.mp
    ((dimH_mono hsub).trans_eq ((dimH_union _ _).trans (by simp [hdim_per, hdim_nonper])))

/-- Shifting backwards by arbitrary finite prefixes preserves zero Hausdorff dimension: the
base-`(M + 1)` projection of `{d | ∃ u, IsCascadeSeq t (shiftSeq^[u] d)}` has Hausdorff
dimension `0`. -/
theorem dimH_piBase_exists_shift_isCascadeSeq {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) :
    dimH (piBase ((M : ℝ) + 1) ''
      {d : ℕ → Fin (M + 1) | ∃ u : ℕ, IsCascadeSeq t (shiftSeq^[u] d)}) = 0 := by
  let q : ℝ := (M : ℝ) + 1
  have hq1 : 1 < q := by dsimp [q]; linarith [show (0 : ℝ) < M from Nat.cast_pos.mpr hM]
  let B : Set ℝ := piBase q '' {e : ℕ → Fin (M + 1) | IsCascadeSeq t e}
  have hB : dimH B = 0 := dimH_piBase_isCascadeSeq hM ht
  let T (c : List (Fin (M + 1))) (x : ℝ) : ℝ := piBase q (appendZeroSeq c) + (q ^ c.length)⁻¹ * x
  have hsub : piBase q '' {d : ℕ → Fin (M + 1) | ∃ u : ℕ, IsCascadeSeq t (shiftSeq^[u] d)} ⊆
      ⋃ c : List (Fin (M + 1)), T c '' B := by
    rintro x ⟨d, ⟨u, hu⟩, rfl⟩
    let c : List (Fin (M + 1)) := List.ofFn fun i : Fin u ↦ d i
    have hc_len : c.length = u := by simp [c]
    have hsum_eq : ∑ i ∈ Finset.range c.length, (d i : ℝ) / q ^ (i + 1) =
        piBase q (appendZeroSeq c) := by
      have h1 := piBase_eq_sum_add_shift hq1 (appendZeroSeq c) c.length
      rw [shiftSeq_iterate_appendZeroSeq, piBase_zero, zero_div, add_zero] at h1
      rw [h1]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [appendZeroSeq_of_lt _ (Finset.mem_range.mp hi)]; simp [c]
    refine Set.mem_iUnion.mpr ⟨c, piBase q (shiftSeq^[u] d), ⟨shiftSeq^[u] d, hu, rfl⟩, ?_⟩
    rw [piBase_eq_sum_add_shift hq1 d c.length, hsum_eq, hc_len]
    simp only [T, hc_len, div_eq_mul_inv, mul_comm]
  have hT_dim : ∀ c : List (Fin (M + 1)), dimH (T c '' B) = 0 := fun c ↦ by
    have hLip : LipschitzWith 1 (T c) := by
      rw [lipschitzWith_iff_dist_le_mul]; intro x y
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show T c x - T c y = (q ^ c.length)⁻¹ * (x - y) by simp only [T]; ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le))
    exact nonpos_iff_eq_zero.mp ((hLip.dimH_image_le B).trans hB.le)
  exact nonpos_iff_eq_zero.mp
    ((dimH_mono hsub).trans_eq ((dimH_iUnion _).trans (by simp [hT_dim])))

end CascadeDimension

end PaperLib.Real.BetaExpansion
