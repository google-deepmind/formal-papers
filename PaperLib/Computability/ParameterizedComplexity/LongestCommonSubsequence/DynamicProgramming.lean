module

public import PaperLib.Computability.ParameterizedComplexity.Classes
public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Exact Multi-String Dynamic Programming and `XP` Membership for `LCS`

Given `r` strings `T₁, …, T_r` over `ℕ` of maximum length `< B` (`B = max_i |T_i| + 1`), dynamic
programming over `B ^ r` prefix-length tuples computes a maximum-length common subsequence in time
`O^*(B ^ r)`. Under standard Lean axioms, we formalize mixed-radix tuple packing/unpacking, the
exact DP solver `longestCommonSubseqFuel`, its soundness (`longestCommonSubseqFuel_sublist`) and
optimality (`length_le_longestCommonSubseqFuel`), polynomial-time computability in `(strings, N)`
(`computableInPolyTime_longestCommonSubseqFuel`), and `XP` membership
(`LongestCommonSubsequence_mem_XP`).

## References
* D. Maier, *J. ACM* 25(2):322–336, 1978, `doi:10.1145/322063.322075`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open _root_.Computability PaperLib.Computability Turing
open scoped List

/-! ### Mixed-radix prefix-tuple indexing -/
/-- Radix base `max_{t ∈ strings} |t| + 1` for mixed-radix prefix-tuple indexing. -/
def lcsRadixBase (strings : List (List ℕ)) : ℕ :=
  (strings.map List.length).foldl max 0 + 1
private theorem lcsRadixBase_pos (strings : List (List ℕ)) : 0 < lcsRadixBase strings :=
  Nat.succ_pos _
private theorem foldl_max_le {l : List ℕ} {acc B : ℕ} (hacc : acc ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a ls ih =>
    exact ih (max_le hacc (hl a List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
/-- If every string in `strings` has length at most `M`, then `lcsRadixBase strings ≤ M + 1`. -/
theorem lcsRadixBase_le {strings : List (List ℕ)} {M : ℕ}
    (h : ∀ t ∈ strings, t.length ≤ M) : lcsRadixBase strings ≤ M + 1 := by
  unfold lcsRadixBase
  have hle : (strings.map List.length).foldl max 0 ≤ M := by
    refine foldl_max_le (Nat.zero_le _) fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t ht
  omega
private theorem length_frameBits (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  simp [frameBits, hfm]
private theorem length_encNatList_le_encStringList {t : List ℕ} {ss : List (List ℕ)} (ht : t ∈ ss) :
    (encodeBinaryNatList t).length ≤ (encStringList ss).length := by
  induction ss with
  | nil => simp at ht
  | cons u us ih =>
    have hcons : (encStringList (u :: us)).length =
        2 * (encodeBinaryNatList u).length + 1 + (encStringList us).length := by
      simp [encStringList, encList_cons, length_frameBits, encNatList]
    rw [hcons]
    rcases List.mem_cons.1 ht with rfl | hus
    · omega
    · have := ih hus; omega
private theorem length_lt_lcsRadixBase {strings : List (List ℕ)} {t : List ℕ} (ht : t ∈ strings) :
    t.length < lcsRadixBase strings := by
  unfold lcsRadixBase
  suffices ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x ≤ l.foldl max acc) ∧ acc ≤ l.foldl max acc by
    have hmem : t.length ∈ strings.map List.length := List.mem_map_of_mem ht
    exact Nat.lt_succ_of_le ((this (strings.map List.length) 0).1 _ hmem)
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun _ h ↦ by simp at h, le_rfl⟩
  | cons a ls ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hmem, hacc⟩ := ih (max acc a)
    refine ⟨fun x hx ↦ ?_, (le_max_left acc a).trans hacc⟩
    rcases hx with rfl | hx
    · exact (le_max_right acc x).trans hacc
    · exact hmem x hx
/-- Unpack natural number `r` into `h` base-`B` digits `[r % B, (r / B) % B, …]` (capped by `B`). -/
def decodeRadixTuple (B h r : ℕ) : List ℕ :=
  ((List.range h).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) (r, [])).2
/-- Pack base-`B` digits `q = [q₀, …, q_{h - 1}]` into `∑ m, q_m * B ^ m`, capped at `N`. -/
def encodeRadixTupleCap (N B : ℕ) (q : List ℕ) : ℕ :=
  q.reverse.foldl (fun acc d ↦ min N (acc * B + d)) 0
/-- Exact base-`B` value `∑ m, q_m * B ^ m`. -/
def encodeRadixTuple (B : ℕ) (q : List ℕ) : ℕ :=
  q.foldr (fun d acc ↦ d + B * acc) 0
private theorem encodeRadixTupleCap_eq_of_lt {N B : ℕ} (hB : 0 < B) {q : List ℕ}
    (hlt : encodeRadixTuple B q < N) : encodeRadixTupleCap N B q = encodeRadixTuple B q := by
  unfold encodeRadixTupleCap
  have hfold : ∀ l : List ℕ, l.reverse.foldl (fun a d ↦ a * B + d) 0 = encodeRadixTuple B l := by
    intro l; induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        encodeRadixTuple, List.foldr_cons, ih]; ring
  suffices ∀ (rev : List ℕ) (acc : ℕ), rev.foldl (fun a d ↦ a * B + d) acc < N →
      rev.foldl (fun a d ↦ min N (a * B + d)) acc = rev.foldl (fun a d ↦ a * B + d) acc by
    rw [this q.reverse 0 ((hfold q).trans_lt hlt), hfold]
  intro rev; induction rev with
  | nil => intros; rfl
  | cons d ds ih =>
    intro acc h; simp only [List.foldl_cons] at h ⊢
    have hstep_le : acc * B + d ≤ ds.foldl (fun a d' ↦ a * B + d') (acc * B + d) := by
      clear h ih; generalize acc * B + d = init; induction ds generalizing init with
      | nil => exact le_rfl
      | cons d' ds' ih' =>
        simp only [List.foldl_cons]
        exact ((Nat.le_mul_of_pos_right init hB).trans (Nat.le_add_right _ _)).trans
          (ih' (init * B + d'))
    rw [Nat.min_eq_right (hstep_le.trans h.le)]; exact ih _ h
private theorem encodeRadixTuple_lt_pow {B : ℕ} (hB : 0 < B) {q : List ℕ}
    (hq : ∀ d ∈ q, d < B) : encodeRadixTuple B q < B ^ q.length := by
  induction q with
  | nil => simp [encodeRadixTuple]
  | cons d ds ih =>
    simp only [encodeRadixTuple, List.foldr_cons, List.length_cons, pow_succ']
    have hd : d < B := hq d List.mem_cons_self
    have hds : encodeRadixTuple B ds < B ^ ds.length :=
      ih fun x hx ↦ hq x (List.mem_cons_of_mem d hx)
    have hle : encodeRadixTuple B ds + 1 ≤ B ^ ds.length := hds; have _ := hB
    calc d + B * encodeRadixTuple B ds < B + B * encodeRadixTuple B ds := by omega
      _ = B * (encodeRadixTuple B ds + 1) := by ring
      _ ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hle
private theorem decodeRadixTuple_encodeRadixTuple {B : ℕ} {q : List ℕ}
    (hq : ∀ d ∈ q, d < B) : decodeRadixTuple B q.length (encodeRadixTuple B q) = q := by
  unfold decodeRadixTuple
  suffices ∀ (l : List ℕ) (acc : List ℕ), (∀ d ∈ l, d < B) →
      (List.range l.length).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
        (encodeRadixTuple B l, acc) = (0, acc ++ l) by simpa using congrArg Prod.snd (this q [] hq)
  intro l; induction l with
  | nil => intro acc _; simp [encodeRadixTuple]
  | cons d ds ih =>
    intro acc hl; have hd : d < B := hl d List.mem_cons_self
    have hBp : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le d) hd
    have hign : ∀ (xs : List ℕ) (st : ℕ × List ℕ),
        (xs.map (· + 1)).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st =
          xs.foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st := fun xs ↦ by
      induction xs with
      | nil => intro _; rfl | cons _ xs' ihx => intro st; simp [List.foldl_cons, ihx]
    have henc : encodeRadixTuple B (d :: ds) = d + B * encodeRadixTuple B ds := rfl
    have hdiv : (d + B * encodeRadixTuple B ds) / B = encodeRadixTuple B ds := by
      rw [Nat.add_mul_div_left d _ hBp, Nat.div_eq_of_lt hd, Nat.zero_add]
    have hmod : min B ((d + B * encodeRadixTuple B ds) % B) = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.min_eq_right hd.le]
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, hign, henc, hdiv, hmod,
      ih (acc ++ [d]) fun x hx ↦ hl x (List.mem_cons_of_mem d hx)]; simp [List.append_assoc]
private theorem encodeRadixTuple_mono {B : ℕ} : ∀ {a b : List ℕ} (hab : a.length = b.length),
    (∀ j (hj : j < a.length), a[j] ≤ b[j]'(hab ▸ hj)) →
    encodeRadixTuple B a ≤ encodeRadixTuple B b := by
  intro a; induction a with
  | nil => intro b hab _; cases b with | nil => exact le_rfl | cons _ _ => simp at hab
  | cons x xs ihx =>
    intro b hab hall; cases b with
    | nil => simp at hab
    | cons y ys =>
      simp only [encodeRadixTuple, List.foldr_cons]
      exact Nat.add_le_add (hall 0 (Nat.zero_lt_succ _)) (Nat.mul_le_mul_left B
        (ihx (Nat.succ.inj hab) fun j hj ↦ hall (j + 1) (Nat.succ_lt_succ hj)))
private theorem encodeRadixTuple_lt_of_le_of_lt {B : ℕ} (hB : 0 < B) :
    ∀ {q₁ q₂ : List ℕ} (hlen : q₁.length = q₂.length),
      (∀ i (hi : i < q₁.length), q₁[i] ≤ q₂[i]'(hlen ▸ hi)) →
      (∃ (i : ℕ) (hi : i < q₁.length), q₁[i] < q₂[i]'(hlen ▸ hi)) →
      encodeRadixTuple B q₁ < encodeRadixTuple B q₂ := by
  intro q₁; induction q₁ with
  | nil => intro _ _ _ ⟨_, hi, _⟩; simp at hi
  | cons d₁ qs₁ ih =>
    intro q₂ hlen hle ⟨i, hi, hlt⟩; cases q₂ with
    | nil => simp at hlen
    | cons d₂ qs₂ =>
      have hlen' : qs₁.length = qs₂.length := Nat.succ.inj hlen
      have hd : d₁ ≤ d₂ := hle 0 (Nat.zero_lt_succ _)
      have hle_tail : ∀ j (hj : j < qs₁.length), qs₁[j] ≤ qs₂[j]'(hlen' ▸ hj) :=
        fun j hj ↦ hle (j + 1) (Nat.succ_lt_succ hj)
      rw [show encodeRadixTuple B (d₁ :: qs₁) = d₁ + B * encodeRadixTuple B qs₁ from rfl,
        show encodeRadixTuple B (d₂ :: qs₂) = d₂ + B * encodeRadixTuple B qs₂ from rfl]
      rcases i with _ | j
      · simp only [List.getElem_cons_zero] at hlt
        have := Nat.mul_le_mul_left B (encodeRadixTuple_mono (B := B) hlen' hle_tail); omega
      · simp only [List.getElem_cons_succ] at hlt
        have hstrict := ih hlen' hle_tail ⟨j, Nat.lt_of_succ_lt_succ hi, hlt⟩
        have hmul := Nat.mul_le_mul_left B hstrict
        rw [Nat.mul_succ] at hmul; have _ := hB; omega
/-! ### Exact dynamic programming table and solver -/
/-- Choose the longer of two candidate subsequences. -/
private def longerList (a b : List ℕ) : List ℕ :=
  if decide (a.length < b.length) then b else a
/-- Compute the dynamic-programming entry `table[r]` for prefix tuple `r`. -/
def lcsDPStepEntry (strings : List (List ℕ)) (N : ℕ) (table : List (List ℕ)) (r : ℕ) :
    List ℕ :=
  let B := lcsRadixBase strings
  let h := strings.length
  let p := decodeRadixTuple B h r
  let validPos : Bool :=
    decide (0 < h) &&
    (List.range h).all fun m ↦
      decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)
  if validPos then
    let c₀ := (strings.getD 0 []).getD (p.getD 0 0 - 1) 0
    let allMatch : Bool :=
      (List.range h).all fun m ↦ (strings.getD m []).getD (p.getD m 0 - 1) 0 == c₀
    let diagIdx := encodeRadixTupleCap N B (p.map (· - 1))
    let diagCand := if allMatch then table.getD diagIdx [] ++ [c₀] else []
    let dropCands := (List.range h).map fun m ↦
      table.getD (encodeRadixTupleCap N B (p.set m (p.getD m 0 - 1))) []
    let best0 := dropCands.foldl longerList diagCand
    if isSubseqBool best0 (strings.getD 0 []) then best0 else []
  else
    []
/-- One dynamic-programming transition appending `table[r]` for prefix tuple `r`. -/
def lcsDPStep (strings : List (List ℕ)) (N : ℕ) (table : List (List ℕ)) (r : ℕ) :
    List (List ℕ) :=
  table ++ [lcsDPStepEntry strings N table r]
/-- Exact multi-string DP table for `strings` over the first `N` mixed-radix prefix tuples. -/
def lcsDPTable (strings : List (List ℕ)) (N : ℕ) : List (List ℕ) :=
  (List.range N).foldl (lcsDPStep strings N) []
/-- Exact longest common subsequence of `strings` computed when `N ≥ (lcsRadixBase strings) ^ r`. -/
def longestCommonSubseqFuel (strings : List (List ℕ)) (N : ℕ) : List ℕ :=
  if strings.isEmpty then
    []
  else
    let B := lcsRadixBase strings
    (lcsDPTable strings N).getD (encodeRadixTupleCap N B (strings.map List.length)) []
private theorem getD_append_left_of_lt {α : Type*} {a b : List α} {i : ℕ} (d : α)
    (hi : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
private theorem getD_append_singleton_self {α : Type*} (a : List α) (x d : α) :
    (a ++ [x]).getD a.length d = x := by
  simp [List.getD_eq_getElem?_getD]
private theorem getD_eq_default_of_le {α : Type*} (a : List α) {i : ℕ} (d : α)
    (hi : a.length ≤ i) : a.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
private theorem lcsDPTable_prefix (strings : List (List ℕ)) (N : ℕ) :
    ∀ {k m : ℕ}, k ≤ m →
      (List.range k).foldl (lcsDPStep strings N) [] <+:
        (List.range m).foldl (lcsDPStep strings N) [] := by
  intro k m hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact List.prefix_refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact List.prefix_refl _
    · refine (ih (Nat.lt_succ_iff.1 hlt)).trans ?_
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact List.prefix_append _ _
private theorem foldl_lcsDPStep_length (strings : List (List ℕ)) (N k : ℕ) :
    ((List.range k).foldl (lcsDPStep strings N) []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lcsDPStep]; simp [ih]
private theorem lcsDPTable_getD_step (strings : List (List ℕ)) {N r : ℕ} (hr : r < N) :
    let sub := (List.range r).foldl (lcsDPStep strings N) []
    (lcsDPTable strings N).getD r [] = lcsDPStepEntry strings N sub r ∧
      ∀ q < r, sub.getD q [] = (lcsDPTable strings N).getD q [] := by
  intro sub
  have hpre1 : lcsDPStep strings N sub r <+: lcsDPTable strings N := by
    simpa [lcsDPTable, List.range_succ] using lcsDPTable_prefix strings N (k := r + 1) (m := N) hr
  have hsub_len : sub.length = r := foldl_lcsDPStep_length strings N r
  have hstep_len : (lcsDPStep strings N sub r).length = r + 1 := by simp [lcsDPStep, hsub_len]
  obtain ⟨rest, hrest⟩ := hpre1
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [← hrest, getD_append_left_of_lt [] (by omega), lcsDPStep, ← hsub_len,
      getD_append_singleton_self]
  · rw [← hrest, lcsDPStep, List.append_assoc, getD_append_left_of_lt [] (by omega)]
private theorem sublist_of_append_singleton_sublist {α : Type*} {s t : List α} {a : α}
    (h : s ++ [a] <+ t ++ [a]) : s <+ t := by
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 hu₂ with rfl | rfl
  · simp only [List.append_nil] at hu; subst hu; exact (List.sublist_append_left s [a]).trans hu₁
  · have hu₁_eq : u₁ = s := (List.append_left_inj [a]).1 hu.symm; subst hu₁_eq; exact hu₁
private theorem sublist_of_append_singleton_ne {α : Type*} {s t : List α} {a b : α}
    (hne : a ≠ b) (h : s ++ [a] <+ t ++ [b]) : s ++ [a] <+ t := by
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 hu₂ with rfl | rfl
  · rw [List.append_nil] at hu; subst hu; exact hu₁
  · exfalso; have hlast := congrArg List.getLast? hu; simp [hne] at hlast
private theorem foldl_longerList_mem {init : List ℕ} {cands : List (List ℕ)} :
    cands.foldl longerList init = init ∨ cands.foldl longerList init ∈ cands := by
  induction cands generalizing init with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rcases ih (init := longerList init c) with heq | hmem
    · rw [heq]; unfold longerList; split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem c hmem)
private theorem length_le_foldl_longerList (init : List ℕ) (cands : List (List ℕ)) :
    init.length ≤ (cands.foldl longerList init).length ∧
      ∀ c ∈ cands, c.length ≤ (cands.foldl longerList init).length := by
  induction cands generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hinit, hcs⟩ := ih (longerList init c)
    have h1 : init.length ≤ (longerList init c).length := by
      unfold longerList; by_cases hlt : init.length < c.length
      · simp [hlt]; omega
      · simp [hlt]
    have h2 : c.length ≤ (longerList init c).length := by
      unfold longerList; by_cases hlt : init.length < c.length
      · simp [hlt]
      · simp [hlt]; omega
    refine ⟨h1.trans hinit, fun x hx ↦ hx.elim (fun h ↦ h ▸ h2.trans hinit) (hcs x)⟩
private theorem lcsDPTable_spec {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ} :
    let B := lcsRadixBase strings
    let h := strings.length
    ∀ r < N, ∀ p : List ℕ,
      (hp_len : p.length = h) →
      (∀ m (hm : m < h), p[m]'(hp_len ▸ hm) ≤ strings[m].length) →
      encodeRadixTuple B p = r →
      (∀ m (hm : m < h),
        (lcsDPTable strings N).getD r [] <+ strings[m].take (p[m]'(hp_len ▸ hm))) ∧
      (∀ s : List ℕ,
        (∀ m (hm : m < h), s <+ strings[m].take (p[m]'(hp_len ▸ hm))) →
        s.length ≤ ((lcsDPTable strings N).getD r []).length) := by
  intro B h r
  have hB : 0 < B := lcsRadixBase_pos strings
  have hh : 0 < h := List.length_pos_iff.2 hne
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr p hp_len hp_le hp_enc
    have hp_lt_B : ∀ d ∈ p, d < B := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
      have hm' : m < h := hp_len ▸ hm
      exact Nat.lt_of_le_of_lt (hp_le m hm') (length_lt_lcsRadixBase (List.getElem_mem hm'))
    have hdec : decodeRadixTuple B h r = p := by
      rw [← hp_enc, ← hp_len]
      exact decodeRadixTuple_encodeRadixTuple hp_lt_B
    obtain ⟨hstep_eq, hsub_eq⟩ := lcsDPTable_getD_step strings hr
    set sub := (List.range r).foldl (lcsDPStep strings N) []
    by_cases hall_pos : ∀ m (hm : m < h), 1 ≤ p[m]'(hp_len ▸ hm)
    · have hvalid : (decide (0 < h) && (List.range h).all fun m ↦
          decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨hh, fun m hm ↦ ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm),
          List.getElem?_eq_getElem hm, Option.getD_some]; exact ⟨hall_pos m hm, hp_le m hm⟩
      let pDiag := p.map (· - 1)
      have hpDiag_len : pDiag.length = h := by simp [pDiag, hp_len]
      have hpDiag_le : ∀ m (hm : m < h), pDiag[m]'(hpDiag_len ▸ hm) ≤ strings[m].length :=
        fun m hm ↦ by simp only [pDiag, List.getElem_map]; exact (Nat.sub_le _ _).trans (hp_le m hm)
      have hpDiag_lt_r : encodeRadixTuple B pDiag < r := by
        rw [← hp_enc]
        refine encodeRadixTuple_lt_of_le_of_lt hB (by simp [pDiag])
          (fun _ _ ↦ by simp [pDiag]) ⟨0, hpDiag_len ▸ hh, ?_⟩
        simp only [pDiag, List.getElem_map]; have := hall_pos 0 hh; omega
      have hpDiag_cap : encodeRadixTupleCap N B pDiag = encodeRadixTuple B pDiag :=
        encodeRadixTupleCap_eq_of_lt hB (hpDiag_lt_r.trans hr)
      let pDrop (m : ℕ) := p.set m (p.getD m 0 - 1)
      have hpDrop_spec : ∀ m (hm : m < h), (pDrop m).length = h ∧
          (∀ j (hj : j < h),
            (pDrop m)[j]'(by simp only [pDrop, List.length_set, hp_len]; exact hj) ≤
            strings[j].length) ∧ encodeRadixTuple B (pDrop m) < r ∧
          encodeRadixTupleCap N B (pDrop m) = encodeRadixTuple B (pDrop m) := fun m hm ↦ by
        have hlen_m : (pDrop m).length = h := by simp [pDrop, hp_len]
        have hle_m : ∀ j (hj : j < h),
            (pDrop m)[j]'(hlen_m ▸ hj) ≤ strings[j].length := fun j hj ↦ by
          simp only [pDrop, List.getElem_set]; split_ifs with hmj
          · subst hmj
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm),
              Option.getD_some]; exact (Nat.sub_le _ _).trans (hp_le m hm)
          · exact hp_le j hj
        have hlt_m : encodeRadixTuple B (pDrop m) < r := by
          rw [← hp_enc]
          refine encodeRadixTuple_lt_of_le_of_lt hB (by simp [pDrop]) (fun j hj ↦ ?_)
            ⟨m, by simp only [pDrop, List.length_set, hp_len]; exact hm, ?_⟩
          · simp only [pDrop, List.getElem_set]; split_ifs with hmj
            · subst hmj; have hmp : m < p.length := by simpa [pDrop] using hj
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmp]
            · exact le_rfl
          · simp only [pDrop, List.getElem_set_self, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hp_len ▸ hm), Option.getD_some]
            have := hall_pos m hm; omega
        exact ⟨hlen_m, hle_m, hlt_m, encodeRadixTupleCap_eq_of_lt hB (hlt_m.trans hr)⟩
      let c₀ := (strings.getD 0 []).getD (p.getD 0 0 - 1) 0
      let allMatch : Bool :=
        (List.range h).all fun m ↦ (strings.getD m []).getD (p.getD m 0 - 1) 0 == c₀
      let diagIdx := encodeRadixTupleCap N B pDiag
      let diagCand := if allMatch then sub.getD diagIdx [] ++ [c₀] else []
      let dropCands := (List.range h).map fun m ↦ sub.getD (encodeRadixTupleCap N B (pDrop m)) []
      let best0 := dropCands.foldl longerList diagCand
      let best := if isSubseqBool best0 (strings.getD 0 []) then best0 else []
      have hentry : (lcsDPTable strings N).getD r [] = best := by
        rw [hstep_eq]; unfold lcsDPStepEntry
        simp only [B, h, hdec, hvalid, ↓reduceIte, c₀, allMatch, diagIdx, pDiag, diagCand,
          dropCands, pDrop, best0, best]
      have hdiag_sub : ∀ m (hm : m < h), diagCand <+ strings[m].take (p[m]'(hp_len ▸ hm)) :=
        fun m hm ↦ by
        dsimp only [diagCand, diagIdx]; split_ifs with hmatch
        · simp only [allMatch, List.all_eq_true, List.mem_range, beq_iff_eq] at hmatch
          rw [hpDiag_cap, hsub_eq _ hpDiag_lt_r]
          obtain ⟨hih_sub, -⟩ :=
            ih _ hpDiag_lt_r (hpDiag_lt_r.trans hr) pDiag hpDiag_len hpDiag_le rfl
          have h1 := hih_sub m hm; simp only [pDiag, List.getElem_map] at h1
          have hpm_pos := hall_pos m hm; have hpm_le := hp_le m hm
          have hlt_str : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by omega
          have htake : strings[m].take (p[m]'(hp_len ▸ hm)) =
              strings[m].take (p[m]'(hp_len ▸ hm) - 1) ++ [strings[m][p[m]'(hp_len ▸ hm) - 1]] := by
            have htake' := List.take_succ_eq_append_getElem hlt_str
            rwa [show p[m]'(hp_len ▸ hm) - 1 + 1 = p[m]'(hp_len ▸ hm) by omega] at htake'
          have hcm : strings[m][p[m]'(hp_len ▸ hm) - 1] = c₀ := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
              List.getElem?_eq_getElem (hp_len ▸ hm), List.getElem?_eq_getElem hlt_str] using
                hmatch m hm
          rw [htake, hcm]; exact h1.append_right [c₀]
        · exact List.nil_sublist _
      have hdrop_sub : ∀ k (hk : k < h) m (hm : m < h),
          sub.getD (encodeRadixTupleCap N B (pDrop k)) [] <+
            strings[m].take (p[m]'(hp_len ▸ hm)) := fun k hk m hm ↦ by
        obtain ⟨hlen_k, hle_k, hlt_k, hcap_k⟩ := hpDrop_spec k hk
        rw [hcap_k, hsub_eq _ hlt_k]
        obtain ⟨hih_sub, -⟩ := ih _ hlt_k (hlt_k.trans hr) (pDrop k) hlen_k hle_k rfl
        have h1 := hih_sub m hm
        have hpget : (pDrop k)[m]'(hlen_k ▸ hm) =
            if k = m then p.getD k 0 - 1 else p[m]'(hp_len ▸ hm) := by
          simp [pDrop, List.getElem_set]
        rw [hpget] at h1; split_ifs at h1 with hkm
        · subst hkm
          rw [show p.getD k 0 = p[k]'(hp_len ▸ hk) by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hk)]] at h1
          exact h1.trans (List.take_sublist_take_left (Nat.sub_le _ _))
        · exact h1
      have hbest0_sub : ∀ m (hm : m < h), best0 <+ strings[m].take (p[m]'(hp_len ▸ hm)) :=
        fun m hm ↦ by
        rcases foldl_longerList_mem (init := diagCand) (cands := dropCands) with heq | hmem
        · dsimp only [best0]; rw [heq]; exact hdiag_sub m hm
        · dsimp only [best0]; obtain ⟨k, hk, hcand_eq⟩ := List.mem_map.1 hmem
          rw [← hcand_eq]; exact hdrop_sub k (List.mem_range.1 hk) m hm
      have hbest_eq : best = best0 := by
        have h0' : best0 <+ strings.getD 0 [] := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh] using
            (hbest0_sub 0 hh).trans (List.take_sublist _ _)
        dsimp only [best]; rw [(isSubseqBool_eq_true_iff best0 (strings.getD 0 [])).2 h0']; rfl
      rw [hentry, hbest_eq]
      refine ⟨hbest0_sub, fun s hs ↦ ?_⟩
      obtain ⟨hle_diag, hle_drops⟩ := length_le_foldl_longerList diagCand dropCands
      induction s using List.reverseRecOn with
      | nil => simp
      | append_singleton s' last _ =>
        by_cases hall_last : ∀ m (hm : m < h),
            strings[m][p[m]'(hp_len ▸ hm) - 1]'(by
              have := hall_pos m hm; have := hp_le m hm; omega) = last
        · have hc₀_eq : c₀ = last := by
            have h0_lt : p[0]'(hp_len ▸ hh) - 1 < strings[0].length := by
              have := hall_pos 0 hh; have := hp_le 0 hh; omega
            simpa [c₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh,
              List.getElem?_eq_getElem (hp_len ▸ hh), List.getElem?_eq_getElem h0_lt] using
              hall_last 0 hh
          have hmatch : allMatch = true := by
            simp only [allMatch, List.all_eq_true, List.mem_range, beq_iff_eq]
            intro m hm
            have hm_lt : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by
              have := hall_pos m hm; have := hp_le m hm; omega
            rw [hc₀_eq]
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
              List.getElem?_eq_getElem (hp_len ▸ hm), List.getElem?_eq_getElem hm_lt] using
              hall_last m hm
          have hs'_sub : ∀ m (hm : m < h), s' <+ strings[m].take (pDiag[m]'(hpDiag_len ▸ hm)) :=
            fun m hm ↦ by
            have hsm := hs m hm
            have hm_lt : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by
              have := hall_pos m hm; have := hp_le m hm; omega
            have htake' := List.take_succ_eq_append_getElem hm_lt
            rw [show p[m]'(hp_len ▸ hm) - 1 + 1 = p[m]'(hp_len ▸ hm) by
              have := hall_pos m hm; omega] at htake'
            rw [htake', hall_last m hm] at hsm
            simpa [pDiag] using sublist_of_append_singleton_sublist hsm
          obtain ⟨-, hih_opt⟩ := ih _ hpDiag_lt_r (hpDiag_lt_r.trans hr)
            pDiag hpDiag_len hpDiag_le rfl
          have hs'_le := hih_opt s' hs'_sub
          have hdiag_len : diagCand.length =
              ((lcsDPTable strings N).getD (encodeRadixTuple B pDiag) []).length + 1 := by
            simp only [diagCand, diagIdx, hmatch, ↓reduceIte]
            rw [hpDiag_cap, hsub_eq _ hpDiag_lt_r, List.length_append, List.length_singleton]
          calc (s' ++ [last]).length = s'.length + 1 := by simp
            _ ≤ diagCand.length := by omega
            _ ≤ best0.length := hle_diag
        · simp only [not_forall] at hall_last
          obtain ⟨m₀, hm₀, hne_last⟩ := hall_last
          obtain ⟨hlen_m₀, hle_m₀, hlt_m₀, hcap_m₀⟩ := hpDrop_spec m₀ hm₀
          have hs_drop : ∀ m (hm : m < h),
              s' ++ [last] <+ strings[m].take ((pDrop m₀)[m]'(hlen_m₀ ▸ hm)) := fun m hm ↦ by
            simp only [pDrop, List.getElem_set]; split_ifs with hmm₀
            · subst hmm₀
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm₀),
                Option.getD_some]
              have hsm₀ := hs m₀ hm₀
              have hm₀_lt : p[m₀]'(hp_len ▸ hm₀) - 1 < strings[m₀].length := by
                have := hall_pos m₀ hm₀; have := hp_le m₀ hm₀; omega
              have htake' := List.take_succ_eq_append_getElem hm₀_lt
              rw [show p[m₀]'(hp_len ▸ hm₀) - 1 + 1 = p[m₀]'(hp_len ▸ hm₀) by
                have := hall_pos m₀ hm₀; omega] at htake'
              rw [htake'] at hsm₀; exact sublist_of_append_singleton_ne (Ne.symm hne_last) hsm₀
            · exact hs m hm
          obtain ⟨-, hih_opt⟩ := ih _ hlt_m₀ (hlt_m₀.trans hr) (pDrop m₀) hlen_m₀ hle_m₀ rfl
          have hcand_le := hle_drops _ (List.mem_map.2 ⟨m₀, List.mem_range.2 hm₀, rfl⟩)
          rw [hcap_m₀, hsub_eq _ hlt_m₀] at hcand_le
          exact (hih_opt (s' ++ [last]) hs_drop).trans hcand_le
    · simp only [not_forall, not_le] at hall_pos
      obtain ⟨m₀, hm₀, hm₀_lt⟩ := hall_pos
      have hm₀_zero : p[m₀]'(hp_len ▸ hm₀) = 0 := by omega
      have hvalid_f : (decide (0 < h) && (List.range h).all fun m ↦
          decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)) = false := by
        rw [Bool.and_eq_false_iff]
        refine Or.inr (List.all_eq_false.2 ⟨m₀, List.mem_range.2 hm₀, ?_⟩)
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm₀), hm₀_zero]
      have hentry_nil : (lcsDPTable strings N).getD r [] = [] := by
        rw [hstep_eq]; unfold lcsDPStepEntry
        simp only [B, h, hdec, hvalid_f, Bool.false_eq_true, ↓reduceIte]
      rw [hentry_nil]; refine ⟨fun _ _ ↦ List.nil_sublist _, fun s hs ↦ ?_⟩
      have hs0 := hs m₀ hm₀; rw [hm₀_zero, List.take_zero, List.sublist_nil] at hs0; simp [hs0]
/-- **Soundness of `longestCommonSubseqFuel`**: when `strings ≠ []` and
`N ≥ (lcsRadixBase strings) ^ strings.length`, `longestCommonSubseqFuel strings N` is a common
subsequence of every string in `strings`. -/
theorem longestCommonSubseqFuel_sublist {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ}
    (hN : lcsRadixBase strings ^ strings.length ≤ N) {t : List ℕ} (ht : t ∈ strings) :
    longestCommonSubseqFuel strings N <+ t := by
  let B := lcsRadixBase strings; let p := strings.map List.length
  have hB : 0 < B := lcsRadixBase_pos strings
  have hp_lt : ∀ d ∈ p, d < B := fun d hd ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd; exact length_lt_lcsRadixBase hu
  have hr_lt : encodeRadixTuple B p < N :=
    (encodeRadixTuple_lt_pow hB hp_lt).trans_le (by simpa [p] using hN)
  obtain ⟨hsub, -⟩ := lcsDPTable_spec hne (encodeRadixTuple B p) hr_lt p
    (by simp [p]) (fun m hm ↦ by simp [p]) rfl
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
  have h1 := hsub m hm; simp only [p, List.getElem_map, List.take_length] at h1
  simpa [longestCommonSubseqFuel, List.isEmpty_eq_false_iff.2 hne, B, p,
    encodeRadixTupleCap_eq_of_lt hB hr_lt] using h1
/-- **Optimality of `longestCommonSubseqFuel`**: when `strings ≠ []` and
`N ≥ (lcsRadixBase strings) ^ strings.length`, every common subsequence `s` of `strings` has length
at most `(longestCommonSubseqFuel strings N).length`. -/
theorem length_le_longestCommonSubseqFuel {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ}
    (hN : lcsRadixBase strings ^ strings.length ≤ N) {s : List ℕ}
    (hs : ∀ t ∈ strings, s <+ t) : s.length ≤ (longestCommonSubseqFuel strings N).length := by
  let B := lcsRadixBase strings; let p := strings.map List.length
  have hB : 0 < B := lcsRadixBase_pos strings
  have hp_lt : ∀ d ∈ p, d < B := fun d hd ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd; exact length_lt_lcsRadixBase hu
  have hr_lt : encodeRadixTuple B p < N :=
    (encodeRadixTuple_lt_pow hB hp_lt).trans_le (by simpa [p] using hN)
  obtain ⟨-, hopt⟩ := lcsDPTable_spec hne (encodeRadixTuple B p) hr_lt p
    (by simp [p]) (fun m hm ↦ by simp [p]) rfl
  simpa [longestCommonSubseqFuel, List.isEmpty_eq_false_iff.2 hne, B, p,
    encodeRadixTupleCap_eq_of_lt hB hr_lt] using
    hopt s fun m hm ↦ by simpa [p] using hs strings[m] (List.getElem_mem hm)
/-! ### Polynomial-time certificate in `(strings, unary N)` and `XP` membership -/
private def frameDouble (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]
private def encodeFramedStringList (ss : List (List ℕ)) : List Bool :=
  ss.flatMap fun s ↦ frameDouble (encodeBinaryNatList s)
private theorem hasCslibEncoding_framedStrings :
    HasCslibEncoding encodeFramedStringList encStringList :=
  HasCslibEncoding.of_framedList fun _ ↦ rfl
private theorem length_frameDouble (w : List Bool) : (frameDouble w).length = 2 * w.length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  simp [frameDouble, hfm]
private theorem frameDouble_props (w rest : List Bool) :
    let m := w.length; let L := frameDouble w ++ rest
    L.length / 2 = m + 1 + rest.length / 2 ∧
      (∀ q < m, L.getD (2 * q) false = true ∧ L.getD (2 * q + 1) false = w.getD q false) ∧
      L.getD (2 * m) false = false ∧
      (∀ q, L.getD (2 * (m + 1 + q)) false = rest.getD (2 * q) false ∧
        L.getD (2 * (m + 1 + q) + 1) false = rest.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hfd := length_frameDouble w
  refine ⟨by rw [List.length_append, hfd]; omega, ?_, ?_, ?_⟩
  · intro q hq
    have hlt0 : 2 * q < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hlt1 : 2 * q + 1 < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hget : ∀ (bs : List Bool) (j : ℕ), j < bs.length →
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j) false = true ∧
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j + 1) false = bs.getD j false := fun bs ↦ by
      induction bs with | nil => intro _ hj; simp at hj | cons b bs ih =>
        intro j hj; cases j with | zero => simp | succ j =>
          simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega,
            show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using ih j (by simpa using hj)
    simp only [frameDouble, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt0, List.getElem?_append_left hlt1]
    simpa [List.getD_eq_getElem?_getD] using hget w q hq
  · rw [frameDouble, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hfm]), hfm, Nat.sub_self]; simp
  · intro q
    have h0 : (frameDouble w).length ≤ 2 * (w.length + 1 + q) := by rw [hfd]; omega
    have h1 : (frameDouble w).length ≤ 2 * (w.length + 1 + q) + 1 := by rw [hfd]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h0,
      List.getElem?_append_right h1, hfd]
    rw [show 2 * (w.length + 1 + q) - (2 * w.length + 2) = 2 * q by omega,
      show 2 * (w.length + 1 + q) + 1 - (2 * w.length + 2) = 2 * q + 1 by omega]; exact ⟨rfl, rfl⟩
private theorem rawDelimCount_framedStrings (ss : List (List ℕ)) :
    rawDelimCount (encodeFramedStringList ss) ((encodeFramedStringList ss).length / 2) =
      ss.length := by
  induction ss with
  | nil => simp [encodeFramedStringList, rawDelimCount]
  | cons s ss ih =>
    have hcons : encodeFramedStringList (s :: ss) =
        frameDouble (encodeBinaryNatList s) ++ encodeFramedStringList ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDouble_props (encodeBinaryNatList s) (encodeFramedStringList ss)
    set m := (encodeBinaryNatList s).length; set L := encodeFramedStringList (s :: ss)
    have hpre : ((List.range m).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [hcons, (hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q ↦ !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl
    have hpost : (((List.range ((encodeFramedStringList ss).length / 2)).map (m + 1 + ·)).filter
        fun q ↦ !(L.getD (2 * q) false)).length = ss.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by rw [Function.comp_apply, hcons, (hrest q).1]
    simp only [rawDelimCount]
    rw [show L.length / 2 = m + 1 + (encodeFramedStringList ss).length / 2 from hcons ▸ hdiv,
      List.range_add, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]; omega
private theorem rawExtractBits_framedStrings (ss : List (List ℕ)) (k : ℕ) :
    rawExtractBits (encodeFramedStringList ss) k = encodeBinaryNatList (ss.getD k []) := by
  induction ss generalizing k with
  | nil => simp [encodeFramedStringList, rawExtractBits, encodeBinaryNatList_def]
  | cons s ss ih =>
    have hcons : encodeFramedStringList (s :: ss) =
        frameDouble (encodeBinaryNatList s) ++ encodeFramedStringList ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDouble_props (encodeBinaryNatList s) (encodeFramedStringList ss)
    set m := (encodeBinaryNatList s).length; set L := encodeFramedStringList (s :: ss)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp ↦ by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [hcons, (hbit q (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeFramedStringList ss) q := fun q ↦ by
      simp only [rawDelimCount]
      rw [List.range_add, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append,
        show ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 from
          hdc_pre m le_rfl,
        show ([m].filter fun r ↦ !(L.getD (2 * r) false)).length = 1 by
          rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl,
        List.filter_map, List.length_map]
      congr 2; exact List.filter_congr fun r _ ↦ by rw [Function.comp_apply, hcons, (hrest r).1]
    simp only [rawExtractBits]
    rw [show L.length / 2 = m + 1 + (encodeFramedStringList ss).length / 2 from hcons ▸ hdiv,
      List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append,
      show ([m].flatMap fun p ↦ if L.getD (2 * p) false && decide (rawDelimCount L p = k) then
        [L.getD (2 * p + 1) false] else []) = [] by
          rw [List.flatMap_cons, List.flatMap_nil, hcons, hdel]; rfl, List.append_nil]
    cases k with
    | zero =>
      have hpost_nil :
          ((List.range ((encodeFramedStringList ss).length / 2)).map (m + 1 + ·)).flatMap
            (fun p ↦ if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
              [L.getD (2 * p + 1) false] else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun p hp ↦ by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; rw [hdc_post q]; simp
      rw [hpost_nil, List.append_nil]
      have hfm : (List.range m).flatMap (fun p ↦ [(encodeBinaryNatList s).getD p false]) =
          encodeBinaryNatList s := by
        refine List.ext_getElem (by simp [List.length_flatMap, List.map_const', m]) fun i h1 h2 ↦ ?_
        have him : i < m := by simpa [List.length_flatMap, List.map_const'] using h1
        have hget := getD_flatMap_const (f := fun p ↦ [(encodeBinaryNatList s).getD p false])
          (m := 1) (fun _ ↦ rfl) (List.range m) false (k := i) (j := 0) (by simpa using him)
          (by decide)
        rwa [Nat.mul_one, Nat.add_zero, List.getElem_range, List.getD_cons_zero,
          List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hget
      have hpre_eq : (List.range m).flatMap (fun p ↦ if L.getD (2 * p) false &&
          decide (rawDelimCount L p = 0) then [L.getD (2 * p + 1) false] else []) =
          encodeBinaryNatList s := by
        rw [← hfm]; refine List.flatMap_congr fun p hp ↦ ?_
        have hpm : p < m := List.mem_range.mp hp
        rw [hdc_pre p hpm.le, hcons, (hbit p hpm).1, (hbit p hpm).2]; simp
      simpa using hpre_eq
    | succ k =>
      rw [List.flatMap_eq_nil_iff.mpr (fun p hp ↦ by
            rw [hdc_pre p (List.mem_range.mp hp).le]; simp),
        List.nil_append, List.flatMap_map]
      have hpost_eq : (List.range ((encodeFramedStringList ss).length / 2)).flatMap
          (fun q ↦ if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k + 1)
            then [L.getD (2 * (m + 1 + q) + 1) false] else []) =
          rawExtractBits (encodeFramedStringList ss) k := by
        rw [rawExtractBits_def]; refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdc_post q, hcons, (hrest q).1, (hrest q).2,
          show decide (1 + rawDelimCount (encodeFramedStringList ss) q = k + 1) =
            decide (rawDelimCount (encodeFramedStringList ss) q = k) by
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega]
      simpa only [Function.comp_apply, List.getD_cons_succ] using hpost_eq.trans (ih k)
private theorem computableInPolyTime_frameDouble :
    ComputableInPolyTime (id : List Bool → List Bool) id frameDouble := by
  let hbody : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  have hbuild := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hbody
  refine (polyTime_list_append hbuild (computableInPolyTime_const _ id [false, false])).of_eq
    fun w ↦ ?_
  have hflat : (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := by
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg ([true, b] ++ ·) ih
  simp only [frameDouble, id_eq, hflat]
private theorem computableInPolyTime_length_framedStringList :
    ComputableInPolyTime encodeFramedStringList unaryUnit (fun ss : List (List ℕ) ↦ ss.length) := by
  have hhalf : ComputableInPolyTime encodeFramedStringList unaryUnit
      (fun ss : List (List ℕ) ↦ (encodeFramedStringList ss).length / 2) :=
    polyTime_div (computableInPolyTime_length encodeFramedStringList)
      (computableInPolyTime_const _ unaryUnit 2)
  have hraw := ((computableInPolyTime_encode_raw encodeFramedStringList).prodMk hhalf).comp
    computableInPolyTime_rawDelimCount
  exact hraw.of_eq fun ss ↦ rawDelimCount_framedStrings ss
private theorem computableInPolyTime_getD_framedStringList :
    ComputableInPolyTime (encodeProdList encodeFramedStringList unaryUnit) encodeBinaryNatList
      (fun p : List (List ℕ) × ℕ ↦ p.1.getD p.2 []) := by
  have hto : ComputableInPolyTime (encodeProdList encodeFramedStringList unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List (List ℕ) × ℕ ↦ (encodeFramedStringList p.1, p.2)) :=
    ((computableInPolyTime_fst encodeFramedStringList unaryUnit).comp
      (computableInPolyTime_encode_raw encodeFramedStringList)).prodMk
      (computableInPolyTime_snd encodeFramedStringList unaryUnit)
  exact computableInPolyTime_of_raw (hto.comp computableInPolyTime_rawExtractBits)
    fun p ↦ rawExtractBits_framedStrings p.1 p.2
private theorem computableInPolyTime_unary_to_binNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.2 + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k; induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n
private theorem length_le_encodeBinaryNatList (t : List ℕ) :
    t.length ≤ (encodeBinaryNatList t).length := by
  induction t with
  | nil => simp
  | cons a ts ih => simp [encodeBinaryNatList_cons]; omega
private theorem length_le_encStringList_of_mem {t : List ℕ} {ss : List (List ℕ)} (ht : t ∈ ss) :
    t.length ≤ (encStringList ss).length :=
  (length_le_encodeBinaryNatList t).trans (length_encNatList_le_encStringList ht)
private theorem length_le_encodeFramedStringList_of_mem {t : List ℕ} {ss : List (List ℕ)}
    (ht : t ∈ ss) : (encodeBinaryNatList t).length ≤ (encodeFramedStringList ss).length := by
  induction ss with
  | nil => simp at ht
  | cons u us ih =>
    have hcons : (encodeFramedStringList (u :: us)).length =
        2 * (encodeBinaryNatList u).length + 2 + (encodeFramedStringList us).length := by
      simp [encodeFramedStringList, length_frameDouble]
    rw [hcons]
    rcases List.mem_cons.1 ht with rfl | hus
    · omega
    · have := ih hus; omega
private theorem polyTime_lcsRadixBase_unary :
    ComputableInPolyTime encodeFramedStringList unaryUnit lcsRadixBase := by
  have hB : ComputableInPolyTime encodeFramedStringList unaryUnit
      (fun ss ↦ (encodeFramedStringList ss).length + 1) :=
    polyTime_add (computableInPolyTime_length encodeFramedStringList)
      (computableInPolyTime_const _ unaryUnit 1)
  let e1 := encodeProdList encodeFramedStringList unaryUnit
  have hss1 := computableInPolyTime_fst encodeFramedStringList unaryUnit
  have hk1 := computableInPolyTime_snd encodeFramedStringList unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have h12 := computableInPolyTime_fst e1 unaryUnit
  have hi2 := computableInPolyTime_snd e1 unaryUnit
  have hstrLen :=
    (((h12.comp hss1).prodMk hi2).comp computableInPolyTime_getD_framedStringList).comp
      computableInPolyTime_length_binNatList
  have hhas := (hss1.comp computableInPolyTime_length_framedStringList).exists_lt
    (polyTime_lt (h12.comp hk1) hstrLen)
  have hmax : ComputableInPolyTime encodeFramedStringList unaryUnit
      (fun ss ↦ (ss.map List.length).foldl max 0) := by
    refine (hB.count_lt hhas).of_eq fun ss ↦ ?_
    set M := (ss.map List.length).foldl max 0
    have hM_le : M ≤ (encodeFramedStringList ss).length := by
      refine foldl_max_le (Nat.zero_le _) fun len hlen ↦ ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hlen
      exact (length_le_encodeBinaryNatList t).trans (length_le_encodeFramedStringList_of_mem ht)
    have hiff : ∀ k, ((List.range ss.length).any fun i ↦ decide (k < (ss.getD i []).length)) = true
        ↔ k < M := fun k ↦ by
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hlt⟩
        have hmem : ss[i] ∈ ss := List.getElem_mem hi
        rw [List.getD_eq_getElem _ _ hi] at hlt
        have hlt2 := length_lt_lcsRadixBase hmem
        unfold lcsRadixBase at hlt2; omega
      · intro hlt
        by_contra! hall
        have hle : M ≤ k := foldl_max_le (Nat.zero_le k) fun len hlen ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hlen
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
          have := hall i hi; rwa [List.getD_eq_getElem _ _ hi] at this
        omega
    have hfilt : ((List.range ((encodeFramedStringList ss).length + 1)).filter
        fun k ↦ (List.range ss.length).any fun i ↦ decide (k < (ss.getD i []).length)) =
        List.range M := by
      rw [show List.range ((encodeFramedStringList ss).length + 1) =
          List.range M ++ (List.range ((encodeFramedStringList ss).length + 1 - M)).map (M + ·) by
            rw [← List.range_add]; congr 1; omega,
        List.filter_append, List.filter_eq_self.mpr (fun k hk ↦ (hiff k).2 (List.mem_range.mp hk)),
        List.filter_eq_nil_iff.mpr (fun k hk h ↦ by
          obtain ⟨d, -, rfl⟩ := List.mem_map.mp hk; have := (hiff (M + d)).1 h; omega),
        List.append_nil]
    dsimp only [Function.comp_apply]; rw [hfilt, List.length_range]
  exact polyTime_add hmax (computableInPolyTime_const _ unaryUnit 1)
/-- `lcsRadixBase` is computable in polynomial time with unary output. -/
theorem computableInPolyTime_lcsRadixBase :
    ComputableInPolyTime encStringList encUnary lcsRadixBase :=
  (hasCslibEncoding_framedStrings.of_cslib.comp polyTime_lcsRadixBase_unary).comp
    (inferInstance : HasCslibEncoding unaryUnit encUnary).to_cslib
private theorem decodeRadixTuple_eq_map (B h r : ℕ) :
    decodeRadixTuple B h r = (List.range h).map fun m ↦ min B (((· / B)^[m] r) % B) := by
  have hgen : ∀ k, (List.range k).foldl (fun st (_ : ℕ) ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
      (r, []) = ((· / B)^[k] r, (List.range k).map fun m ↦ min B (((· / B)^[m] r) % B)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton, Function.iterate_succ_apply']
  exact congrArg Prod.snd (hgen h)
private theorem polyTime_baseDigit :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun p : (ℕ × ℕ) × ℕ ↦ ((· / p.1.1)^[p.2] p.1.2) % p.1.1) := by
  let e0 := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hp0 := computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hB := hp0.comp (computableInPolyTime_fst unaryUnit unaryUnit)
  have hr := hp0.comp (computableInPolyTime_snd unaryUnit unaryUnit)
  have hm := computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hU2B : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ List.replicate n true) :=
    (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
      rw [unaryUnit_def, List.map_replicate]; rfl
  let step : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate (q.2.length / q.1.1.1.1) true
  have hinv : ∀ (p : (ℕ × ℕ) × ℕ) (k : ℕ),
      iterUnary step ((fun n ↦ List.replicate n true) ∘ Prod.snd ∘ Prod.fst) p k =
        List.replicate ((· / p.1.1)^[k] p.1.2) true := fun p k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, Function.iterate_succ_apply']
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList e0 unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (polyTime_div ((computableInPolyTime_snd _ _).comp (computableInPolyTime_length _))
      (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp hB)).comp hU2B
  have hiter := hm.iterate_unary (hr.comp hU2B) hstep Polynomial.X fun p k _ ↦ by
    rw [hinv p k, List.length_replicate, Polynomial.eval_X]
    have hdiv_le : ∀ t a, ((· / p.1.1)^[t] a) ≤ a := fun t a ↦ by
      induction t generalizing a with
      | zero => exact le_rfl
      | succ t ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (Nat.div_le_self _ _)
    have h1 : p.1.2 ≤ (e0 p).length := by
      simp only [e0, encodeProdList_def, unaryUnit_def, List.length_append, List.length_map,
        List.length_replicate]; omega
    exact (hdiv_le k p.1.2).trans h1
  exact (((hiter.comp (computableInPolyTime_length _)).prodMk hB).comp
    computableInPolyTime_mod_unary).of_eq fun p ↦ by
      simp only [Function.comp_apply, id_eq, hinv, List.length_replicate]
private theorem polyTime_min_unary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (polyTime_le hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
private theorem polyTime_encodeRadixTupleCap_fn {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN fB fh : α → ℕ} {fd : α × ℕ → ℕ}
    (hfN : ComputableInPolyTime ea unaryUnit fN)
    (hfB : ComputableInPolyTime ea unaryUnit fB)
    (hfh : ComputableInPolyTime ea unaryUnit fh)
    (hfd : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit fd)
    (hN_bound : ∃ P : Polynomial ℕ, ∀ x, fN x ≤ P.eval (ea x).length) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ encodeRadixTupleCap (fN x) (fB x) ((List.range (fh x)).map fun m ↦ fd (x, m))) := by
  obtain ⟨P, hP⟩ := hN_bound
  have hU2B : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ List.replicate n true) :=
    (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
      rw [unaryUnit_def, List.map_replicate]; rfl
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    List.replicate (min (fN q.1.1) (q.2.length * fB q.1.1 + fd (q.1.1, fh q.1.1 - 1 - q.1.2))) true
  have hinv : ∀ (x : α) (k : ℕ), k ≤ fh x →
      iterUnary step (fun _ ↦ []) x k =
        List.replicate ((((List.range (fh x)).map fun m ↦ fd (x, m)).reverse.take k).foldl
          (fun acc d ↦ min (fN x) (acc * fB x + d)) 0) true := fun x k hk ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega)]
      simp only [step, List.length_replicate]
      have hlen : (((List.range (fh x)).map fun m ↦ fd (x, m)).reverse).length = fh x := by simp
      have hlt : k < (((List.range (fh x)).map fun m ↦ fd (x, m)).reverse).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 4
      rw [List.getElem_reverse, List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let e1 := encodeProdList ea unaryUnit
    have hq := computableInPolyTime_fst e1 (id : List Bool → List Bool)
    have hacc := (computableInPolyTime_snd e1 (id : List Bool → List Bool)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
    have hx := hq.comp (computableInPolyTime_fst ea unaryUnit)
    have hj := hq.comp (computableInPolyTime_snd ea unaryUnit)
    have hidx := polyTime_sub
      (polyTime_sub (hx.comp hfh) (computableInPolyTime_const _ unaryUnit 1)) hj
    have hd := (hx.prodMk hidx).comp hfd
    exact (polyTime_min_unary (hx.comp hfN)
      (polyTime_add (polyTime_mul hacc (hx.comp hfB)) hd)).comp hU2B
  have hiter := hfh.iterate_unary (computableInPolyTime_const ea (id : List Bool → List Bool) [])
    hstep P fun x j hj ↦ by
      rw [hinv x j hj, List.length_replicate]
      cases j with
      | zero => simp
      | succ j =>
        have hlen : (((List.range (fh x)).map fun m ↦ fd (x, m)).reverse).length = fh x := by simp
        have hlt : j < (((List.range (fh x)).map fun m ↦ fd (x, m)).reverse).length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        exact (Nat.min_le_left _ _).trans (hP x)
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun x ↦ by
    simp only [Function.comp_apply, id_eq, hinv x (fh x) le_rfl, List.length_replicate,
      encodeRadixTupleCap]
    rw [List.take_of_length_le (by simp)]
private theorem foldl_longerList_eq_firstMax (init : List ℕ) (L : List (List ℕ)) :
    let all := init :: L
    L.foldl longerList init = all.getD
      ((List.range all.length).filter fun k ↦
        !((List.range (k + 1)).any fun i ↦
          (List.range all.length).all fun j ↦
            decide ((all.getD j []).length ≤ (all.getD i []).length))).length [] := by
  induction L using List.reverseRecOn with
  | nil => simp [List.range_succ]
  | append_singleton L x ih =>
    dsimp only at ih ⊢; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    set all₀ := init :: L; set all₁ := init :: (L ++ [x])
    have hall₁ : all₁ = all₀ ++ [x] := rfl
    have hlen₁ : all₁.length = all₀.length + 1 := by simp [hall₁]
    have hfirst : ∀ (ys : List (List ℕ)) (m : ℕ), m < ys.length →
        (∀ j < ys.length, (ys.getD j []).length ≤ (ys.getD m []).length) →
        (∀ i < m, ∃ j < ys.length, (ys.getD i []).length < (ys.getD j []).length) →
        ((List.range ys.length).filter fun k ↦ !((List.range (k + 1)).any fun i ↦
            (List.range ys.length).all fun j ↦
              decide ((ys.getD j []).length ≤ (ys.getD i []).length))).length = m := by
      intro ys m hm hmax hmin
      have hsp : List.range ys.length =
          List.range m ++ (List.range (ys.length - m)).map (m + ·) := by
        rw [← List.range_add, Nat.add_sub_of_le hm.le]
      have hsplit : ((List.range ys.length).filter fun k ↦ !((List.range (k + 1)).any fun i ↦
          (List.range ys.length).all fun j ↦
            decide ((ys.getD j []).length ≤ (ys.getD i []).length))) =
          ((List.range m ++ (List.range (ys.length - m)).map (m + ·)).filter fun k ↦
            !((List.range (k + 1)).any fun i ↦ (List.range ys.length).all fun j ↦
              decide ((ys.getD j []).length ≤ (ys.getD i []).length))) := by rw [← hsp]
      rw [hsplit, List.filter_append, List.filter_eq_self.mpr (fun k hk ↦ by
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, List.all_eq_true,
          decide_eq_true_eq]; intro i hi hge
        obtain ⟨j, hj, hlt⟩ := hmin i (by have := List.mem_range.mp hk; omega)
        have := hge j hj; omega), List.filter_eq_nil_iff.mpr (fun k hk ↦ by
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp hk
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
          List.all_eq_true, decide_eq_true_eq]; exact fun h ↦ h ⟨m, by omega, hmax⟩),
        List.append_nil, List.length_range]
    obtain ⟨m₀', hm₀'_mem, hm₀'max⟩ := Finset.exists_max_image (Finset.range all₀.length)
      (fun i ↦ (all₀.getD i []).length) (Finset.nonempty_range_iff.mpr (List.cons_ne_nil _ _ |>
        List.length_pos_iff.mpr |> Nat.ne_of_gt))
    let P₀ (i : ℕ) : Prop := i < all₀.length ∧
      ∀ j < all₀.length, (all₀.getD j []).length ≤ (all₀.getD i []).length
    have hex : ∃ i, P₀ i := ⟨m₀', Finset.mem_range.mp hm₀'_mem,
      fun j hj ↦ hm₀'max j (Finset.mem_range.mpr hj)⟩
    classical
    let m₀ := Nat.find hex; obtain ⟨hm₀lt, hm₀max⟩ := Nat.find_spec hex
    have hm₀min : ∀ i < m₀, ∃ j < all₀.length, (all₀.getD i []).length < (all₀.getD j []).length :=
      fun i hi ↦ by
        by_contra! hle; exact Nat.find_min hex hi ⟨hi.trans hm₀lt, fun j hj ↦ hle j hj⟩
    rw [hfirst all₀ m₀ hm₀lt hm₀max hm₀min]; unfold longerList
    by_cases hlt : (all₀.getD m₀ []).length < x.length
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [hfirst all₁ all₀.length (by omega) (fun j hj ↦ by
        rw [hall₁, getD_append_singleton_self]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlen₁ ▸ hj)) with rfl | hjlt
        · rw [getD_append_singleton_self]
        · rw [getD_append_left_of_lt _ hjlt]; exact (hm₀max j hjlt).trans hlt.le) (fun i hi ↦ by
        refine ⟨all₀.length, by omega, ?_⟩
        rw [hall₁, getD_append_left_of_lt _ hi, getD_append_singleton_self]
        exact (hm₀max i hi).trans_lt hlt), hall₁, getD_append_singleton_self]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hfirst all₁ m₀ (by omega) (fun j hj ↦ by
        rw [hall₁, getD_append_left_of_lt _ hm₀lt]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlen₁ ▸ hj)) with rfl | hjlt
        · rw [getD_append_singleton_self]; exact Nat.le_of_not_lt hlt
        · rw [getD_append_left_of_lt _ hjlt]; exact hm₀max j hjlt) (fun i hi ↦ by
        obtain ⟨j, hj, hji⟩ := hm₀min i hi; refine ⟨j, by omega, ?_⟩
        rw [hall₁, getD_append_left_of_lt _ (hi.trans hm₀lt), getD_append_left_of_lt _ hj]
        exact hji),
        hall₁, getD_append_left_of_lt _ hm₀lt]
private def lcsDPStepEntryRaw (strings : List (List ℕ)) (N : ℕ) (rawTab : List Bool) (r : ℕ) :
    List ℕ :=
  let B := lcsRadixBase strings
  let h := strings.length
  let p := decodeRadixTuple B h r
  let validPos : Bool :=
    decide (0 < h) &&
    (List.range h).all fun m ↦
      decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)
  if validPos then
    let c₀ := (strings.getD 0 []).getD (p.getD 0 0 - 1) 0
    let allMatch : Bool :=
      (List.range h).all fun m ↦ (strings.getD m []).getD (p.getD m 0 - 1) 0 == c₀
    let diagIdx := encodeRadixTupleCap N B (p.map (· - 1))
    let diagCand :=
      if allMatch then decodeBinaryNatList (rawExtractBits rawTab diagIdx) ++ [c₀] else []
    let dropCands := (List.range h).map fun m ↦
      decodeBinaryNatList (rawExtractBits rawTab
        (encodeRadixTupleCap N B (p.set m (p.getD m 0 - 1))))
    let best0 := dropCands.foldl longerList diagCand
    if isSubseqBool best0 (strings.getD 0 []) then best0 else []
  else []
private theorem lcsDPStepEntryRaw_encode (strings : List (List ℕ)) (N : ℕ)
    (table : List (List ℕ)) (r : ℕ) :
    lcsDPStepEntryRaw strings N (encodeFramedStringList table) r =
      lcsDPStepEntry strings N table r := by
  simp only [lcsDPStepEntryRaw, lcsDPStepEntry, rawExtractBits_framedStrings,
    decodeBinaryNatList_encodeBinaryNatList]
private theorem length_encodeBinaryNatList_sublist {s t : List ℕ} (h : s <+ t) :
    (encodeBinaryNatList s).length ≤ (encodeBinaryNatList t).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [encodeBinaryNatList_cons, List.length_append, List.length_append]; omega
  | cons_cons a _ ih =>
    rw [encodeBinaryNatList_cons, encodeBinaryNatList_cons, List.length_append, List.length_append,
      List.length_append, List.length_append]; omega
private theorem polyTime_longestCommonSubseqFuel_core :
    ComputableInPolyTime (encodeProdList encodeFramedStringList unaryUnit) encodeBinaryNatList
      (fun p : List (List ℕ) × ℕ ↦ longestCommonSubseqFuel p.1 p.2) := by
  let eIn := encodeProdList encodeFramedStringList unaryUnit
  let eIter := encodeProdList eIn unaryUnit
  let eStep := encodeProdList eIter (id : List Bool → List Bool)
  have hrawGetD : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      encodeBinaryNatList (fun p : List Bool × ℕ ↦ decodeBinaryNatList (rawExtractBits p.1 p.2)) :=
    computableInPolyTime_rawExtractBits.comp computableInPolyTime_decodeBinaryNatList
  have hentryRaw : ComputableInPolyTime eStep encodeBinaryNatList
      (fun x : ((List (List ℕ) × ℕ) × ℕ) × List Bool ↦
        lcsDPStepEntryRaw x.1.1.1 x.1.1.2 x.2 x.1.2) := by
    have hiter0 := computableInPolyTime_fst eIter (id : List Bool → List Bool)
    have htab := computableInPolyTime_snd eIter (id : List Bool → List Bool)
    have hin0 := hiter0.comp (computableInPolyTime_fst eIn unaryUnit)
    have hr := hiter0.comp (computableInPolyTime_snd eIn unaryUnit)
    have hstrs := hin0.comp (computableInPolyTime_fst encodeFramedStringList unaryUnit)
    have hN := hin0.comp (computableInPolyTime_snd encodeFramedStringList unaryUnit)
    have hB := hstrs.comp polyTime_lcsRadixBase_unary
    have hh := hstrs.comp computableInPolyTime_length_framedStringList
    have hN_poly : ∃ P : Polynomial ℕ, ∀ x : ((List (List ℕ) × ℕ) × ℕ) × List Bool,
        x.1.1.2 ≤ P.eval (eStep x).length :=
      ⟨Polynomial.X, fun x ↦ by
        simp only [Polynomial.eval_X, eStep, eIter, eIn, encodeProdList_def, unaryUnit_def,
          List.length_append, List.length_map, List.length_replicate]; omega⟩
    have hp_fn : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
        {fx : α → ((List (List ℕ) × ℕ) × ℕ) × List Bool} {fm : α → ℕ},
        ComputableInPolyTime ea eStep fx → ComputableInPolyTime ea unaryUnit fm →
        ComputableInPolyTime ea unaryUnit (fun a ↦
          (decodeRadixTuple (lcsRadixBase (fx a).1.1.1) (fx a).1.1.1.length (fx a).1.2).getD
            (fm a) 0) := fun {α αΓ} _ {ea fx fm} hfx hfm ↦ by
      have hdig := polyTime_min_unary (hfx.comp hB)
        ((((hfx.comp hB).prodMk (hfx.comp hr)).prodMk hfm).comp polyTime_baseDigit)
      exact (ComputableInPolyTime.ite (polyTime_lt hfm (hfx.comp hh)) hdig
        (computableInPolyTime_const _ unaryUnit 0)).of_eq fun a ↦ by
          dsimp only [Function.comp_apply]
          rw [decodeRadixTuple_eq_map]
          by_cases hlt : fm a < (fx a).1.1.1.length
          · simp [hlt, List.getD_eq_getElem?_getD]
          · simp [hlt, List.getD_eq_getElem?_getD]
    let eM := encodeProdList eStep unaryUnit
    have hxM := computableInPolyTime_fst eStep unaryUnit
    have hmM := computableInPolyTime_snd eStep unaryUnit
    have hpm := hp_fn hxM hmM
    have hsm := ((hxM.comp hstrs).prodMk hmM).comp computableInPolyTime_getD_framedStringList
    have hvalid := (polyTime_lt (computableInPolyTime_const eStep unaryUnit 0) hh).and
      (hh.forall_lt ((polyTime_le (computableInPolyTime_const eM unaryUnit 1) hpm).and
        (polyTime_le hpm (hsm.comp computableInPolyTime_length_binNatList))))
    have hs0 := (hstrs.prodMk (computableInPolyTime_const eStep unaryUnit 0)).comp
      computableInPolyTime_getD_framedStringList
    have hp0 := hp_fn (computableInPolyTime_id eStep) (computableInPolyTime_const eStep unaryUnit 0)
    have hc0 := (hs0.prodMk (polyTime_sub hp0 (computableInPolyTime_const eStep unaryUnit 1))).comp
      computableInPolyTime_getD_binNatList
    have hcm := (hsm.prodMk (polyTime_sub hpm (computableInPolyTime_const eM unaryUnit 1))).comp
      computableInPolyTime_getD_binNatList
    have hallMatch := hh.forall_lt ((hcm.prodMk (hxM.comp hc0)).comp computableInPolyTime_eq_binNat)
    have hdiagIdx : ComputableInPolyTime eStep unaryUnit
        (fun x ↦ encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
          ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2).map (· - 1))) :=
      (polyTime_encodeRadixTupleCap_fn hN hB hh
        (polyTime_sub hpm (computableInPolyTime_const eM unaryUnit 1)) hN_poly).of_eq fun x ↦ by
          dsimp only [Function.comp_apply]
          congr 1; rw [decodeRadixTuple_eq_map, List.map_map]
          refine List.map_congr_left fun m hm ↦ ?_
          simp [List.getD_eq_getElem?_getD, List.mem_range.mp hm]
    have hdiagCand := ComputableInPolyTime.ite hallMatch
      (((htab.prodMk hdiagIdx).comp hrawGetD).prodMk
        (hc0.comp computableInPolyTime_singleton_binNatList) |>.comp
          computableInPolyTime_append_binNatList)
      (computableInPolyTime_const eStep encodeBinaryNatList [])
    have hdropIdx : ComputableInPolyTime eM unaryUnit
        (fun y ↦ encodeRadixTupleCap y.1.1.1.2 (lcsRadixBase y.1.1.1.1)
          ((decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.1.2).set y.2
            ((decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.1.2).getD
              y.2 0 - 1))) := by
      let eMJ := encodeProdList eM unaryUnit
      have hyJ := computableInPolyTime_fst eM unaryUnit
      have hjJ := computableInPolyTime_snd eM unaryUnit
      have hpj := hp_fn (hyJ.comp hxM) hjJ
      have hfd := ComputableInPolyTime.ite (polyTime_eq hjJ (hyJ.comp hmM))
        (polyTime_sub hpj (computableInPolyTime_const eMJ unaryUnit 1)) hpj
      have hN_polyM : ∃ P : Polynomial ℕ, ∀ y : (((List (List ℕ) × ℕ) × ℕ) × List Bool) × ℕ,
          y.1.1.1.2 ≤ P.eval (eM y).length :=
        ⟨Polynomial.X, fun y ↦ by
          simp only [Polynomial.eval_X, eM, eStep, eIter, eIn, encodeProdList_def, unaryUnit_def,
            List.length_append, List.length_map, List.length_replicate]; omega⟩
      refine (polyTime_encodeRadixTupleCap_fn (hxM.comp hN) (hxM.comp hB) (hxM.comp hh) hfd
        hN_polyM).of_eq fun ⟨x, m⟩ ↦ ?_
      dsimp only [Function.comp_apply]; congr 1
      set p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2
      have hplen : p.length = x.1.1.1.length := by simp [p, decodeRadixTuple_eq_map]
      refine List.ext_getElem (by simp [hplen]) fun j hj1 hj2 ↦ ?_
      simp only [List.length_map, List.length_range] at hj1
      rw [List.getElem_map, List.getElem_range]
      by_cases hjm : j = m
      · subst hjm; simp [p]
      · simp only [hjm, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getElem_set_ne (Ne.symm hjm)]
        exact List.getD_eq_getElem _ _ (by omega)
    let candFn (x : ((List (List ℕ) × ℕ) × ℕ) × List Bool) (k : ℕ) : List ℕ :=
      let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2
      if decide (k = 0) then
        if (List.range x.1.1.1.length).all (fun m ↦
            (x.1.1.1.getD m []).getD (p.getD m 0 - 1) 0 ==
            (x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0)
        then decodeBinaryNatList (rawExtractBits x.2
              (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1) (p.map (· - 1)))) ++
            [(x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0]
        else []
      else decodeBinaryNatList (rawExtractBits x.2
        (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
          (p.set (k - 1) (p.getD (k - 1) 0 - 1))))
    have hcand : ComputableInPolyTime eM encodeBinaryNatList (fun y ↦ candFn y.1 y.2) := by
      have hdropSub :=
        (hxM.prodMk (polyTime_sub hmM (computableInPolyTime_const eM unaryUnit 1))).comp hdropIdx
      have hdropVal := ((hxM.comp htab).prodMk hdropSub).comp hrawGetD
      refine (ComputableInPolyTime.ite (polyTime_eq hmM (computableInPolyTime_const eM unaryUnit 0))
        (hxM.comp hdiagCand) hdropVal).of_eq fun ⟨x, k⟩ ↦ ?_
      dsimp only [Function.comp_apply, id_eq, candFn]
      by_cases hk0 : k = 0
      · simp only [hk0, decide_true, ↓reduceIte]
        have hmEq : ((List.range x.1.1.1.length).all fun m ↦ decide
            ((x.1.1.1.getD m []).getD ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length
              x.1.2).getD m 0 - 1) 0 = (x.1.1.1.getD 0 []).getD ((decodeRadixTuple
              (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2).getD 0 0 - 1) 0)) =
          ((List.range x.1.1.1.length).all fun m ↦
            (x.1.1.1.getD m []).getD ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length
              x.1.2).getD m 0 - 1) 0 == (x.1.1.1.getD 0 []).getD ((decodeRadixTuple
              (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2).getD 0 0 - 1) 0) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
        exact congrArg (fun b : Bool ↦ if b = true then
          decodeBinaryNatList (rawExtractBits x.2 (encodeRadixTupleCap x.1.1.2
            (lcsRadixBase x.1.1.1) ((decodeRadixTuple (lcsRadixBase x.1.1.1)
              x.1.1.1.length x.1.2).map (· - 1)))) ++
          [(x.1.1.1.getD 0 []).getD ((decodeRadixTuple (lcsRadixBase x.1.1.1)
            x.1.1.1.length x.1.2).getD 0 0 - 1) 0] else []) hmEq
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hcandLen := hcand.comp computableInPolyTime_length_binNatList
    have hlenAll := polyTime_add hh (computableInPolyTime_const eStep unaryUnit 1)
    let eI := encodeProdList eStep unaryUnit
    have hxI := computableInPolyTime_fst eStep unaryUnit
    have hisMax : ComputableInPolyTime eI encodeBool (fun q ↦
        (List.range (q.1.1.1.1.length + 1)).all fun j ↦
          decide ((candFn q.1 j).length ≤ (candFn q.1 q.2).length)) :=
      (hxI.comp hlenAll).forall_lt (polyTime_le
        ((((computableInPolyTime_fst eI unaryUnit).comp hxI).prodMk
          (computableInPolyTime_snd eI unaryUnit)).comp hcandLen)
        ((computableInPolyTime_fst eI unaryUnit).comp hcandLen))
    have hnoMaxBefore : ComputableInPolyTime eM encodeBool (fun q ↦
        !((List.range (q.2 + 1)).any fun i ↦
          (List.range (q.1.1.1.1.length + 1)).all fun j ↦
            decide ((candFn q.1 j).length ≤ (candFn q.1 i).length))) :=
      ((polyTime_add hmM (computableInPolyTime_const eM unaryUnit 1)).exists_lt
        ((((computableInPolyTime_fst eM unaryUnit).comp hxM).prodMk
          (computableInPolyTime_snd eM unaryUnit)).comp hisMax)).not
    have hkStar := hlenAll.count_lt hnoMaxBefore
    have hbest0 := ((computableInPolyTime_id eStep).prodMk hkStar).comp hcand
    have hbest := ComputableInPolyTime.ite (computableInPolyTime_isSubseqBool hbest0 hs0)
      hbest0 (computableInPolyTime_const eStep encodeBinaryNatList [])
    refine (ComputableInPolyTime.ite hvalid hbest
      (computableInPolyTime_const eStep encodeBinaryNatList [])).of_eq fun x ↦ ?_
    unfold lcsDPStepEntryRaw
    dsimp only [Function.comp_apply, id_eq]
    by_cases hv : (decide (0 < x.1.1.1.length) &&
        (List.range x.1.1.1.length).all fun m ↦
          decide (1 ≤ (decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2).getD m 0) &&
          decide ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.1.2).getD m 0 ≤
            (x.1.1.1.getD m []).length)) = true
    · simp only [hv, ↓reduceIte]
      set diagC := candFn x 0
      set drops := (List.range x.1.1.1.length).map fun m ↦ candFn x (m + 1)
      have hget : ∀ k < x.1.1.1.length + 1, (diagC :: drops).getD k [] = candFn x k := by
        intro k hk; cases k with | zero => rfl | succ k =>
          have hk' : k < x.1.1.1.length := by omega
          simp [drops, List.getD_eq_getElem?_getD, hk']
      have hallLen : (diagC :: drops).length = x.1.1.1.length + 1 := by simp [drops]
      have hbest_eq := foldl_longerList_eq_firstMax diagC drops
      dsimp only at hbest_eq; rw [hallLen] at hbest_eq
      have hidx_eq : ((List.range (x.1.1.1.length + 1)).filter fun k ↦
          !((List.range (k + 1)).any fun i ↦ (List.range (x.1.1.1.length + 1)).all fun j ↦
            decide (((diagC :: drops).getD j []).length ≤
              ((diagC :: drops).getD i []).length))).length =
          ((List.range (x.1.1.1.length + 1)).filter fun k ↦ !((List.range (k + 1)).any fun i ↦
            (List.range (x.1.1.1.length + 1)).all fun j ↦
              decide ((candFn x j).length ≤ (candFn x i).length))).length := by
        congr 1; refine List.filter_congr fun k hk ↦ ?_
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq]
        have hkl := List.mem_range.mp hk
        exact ⟨fun ⟨i, hi, hall⟩ ↦ ⟨i, hi, fun j hj ↦ by
            have := hall j hj; rwa [hget j hj, hget i (by omega)] at this⟩,
          fun ⟨i, hi, hall⟩ ↦ ⟨i, hi, fun j hj ↦ by
            have := hall j hj; rwa [← hget j hj, ← hget i (by omega)] at this⟩⟩
      let pred : ℕ → Bool := fun k ↦
        !((List.range (k + 1)).any fun i ↦ (List.range (x.1.1.1.length + 1)).all fun j ↦
          decide (((diagC :: drops).getD j []).length ≤ ((diagC :: drops).getD i []).length))
      have hklt : ((List.range (x.1.1.1.length + 1)).filter pred).length < x.1.1.1.length + 1 := by
        have hsub : ((List.range (x.1.1.1.length + 1)).filter pred).length ≤
            x.1.1.1.length + 1 := by
          simpa using List.length_filter_le pred (List.range (x.1.1.1.length + 1))
        obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range (x.1.1.1.length + 1))
          (fun i ↦ ((diagC :: drops).getD i []).length)
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        have hfail : x.1.1.1.length ∉ (List.range (x.1.1.1.length + 1)).filter pred := by
          simp only [pred, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
            List.all_eq_true, decide_eq_true_eq, not_and]
          intro _ hall; exact hall k (by have := Finset.mem_range.mp hk_mem; omega) fun j hj ↦
            hk_max j (Finset.mem_range.mpr hj)
        have hne : ((List.range (x.1.1.1.length + 1)).filter pred).length ≠ x.1.1.1.length + 1 :=
          fun heq ↦ by
            have hfl : (List.range (x.1.1.1.length + 1)).filter pred =
                List.range (x.1.1.1.length + 1) :=
              List.Sublist.eq_of_length List.filter_sublist (by rw [List.length_range]; exact heq)
            exact hfail (hfl.symm ▸ List.mem_range.mpr (Nat.lt_succ_self _))
        omega
      have hfold_eq : drops.foldl longerList diagC = candFn x
          ((List.range (x.1.1.1.length + 1)).filter fun k ↦
            !((List.range (k + 1)).any fun i ↦ (List.range (x.1.1.1.length + 1)).all fun j ↦
              decide ((candFn x j).length ≤ (candFn x i).length))).length := by
        rw [hbest_eq, hget _ hklt, hidx_eq]
      exact congrArg (fun b ↦ if isSubseqBool b (x.1.1.1.getD 0 []) = true then b else [])
        hfold_eq.symm
    · rw [ite_eq_right hv, ite_eq_right hv]
  let stepBits : ((List (List ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    q.2 ++ frameDouble (encodeBinaryNatList (lcsDPStepEntryRaw q.1.1.1 q.1.1.2 q.2 q.1.2))
  have hstepBits : ComputableInPolyTime eStep (id : List Bool → List Bool) stepBits :=
    polyTime_list_append (computableInPolyTime_snd eIter (id : List Bool → List Bool))
      ((hentryRaw.comp computableInPolyTime_encodeBinaryNatList_raw).comp
        computableInPolyTime_frameDouble)
  have hinv : ∀ (p : List (List ℕ) × ℕ) (j : ℕ),
      iterUnary stepBits (fun _ ↦ []) p j =
        encodeFramedStringList ((List.range j).foldl (lcsDPStep p.1 p.2) []) := fun p j ↦ by
    induction j with
    | zero => simp [iterUnary_zero, encodeFramedStringList]
    | succ j ih =>
      rw [iterUnary_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepBits]; rw [lcsDPStepEntryRaw_encode]
      simp only [lcsDPStep, encodeFramedStringList, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  have hentry_len : ∀ (p : List (List ℕ) × ℕ) (tab : List (List ℕ)) (r : ℕ),
      (frameDouble (encodeBinaryNatList (lcsDPStepEntry p.1 p.2 tab r))).length ≤
        2 * (eIn p).length + 2 := fun p tab r ↦ by
    have hsub : lcsDPStepEntry p.1 p.2 tab r <+ p.1.getD 0 [] := by
      have hguard : ∀ b s : List ℕ, (if isSubseqBool b s then b else []) <+ s := fun b s ↦ by
        by_cases hb : isSubseqBool b s = true
        · simp only [hb, ↓reduceIte]; exact (isSubseqBool_eq_true_iff b s).1 hb
        · simp [hb]
      unfold lcsDPStepEntry; dsimp only; split
      · exact hguard _ _
      · exact List.nil_sublist _
    have h1 := length_encodeBinaryNatList_sublist hsub
    have h2 : (encodeBinaryNatList (p.1.getD 0 [])).length ≤
        (encodeFramedStringList p.1).length := by
      rcases hp1 : p.1 with _ | ⟨t₀, ts⟩
      · simp
      · simpa using length_le_encodeFramedStringList_of_mem (t := t₀) (ss := t₀ :: ts) (by simp)
    have h3 : (encodeFramedStringList p.1).length ≤ (eIn p).length := by
      simp [eIn, encodeProdList_def]
    rw [length_frameDouble]; omega
  have htableRaw : ComputableInPolyTime eIn (id : List Bool → List Bool)
      (fun p : List (List ℕ) × ℕ ↦ encodeFramedStringList (lcsDPTable p.1 p.2)) := by
    refine ((computableInPolyTime_snd encodeFramedStringList unaryUnit).iterate_unary
      (computableInPolyTime_const eIn (id : List Bool → List Bool) []) hstepBits
      (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X) fun p j hj ↦ ?_).of_eq
      fun p ↦ hinv p p.2
    rw [hinv p j]
    have hlen_j : ∀ k, (encodeFramedStringList ((List.range k).foldl (lcsDPStep p.1 p.2) [])).length
        ≤ k * (2 * (eIn p).length + 2) := fun k ↦ by
      induction k with
      | zero => simp [encodeFramedStringList]
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lcsDPStep,
          encodeFramedStringList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append]
        have hstep_le := hentry_len p ((List.range k).foldl (lcsDPStep p.1 p.2) []) k
        calc _ ≤ k * (2 * (eIn p).length + 2) + (2 * (eIn p).length + 2) :=
              Nat.add_le_add ihk hstep_le
          _ = (k + 1) * (2 * (eIn p).length + 2) := by ring
    have hp2_le : p.2 ≤ (eIn p).length := by simp [eIn, encodeProdList_def, unaryUnit_def]
    have hcalc : (encodeFramedStringList ((List.range j).foldl (lcsDPStep p.1 p.2) [])).length ≤
        (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval
          (encodeProdList encodeFramedStringList unaryUnit p).length :=
      calc _ ≤ j * (2 * (eIn p).length + 2) := hlen_j j
        _ ≤ (eIn p).length * (2 * (eIn p).length + 2) := Nat.mul_le_mul_right _ (hj.trans hp2_le)
        _ = (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval
              (encodeProdList encodeFramedStringList unaryUnit p).length := by
            simp [eIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X]; ring
    exact hcalc
  have htable : ComputableInPolyTime eIn encodeFramedStringList
      (fun p : List (List ℕ) × ℕ ↦ lcsDPTable p.1 p.2) :=
    computableInPolyTime_of_raw htableRaw fun _ ↦ rfl
  have hstrs := computableInPolyTime_fst encodeFramedStringList unaryUnit
  have hN := computableInPolyTime_snd encodeFramedStringList unaryUnit
  have hh := hstrs.comp computableInPolyTime_length_framedStringList
  have hB := hstrs.comp polyTime_lcsRadixBase_unary
  have hemp : ComputableInPolyTime eIn encodeBool (fun p : List (List ℕ) × ℕ ↦ p.1.isEmpty) :=
    (polyTime_eq hh (computableInPolyTime_const eIn unaryUnit 0)).of_eq fun ⟨ss, _⟩ ↦ by
      dsimp only [Function.comp_apply]; cases ss <;> rfl
  have hgoalIdx : ComputableInPolyTime eIn unaryUnit (fun p : List (List ℕ) × ℕ ↦
      encodeRadixTupleCap p.2 (lcsRadixBase p.1) (p.1.map List.length)) := by
    have hN_poly : ∃ P : Polynomial ℕ, ∀ p : List (List ℕ) × ℕ, p.2 ≤ P.eval (eIn p).length :=
      ⟨Polynomial.X, fun p ↦ by simp [Polynomial.eval_X, eIn, encodeProdList_def, unaryUnit_def]⟩
    have hlenM :=
      ((((computableInPolyTime_fst eIn unaryUnit).comp hstrs).prodMk
        (computableInPolyTime_snd eIn unaryUnit)).comp
        computableInPolyTime_getD_framedStringList).comp computableInPolyTime_length_binNatList
    refine (polyTime_encodeRadixTupleCap_fn hN hB hh hlenM hN_poly).of_eq fun p ↦ ?_
    dsimp only [Function.comp_apply]; congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_map, List.length_range] at hi1; simp [hi1]
  have hlookup := (htable.prodMk hgoalIdx).comp computableInPolyTime_getD_framedStringList
  exact ComputableInPolyTime.ite hemp
    (computableInPolyTime_const eIn encodeBinaryNatList []) hlookup
/-- `longestCommonSubseqFuel` is computable in polynomial time given `(strings, unary N)`. -/
theorem computableInPolyTime_longestCommonSubseqFuel :
    ComputableInPolyTime (encPair encStringList encUnary) encNatList
      (fun p : List (List ℕ) × ℕ ↦ longestCommonSubseqFuel p.1 p.2) := by
  let _ : HasCslibEncoding encodeFramedStringList encStringList := hasCslibEncoding_framedStrings
  have hbridge : HasCslibEncoding (encodeProdList encodeFramedStringList unaryUnit)
      (encPair encStringList encUnary) := inferInstance
  exact computableInPolyTime_of_encode_eq
    (hbridge.of_cslib.comp polyTime_longestCommonSubseqFuel_core) fun _ ↦ rfl
private theorem two_pow_length_encodeBinaryNat_le (n : ℕ) :
    2 ^ (encodeBinaryNat n).length ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [encodeBinaryNat_zero]
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hlen := length_encodeBinaryNat_le_of_lt_two_pow n (Nat.log 2 n + 1) hlt
    calc 2 ^ (encodeBinaryNat n).length ≤ 2 ^ (Nat.log 2 n + 1) :=
          Nat.pow_le_pow_right (by decide) hlen
      _ = 2 * 2 ^ Nat.log 2 n := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
      _ ≤ 2 * (n + 1) := by omega
/-- **`LongestCommonSubsequence ∈ XP`** when parameterized by the number of strings
`strings.length`. -/
theorem LongestCommonSubsequence_mem_XP :
    LongestCommonSubsequence ∈ XP encLCSInstance (fun x ↦ x.strings.length) := by
  let searchBits (x : LCSInstance) : ℕ :=
    x.strings.length * (encodeBinaryNat (lcsRadixBase x.strings)).length
  let decidePadded (p : LCSInstance × ℕ) : Bool :=
    p.1.strings.isEmpty ||
      decide (p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length)
  have hf : ComputableInPolyTime (encodeProdList encLCSInstance unaryUnit) encodeBool
      decidePadded := by
    let encP := encodeProdList encLCSInstance unaryUnit
    have hfst := computableInPolyTime_fst encLCSInstance unaryUnit
    have hsnd := computableInPolyTime_snd encLCSInstance unaryUnit
    have hstrsF := (computableInPolyTime_lcs_strings hfst).comp
      hasCslibEncoding_framedStrings.of_cslib
    have htgt : ComputableInPolyTime encP encodeBinaryNat (fun p ↦ p.1.targetLen) :=
      computableInPolyTime_of_encode_eq (computableInPolyTime_lcs_targetLen hfst) fun _ ↦ rfl
    have hemp : ComputableInPolyTime encP encodeBool (fun p ↦ p.1.strings.isEmpty) :=
      (polyTime_eq (hstrsF.comp computableInPolyTime_length_framedStringList)
        (computableInPolyTime_const encP unaryUnit 0)).of_eq fun ⟨⟨ss, _⟩, _⟩ ↦ by
          dsimp only [Function.comp_apply, id_eq]; cases ss <;> rfl
    have hlcs := (hstrsF.prodMk hsnd).comp polyTime_longestCommonSubseqFuel_core
    have hlen_bin := (hlcs.comp computableInPolyTime_length_binNatList).comp
      computableInPolyTime_unary_to_binNat
    exact hemp.or ((htgt.prodMk hlen_bin).comp computableInPolyTime_le_binNat)
  have hν : ComputableInPolyTime encLCSInstance unaryUnit searchBits := by
    have hstrsF := (computableInPolyTime_lcs_strings (computableInPolyTime_id encLCSInstance)).comp
      hasCslibEncoding_framedStrings.of_cslib
    exact polyTime_mul (hstrsF.comp computableInPolyTime_length_framedStringList)
      (((hstrsF.comp polyTime_lcsRadixBase_unary).comp computableInPolyTime_unary_to_binNat).comp
        (computableInPolyTime_encodeBinaryNat_raw.comp (computableInPolyTime_length _)))
  refine mem_XP_of_padded_polyTime (F₀ := fun k ↦ 4 ^ k) (G₀ := id) hf hν (fun x ↦ ?_) (fun x ↦ ?_)
  · set m := (encLCSInstance x).length; set k := x.strings.length
    have hB_le : lcsRadixBase x.strings ≤ m + 1 := by
      have hpair : (encStringList x.strings).length ≤ m := by
        simpa only [m, encLCSInstance_apply, encPair_apply, List.length_append,
          length_frameBits] using (by omega : (encStringList x.strings).length ≤
            2 * (encStringList x.strings).length + 1 + (encNat x.targetLen).length)
      have hmax : (x.strings.map List.length).foldl max 0 ≤ (encStringList x.strings).length :=
        foldl_max_le (Nat.zero_le _) fun len hlen ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hlen; exact length_le_encStringList_of_mem ht
      change (x.strings.map List.length).foldl max 0 + 1 ≤ m + 1; omega
    calc 2 ^ searchBits x = (2 ^ (encodeBinaryNat (lcsRadixBase x.strings)).length) ^ k := by
            dsimp only [searchBits, k]; rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (2 * (lcsRadixBase x.strings + 1)) ^ k :=
          Nat.pow_le_pow_left (two_pow_length_encodeBinaryNat_le _) _
      _ ≤ (4 * (m + 1)) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 4 ^ k * (m + 1) ^ k := Nat.mul_pow 4 (m + 1) k
  · dsimp only [decidePadded, searchBits]
    have hN_ge : lcsRadixBase x.strings ^ x.strings.length ≤
        2 ^ (x.strings.length * (encodeBinaryNat (lcsRadixBase x.strings)).length) := by
      calc lcsRadixBase x.strings ^ x.strings.length
          ≤ (2 ^ (encodeBinaryNat (lcsRadixBase x.strings)).length) ^ x.strings.length :=
            Nat.pow_le_pow_left (lt_two_pow_length_encodeBinaryNat _).le _
        _ = 2 ^ (x.strings.length * (encodeBinaryNat (lcsRadixBase x.strings)).length) := by
            rw [← pow_mul, Nat.mul_comm]
    by_cases hemp : x.strings = []
    · rw [mem_LongestCommonSubsequence_iff]; simp only [hemp, List.isEmpty_nil, Bool.true_or]
      exact ⟨fun _ ↦ trivial,
        fun _ ↦ ⟨List.replicate x.targetLen 0, by simp, fun t ht ↦ by simp at ht⟩⟩
    · have hemp_f : x.strings.isEmpty = false := List.isEmpty_eq_false_iff.2 hemp
      rw [mem_LongestCommonSubsequence_iff]; simp only [hemp_f, Bool.false_or, decide_eq_true_eq]
      exact ⟨fun ⟨s, hslen, hall⟩ ↦ hslen.trans (length_le_longestCommonSubseqFuel hemp hN_ge hall),
        fun hlen ↦ ⟨longestCommonSubseqFuel x.strings _, hlen,
          fun t ht ↦ longestCommonSubseqFuel_sublist hemp hN_ge ht⟩⟩
-- Non-vacuity benchmark: exact DP finds a length-2 common subsequence of `[[0, 1, 2], [1, 0, 2]]`.
example : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length = 2 := by
  have hne : ([[0, 1, 2], [1, 0, 2]] : List (List ℕ)) ≠ [] := by simp
  have hN : lcsRadixBase [[0, 1, 2], [1, 0, 2]] ^
      ([[0, 1, 2], [1, 0, 2]] : List (List ℕ)).length ≤ 25 := by decide
  have hge : 2 ≤ (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length :=
    length_le_longestCommonSubseqFuel hne hN (s := [0, 2]) fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl
      · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.refl [2]))
      · exact List.Sublist.cons 1 (List.Sublist.refl [0, 2])
  have hsub0 := longestCommonSubseqFuel_sublist hne hN (t := [0, 1, 2]) (by simp)
  have hsub1 := longestCommonSubseqFuel_sublist hne hN (t := [1, 0, 2]) (by simp)
  have hle3 : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length ≤ 3 := hsub0.length_le
  have hne3 : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length ≠ 3 := fun h3 ↦ by
    rw [hsub0.eq_of_length h3] at hsub1
    have h' : ([0, 1, 2] : List ℕ) = [1, 0, 2] := hsub1.eq_of_length rfl; simp at h'
  omega
end Complexity
end PaperLib
