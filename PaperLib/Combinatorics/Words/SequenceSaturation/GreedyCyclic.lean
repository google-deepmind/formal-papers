module

public import PaperLib.Combinatorics.Words.SequenceSaturation.Basic

/-!
# Greedy Cyclic Words and Exact $r$-Letter Sequence Saturation

Construction and properties of cyclic $r$-sparse words `cyclicWordNat` and `cyclicWord`, the
greedy cyclic saturation length `greedyCyclicLength` and greedy cyclic word `greedyCyclicWord`,
exact saturation $\mathrm{Sat}(\rho(u), u) = |s_r(u)|$ over $\rho(u)$ letters, initial
double-letter reduction $|s_r(u)| = r + |s_r(u')|$, boundary-insertion containment, and the
expanded $(r + 1)$-letter cyclic block construction `greedyCyclicExpandedWord` for patterns
beginning and ending with repeated letters.

## Main declarations

* `Combinatorics.SequenceSaturation.cyclicWordNat`, `Combinatorics.SequenceSaturation.cyclicWord`:
  periodic $r$-sparse words of length $L$ over `ℕ` and `Fin r`, with `IsRSparse`, slice,
  reversal, characterization of all $r$-sparse words over `Fin r`, and containment of any pattern
  in length $r |u|$.
* `Combinatorics.SequenceSaturation.greedyCyclicLength`,
  `Combinatorics.SequenceSaturation.greedyCyclicWord`: greedy $r$-cyclic avoidance threshold and
  saturated witness word, invariance under sequence isomorphism and reversal, and
  `seqSat_distinctLetterCount_eq` ($\mathrm{Sat}(\rho(u), u) = |s_r(u)|$).
* `Combinatorics.SequenceSaturation.distinctLetterCount_tail_of_eq`,
  `Combinatorics.SequenceSaturation.greedyCyclicLength_eq_add_tail`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_cons_greedyCyclicWord`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_greedyCyclicWord_concat`:
  initial double-letter drop identity and boundary-insertion copy lemmas.
* `Combinatorics.SequenceSaturation.greedyCyclicExpandedWord`,
  `Combinatorics.SequenceSaturation.isSeqSaturated_greedyCyclicExpandedWord`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_cons_greedyCyclicExpandedWord`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_greedyCyclicExpandedWord_concat`: expanded
  $(r + 1)$-letter cyclic saturation block and endpoint-insertion containment under $r \ge 3$.

## References

* Shihan Kanungo, *Upper Bounds for Sequence Saturation*, arXiv:2512.17683 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.SequenceSaturation

open scoped List

/-! ### 1. Cyclic `r`-Sparse Words over `ℕ` and `Fin r` -/

/-- Periodic `r`-sparse word of length `L` over `ℕ`, with `i`-th entry `i % r`. -/
def cyclicWordNat (r L : ℕ) : List ℕ :=
  (List.range L).map (· % r)

/-- Definitional unfolding of `cyclicWordNat`. -/
theorem cyclicWordNat_def (r L : ℕ) :
    cyclicWordNat r L = (List.range L).map (· % r) := by rfl

@[simp, grind =]
theorem length_cyclicWordNat (r L : ℕ) : (cyclicWordNat r L).length = L := by
  simp [cyclicWordNat]

@[simp, grind =]
theorem getElem_cyclicWordNat (r L i : ℕ) (hi : i < (cyclicWordNat r L).length) :
    (cyclicWordNat r L)[i] = i % r := by
  simp [cyclicWordNat]

@[simp, grind =]
theorem cyclicWordNat_nil (r : ℕ) : cyclicWordNat r 0 = [] := by
  simp [cyclicWordNat]

theorem cyclicWordNat_succ (r L : ℕ) :
    cyclicWordNat r (L + 1) = cyclicWordNat r L ++ [L % r] := by
  simp [cyclicWordNat, List.range_succ]

theorem cyclicWordNat_take (r L k : ℕ) :
    (cyclicWordNat r L).take k = cyclicWordNat r (min k L) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_take, getElem_cyclicWordNat]

private lemma add_mod_eq_ite {r a b : ℕ} (ha : a < r) (hb : b < r) :
    (a + b) % r = if a + b < r then a + b else a + b - r := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_eq_add_mod_iff (r k i j : ℕ) (hr : 0 < r) :
    (k + i) % r = (k + j) % r ↔ i % r = j % r := by
  rw [Nat.add_mod k i r, Nat.add_mod k j r,
    add_mod_eq_ite (Nat.mod_lt k hr) (Nat.mod_lt i hr),
    add_mod_eq_ite (Nat.mod_lt k hr) (Nat.mod_lt j hr)]
  have hk := Nat.mod_lt k hr
  have hi := Nat.mod_lt i hr
  have hj := Nat.mod_lt j hr
  split_ifs <;> omega

/-- `cyclicWordNat r L` is `r`-sparse for every `r` and `L`. -/
theorem isRSparse_cyclicWordNat (r L : ℕ) : IsRSparse r (cyclicWordNat r L) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact isRSparse_zero _
  · rw [isRSparse_iff_forall_lt]
    intro i j hij hdiff heq
    simp only [Fin.getElem_fin, getElem_cyclicWordNat] at heq
    have hj_eq : j.val = i.val + (j.val - i.val) := by have : i.val < j.val := hij; omega
    have h0 : (i.val + (j.val - i.val)) % r = (i.val + 0) % r := by
      rw [← hj_eq, Nat.add_zero]; exact heq.symm
    have hmod := (add_mod_eq_add_mod_iff r i.val (j.val - i.val) 0 hr).mp h0
    have hlt : j.val - i.val < r := hdiff
    rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hmod
    have : i.val < j.val := hij
    omega

/-- Periodic `r`-sparse word of length `L` over `Fin r`, with `i`-th entry `i % r`. -/
def cyclicWord (r : ℕ) [NeZero r] (L : ℕ) : List (Fin r) :=
  List.ofFn fun i : Fin L ↦ ⟨i.val % r, Nat.mod_lt i.val (NeZero.pos r)⟩

/-- Definitional unfolding of `cyclicWord`. -/
theorem cyclicWord_def (r : ℕ) [NeZero r] (L : ℕ) :
    cyclicWord r L = List.ofFn fun i : Fin L ↦ ⟨i.val % r, Nat.mod_lt i.val (NeZero.pos r)⟩ := by
  rfl

@[simp, grind =]
theorem length_cyclicWord (r : ℕ) [NeZero r] (L : ℕ) : (cyclicWord r L).length = L := by
  simp [cyclicWord]

@[simp, grind =]
theorem getElem_cyclicWord (r : ℕ) [NeZero r] (L i : ℕ) (hi : i < (cyclicWord r L).length) :
    (cyclicWord r L)[i] = ⟨i % r, Nat.mod_lt i (NeZero.pos r)⟩ := by
  simp [cyclicWord]

@[simp, grind =]
theorem cyclicWord_nil (r : ℕ) [NeZero r] : cyclicWord r 0 = [] := by
  simp [cyclicWord]

theorem cyclicWord_succ (r : ℕ) [NeZero r] (L : ℕ) :
    cyclicWord r (L + 1) = cyclicWord r L ++ [⟨L % r, Nat.mod_lt L (NeZero.pos r)⟩] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_cyclicWord] at hi₁
  rw [getElem_cyclicWord]
  by_cases hiL : i < L
  · rw [List.getElem_append_left (by simp [hiL]), getElem_cyclicWord]
  · have hieq : i = L := by omega
    subst hieq
    rw [List.getElem_append_right (by simp)]
    simp

theorem cyclicWord_take (r : ℕ) [NeZero r] (L k : ℕ) :
    (cyclicWord r L).take k = cyclicWord r (min k L) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_take, getElem_cyclicWord]

theorem map_val_cyclicWord (r : ℕ) [NeZero r] (L : ℕ) :
    (cyclicWord r L).map Fin.val = cyclicWordNat r L := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

theorem isSeqIso_cyclicWord_cyclicWordNat (r : ℕ) [NeZero r] (L : ℕ) :
    IsSeqIso (cyclicWord r L) (cyclicWordNat r L) := by
  rw [← map_val_cyclicWord r L]
  exact isSeqIso_map_of_injective Fin.val_injective (cyclicWord r L)

/-- `cyclicWord r L` is `r`-sparse for every `r` and `L`. -/
theorem isRSparse_cyclicWord (r : ℕ) [NeZero r] (L : ℕ) : IsRSparse r (cyclicWord r L) :=
  (isRSparse_cyclicWordNat r L).of_isSeqIso (isSeqIso_cyclicWord_cyclicWordNat r L).symm

/-- Dropping `k` entries from `cyclicWord r L` yields a word sequence-isomorphic to
`cyclicWord r (L - k)`. -/
theorem isSeqIso_cyclicWord_drop (r : ℕ) [NeZero r] (L k : ℕ) :
    IsSeqIso ((cyclicWord r L).drop k) (cyclicWord r (L - k)) := by
  refine ⟨by simp, fun i j ↦ ?_⟩
  have hi : k + i.val < L := by have := i.isLt; simp at this; omega
  have hj : k + j.val < L := by have := j.isLt; simp at this; omega
  simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_drop, getElem_cyclicWord, Fin.ext_iff]
  exact add_mod_eq_add_mod_iff r k i.val j.val (NeZero.pos r)

private lemma mod_sub_add_eq_ite {r a b : ℕ} (ha : a < r) (hb : b < r) :
    (r - a + b) % r = if a ≤ b then b - a else r - a + b := by
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · exact Nat.mod_eq_of_lt (by omega)

private def cyclicRevFun (r L : ℕ) [NeZero r] (z : Fin r) : Fin r :=
  ⟨(r - z.val + (L - 1) % r) % r, Nat.mod_lt _ (NeZero.pos r)⟩

private lemma cyclicRevFun_involutive (r L : ℕ) [NeZero r] :
    Function.Involutive (cyclicRevFun r L) := fun z ↦ by
  apply Fin.ext
  change (r - (r - z.val + (L - 1) % r) % r + (L - 1) % r) % r = z.val
  have hz : z.val < r := z.isLt
  have hM : (L - 1) % r < r := Nat.mod_lt _ (NeZero.pos r)
  have hlt1 : (r - z.val + (L - 1) % r) % r < r := Nat.mod_lt _ (NeZero.pos r)
  rw [mod_sub_add_eq_ite hlt1 hM, mod_sub_add_eq_ite hz hM]
  split_ifs <;> omega

private def cyclicRevEquiv (r L : ℕ) [NeZero r] : Fin r ≃ Fin r where
  toFun := cyclicRevFun r L
  invFun := cyclicRevFun r L
  left_inv := cyclicRevFun_involutive r L
  right_inv := cyclicRevFun_involutive r L

private lemma reverse_cyclicWord_eq_map (r : ℕ) [NeZero r] (L : ℕ) :
    (cyclicWord r L).reverse = (cyclicWord r L).map (cyclicRevEquiv r L) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < L := by simpa using hi₁
  have hi_rev : L - 1 - i < L := by omega
  rw [List.getElem_reverse, List.getElem_map, getElem_cyclicWord, getElem_cyclicWord]
  apply Fin.ext
  dsimp only [cyclicRevEquiv, cyclicRevFun]
  rw [length_cyclicWord]
  change (L - 1 - i) % r = (r - i % r + (L - 1) % r) % r
  have hr : 0 < r := NeZero.pos r
  have hM : (L - 1) % r < r := Nat.mod_lt _ hr
  have ha : i % r < r := Nat.mod_lt _ hr
  have hb : (L - 1 - i) % r < r := Nat.mod_lt _ hr
  have hsum : (i % r + (L - 1 - i) % r) % r = (L - 1) % r := by
    rw [← Nat.add_mod, show i + (L - 1 - i) = L - 1 by omega]
  rw [add_mod_eq_ite ha hb] at hsum
  rw [mod_sub_add_eq_ite ha hM]
  split_ifs at hsum ⊢ <;> omega

/-- Reversing `cyclicWord r L` yields a word sequence-isomorphic to `cyclicWord r L`. -/
theorem isSeqIso_cyclicWord_reverse (r : ℕ) [NeZero r] (L : ℕ) :
    IsSeqIso (cyclicWord r L).reverse (cyclicWord r L) := by
  rw [reverse_cyclicWord_eq_map r L]
  exact (isSeqIso_map_of_injective (cyclicRevEquiv r L).injective (cyclicWord r L)).symm

private lemma getElem_eq_getElem_mod_of_isRSparse {r : ℕ} [NeZero r] {s : List (Fin r)}
    (hs : IsRSparse r s) : ∀ i : ℕ, ∀ hi : i < s.length, ∀ hir : i % r < s.length,
      s[i]'hi = s[i % r]'hir := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hir
    have hr : 0 < r := NeZero.pos r
    by_cases hir_lt : i < r
    · simp [Nat.mod_eq_of_lt hir_lt]
    · have hge : r ≤ i := Nat.le_of_not_lt hir_lt
      let k := i - r
      have hki : k + r = i := Nat.sub_add_cancel hge
      have hkr_le : k + r ≤ s.length := hki ▸ Nat.le_of_lt hi
      let W := (s.drop k).take r
      have hW_len : W.length = r := by
        simp only [W, List.length_take, List.length_drop]; omega
      have hW_nd : W.Nodup := hs k
      have hW_card : W.toFinset.card = Fintype.card (Fin r) := by
        rw [List.toFinset_card_of_nodup hW_nd, hW_len, Fintype.card_fin]
      have hW_univ : W.toFinset = Finset.univ := Finset.eq_univ_of_card _ hW_card
      have hmem : s[i] ∈ W := by
        rw [← List.mem_toFinset, hW_univ]
        exact Finset.mem_univ _
      obtain ⟨t, ht, hWt⟩ := List.mem_iff_getElem.mp hmem
      have htr : t < r := hW_len ▸ ht
      have hkt_lt : k + t < s.length := by omega
      have hst : s[k + t] = s[i] := by
        simpa [W, List.getElem_take, List.getElem_drop] using hWt
      have ht0 : t = 0 := by
        by_contra ht_ne
        have ht_pos : 0 < t := Nat.pos_of_ne_zero ht_ne
        have hlt_idx : (⟨k + t, hkt_lt⟩ : Fin s.length) < ⟨i, hi⟩ := by
          change k + t < i; omega
        have hdiff : i - (k + t) < r := by omega
        exact (isRSparse_iff_forall_lt.mp hs) ⟨k + t, hkt_lt⟩ ⟨i, hi⟩ hlt_idx hdiff hst
      subst ht0
      simp only [Nat.add_zero] at hst
      have hk_lt : k < i := by omega
      have hk_len : k < s.length := by omega
      have hmod_eq : k % r = i % r := by rw [← hki, Nat.add_mod_right]
      have hkm_len : k % r < s.length := hmod_eq ▸ hir
      have hk_eq := ih k hk_lt hk_len hkm_len
      calc s[i] = s[k] := hst.symm
        _ = s[k % r]'hkm_len := hk_eq
        _ = s[i % r]'hir := by congr 1

/-- Every `r`-sparse word `s` over `Fin r` (`0 < r`) is sequence-isomorphic to
`cyclicWord r s.length`. -/
theorem isSeqIso_cyclicWord_of_isRSparse (r : ℕ) [NeZero r] {s : List (Fin r)}
    (hs : IsRSparse r s) : IsSeqIso s (cyclicWord r s.length) := by
  refine ⟨by simp, fun i j ↦ ?_⟩
  simp only [Fin.getElem_fin, Fin.val_cast, getElem_cyclicWord]
  have hr : 0 < r := NeZero.pos r
  have hir_lt : i.val % r < s.length := by
    rcases lt_or_ge i.val r with h | h
    · rw [Nat.mod_eq_of_lt h]; exact i.isLt
    · exact lt_of_lt_of_le (Nat.mod_lt i.val hr) (le_trans h (Nat.le_of_lt i.isLt))
  have hjr_lt : j.val % r < s.length := by
    rcases lt_or_ge j.val r with h | h
    · rw [Nat.mod_eq_of_lt h]; exact j.isLt
    · exact lt_of_lt_of_le (Nat.mod_lt j.val hr) (le_trans h (Nat.le_of_lt j.isLt))
  have hi_mod := getElem_eq_getElem_mod_of_isRSparse hs i.val i.isLt hir_lt
  have hj_mod := getElem_eq_getElem_mod_of_isRSparse hs j.val j.isLt hjr_lt
  constructor
  · intro heq
    by_contra hne
    have hne' : i.val % r ≠ j.val % r := fun h ↦ hne (Fin.ext h)
    have hs_mod : s[i.val % r]'hir_lt = s[j.val % r]'hjr_lt := hi_mod.symm.trans (heq.trans hj_mod)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hdiff : j.val % r - i.val % r < r := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hr)
      exact (isRSparse_iff_forall_lt.mp hs) ⟨i.val % r, hir_lt⟩ ⟨j.val % r, hjr_lt⟩ hlt hdiff hs_mod
    · have hdiff : i.val % r - j.val % r < r := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hr)
      exact (isRSparse_iff_forall_lt.mp hs) ⟨j.val % r, hjr_lt⟩ ⟨i.val % r, hir_lt⟩
        hlt hdiff hs_mod.symm
  · intro heq
    have hval : i.val % r = j.val % r := congrArg Fin.val heq
    have hs_mod : s[i.val % r]'hir_lt = s[j.val % r]'hjr_lt := by congr 1
    exact hi_mod.trans (hs_mod.trans hj_mod.symm)

/-- Every word `v : List (Fin r)` (`0 < r`) is a sublist of `cyclicWord r (r * v.length)`. -/
theorem sublist_cyclicWord_mul_length (r : ℕ) [NeZero r] (v : List (Fin r)) :
    v <+ cyclicWord r (r * v.length) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin v.length → Fin (cyclicWord r (r * v.length)).length := fun i ↦
    ⟨r * i.val + (v[i]).val, by
      rw [length_cyclicWord]
      have hi : i.val + 1 ≤ v.length := i.isLt
      have hv : (v[i]).val < r := (v[i]).isLt
      calc r * i.val + (v[i]).val < r * i.val + r := Nat.add_lt_add_left hv _
        _ = r * (i.val + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ r * v.length := Nat.mul_le_mul_left r hi⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    change r * i.val + (v[i]).val < r * j.val + (v[j]).val
    have hij' : i.val + 1 ≤ j.val := hij
    have hv : (v[i]).val < r := (v[i]).isLt
    calc r * i.val + (v[i]).val < r * i.val + r := Nat.add_lt_add_left hv _
      _ = r * (i.val + 1) := by rw [Nat.mul_add, mul_one]
      _ ≤ r * j.val := Nat.mul_le_mul_left r hij'
      _ ≤ r * j.val + (v[j]).val := Nat.le_add_right _ _
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i ↦ ?_⟩
  simp only [List.get_eq_getElem, OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin,
    getElem_cyclicWord, f]
  apply Fin.ext
  dsimp only
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (v[i.val]).isLt]

/-- The cyclic word of length `distinctLetterCount u * u.length` over
`Fin (distinctLetterCount u)` contains a copy of `u`. -/
theorem containsSeqCopy_cyclicWord_mul_length {β : Type*} (u : List β)
    [NeZero (distinctLetterCount u)] :
    ContainsSeqCopy
      (cyclicWord (distinctLetterCount u) (distinctLetterCount u * u.length)) u := by
  classical
  let r := distinctLetterCount u
  let D := u.toFinset
  have hD_card : D.card = r := (distinctLetterCount_eq_toFinset_card u).symm
  let e : ↥D ≃ Fin r := D.equivFin.trans (Fin.castOrderIso hD_card).toEquiv
  let f : β → Fin r := fun x ↦ if hx : x ∈ D then e ⟨x, hx⟩ else ⟨0, NeZero.pos r⟩
  have hf : Set.InjOn f {x | x ∈ u} := fun x hx y hy hxy ↦ by
    have hxD : x ∈ D := List.mem_toFinset.mpr hx
    have hyD : y ∈ D := List.mem_toFinset.mpr hy
    simp only [f, hxD, hyD, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective hxy)
  have hsub : u.map f <+ cyclicWord r (r * u.length) := by
    simpa only [List.length_map] using sublist_cyclicWord_mul_length r (u.map f)
  exact ⟨u.map f, hsub, isSeqIso_of_injOn hf⟩

/-- The `ℕ`-valued cyclic word of length `distinctLetterCount u * u.length` contains a copy of any
nonempty pattern `u`. -/
theorem containsSeqCopy_cyclicWordNat_mul_length {β : Type*} {u : List β} (hu : u ≠ []) :
    ContainsSeqCopy
      (cyclicWordNat (distinctLetterCount u) (distinctLetterCount u * u.length)) u := by
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  exact (ContainsSeqCopy.congr_left
    (isSeqIso_cyclicWord_cyclicWordNat _ _)).mp (containsSeqCopy_cyclicWord_mul_length u)

/-! ### 2. Greedy Cyclic Length, Greedy Cyclic Word, and `Sat(r, u)` -/

/-- The maximum length `L` such that the periodic `ρ(u)`-sparse cyclic word of length `L` avoids
`u` (with value `0` for `u = []`). -/
noncomputable def greedyCyclicLength {β : Type*} (u : List β) : ℕ :=
  sInf {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u} - 1

/-- Definitional unfolding of `greedyCyclicLength`. -/
theorem greedyCyclicLength_def {β : Type*} (u : List β) :
    greedyCyclicLength u =
      sInf {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u} - 1 := by rfl

@[simp, grind =]
theorem greedyCyclicLength_nil {β : Type*} : greedyCyclicLength ([] : List β) = 0 := by
  have h0 : (0 : ℕ) ∈
      {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount ([] : List β)) L)
        ([] : List β)} := by
    simp
  rw [greedyCyclicLength_def, Nat.sInf_eq_zero.mpr (Or.inl h0)]

private lemma sInf_cyclicWordNat_pos {β : Type*} {u : List β} (hu : u ≠ []) :
    0 < sInf {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u} := by
  let S := {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u}
  have hne : S.Nonempty :=
    ⟨distinctLetterCount u * u.length, containsSeqCopy_cyclicWordNat_mul_length hu⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, Set.mem_ofPred_eq, cyclicWordNat_nil, containsSeqCopy_nil_left_iff] at hmem
  exact hu hmem

/-- The `ℕ`-valued cyclic word of length `greedyCyclicLength u + 1` contains a copy of `u`. -/
theorem containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one {β : Type*} {u : List β}
    (hu : u ≠ []) :
    ContainsSeqCopy
      (cyclicWordNat (distinctLetterCount u) (greedyCyclicLength u + 1)) u := by
  let S := {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u}
  have hne : S.Nonempty :=
    ⟨distinctLetterCount u * u.length, containsSeqCopy_cyclicWordNat_mul_length hu⟩
  have hpos := sInf_cyclicWordNat_pos hu
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have heq : greedyCyclicLength u + 1 = sInf S := by
    rw [greedyCyclicLength_def]
    dsimp only [S]
    omega
  rwa [heq]

theorem avoidsSeq_cyclicWordNat_iff {β : Type*} {u : List β} (hu : u ≠ []) (L : ℕ) :
    AvoidsSeq (cyclicWordNat (distinctLetterCount u) L) u ↔ L ≤ greedyCyclicLength u := by
  let S := {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u}
  have hpos := sInf_cyclicWordNat_pos hu
  have heq : greedyCyclicLength u + 1 = sInf S := by
    rw [greedyCyclicLength_def]; dsimp only [S]; omega
  rw [avoidsSeq_iff_not_containsSeqCopy]
  constructor
  · intro hav
    by_contra hgt
    have hge : sInf S ≤ L := by omega
    have hcont := containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one hu
    rw [heq] at hcont
    have hsub : cyclicWordNat (distinctLetterCount u) (sInf S) <+
        cyclicWordNat (distinctLetterCount u) L := by
      rw [← Nat.min_eq_left hge, ← cyclicWordNat_take]
      exact List.take_sublist _ _
    exact hav (hcont.mono_sublist hsub)
  · intro hle hcont
    have hsle : sInf S ≤ L := Nat.sInf_le hcont
    omega

/-- The `Fin (distinctLetterCount u)` cyclic word of length `greedyCyclicLength u + 1` contains
a copy of `u`. -/
theorem containsSeqCopy_cyclicWord_greedyCyclicLength_add_one {β : Type*} (u : List β)
    [NeZero (distinctLetterCount u)] :
    ContainsSeqCopy
      (cyclicWord (distinctLetterCount u) (greedyCyclicLength u + 1)) u := by
  have hu : u ≠ [] := distinctLetterCount_pos_iff.mp (NeZero.pos _)
  exact (ContainsSeqCopy.congr_left
    (isSeqIso_cyclicWord_cyclicWordNat _ _)).mpr
    (containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one hu)

theorem avoidsSeq_cyclicWord_iff {β : Type*} (u : List β)
    [NeZero (distinctLetterCount u)] (L : ℕ) :
    AvoidsSeq (cyclicWord (distinctLetterCount u) L) u ↔ L ≤ greedyCyclicLength u := by
  have hu : u ≠ [] := distinctLetterCount_pos_iff.mp (NeZero.pos _)
  rw [AvoidsSeq.congr_left (isSeqIso_cyclicWord_cyclicWordNat _ _)]
  exact avoidsSeq_cyclicWordNat_iff hu L

/-- The greedy `ρ(u)`-cyclic `u`-saturated word over `Fin (distinctLetterCount u)`. -/
noncomputable def greedyCyclicWord {β : Type*} (u : List β) :
    List (Fin (distinctLetterCount u)) :=
  if h : 0 < distinctLetterCount u then
    @cyclicWord (distinctLetterCount u) ⟨Nat.ne_of_gt h⟩ (greedyCyclicLength u)
  else []

/-- Definitional unfolding of `greedyCyclicWord`. -/
theorem greedyCyclicWord_def {β : Type*} (u : List β) :
    greedyCyclicWord u =
      if h : 0 < distinctLetterCount u then
        @cyclicWord (distinctLetterCount u) ⟨Nat.ne_of_gt h⟩ (greedyCyclicLength u)
      else [] := by rfl

@[simp, grind =]
theorem greedyCyclicWord_nil {β : Type*} : greedyCyclicWord ([] : List β) = [] := by
  simp [greedyCyclicWord]

theorem greedyCyclicWord_eq_cyclicWord {β : Type*} (u : List β)
    [NeZero (distinctLetterCount u)] :
    greedyCyclicWord u = cyclicWord (distinctLetterCount u) (greedyCyclicLength u) := by
  have hpos : 0 < distinctLetterCount u := NeZero.pos _
  rw [greedyCyclicWord_def]
  split_ifs
  rfl

@[simp, grind =]
theorem length_greedyCyclicWord {β : Type*} (u : List β) :
    (greedyCyclicWord u).length = greedyCyclicLength u := by
  by_cases hu : u = []
  · subst hu; simp
  · have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
    have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
    rw [greedyCyclicWord_eq_cyclicWord u, length_cyclicWord]

/-- Invariance of `greedyCyclicLength` under sequence isomorphism. -/
theorem greedyCyclicLength_congr {β γ : Type*} {u₁ : List β} {u₂ : List γ}
    (h : IsSeqIso u₁ u₂) : greedyCyclicLength u₁ = greedyCyclicLength u₂ := by
  simp only [greedyCyclicLength_def, h.distinctLetterCount_eq, ContainsSeqCopy.congr_right h]

/-- Invariance of `greedyCyclicLength` under word reversal. -/
theorem greedyCyclicLength_reverse {β : Type*} (u : List β) :
    greedyCyclicLength u.reverse = greedyCyclicLength u := by
  by_cases hu : u = []
  · subst hu; simp
  · have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
    have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
    have hset : {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u.reverse) L)
        u.reverse} =
        {L : ℕ | ContainsSeqCopy (cyclicWordNat (distinctLetterCount u) L) u} := by
      ext L
      simp only [Set.mem_ofPred_eq, distinctLetterCount_reverse]
      rw [← ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat _ _),
        ← ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_reverse _ _),
        containsSeqCopy_reverse_iff,
        ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat _ _)]
    simp only [greedyCyclicLength_def, hset]

/-- Lower bound `distinctLetterCount u - 1 ≤ greedyCyclicLength u`. -/
theorem distinctLetterCount_sub_one_le_greedyCyclicLength {β : Type*} (u : List β) :
    distinctLetterCount u - 1 ≤ greedyCyclicLength u := by
  by_cases hu : u = []
  · subst hu; simp
  · have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
    have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
    have hcont := containsSeqCopy_cyclicWord_greedyCyclicLength_add_one u
    have hle := distinctLetterCount_le_of_containsSeqCopy hcont
    have hlen :
        distinctLetterCount (cyclicWord (distinctLetterCount u) (greedyCyclicLength u + 1)) ≤
          greedyCyclicLength u + 1 :=
      (distinctLetterCount_le_length _).trans (by rw [length_cyclicWord])
    omega

/-- Lower bound `u.length ≤ greedyCyclicLength u + 1`. -/
theorem length_le_greedyCyclicLength_add_one {β : Type*} (u : List β) :
    u.length ≤ greedyCyclicLength u + 1 := by
  by_cases hu : u = []
  · subst hu; simp
  · have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
    have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
    have hcont := containsSeqCopy_cyclicWord_greedyCyclicLength_add_one u
    have hle := length_le_of_containsSeqCopy hcont
    rwa [length_cyclicWord] at hle

/-- Every nonempty `u` is saturated by `greedyCyclicWord u` over `Fin (distinctLetterCount u)`. -/
theorem isSeqSaturated_greedyCyclicWord {β : Type*} {u : List β} (hu : u ≠ []) :
    IsSeqSaturated Set.univ u (greedyCyclicWord u) := by
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  rw [greedyCyclicWord_eq_cyclicWord u]
  refine ⟨⟨isRSparse_cyclicWord _ _, fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩,
    (avoidsSeq_cyclicWord_iff u _).mpr le_rfl⟩
  by_cases hsp : IsRSparse (distinctLetterCount u)
      (insertAt (cyclicWord (distinctLetterCount u) (greedyCyclicLength u)) i a)
  · right
    have hiso := isSeqIso_cyclicWord_of_isRSparse (distinctLetterCount u) hsp
    rw [length_insertAt, length_cyclicWord] at hiso
    exact (ContainsSeqCopy.congr_left hiso).mpr
      (containsSeqCopy_cyclicWord_greedyCyclicLength_add_one u)
  · exact Or.inl hsp

/-- Every `r`-sparse word over `Fin r` (`0 < r`) can be extended by appending a letter while
remaining `r`-sparse. -/
theorem exists_isRSparse_append_singleton (r : ℕ) [NeZero r] {s : List (Fin r)}
    (hs : IsRSparse r s) : ∃ a : Fin r, IsRSparse r (s ++ [a]) := by
  let W := s.reverse.take (r - 1)
  have hcard : W.toFinset.card < Fintype.card (Fin r) := by
    have hr := NeZero.pos r
    have h1 : W.toFinset.card ≤ W.length := List.toFinset_card_le W
    have h2 : W.length ≤ r - 1 := by simp [W]
    rw [Fintype.card_fin]
    omega
  have hne : W.toFinset ≠ Finset.univ := fun h ↦ by rw [h, Finset.card_univ] at hcard; omega
  obtain ⟨a, ha⟩ : ∃ a : Fin r, a ∉ W.toFinset := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have haW : a ∉ W := by simpa using ha
  refine ⟨a, ?_⟩
  rw [isRSparse_iff_forall_lt]
  intro i j hij hdiff heq
  rw [Fin.getElem_fin, Fin.getElem_fin] at heq
  have hlen : (s ++ [a]).length = s.length + 1 := by simp
  by_cases hj : j.val < s.length
  · have hi : i.val < s.length := lt_trans hij hj
    rw [List.getElem_append_left hi, List.getElem_append_left hj] at heq
    exact (isRSparse_iff_forall_lt.mp hs) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hdiff heq
  · have hj_lt : j.val < s.length + 1 := Nat.lt_of_lt_of_eq j.isLt hlen
    have hj_eq : j.val = s.length := by omega
    have hi : i.val < s.length := by have : i.val < j.val := hij; omega
    have heq' : s[i.val] = a := by
      have h1 : (s ++ [a])[i.val] = s[i.val] := List.getElem_append_left hi
      have h2 : (s ++ [a])[j.val] = a := by
        rw [List.getElem_append_right (by omega : s.length ≤ j.val)]
        simp [hj_eq]
      exact h1.symm.trans (heq.trans h2)
    have hmemW : s[i.val] ∈ W := by
      have hidx : s.length - 1 - i.val < W.length := by
        have hdiff' : j.val - i.val < r := hdiff
        simp only [W, List.length_take, List.length_reverse]
        omega
      have hget : W[s.length - 1 - i.val]'hidx = s[i.val] := by
        simp only [W, List.getElem_take, List.getElem_reverse]
        congr 1; omega
      rw [← hget]
      exact List.getElem_mem hidx
    exact haW (heq' ▸ hmemW)

/-- Exact saturation over `distinctLetterCount u` letters: `seqSat (distinctLetterCount u) u`
equals `greedyCyclicLength u`. -/
theorem seqSat_distinctLetterCount_eq {β : Type*} (u : List β) :
    seqSat (distinctLetterCount u) u = greedyCyclicLength u := by
  by_cases hu : u = []
  · subst hu; simp
  · have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
    have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
    refine le_antisymm ?_ ?_
    · rw [← length_greedyCyclicWord u]
      exact seqSat_le_length_of_isSeqSaturated (isSeqSaturated_greedyCyclicWord hu)
    · refine le_seqSat_of_forall hu fun s hs ↦ ?_
      obtain ⟨a, ha_sp⟩ := exists_isRSparse_append_singleton (distinctLetterCount u) hs.1.1
      have hstep := hs.1.2.2 (Fin.last s.length) a trivial
      rw [insertAt_last] at hstep
      have hcont : ContainsSeqCopy (s ++ [a]) u := by
        rcases hstep with hnot | hc
        · exact absurd ha_sp hnot
        · exact hc
      have hiso := isSeqIso_cyclicWord_of_isRSparse (distinctLetterCount u) ha_sp
      rw [List.length_append, List.length_singleton] at hiso
      have hcont' : ContainsSeqCopy
          (cyclicWord (distinctLetterCount u) (s.length + 1)) u :=
        (ContainsSeqCopy.congr_left hiso).mp hcont
      have hnot : ¬ s.length + 1 ≤ greedyCyclicLength u := by
        rw [← avoidsSeq_cyclicWord_iff u]
        exact fun hav ↦ hav hcont'
      omega

/-! ### 3. Initial Double-Letter Drop and Boundary Insertion Lemmas -/

/-- Dropping the first letter of a pattern starting with two equal letters preserves the distinct
letter count. -/
theorem distinctLetterCount_tail_of_eq {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (heq : u[0] = u[1]) : distinctLetterCount u.tail = distinctLetterCount u := by
  simp only [distinctLetterCount_def]
  congr 1
  ext x
  cases u with
  | nil => simp at hu
  | cons a t =>
    cases t with
    | nil => simp at hu
    | cons b t' =>
      simp only [List.tail_cons, List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
      subst heq
      simp only [Set.mem_ofPred_eq, List.mem_cons]
      tauto

private lemma containsSeqCopy_cyclicWord_of_eq_distinct {β : Type*} {r : ℕ} [NeZero r]
    {u : List β} (hr : distinctLetterCount u = r) :
    ContainsSeqCopy (cyclicWord r (greedyCyclicLength u + 1)) u := by
  subst hr
  exact containsSeqCopy_cyclicWord_greedyCyclicLength_add_one u

private lemma avoidsSeq_cyclicWord_of_eq_distinct {β : Type*} {r : ℕ} [NeZero r]
    {u : List β} (hr : distinctLetterCount u = r) (L : ℕ) :
    AvoidsSeq (cyclicWord r L) u ↔ L ≤ greedyCyclicLength u := by
  subst hr
  exact avoidsSeq_cyclicWord_iff u L

private lemma avoidsSeq_cyclicWord_add_tail {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (heq : u[0] = u[1]) [NeZero (distinctLetterCount u)] :
    AvoidsSeq (cyclicWord (distinctLetterCount u)
      (distinctLetterCount u + greedyCyclicLength u.tail)) u := by
  intro hcont
  set r := distinctLetterCount u
  set L' := greedyCyclicLength u.tail
  have hr_tail : distinctLetterCount u.tail = r := distinctLetterCount_tail_of_eq hu heq
  rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont
  obtain ⟨e, he⟩ := hcont
  have he01 : (cyclicWord r (r + L'))[e ⟨0, by omega⟩] =
      (cyclicWord r (r + L'))[e ⟨1, by omega⟩] :=
    (he ⟨0, by omega⟩ ⟨1, by omega⟩).mp heq
  simp only [Fin.getElem_fin, getElem_cyclicWord, Fin.ext_iff] at he01
  have hlt01 : (e ⟨0, by omega⟩).val < (e ⟨1, by omega⟩).val :=
    e.strictMono (show (⟨0, by omega⟩ : Fin u.length) < ⟨1, by omega⟩ by simp)
  have hr_le_e1 : r ≤ (e ⟨1, by omega⟩).val := by
    by_contra hlt_r
    have hlt1 : (e ⟨1, by omega⟩).val < r := Nat.lt_of_not_ge hlt_r
    have hlt0 : (e ⟨0, by omega⟩).val < r := lt_trans hlt01 hlt1
    rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1] at he01
    omega
  have htail_len : u.tail.length = u.length - 1 := List.length_tail
  let e'fun : Fin u.tail.length → Fin (cyclicWord r L').length := fun i ↦
    have hi_lt : i.val < u.tail.length := i.isLt
    have hi_u : i.val + 1 < u.length := by omega
    have h1le : r ≤ (e ⟨i.val + 1, hi_u⟩).val :=
      le_trans hr_le_e1 (e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 1 i.val)))
    have hilt : (e ⟨i.val + 1, hi_u⟩).val < distinctLetterCount u + L' :=
      Nat.lt_of_lt_of_eq (e ⟨i.val + 1, hi_u⟩).isLt (length_cyclicWord _ _)
    ⟨(e ⟨i.val + 1, hi_u⟩).val - r, by rw [length_cyclicWord r L']; omega⟩
  have he'_strict : StrictMono e'fun := fun i j hij ↦ by
    have hi_lt : i.val < u.tail.length := i.isLt
    have hj_lt : j.val < u.tail.length := j.isLt
    have hi_u : i.val + 1 < u.length := by omega
    have hj_u : j.val + 1 < u.length := by omega
    change (e ⟨i.val + 1, hi_u⟩).val - r < (e ⟨j.val + 1, hj_u⟩).val - r
    have h1le : (⟨1, by omega⟩ : Fin u.length) ≤ ⟨i.val + 1, hi_u⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_add_left 1 i.val)
    have hle_e1 : (e ⟨1, by omega⟩).val ≤ (e ⟨i.val + 1, hi_u⟩).val := e.monotone h1le
    have hlt_ij : (e ⟨i.val + 1, hi_u⟩).val < (e ⟨j.val + 1, hj_u⟩).val :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    omega
  have hav_tail : AvoidsSeq (cyclicWord r L') u.tail :=
    (avoidsSeq_cyclicWord_of_eq_distinct hr_tail L').mpr le_rfl
  apply hav_tail
  rw [containsSeqCopy_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono e'fun he'_strict, fun i j ↦ ?_⟩
  have hi_lt : i.val < u.tail.length := i.isLt
  have hj_lt : j.val < u.tail.length := j.isLt
  have hi_u : i.val + 1 < u.length := by omega
  have hj_u : j.val + 1 < u.length := by omega
  simp only [OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin, getElem_cyclicWord, Fin.ext_iff,
    e'fun]
  have hi_eq : u.tail[i.val] = u[i.val + 1]'hi_u := List.getElem_tail _
  have hj_eq : u.tail[j.val] = u[j.val + 1]'hj_u := List.getElem_tail _
  rw [hi_eq, hj_eq]
  have he_ij := he ⟨i.val + 1, hi_u⟩ ⟨j.val + 1, hj_u⟩
  simp only [Fin.getElem_fin, getElem_cyclicWord, Fin.ext_iff] at he_ij
  have h1i : r ≤ (e ⟨i.val + 1, hi_u⟩).val :=
    le_trans hr_le_e1 (e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 1 i.val)))
  have h1j : r ≤ (e ⟨j.val + 1, hj_u⟩).val :=
    le_trans hr_le_e1 (e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 1 j.val)))
  rw [he_ij, ← Nat.mod_eq_sub_mod h1i, ← Nat.mod_eq_sub_mod h1j]

private lemma containsSeqCopy_cyclicWord_add_tail_add_one {β : Type*} {u : List β}
    (hu : 2 ≤ u.length) (heq : u[0] = u[1]) [NeZero (distinctLetterCount u)] :
    ContainsSeqCopy (cyclicWord (distinctLetterCount u)
      (distinctLetterCount u + greedyCyclicLength u.tail + 1)) u := by
  set r := distinctLetterCount u
  set L' := greedyCyclicLength u.tail
  have hr_tail : distinctLetterCount u.tail = r := distinctLetterCount_tail_of_eq hu heq
  have hcont_tail : ContainsSeqCopy (cyclicWord r (L' + 1)) u.tail :=
    containsSeqCopy_cyclicWord_of_eq_distinct hr_tail
  rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont_tail ⊢
  obtain ⟨e', he'⟩ := hcont_tail
  have htail_len : u.tail.length = u.length - 1 := List.length_tail
  have htail_pos : 0 < u.tail.length := by rw [htail_len]; omega
  let j0 : ℕ := (e' ⟨0, htail_pos⟩).val
  have hr_pos : 0 < r := NeZero.pos r
  let f : Fin u.length → Fin (cyclicWord r (r + L' + 1)).length := fun i ↦
    if hi0 : i.val = 0 then
      ⟨j0 % r, by rw [length_cyclicWord]; exact lt_of_lt_of_le (Nat.mod_lt _ hr_pos) (by omega)⟩
    else
      have hi_tail : i.val - 1 < u.tail.length := by
        have := i.isLt; rw [htail_len]; omega
      have hlt : (e' ⟨i.val - 1, hi_tail⟩).val < L' + 1 :=
        Nat.lt_of_lt_of_eq (e' _).isLt (length_cyclicWord r (L' + 1))
      ⟨r + (e' ⟨i.val - 1, hi_tail⟩).val, by rw [length_cyclicWord r (r + L' + 1)]; omega⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hj_tail : j.val - 1 < u.tail.length := by have := j.isLt; rw [htail_len]; omega
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      simp only [f, hi0, hj0, ↓reduceDIte]
      change j0 % r < r + (e' ⟨j.val - 1, hj_tail⟩).val
      exact lt_of_lt_of_le (Nat.mod_lt _ hr_pos) (Nat.le_add_right _ _)
    · have hj0 : j.val ≠ 0 := by omega
      have hi_tail : i.val - 1 < u.tail.length := by have := i.isLt; rw [htail_len]; omega
      simp only [f, hi0, hj0, ↓reduceDIte]
      have hlt_tail : (⟨i.val - 1, hi_tail⟩ : Fin u.tail.length) < ⟨j.val - 1, hj_tail⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact Nat.add_lt_add_left (e'.strictMono hlt_tail) r
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin, getElem_cyclicWord, Fin.ext_iff]
  have hf_mod : ∀ k : Fin u.length, ∀ hk_tail : k.val - 1 < u.tail.length,
      (f k).val % r = (e' ⟨k.val - 1, hk_tail⟩).val % r := fun k hk_tail ↦ by
    by_cases hk0 : k.val = 0
    · simp only [f, hk0, ↓reduceDIte, Nat.mod_mod, j0]
    · simp only [f, hk0, ↓reduceDIte, Nat.add_mod_left]
  have hu_eq : ∀ k : Fin u.length, ∀ hk_tail : k.val - 1 < u.tail.length,
      u[k.val] = u.tail[k.val - 1]'hk_tail := fun k hk_tail ↦ by
    by_cases hk0 : k.val = 0
    · simp only [hk0, Nat.zero_sub]
      change u[0] = u.tail[0]
      rw [heq, List.getElem_tail]
    · rw [List.getElem_tail]; congr 1; omega
  have hi_tail : i.val - 1 < u.tail.length := by have := i.isLt; rw [htail_len]; omega
  have hj_tail : j.val - 1 < u.tail.length := by have := j.isLt; rw [htail_len]; omega
  rw [hu_eq i hi_tail, hu_eq j hj_tail, hf_mod i hi_tail, hf_mod j hj_tail]
  have he_eq := he' ⟨i.val - 1, hi_tail⟩ ⟨j.val - 1, hj_tail⟩
  simpa [getElem_cyclicWord, Fin.ext_iff] using he_eq

/-- Initial double-letter drop identity: when `u` begins with two equal letters, its greedy cyclic
length equals `distinctLetterCount u + greedyCyclicLength u.tail`. -/
theorem greedyCyclicLength_eq_add_tail {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (heq : u[0] = u[1]) :
    greedyCyclicLength u = distinctLetterCount u + greedyCyclicLength u.tail := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  have h1 : distinctLetterCount u + greedyCyclicLength u.tail ≤ greedyCyclicLength u :=
    (avoidsSeq_cyclicWord_iff u _).mp (avoidsSeq_cyclicWord_add_tail hu heq)
  have h2 : ¬ distinctLetterCount u + greedyCyclicLength u.tail + 1 ≤ greedyCyclicLength u := by
    rw [← avoidsSeq_cyclicWord_iff u]
    exact fun hav ↦ hav (containsSeqCopy_cyclicWord_add_tail_add_one hu heq)
  omega

private lemma containsSeqCopy_cons_drop_cyclicWord {β : Type*} {u : List β} {r L : ℕ}
    (hr : r = distinctLetterCount u) (hL : L = greedyCyclicLength u) [NeZero r]
    (hu : 2 ≤ u.length) (heq : u[0] = u[1]) (x : Fin r) :
    ContainsSeqCopy (x :: (cyclicWord r L).drop x.val) u := by
  subst hr; subst hL
  have hr_tail : distinctLetterCount u.tail = distinctLetterCount u :=
    distinctLetterCount_tail_of_eq hu heq
  let r := distinctLetterCount u
  let L' := greedyCyclicLength u.tail
  have hL_eq : greedyCyclicLength u = r + L' := greedyCyclicLength_eq_add_tail hu heq
  let w := ((cyclicWord r (greedyCyclicLength u)).drop x.val).take (L' + 1)
  have hlen_drop : L' + 1 ≤ ((cyclicWord r (greedyCyclicLength u)).drop x.val).length := by
    rw [List.length_drop, length_cyclicWord, hL_eq]
    have hx : x.val < r := x.isLt
    omega
  have hw_len : w.length = L' + 1 := by
    simp only [w, List.length_take]
    omega
  have hw_iso : IsSeqIso w (cyclicWord r (L' + 1)) := by
    have h1 := (isSeqIso_cyclicWord_drop r (greedyCyclicLength u) x.val).take (L' + 1)
    have hmin : min (L' + 1) (greedyCyclicLength u - x.val) = L' + 1 := by
      have hx : x.val < r := x.isLt
      rw [hL_eq]; omega
    rwa [cyclicWord_take, hmin] at h1
  have hw_cont : ContainsSeqCopy w u.tail := by
    rw [ContainsSeqCopy.congr_left hw_iso]
    exact containsSeqCopy_cyclicWord_of_eq_distinct hr_tail
  have hw_drop_av : AvoidsSeq (w.drop 1) u.tail := by
    have hiso_drop : IsSeqIso (w.drop 1) (cyclicWord r L') := by
      have h1 := hw_iso.drop 1
      have h2 := isSeqIso_cyclicWord_drop r (L' + 1) 1
      simpa using h1.trans h2
    rw [AvoidsSeq.congr_left hiso_drop]
    exact (avoidsSeq_cyclicWord_of_eq_distinct hr_tail L').mpr le_rfl
  rw [containsSeqCopy_iff_exists_orderEmbedding] at hw_cont
  obtain ⟨e', he'⟩ := hw_cont
  have htail_len : u.tail.length = u.length - 1 := List.length_tail
  have htail_pos : 0 < u.tail.length := by rw [htail_len]; omega
  have he'0 : (e' ⟨0, htail_pos⟩).val = 0 := by
    by_contra hne
    have hpos0 : 1 ≤ (e' ⟨0, htail_pos⟩).val := Nat.pos_of_ne_zero hne
    apply hw_drop_av
    rw [containsSeqCopy_iff_exists_orderEmbedding]
    let e''fun : Fin u.tail.length → Fin (w.drop 1).length := fun i ↦
      have hi := (e' i).isLt
      have hle : (e' ⟨0, htail_pos⟩).val ≤ (e' i).val :=
        e'.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      ⟨(e' i).val - 1, by rw [List.length_drop]; omega⟩
    have he''_strict : StrictMono e''fun := fun i j hij ↦ by
      have hle : (e' ⟨0, htail_pos⟩).val ≤ (e' i).val :=
        e'.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hlt := e'.strictMono hij
      change (e' i).val - 1 < (e' j).val - 1
      omega
    refine ⟨OrderEmbedding.ofStrictMono e''fun he''_strict, fun i j ↦ ?_⟩
    have hle_i : (e' ⟨0, htail_pos⟩).val ≤ (e' i).val :=
      e'.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hle_j : (e' ⟨0, htail_pos⟩).val ≤ (e' j).val :=
      e'.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hgi : (w.drop 1)[(e''fun i).val] = w[(e' i).val] := by
      rw [List.getElem_drop]; congr 1; dsimp only [e''fun]; omega
    have hgj : (w.drop 1)[(e''fun j).val] = w[(e' j).val] := by
      rw [List.getElem_drop]; congr 1; dsimp only [e''fun]; omega
    simp only [OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin]
    rw [hgi, hgj]
    exact he' i j
  have hw0 : w[0]'(by rw [hw_len]; omega) = x := by
    simp only [w, List.getElem_take, List.getElem_drop, Nat.add_zero, getElem_cyclicWord]
    exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  let ws := x :: (cyclicWord r (greedyCyclicLength u)).drop x.val
  have hws_len : ws.length = ((cyclicWord r (greedyCyclicLength u)).drop x.val).length + 1 := rfl
  let f : Fin u.length → Fin ws.length := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by simp [ws]⟩
    else
      have hi_tail : i.val - 1 < u.tail.length := by have := i.isLt; rw [htail_len]; omega
      have hi_drop : (e' ⟨i.val - 1, hi_tail⟩).val <
          ((cyclicWord r (greedyCyclicLength u)).drop x.val).length :=
        lt_of_lt_of_le (e' _).isLt (List.length_take_le' _ _)
      ⟨(e' ⟨i.val - 1, hi_tail⟩).val + 1, by rw [hws_len]; omega⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hj_tail : j.val - 1 < u.tail.length := by have := j.isLt; rw [htail_len]; omega
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      simp only [f, hi0, hj0, ↓reduceDIte]
      change 0 < (e' ⟨j.val - 1, hj_tail⟩).val + 1
      omega
    · have hj0 : j.val ≠ 0 := by omega
      have hi_tail : i.val - 1 < u.tail.length := by have := i.isLt; rw [htail_len]; omega
      simp only [f, hi0, hj0, ↓reduceDIte]
      have hlt_tail : (⟨i.val - 1, hi_tail⟩ : Fin u.tail.length) < ⟨j.val - 1, hj_tail⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact Nat.add_lt_add_right (e'.strictMono hlt_tail) 1
  rw [containsSeqCopy_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
  have hws_at : ∀ k : Fin u.length, ∀ hk_tail : k.val - 1 < u.tail.length,
      ws[(f k).val]'((f k).isLt) = w[(e' ⟨k.val - 1, hk_tail⟩).val]'((e' _).isLt) :=
          fun k hk_tail ↦ by
    simp only [f]
    split_ifs with hk0
    · simp only [ws, List.getElem_cons_zero]
      have h0eq : (⟨k.val - 1, hk_tail⟩ : Fin u.tail.length) = ⟨0, htail_pos⟩ :=
        Fin.ext (by simp [hk0])
      rw [h0eq]
      have h0w : w[(e' ⟨0, htail_pos⟩).val]'((e' ⟨0, htail_pos⟩).isLt) =
          w[0]'(by rw [hw_len]; omega) := by congr 1
      exact hw0.symm.trans h0w.symm
    · simp only [ws, List.getElem_cons_succ, w, List.getElem_take]
  have hu_eq : ∀ k : Fin u.length, ∀ hk_tail : k.val - 1 < u.tail.length,
      u[k.val] = u.tail[k.val - 1]'hk_tail := fun k hk_tail ↦ by
    by_cases hk0 : k.val = 0
    · simp only [hk0, Nat.zero_sub]
      change u[0] = u.tail[0]
      rw [heq, List.getElem_tail]
    · rw [List.getElem_tail]; congr 1; omega
  have hi_tail : i.val - 1 < u.tail.length := by have := i.isLt; rw [htail_len]; omega
  have hj_tail : j.val - 1 < u.tail.length := by have := j.isLt; rw [htail_len]; omega
  simp only [OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin]
  rw [hu_eq i hi_tail, hu_eq j hj_tail, hws_at i hi_tail, hws_at j hj_tail]
  exact he' ⟨i.val - 1, hi_tail⟩ ⟨j.val - 1, hj_tail⟩

/-- Prepending any letter of `Fin (distinctLetterCount u)` to `greedyCyclicWord u` yields a copy
of `u` when `u` starts with two equal letters. -/
theorem containsSeqCopy_cons_greedyCyclicWord {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (heq : u[0] = u[1]) (x : Fin (distinctLetterCount u)) :
    ContainsSeqCopy (x :: greedyCyclicWord u) u := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  rw [greedyCyclicWord_eq_cyclicWord u]
  have hsub : x :: (cyclicWord (distinctLetterCount u) (greedyCyclicLength u)).drop x.val <+
      x :: cyclicWord (distinctLetterCount u) (greedyCyclicLength u) :=
    List.cons_sublist_cons.mpr (List.drop_sublist _ _)
  exact (containsSeqCopy_cons_drop_cyclicWord rfl rfl hu heq x).mono_sublist hsub

private lemma reverse_length_ge_two {β : Type*} {u : List β} (hu : 2 ≤ u.length) :
    2 ≤ u.reverse.length := by
  simpa using hu

private lemma reverse_head_eq_of_last_eq {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (hlast : u[u.length - 2] = u[u.length - 1]) :
    u.reverse[0]'(by simp; omega) = u.reverse[1]'(by simp; omega) := by
  have h0 : u.reverse[0]'(by simp; omega) = u[u.length - 1] := by
    rw [List.getElem_reverse]; congr 1
  have h1 : u.reverse[1]'(by simp; omega) = u[u.length - 2] := by
    rw [List.getElem_reverse]; simp only [Nat.sub_sub]
  exact h0.trans (hlast.symm.trans h1.symm)

/-- Appending any letter of `Fin (distinctLetterCount u)` to `greedyCyclicWord u` yields a copy
of `u` when `u` ends with two equal letters. -/
theorem containsSeqCopy_greedyCyclicWord_concat {β : Type*} {u : List β} (hu : 2 ≤ u.length)
    (hlast : u[u.length - 2] = u[u.length - 1]) (x : Fin (distinctLetterCount u)) :
    ContainsSeqCopy (greedyCyclicWord u ++ [x]) u := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  rw [greedyCyclicWord_eq_cyclicWord u]
  let r := distinctLetterCount u
  let L := greedyCyclicLength u
  let e := cyclicRevEquiv r L
  have hcons := containsSeqCopy_cons_drop_cyclicWord (u := u.reverse)
    (distinctLetterCount_reverse u).symm (greedyCyclicLength_reverse u).symm
    (reverse_length_ge_two hu) (reverse_head_eq_of_last_eq hu hlast) (e.symm x)
  have hsub : e.symm x :: (cyclicWord r L).drop (e.symm x).val <+
      e.symm x :: cyclicWord r L :=
    List.cons_sublist_cons.mpr (List.drop_sublist _ _)
  have hcons' : ContainsSeqCopy (e.symm x :: cyclicWord r L) u.reverse :=
    hcons.mono_sublist hsub
  have hmap : ContainsSeqCopy ((e.symm x :: cyclicWord r L).map e) u.reverse :=
    (containsSeqCopy_map_of_injOn (fun _ _ _ _ h ↦ e.injective h)).mpr hcons'
  have hrev_eq : (e.symm x :: cyclicWord r L).map e = (cyclicWord r L ++ [x]).reverse := by
    rw [List.map_cons, e.apply_symm_apply, List.reverse_append, List.reverse_singleton,
      List.singleton_append, reverse_cyclicWord_eq_map r L]
  rw [hrev_eq, containsSeqCopy_reverse_iff] at hmap
  exact hmap

/-! ### 4. Expanded `(r + 1)`-Letter Cyclic Block -/

/-- Expanded `(ρ(u) + 1)`-letter cyclic block built from `greedyCyclicLength u`. -/
noncomputable def greedyCyclicExpandedWord {β : Type*} (u : List β) :
    List (Fin (distinctLetterCount u + 1)) :=
  cyclicWord (distinctLetterCount u + 1)
    ((distinctLetterCount u + 1) * (greedyCyclicLength u / distinctLetterCount u) +
      greedyCyclicLength u % distinctLetterCount u)

/-- Definitional unfolding of `greedyCyclicExpandedWord`. -/
theorem greedyCyclicExpandedWord_def {β : Type*} (u : List β) :
    greedyCyclicExpandedWord u =
      cyclicWord (distinctLetterCount u + 1)
        ((distinctLetterCount u + 1) * (greedyCyclicLength u / distinctLetterCount u) +
          greedyCyclicLength u % distinctLetterCount u) := by rfl

@[simp, grind =]
theorem length_greedyCyclicExpandedWord {β : Type*} (u : List β) :
    (greedyCyclicExpandedWord u).length =
      greedyCyclicLength u + greedyCyclicLength u / distinctLetterCount u := by
  simp only [greedyCyclicExpandedWord_def, length_cyclicWord]
  have hdiv := Nat.div_add_mod (greedyCyclicLength u) (distinctLetterCount u)
  rw [Nat.add_mul, one_mul]
  omega

private def dropMapFin {r : ℕ} (hr : 0 < r) (k z : Fin (r + 1)) : Fin r :=
  if hz : z.val < k.val then ⟨z.val, by omega⟩ else ⟨z.val - 1, by omega⟩

private lemma dropMapFin_injOn {r : ℕ} (hr : 0 < r) (k : Fin (r + 1)) :
    Set.InjOn (dropMapFin hr k) {z : Fin (r + 1) | z ≠ k} := fun z₁ hz₁ z₂ hz₂ hxy ↦ by
  apply Fin.ext
  have h1 : z₁.val ≠ k.val := fun h ↦ hz₁ (Fin.ext h)
  have h2 : z₂.val ≠ k.val := fun h ↦ hz₂ (Fin.ext h)
  have hval : (dropMapFin hr k z₁).val = (dropMapFin hr k z₂).val := congrArg Fin.val hxy
  dsimp only [dropMapFin] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

private lemma length_filter_cyclicWord (r : ℕ) (hr : 0 < r) (k : Fin (r + 1)) (M : ℕ) :
    ((cyclicWord (r + 1) M).filter (· ≠ k)).length =
      r * (M / (r + 1)) +
        if k.val < M % (r + 1) then M % (r + 1) - 1 else M % (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [cyclicWord_succ, List.filter_append, List.length_append, ih]
    let q := M / (r + 1)
    let m := M % (r + 1)
    have hm : m < r + 1 := Nat.mod_lt M (Nat.succ_pos r)
    change (r * q + if k.val < m then m - 1 else m) +
        ([⟨m, hm⟩].filter (· ≠ k)).length =
      r * ((M + 1) / (r + 1)) +
        if k.val < (M + 1) % (r + 1) then (M + 1) % (r + 1) - 1 else (M + 1) % (r + 1)
    have hdiv_eq : M = (r + 1) * q + m := (Nat.div_add_mod M (r + 1)).symm
    by_cases hmk : m = k.val
    · have hflt : ([⟨m, hm⟩] : List (Fin (r + 1))).filter (· ≠ k) = [] := by simp [hmk]
      rw [hflt, List.length_nil, Nat.add_zero]
      by_cases hmr : m < r
      · have hd : (M + 1) / (r + 1) = q := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_div (Nat.succ_pos r),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmd : (M + 1) % (r + 1) = m + 1 := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hmd]
        split_ifs <;> omega
      · have hmr_eq : m = r := by omega
        have hk_eq : k.val = r := hmk ▸ hmr_eq
        have hd : (M + 1) / (r + 1) = q + 1 := by
          rw [hdiv_eq, hmr_eq, show (r + 1) * q + r + 1 = (r + 1) * (q + 1) by ring,
            Nat.mul_div_right _ (Nat.succ_pos r)]
        have hmd : (M + 1) % (r + 1) = 0 := by
          rw [hdiv_eq, hmr_eq, show (r + 1) * q + r + 1 = (r + 1) * (q + 1) by ring,
            Nat.mul_mod_right]
        rw [hd, hmd, hk_eq, hmr_eq, Nat.mul_add_one]
        simp
    · have hflt : ([⟨m, hm⟩] : List (Fin (r + 1))).filter (· ≠ k) = [⟨m, hm⟩] := by
        simp [Fin.ext_iff, hmk]
      rw [hflt, List.length_singleton]
      by_cases hmr : m < r
      · have hd : (M + 1) / (r + 1) = q := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_div (Nat.succ_pos r),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmd : (M + 1) % (r + 1) = m + 1 := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hmd]
        split_ifs <;> omega
      · have hmr_eq : m = r := by omega
        have hk_lt : k.val < r := by have := k.isLt; omega
        have hd : (M + 1) / (r + 1) = q + 1 := by
          rw [hdiv_eq, hmr_eq, show (r + 1) * q + r + 1 = (r + 1) * (q + 1) by ring,
            Nat.mul_div_right _ (Nat.succ_pos r)]
        have hmd : (M + 1) % (r + 1) = 0 := by
          rw [hdiv_eq, hmr_eq, show (r + 1) * q + r + 1 = (r + 1) * (q + 1) by ring,
            Nat.mul_mod_right]
        rw [hd, hmd]
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
        split_ifs
        · rw [hmr_eq, Nat.mul_add_one]; omega
        · omega

private lemma map_dropMapFin_filter_cyclicWord (r : ℕ) [NeZero r] (k : Fin (r + 1)) (M : ℕ) :
    ((cyclicWord (r + 1) M).filter (· ≠ k)).map (dropMapFin (NeZero.pos r) k) =
      cyclicWord r ((cyclicWord (r + 1) M).filter (· ≠ k)).length := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [cyclicWord_succ, List.filter_append]
    let m := M % (r + 1)
    have hm : m < r + 1 := Nat.mod_lt M (Nat.succ_pos r)
    by_cases hmk : m = k.val
    · have hflt : ([⟨m, hm⟩] : List (Fin (r + 1))).filter (· ≠ k) = [] := by
        simp [hmk]
      rw [hflt, List.append_nil, ih]
    · have hflt : ([⟨m, hm⟩] : List (Fin (r + 1))).filter (· ≠ k) = [⟨m, hm⟩] := by
        simp [Fin.ext_iff, hmk]
      rw [hflt, List.map_append, List.length_append, List.length_singleton, ih,
        List.map_singleton, cyclicWord_succ]
      congr 2
      apply Fin.ext
      dsimp only
      rw [length_filter_cyclicWord r (NeZero.pos r) k M]
      rw [Nat.mul_add_mod_self_left]
      dsimp only [dropMapFin]
      split_ifs with h1 h2
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · omega

/-- The expanded `(ρ(u) + 1)`-letter cyclic block avoids every nonempty pattern `u`. -/
theorem avoidsSeq_greedyCyclicExpandedWord {β : Type*} {u : List β} (hu : u ≠ []) :
    AvoidsSeq (greedyCyclicExpandedWord u) u := by
  intro hcont
  let r := distinctLetterCount u
  have hr_pos : 0 < r := distinctLetterCount_pos_iff.mpr hu
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  let L := greedyCyclicLength u
  let M := (r + 1) * (L / r) + L % r
  have hM_div : M / (r + 1) = L / r := by
    rw [Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt (lt_trans (Nat.mod_lt L hr_pos)
      (Nat.lt_succ_self r)), Nat.add_zero]
  have hM_mod : M % (r + 1) = L % r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt L hr_pos) (Nat.lt_succ_self r))]
  obtain ⟨v, hv_sub, hv_iso⟩ := hcont
  have hv_card : v.toFinset.card ≤ r := by
    have h1 := List.toFinset_card_le v
    have h2 : v.toFinset.card = distinctLetterCount v :=
      (distinctLetterCount_eq_toFinset_card v).symm
    rw [h2, ← hv_iso.distinctLetterCount_eq]
  have hv_ne : v.toFinset ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_fin] at hv_card
    omega
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1), d ∉ v.toFinset := by
    by_contra hall
    push Not at hall
    exact hv_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hdv : d ∉ v := by simpa using hd
  have hv_flt : v <+ (greedyCyclicExpandedWord u).filter (· ≠ d) := by
    have h_all : ∀ x ∈ v, decide (x ≠ d) = true := fun x hx ↦
      decide_eq_true fun heq ↦ hdv (heq ▸ hx)
    exact (List.filter_eq_self.mpr h_all) ▸ hv_sub.filter (· ≠ d)
  have hcont_flt : ContainsSeqCopy ((cyclicWord (r + 1) M).filter (· ≠ d)) u :=
    ⟨v, hv_flt, hv_iso⟩
  have hinj : Set.InjOn (dropMapFin hr_pos d)
      {z : Fin (r + 1) | z ∈ (cyclicWord (r + 1) M).filter (· ≠ d)} := fun z₁ hz₁ z₂ hz₂ hxy ↦ by
    have h1 : z₁ ≠ d := by simpa using (List.mem_filter.mp hz₁).2
    have h2 : z₂ ≠ d := by simpa using (List.mem_filter.mp hz₂).2
    exact dropMapFin_injOn hr_pos d h1 h2 hxy
  rw [← containsSeqCopy_map_of_injOn hinj, map_dropMapFin_filter_cyclicWord] at hcont_flt
  have hlen_le : ((cyclicWord (r + 1) M).filter (· ≠ d)).length ≤ L := by
    rw [length_filter_cyclicWord r hr_pos d M, hM_div, hM_mod]
    have hdiv := Nat.div_add_mod L r
    split_ifs <;> omega
  have hav_le : AvoidsSeq (cyclicWord r ((cyclicWord (r + 1) M).filter (· ≠ d)).length) u :=
    (avoidsSeq_cyclicWord_iff u _).mpr hlen_le
  exact hav_le hcont_flt

private lemma take_filter_eq_filter_take {α : Type*} (p : α → Bool) (s : List α) (i : ℕ) :
    (s.filter p).take ((s.take i).filter p).length = (s.take i).filter p := by
  have hsplit : s.filter p = (s.take i).filter p ++ (s.drop i).filter p := by
    conv_lhs => rw [← List.take_append_drop i s, List.filter_append]
  rw [hsplit, List.take_left]

private lemma drop_filter_eq_filter_drop {α : Type*} (p : α → Bool) (s : List α) (i : ℕ) :
    (s.filter p).drop ((s.take i).filter p).length = (s.drop i).filter p := by
  have hsplit : s.filter p = (s.take i).filter p ++ (s.drop i).filter p := by
    conv_lhs => rw [← List.take_append_drop i s, List.filter_append]
  rw [hsplit, List.drop_left]

private lemma containsSeqCopy_insertAt_expanded_of_le {β : Type*} {u : List β} {r L : ℕ}
    (hr : r = distinctLetterCount u) (hL : L = greedyCyclicLength u)
    (hu : 2 ≤ u.length) (hhead : u[0] = u[1])
    (i : Fin ((cyclicWord (r + 1) ((r + 1) * (L / r) + L % r)).length + 1))
    (x : Fin (r + 1)) (hix : i.val ≤ x.val) :
    ContainsSeqCopy (insertAt (cyclicWord (r + 1) ((r + 1) * (L / r) + L % r)) i x) u := by
  subst hr; subst hL
  let r := distinctLetterCount u
  let L := greedyCyclicLength u
  let M := (r + 1) * (L / r) + L % r
  let s' := cyclicWord (r + 1) M
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hr_pos : 0 < r := distinctLetterCount_pos_iff.mpr hu_ne
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  have hL_eq : L = r + greedyCyclicLength u.tail := greedyCyclicLength_eq_add_tail hu hhead
  have hr_le_L : r ≤ L := by rw [hL_eq]; omega
  let k : Fin (r + 1) := if x.val = r then ⟨r - 1, by omega⟩ else ⟨r, by omega⟩
  have hkx : k ≠ x := by
    dsimp only [k]
    split_ifs with h <;> intro heq <;> have hv := congrArg Fin.val heq
    · change r - 1 = x.val at hv; omega
    · change r = x.val at hv; omega
  have hk_ge_mod : L % r ≤ k.val := by
    have hlt := Nat.mod_lt L hr_pos
    dsimp only [k]
    split_ifs
    · change L % r ≤ r - 1; omega
    · change L % r ≤ r; omega
  have hM_div : M / (r + 1) = L / r := by
    rw [Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt (lt_trans (Nat.mod_lt L hr_pos)
      (Nat.lt_succ_self r)), Nat.add_zero]
  have hM_mod : M % (r + 1) = L % r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt L hr_pos) (Nat.lt_succ_self r))]
  let s_k := s'.filter (· ≠ k)
  have hs_k_len : s_k.length = L := by
    rw [length_filter_cyclicWord r hr_pos k M, hM_div, hM_mod,
      ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hk_ge_mod))]
    exact Nat.div_add_mod L r
  have hs_k_map : s_k.map (dropMapFin hr_pos k) = cyclicWord r L := by
    rw [map_dropMapFin_filter_cyclicWord, hs_k_len]
  let y : Fin r := dropMapFin hr_pos k x
  have hy_lt : y.val < s_k.length := by rw [hs_k_len]; exact lt_of_lt_of_le y.isLt hr_le_L
  have hy_mem : s_k[y.val]'hy_lt = x := by
    have hmap_at : (s_k.map (dropMapFin hr_pos k))[y.val]? = (cyclicWord r L)[y.val]? :=
      congrArg (·[y.val]?) hs_k_map
    rw [List.getElem?_eq_getElem (by simp [hy_lt]),
      List.getElem?_eq_getElem (by simp [hs_k_len ▸ hy_lt]),
      List.getElem_map, getElem_cyclicWord] at hmap_at
    have hval := Option.some.inj hmap_at
    have hy_eq : (⟨y.val % r, Nat.mod_lt y.val hr_pos⟩ : Fin r) = y :=
      Fin.ext (Nat.mod_eq_of_lt y.isLt)
    rw [hy_eq] at hval
    have hsk_ne : s_k[y.val]'hy_lt ≠ k := by
      have hmem := List.mem_filter.mp (List.getElem_mem hy_lt)
      simpa using hmem.2
    exact dropMapFin_injOn hr_pos k hsk_ne hkx.symm hval
  let i' : ℕ := ((s'.take i.val).filter (· ≠ k)).length
  have hx_not_take : x ∉ s'.take i.val := fun hx_mem ↦ by
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hx_mem
    have hj_len : j < s'.length := by have := hj; rw [List.length_take] at this; omega
    have hj_lt_r : j < r + 1 := by have := hj; rw [List.length_take] at this; omega
    simp only [List.getElem_take, s', getElem_cyclicWord] at hjt
    have hval := congrArg Fin.val hjt
    dsimp only at hval
    rw [Nat.mod_eq_of_lt hj_lt_r] at hval
    have := hj; rw [List.length_take] at this; omega
  have hi'_le_y : i' ≤ y.val := by
    by_contra hlt
    have hy_lt_i' : y.val < i' := Nat.lt_of_not_ge hlt
    have htake_eq : s_k.take i' = (s'.take i.val).filter (· ≠ k) :=
      take_filter_eq_filter_take (· ≠ k) s' i.val
    have hmem_take : x ∈ (s'.take i.val).filter (· ≠ k) := by
      rw [← htake_eq, ← hy_mem]
      have : (s_k.take i')[y.val]'(by rw [List.length_take]; omega) = s_k[y.val]'hy_lt := by
        rw [List.getElem_take]
      rw [← this]
      exact List.getElem_mem _
    exact hx_not_take (List.mem_filter.mp hmem_take).1
  have hsub1 : s_k.drop y.val <+ s_k.drop i' := by
    have hsplit : s_k.drop i' =
        (s_k.drop i').take (y.val - i') ++ (s_k.drop i').drop (y.val - i') :=
      (List.take_append_drop (y.val - i') (s_k.drop i')).symm
    rw [List.drop_drop, show i' + (y.val - i') = y.val by omega] at hsplit
    conv_rhs => rw [hsplit]
    exact List.sublist_append_right _ _
  have hsub2 : x :: s_k.drop y.val <+ (insertAt s' i x).filter (· ≠ k) := by
    have hflt_ins : (insertAt s' i x).filter (· ≠ k) = s_k.take i' ++ x :: s_k.drop i' := by
      rw [insertAt_def, List.filter_append, List.filter_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd (decide_eq_true hkx.symm) h),
        take_filter_eq_filter_take, drop_filter_eq_filter_drop]
    rw [hflt_ins]
    exact (List.cons_sublist_cons.mpr hsub1).trans (List.sublist_append_right _ _)
  have hsub3 : x :: s_k.drop y.val <+ insertAt s' i x := hsub2.trans (List.filter_sublist)
  have hinj_x : Set.InjOn (dropMapFin hr_pos k) {z : Fin (r + 1) | z ∈ x :: s_k.drop y.val} :=
    fun z₁ hz₁ z₂ hz₂ hxy ↦ by
      have hz₁_ne : z₁ ≠ k := by
        rcases List.mem_cons.mp hz₁ with rfl | hz
        · exact hkx.symm
        · simpa using (List.mem_filter.mp (List.mem_of_mem_drop hz)).2
      have hz₂_ne : z₂ ≠ k := by
        rcases List.mem_cons.mp hz₂ with rfl | hz
        · exact hkx.symm
        · simpa using (List.mem_filter.mp (List.mem_of_mem_drop hz)).2
      exact dropMapFin_injOn hr_pos k hz₁_ne hz₂_ne hxy
  have hmap_eq : (x :: s_k.drop y.val).map (dropMapFin hr_pos k) =
      y :: (cyclicWord r L).drop y.val := by
    rw [List.map_cons, List.map_drop, hs_k_map]
  have hcont_y := containsSeqCopy_cons_drop_cyclicWord (u := u) rfl rfl hu hhead y
  rw [← hmap_eq, containsSeqCopy_map_of_injOn hinj_x] at hcont_y
  exact hcont_y.mono_sublist hsub3

/-- Prepending any letter of `Fin (distinctLetterCount u + 1)` to `greedyCyclicExpandedWord u`
yields a copy of `u` when `u` begins with two equal letters. -/
theorem containsSeqCopy_cons_greedyCyclicExpandedWord {β : Type*} {u : List β}
    (hu : 2 ≤ u.length) (heq : u[0] = u[1]) (x : Fin (distinctLetterCount u + 1)) :
    ContainsSeqCopy (x :: greedyCyclicExpandedWord u) u := by
  have h := containsSeqCopy_insertAt_expanded_of_le (u := u) rfl rfl hu heq 0 x (Nat.zero_le _)
  simpa only [insertAt_zero, greedyCyclicExpandedWord_def] using h

/-- Appending any letter of `Fin (distinctLetterCount u + 1)` to `greedyCyclicExpandedWord u`
yields a copy of `u` when `u` ends with two equal letters. -/
theorem containsSeqCopy_greedyCyclicExpandedWord_concat {β : Type*} {u : List β}
    (hu : 2 ≤ u.length) (hlast : u[u.length - 2] = u[u.length - 1])
    (x : Fin (distinctLetterCount u + 1)) :
    ContainsSeqCopy (greedyCyclicExpandedWord u ++ [x]) u := by
  let r := distinctLetterCount u
  let L := greedyCyclicLength u
  let M := (r + 1) * (L / r) + L % r
  let e := cyclicRevEquiv (r + 1) M
  have hcons := containsSeqCopy_insertAt_expanded_of_le (u := u.reverse)
    (distinctLetterCount_reverse u).symm (greedyCyclicLength_reverse u).symm
    (reverse_length_ge_two hu) (reverse_head_eq_of_last_eq hu hlast) 0 (e.symm x) (Nat.zero_le _)
  rw [insertAt_zero] at hcons
  have hmap : ContainsSeqCopy ((e.symm x :: cyclicWord (r + 1) M).map e) u.reverse :=
    (containsSeqCopy_map_of_injOn (fun _ _ _ _ h ↦ e.injective h)).mpr hcons
  have hrev_eq : (e.symm x :: cyclicWord (r + 1) M).map e =
      (greedyCyclicExpandedWord u ++ [x]).reverse := by
    rw [List.map_cons, e.apply_symm_apply, List.reverse_append, List.reverse_singleton,
      List.singleton_append, greedyCyclicExpandedWord_def, reverse_cyclicWord_eq_map (r + 1) M]
  rw [hrev_eq, containsSeqCopy_reverse_iff] at hmap
  exact hmap

/-- The expanded `(ρ(u) + 1)`-letter cyclic block is `u`-saturated over
`Fin (distinctLetterCount u + 1)` when `3 ≤ distinctLetterCount u` and `u` starts and ends
with repeated letters. -/
theorem isSeqSaturated_greedyCyclicExpandedWord {β : Type*} {u : List β}
    (hr : 3 ≤ distinctLetterCount u) (hu : 2 ≤ u.length)
    (hhead : u[0] = u[1]) (hlast : u[u.length - 2] = u[u.length - 1]) :
    IsSeqSaturated Set.univ u (greedyCyclicExpandedWord u) := by
  let r := distinctLetterCount u
  let L := greedyCyclicLength u
  let M := (r + 1) * (L / r) + L % r
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hs'_eq : greedyCyclicExpandedWord u = cyclicWord (r + 1) M :=
    greedyCyclicExpandedWord_def u
  have hlen_eq : (greedyCyclicExpandedWord u).length = (cyclicWord (r + 1) M).length :=
    congrArg List.length hs'_eq
  have hsp : IsRSparse r (greedyCyclicExpandedWord u) :=
    (isRSparse_cyclicWord (r + 1) M).mono (Nat.le_succ r)
  refine ⟨⟨hsp, fun _ _ ↦ trivial, fun i x _ ↦ ?_⟩, avoidsSeq_greedyCyclicExpandedWord hu_ne⟩
  by_cases hix : i.val ≤ x.val
  · right
    have h0 := containsSeqCopy_insertAt_expanded_of_le (u := u) rfl rfl hu hhead
      ⟨i.val, by simpa [hs'_eq] using i.isLt⟩ x hix
    have hins_eq : insertAt (cyclicWord (r + 1) M)
        ⟨i.val, by simpa [hs'_eq] using i.isLt⟩ x = insertAt (greedyCyclicExpandedWord u) i x := by
      simp [insertAt_def, hs'_eq]
    rwa [← hins_eq]
  · have hxi : x.val < i.val := Nat.lt_of_not_ge hix
    by_cases hex : ∃ p : ℕ, p < (greedyCyclicExpandedWord u).length ∧
        p % (r + 1) = x.val ∧ i.val ≤ p
    · left
      obtain ⟨p_after, hp_len, hp_mod, hi_le⟩ := hex
      let q := (i.val - 1 - x.val) / (r + 1)
      let p := (r + 1) * q + x.val
      have hp_lt_i : p < i.val := by
        have h1 : (r + 1) * q ≤ i.val - 1 - x.val := Nat.mul_div_le _ _
        dsimp only [p]; omega
      have hp1_eq : p + (r + 1) = (r + 1) * (q + 1) + x.val := by dsimp only [p]; ring
      have hi_le_p1 : i.val ≤ p + (r + 1) := by
        have hdm := Nat.div_add_mod (i.val - 1 - x.val) (r + 1)
        have hmod : (i.val - 1 - x.val) % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
        have hq_def : (i.val - 1 - x.val) / (r + 1) = q := rfl
        have hmul_eq : (r + 1) * (q + 1) = (r + 1) * q + (r + 1) := by ring
        rw [hq_def] at hdm
        have hsum : i.val ≤ (r + 1) * q + (r + 1) + x.val := by omega
        linarith [hp1_eq, hmul_eq, hsum]
      have hp1_le_pafter : p + (r + 1) ≤ p_after := by
        let q' := p_after / (r + 1)
        have hpa_eq : p_after = (r + 1) * q' + x.val := by
          have hdm := Nat.div_add_mod p_after (r + 1)
          have hq'_def : p_after / (r + 1) = q' := rfl
          rw [hp_mod, hq'_def] at hdm
          exact hdm.symm
        have hqq' : q < q' := by
          by_contra hle
          have hle' : q' ≤ q := Nat.le_of_not_gt hle
          have : p_after ≤ p := by
            rw [hpa_eq]; exact Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) hle') x.val
          omega
        have hq1 : q + 1 ≤ q' := hqq'
        rw [hp1_eq, hpa_eq]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) hq1) x.val
      have hp1_lt_len : p + (r + 1) < (greedyCyclicExpandedWord u).length :=
        lt_of_le_of_lt hp1_le_pafter hp_len
      have hs_ins_len : (insertAt (greedyCyclicExpandedWord u) i x).length =
          (greedyCyclicExpandedWord u).length + 1 := length_insertAt _ _ _
      have hi_le_len : i.val ≤ (greedyCyclicExpandedWord u).length := Nat.lt_succ_iff.mp i.isLt
      have htake_len : ((greedyCyclicExpandedWord u).take i.val).length = i.val := by
        rw [List.length_take]; omega
      have hs_at : ∀ idx (hidx : idx < (greedyCyclicExpandedWord u).length),
          (greedyCyclicExpandedWord u)[idx]'hidx =
            ⟨idx % (r + 1), Nat.mod_lt idx (Nat.succ_pos r)⟩ := fun idx hidx ↦ by
        have hget : (greedyCyclicExpandedWord u)[idx]? = (cyclicWord (r + 1) M)[idx]? :=
          congrArg (·[idx]?) hs'_eq
        have hidx' : idx < (cyclicWord (r + 1) M).length := hlen_eq ▸ hidx
        rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx',
          getElem_cyclicWord] at hget
        exact Option.some.inj hget
      have hp_ins : (insertAt (greedyCyclicExpandedWord u) i x)[p]'(by
          rw [hs_ins_len]; omega) = x := by
        change ((greedyCyclicExpandedWord u).take i.val ++
          x :: (greedyCyclicExpandedWord u).drop i.val)[p]'(by
            rw [List.length_append, htake_len, List.length_cons, List.length_drop]; omega) = x
        rw [List.getElem_append_left (by rw [htake_len]; exact hp_lt_i), List.getElem_take, hs_at]
        apply Fin.ext
        dsimp only
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      have hi_ins : (insertAt (greedyCyclicExpandedWord u) i x)[i.val]'(by
          rw [hs_ins_len]; exact i.isLt) = x := by
        change ((greedyCyclicExpandedWord u).take i.val ++
          x :: (greedyCyclicExpandedWord u).drop i.val)[i.val]'(by
            rw [List.length_append, htake_len, List.length_cons, List.length_drop]; omega) = x
        rw [List.getElem_append_right (by rw [htake_len])]
        simp only [htake_len, Nat.sub_self, List.getElem_cons_zero]
      have hp1_ins : (insertAt (greedyCyclicExpandedWord u) i x)[p + (r + 1) + 1]'(by
          rw [hs_ins_len]; omega) = x := by
        have hsub : p + (r + 1) + 1 - i.val = (p + (r + 1) - i.val) + 1 := by omega
        change ((greedyCyclicExpandedWord u).take i.val ++
          x :: (greedyCyclicExpandedWord u).drop i.val)[p + (r + 1) + 1]'(by
            rw [List.length_append, htake_len, List.length_cons, List.length_drop]; omega) = x
        rw [List.getElem_append_right (by rw [htake_len]; omega)]
        simp only [htake_len, hsub, List.getElem_cons_succ, List.getElem_drop]
        have hadd_eq : i.val + (p + (r + 1) - i.val) = p + (r + 1) := by omega
        have hget : (greedyCyclicExpandedWord u)[i.val + (p + (r + 1) - i.val)]'(by
            rw [hadd_eq]; exact hp1_lt_len) =
            (greedyCyclicExpandedWord u)[p + (r + 1)]'hp1_lt_len := by congr 1
        rw [hget, hs_at]
        apply Fin.ext
        dsimp only
        rw [hp1_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      intro hsp_ins
      rw [isRSparse_iff_forall_lt] at hsp_ins
      by_cases hd1 : i.val - p < r
      · exact hsp_ins ⟨p, by rw [hs_ins_len]; omega⟩ ⟨i.val, by rw [hs_ins_len]; exact i.isLt⟩
          hp_lt_i hd1 (hp_ins.trans hi_ins.symm)
      · have hd2 : (p + (r + 1) + 1) - i.val < r := by omega
        exact hsp_ins ⟨i.val, by rw [hs_ins_len]; exact i.isLt⟩
          ⟨p + (r + 1) + 1, by rw [hs_ins_len]; omega⟩ (by change i.val < p + (r + 1) + 1; omega)
          hd2 (hi_ins.trans hp1_ins.symm)
    · right
      push Not at hex
      let e := cyclicRevEquiv (r + 1) M
      let x' := e.symm x
      have hi_cw_le : i.val < (cyclicWord (r + 1) M).length + 1 :=
        Nat.lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlen_eq)
      let i_rev : Fin ((cyclicWord (r + 1) M).length + 1) :=
        ⟨(cyclicWord (r + 1) M).length - i.val, by omega⟩
      have hirev_le : i_rev.val ≤ x'.val := by
        by_contra hgt
        have hlt_x' : x'.val < (cyclicWord (r + 1) M).length - i.val := Nat.lt_of_not_ge hgt
        have hs'_len_pos : 0 < (cyclicWord (r + 1) M).length := by omega
        have hp_lt_cw :
            (cyclicWord (r + 1) M).length - 1 - x'.val < (cyclicWord (r + 1) M).length := by
          omega
        have hp_lt : (cyclicWord (r + 1) M).length - 1 - x'.val <
            (greedyCyclicExpandedWord u).length := Nat.lt_of_lt_of_eq hp_lt_cw hlen_eq.symm
        have hp_mod : ((cyclicWord (r + 1) M).length - 1 - x'.val) % (r + 1) = x.val := by
          have hrev_at : (cyclicWord (r + 1) M).reverse[x'.val]? =
              ((cyclicWord (r + 1) M).map e)[x'.val]? :=
            congrArg (·[x'.val]?) (reverse_cyclicWord_eq_map (r + 1) M)
          have hx'_lt_rev : x'.val < (cyclicWord (r + 1) M).reverse.length := by
            rw [List.length_reverse]; exact lt_of_lt_of_le hlt_x' (Nat.sub_le _ _)
          have hx'_lt_map : x'.val < ((cyclicWord (r + 1) M).map e).length := by
            rw [List.length_map]; exact lt_of_lt_of_le hlt_x' (Nat.sub_le _ _)
          rw [List.getElem?_eq_getElem hx'_lt_rev, List.getElem?_eq_getElem hx'_lt_map,
            List.getElem_reverse, List.getElem_map,
            getElem_cyclicWord, getElem_cyclicWord] at hrev_at
          have hval := Option.some.inj hrev_at
          have hx'_eq : (⟨x'.val % (r + 1), Nat.mod_lt x'.val (Nat.succ_pos r)⟩ : Fin (r + 1)) =
              x' := Fin.ext (Nat.mod_eq_of_lt x'.isLt)
          rw [hx'_eq, e.apply_symm_apply] at hval
          exact congrArg Fin.val hval
        have hpi := hex ((cyclicWord (r + 1) M).length - 1 - x'.val) hp_lt hp_mod
        omega
      have hcons := containsSeqCopy_insertAt_expanded_of_le (u := u.reverse)
        (distinctLetterCount_reverse u).symm (greedyCyclicLength_reverse u).symm
        (reverse_length_ge_two hu) (reverse_head_eq_of_last_eq hu hlast) i_rev x' hirev_le
      have hmap : ContainsSeqCopy ((insertAt (cyclicWord (r + 1) M) i_rev x').map e) u.reverse :=
        (containsSeqCopy_map_of_injOn (fun _ _ _ _ h ↦ e.injective h)).mpr hcons
      have hrev_ins : (insertAt (cyclicWord (r + 1) M) i_rev x').map e =
          (insertAt (greedyCyclicExpandedWord u) i x).reverse := by
        rw [insertAt_def, insertAt_def, List.map_append, List.map_cons, e.apply_symm_apply,
          List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
        have hdrop_eq : (greedyCyclicExpandedWord u).drop i.val =
            (cyclicWord (r + 1) M).drop i.val := congrArg (List.drop i.val) hs'_eq
        have htake_eq : (greedyCyclicExpandedWord u).take i.val =
            (cyclicWord (r + 1) M).take i.val := congrArg (List.take i.val) hs'_eq
        have h1 : ((cyclicWord (r + 1) M).take i_rev.val).map e =
            ((greedyCyclicExpandedWord u).drop i.val).reverse := by
          rw [hdrop_eq, List.map_take, ← reverse_cyclicWord_eq_map (r + 1) M, List.reverse_drop]
        have h2 : ((cyclicWord (r + 1) M).drop i_rev.val).map e =
            ((greedyCyclicExpandedWord u).take i.val).reverse := by
          rw [htake_eq, List.map_drop, ← reverse_cyclicWord_eq_map (r + 1) M, List.reverse_take]
        rw [h1, h2]
      rw [hrev_ins, containsSeqCopy_reverse_iff] at hmap
      exact hmap

end Combinatorics.SequenceSaturation
