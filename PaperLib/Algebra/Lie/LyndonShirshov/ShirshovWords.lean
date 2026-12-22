module

public import PaperLib.Algebra.Lie.LyndonShirshov.ShirshovOrder
public import Mathlib.Algebra.Free

import Mathlib.Data.List.Chain

/-!
# Non-Associative Lyndon–Shirshov Words, CFL Factorization, and Shirshov's Lemma

Word-combinatorial bracketing, Chen–Fox–Lyndon factorization, and Shirshov's special bracketing
lemma for free Lie algebras over a linearly ordered alphabet `X`:

1. **Non-associative Lyndon–Shirshov words (`FreeMagma.IsNLSW`) & `FreeMonoid.stdBracket`**:
   `FreeMagma.yield`, `FreeMagma.IsNLSW`, `IsNLSW.right_lt_left`, computable `stdBracket`,
   `isNLSW_stdBracket`, and `eq_stdBracket_of_isNLSW`.
2. **CFL factorization & Shirshov's Lemma**: `FreeMonoid.cflFactor` (`prod_cflFactor`,
   `isChain_cflFactor`, `cflFactor_unique`, `cflFactor_prefix_isALSW`) and
   `FreeMonoid.shirshovSpecialCtx` (`ctxYield_shirshovSpecialCtx`,
   `isShirshovCtx_shirshovSpecialCtx`, `yield_shirshovSpecialBracket`).

## Main declarations

- `FreeMagma.yield`, `FreeMagma.IsNLSW`, `FreeMagma.IsNLSW.right_lt_left`,
  `FreeMonoid.stdBracket`, `FreeMonoid.isNLSW_stdBracket`, `FreeMonoid.eq_stdBracket_of_isNLSW`.
- `FreeMonoid.cflFactor`, `FreeMonoid.prod_cflFactor`, `FreeMonoid.isChain_cflFactor`,
  `FreeMonoid.cflFactor_unique`, `FreeMonoid.cflFactor_prefix_isALSW`.
- `FreeMonoid.plugCtx`, `FreeMonoid.ctxYield`, `FreeMonoid.IsShirshovCtx`,
  `FreeMonoid.shirshovSpecialCtx`, `FreeMonoid.shirshovSpecialBracket`,
  `FreeMonoid.ctxYield_shirshovSpecialCtx`, `FreeMonoid.isShirshovCtx_shirshovSpecialCtx`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

/-! ### Non-associative Lyndon–Shirshov words (`FreeMagma.IsNLSW`) and standard bracketing -/

namespace FreeMagma

section YieldAndNLSW

variable {X : Type*}

/-- Associative yield (forgetting parentheses) of `t : FreeMagma X`. -/
def yield : FreeMagma X → FreeMonoid X
  | .of x => FreeMonoid.of x
  | .mul u v => yield u * yield v

@[simp] lemma yield_of (x : X) : (of x).yield = FreeMonoid.of x := rfl

@[simp] lemma yield_mul (u v : FreeMagma X) : (u * v).yield = u.yield * v.yield := rfl

@[simp] lemma yield_ne_one (t : FreeMagma X) : t.yield ≠ 1 := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp
  | ih2 u v ihu _ =>
    intro h; have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
    have := List.length_pos_of_ne_nil (by simpa [FreeMonoid.ext_iff] using ihu)
    simp only [yield_mul, FreeMonoid.toList_mul, FreeMonoid.toList_one, List.length_append,
      List.length_nil] at *; omega

lemma yield_length_pos (t : FreeMagma X) : 0 < t.yield.toList.length :=
  List.length_pos_of_ne_nil (by simpa [FreeMonoid.ext_iff] using t.yield_ne_one)

section LinearOrder

variable [LinearOrder X]

/-- `IsNLSW t` holds iff `t.yield` is ALSW, subtrees are `IsNLSW`, and whenever `t = (l₁ * l₂) * r`,
`l₂.yield ≤ r.yield` in `ShirshovLex`. -/
def IsNLSW : FreeMagma X → Prop
  | .of _ => True
  | .mul l r => FreeMonoid.IsALSW (l.yield * r.yield) ∧ IsNLSW l ∧ IsNLSW r ∧
      (∀ l₁ l₂, l = l₁ * l₂ → FreeMonoid.toShirshovLex l₂.yield ≤ FreeMonoid.toShirshovLex r.yield)

lemma isNLSW_def (t : FreeMagma X) :
    IsNLSW t = FreeMagma.rec (fun _ ↦ True)
      (fun l r _ _ ↦ FreeMonoid.IsALSW (l.yield * r.yield) ∧ IsNLSW l ∧ IsNLSW r ∧
        (∀ l₁ l₂, l = l₁ * l₂ →
          FreeMonoid.toShirshovLex l₂.yield ≤ FreeMonoid.toShirshovLex r.yield))
      t := by
  cases t <;> rfl

@[simp] lemma isNLSW_of (x : X) : IsNLSW (of x) := trivial

lemma isNLSW_mul_of (x : X) (r : FreeMagma X) :
    IsNLSW (of x * r) ↔ FreeMonoid.IsALSW (FreeMonoid.of x * r.yield) ∧ IsNLSW r := by
  change (FreeMonoid.IsALSW ((of x).yield * r.yield) ∧ IsNLSW (of x) ∧ IsNLSW r ∧
    ∀ l₁ l₂, of x = l₁ * l₂ → _) ↔ _
  simp only [yield_of, isNLSW_of, true_and]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ _ h ↦ by cases h⟩⟩

lemma isNLSW_mul_mul (l₁ l₂ r : FreeMagma X) :
    IsNLSW ((l₁ * l₂) * r) ↔
      FreeMonoid.IsALSW ((l₁ * l₂).yield * r.yield) ∧ IsNLSW (l₁ * l₂) ∧ IsNLSW r ∧
        FreeMonoid.toShirshovLex l₂.yield ≤ FreeMonoid.toShirshovLex r.yield := by
  change (FreeMonoid.IsALSW ((l₁ * l₂).yield * r.yield) ∧ IsNLSW (l₁ * l₂) ∧ IsNLSW r ∧
    ∀ a b, l₁ * l₂ = a * b → _) ↔ _
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4 l₁ l₂ rfl⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun a b hab ↦ by cases hab; exact h4⟩⟩

/-- Decidability of `FreeMagma.IsNLSW` over a linearly ordered alphabet `X`. -/
instance instDecidablePredIsNLSW : DecidablePred (IsNLSW (X := X))
  | .of x => isTrue (isNLSW_of x)
  | .mul l r =>
    have _hl : Decidable (IsNLSW l) := instDecidablePredIsNLSW l
    have _hr : Decidable (IsNLSW r) := instDecidablePredIsNLSW r
    match l with
    | .of x => decidable_of_iff' _ (isNLSW_mul_of x r)
    | .mul l₁ l₂ => decidable_of_iff' _ (isNLSW_mul_mul l₁ l₂ r)

lemma IsNLSW.isALSW {t : FreeMagma X} (ht : IsNLSW t) : FreeMonoid.IsALSW t.yield := by
  cases t with | of x => exact FreeMonoid.isALSW_of x | mul _ _ => exact ht.1

lemma IsNLSW.left {l r : FreeMagma X} (ht : IsNLSW (l * r)) : IsNLSW l := ht.2.1

lemma IsNLSW.right {l r : FreeMagma X} (ht : IsNLSW (l * r)) : IsNLSW r := ht.2.2.1

lemma IsNLSW.le_of_mul_left {l₁ l₂ r : FreeMagma X} (ht : IsNLSW ((l₁ * l₂) * r)) :
    FreeMonoid.toShirshovLex l₂.yield ≤ FreeMonoid.toShirshovLex r.yield :=
  (isNLSW_mul_mul l₁ l₂ r).mp ht |>.2.2.2

/-- Every composite `l * r` satisfying `IsNLSW` obeys `r.yield < l.yield` in `ShirshovLex`. -/
theorem IsNLSW.right_lt_left {l r : FreeMagma X} (ht : IsNLSW (l * r)) :
    FreeMonoid.toShirshovLex r.yield < FreeMonoid.toShirshovLex l.yield := by
  by_contra! hle
  have hal : FreeMonoid.IsALSW (l.yield * r.yield) := ht.isALSW
  rcases hle.eq_or_lt with heq | hlt
  · have hl_eq := FreeMonoid.toShirshovLex.injective heq
    have hbf := hal.isBifixFree; rw [List.isBifixFree_iff] at hbf
    exact hbf l.yield.toList (List.isProperBifix_iff.mpr
      ⟨by simpa [FreeMonoid.ext_iff] using l.yield_ne_one,
      by have := r.yield_length_pos; simp only [FreeMonoid.toList_mul, List.length_append]; omega,
      ⟨r.yield.toList, by simp⟩, ⟨l.yield.toList, by simp [hl_eq]⟩⟩)
  · rcases FreeMonoid.shirshovLex_lt_iff_prefix_or_diff.mp hlt with ⟨w, _, hlr⟩ |
        ⟨p, u', v', x, y, hxy, hl_eq, hr_eq⟩
    · have hbf := hal.isBifixFree; rw [List.isBifixFree_iff] at hbf
      exact hbf r.yield.toList (List.isProperBifix_iff.mpr
        ⟨by simpa [FreeMonoid.ext_iff] using r.yield_ne_one,
        by have := l.yield_length_pos; simp only [FreeMonoid.toList_mul, List.length_append]; omega,
        ⟨w.toList ++ r.yield.toList, by simp [hlr]⟩, ⟨l.yield.toList, by simp⟩⟩)
    · have hlt2 : FreeMonoid.toShirshovLex (l.yield * r.yield) <
          FreeMonoid.toShirshovLex r.yield := by
        calc FreeMonoid.toShirshovLex (l.yield * r.yield)
            = FreeMonoid.toShirshovLex (p * FreeMonoid.of x * (u' * r.yield)) := by
              rw [hl_eq, mul_assoc]
          _ < FreeMonoid.toShirshovLex (p * FreeMonoid.of y * v') :=
              FreeMonoid.shirshovLex_lt_of_prefix_diff p hxy _ _
          _ = FreeMonoid.toShirshovLex r.yield := by rw [hr_eq]
      exact lt_asymm (hal.lt_self_of_suffix l.yield_ne_one r.yield_ne_one rfl) hlt2

end LinearOrder

end YieldAndNLSW

end FreeMagma

namespace FreeMonoid

section StandardBracketing

variable {X : Type*} [LinearOrder X]

/-- Fuel-bounded search for the smallest index `k` (`start ≤ k < l.length`) where
`ofList (l.drop k)` is ALSW. -/
def findFirstALSWIdxAux (l : List X) : ℕ → ℕ → ℕ
  | 0, _ => l.length - 1
  | fuel + 1, k => if k + 1 < l.length then
      if IsALSW (ofList (l.drop k)) then k else findFirstALSWIdxAux l fuel (k + 1)
    else l.length - 1

/-- Index of the longest proper ALSW suffix of `w : FreeMonoid X`. -/
def longestALSWProperSuffixIdx (w : FreeMonoid X) : ℕ :=
  findFirstALSWIdxAux w.toList w.toList.length 1

private lemma findFirstALSWIdxAux_spec (l : List X) :
    ∀ fuel k : ℕ, 1 ≤ k → k < l.length → l.length - k ≤ fuel →
      k ≤ findFirstALSWIdxAux l fuel k ∧ findFirstALSWIdxAux l fuel k < l.length ∧
        IsALSW (ofList (l.drop (findFirstALSWIdxAux l fuel k))) ∧
        (∀ j, k ≤ j → j < l.length → IsALSW (ofList (l.drop j)) →
          findFirstALSWIdxAux l fuel k ≤ j)
  | 0, _, _, _, _ => False.elim (by omega)
  | fuel + 1, k, hk1, hk, hle => by
    simp only [findFirstALSWIdxAux]
    split_ifs with hlt hal
    · exact ⟨le_rfl, hk, hal, fun _ hj _ _ ↦ hj⟩
    · have ih := findFirstALSWIdxAux_spec l fuel (k + 1) (by omega) hlt (by omega)
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j hj1 hj2 hj_al ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact False.elim (hal hj_al)
      · exact ih.2.2.2 j hgt hj2 hj_al
    · have hk_eq : k = l.length - 1 := by omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (l.drop (l.length - 1)).length = 1 by
        simp only [List.length_drop]; omega)
      exact ⟨by omega, by omega, by rw [ha, ofList_singleton]; exact isALSW_of a, fun _ _ _ _ ↦ by
        omega⟩

private lemma longestALSWProperSuffixIdx_spec (w : FreeMonoid X) (hw : 1 < w.toList.length) :
    1 ≤ longestALSWProperSuffixIdx w ∧ longestALSWProperSuffixIdx w < w.toList.length ∧
      IsALSW (ofList (w.toList.drop (longestALSWProperSuffixIdx w))) ∧
      (∀ j, 1 ≤ j → j < w.toList.length → IsALSW (ofList (w.toList.drop j)) →
        longestALSWProperSuffixIdx w ≤ j) :=
  findFirstALSWIdxAux_spec w.toList w.toList.length 1 le_rfl hw (by omega)

/-- Fuel-bounded computable helper for `FreeMonoid.stdBracket`. -/
def stdBracketAux : ℕ → FreeMonoid X → FreeMagma X → FreeMagma X
  | 0, _, fallback => fallback
  | fuel + 1, w, fallback =>
    match w.toList with
    | [] => fallback
    | [x] => FreeMagma.of x
    | _ :: _ :: _ =>
      let k := longestALSWProperSuffixIdx w
      stdBracketAux fuel (ofList (w.toList.take k)) fallback *
        stdBracketAux fuel (ofList (w.toList.drop k)) fallback

/-- Standard Chen–Fox–Lyndon–Shirshov bracketing `[w]` of a nonempty word `w : FreeMonoid X`. -/
def stdBracket (w : FreeMonoid X) (hw : w ≠ 1) : FreeMagma X :=
  stdBracketAux w.toList.length w
    (FreeMagma.of (w.toList.head (by simpa [FreeMonoid.ext_iff] using hw)))

lemma stdBracket_def (w : FreeMonoid X) (hw : w ≠ 1) :
    stdBracket w hw = stdBracketAux w.toList.length w
      (FreeMagma.of (w.toList.head (by simpa [FreeMonoid.ext_iff] using hw))) := rfl

private lemma stdBracketAux_eq_of_le :
    ∀ {n₁ n₂ : ℕ} {w : FreeMonoid X}, w ≠ 1 →
      w.toList.length ≤ n₁ → w.toList.length ≤ n₂ →
      ∀ fb₁ fb₂ : FreeMagma X, stdBracketAux n₁ w fb₁ = stdBracketAux n₂ w fb₂
  | 0, _, _, hw, _, _, _, _ => False.elim (by have := ne_one_iff_length_pos.mp hw; omega)
  | _ + 1, 0, _, hw, _, _, _, _ => False.elim (by have := ne_one_iff_length_pos.mp hw; omega)
  | n₁ + 1, n₂ + 1, w, hw, hn₁, hn₂, fb₁, fb₂ => by
    have hw_pos := ne_one_iff_length_pos.mp hw
    dsimp only [stdBracketAux]
    cases hlist : w.toList with
    | nil => simp [hlist] at hw_pos
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        dsimp only
        have hk := longestALSWProperSuffixIdx_spec w (by simp [hlist])
        set k := longestALSWProperSuffixIdx w
        have htk : (ofList (w.toList.take k)).toList.length = k := by
          simp only [List.length_take]; omega
        have hdk : (ofList (w.toList.drop k)).toList.length = w.toList.length - k := by
          simp only [List.length_drop]
        have h1_ne : ofList (w.toList.take k) ≠ 1 := ne_one_iff_length_pos.mpr (by omega)
        have hl1 := stdBracketAux_eq_of_le (n₁ := n₁) (n₂ := n₂) h1_ne (by omega) (by omega) fb₁
          fb₂
        have hl2 := stdBracketAux_eq_of_le (n₁ := n₁) (n₂ := n₂) hk.2.2.1.ne_one
          (by omega) (by omega) fb₁ fb₂
        simpa only [← hlist] using congrArg₂ (· * ·) hl1 hl2

private lemma stdBracket_congr {u v : FreeMonoid X} (hu : u ≠ 1) (hv : v ≠ 1) (h : u = v) :
    stdBracket u hu = stdBracket v hv := by subst h; rfl

@[simp] lemma stdBracket_of (x : X) : stdBracket (of x) (of_ne_one x) = FreeMagma.of x := by
  simp [stdBracket, stdBracketAux]

private lemma stdBracketAux_succ_of_length_gt_one {w : FreeMonoid X} (hlen : 1 < w.toList.length)
    (n : ℕ) (fb : FreeMagma X) :
    stdBracketAux (n + 1) w fb =
      stdBracketAux n (ofList (w.toList.take (longestALSWProperSuffixIdx w))) fb *
      stdBracketAux n (ofList (w.toList.drop (longestALSWProperSuffixIdx w))) fb := by
  dsimp only [stdBracketAux]
  rcases hxy : w.toList with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp_all

private lemma stdBracket_of_length_gt_one {w : FreeMonoid X} (hw : w ≠ 1)
    (hlen : 1 < w.toList.length) :
    let k := longestALSWProperSuffixIdx w
    have hk := longestALSWProperSuffixIdx_spec w hlen
    stdBracket w hw =
      stdBracket (ofList (w.toList.take k)) (ne_one_iff_length_pos.mpr (by
        simp only [List.length_take]; omega)) *
      stdBracket (ofList (w.toList.drop k)) hk.2.2.1.ne_one := by
  have hk := longestALSWProperSuffixIdx_spec w hlen
  have htake_ne : ofList (w.toList.take (longestALSWProperSuffixIdx w)) ≠ 1 :=
    ne_one_iff_length_pos.mpr (by simp only [List.length_take]; omega)
  have htk : (ofList (w.toList.take (longestALSWProperSuffixIdx w))).toList.length ≤
      w.toList.length - 1 := by simp only [List.length_take]; omega
  have hdk : (ofList (w.toList.drop (longestALSWProperSuffixIdx w))).toList.length ≤
      w.toList.length - 1 := by simp only [List.length_drop]; omega
  dsimp only
  calc stdBracket w hw
      = stdBracketAux (w.toList.length - 1 + 1) w
          (FreeMagma.of (w.toList.head (by simpa [FreeMonoid.ext_iff] using hw))) :=
        stdBracketAux_eq_of_le hw le_rfl (by omega) _ _
    _ = stdBracketAux (w.toList.length - 1)
          (ofList (w.toList.take (longestALSWProperSuffixIdx w)))
          (FreeMagma.of (w.toList.head (by simpa [FreeMonoid.ext_iff] using hw))) *
        stdBracketAux (w.toList.length - 1)
          (ofList (w.toList.drop (longestALSWProperSuffixIdx w)))
          (FreeMagma.of (w.toList.head (by simpa [FreeMonoid.ext_iff] using hw))) :=
        stdBracketAux_succ_of_length_gt_one hlen _ _
    _ = stdBracket (ofList (w.toList.take (longestALSWProperSuffixIdx w))) htake_ne *
          stdBracket (ofList (w.toList.drop (longestALSWProperSuffixIdx w))) hk.2.2.1.ne_one := by
        simp only [stdBracket_def]
        exact congrArg₂ (· * ·) (stdBracketAux_eq_of_le htake_ne htk le_rfl _ _)
          (stdBracketAux_eq_of_le hk.2.2.1.ne_one hdk le_rfl _ _)

/-- The associative yield of `stdBracket w hw` equals `w`. -/
@[simp] theorem yield_stdBracket {w : FreeMonoid X} (hw : w ≠ 1) : (stdBracket w hw).yield = w := by
  have hmain : ∀ n (w : FreeMonoid X) (hw : w ≠ 1),
      w.toList.length ≤ n → (stdBracket w hw).yield = w := by
    intro n; induction n with
    | zero => intro w hw hle; exfalso; have := ne_one_iff_length_pos.mp hw; omega
    | succ n ih =>
      intro w hw hle
      by_cases hlen : w.toList.length ≤ 1
      · have hpos := ne_one_iff_length_pos.mp hw
        have h1 : w.toList.length = 1 := by omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
        have hw_eq : w = of x := FreeMonoid.ext (by simp [hx]); subst hw_eq; simp
      · have hgt : 1 < w.toList.length := Nat.lt_of_not_ge hlen
        rw [stdBracket_of_length_gt_one hw hgt, FreeMagma.yield_mul]
        have hk := longestALSWProperSuffixIdx_spec w hgt
        rw [ih _ _ (by simp only [List.length_take]; omega),
          ih _ _ (by simp only [List.length_drop]; omega)]
        exact FreeMonoid.ext (by simp)
  exact hmain w.toList.length w hw le_rfl

private lemma isALSW_left_of_longest_suffix {w u v : FreeMonoid X} (hw : IsALSW w)
    (hu : u ≠ 1) (hv : IsALSW v) (huv : w = u * v)
    (hmax : ∀ s : FreeMonoid X, s.toList <:+ w.toList → IsALSW s →
      s.toList.length < w.toList.length → s.toList.length ≤ v.toList.length) : IsALSW u := by
  refine isALSW_iff_lt_suffix.mpr ⟨hu, fun u₁ u₂ hu₁ hu₂ hu_eq ↦ ?_⟩
  by_contra! hle
  have hu₁_pos := ne_one_iff_length_pos.mp hu₁
  have hne : u ≠ u₂ := fun heq ↦ by
    have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (heq.symm.trans hu_eq)
    simp only [toList_mul, List.length_append] at this; omega
  have hlt : toShirshovLex u < toShirshovLex u₂ := lt_of_le_of_ne hle hne
  by_cases hpref : u₂.toList <+: u.toList
  · rcases hpref with ⟨c, hc⟩
    have hc_ne : ofList c ≠ 1 := fun h0 ↦ by
      have hnil : c = [] := by simpa [FreeMonoid.ext_iff] using h0
      rw [hnil, List.append_nil] at hc; exact hne (FreeMonoid.ext hc.symm)
    have hc_len : 0 < c.length := by simpa using ne_one_iff_length_pos.mp hc_ne
    have hu_c : u = u₂ * ofList c := FreeMonoid.ext (by simpa using hc.symm)
    have hlt_cv : toShirshovLex v < toShirshovLex (ofList c * v) := by
      have hsuff := hw.lt_self_of_suffix hu₁ (mul_ne_one_right hv.ne_one)
        (by rw [huv, hu_eq]; exact mul_assoc _ _ _)
      rwa [huv, hu_c, mul_assoc, toShirshovLex_mul_lt_mul_left_iff] at hsuff
    set cv := ofList c * v
    let S : Finset ℕ := Finset.Ioc v.toList.length cv.toList.length
    have hcv_len : cv.toList.length = c.length + v.toList.length := by simp [cv]
    have hS_ne : S.Nonempty := ⟨cv.toList.length, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
    let sufOf : ℕ → FreeMonoid X := fun m ↦ ofList (cv.toList.drop (cv.toList.length - m))
    rcases Finset.exists_max_image S (fun m ↦ toShirshovLex (sufOf m)) hS_ne with
      ⟨m₀, hm₀, hm₀_max⟩
    have hm₀_bounds := Finset.mem_Ioc.mp hm₀
    let s := sufOf m₀
    have hs_len : s.toList.length = m₀ := by simp only [s, sufOf, List.length_drop]; omega
    have hs_suff_cv : s.toList <:+ cv.toList := List.drop_suffix _ _
    have hs_ge_cv : toShirshovLex cv ≤ toShirshovLex s := by
      have hcv_eq : sufOf cv.toList.length = cv := by simp [sufOf]
      simpa [hcv_eq] using hm₀_max cv.toList.length (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have hs_al : IsALSW s := by
      refine isALSW_iff_lt_suffix.mpr ⟨ne_one_iff_length_pos.mpr (by omega), fun a t ha ht hst ↦ ?_⟩
      have := ne_one_iff_length_pos.mp ha
      have ht_len_lt : t.toList.length < s.toList.length := by
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hst
        simp only [toList_mul, List.length_append] at this; omega
      have ht_suff_cv : t.toList <:+ cv.toList :=
        (show t.toList <:+ s.toList from ⟨a.toList, by simp [hst]⟩).trans hs_suff_cv
      rcases le_or_gt t.toList.length v.toList.length with htv | htv
      · rcases ht_suff_cv with ⟨q, hq⟩
        have hq' : ofList q * t = ofList c * v := FreeMonoid.ext (by simpa [cv] using hq)
        have hql : q.length + t.toList.length = c.length + v.toList.length := by
          have := congrArg List.length hq; simp only [cv, toList_mul, List.length_append] at this
          omega
        obtain ⟨b, _, hv_eq⟩ := split_of_mul_eq_mul_le hq'.symm (show (ofList c).toList.length ≤
          (ofList q).toList.length by simp; omega)
        have ht_le_v : toShirshovLex t ≤ toShirshovLex v := by
          rcases eq_or_lt_of_le htv with heq | hltv
          · rw [eq_of_eq_mul_of_length_eq hv_eq heq.symm]
          · have hb_ne : b ≠ 1 := ne_one_iff_length_pos.mpr (by
              have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hv_eq
              simp only [toList_mul, List.length_append] at this; omega)
            exact (hv.lt_self_of_suffix hb_ne ht hv_eq).le
        exact ht_le_v.trans_lt (hlt_cv.trans_le hs_ge_cv)
      · have ht_mem : t.toList.length ∈ S := Finset.mem_Ioc.mpr ⟨htv, ht_suff_cv.length_le⟩
        have ht_eq_suf : sufOf t.toList.length = t := by
          apply FreeMonoid.ext; rcases ht_suff_cv with ⟨q, hq⟩
          simp only [sufOf, ← hq, List.length_append, Nat.add_sub_cancel]; exact List.drop_left
        refine lt_of_le_of_ne (by simpa [ht_eq_suf] using hm₀_max t.toList.length ht_mem)
          fun heq ↦ ?_
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (toShirshovLex.injective heq)
        omega
    have hw_cv : w = u₂ * cv := by rw [huv, hu_c, mul_assoc]
    have hu₂_pos := ne_one_iff_length_pos.mp hu₂
    have hs_lt_w : s.toList.length < w.toList.length := by
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw_cv
      simp only [toList_mul, List.length_append] at this; omega
    have := hmax s (hs_suff_cv.trans ⟨u₂.toList, by simp [hw_cv]⟩) hs_al hs_lt_w; omega
  · have hsh := shirshovLex_mul_lt_mul_right_of_not_prefix hlt hpref v v
    have hsuff := hw.lt_self_of_suffix hu₁ (mul_ne_one_right hv.ne_one)
      (by rw [huv, hu_eq]; exact mul_assoc _ _ _)
    rw [← huv] at hsh; exact lt_asymm hsuff hsh

/-- The standard bracketing `stdBracket w hw.ne_one` of an ALSW `w` is an `IsNLSW`. -/
theorem isNLSW_stdBracket {w : FreeMonoid X} (hw : IsALSW w) :
    (stdBracket w hw.ne_one).IsNLSW := by
  have hmain : ∀ n (w : FreeMonoid X) (hw : IsALSW w),
      w.toList.length ≤ n → (stdBracket w hw.ne_one).IsNLSW := by
    intro n; induction n with
    | zero => intro w hw hle; exfalso; have := hw.length_pos; omega
    | succ n ih =>
      intro w hw hle
      by_cases hlen : w.toList.length ≤ 1
      · have hpos := hw.length_pos
        have h1 : w.toList.length = 1 := by omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
        have hw_eq : w = of x := FreeMonoid.ext (by simp [hx]); subst hw_eq; simp
      · have hgt : 1 < w.toList.length := Nat.lt_of_not_ge hlen
        rw [stdBracket_of_length_gt_one hw.ne_one hgt]
        set k := longestALSWProperSuffixIdx w
        have hk := longestALSWProperSuffixIdx_spec w hgt
        set u := ofList (w.toList.take k); set v := ofList (w.toList.drop k)
        have hu_ne : u ≠ 1 := ne_one_iff_length_pos.mpr (by
          simp only [u, List.length_take]; omega)
        have hv_al : IsALSW v := hk.2.2.1
        have hwuv : w = u * v := FreeMonoid.ext (by simp [u, v])
        have hmax : ∀ s : FreeMonoid X, s.toList <:+ w.toList → IsALSW s →
            s.toList.length < w.toList.length → s.toList.length ≤ v.toList.length := by
          intro s hsuff hsal hslt
          have := hsal.length_pos; set j := w.toList.length - s.toList.length
          have hs_eq : ofList (w.toList.drop j) = s := by
            apply FreeMonoid.ext; rcases hsuff with ⟨p, hp⟩
            have hp_len : p.length = j := by
              have := congrArg List.length hp; simp only [List.length_append] at this; omega
            rw [toList_ofList, ← hp, ← hp_len, List.drop_left]
          have hk_le := hk.2.2.2 j (by omega) (by omega) (hs_eq ▸ hsal)
          have hv_len : v.toList.length = w.toList.length - k := by simp [v]
          omega
        have hu_al := isALSW_left_of_longest_suffix hw hu_ne hv_al hwuv hmax
        have ih_u := ih u hu_al (by simp only [u, List.length_take]; omega)
        have ih_v := ih v hv_al (by simp only [v, List.length_drop]; omega)
        refine ⟨?_, ih_u, ih_v, fun l₁ l₂ hl_eq ↦ ?_⟩
        · rw [yield_stdBracket, yield_stdBracket]; rwa [← hwuv]
        · by_contra! hlt; rw [yield_stdBracket] at hlt
          have hl₂_al : IsALSW l₂.yield := (hl_eq ▸ ih_u).right.isALSW
          have hu_yield : u = l₁.yield * l₂.yield := by
            simpa only [yield_stdBracket, FreeMagma.yield_mul] using congrArg FreeMagma.yield hl_eq
          have hle_max := hmax (l₂.yield * v)
            ⟨l₁.yield.toList, by simp [hwuv, hu_yield, List.append_assoc]⟩
            (isALSW_mul_of_lt hl₂_al hv_al hlt)
            (by have := l₁.yield_length_pos; simp only [hwuv, hu_yield, toList_mul,
              List.length_append]; omega)
          have := l₂.yield_length_pos; simp only [toList_mul, List.length_append] at hle_max; omega
  exact hmain w.toList.length w hw le_rfl

private lemma not_exists_longer_alsw_suffix :
    ∀ (l : FreeMagma X), l.IsNLSW → ∀ (p t r : FreeMonoid X),
      p ≠ 1 → r ≠ 1 → p.toList <:+ l.yield.toList → p.toList.length < l.yield.toList.length →
      (∀ l₁ l₂, l = l₁ * l₂ → toShirshovLex l₂.yield ≤ toShirshovLex r) →
      IsALSW (p * t * r) → False
  | .of _, _, p, _, _, hp, _, _, hp_len, _, _ => by
    have := ne_one_iff_length_pos.mp hp
    simp only [FreeMagma.yield_of, toList_of, List.length_singleton] at hp_len; omega
  | .mul l₁ l₂, hl, p, t, r, hp, hr, hp_suff, hp_len, hbound, hs => by
    rw [FreeMagma.mul_eq] at hl hp_suff hp_len hbound
    have hl₂_le : toShirshovLex l₂.yield ≤ toShirshovLex r := hbound l₁ l₂ rfl
    rcases hp_suff with ⟨q, hq⟩
    have hq' : ofList q * p = l₁.yield * l₂.yield :=
      FreeMonoid.ext (by simpa [FreeMagma.yield_mul] using hq)
    have hq_len : q.length + p.toList.length = l₁.yield.toList.length + l₂.yield.toList.length := by
      have := congrArg List.length hq; simp only [FreeMagma.yield_mul, toList_mul,
        List.length_append] at this; omega
    rcases le_or_gt p.toList.length l₂.yield.toList.length with hple | hpgt
    · have hle_l₁q : l₁.yield.toList.length ≤ (ofList q).toList.length := by simp; omega
      obtain ⟨b, _, hl₂_eq⟩ := split_of_mul_eq_mul_le hq'.symm hle_l₁q
      have hs_lt_l₂ : toShirshovLex (p * t * r) < toShirshovLex l₂.yield := by
        rcases eq_or_lt_of_le hple with hpeq | hplt
        · have hl₂p := eq_of_eq_mul_of_length_eq hl₂_eq hpeq.symm
          calc toShirshovLex (p * t * r) = toShirshovLex (l₂.yield * (t * r)) := by
                rw [← hl₂p, mul_assoc]
            _ < toShirshovLex l₂.yield := toShirshovLex_mul_lt_left l₂.yield (mul_ne_one_right hr)
        · have hb_ne : b ≠ 1 := ne_one_iff_length_pos.mpr (by
            have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hl₂_eq
            simp only [toList_mul, List.length_append] at this; omega)
          have hnp : ¬ l₂.yield.toList <+: p.toList := fun hpref ↦ by
            have := hpref.length_le; omega
          simpa only [mul_one, mul_assoc] using shirshovLex_mul_lt_mul_right_of_not_prefix
            (hl.right.isALSW.lt_self_of_suffix hb_ne hp hl₂_eq) hnp (t * r) 1
      exact lt_asymm (hs.lt_self_of_suffix (mul_ne_one_left hp) hr rfl) (hs_lt_l₂.trans_le hl₂_le)
    · have hle_ql₁ : (ofList q).toList.length ≤ l₁.yield.toList.length := by simp; omega
      obtain ⟨p₁, hl₁_eq, hp_eq⟩ := split_of_mul_eq_mul_le hq' hle_ql₁
      have hp₁_pos : 0 < p₁.toList.length := by
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hp_eq
        simp only [toList_mul, List.length_append] at this; omega
      have hq_pos : 0 < q.length := by
        simp only [FreeMagma.yield_mul, toList_mul, List.length_append] at hp_len; omega
      have hp₁_lt : p₁.toList.length < l₁.yield.toList.length := by
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hl₁_eq
        simp only [toList_mul, List.length_append] at this; omega
      refine not_exists_longer_alsw_suffix l₁ hl.left p₁ (l₂.yield * t) r
        (ne_one_iff_length_pos.mpr hp₁_pos) hr
        ⟨q, by simpa [toList_mul] using (congrArg toList hl₁_eq).symm⟩
        hp₁_lt (fun a b hab ↦ (hl.2.2.2 a b hab).trans hl₂_le)
        (by rw [← mul_assoc p₁ l₂.yield t, ← hp_eq]; exact hs)

/-- Uniqueness of the standard bracketing: every `IsNLSW` tree `t` equals
`stdBracket t.yield t.yield_ne_one`. -/
theorem eq_stdBracket_of_isNLSW {t : FreeMagma X} (ht : t.IsNLSW) :
    t = stdBracket t.yield t.yield_ne_one := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp
  | ih2 l r ihl ihr =>
    have hl_pos := l.yield_length_pos; have hr_pos := r.yield_length_pos
    have hgt : 1 < (l * r).yield.toList.length := by
      simp only [FreeMagma.yield_mul, toList_mul, List.length_append]; omega
    rw [stdBracket_of_length_gt_one (l * r).yield_ne_one hgt]
    set k := longestALSWProperSuffixIdx (l * r).yield
    have hk := longestALSWProperSuffixIdx_spec (l * r).yield hgt
    have hk_le : k ≤ l.yield.toList.length :=
      hk.2.2.2 l.yield.toList.length hl_pos (by
        simp only [FreeMagma.yield_mul, toList_mul, List.length_append]; omega)
        (by simpa only [FreeMagma.yield_mul, toList_mul, List.drop_left, ofList_toList] using
          ht.right.isALSW)
    have hk_ge : l.yield.toList.length ≤ k := by
      by_contra! hlt
      let p := ofList (l.yield.toList.drop k)
      have hp_ne : p ≠ 1 := ne_one_iff_length_pos.mpr (by simp only [p, List.length_drop]; omega)
      have hs_eq : ofList ((l * r).yield.toList.drop k) = p * 1 * r.yield := FreeMonoid.ext (by
        simp only [p, FreeMagma.yield_mul, toList_mul, mul_one]
        exact List.drop_append_of_le_length hlt.le)
      exact not_exists_longer_alsw_suffix l ht.left p 1 r.yield hp_ne r.yield_ne_one
        (List.drop_suffix _ _) (by simp only [p, List.length_drop]; omega)
        (fun l₁ l₂ hl_eq ↦ by subst hl_eq; exact ht.le_of_mul_left) (hs_eq ▸ hk.2.2.1)
    have hk_eq : k = l.yield.toList.length := le_antisymm hk_le hk_ge
    have hl_eq : ofList ((l * r).yield.toList.take k) = l.yield := FreeMonoid.ext (by simp [hk_eq])
    have hr_eq : ofList ((l * r).yield.toList.drop k) = r.yield := FreeMonoid.ext (by simp [hk_eq])
    congr 1
    · rw [stdBracket_congr _ l.yield_ne_one hl_eq]; exact ihl ht.left
    · rw [stdBracket_congr _ r.yield_ne_one hr_eq]; exact ihr ht.right

/-- Characterization of `FreeMagma.IsNLSW`. -/
theorem isNLSW_iff_eq_stdBracket {t : FreeMagma X} :
    t.IsNLSW ↔ IsALSW t.yield ∧ t = stdBracket t.yield t.yield_ne_one :=
  ⟨fun ht ↦ ⟨ht.isALSW, eq_stdBracket_of_isNLSW ht⟩, fun ⟨hal, heq⟩ ↦ heq ▸ isNLSW_stdBracket hal⟩

end StandardBracketing

/-! ### Chen–Fox–Lyndon longest-prefix factorization and Shirshov's Lemma -/

section CFLFactorization

variable {X : Type*} [LinearOrder X]

/-- Scans down from `n` for the largest `k ≤ n` (`1 ≤ k`) where `ofList (l.take k)` is ALSW. -/
def findLastALSWPrefixAux (l : List X) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if IsALSW (ofList (l.take (k + 1))) then k + 1 else findLastALSWPrefixAux l k

/-- Index of the longest ALSW prefix of `w : FreeMonoid X`. -/
def longestALSWPrefixIdx (w : FreeMonoid X) : ℕ :=
  findLastALSWPrefixAux w.toList w.toList.length

private lemma findLastALSWPrefixAux_spec {l : List X} (hl : l ≠ []) :
    ∀ n : ℕ, 1 ≤ n → n ≤ l.length →
      1 ≤ findLastALSWPrefixAux l n ∧ findLastALSWPrefixAux l n ≤ n ∧
        IsALSW (ofList (l.take (findLastALSWPrefixAux l n))) ∧
        (∀ j, 1 ≤ j → j ≤ n → IsALSW (ofList (l.take j)) → j ≤ findLastALSWPrefixAux l n)
  | 0, _, _ => False.elim (by omega)
  | n + 1, _, hn => by
    simp only [findLastALSWPrefixAux]
    split_ifs with hal
    · exact ⟨by omega, le_rfl, hal, fun _ _ hj _ ↦ hj⟩
    · rcases eq_or_lt_of_le (show 1 ≤ n + 1 by omega) with heq | hgt
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (l.take 1).length = 1 by
          simp only [List.length_take]; have := List.length_pos_of_ne_nil hl; omega)
        have hn0 : n = 0 := by omega
        subst hn0; exact False.elim (hal (by rw [ha, ofList_singleton]; exact isALSW_of a))
      · have ih := findLastALSWPrefixAux_spec hl n (by omega) (by omega)
        refine ⟨ih.1, by omega, ih.2.2.1, fun j hj1 hj2 hj_al ↦ ?_⟩
        rcases eq_or_lt_of_le hj2 with rfl | hjlt
        · exact False.elim (hal hj_al)
        · exact ih.2.2.2 j hj1 (by omega) hj_al

private lemma longestALSWPrefixIdx_spec {w : FreeMonoid X} (hw : w ≠ 1) :
    1 ≤ longestALSWPrefixIdx w ∧ longestALSWPrefixIdx w ≤ w.toList.length ∧
      IsALSW (ofList (w.toList.take (longestALSWPrefixIdx w))) ∧
      (∀ j, 1 ≤ j → j ≤ w.toList.length → IsALSW (ofList (w.toList.take j)) →
        j ≤ longestALSWPrefixIdx w) :=
  findLastALSWPrefixAux_spec (by simpa [FreeMonoid.ext_iff] using hw) w.toList.length
    (ne_one_iff_length_pos.mp hw) le_rfl

/-- Fuel-bounded computable helper for `FreeMonoid.cflFactor`. -/
def cflFactorAux : ℕ → FreeMonoid X → List (FreeMonoid X)
  | 0, _ => []
  | fuel + 1, w => if w = 1 then []
    else let k := longestALSWPrefixIdx w
      ofList (w.toList.take k) :: cflFactorAux fuel (ofList (w.toList.drop k))

/-- Chen–Fox–Lyndon longest-prefix factorization `cflFactor w` into a `ShirshovLex`-nondecreasing
list of ALSW factors. -/
def cflFactor (w : FreeMonoid X) : List (FreeMonoid X) :=
  cflFactorAux w.toList.length w

private lemma cflFactorAux_eq_of_le :
    ∀ {n₁ n₂ : ℕ} {w : FreeMonoid X},
      w.toList.length ≤ n₁ → w.toList.length ≤ n₂ → cflFactorAux n₁ w = cflFactorAux n₂ w
  | 0, n₂, w, hn₁, _ => by
    have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst hw; cases n₂ <;> simp [cflFactorAux]
  | _ + 1, 0, w, _, hn₂ => by
    have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst hw; simp [cflFactorAux]
  | n₁ + 1, n₂ + 1, w, hn₁, hn₂ => by
    simp only [cflFactorAux]
    split_ifs with hw
    · rfl
    · have hk := longestALSWPrefixIdx_spec hw
      congr 1; exact cflFactorAux_eq_of_le (by simp only [List.length_drop]; omega)
        (by simp only [List.length_drop]; omega)

@[simp] lemma cflFactor_one : cflFactor (1 : FreeMonoid X) = [] := by
  simp [cflFactor, cflFactorAux]

private lemma cflFactor_of_ne_one {w : FreeMonoid X} (hw : w ≠ 1) :
    let k := longestALSWPrefixIdx w
    cflFactor w = ofList (w.toList.take k) :: cflFactor (ofList (w.toList.drop k)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_one_iff_length_pos.mp hw).ne'
  have hk := longestALSWPrefixIdx_spec hw
  have hstep : cflFactorAux (m + 1) w = ofList (w.toList.take (longestALSWPrefixIdx w)) ::
      cflFactorAux m (ofList (w.toList.drop (longestALSWPrefixIdx w))) := by
    dsimp only [cflFactorAux]; split_ifs with h0
    · exact absurd h0 hw
    · rfl
  have hrec := cflFactorAux_eq_of_le (w := ofList (w.toList.drop (longestALSWPrefixIdx w)))
    (n₁ := m) (n₂ := (ofList (w.toList.drop (longestALSWPrefixIdx w))).toList.length)
    (by simp only [List.length_drop]; omega) le_rfl
  simpa only [cflFactor, hm, hrec] using hstep

/-- Every factor produced by `cflFactor w` is an associative Lyndon–Shirshov word. -/
theorem mem_cflFactor_isALSW {w c : FreeMonoid X} (hc : c ∈ cflFactor w) : IsALSW c := by
  have hmain : ∀ n (w : FreeMonoid X), w.toList.length ≤ n → c ∈ cflFactor w → IsALSW c := by
    intro n; induction n with
    | zero =>
      intro w hle hc'; have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      rw [hw, cflFactor_one] at hc'; cases hc'
    | succ n ih =>
      intro w hle hc'
      by_cases hw : w = 1
      · rw [hw, cflFactor_one] at hc'; cases hc'
      · rw [cflFactor_of_ne_one hw, List.mem_cons] at hc'
        have hk := longestALSWPrefixIdx_spec hw
        rcases hc' with rfl | hc''
        · exact hk.2.2.1
        · exact ih _ (by simp only [List.length_drop]; omega) hc''
  exact hmain w.toList.length w le_rfl hc

/-- The product of `cflFactor w` recovers `w`. -/
@[simp] theorem prod_cflFactor (w : FreeMonoid X) : (cflFactor w).prod = w := by
  have hmain : ∀ n (w : FreeMonoid X), w.toList.length ≤ n → (cflFactor w).prod = w := by
    intro n; induction n with
    | zero =>
      intro w hle; have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      subst hw; simp
    | succ n ih =>
      intro w hle
      by_cases hw : w = 1
      · simp [hw]
      · rw [cflFactor_of_ne_one hw, List.prod_cons]
        have hk := longestALSWPrefixIdx_spec hw
        rw [ih _ (by simp only [List.length_drop]; omega)]; exact FreeMonoid.ext (by simp)
  exact hmain w.toList.length w le_rfl

@[simp] lemma cflFactor_eq_nil_iff {w : FreeMonoid X} : cflFactor w = [] ↔ w = 1 :=
  ⟨fun h ↦ by have hp := prod_cflFactor w; rw [h, List.prod_nil] at hp; exact hp.symm,
    fun h ↦ h ▸ cflFactor_one⟩

/-- `cflFactor w` is `ShirshovLex`-nondecreasing (`c₁ ≤ c₂ ≤ ⋯ ≤ cₙ` under `toShirshovLex`). -/
theorem isChain_cflFactor (w : FreeMonoid X) :
    (cflFactor w).IsChain (fun a b ↦ toShirshovLex a ≤ toShirshovLex b) := by
  have hmain : ∀ n (w : FreeMonoid X), w.toList.length ≤ n →
      (cflFactor w).IsChain (fun a b ↦ toShirshovLex a ≤ toShirshovLex b) := by
    intro n; induction n with
    | zero =>
      intro w hle; have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      subst hw; simp
    | succ n ih =>
      intro w hle
      by_cases hw : w = 1
      · simp [hw]
      · rw [cflFactor_of_ne_one hw]
        set k₁ := longestALSWPrefixIdx w; have hk₁ := longestALSWPrefixIdx_spec hw
        set q := ofList (w.toList.drop k₁)
        have hq_len : q.toList.length = w.toList.length - k₁ := by simp [q]
        have ih_q := ih q (by omega)
        by_cases hq : q = 1
        · rw [hq, cflFactor_one]; exact List.isChain_singleton _
        · rw [cflFactor_of_ne_one hq] at ih_q ⊢
          refine List.IsChain.cons_cons ?_ ih_q
          by_contra! hlt
          set k₂ := longestALSWPrefixIdx q; have hk₂ := longestALSWPrefixIdx_spec hq
          have hmul_eq : ofList (w.toList.take k₁) * ofList (q.toList.take k₂) =
              ofList (w.toList.take (k₁ + k₂)) := FreeMonoid.ext (by simp [q, ← List.take_add])
          have hk₁₂_le := hk₁.2.2.2 (k₁ + k₂) (by omega) (by have := hk₂.2.1; omega)
            (hmul_eq ▸ isALSW_mul_of_lt hk₁.2.2.1 hk₂.2.2.1 hlt)
          omega
  exact hmain w.toList.length w le_rfl

private lemma exists_suffix_prefix_of_prefix_prod {c : FreeMonoid X} :
    ∀ {l : List (FreeMonoid X)} {r : FreeMonoid X},
      r ≠ 1 → r.toList <+: l.prod.toList → (∀ d ∈ l, IsALSW d) →
      (∀ d ∈ l, toShirshovLex c ≤ toShirshovLex d) →
      ∃ d ∈ l, ∃ s : FreeMonoid X, s ≠ 1 ∧ s.toList <:+ r.toList ∧ toShirshovLex c ≤ toShirshovLex s
  | [], r, hr, hpref, _, _ => by
    simp only [List.prod_nil, toList_one, List.prefix_nil] at hpref
    exact False.elim (hr (FreeMonoid.ext hpref))
  | d :: ds, r, hr, hpref, hdal, hcle => by
    rcases hpref with ⟨q, hq⟩
    have hq' : r * ofList q = d * ds.prod :=
      FreeMonoid.ext (by simpa [List.prod_cons, toList_mul] using hq)
    rcases le_or_gt r.toList.length d.toList.length with hrle | hrgt
    · obtain ⟨t, hd_eq, _⟩ := split_of_mul_eq_mul_le hq' hrle
      exact ⟨d, List.mem_cons_self, r, hr, List.suffix_rfl,
        (hcle d List.mem_cons_self).trans (hd_eq ▸ toShirshovLex_mul_le_left r t)⟩
    · obtain ⟨r', hr_eq, hds_eq⟩ := split_of_mul_eq_mul_le hq'.symm hrgt.le
      have hr'_ne : r' ≠ 1 := ne_one_iff_length_pos.mpr (by
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hr_eq
        simp only [toList_mul, List.length_append] at this; omega)
      have hr'_pref : r'.toList <+: ds.prod.toList :=
        ⟨q, by simpa [toList_mul] using (congrArg toList hds_eq).symm⟩
      rcases exists_suffix_prefix_of_prefix_prod hr'_ne hr'_pref
        (fun x hx ↦ hdal x (List.mem_cons_of_mem d hx))
        (fun x hx ↦ hcle x (List.mem_cons_of_mem d hx)) with ⟨d', hd', s, hs_ne, hs_suff, hcs⟩
      exact ⟨d', List.mem_cons_of_mem d hd', s, hs_ne,
        hs_suff.trans ⟨d.toList, by simp [hr_eq]⟩, hcs⟩

/-- Uniqueness of the CFL factorization. -/
theorem cflFactor_unique {w : FreeMonoid X} {cs : List (FreeMonoid X)}
    (hal : ∀ c ∈ cs, IsALSW c)
    (hch : cs.IsChain (fun a b ↦ toShirshovLex a ≤ toShirshovLex b))
    (hprod : cs.prod = w) : cs = cflFactor w := by
  induction cs generalizing w with
  | nil => rw [List.prod_nil] at hprod; rw [← hprod, cflFactor_one]
  | cons c cs ih =>
    have hc_al : IsALSW c := hal c List.mem_cons_self
    have hw_ne : w ≠ 1 := by rw [← hprod, List.prod_cons]; exact mul_ne_one_left hc_al.ne_one
    rw [cflFactor_of_ne_one hw_ne]
    set k := longestALSWPrefixIdx w; have hk := longestALSWPrefixIdx_spec hw_ne
    have htake_c : ofList (w.toList.take c.toList.length) = c := FreeMonoid.ext (by
      rw [← hprod, List.prod_cons, toList_mul, List.take_left])
    have hc_le_k : c.toList.length ≤ k := hk.2.2.2 c.toList.length hc_al.length_pos
      (by rw [← hprod, List.prod_cons, toList_mul, List.length_append]; omega)
      (htake_c.symm ▸ hc_al)
    have hk_le_c : k ≤ c.toList.length := by
      by_contra! hc_lt_k
      set p := ofList (w.toList.take k); have hp_al : IsALSW p := hk.2.2.1
      let rem := ofList (cs.prod.toList.take (k - c.toList.length))
      have hrem_pref : p = c * rem := FreeMonoid.ext (by
        dsimp only [p, rem]
        rw [← hprod, List.prod_cons, toList_mul, List.take_append,
          List.take_of_length_le hc_lt_k.le]; simp)
      have hp_len : p.toList.length = k := by
        have := hk.2.1; simp only [p, List.length_take]; omega
      have hrem_ne : rem ≠ 1 := fun h0 ↦ by
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hrem_pref
        simp only [h0, mul_one, hp_len] at this; omega
      have hp_lt_c : toShirshovLex p < toShirshovLex c := by
        rw [hrem_pref]; exact toShirshovLex_mul_lt_left c hrem_ne
      have hc_le_cs : ∀ d ∈ cs, toShirshovLex c ≤ toShirshovLex d := fun d hd ↦
        hch.induction (fun x ↦ toShirshovLex c ≤ toShirshovLex x) (c :: cs)
          (fun _ _ hxy hc ↦ hc.trans hxy) (fun _ ↦ le_rfl) d (List.mem_cons_of_mem c hd)
      obtain ⟨_, _, s, hs_ne, hs_suff, hc_le_s⟩ := exists_suffix_prefix_of_prefix_prod hrem_ne
        (List.take_prefix _ _) (fun x hx ↦ hal x (List.mem_cons_of_mem c hx)) hc_le_cs
      have hs_suff_p : s.toList <:+ p.toList :=
        hs_suff.trans ⟨c.toList, by simp [rem, hrem_pref]⟩
      have hs_lt_k : s.toList.length < k := by
        have := hc_al.length_pos; have := hs_suff.length_le
        have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hrem_pref
        simp only [hp_len, toList_mul, List.length_append] at this; omega
      rcases hs_suff_p with ⟨q, hq⟩
      have hq_len : q.length + s.toList.length = k := by
        have := congrArg List.length hq; simpa only [List.length_append, hp_len] using this
      have hq_ne : ofList q ≠ 1 := ne_one_iff_length_pos.mpr (by simp only; omega)
      have hs_lt_p := hp_al.lt_self_of_suffix hq_ne hs_ne (FreeMonoid.ext (by simpa using hq.symm))
      exact (hs_lt_p.trans hp_lt_c).not_ge hc_le_s
    have hck : c.toList.length = k := le_antisymm hc_le_k hk_le_c
    have hcs_prod : cs.prod = ofList (w.toList.drop k) := FreeMonoid.ext (by
      have h1 := congrArg (fun z : FreeMonoid X ↦ z.toList.drop k) hprod
      rw [List.prod_cons, toList_mul, ← hck, List.drop_left] at h1; simpa [← hck] using h1)
    exact congrArg₂ (· :: ·) (by rw [← hck, htake_c])
      (ih (fun d hd ↦ hal d (List.mem_cons_of_mem c hd)) hch.tail hcs_prod)

/-- Every `k < (cflFactor c).length` satisfies `(cflFactor c)[k] < u * ((cflFactor c).take k).prod`
in `ShirshovLex` whenever `IsALSW (u * c)` and `IsALSW u`. -/
theorem cflFactor_elem_lt_prefix {u c : FreeMonoid X} (hu : IsALSW u) (huc : IsALSW (u * c))
    {k : ℕ} (hk : k < (cflFactor c).length) :
    toShirshovLex (cflFactor c)[k] < toShirshovLex (u * ((cflFactor c).take k).prod) := by
  let cs := cflFactor c; have hk' : k < cs.length := hk
  have hne : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hch := isChain_cflFactor c
  have hle_last : toShirshovLex cs[k] ≤ toShirshovLex (cs.getLast hne) :=
    hch.backwards_induction (fun x ↦ toShirshovLex x ≤ toShirshovLex (cs.getLast hne)) cs
      (fun _ _ hxy hy ↦ hxy.trans hy) (fun _ ↦ le_rfl) cs[k] (List.getElem_mem hk')
  have hlast_al : IsALSW (cs.getLast hne) := mem_cflFactor_isALSW (List.getLast_mem hne)
  have huc_split : u * c = (u * cs.dropLast.prod) * cs.getLast hne := by
    conv_lhs =>
      rw [show c = cs.prod from (prod_cflFactor c).symm, ← List.dropLast_append_getLast hne,
        List.prod_append, List.prod_singleton, ← mul_assoc]
  have hlast_lt_uc := huc.lt_self_of_suffix (mul_ne_one_left hu.ne_one) hlast_al.ne_one huc_split
  have hdrop_ne : (cs.drop k).prod ≠ 1 := by
    have hd_ne : cs.drop k ≠ [] := fun h0 ↦ by
      have hlen := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at hlen
      omega
    obtain ⟨d, _, hds⟩ := List.exists_cons_of_ne_nil hd_ne
    have hd_al : IsALSW d := mem_cflFactor_isALSW (List.mem_of_mem_drop (hds ▸ List.mem_cons_self))
    rw [hds, List.prod_cons]; exact mul_ne_one_left hd_al.ne_one
  have huc_lt_take : toShirshovLex (u * c) < toShirshovLex (u * (cs.take k).prod) := by
    conv_lhs =>
      rw [show c = cs.prod from (prod_cflFactor c).symm, ← List.take_append_drop k cs,
        List.prod_append, ← mul_assoc]
    exact toShirshovLex_mul_lt_left _ hdrop_ne
  exact (hle_last.trans_lt hlast_lt_uc).trans huc_lt_take

/-- Every prefix product `u * ((cflFactor c).take k).prod` is ALSW when `IsALSW u` and
`IsALSW (u * c)`. -/
theorem cflFactor_prefix_isALSW {u c : FreeMonoid X} (hu : IsALSW u) (huc : IsALSW (u * c))
    {k : ℕ} (hk : k ≤ (cflFactor c).length) :
    IsALSW (u * ((cflFactor c).take k).prod) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have hk_lt : k < (cflFactor c).length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.prod_append,
      List.prod_singleton, ← mul_assoc]
    exact isALSW_mul_of_lt (ih hk_lt.le) (mem_cflFactor_isALSW (List.getElem_mem hk_lt))
      (cflFactor_elem_lt_prefix hu huc hk_lt)

end CFLFactorization

/-! ### One-hole bracketing contexts and Shirshov's Lemma -/

section ShirshovLemma

variable {X : Type*}

/-- Plugs `t : FreeMagma X` into an outermost-first one-hole context `ctx`. -/
def plugCtx : List (Bool × FreeMagma X) → FreeMagma X → FreeMagma X
  | [], t => t
  | (false, sib) :: rest, t => sib * plugCtx rest t
  | (true, sib) :: rest, t => plugCtx rest t * sib

@[simp] lemma plugCtx_nil (t : FreeMagma X) : plugCtx [] t = t := rfl

@[simp] lemma plugCtx_cons_false (sib : FreeMagma X) (rest : List (Bool × FreeMagma X))
    (t : FreeMagma X) : plugCtx ((false, sib) :: rest) t = sib * plugCtx rest t := rfl

@[simp] lemma plugCtx_cons_true (sib : FreeMagma X) (rest : List (Bool × FreeMagma X))
    (t : FreeMagma X) : plugCtx ((true, sib) :: rest) t = plugCtx rest t * sib := rfl

@[simp] lemma plugCtx_append (ctx₁ ctx₂ : List (Bool × FreeMagma X)) (t : FreeMagma X) :
    plugCtx (ctx₁ ++ ctx₂) t = plugCtx ctx₁ (plugCtx ctx₂ t) := by
  induction ctx₁ with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih]

/-- Associative left and right flanking words `(a, b)` of a one-hole context `ctx`. -/
def ctxYield : List (Bool × FreeMagma X) → FreeMonoid X × FreeMonoid X
  | [] => (1, 1)
  | (false, sib) :: rest => let p := ctxYield rest; (sib.yield * p.1, p.2)
  | (true, sib) :: rest => let p := ctxYield rest; (p.1, p.2 * sib.yield)

@[simp] lemma ctxYield_nil : ctxYield ([] : List (Bool × FreeMagma X)) = (1, 1) := rfl

@[simp] lemma ctxYield_cons_false (sib : FreeMagma X) (rest : List (Bool × FreeMagma X)) :
    ctxYield ((false, sib) :: rest) = (sib.yield * (ctxYield rest).1, (ctxYield rest).2) := rfl

@[simp] lemma ctxYield_cons_true (sib : FreeMagma X) (rest : List (Bool × FreeMagma X)) :
    ctxYield ((true, sib) :: rest) = ((ctxYield rest).1, (ctxYield rest).2 * sib.yield) := rfl

@[simp] lemma ctxYield_append (ctx₁ ctx₂ : List (Bool × FreeMagma X)) :
    ctxYield (ctx₁ ++ ctx₂) =
      ((ctxYield ctx₁).1 * (ctxYield ctx₂).1, (ctxYield ctx₂).2 * (ctxYield ctx₁).2) := by
  induction ctx₁ with
  | nil => simp
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih, mul_assoc]

@[simp] lemma yield_plugCtx (ctx : List (Bool × FreeMagma X)) (t : FreeMagma X) :
    (plugCtx ctx t).yield = (ctxYield ctx).1 * t.yield * (ctxYield ctx).2 := by
  induction ctx with
  | nil => simp
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih, mul_assoc]

section Ordered

variable [LinearOrder X]

/-- Shirshov admissibility invariant for a one-hole context `ctx` relative to an ALSW hole `u`. -/
def IsShirshovCtx (u : FreeMonoid X) : List (Bool × FreeMagma X) → Prop
  | [] => IsALSW u
  | (false, sib) :: rest => sib.IsNLSW ∧ IsShirshovCtx u rest ∧
      toShirshovLex ((ctxYield rest).1 * u * (ctxYield rest).2) < toShirshovLex sib.yield
  | (true, sib) :: rest => sib.IsNLSW ∧ IsShirshovCtx u rest ∧
      toShirshovLex sib.yield < toShirshovLex ((ctxYield rest).1 * u * (ctxYield rest).2)

@[simp] lemma isShirshovCtx_nil {u : FreeMonoid X} : IsShirshovCtx u [] ↔ IsALSW u := Iff.rfl

@[simp] lemma isShirshovCtx_cons_false {u : FreeMonoid X} {sib : FreeMagma X}
    {rest : List (Bool × FreeMagma X)} : IsShirshovCtx u ((false, sib) :: rest) ↔
      sib.IsNLSW ∧ IsShirshovCtx u rest ∧
        toShirshovLex ((ctxYield rest).1 * u * (ctxYield rest).2) < toShirshovLex sib.yield :=
  Iff.rfl

@[simp] lemma isShirshovCtx_cons_true {u : FreeMonoid X} {sib : FreeMagma X}
    {rest : List (Bool × FreeMagma X)} : IsShirshovCtx u ((true, sib) :: rest) ↔
      sib.IsNLSW ∧ IsShirshovCtx u rest ∧
        toShirshovLex sib.yield < toShirshovLex ((ctxYield rest).1 * u * (ctxYield rest).2) :=
  Iff.rfl

/-- Every Shirshov context around `u` yields an ALSW word `(ctxYield ctx).1 * u * (ctxYield ctx).2`.
-/
theorem IsShirshovCtx.isALSW {u : FreeMonoid X} {ctx : List (Bool × FreeMagma X)}
    (h : IsShirshovCtx u ctx) : IsALSW ((ctxYield ctx).1 * u * (ctxYield ctx).2) := by
  induction ctx with
  | nil => simpa using h
  | cons p _ ih =>
    rcases p with ⟨dir, sib⟩
    cases dir <;> rcases h with ⟨hsib, hrest, hlt⟩
    · simpa only [ctxYield_cons_false, mul_assoc] using isALSW_mul_of_lt hsib.isALSW (ih hrest) hlt
    · simpa only [ctxYield_cons_true, mul_assoc] using isALSW_mul_of_lt (ih hrest) hsib.isALSW hlt

/-- Every sibling subtree in a Shirshov context is an `NLSW`. -/
lemma IsShirshovCtx.mem_isNLSW {u : FreeMonoid X} {ctx : List (Bool × FreeMagma X)}
    (h : IsShirshovCtx u ctx) {p : Bool × FreeMagma X} (hp : p ∈ ctx) : p.2.IsNLSW := by
  induction ctx with
  | nil => cases hp
  | cons q _ ih =>
    rcases q with ⟨dir, _⟩; rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · cases dir <;> exact h.1
    · cases dir <;> exact ih h.2.1 hp'

/-- Concatenation compatibility for `IsShirshovCtx`. -/
theorem IsShirshovCtx.append {u : FreeMonoid X} {ctx₁ ctx₂ : List (Bool × FreeMagma X)}
    (h₁ : IsShirshovCtx ((ctxYield ctx₂).1 * u * (ctxYield ctx₂).2) ctx₁)
    (h₂ : IsShirshovCtx u ctx₂) : IsShirshovCtx u (ctx₁ ++ ctx₂) := by
  induction ctx₁ with
  | nil => exact h₂
  | cons p _ ih =>
    rcases p with ⟨dir, _⟩
    cases dir <;> rcases h₁ with ⟨hsib, hrest, hlt⟩ <;>
      exact ⟨hsib, ih hrest, by simpa only [List.append_eq, ctxYield_append, mul_assoc] using hlt⟩

/-- Left-nested right-bracketing context `[…[[•][c₁]]⋯[cₙ]]` built from `cs = [c₁, …, cₙ]`. -/
def cflCtxAux : List (FreeMonoid X) → List (Bool × FreeMagma X)
  | [] => []
  | c :: cs => if hc : c = 1 then cflCtxAux cs else cflCtxAux cs ++ [(true, stdBracket c hc)]

private lemma cflCtxAux_append_singleton (cs : List (FreeMonoid X)) {c : FreeMonoid X}
    (hc : c ≠ 1) : cflCtxAux (cs ++ [c]) = (true, stdBracket c hc) :: cflCtxAux cs := by
  induction cs with
  | nil => simp [cflCtxAux, hc]
  | cons _ _ ih =>
    simp only [List.cons_append, cflCtxAux]
    split_ifs with hx
    · exact ih
    · rw [ih, List.cons_append]

private lemma ctxYield_cflCtxAux {cs : List (FreeMonoid X)} (hcs : ∀ c ∈ cs, c ≠ 1) :
    ctxYield (cflCtxAux cs) = (1, cs.prod) := by
  induction cs using List.reverseRecOn with
  | nil => simp [cflCtxAux]
  | append_singleton xs x ih =>
    have hx := hcs x (by simp)
    rw [cflCtxAux_append_singleton xs hx, ctxYield_cons_true,
      ih (fun y hy ↦ hcs y (List.mem_append_left [x] hy)), yield_stdBracket hx,
      List.prod_append, List.prod_singleton]

private lemma isShirshovCtx_cflCtxAux {u c : FreeMonoid X} (hu : IsALSW u) (huc : IsALSW (u * c)) :
    IsShirshovCtx u (cflCtxAux (cflFactor c)) := by
  let cs := cflFactor c
  have htake : ∀ (k : ℕ) (_ : k ≤ cs.length), IsShirshovCtx u (cflCtxAux (cs.take k)) := by
    intro k hk; induction k with
    | zero => simpa [cflCtxAux] using hu
    | succ k ih =>
      have hk_lt : k < cs.length := by omega
      have hk_al : IsALSW cs[k] := mem_cflFactor_isALSW (List.getElem_mem hk_lt)
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        cflCtxAux_append_singleton _ hk_al.ne_one, isShirshovCtx_cons_true]
      have hy := ctxYield_cflCtxAux (cs := cs.take k) fun y hy ↦
        (mem_cflFactor_isALSW (List.take_subset k cs hy)).ne_one
      refine ⟨isNLSW_stdBracket hk_al, ih hk_lt.le, ?_⟩
      rw [hy, yield_stdBracket hk_al.ne_one]
      simpa only [one_mul] using cflFactor_elem_lt_prefix hu huc hk_lt
  simpa [cs, List.take_length] using htake cs.length le_rfl

/-- Locates the minimal subtree `[u c]` covering `[off, off + len)` inside `t : FreeMagma X`. -/
def locateMinimalCtx (t : FreeMagma X) (off len : ℕ) : List (Bool × FreeMagma X) × FreeMonoid X :=
  match t with
  | .of _ => ([], 1)
  | .mul l r =>
    let llen := l.yield.toList.length
    if off + len ≤ llen then let res := locateMinimalCtx l off len; ((true, r) :: res.1, res.2)
    else if llen ≤ off then
      let res := locateMinimalCtx r (off - llen) len; ((false, l) :: res.1, res.2)
    else ([], ofList (t.yield.toList.drop (off + len)))

omit [LinearOrder X] in
private lemma locateMinimalCtx_mul_left {l r : FreeMagma X} {off len : ℕ}
    (h : off + len ≤ l.yield.toList.length) :
    locateMinimalCtx (l * r) off len =
      ((true, r) :: (locateMinimalCtx l off len).1, (locateMinimalCtx l off len).2) := by
  dsimp only [locateMinimalCtx]; split_ifs; rfl

omit [LinearOrder X] in
private lemma locateMinimalCtx_mul_right {l r : FreeMagma X} {off len : ℕ}
    (h₁ : ¬ off + len ≤ l.yield.toList.length) (h₂ : l.yield.toList.length ≤ off) :
    locateMinimalCtx (l * r) off len =
      ((false, l) :: (locateMinimalCtx r (off - l.yield.toList.length) len).1,
        (locateMinimalCtx r (off - l.yield.toList.length) len).2) := by
  dsimp only [locateMinimalCtx]; split_ifs; rfl

omit [LinearOrder X] in
private lemma locateMinimalCtx_mul_straddle {l r : FreeMagma X} {off len : ℕ}
    (h₁ : ¬ off + len ≤ l.yield.toList.length) (h₂ : ¬ l.yield.toList.length ≤ off) :
    locateMinimalCtx (l * r) off len =
      ([], ofList ((l * r).yield.toList.drop (off + len))) := by
  dsimp only [locateMinimalCtx]; split_ifs; rfl

private lemma locateMinimalCtx_spec :
    ∀ (t : FreeMagma X), t.IsNLSW → ∀ (a u b : FreeMonoid X) (hu : IsALSW u),
      t.yield = a * u * b →
      let res := locateMinimalCtx t a.toList.length u.toList.length
      ∃ d : FreeMonoid X,
        b = res.2 * d ∧ ctxYield res.1 = (a, d) ∧ IsALSW (u * res.2) ∧
        IsShirshovCtx (u * res.2) res.1 ∧
        t = plugCtx res.1 (stdBracket (u * res.2) (mul_ne_one_left hu.ne_one))
  | .of x, _, a, u, b, hu, hy => by
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hy
    have := hu.length_pos
    simp only [FreeMagma.yield_of, toList_of, toList_mul, List.length_singleton,
      List.length_append] at hlen
    have ha0 : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    have hb0 : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst ha0 hb0; simp only [one_mul, mul_one, FreeMagma.yield_of] at hy
    refine ⟨1, by simp [locateMinimalCtx], by simp [locateMinimalCtx],
      by simpa [locateMinimalCtx] using hu, by simpa [locateMinimalCtx] using hu, ?_⟩
    simp only [locateMinimalCtx, plugCtx_nil, mul_one]
    exact ((stdBracket_congr _ (of_ne_one x) hy.symm).trans (stdBracket_of x)).symm
  | .mul l r, ht, a, u, b, hu, hy => by
    rw [FreeMagma.mul_eq] at ht hy ⊢; rw [FreeMagma.yield_mul] at hy
    set llen := l.yield.toList.length
    by_cases hleft : a.toList.length + u.toList.length ≤ llen
    · obtain ⟨b_l, hl_eq, hb_eq⟩ := split_of_mul_eq_mul_le hy.symm (by simp; omega)
      obtain ⟨d, hd_b, hy_ctx, hal_uc, hctx_l, hplug_l⟩ :=
        locateMinimalCtx_spec l ht.left a u b_l hu hl_eq
      rw [locateMinimalCtx_mul_left hleft]
      refine ⟨d * r.yield, by rw [hb_eq, hd_b, mul_assoc], by simp [hy_ctx], hal_uc,
        ⟨ht.right, hctx_l, ?_⟩, ?_⟩
      · have hy_l : (ctxYield (locateMinimalCtx l a.toList.length u.toList.length).1).1 *
            (u * (locateMinimalCtx l a.toList.length u.toList.length).2) *
            (ctxYield (locateMinimalCtx l a.toList.length u.toList.length).1).2 = l.yield := by
          rw [hy_ctx]; dsimp only
          calc a * (u * (locateMinimalCtx l a.toList.length u.toList.length).2) * d
              = a * u * ((locateMinimalCtx l a.toList.length u.toList.length).2 * d) := by
                simp only [mul_assoc]
            _ = l.yield := by rw [← hd_b, ← hl_eq]
        simpa only [hy_l] using ht.right_lt_left
      · simp only [plugCtx_cons_true]; congr 1
    · by_cases hright : llen ≤ a.toList.length
      · have hy' : l.yield * r.yield = a * (u * b) := by rw [hy, mul_assoc]
        obtain ⟨a_r, ha_eq, hr_eq⟩ := split_of_mul_eq_mul_le hy' hright
        have har_len : a_r.toList.length = a.toList.length - llen := by
          have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) ha_eq
          simp only [toList_mul, List.length_append] at this; omega
        obtain ⟨d, hd_b, hy_ctx, hal_uc, hctx_r, hplug_r⟩ :=
          locateMinimalCtx_spec r ht.right a_r u b hu (by rw [hr_eq, mul_assoc])
        rw [locateMinimalCtx_mul_right hleft hright, ← har_len]
        refine ⟨d, hd_b, by simp [hy_ctx, ha_eq], hal_uc, ⟨ht.left, hctx_r, ?_⟩, ?_⟩
        · have hy_r : (ctxYield (locateMinimalCtx r a_r.toList.length u.toList.length).1).1 *
              (u * (locateMinimalCtx r a_r.toList.length u.toList.length).2) *
              (ctxYield (locateMinimalCtx r a_r.toList.length u.toList.length).1).2 = r.yield := by
            rw [hy_ctx]; dsimp only
            calc a_r * (u * (locateMinimalCtx r a_r.toList.length u.toList.length).2) * d
                = a_r * u * ((locateMinimalCtx r a_r.toList.length u.toList.length).2 * d) := by
                  simp only [mul_assoc]
              _ = r.yield := by rw [← hd_b, hr_eq, mul_assoc]
          simpa only [hy_r] using ht.right_lt_left
        · simp only [plugCtx_cons_false]; congr 1
      · have hstraddle : a.toList.length < llen ∧ llen < a.toList.length + u.toList.length := by
          omega
        have ha_zero : a = 1 := by
          by_contra ha_ne
          have ha_pos := ne_one_iff_length_pos.mp ha_ne
          have hy'' : a * (u * b) = l.yield * r.yield := by rw [← mul_assoc, hy]
          have hl_take : l.yield = a * ofList (l.yield.toList.drop a.toList.length) := by
            have happ := congrArg toList hy''; simp only [toList_mul] at happ
            have h1 := congrArg (List.take a.toList.length) happ
            rw [List.take_left, List.take_append_of_le_length hstraddle.1.le] at h1
            have hk := List.take_append_drop a.toList.length l.yield.toList
            rw [← h1] at hk; exact FreeMonoid.ext hk.symm
          let u₁ := ofList (l.yield.toList.drop a.toList.length)
          have hu₁_ne : u₁ ≠ 1 := ne_one_iff_length_pos.mpr (by
            simp only [u₁, List.length_drop]; omega)
          have hsub_ub : u * b = u₁ * r.yield := mul_left_cancel (a := a) (by
            rw [hy'', hl_take, mul_assoc])
          have hu₁_len : u₁.toList.length = llen - a.toList.length := by
            simp only [u₁, llen, List.length_drop]
          obtain ⟨u₂, hr_split, hu_split⟩ := split_of_mul_eq_mul_le hsub_ub.symm (by omega)
          have hu₂_ne : u₂ ≠ 1 := ne_one_iff_length_pos.mpr (by
            have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hr_split
            simp only [toList_mul, List.length_append] at this; omega)
          have hub_al : IsALSW (u * b) := by
            by_cases hb_ne : b = 1
            · rw [hb_ne, mul_one]; exact hu
            · have hov := isALSW_overlap (hr_split ▸ hu) (hu_split ▸ ht.right.isALSW)
                hu₁_ne hu₂_ne hb_ne
              rwa [mul_assoc, ← hu_split, ← hsub_ub] at hov
          exact not_exists_longer_alsw_suffix l ht.left u₁ 1 r.yield hu₁_ne r.yield_ne_one
            (List.drop_suffix _ _) (by simp only [u₁, List.length_drop]; omega)
            (fun l₁ l₂ hl_eq ↦ by subst hl_eq; exact ht.le_of_mul_left)
            (by rw [mul_one, ← hsub_ub]; exact hub_al)
        subst ha_zero
        simp only [toList_one, List.length_nil, Nat.zero_add, one_mul] at hstraddle hleft hright hy
        have hctx_eq : locateMinimalCtx (l * r) 0 u.toList.length = ([], b) := by
          rw [locateMinimalCtx_mul_straddle (by simpa [llen] using hleft)
            (by simpa [llen] using hright)]
          congr 1; exact FreeMonoid.ext (by
            rw [FreeMagma.yield_mul, hy, toList_mul, Nat.zero_add, List.drop_left])
        have hres1 : (locateMinimalCtx (l * r) 0 u.toList.length).1 = [] :=
          congrArg Prod.fst hctx_eq
        have hres2 : (locateMinimalCtx (l * r) 0 u.toList.length).2 = b :=
          congrArg Prod.snd hctx_eq
        simp only [toList_one, List.length_nil]
        refine ⟨1, by rw [hres2, mul_one], by rw [hres1]; simp,
          by rw [hres2, ← hy]; exact ht.isALSW, by rw [hres1, hres2, ← hy]; exact ht.isALSW, ?_⟩
        rw [hres1, plugCtx_nil]
        exact (eq_stdBracket_of_isNLSW ht).trans
          (stdBracket_congr _ _ (by rw [FreeMagma.yield_mul, hy, hres2]))

/-- Shirshov's special bracketing context `[w]_u` for `w = a * u * b`. -/
def shirshovSpecialCtx (a u b : FreeMonoid X) : List (Bool × FreeMagma X) :=
  if h : a * u * b = 1 then []
  else
    let res := locateMinimalCtx (stdBracket (a * u * b) h) a.toList.length u.toList.length
    res.1 ++ cflCtxAux (cflFactor res.2)

lemma shirshovSpecialCtx_def (a u b : FreeMonoid X) :
    shirshovSpecialCtx a u b =
      if h : a * u * b = 1 then []
      else
        let res := locateMinimalCtx (stdBracket (a * u * b) h) a.toList.length u.toList.length
        res.1 ++ cflCtxAux (cflFactor res.2) := rfl

/-- Shirshov's special bracketing `[w]_u` obtained by plugging `[u]` into
`shirshovSpecialCtx a u b`. -/
def shirshovSpecialBracket (a u b : FreeMonoid X) (hu : u ≠ 1) : FreeMagma X :=
  plugCtx (shirshovSpecialCtx a u b) (stdBracket u hu)

lemma shirshovSpecialBracket_def (a u b : FreeMonoid X) (hu : u ≠ 1) :
    shirshovSpecialBracket a u b hu = plugCtx (shirshovSpecialCtx a u b) (stdBracket u hu) := rfl

/-- Shirshov's Lemma (yield): when `IsALSW (a * u * b)` and `IsALSW u`, `ctxYield` equals `(a, b)`.
-/
theorem ctxYield_shirshovSpecialCtx {a u b : FreeMonoid X} (hw : IsALSW (a * u * b))
    (hu : IsALSW u) : ctxYield (shirshovSpecialCtx a u b) = (a, b) := by
  rw [shirshovSpecialCtx]
  split_ifs with h
  · exact False.elim (hw.ne_one h)
  · set t := stdBracket (a * u * b) hw.ne_one
    obtain ⟨d, hd_b, hy_ctx, _, _, _⟩ :=
      locateMinimalCtx_spec t (isNLSW_stdBracket hw) a u b hu (yield_stdBracket hw.ne_one)
    have hcfl := ctxYield_cflCtxAux (cs := cflFactor
      (locateMinimalCtx t a.toList.length u.toList.length).2)
      (fun _ h ↦ (mem_cflFactor_isALSW h).ne_one)
    rw [prod_cflFactor] at hcfl
    simp only [ctxYield_append, hy_ctx, hcfl, mul_one, ← hd_b]

/-- Shirshov's Lemma (special bracketing admissibility): when `IsALSW (a * u * b)` and `IsALSW u`,
`shirshovSpecialCtx a u b` satisfies `IsShirshovCtx u`. -/
theorem isShirshovCtx_shirshovSpecialCtx {a u b : FreeMonoid X} (hw : IsALSW (a * u * b))
    (hu : IsALSW u) : IsShirshovCtx u (shirshovSpecialCtx a u b) := by
  rw [shirshovSpecialCtx]
  split_ifs with h
  · exact False.elim (hw.ne_one h)
  · set t := stdBracket (a * u * b) hw.ne_one
    obtain ⟨_, _, _, hal_uc, hctx₁, _⟩ :=
      locateMinimalCtx_spec t (isNLSW_stdBracket hw) a u b hu (yield_stdBracket hw.ne_one)
    have hcfl := ctxYield_cflCtxAux (cs := cflFactor
      (locateMinimalCtx t a.toList.length u.toList.length).2)
      (fun _ h ↦ (mem_cflFactor_isALSW h).ne_one)
    rw [prod_cflFactor] at hcfl
    refine IsShirshovCtx.append ?_ (isShirshovCtx_cflCtxAux hu hal_uc)
    simpa only [hcfl, one_mul] using hctx₁

/-- The yield of `shirshovSpecialBracket a u b hu.ne_one` equals `a * u * b`. -/
theorem yield_shirshovSpecialBracket {a u b : FreeMonoid X} (hw : IsALSW (a * u * b))
    (hu : IsALSW u) : (shirshovSpecialBracket a u b hu.ne_one).yield = a * u * b := by
  rw [shirshovSpecialBracket, yield_plugCtx, ctxYield_shirshovSpecialCtx hw hu,
    yield_stdBracket hu.ne_one]

end Ordered

end ShirshovLemma

/-! ### Concrete witnesses on `Bool` -/

section Witnesses

/-- Positive witness: `10100` (`[true, false, true, false, false]`) is an ALSW over `Bool`. -/
theorem isALSW_witness_10100 : IsALSW (ofList [true, false, true, false, false]) := by decide

/-- Negative witness: `101` (`[true, false, true]`) is not an ALSW over `Bool`. -/
theorem not_isALSW_witness_101 : ¬ IsALSW (ofList [true, false, true]) := by decide

/-- Standard bracketing witness on `10100`: `[[1, 0], [[1, 0], 0]]` is an `IsNLSW`. -/
theorem isNLSW_witness_10100 :
    let t := (FreeMagma.of true * FreeMagma.of false) *
      ((FreeMagma.of true * FreeMagma.of false) * FreeMagma.of false)
    t.IsNLSW ∧ stdBracket (ofList [true, false, true, false, false])
      isALSW_witness_10100.ne_one = t := by
  decide

/-- Concrete CFL factorization witness on `101` separating `ShirshovLex` from `DegLex`. -/
theorem cflFactor_witness_101_shirshov_vs_degLex :
    let w := ofList [true, false, true]
    cflFactor w = [ofList [true, false], of true] ∧
      toShirshovLex (ofList [true, false]) ≤ toShirshovLex (of true) ∧
      toDegLex (of true) < toDegLex (ofList [true, false]) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [DegLex.lt_iff]; left; decide

/-- Concrete Shirshov special bracketing witness for `w = 1100`, `a = 1`, `u = 10`, `b = 0`. -/
theorem shirshovSpecialCtx_witness_1100 :
    let a := of true; let u := ofList [true, false]; let b := of false
    IsALSW (a * u * b) ∧ IsALSW u ∧
      ctxYield (shirshovSpecialCtx a u b) = (a, b) ∧
      IsShirshovCtx u (shirshovSpecialCtx a u b) :=
  ⟨by decide, by decide,
    ctxYield_shirshovSpecialCtx (by decide) (by decide),
    isShirshovCtx_shirshovSpecialCtx (by decide) (by decide)⟩

end Witnesses

end FreeMonoid
