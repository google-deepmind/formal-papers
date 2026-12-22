module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Data.List.SignVariations.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weak and Strong Sign Variations of Finite Vectors

Weak sign variations `S⁻(x)` (`Matrix.weakSignChanges`) and strong sign variations `S⁺(x)`
(`Matrix.strongSignChanges`, with `S⁺(0) = n`), endpoint signs (`Matrix.firstNonzeroSign`,
`Matrix.lastNonzeroSign`, `Matrix.firstStrongSign`, `Matrix.lastStrongSign`), zero-extension
(`Matrix.extendZero`), alternating subsequence characterizations, block sign-partitions,
topological semicontinuity over `ℝ`, and concrete benchmark witnesses.

## Main declarations

* Definitions (`_def`): `Matrix.weakSignChanges`, `Matrix.IsSignCompletion`,
  `Matrix.strongSignChanges`, `Matrix.firstNonzeroSign`, `Matrix.lastNonzeroSign`,
  `Matrix.firstStrongSign`, `Matrix.lastStrongSign`, `Matrix.extendZero`.
* Core bounds, zero-count, & endpoint signs: `Matrix.weakSignChanges_zero`,
  `Matrix.strongSignChanges_zero`, `Matrix.exists_isSignCompletion`,
  `Matrix.exists_isSignCompletion_strongSignChanges`,
  `Matrix.weakSignChanges_le_strongSignChanges_of_isSignCompletion`,
  `Matrix.strongSignChanges_eq_weakSignChanges_of_forall_ne_zero`,
  `Matrix.weakSignChanges_le_strongSignChanges`, `Matrix.weakSignChanges_le_sub_one`,
  `Matrix.strongSignChanges_le_sub_one_of_ne_zero`, `Matrix.strongSignChanges_le`,
  `Matrix.ne_zero_of_strongSignChanges_lt`, `Matrix.card_zero_le_strongSignChanges`,
  `Matrix.sign_zero_eq_firstStrongSign_of_strongSignChanges`,
  `Matrix.sign_last_eq_lastStrongSign_of_strongSignChanges`,
  `Matrix.firstStrongSign_eq_sign_zero_of_ne_zero`, `Matrix.lastStrongSign_eq_sign_last_of_ne_zero`,
  `Matrix.lastNonzeroSign_eq_pow_mul_firstNonzeroSign`,
  `Matrix.lastStrongSign_eq_pow_mul_firstStrongSign`,
  `Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero`.
* Symmetries, subsequences, & zero-extension: `Matrix.weakSignChanges_neg`,
  `Matrix.strongSignChanges_neg`, `Matrix.weakSignChanges_smul_of_ne_zero`,
  `Matrix.strongSignChanges_smul_of_ne_zero`, `Matrix.weakSignChanges_rev`,
  `Matrix.strongSignChanges_rev`, `Matrix.weakSignChanges_single`,
  `Matrix.weakSignChanges_comp_strictMono_le`, `Matrix.strongSignChanges_comp_strictMono_le`,
  `Matrix.firstStrongSign_comp_strictMono_eq_of_eq`,
  `Matrix.lastStrongSign_comp_strictMono_eq_of_eq`,
  `Matrix.firstNonzeroSign_comp_strictMono_eq_of_eq`,
  `Matrix.lastNonzeroSign_comp_strictMono_eq_of_eq`, `Matrix.weakSignChanges_extendZero`,
  `Matrix.firstNonzeroSign_extendZero`, `Matrix.lastNonzeroSign_extendZero`,
  `Matrix.mulVec_extendZero_comp`.
* Alternating characterizations, block partition, semicontinuity, & witnesses:
  `Matrix.le_weakSignChanges_iff_exists_strictMono`,
  `Matrix.le_strongSignChanges_iff_exists_strictMono`,
  `Matrix.sign_eq_firstStrongSign_of_strongSignChanges_eq`,
  `Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq`, `Matrix.exists_signBlockPartition`,
  `Matrix.eventually_weakSignChanges_le_and_strongSignChanges_ge`,
  `Matrix.weakSignChanges_le_liminf`, `Matrix.limsup_strongSignChanges_le`,
  `Matrix.eventually_firstStrongSign_eq_firstNonzeroSign`,
  `Matrix.signVariations_witness_one_zero_negTwo_three`,
  `Matrix.signVariations_witness_one_zero_one_zero`,
  `Matrix.signVariations_witness_zero_one_zero`, `Matrix.signVariations_witness_zero_finThree`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Definitions -/
section Defs
variable {R : Type*} [Zero R] [LinearOrder R]
/-- The weak sign-variation count `S⁻(x)` of `x : Fin n → R`, counting sign changes after
dropping all zero entries. -/
def weakSignChanges {n : ℕ} (x : Fin n → R) : ℕ := List.signVariations (List.ofFn x)
theorem weakSignChanges_def {n : ℕ} (x : Fin n → R) :
    weakSignChanges x = List.signVariations (List.ofFn x) := rfl

/-- `s : Fin n → ℤˣ` is a **sign completion** of `x : Fin n → R` if every nonzero entry of `x`
matches the sign of `s`. -/
def IsSignCompletion {n : ℕ} (x : Fin n → R) (s : Fin n → ℤˣ) : Prop :=
  ∀ i : Fin n, x i ≠ 0 → SignType.sign (x i) = SignType.sign (s i : ℤ)
theorem isSignCompletion_def {n : ℕ} (x : Fin n → R) (s : Fin n → ℤˣ) :
    IsSignCompletion x s ↔
      ∀ i : Fin n, x i ≠ 0 → SignType.sign (x i) = SignType.sign (s i : ℤ) := Iff.rfl

/-- Decidability of `IsSignCompletion x s` over a linearly ordered type with zero. -/
instance instDecidableIsSignCompletion {n : ℕ} (x : Fin n → R) (s : Fin n → ℤˣ) :
    Decidable (IsSignCompletion x s) :=
  inferInstanceAs (Decidable (∀ i : Fin n, x i ≠ 0 → SignType.sign (x i) = SignType.sign (s i : ℤ)))

/-- The strong sign-variation count `S⁺(x)` of `x : Fin n → R`, equal to `n` when `x = 0` and
otherwise the maximum of `weakSignChanges` over all sign completions `s : Fin n → ℤˣ` of `x`. -/
def strongSignChanges {n : ℕ} (x : Fin n → R) : ℕ :=
  if x = 0 then n else
    Finset.sup (Finset.univ.filter (IsSignCompletion x))
      (fun s ↦ weakSignChanges (fun i ↦ (s i : ℤ)))
theorem strongSignChanges_def {n : ℕ} (x : Fin n → R) :
    strongSignChanges x =
      if x = 0 then n else
        Finset.sup (Finset.univ.filter (IsSignCompletion x))
          (fun s ↦ weakSignChanges (fun i ↦ (s i : ℤ))) := rfl

/-- The sign of the first nonzero entry of `x : Fin n → R`, or `0` if `x = 0`. -/
def firstNonzeroSign {n : ℕ} (x : Fin n → R) : SignType := List.firstSign (List.ofFn x)
theorem firstNonzeroSign_def {n : ℕ} (x : Fin n → R) :
    firstNonzeroSign x = List.firstSign (List.ofFn x) := rfl

/-- The sign of the last nonzero entry of `x : Fin n → R`, or `0` if `x = 0`. -/
def lastNonzeroSign {n : ℕ} (x : Fin n → R) : SignType := List.lastSign (List.ofFn x)
theorem lastNonzeroSign_def {n : ℕ} (x : Fin n → R) :
    lastNonzeroSign x = List.lastSign (List.ofFn x) := rfl

/-- The unique initial sign `(-1) ^ i₀ * sign (x i₀)` of every `S⁺`-maximizing sign completion of
nonzero `x : Fin n → R` with first nonzero index `i₀`, or `0` if `x = 0`. -/
def firstStrongSign {n : ℕ} (x : Fin n → R) : SignType :=
  if h : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty then
    let i₀ := (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).min' h
    (-1 : SignType) ^ i₀.val * SignType.sign (x i₀)
  else 0
theorem firstStrongSign_def {n : ℕ} (x : Fin n → R) :
    firstStrongSign x =
      if h : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty then
        let i₀ := (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).min' h
        (-1 : SignType) ^ i₀.val * SignType.sign (x i₀)
      else 0 := rfl

/-- The unique terminal sign `(-1) ^ (n - 1 - i₁) * sign (x i₁)` of every `S⁺`-maximizing sign
completion of nonzero `x : Fin n → R` with last nonzero index `i₁`, or `0` if `x = 0`. -/
def lastStrongSign {n : ℕ} (x : Fin n → R) : SignType :=
  if h : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty then
    let i₁ := (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).max' h
    (-1 : SignType) ^ (n - 1 - i₁.val) * SignType.sign (x i₁)
  else 0
theorem lastStrongSign_def {n : ℕ} (x : Fin n → R) :
    lastStrongSign x =
      if h : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty then
        let i₁ := (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).max' h
        (-1 : SignType) ^ (n - 1 - i₁.val) * SignType.sign (x i₁)
      else 0 := rfl

end Defs
/-- Extend `z : Fin k → R` along `f : Fin k → Fin n` by placing `z a` at `f a` (for a chosen
preimage) and `0` outside the range of `f`. -/
noncomputable def extendZero {k n : ℕ} {R : Type*} [Zero R] (f : Fin k → Fin n) (z : Fin k → R) :
    Fin n → R :=
  fun j ↦ if h : ∃ a : Fin k, f a = j then z h.choose else 0
theorem extendZero_def {k n : ℕ} {R : Type*} [Zero R] (f : Fin k → Fin n) (z : Fin k → R) :
    extendZero f z = fun j ↦ if h : ∃ a : Fin k, f a = j then z h.choose else 0 := rfl

/-! ### 2. Private `SignType`, `ℤˣ`, and `List.ofFn` helpers -/
section PrivateHelpers

private lemma sign_unitsInt_ne_zero (u : ℤˣ) : SignType.sign (u : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private lemma unitsInt_coe_ne_zero (u : ℤˣ) : (u : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private lemma sign_unitsInt_eq_iff (u v : ℤˣ) :
    SignType.sign (u : ℤ) = SignType.sign (v : ℤ) ↔ u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide
private lemma sign_unitsInt_mul_self (u : ℤˣ) :
    SignType.sign (u : ℤ) * SignType.sign (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private def unitsIntOfSign (s : SignType) : ℤˣ := if s = 1 then 1 else -1
private lemma sign_unitsIntOfSign {s : SignType} (hs : s ≠ 0) :
    SignType.sign (unitsIntOfSign s : ℤ) = s := by
  cases s <;> first | exact absurd rfl hs | decide
private lemma signType_neg_one_pow_mul_self (k : ℕ) :
    (-1 : SignType) ^ k * (-1 : SignType) ^ k = 1 := by rw [← mul_pow]; exact one_pow k
private lemma signType_neg_one_pow_ne_zero (k : ℕ) : (-1 : SignType) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]; intro h; exact ih (by revert h; cases (-1 : SignType) ^ k <;> decide)
private lemma signType_mul_neg_self {a : SignType} (ha : a ≠ 0) : a * (-a) = -1 := by
  cases a <;> simp_all
private lemma pos_of_ne_zero_fn {n : ℕ} {α : Type*} [Zero α] {x : Fin n → α} (hx : x ≠ 0) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x 0) hx
  · exact hn

private lemma ofFn_take {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : m ≤ n) :
    (List.ofFn x).take m = List.ofFn (fun i : Fin m ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) :=
  List.ext_getElem (by simp [hm]) fun _ _ _ ↦ by simp
private lemma ofFn_drop {n : ℕ} {α : Type*} (x : Fin n → α) (m : ℕ) (hm : m ≤ n) :
    (List.ofFn x).drop m = List.ofFn (fun j : Fin (n - m) ↦ x ⟨m + j.val, by omega⟩) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp
private lemma ofFn_drop_at {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    (List.ofFn x).drop i.val = x i :: (List.ofFn x).drop (i.val + 1) := by
  rw [List.drop_eq_getElem_cons (by simp)]; simp
private lemma ofFn_take_succ {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    (List.ofFn x).take (i.val + 1) = (List.ofFn x).take i.val ++ [x i] := by
  rw [List.take_succ_eq_append_getElem (by simp)]; simp
private lemma ofFn_split_at {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    List.ofFn x = (List.ofFn x).take i.val ++ x i :: (List.ofFn x).drop (i.val + 1) := by
  conv_lhs => rw [← List.take_append_drop i.val (List.ofFn x)]
  rw [ofFn_drop_at]
private lemma ofFn_rev {n : ℕ} {α : Type*} (x : Fin n → α) :
    List.ofFn (x ∘ Fin.rev) = (List.ofFn x).reverse :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]
    congr 1; ext; simp only [Fin.val_rev]; omega
private lemma list_signVariations_le_length_sub_one {R : Type*} [Zero R] [LinearOrder R]
    (l : List R) : List.signVariations l ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    cases l with
    | nil => simp
    | cons _ _ =>
      rw [List.signVariations_cons]; simp only [List.length_cons] at ih ⊢; split_ifs <;> omega

private lemma list_lastSign_eq_pow_mul_firstSign {R : Type*} [Zero R] [LinearOrder R]
    (l : List R) :
    List.lastSign l = (-1 : SignType) ^ List.signVariations l * List.firstSign l := by
  have hstep : ∀ {a b : SignType}, a ≠ 0 → b ≠ 0 →
      b = (-1 : SignType) ^ (if a * b = -1 then 1 else 0) * a := fun {a b} _ _ ↦ by
    cases a <;> cases b <;> simp_all
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a; rw [List.lastSign_cons, List.signVariations_zero_cons, List.firstSign_zero_cons,
        sign_zero]
      split_ifs with hl
      · rw [List.lastSign_eq_zero_iff_firstSign_eq_zero.mp hl, mul_zero]
      · exact ih
    · rw [List.firstSign_cons_of_ne_zero l ha, List.signVariations_cons, List.lastSign_cons]
      by_cases hl : List.firstSign l = 0
      · simp [List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr hl, hl,
          List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp hl)]
      · rw [ite_eq_right (mt List.lastSign_eq_zero_iff_firstSign_eq_zero.mp hl), ih, Nat.add_comm,
          pow_add, mul_assoc]; congr 1; exact hstep (sign_ne_zero.mpr ha) hl
private lemma list_signVariations_sublist_add {R : Type*} [Zero R] [LinearOrder R]
    {l₁ l₂ : List R} (h : List.Sublist l₁ l₂) :
    List.signVariations l₁ + (if List.firstSign l₁ * List.firstSign l₂ = -1 then 1 else 0) ≤
      List.signVariations l₂ := by
  have hne : ∀ {s t : List R}, List.Sublist s t → List.firstSign s ≠ 0 → List.firstSign t ≠ 0 :=
    fun hst hs ht ↦ hs <| List.firstSign_eq_zero_iff.mpr fun x hx ↦
      List.firstSign_eq_zero_iff.mp ht x (hst.subset hx)
  have htri : ∀ {a b c : SignType}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (if a * c = -1 then (1 : ℕ) else 0) ≤
        (if a * b = -1 then 1 else 0) + (if b * c = -1 then 1 else 0) :=
    fun {a b c} _ _ _ ↦ by cases a <;> cases b <;> cases c <;> simp_all
  induction h with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    rw [List.signVariations_cons]; by_cases ha : a = 0
    · subst a; simpa using ih
    · rw [List.firstSign_cons_of_ne_zero l₂ ha]; by_cases hf1 : List.firstSign l₁ = 0
      · simp [hf1]; omega
      · have := htri hf1 (hne h hf1) (sign_ne_zero.mpr ha)
        rw [mul_comm (List.firstSign l₂)] at this; omega
  | @cons_cons l₁ l₂ a h ih =>
    by_cases ha : a = 0
    · subst a; simpa using ih
    · have hself : SignType.sign a * SignType.sign a ≠ -1 := by cases SignType.sign a <;> decide
      rw [List.firstSign_cons_of_ne_zero l₁ ha, List.firstSign_cons_of_ne_zero l₂ ha,
        List.signVariations_cons, List.signVariations_cons, ite_eq_right hself, add_zero]
      by_cases hf1 : List.firstSign l₁ = 0
      · simp [hf1]; omega
      · have := htri (sign_ne_zero.mpr ha) (hne h hf1) hf1
        rw [mul_comm (List.firstSign l₂)] at this; omega
private lemma pairwise_lt_sublist_of_subset {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hsub : ∀ a ∈ l₁, a ∈ l₂) : List.Sublist l₁ l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
  | cons b t ih =>
    rw [List.pairwise_cons] at h₂
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a s =>
      rw [List.pairwise_cons] at h₁
      rcases List.mem_cons.mp (hsub a List.mem_cons_self) with rfl | hamem
      · refine List.Sublist.cons_cons a (ih h₁.2 h₂.2 fun x hx ↦ ?_)
        exact (List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx))).resolve_left
          fun h ↦ lt_irrefl _ (h ▸ h₁.1 x hx)
      · refine List.Sublist.cons b (ih (List.pairwise_cons.mpr h₁) h₂.2 fun x hx ↦ ?_)
        refine (List.mem_cons.mp (hsub x hx)).resolve_left fun hxb ↦ ?_
        subst hxb
        rcases List.mem_cons.mp hx with rfl | hbs
        · exact lt_irrefl _ (h₂.1 x hamem)
        · exact lt_irrefl _ ((h₂.1 a hamem).trans (h₁.1 x hbs))

private lemma ofFn_comp_strictMono_sublist {k n : ℕ} {R : Type*} (x : Fin n → R)
    {f : Fin k → Fin n} (hf : StrictMono f) : List.Sublist (List.ofFn (x ∘ f)) (List.ofFn x) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Sublist.map x (pairwise_lt_sublist_of_subset ?_ (List.pairwise_lt_finRange n)
    fun a _ ↦ List.mem_finRange a)
  rw [List.pairwise_map]; exact (List.pairwise_lt_finRange k).imp fun hab ↦ hf hab
private lemma list_firstSign_filter_ne_zero {R : Type*} [Zero R] [LinearOrder R] (l : List R) :
    List.firstSign (l.filter fun v ↦ decide (v ≠ 0)) = List.firstSign l := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : a = 0; · subst a; simpa using ih
                   · simp [ha]
private lemma list_signVariations_eq_zero_of_forall_sign {R : Type*} [Zero R] [LinearOrder R]
    {l : List R} {u : SignType} (h : ∀ a ∈ l, a ≠ 0 → SignType.sign a = u) :
    List.signVariations l = 0 := by
  have hfirst : ∀ {t : List R}, List.firstSign t ≠ 0 →
      (∀ a ∈ t, a ≠ 0 → SignType.sign a = u) → List.firstSign t = u := fun {t} ↦ by
    induction t with
    | nil => intro hl; exact absurd List.firstSign_nil hl
    | cons a t ih =>
      intro hl ht; by_cases ha : a = 0
      · subst a; rw [List.firstSign_zero_cons] at hl ⊢
        exact ih hl fun b hb ↦ ht b (List.mem_cons_of_mem 0 hb)
      · rw [List.firstSign_cons_of_ne_zero t ha]; exact ht a List.mem_cons_self ha
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.signVariations_cons, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb), add_zero]
    by_cases ha : a = 0
    · subst a; simp
    · by_cases hl : List.firstSign l = 0
      · simp [hl]
      · have hself : u * u ≠ -1 := by cases u <;> decide
        rw [h a List.mem_cons_self ha, hfirst hl fun b hb ↦ h b (List.mem_cons_of_mem a hb),
          ite_eq_right hself]
private lemma firstNonzeroSign_eq_sign_min' {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {x : Fin n → R} (h : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty) :
    firstNonzeroSign x =
      SignType.sign (x ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).min' h)) := by
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0; let i₀ := S.min' h
  have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S h)).2
  rw [firstNonzeroSign_def, ofFn_split_at x i₀, List.firstSign_append]
  have hpre : List.firstSign ((List.ofFn x).take i₀.val) = 0 := by
    rw [ofFn_take x i₀.val i₀.isLt.le, List.firstSign_eq_zero_iff]
    intro a ha; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    by_contra hj; exact Nat.not_le_of_lt j.isLt (Finset.min'_le S ⟨j.val,
      Nat.lt_trans j.isLt i₀.isLt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  rw [ite_eq_left hpre, List.firstSign_cons_of_ne_zero _ hi₀_ne]
private lemma firstNonzeroSign_unitsInt {n : ℕ} (hn : 0 < n) (s : Fin n → ℤˣ) :
    firstNonzeroSign (fun i : Fin n ↦ (s i : ℤ)) = SignType.sign (s ⟨0, hn⟩ : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [firstNonzeroSign_def, List.ofFn_succ,
    List.firstSign_cons_of_ne_zero _ (unitsInt_coe_ne_zero _)]; rfl
private lemma weakSignChanges_alt_unitsInt (r : ℕ) (θ : ℤˣ) :
    weakSignChanges (fun j : Fin (r + 1) ↦ ((θ * (-1 : ℤˣ) ^ j.val : ℤˣ) : ℤ)) = r := by
  induction r generalizing θ with
  | zero => rw [weakSignChanges_def, List.ofFn_succ, List.ofFn_zero, List.signVariations_singleton]
  | succ r ih =>
    rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons]
    have htail : (fun i : Fin (r + 1) ↦ ((θ * (-1 : ℤˣ) ^ i.succ.val : ℤˣ) : ℤ)) =
        fun i : Fin (r + 1) ↦ (((-θ) * (-1 : ℤˣ) ^ i.val : ℤˣ) : ℤ) := by
      ext i; simp only [Fin.val_succ, pow_succ, Units.val_mul, Units.val_neg, Units.val_one]; ring
    rw [htail, ← firstNonzeroSign_def, firstNonzeroSign_unitsInt (Nat.succ_pos r)]
    have hmul : SignType.sign ((θ * (-1 : ℤˣ) ^ (0 : Fin (r + 2)).val : ℤˣ) : ℤ) *
        SignType.sign (((-θ) * (-1 : ℤˣ) ^ (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).val : ℤˣ) : ℤ) =
          -1 := by
      simp only [Fin.val_zero, pow_zero, mul_one, Units.val_neg, Left.sign_neg]
      exact signType_mul_neg_self (sign_unitsInt_ne_zero θ)
    rw [ite_eq_left hmul, ← weakSignChanges_def, ih (-θ)]; omega
private lemma extendSignCompletion {k n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {x : Fin n → R} {f : Fin k → Fin n} (hf : Function.Injective f) {t : Fin k → ℤˣ}
    (ht : IsSignCompletion (x ∘ f) t) :
    ∃ s : Fin n → ℤˣ, IsSignCompletion x s ∧ s ∘ f = t := by
  refine ⟨fun j ↦ if h : ∃ a : Fin k, f a = j then t h.choose
      else unitsIntOfSign (SignType.sign (x j)), ?_, ?_⟩
  · intro j hj; dsimp only; by_cases h : ∃ a : Fin k, f a = j
    · rw [dite_eq_left h]; generalize ha : h.choose = a
      have hfa : f a = j := ha ▸ h.choose_spec; subst hfa; exact ht a hj
    · rw [dite_eq_right h]; exact (sign_unitsIntOfSign (sign_ne_zero.mpr hj)).symm
  · ext a; have h : ∃ b : Fin k, f b = f a := ⟨a, rfl⟩
    simp only [Function.comp_apply, dite_eq_left h, hf h.choose_spec]

end PrivateHelpers

/-! ### 3. Core API, bounds, zero-count, endpoint signs, and order reversal -/
section CoreAPI
variable {R : Type*} [Zero R] [LinearOrder R]

@[simp, grind =] theorem weakSignChanges_zero {n : ℕ} : weakSignChanges (0 : Fin n → R) = 0 :=
  List.signVariations_eq_zero_of_forall_eq_zero fun _ ha ↦ by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; rfl
@[simp, grind =] theorem strongSignChanges_zero {n : ℕ} : strongSignChanges (0 : Fin n → R) = n :=
  by rw [strongSignChanges_def, ite_eq_left rfl]
@[simp, grind =] theorem firstNonzeroSign_zero {n : ℕ} : firstNonzeroSign (0 : Fin n → R) = 0 :=
  List.firstSign_eq_zero_iff.mpr fun _ ha ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; rfl
@[simp, grind =] theorem lastNonzeroSign_zero {n : ℕ} : lastNonzeroSign (0 : Fin n → R) = 0 :=
  List.lastSign_eq_zero_iff.mpr fun _ ha ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; rfl
@[simp, grind =] theorem firstStrongSign_zero {n : ℕ} : firstStrongSign (0 : Fin n → R) = 0 := by
  rw [firstStrongSign_def, dite_eq_right (by simp)]
@[simp, grind =] theorem lastStrongSign_zero {n : ℕ} : lastStrongSign (0 : Fin n → R) = 0 := by
  rw [lastStrongSign_def, dite_eq_right (by simp)]
theorem weakSignChanges_of_n_eq_zero (x : Fin 0 → R) : weakSignChanges x = 0 := by
  rw [Subsingleton.elim x 0, weakSignChanges_zero]
theorem strongSignChanges_of_n_eq_zero (x : Fin 0 → R) : strongSignChanges x = 0 := by
  rw [Subsingleton.elim x 0, strongSignChanges_zero]

/-- Every vector `x : Fin n → R` admits at least one sign completion `s : Fin n → ℤˣ`. -/
theorem exists_isSignCompletion {n : ℕ} (x : Fin n → R) :
    ∃ s : Fin n → ℤˣ, IsSignCompletion x s :=
  ⟨fun i ↦ unitsIntOfSign (SignType.sign (x i)),
    fun _ hi ↦ (sign_unitsIntOfSign (sign_ne_zero.mpr hi)).symm⟩

/-- Every nonzero vector `x : Fin n → R` admits a sign completion attaining
`strongSignChanges x`. -/
theorem exists_isSignCompletion_strongSignChanges {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) :
    ∃ s : Fin n → ℤˣ,
      IsSignCompletion x s ∧ weakSignChanges (fun i ↦ (s i : ℤ)) = strongSignChanges x := by
  rw [strongSignChanges_def, ite_eq_right hx]
  let S := Finset.univ.filter (IsSignCompletion x)
  have hS : S.Nonempty := let ⟨s, hs⟩ := exists_isSignCompletion x
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_mem_eq_sup S hS
    (fun s ↦ weakSignChanges (fun i ↦ (s i : ℤ)))
  exact ⟨s, (Finset.mem_filter.mp hsS).2, hmax.symm⟩

/-- Any sign completion of `x` has at most `strongSignChanges x` weak sign variations. -/
theorem weakSignChanges_le_strongSignChanges_of_isSignCompletion {n : ℕ} {x : Fin n → R}
    (hx : x ≠ 0) {s : Fin n → ℤˣ} (hs : IsSignCompletion x s) :
    weakSignChanges (fun i ↦ (s i : ℤ)) ≤ strongSignChanges x := by
  rw [strongSignChanges_def, ite_eq_right hx]
  exact Finset.le_sup (f := fun t : Fin n → ℤˣ ↦ weakSignChanges (fun i ↦ (t i : ℤ)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- For a vector with no zero entries, `strongSignChanges` and `weakSignChanges` coincide. -/
theorem strongSignChanges_eq_weakSignChanges_of_forall_ne_zero {n : ℕ} {x : Fin n → R}
    (hx : ∀ i : Fin n, x i ≠ 0) : strongSignChanges x = weakSignChanges x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [strongSignChanges_of_n_eq_zero, weakSignChanges_of_n_eq_zero]
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges
      fun h0 ↦ hx ⟨0, hn⟩ (congr_fun h0 ⟨0, hn⟩)
    rw [← hmax, weakSignChanges_def, weakSignChanges_def]
    refine List.signVariations_congr ?_
    simp only [List.map_ofFn]; congr 1; ext i; exact (hs i (hx i)).symm

/-- Every vector `x : Fin n → R` has at most `n - 1` weak sign variations. -/
theorem weakSignChanges_le_sub_one {n : ℕ} (x : Fin n → R) : weakSignChanges x ≤ n - 1 := by
  simpa [weakSignChanges_def] using list_signVariations_le_length_sub_one (List.ofFn x)
/-- Every nonzero vector `x : Fin n → R` has at most `n - 1` strong sign variations. -/
theorem strongSignChanges_le_sub_one_of_ne_zero {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) :
    strongSignChanges x ≤ n - 1 := by
  obtain ⟨_, _, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
  exact hmax ▸ weakSignChanges_le_sub_one _
/-- Every vector `x : Fin n → R` satisfies `strongSignChanges x ≤ n`. -/
theorem strongSignChanges_le {n : ℕ} (x : Fin n → R) : strongSignChanges x ≤ n := by
  by_cases hx : x = 0
  · rw [hx, strongSignChanges_zero]
  · exact (strongSignChanges_le_sub_one_of_ne_zero hx).trans (Nat.sub_le n 1)
/-- If `strongSignChanges x < n`, then `x ≠ 0`. -/
theorem ne_zero_of_strongSignChanges_lt {n : ℕ} {x : Fin n → R} (h : strongSignChanges x < n) :
    x ≠ 0 := by rintro rfl; rw [strongSignChanges_zero] at h; exact lt_irrefl n h

/-- Weak sign variations never increase upon passing to a strictly increasing subsequence. -/
theorem weakSignChanges_comp_strictMono_le {k n : ℕ} (x : Fin n → R) {f : Fin k → Fin n}
    (hf : StrictMono f) : weakSignChanges (x ∘ f) ≤ weakSignChanges x := by
  have h := list_signVariations_sublist_add (ofFn_comp_strictMono_sublist x hf)
  rw [weakSignChanges_def, weakSignChanges_def]; omega

/-- Every vector satisfies `weakSignChanges x ≤ strongSignChanges x`. -/
theorem weakSignChanges_le_strongSignChanges {n : ℕ} (x : Fin n → R) :
    weakSignChanges x ≤ strongSignChanges x := by
  by_cases hx : x = 0
  · rw [hx, weakSignChanges_zero, strongSignChanges_zero]; exact Nat.zero_le n
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
    rw [← hmax, weakSignChanges_def, weakSignChanges_def, ← List.signVariations_filter_ne_zero,
      List.ofFn_eq_map, List.filter_map, List.ofFn_eq_map]
    have hcongr : List.signVariations (((List.finRange n).filter (fun i ↦ !decide (x i = 0))).map x)
        = List.signVariations (((List.finRange n).filter (fun i ↦ !decide (x i = 0))).map
          fun i ↦ (s i : ℤ)) := List.signVariations_congr <| by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i hi ↦ hs i (by simpa using (List.mem_filter.mp hi).2)
    have hle := list_signVariations_sublist_add
      ((List.filter_sublist (l := List.finRange n) (p := fun i ↦ !decide (x i = 0))).map
        fun i ↦ (s i : ℤ))
    change List.signVariations (((List.finRange n).filter (fun i ↦ !decide (x i = 0))).map x) ≤ _
    rw [hcongr]; omega

/-- The number of zero coordinates of `x : Fin n → R` is at most `strongSignChanges x`. -/
theorem card_zero_le_strongSignChanges {n : ℕ} (x : Fin n → R) :
    (Finset.univ.filter fun i : Fin n ↦ x i = 0).card ≤ strongSignChanges x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hx : x = 0
    · rw [hx, strongSignChanges_zero]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))
    · let y : Fin n → R := x ∘ Fin.succ
      have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = 0).card =
          (if x 0 = 0 then 1 else 0) + (Finset.univ.filter fun j : Fin n ↦ y j = 0).card := by
        simp only [Finset.card_filter, Fin.sum_univ_succ]; rfl
      by_cases hy : y = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext <| Fin.cases h0 fun j ↦ congr_fun hy j)
        let u₀ := unitsIntOfSign (SignType.sign (x 0))
        have hs : IsSignCompletion x (fun i : Fin (n + 1) ↦ u₀ * (-1 : ℤˣ) ^ i.val) :=
          Fin.cases (fun _ ↦ by simpa [u₀] using (sign_unitsIntOfSign (sign_ne_zero.mpr hx0)).symm)
            (fun j hj ↦ absurd (congr_fun hy j) hj)
        have hle := weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs
        rw [weakSignChanges_alt_unitsInt n u₀] at hle
        rw [hcard, ite_eq_right hx0, Nat.zero_add]
        exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans hle
      · obtain ⟨t, ht, htmax⟩ := exists_isSignCompletion_strongSignChanges hy
        have hih := htmax ▸ ih y; have hn : 0 < n := pos_of_ne_zero_fn hy
        by_cases hx0 : x 0 = 0
        · let s : Fin (n + 1) → ℤˣ := Fin.cons (-t ⟨0, hn⟩) t
          have hcons : weakSignChanges (fun i ↦ (s i : ℤ)) =
              1 + weakSignChanges (fun j ↦ (t j : ℤ)) := by
            rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons]
            change (if SignType.sign ((-t ⟨0, hn⟩ : ℤˣ) : ℤ) *
                firstNonzeroSign (fun j ↦ (t j : ℤ)) = -1 then 1 else 0) +
                weakSignChanges (fun j ↦ (t j : ℤ)) = _
            rw [firstNonzeroSign_unitsInt hn t, Units.val_neg, Left.sign_neg,
              mul_comm, signType_mul_neg_self (sign_unitsInt_ne_zero _), ite_eq_left rfl]
          have hle := weakSignChanges_le_strongSignChanges_of_isSignCompletion hx
            (s := s) (Fin.cases (fun h0 ↦ absurd hx0 h0) ht)
          rw [hcard, ite_eq_left hx0]; omega
        · let s : Fin (n + 1) → ℤˣ := Fin.cons (unitsIntOfSign (SignType.sign (x 0))) t
          have hle1 : weakSignChanges (fun j ↦ (t j : ℤ)) ≤
              weakSignChanges (fun i ↦ (s i : ℤ)) := by
            rw [weakSignChanges_def, weakSignChanges_def, List.ofFn_succ, List.signVariations_cons]
            change _ ≤ _ + List.signVariations (List.ofFn fun j : Fin n ↦ (t j : ℤ)); omega
          have hle2 := weakSignChanges_le_strongSignChanges_of_isSignCompletion hx (s := s)
            (Fin.cases (fun _ ↦ (sign_unitsIntOfSign (sign_ne_zero.mpr hx0)).symm) ht)
          rw [hcard, ite_eq_right hx0, Nat.zero_add]; omega

@[simp] theorem weakSignChanges_rev {n : ℕ} (x : Fin n → R) :
    weakSignChanges (x ∘ Fin.rev) = weakSignChanges x := by
  rw [weakSignChanges_def, weakSignChanges_def, ofFn_rev, List.signVariations_reverse]
@[simp] theorem firstNonzeroSign_rev {n : ℕ} (x : Fin n → R) :
    firstNonzeroSign (x ∘ Fin.rev) = lastNonzeroSign x := by
  rw [firstNonzeroSign_def, lastNonzeroSign_def, ofFn_rev, List.firstSign_reverse]
@[simp] theorem lastNonzeroSign_rev {n : ℕ} (x : Fin n → R) :
    lastNonzeroSign (x ∘ Fin.rev) = firstNonzeroSign x := by
  rw [lastNonzeroSign_def, firstNonzeroSign_def, ofFn_rev, List.lastSign_reverse]

@[simp] theorem strongSignChanges_rev {n : ℕ} (x : Fin n → R) :
    strongSignChanges (x ∘ Fin.rev) = strongSignChanges x := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hx' : x ∘ Fin.rev ≠ 0 := fun h ↦ hx (by ext i; simpa using congr_fun h (Fin.rev i))
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx'
      rw [← hmax, ← weakSignChanges_rev (fun i ↦ (s i : ℤ))]
      exact weakSignChanges_le_strongSignChanges_of_isSignCompletion hx fun i hi ↦ by
        simpa [Function.comp_apply, Fin.rev_rev] using hs (Fin.rev i) (by simpa using hi)
    · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
      rw [← hmax, ← weakSignChanges_rev (fun i ↦ (s i : ℤ))]
      exact weakSignChanges_le_strongSignChanges_of_isSignCompletion hx'
        fun i hi ↦ hs (Fin.rev i) hi

@[simp] theorem firstStrongSign_rev {n : ℕ} (x : Fin n → R) :
    firstStrongSign (x ∘ Fin.rev) = lastStrongSign x := by
  rw [firstStrongSign_def, lastStrongSign_def]
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  let S' := Finset.univ.filter fun i : Fin n ↦ (x ∘ Fin.rev) i ≠ 0
  have hiff : S'.Nonempty ↔ S.Nonempty :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2⟩⟩,
     fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
       by simpa [Function.comp_apply, Fin.rev_rev] using (Finset.mem_filter.mp hi).2⟩⟩⟩
  by_cases hS : S.Nonempty
  · have hS' : S'.Nonempty := hiff.mpr hS
    rw [dite_eq_left hS', dite_eq_left hS]
    have hmin : S'.min' hS' = Fin.rev (S.max' hS) := le_antisymm
      (Finset.min'_le S' (Fin.rev (S.max' hS)) <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.comp_apply, Fin.rev_rev] using
          (Finset.mem_filter.mp (Finset.max'_mem S hS)).2⟩)
      (Finset.le_min' S' hS' (Fin.rev (S.max' hS)) fun i hi ↦ Fin.rev_le_rev.mp <| by
        simpa [Fin.rev_rev] using Finset.le_max' S (Fin.rev i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
    change (-1 : SignType) ^ (S'.min' hS').val * SignType.sign ((x ∘ Fin.rev) (S'.min' hS')) = _
    rw [hmin, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
    congr 2; rw [Nat.add_comm, ← Nat.sub_sub]
  · rw [dite_eq_right (mt hiff.mp hS), dite_eq_right hS]

@[simp] theorem lastStrongSign_rev {n : ℕ} (x : Fin n → R) :
    lastStrongSign (x ∘ Fin.rev) = firstStrongSign x := by
  have h := firstStrongSign_rev (x ∘ Fin.rev)
  have hcomp : (x ∘ Fin.rev) ∘ Fin.rev = x := by ext i; simp
  rw [hcomp] at h; exact h.symm

/-- Every `S⁺`-maximizing sign completion of a nonzero vector `x : Fin n → R` starts with
`firstStrongSign x`. -/
theorem sign_zero_eq_firstStrongSign_of_strongSignChanges {n : ℕ} (hn : 0 < n)
    {x : Fin n → R} (hx : x ≠ 0) {s : Fin n → ℤˣ} (hs : IsSignCompletion x s)
    (hmax : weakSignChanges (fun i ↦ (s i : ℤ)) = strongSignChanges x) :
    SignType.sign (s ⟨0, hn⟩ : ℤ) = firstStrongSign x := by
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty; apply hx; ext i; by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.min' hS
  have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  rw [firstStrongSign_def, dite_eq_left hS]
  change SignType.sign (s ⟨0, hn⟩ : ℤ) = (-1 : SignType) ^ i₀.val * SignType.sign (x i₀)
  let s' : Fin n → ℤˣ := fun i ↦ if i.val < i₀.val then s i₀ * (-1 : ℤˣ) ^ (i₀.val - i.val) else s i
  have hs' : IsSignCompletion x s' := fun i hi ↦ by
    by_cases hlt : i.val < i₀.val
    · exact absurd (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        (Nat.not_le_of_lt hlt)
    · simp only [s', ite_eq_right hlt]; exact hs i hi
  have hsplit : ∀ (t : Fin n → ℤˣ),
      weakSignChanges (fun i ↦ (t i : ℤ)) =
        List.signVariations ((List.ofFn fun i ↦ (t i : ℤ)).take (i₀.val + 1)) +
          List.signVariations ((List.ofFn fun i ↦ (t i : ℤ)).drop i₀.val) := fun t ↦ by
    rw [weakSignChanges_def, ofFn_take_succ (fun i ↦ (t i : ℤ)) i₀,
      ofFn_drop_at (fun i ↦ (t i : ℤ)) i₀]
    conv_lhs => rw [ofFn_split_at (fun i ↦ (t i : ℤ)) i₀]
    exact List.signVariations_append_cons_of_ne_zero _ _ (unitsInt_coe_ne_zero (t i₀))
  have hs'_pre : List.signVariations ((List.ofFn fun i ↦ (s' i : ℤ)).take (i₀.val + 1)) =
    i₀.val := by
    rw [ofFn_take _ (i₀.val + 1) i₀.isLt, ← weakSignChanges_def]
    have hsq : ∀ k : ℕ, (-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ k = 1 := fun k ↦ by rw [← mul_pow]; norm_num
    have hfun : (fun j : Fin (i₀.val + 1) ↦ (s' ⟨j.val, Nat.lt_of_lt_of_le j.isLt i₀.isLt⟩ : ℤ)) =
        fun j : Fin (i₀.val +
          1) ↦ (((s i₀ * (-1 : ℤˣ) ^ i₀.val) * (-1 : ℤˣ) ^ j.val : ℤˣ) : ℤ) := by
      ext j; simp only [s']; split_ifs with hlt
      · rw [mul_assoc]; congr 2
        calc (-1 : ℤˣ) ^ (i₀.val - j.val)
            = (-1 : ℤˣ) ^ (i₀.val - j.val + j.val) * (-1 : ℤˣ) ^ j.val := by
              rw [pow_add, mul_assoc, hsq, mul_one]
          _ = (-1 : ℤˣ) ^ i₀.val * (-1 : ℤˣ) ^ j.val := by rw [Nat.sub_add_cancel hlt.le]
      · have hj : j.val = i₀.val := by omega
        rw [show (⟨j.val, Nat.lt_of_lt_of_le j.isLt i₀.isLt⟩ : Fin n) = i₀ from Fin.ext hj, hj,
          mul_assoc, hsq, mul_one]
    rw [hfun, weakSignChanges_alt_unitsInt]
  have hs'_suf : (List.ofFn fun i ↦ (s' i : ℤ)).drop i₀.val =
      (List.ofFn fun i ↦ (s i : ℤ)).drop i₀.val :=
    List.ext_getElem (by simp) fun r _ _ ↦ by
      simp only [List.getElem_drop, List.getElem_ofFn, s',
        ite_eq_right (show ¬ (i₀.val + r < i₀.val) by omega)]
  let lpre := (List.ofFn fun i ↦ (s i : ℤ)).take (i₀.val + 1)
  have hle_max := hmax ▸ weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs'
  rw [hsplit s', hsplit s, hs'_pre, hs'_suf] at hle_max
  change i₀.val + _ ≤ List.signVariations lpre + _ at hle_max
  have hlen : lpre.length = i₀.val + 1 := by simp [lpre]
  have hle_i0 := list_signVariations_le_length_sub_one lpre; rw [hlen] at hle_i0
  have hpar := list_lastSign_eq_pow_mul_firstSign lpre
  rw [show List.signVariations lpre = i₀.val by omega,
    show lpre = List.ofFn fun j : Fin (i₀.val +
      1) ↦ (s ⟨j.val, Nat.lt_of_lt_of_le j.isLt i₀.isLt⟩ : ℤ) from
      ofFn_take _ (i₀.val + 1) i₀.isLt,
    ← firstNonzeroSign_def, firstNonzeroSign_unitsInt (Nat.succ_pos _) _,
    ← lastNonzeroSign_def, ← firstNonzeroSign_rev,
    show ((fun j : Fin (i₀.val +
      1) ↦ (s ⟨j.val, Nat.lt_of_lt_of_le j.isLt i₀.isLt⟩ : ℤ)) ∘ Fin.rev) =
      fun j ↦ (s ⟨(Fin.rev j).val, Nat.lt_of_lt_of_le (Fin.rev j).isLt i₀.isLt⟩ : ℤ) from rfl,
    firstNonzeroSign_unitsInt (Nat.succ_pos _)
      (fun j : Fin (i₀.val + 1) ↦ s ⟨(Fin.rev j).val, Nat.lt_of_lt_of_le (Fin.rev j).isLt i₀.isLt⟩),
    show (⟨(Fin.rev (⟨0, Nat.succ_pos i₀.val⟩ : Fin (i₀.val + 1))).val,
      Nat.lt_of_lt_of_le (Fin.rev _).isLt i₀.isLt⟩ : Fin n) = i₀ from Fin.ext (by simp),
    ← hs i₀ hi₀_ne] at hpar
  conv_lhs => rw [← one_mul (SignType.sign (s ⟨0, hn⟩ : ℤ)),
    ← signType_neg_one_pow_mul_self i₀.val, mul_assoc, ← hpar]

/-- Every `S⁺`-maximizing sign completion of a nonzero vector `x : Fin n → R` ends with
`lastStrongSign x`. -/
theorem sign_last_eq_lastStrongSign_of_strongSignChanges {n : ℕ} (hn : 0 < n)
    {x : Fin n → R} (hx : x ≠ 0) {s : Fin n → ℤˣ} (hs : IsSignCompletion x s)
    (hmax : weakSignChanges (fun i ↦ (s i : ℤ)) = strongSignChanges x) :
    SignType.sign (s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) = lastStrongSign x := by
  have hx' : x ∘ Fin.rev ≠ 0 := fun h ↦ hx (by ext i; simpa using congr_fun h (Fin.rev i))
  have hmax' : weakSignChanges (fun i ↦ ((s ∘ Fin.rev) i : ℤ)) =
      strongSignChanges (x ∘ Fin.rev) := by
    rw [strongSignChanges_rev, ← hmax]; exact weakSignChanges_rev (fun i ↦ (s i : ℤ))
  have h0 := sign_zero_eq_firstStrongSign_of_strongSignChanges hn hx' (fun i hi ↦ hs (Fin.rev i) hi)
    hmax'
  rw [firstStrongSign_rev] at h0; simpa [Function.comp_apply, Fin.rev] using h0

/-- If the first entry of `x` is nonzero, then `firstStrongSign x = SignType.sign (x 0)`. -/
theorem firstStrongSign_eq_sign_zero_of_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → R}
    (h0 : x ⟨0, hn⟩ ≠ 0) : firstStrongSign x = SignType.sign (x ⟨0, hn⟩) := by
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  have hmem : (⟨0, hn⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  have hS : S.Nonempty := ⟨⟨0, hn⟩, hmem⟩
  rw [firstStrongSign_def, dite_eq_left hS]
  change (-1 : SignType) ^ (S.min' hS).val * SignType.sign (x (S.min' hS)) = _
  rw [show S.min' hS = ⟨0, hn⟩ from le_antisymm (Finset.min'_le S _ hmem) (Nat.zero_le _)]; simp

/-- If the last entry of `x` is nonzero, then `lastStrongSign x = SignType.sign (x (n - 1))`. -/
theorem lastStrongSign_eq_sign_last_of_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → R}
    (hlast : x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≠ 0) :
    lastStrongSign x = SignType.sign (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  rw [← firstStrongSign_rev]; simpa [Fin.rev] using firstStrongSign_eq_sign_zero_of_ne_zero hn
    (show (x ∘ Fin.rev) ⟨0, hn⟩ ≠ 0 by simpa [Fin.rev] using hlast)

theorem firstNonzeroSign_ne_zero_iff {n : ℕ} (x : Fin n → R) : firstNonzeroSign x ≠ 0 ↔ x ≠ 0 := by
  rw [firstNonzeroSign_def, ne_eq, List.firstSign_eq_zero_iff, not_iff_not]
  exact ⟨fun h ↦ funext fun i ↦ h (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩),
    fun h _ ha ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; simp [h]⟩
theorem lastNonzeroSign_ne_zero_iff {n : ℕ} (x : Fin n → R) : lastNonzeroSign x ≠ 0 ↔ x ≠ 0 := by
  rw [← firstNonzeroSign_rev, firstNonzeroSign_ne_zero_iff]
  exact ⟨fun h h0 ↦ h (by subst h0; rfl),
    fun h h0 ↦ h (by ext i; simpa using congr_fun h0 (Fin.rev i))⟩
theorem firstStrongSign_ne_zero_iff {n : ℕ} (x : Fin n → R) : firstStrongSign x ≠ 0 ↔ x ≠ 0 := by
  rw [firstStrongSign_def]; let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  by_cases hS : S.Nonempty
  · rw [dite_eq_left hS]
    have hi₀ : x (S.min' hS) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨fun _ h0 ↦ hi₀ (congr_fun h0 _),
      fun _ ↦ mul_ne_zero (signType_neg_one_pow_ne_zero _) (sign_ne_zero.mpr hi₀)⟩
  · rw [dite_eq_right hS]
    have h0 : x = 0 := by
      ext i; by_contra hi; exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp [h0]
theorem lastStrongSign_ne_zero_iff {n : ℕ} (x : Fin n → R) : lastStrongSign x ≠ 0 ↔ x ≠ 0 := by
  rw [← firstStrongSign_rev, firstStrongSign_ne_zero_iff]
  exact ⟨fun h h0 ↦ h (by subst h0; rfl),
    fun h h0 ↦ h (by ext i; simpa using congr_fun h0 (Fin.rev i))⟩

/-- Parity relation between the first and last nonzero signs of `x`. -/
theorem lastNonzeroSign_eq_pow_mul_firstNonzeroSign {n : ℕ} (x : Fin n → R) :
    lastNonzeroSign x = (-1 : SignType) ^ weakSignChanges x * firstNonzeroSign x :=
  list_lastSign_eq_pow_mul_firstSign (List.ofFn x)

/-- Parity relation between the first and last strong signs of `x`. -/
theorem lastStrongSign_eq_pow_mul_firstStrongSign {n : ℕ} (x : Fin n → R) :
    lastStrongSign x = (-1 : SignType) ^ strongSignChanges x * firstStrongSign x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hn : 0 < n := pos_of_ne_zero_fn hx
    obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
    have hpar := lastNonzeroSign_eq_pow_mul_firstNonzeroSign (fun i : Fin n ↦ (s i : ℤ))
    rw [firstNonzeroSign_unitsInt hn s, ← firstNonzeroSign_rev,
      show ((fun i : Fin n ↦ (s i : ℤ)) ∘ Fin.rev) = fun i ↦ ((s ∘ Fin.rev) i : ℤ) from rfl,
      firstNonzeroSign_unitsInt hn (s ∘ Fin.rev),
      show (s ∘ Fin.rev) ⟨0, hn⟩ = s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ by simp [Fin.rev],
      sign_zero_eq_firstStrongSign_of_strongSignChanges hn hx hs hmax,
      sign_last_eq_lastStrongSign_of_strongSignChanges hn hx hs hmax, hmax] at hpar
    exact hpar

/-- If `weakSignChanges x = 0`, then every nonzero coordinate of `x` has sign
`firstNonzeroSign x`. -/
theorem sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero {n : ℕ} {x : Fin n → R}
    (h0 : weakSignChanges x = 0) {i : Fin n} (hi : x i ≠ 0) :
    SignType.sign (x i) = firstNonzeroSign x := by
  have hv : List.signVariations ((List.ofFn x).take i.val ++ [x i]) = 0 := by
    have := List.signVariations_append_cons_of_ne_zero
      ((List.ofFn x).take i.val) ((List.ofFn x).drop (i.val + 1)) hi
    rw [← ofFn_split_at x i] at this; change weakSignChanges x = _ at this; omega
  have hpar := list_lastSign_eq_pow_mul_firstSign ((List.ofFn x).take i.val ++ [x i])
  rw [hv, pow_zero, one_mul, List.lastSign_append, List.lastSign_singleton,
    ite_eq_right (sign_ne_zero.mpr hi)] at hpar
  rw [hpar, firstNonzeroSign_def]
  conv_rhs => rw [ofFn_split_at x i]
  rw [List.firstSign_append, List.firstSign_append, List.firstSign_singleton,
    List.firstSign_cons_of_ne_zero _ hi]

/-- Strong sign variations never increase upon passing to a strictly increasing subsequence. -/
theorem strongSignChanges_comp_strictMono_le {k n : ℕ} (x : Fin n → R) {f : Fin k → Fin n}
    (hf : StrictMono f) : strongSignChanges (x ∘ f) ≤ strongSignChanges x := by
  by_cases hxf : x ∘ f = 0
  · rw [hxf, strongSignChanges_zero]
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun i : Fin n ↦ x i = 0) := by
      intro i hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hxf a⟩
    have hcard : k = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ (Finset.card_le_card hsub).trans (card_zero_le_strongSignChanges x)
  · have hx : x ≠ 0 := fun h0 ↦ hxf (by ext a; exact congr_fun h0 (f a))
    obtain ⟨t, ht, hmax⟩ := exists_isSignCompletion_strongSignChanges hxf
    obtain ⟨s, hs, hsf⟩ := extendSignCompletion hf.injective ht
    rw [← hmax, ← hsf]
    exact (weakSignChanges_comp_strictMono_le (fun i ↦ (s i : ℤ)) hf).trans
      (weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)

/-- If a nonzero strictly monotone subsequence preserves `weakSignChanges`, it preserves
`firstNonzeroSign`. -/
theorem firstNonzeroSign_comp_strictMono_eq_of_eq {k n : ℕ} {x : Fin n → R} {f : Fin k → Fin n}
    (hf : StrictMono f) (hxf : x ∘ f ≠ 0) (heq : weakSignChanges (x ∘ f) = weakSignChanges x) :
    firstNonzeroSign (x ∘ f) = firstNonzeroSign x := by
  have hle := list_signVariations_sublist_add (ofFn_comp_strictMono_sublist x hf)
  rw [← weakSignChanges_def, ← weakSignChanges_def, heq,
    ← firstNonzeroSign_def, ← firstNonzeroSign_def] at hle
  have h1 : firstNonzeroSign (x ∘ f) ≠ 0 := (firstNonzeroSign_ne_zero_iff _).mpr hxf
  have h2 : firstNonzeroSign x ≠ 0 :=
    (firstNonzeroSign_ne_zero_iff _).mpr fun h0 ↦ hxf (by ext a; exact congr_fun h0 (f a))
  have hm : firstNonzeroSign (x ∘ f) * firstNonzeroSign x ≠ -1 := fun h ↦ by
    rw [ite_eq_left h] at hle; omega
  revert h1 h2 hm; cases firstNonzeroSign (x ∘ f) <;> cases firstNonzeroSign x <;> decide

/-- If a nonzero strictly monotone subsequence preserves `weakSignChanges`, it preserves
`lastNonzeroSign`. -/
theorem lastNonzeroSign_comp_strictMono_eq_of_eq {k n : ℕ} {x : Fin n → R} {f : Fin k → Fin n}
    (hf : StrictMono f) (hxf : x ∘ f ≠ 0) (heq : weakSignChanges (x ∘ f) = weakSignChanges x) :
    lastNonzeroSign (x ∘ f) = lastNonzeroSign x := by
  have hcomp : (x ∘ Fin.rev) ∘ (Fin.rev ∘ f ∘ Fin.rev) = (x ∘ f) ∘ Fin.rev := by ext a; simp
  have h1 := firstNonzeroSign_comp_strictMono_eq_of_eq (x := x ∘ Fin.rev)
    (f := Fin.rev ∘ f ∘ Fin.rev) (fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)))
    (by rw [hcomp]; exact fun h0 ↦ hxf (by ext a; simpa using congr_fun h0 (Fin.rev a)))
    (by rw [hcomp]; simpa using heq)
  rwa [hcomp, firstNonzeroSign_rev, firstNonzeroSign_rev] at h1
/-- If a nonzero strictly monotone subsequence preserves `strongSignChanges`, it preserves
`firstStrongSign`. -/
theorem firstStrongSign_comp_strictMono_eq_of_eq {k n : ℕ} {x : Fin n → R} {f : Fin k → Fin n}
    (hf : StrictMono f) (hxf : x ∘ f ≠ 0)
    (heq : strongSignChanges (x ∘ f) = strongSignChanges x) :
    firstStrongSign (x ∘ f) = firstStrongSign x := by
  have hx : x ≠ 0 := fun h0 ↦ hxf (by ext a; exact congr_fun h0 (f a))
  have hk : 0 < k := pos_of_ne_zero_fn hxf; have hn : 0 < n := pos_of_ne_zero_fn hx
  obtain ⟨t, ht, hmax_t⟩ := exists_isSignCompletion_strongSignChanges hxf
  obtain ⟨s, hs, hsf⟩ := extendSignCompletion hf.injective ht
  have hweq_t : weakSignChanges ((fun i ↦ (s i : ℤ)) ∘ f) = strongSignChanges x := by
    change weakSignChanges (fun j ↦ ((s ∘ f) j : ℤ)) = _; rw [hsf, hmax_t, heq]
  have hmax_s : weakSignChanges (fun i ↦ (s i : ℤ)) = strongSignChanges x :=
    le_antisymm (weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)
      (hweq_t ▸ weakSignChanges_comp_strictMono_le _ hf)
  have hfirst := firstNonzeroSign_comp_strictMono_eq_of_eq hf
    (fun h0 ↦ unitsInt_coe_ne_zero (s (f ⟨0, hk⟩)) (by simpa using congr_fun h0 ⟨0, hk⟩))
    (hweq_t.trans hmax_s.symm)
  rw [show ((fun i ↦ (s i : ℤ)) ∘ f) = fun j ↦ ((s ∘ f) j : ℤ) from rfl, hsf,
    firstNonzeroSign_unitsInt hk t, firstNonzeroSign_unitsInt hn s,
    sign_zero_eq_firstStrongSign_of_strongSignChanges hk hxf ht hmax_t,
    sign_zero_eq_firstStrongSign_of_strongSignChanges hn hx hs hmax_s] at hfirst
  exact hfirst
/-- If a nonzero strictly monotone subsequence preserves `strongSignChanges`, it preserves
`lastStrongSign`. -/
theorem lastStrongSign_comp_strictMono_eq_of_eq {k n : ℕ} {x : Fin n → R} {f : Fin k → Fin n}
    (hf : StrictMono f) (hxf : x ∘ f ≠ 0)
    (heq : strongSignChanges (x ∘ f) = strongSignChanges x) :
    lastStrongSign (x ∘ f) = lastStrongSign x := by
  have hcomp : (x ∘ Fin.rev) ∘ (Fin.rev ∘ f ∘ Fin.rev) = (x ∘ f) ∘ Fin.rev := by ext a; simp
  have h1 := firstStrongSign_comp_strictMono_eq_of_eq (x := x ∘ Fin.rev)
    (f := Fin.rev ∘ f ∘ Fin.rev) (fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)))
    (by rw [hcomp]; exact fun h0 ↦ hxf (by ext a; simpa using congr_fun h0 (Fin.rev a)))
    (by rw [hcomp]; simpa using heq)
  rwa [hcomp, firstStrongSign_rev, firstStrongSign_rev] at h1

end CoreAPI

/-! ### 4. Negation and scalar multiplication symmetries -/

section RingSymmetries

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma list_firstSign_map_mul_left (l : List R) (c : R) :
    List.firstSign (l.map (c * ·)) = SignType.sign c * List.firstSign l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hc : c = 0
    · subst hc; rw [sign_zero, zero_mul, List.firstSign_eq_zero_iff]
      intro _ hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; exact zero_mul _
    · by_cases ha : a = 0
      · subst ha; simp [ih]
      · simp [List.firstSign_cons_of_ne_zero, mul_ne_zero hc ha, ha, sign_mul]

/-- Multiplying every entry by a nonzero scalar preserves `weakSignChanges`. -/
theorem weakSignChanges_smul_of_ne_zero {n : ℕ} {c : R} (hc : c ≠ 0) (x : Fin n → R) :
    weakSignChanges (c • x) = weakSignChanges x := by
  rw [weakSignChanges_def, weakSignChanges_def,
    show List.ofFn (c • x) = (List.ofFn x).map (c * ·) by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl]
  exact List.signVariations_map_mul_left (List.ofFn x) hc

/-- Multiplying every entry by a nonzero scalar preserves `strongSignChanges`. -/
theorem strongSignChanges_smul_of_ne_zero {n : ℕ} {c : R} (hc : c ≠ 0) (x : Fin n → R) :
    strongSignChanges (c • x) = strongSignChanges x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hcx : c • x ≠ 0 := fun h0 ↦ hx (by
      ext i; exact (mul_eq_zero.mp (congr_fun h0 i)).resolve_left hc)
    let u : ℤˣ := unitsIntOfSign (SignType.sign c)
    have hu : SignType.sign (u : ℤ) = SignType.sign c := sign_unitsIntOfSign (sign_ne_zero.mpr hc)
    have hcomp : ∀ (s : Fin n → ℤˣ),
        IsSignCompletion (c • x) s ↔ IsSignCompletion x (fun i ↦ u * s i) := fun s ↦ by
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hs := h i (mul_ne_zero hc hi)
        simp only [Pi.smul_apply, smul_eq_mul, sign_mul, Units.val_mul, ← hu] at hs ⊢
        rw [← one_mul (SignType.sign (x i)), ← sign_unitsInt_mul_self u, mul_assoc, hs]
      · have hs := h i (mul_ne_zero_iff.mp hi).2
        simp only [Pi.smul_apply, smul_eq_mul, sign_mul, Units.val_mul, ← hu] at hs ⊢
        rw [hs, ← mul_assoc, sign_unitsInt_mul_self, one_mul]
    have hinv : ∀ (s : Fin n → ℤˣ),
        weakSignChanges (fun i ↦ ((u * s i : ℤˣ) : ℤ)) = weakSignChanges (fun i ↦ (s i : ℤ)) :=
      fun s ↦ by
        simpa [Pi.smul_def, smul_eq_mul, Units.val_mul] using
          weakSignChanges_smul_of_ne_zero (unitsInt_coe_ne_zero u) (fun i ↦ (s i : ℤ))
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hcx
      rw [← hmax, ← hinv s]
      exact weakSignChanges_le_strongSignChanges_of_isSignCompletion hx ((hcomp s).mp hs)
    · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
      have hu_sq : ∀ i : ℤˣ, u * (u * i) = i := fun i ↦ by
        rcases Int.units_eq_one_or u with h1 | h1 <;> simp [h1]
      rw [← hmax, ← hinv s]
      exact weakSignChanges_le_strongSignChanges_of_isSignCompletion hcx
        ((hcomp (fun i ↦ u * s i)).mpr (by simpa [hu_sq] using hs))

theorem firstNonzeroSign_smul {n : ℕ} (c : R) (x : Fin n → R) :
    firstNonzeroSign (c • x) = SignType.sign c * firstNonzeroSign x := by
  rw [firstNonzeroSign_def, firstNonzeroSign_def,
    show List.ofFn (c • x) = (List.ofFn x).map (c * ·) by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl]
  exact list_firstSign_map_mul_left (List.ofFn x) c

theorem lastNonzeroSign_smul {n : ℕ} (c : R) (x : Fin n → R) :
    lastNonzeroSign (c • x) = SignType.sign c * lastNonzeroSign x := by
  rw [← firstNonzeroSign_rev, ← firstNonzeroSign_rev]; exact firstNonzeroSign_smul c (x ∘ Fin.rev)
theorem firstStrongSign_smul {n : ℕ} (c : R) (x : Fin n → R) :
    firstStrongSign (c • x) = SignType.sign c * firstStrongSign x := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [firstStrongSign_def, firstStrongSign_def]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (c • x) i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) := by ext i; simp [hc]
    simp only [hfilt]; split_ifs with h
    · simp only [Pi.smul_apply, smul_eq_mul, sign_mul]; rw [mul_left_comm]
    · simp
theorem lastStrongSign_smul {n : ℕ} (c : R) (x : Fin n → R) :
    lastStrongSign (c • x) = SignType.sign c * lastStrongSign x := by
  rw [← firstStrongSign_rev, ← firstStrongSign_rev]; exact firstStrongSign_smul c (x ∘ Fin.rev)

@[simp] theorem weakSignChanges_neg {n : ℕ} (x : Fin n → R) :
    weakSignChanges (-x) = weakSignChanges x :=
  neg_one_smul R x ▸ weakSignChanges_smul_of_ne_zero (by simp) x
@[simp] theorem strongSignChanges_neg {n : ℕ} (x : Fin n → R) :
    strongSignChanges (-x) = strongSignChanges x :=
  neg_one_smul R x ▸ strongSignChanges_smul_of_ne_zero (by simp) x
@[simp] theorem firstNonzeroSign_neg {n : ℕ} (x : Fin n → R) :
    firstNonzeroSign (-x) = -firstNonzeroSign x := by
  rw [← neg_one_smul R x, firstNonzeroSign_smul, Left.sign_neg, sign_one, neg_one_mul]
@[simp] theorem lastNonzeroSign_neg {n : ℕ} (x : Fin n → R) :
    lastNonzeroSign (-x) = -lastNonzeroSign x := by
  rw [← neg_one_smul R x, lastNonzeroSign_smul, Left.sign_neg, sign_one, neg_one_mul]
@[simp] theorem firstStrongSign_neg {n : ℕ} (x : Fin n → R) :
    firstStrongSign (-x) = -firstStrongSign x := by
  rw [← neg_one_smul R x, firstStrongSign_smul, Left.sign_neg, sign_one, neg_one_mul]
@[simp] theorem lastStrongSign_neg {n : ℕ} (x : Fin n → R) :
    lastStrongSign (-x) = -lastStrongSign x := by
  rw [← neg_one_smul R x, lastStrongSign_smul, Left.sign_neg, sign_one, neg_one_mul]

end RingSymmetries

/-! ### 5. Zero-extension API and basis vectors -/

section ExtendZeroAPI

theorem extendZero_apply_eq {k n : ℕ} {R : Type*} [Zero R] {f : Fin k → Fin n}
    (hf : Function.Injective f) (z : Fin k → R) (a : Fin k) : extendZero f z (f a) = z a := by
  rw [extendZero_def]; dsimp only
  have h : ∃ b : Fin k, f b = f a := ⟨a, rfl⟩; rw [dite_eq_left h, hf h.choose_spec]
theorem extendZero_apply_of_not_mem {k n : ℕ} {R : Type*} [Zero R] {f : Fin k → Fin n}
    (z : Fin k → R) {j : Fin n} (hj : j ∉ Set.range f) : extendZero f z j = 0 := by
  rw [extendZero_def]; dsimp only; exact dite_eq_right hj
theorem extendZero_comp {k n : ℕ} {R : Type*} [Zero R] {f : Fin k → Fin n}
    (hf : Function.Injective f) (z : Fin k → R) : extendZero f z ∘ f = z :=
  funext fun a ↦ extendZero_apply_eq hf z a
theorem extendZero_eq_zero_iff {k n : ℕ} {R : Type*} [Zero R] {f : Fin k → Fin n}
    (hf : Function.Injective f) (z : Fin k → R) : extendZero f z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ funext fun a ↦ by simpa [extendZero_apply_eq hf z a] using congr_fun h (f a),
    fun h ↦ by subst h; ext j; rw [extendZero_def]; dsimp only; split_ifs <;> rfl⟩

private lemma ofFn_extendZero_filter_ne_zero {k n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {f : Fin k → Fin n} (hf : StrictMono f) (z : Fin k → R) :
    (List.ofFn (extendZero f z)).filter (fun v ↦ decide (v ≠ 0)) =
      (List.ofFn z).filter (fun v ↦ decide (v ≠ 0)) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map]
  let l₁ := (List.finRange n).filter (fun j ↦ decide (extendZero f z j ≠ 0))
  let l₂ := ((List.finRange k).filter (fun a ↦ decide (z a ≠ 0))).map f
  have h1 : l₁.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  have h2 : l₂.Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact ((List.pairwise_lt_finRange k).filter _).imp fun hab ↦ hf hab
  have hmem : ∀ j : Fin n, j ∈ l₁ ↔ j ∈ l₂ := fun j ↦ by
    simp only [l₁, l₂, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_map]
    constructor
    · intro hj; by_cases hr : j ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hr; rw [extendZero_apply_eq hf.injective] at hj; exact ⟨a, hj, rfl⟩
      · exact absurd (extendZero_apply_of_not_mem z hr) hj
    · rintro ⟨a, ha, rfl⟩; rwa [extendZero_apply_eq hf.injective]
  have heq : l₁ = l₂ := List.Sublist.antisymm
    (pairwise_lt_sublist_of_subset h1 h2 fun j hj ↦ (hmem j).mp hj)
    (pairwise_lt_sublist_of_subset h2 h1 fun j hj ↦ (hmem j).mpr hj)
  change l₁.map (extendZero f z) = ((List.finRange k).filter fun a ↦ decide (z a ≠ 0)).map z
  rw [heq, List.map_map]; exact List.map_congr_left fun a _ ↦ extendZero_apply_eq hf.injective z a
/-- Zero-extension along a strictly increasing map preserves `weakSignChanges`. -/
theorem weakSignChanges_extendZero {k n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {f : Fin k → Fin n} (hf : StrictMono f) (z : Fin k → R) :
    weakSignChanges (extendZero f z) = weakSignChanges z := by
  rw [weakSignChanges_def, weakSignChanges_def,
    ← List.signVariations_filter_ne_zero (List.ofFn (extendZero f z)),
    ← List.signVariations_filter_ne_zero (List.ofFn z)]
  have hfilt : ∀ (l : List R),
      l.filter (fun v ↦ !decide (v = 0)) = l.filter (fun v ↦ decide (v ≠ 0)) := fun _ ↦ by simp
  rw [hfilt, hfilt, ofFn_extendZero_filter_ne_zero hf z]
/-- Zero-extension along a strictly increasing map preserves `firstNonzeroSign`. -/
theorem firstNonzeroSign_extendZero {k n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {f : Fin k → Fin n} (hf : StrictMono f) (z : Fin k → R) :
    firstNonzeroSign (extendZero f z) = firstNonzeroSign z := by
  rw [firstNonzeroSign_def, firstNonzeroSign_def,
    ← list_firstSign_filter_ne_zero (List.ofFn (extendZero f z)),
    ← list_firstSign_filter_ne_zero (List.ofFn z), ofFn_extendZero_filter_ne_zero hf z]
/-- Zero-extension along a strictly increasing map preserves `lastNonzeroSign`. -/
theorem lastNonzeroSign_extendZero {k n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {f : Fin k → Fin n} (hf : StrictMono f) (z : Fin k → R) :
    lastNonzeroSign (extendZero f z) = lastNonzeroSign z := by
  rw [lastNonzeroSign_def, lastNonzeroSign_def, ← List.firstSign_reverse, ← List.firstSign_reverse,
    ← list_firstSign_filter_ne_zero (List.ofFn (extendZero f z)).reverse,
    ← list_firstSign_filter_ne_zero (List.ofFn z).reverse,
    List.filter_reverse, List.filter_reverse, ofFn_extendZero_filter_ne_zero hf z]

/-- Multiplying a matrix by a zero-extended vector and restricting to `rows` equals multiplying
the corresponding submatrix by `z`. -/
theorem mulVec_extendZero_comp {m n k r : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (rows : Fin r → Fin m) {cols : Fin k → Fin n}
    (hcols : Function.Injective cols) (z : Fin k → R) :
    (A *ᵥ extendZero cols z) ∘ rows = A.submatrix rows cols *ᵥ z := by
  ext a; simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hcols h]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [extendZero_apply_eq hcols]
  · intro j _ hj; rw [Finset.mem_image] at hj
    rw [extendZero_apply_of_not_mem z fun ⟨b, hb⟩ ↦ hj ⟨b, Finset.mem_univ b, hb⟩, mul_zero]

private lemma single_eq_extendZero {n : ℕ} {R : Type*} [Zero R] [One R] (j : Fin n) :
    Pi.single j (1 : R) = extendZero (fun _ : Fin 1 ↦ j) (fun _ ↦ (1 : R)) := by
  ext i; by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same, extendZero_apply_eq (fun _ _ _ ↦ Subsingleton.elim _ _) _ 0]
  · rw [Pi.single_eq_of_ne hij, extendZero_apply_of_not_mem]; rintro ⟨_, rfl⟩; exact hij rfl

@[simp] theorem weakSignChanges_single {n : ℕ} {R : Type*} [Zero R] [One R] [LinearOrder R]
    (j : Fin n) : weakSignChanges (Pi.single j (1 : R)) = 0 := by
  rw [single_eq_extendZero, weakSignChanges_extendZero (fun a b hab ↦ absurd hab (by omega))]
  exact Nat.eq_zero_of_le_zero (weakSignChanges_le_sub_one _)

section SingleVector
variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
@[simp] theorem firstNonzeroSign_single {n : ℕ} (j : Fin n) :
    firstNonzeroSign (Pi.single j (1 : R)) = 1 := by
  rw [single_eq_extendZero, firstNonzeroSign_extendZero (fun a b hab ↦ absurd hab (by omega)),
    firstNonzeroSign_def, List.ofFn_succ, List.ofFn_zero, List.firstSign_singleton, sign_one]
@[simp] theorem lastNonzeroSign_single {n : ℕ} (j : Fin n) :
    lastNonzeroSign (Pi.single j (1 : R)) = 1 := by
  rw [single_eq_extendZero, lastNonzeroSign_extendZero (fun a b hab ↦ absurd hab (by omega)),
    lastNonzeroSign_def, List.ofFn_succ, List.ofFn_zero, List.lastSign_singleton, sign_one]
end SingleVector

end ExtendZeroAPI

/-! ### 6. Alternating characterizations and block sign-partition -/

section AlternatingAndPartition

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma sign_eq_of_mul_alt_pos {θ : ℤˣ} {k : ℕ} {a : R}
    (h : 0 < (θ : R) * (-1 : R) ^ k * a) :
    SignType.sign a = SignType.sign (θ : ℤ) * (-1 : SignType) ^ k := by
  have h1 : SignType.sign ((θ : R) * (-1 : R) ^ k * a) = 1 := sign_pos h
  rw [sign_mul, sign_mul, sign_intCast, sign_pow, Left.sign_neg, sign_one] at h1
  calc SignType.sign a
      = (SignType.sign (θ : ℤ) * SignType.sign (θ : ℤ)) *
          (((-1 : SignType) ^ k * (-1 : SignType) ^ k) * SignType.sign a) := by
        rw [sign_unitsInt_mul_self, signType_neg_one_pow_mul_self, one_mul, one_mul]
    _ = (SignType.sign (θ : ℤ) * (-1 : SignType) ^ k) *
          (SignType.sign (θ : ℤ) * (-1 : SignType) ^ k * SignType.sign a) := by
        rw [mul_assoc, mul_assoc, mul_assoc]; congr 1
        rw [mul_left_comm (SignType.sign (θ : ℤ)) ((-1 : SignType) ^ k), mul_assoc]
    _ = SignType.sign (θ : ℤ) * (-1 : SignType) ^ k := by rw [h1, mul_one]
private lemma mul_alt_pos_of_sign_eq {θ : ℤˣ} {k : ℕ} {a : R}
    (h : SignType.sign a = SignType.sign (θ : ℤ) * (-1 : SignType) ^ k) :
    0 < (θ : R) * (-1 : R) ^ k * a := by
  rw [← sign_eq_one_iff, sign_mul, sign_mul, sign_intCast, sign_pow, Left.sign_neg, sign_one, h,
    mul_assoc, mul_left_comm ((-1 : SignType) ^ k) (SignType.sign (θ : ℤ)), ← mul_assoc,
    sign_unitsInt_mul_self, signType_neg_one_pow_mul_self, one_mul]
private lemma weakSignChanges_comp_of_alt_pos {n r : ℕ} {x : Fin n → R}
    {idx : Fin (r + 1) → Fin n} {θ : ℤˣ}
    (hpos : ∀ j : Fin (r + 1), 0 < (θ : R) * (-1 : R) ^ j.val * x (idx j)) :
    weakSignChanges (x ∘ idx) = r := by
  refine (?_ : weakSignChanges (x ∘ idx) =
      weakSignChanges (fun j : Fin (r + 1) ↦ ((θ * (-1 : ℤˣ) ^ j.val : ℤˣ) : ℤ))).trans
    (weakSignChanges_alt_unitsInt r θ)
  rw [weakSignChanges_def, weakSignChanges_def]; refine List.signVariations_congr ?_
  simp only [List.map_ofFn]; congr 1; ext j; simp only [Function.comp_apply]
  rw [sign_eq_of_mul_alt_pos (hpos j), Units.val_mul, sign_mul, Units.val_pow_eq_pow_val,
    sign_pow, Units.val_neg, Units.val_one, Left.sign_neg, sign_one]
private lemma isSignCompletion_comp_of_alt_nonneg {n r : ℕ} {x : Fin n → R}
    {idx : Fin (r + 1) → Fin n} {θ : ℤˣ}
    (hnn : ∀ j : Fin (r + 1), 0 ≤ (θ : R) * (-1 : R) ^ j.val * x (idx j)) :
    IsSignCompletion (x ∘ idx) (fun j : Fin (r + 1) ↦ θ * (-1 : ℤˣ) ^ j.val) := fun j hj ↦ by
  have hne : (θ : R) * (-1 : R) ^ j.val * x (idx j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast unitsInt_coe_ne_zero θ)
      (pow_ne_zero _ (by norm_num))) hj
  rw [Function.comp_apply, sign_eq_of_mul_alt_pos (lt_of_le_of_ne (hnn j) hne.symm),
    Units.val_mul, sign_mul, Units.val_pow_eq_pow_val, sign_pow, Units.val_neg, Units.val_one,
    Left.sign_neg, sign_one]

/-- Every nonzero vector `x : Fin n → R` with `r = weakSignChanges x` admits a partition into
`r + 1` contiguous nonempty sign-alternating blocks, each containing at least one nonzero entry,
starting with sign `firstNonzeroSign x`. -/
theorem exists_signBlockPartition {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) :
    let r := weakSignChanges x
    ∃ (σ : ℤˣ) (s : Fin (r + 2) → ℕ),
      SignType.sign (σ : ℤ) = firstNonzeroSign x ∧
        StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (r + 1)) = n ∧
        (∀ b : Fin (r + 1), ∀ k : Fin n,
          s b.castSucc ≤ k.val → k.val < s b.succ → 0 ≤ (σ : R) * (-1 : R) ^ b.val * x k) ∧
        (∀ b : Fin (r + 1), ∃ k : Fin n,
          s b.castSucc ≤ k.val ∧ k.val < s b.succ ∧ x k ≠ 0) := by
  dsimp only; generalize hr : weakSignChanges x = r
  induction r generalizing n with
  | zero =>
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, x k₀ ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    have hn : 0 < n := pos_of_ne_zero_fn hx
    let σ : ℤˣ := unitsIntOfSign (firstNonzeroSign x)
    have hσ : SignType.sign (σ : ℤ) = firstNonzeroSign x :=
      sign_unitsIntOfSign ((firstNonzeroSign_ne_zero_iff x).mpr hx)
    refine ⟨σ, fun i ↦ if i = 0 then 0 else n, hσ, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all, rfl, by simp [Fin.last], ?_, ?_⟩
    · intro b k _ _; fin_cases b; simp only [pow_zero, mul_one]
      by_cases hxk : x k = 0
      · rw [hxk, mul_zero]
      · simpa using (mul_alt_pos_of_sign_eq (k := 0) (θ := σ)
          (by simpa [hσ] using sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero hr hxk)).le
    · intro b; fin_cases b; exact ⟨k₀, Nat.zero_le _, k₀.isLt, hk₀⟩
  | succ r ih =>
    let u := firstNonzeroSign x
    have hu : u ≠ 0 := (firstNonzeroSign_ne_zero_iff x).mpr hx
    have hne_neg : ∀ {a b : SignType}, a ≠ 0 → b ≠ 0 → a ≠ -b → a = b := fun {a b} _ _ _ ↦ by
      cases a <;> cases b <;> simp_all
    let σ : ℤˣ := unitsIntOfSign u
    have hσ : SignType.sign (σ : ℤ) = u := sign_unitsIntOfSign hu
    let T := Finset.univ.filter fun k : Fin n ↦ SignType.sign (x k) = -u
    have hT : T.Nonempty := by
      by_contra hempty
      have h0 : weakSignChanges x = 0 := list_signVariations_eq_zero_of_forall_sign fun _ ha ha0 ↦
        let ⟨k, hk⟩ := List.mem_ofFn.mp ha
        hk ▸ hne_neg (sign_ne_zero.mpr (hk ▸ ha0)) hu
          fun h ↦ hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
      omega
    let m : Fin n := T.min' hT
    have hm_sign : SignType.sign (x m) = -u := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hm_ne : x m ≠ 0 := fun h0 ↦
      SignType.neg_eq_zero_iff.not.mpr hu (by rw [h0, sign_zero] at hm_sign; exact hm_sign.symm)
    let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
    have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩⟩
    let i₀ : Fin n := S.min' hS
    have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hi₀_sign : SignType.sign (x i₀) = u := (firstNonzeroSign_eq_sign_min' hS).symm
    have hi₀_lt_m : i₀ < m := lt_of_le_of_ne
      (Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩))
      fun heq ↦ hu (SignType.self_eq_neg_iff.mp (hi₀_sign.symm.trans (heq ▸ hm_sign)))
    let x₁ : Fin m.val → R := fun i ↦ x ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩
    let x₂ : Fin (n - m.val) → R := fun j ↦ x ⟨m.val + j.val, by omega⟩
    have hx₁_sign : ∀ i : Fin m.val, x₁ i ≠ 0 → SignType.sign (x₁ i) = u := fun i hi ↦
      hne_neg (sign_ne_zero.mpr hi) hu fun h ↦ Nat.not_le_of_lt i.isLt <|
        Finset.min'_le T ⟨i.val,
          Nat.lt_trans i.isLt m.isLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hx₁_var : weakSignChanges x₁ = 0 := list_signVariations_eq_zero_of_forall_sign fun _ ha ↦
      let ⟨i, hi⟩ := List.mem_ofFn.mp ha; hi ▸ hx₁_sign i
    have hx₁_last : lastNonzeroSign x₁ = u := by
      rw [lastNonzeroSign_eq_pow_mul_firstNonzeroSign, hx₁_var, pow_zero, one_mul,
        ← sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero hx₁_var
          (show x₁ ⟨i₀.val, hi₀_lt_m⟩ ≠ 0 from hi₀_ne)]; exact hi₀_sign
    have hx₂_first : firstNonzeroSign x₂ = -u := by
      rw [firstNonzeroSign_def, ← ofFn_drop x m.val m.isLt.le, ofFn_drop_at x m,
        List.firstSign_cons_of_ne_zero _ hm_ne, hm_sign]
    have hx₂_ne : x₂ ≠ 0 :=
      (firstNonzeroSign_ne_zero_iff x₂).mp (hx₂_first ▸ SignType.neg_eq_zero_iff.not.mpr hu)
    have hx₂_var : weakSignChanges x₂ = r := by
      have hv : weakSignChanges x = weakSignChanges x₁ +
          (if lastNonzeroSign x₁ * firstNonzeroSign x₂ = -1 then 1 else 0) +
            weakSignChanges x₂ := by
        rw [weakSignChanges_def, ← List.take_append_drop m.val (List.ofFn x),
          ofFn_take x m.val m.isLt.le, ofFn_drop x m.val m.isLt.le, List.signVariations_append]; rfl
      rw [hr, hx₁_var, hx₁_last, hx₂_first, ite_eq_left (signType_mul_neg_self hu)] at hv; omega
    obtain ⟨σ₂, s₂, hσ₂, hs₂_mono, hs₂_0, hs₂_last, hs₂_sign, hs₂_nz⟩ := ih hx₂_ne hx₂_var
    have hσ₂_eq : σ₂ = -σ :=
      (sign_unitsInt_eq_iff σ₂ (-σ)).mp (by rw [hσ₂, hx₂_first, ← hσ, Units.val_neg, Left.sign_neg])
    let s : Fin (r + 3) → ℕ := Fin.cons 0 (fun b ↦ m.val + s₂ b)
    have hs_mono : StrictMono s := fun a b ↦ by
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun b' _ ↦ ?_) b
        simp only [s, Fin.cons_zero, Fin.cons_succ]
        have : 0 < m.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hi₀_lt_m; omega
      · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun b' h ↦ ?_) b
        simp only [s, Fin.cons_succ]
        exact Nat.add_lt_add_left (hs₂_mono (Fin.succ_lt_succ_iff.mp h)) m.val
    refine ⟨σ, s, hσ, hs_mono, rfl, (by
        change m.val + s₂ (Fin.last (r + 1)) = n; rw [hs₂_last]; omega),
      fun b k hk1 hk2 ↦ ?_, fun b ↦ ?_⟩
    · refine Fin.cases (fun _ hk2 ↦ ?_) (fun b' hk1 hk2 ↦ ?_) b hk1 hk2
      · have hklt : k.val < m.val := by
          change k.val < s (Fin.succ 0) at hk2; simpa [s, hs₂_0] using hk2
        simp only [Fin.val_zero, pow_zero, mul_one]; by_cases hxk : x k = 0
        · rw [hxk, mul_zero]
        · simpa using (mul_alt_pos_of_sign_eq (k := 0) (θ := σ)
            (by simpa [hσ] using hx₁_sign ⟨k.val, hklt⟩ hxk)).le
      · have h1 : m.val + s₂ b'.castSucc ≤ k.val := by simpa [s] using hk1
        have h2 : k.val < m.val + s₂ b'.succ := by simpa [s] using hk2
        have hb := hs₂_sign b' ⟨k.val - m.val, by omega⟩ (by simp; omega) (by simp; omega)
        have hx2j : x₂ ⟨k.val - m.val, by omega⟩ = x k := by
          simp only [x₂]; congr 1; ext; dsimp only; omega
        rw [hx2j, hσ₂_eq] at hb
        have hcoe : (((-σ : ℤˣ) : ℤ) : R) * (-1 : R) ^ b'.val * x k =
            ((σ : ℤ) : R) * (-1 : R) ^ b'.succ.val * x k := by
          simp only [Units.val_neg, Int.cast_neg, Fin.val_succ, pow_succ, neg_mul, mul_neg, mul_one]
        rwa [hcoe] at hb
    · refine Fin.cases ?_ (fun b' ↦ ?_) b
      · exact ⟨i₀, Nat.zero_le _, by
          change i₀.val < s (Fin.succ 0); simpa [s, hs₂_0] using hi₀_lt_m, hi₀_ne⟩
      · obtain ⟨j, hj1, hj2, hjn⟩ := hs₂_nz b'
        exact ⟨⟨m.val + j.val, by omega⟩, by change m.val + s₂ b'.castSucc ≤ m.val + j.val; omega,
          by change m.val + j.val < m.val + s₂ b'.succ; omega, hjn⟩

/-- Alternating subsequence characterization of `weakSignChanges`: for `x ≠ 0`,
`r ≤ weakSignChanges x` iff there exist `r + 1` strictly increasing indices on which `x`
strictly alternates in sign. -/
theorem le_weakSignChanges_iff_exists_strictMono {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) (r : ℕ) :
    r ≤ weakSignChanges x ↔
      ∃ (idx : Fin (r + 1) → Fin n) (θ : ℤˣ),
        StrictMono idx ∧ ∀ j : Fin (r + 1), 0 < (θ : R) * (-1 : R) ^ j.val * x (idx j) := by
  constructor
  · intro hr
    obtain ⟨σ, s, _, hs_mono, _, _, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
    choose f hf1 hf2 hfnz using hs_nz
    let emb : Fin (r + 1) → Fin (weakSignChanges x + 1) := Fin.castLE (Nat.add_le_add_right hr 1)
    refine ⟨fun j ↦ f (emb j), σ, fun a b hab ↦
      Nat.lt_of_lt_of_le (hf2 (emb a))
        ((hs_mono.monotone (show a.val + 1 ≤ b.val from hab)).trans (hf1 (emb b))), fun j ↦ ?_⟩
    exact lt_of_le_of_ne (hs_sign (emb j) (f (emb j)) (hf1 (emb j)) (hf2 (emb j)))
      (mul_ne_zero (mul_ne_zero (by exact_mod_cast unitsInt_coe_ne_zero σ)
        (pow_ne_zero _ (by norm_num))) (hfnz (emb j))).symm
  · rintro ⟨idx, θ, hidx, hpos⟩
    rw [← weakSignChanges_comp_of_alt_pos hpos]; exact weakSignChanges_comp_strictMono_le x hidx

/-- If a strictly alternating subsequence of length `weakSignChanges x + 1` realizes
`weakSignChanges x`, then its initial sign `θ` equals `firstNonzeroSign x`. -/
theorem sign_eq_firstNonzeroSign_of_weakSignChanges_eq {n r : ℕ} {x : Fin n → R}
    (hr : weakSignChanges x = r) {idx : Fin (r + 1) → Fin n} (hidx : StrictMono idx) {θ : ℤˣ}
    (hsign : ∀ j : Fin (r + 1), 0 < (θ : R) * (-1 : R) ^ j.val * x (idx j)) :
    SignType.sign (θ : ℤ) = firstNonzeroSign x := by
  have h0_sign : SignType.sign (x (idx 0)) = SignType.sign (θ : ℤ) := by
    simpa using sign_eq_of_mul_alt_pos (hsign 0)
  have h0_ne : x (idx 0) ≠ 0 := fun h0 ↦
    sign_unitsInt_ne_zero θ (by rw [h0, sign_zero] at h0_sign; exact h0_sign.symm)
  have hfirst := firstNonzeroSign_comp_strictMono_eq_of_eq hidx
    (fun h0 ↦ h0_ne (congr_fun h0 0)) ((weakSignChanges_comp_of_alt_pos hsign).trans hr.symm)
  rw [firstNonzeroSign_def, List.ofFn_succ, Function.comp_apply,
    List.firstSign_cons_of_ne_zero _ h0_ne] at hfirst; rw [← h0_sign, hfirst]
/-- Alternating subsequence characterization of `strongSignChanges`: for `x ≠ 0`,
`r ≤ strongSignChanges x` iff there exist `r + 1` strictly increasing indices on which `x`
weakly alternates in sign. -/
theorem le_strongSignChanges_iff_exists_strictMono {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) (r : ℕ) :
    r ≤ strongSignChanges x ↔
      ∃ (idx : Fin (r + 1) → Fin n) (θ : ℤˣ),
        StrictMono idx ∧ ∀ j : Fin (r + 1), 0 ≤ (θ : R) * (-1 : R) ^ j.val * x (idx j) := by
  constructor
  · intro hr; obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
    have hs_ne : (fun i : Fin n ↦ (s i : ℤ)) ≠ 0 := fun h0 ↦
      unitsInt_coe_ne_zero (s ⟨0, pos_of_ne_zero_fn hx⟩) (congr_fun h0 ⟨0, pos_of_ne_zero_fn hx⟩)
    obtain ⟨idx, θ, hidx, hpos⟩ :=
      (le_weakSignChanges_iff_exists_strictMono hs_ne r).mp (hmax.symm ▸ hr)
    refine ⟨idx, θ, hidx, fun j ↦ ?_⟩; by_cases hxj : x (idx j) = 0
    · rw [hxj, mul_zero]
    · exact (mul_alt_pos_of_sign_eq ((hs (idx j) hxj).trans (sign_eq_of_mul_alt_pos (hpos j)))).le
  · rintro ⟨idx, θ, hidx, hnn⟩
    obtain ⟨s, hs, hsf⟩ := extendSignCompletion hidx.injective
      (isSignCompletion_comp_of_alt_nonneg hnn)
    have hvar : weakSignChanges ((fun i : Fin n ↦ (s i : ℤ)) ∘ idx) = r := by
      change weakSignChanges (fun j ↦ ((s ∘ idx) j : ℤ)) = r; rw [hsf]
      exact weakSignChanges_alt_unitsInt r θ
    exact (hvar ▸ weakSignChanges_comp_strictMono_le _ hidx).trans
      (weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)
/-- If a weakly alternating subsequence of length `strongSignChanges x + 1` realizes
`strongSignChanges x`, then its initial sign `θ` equals `firstStrongSign x`. -/
theorem sign_eq_firstStrongSign_of_strongSignChanges_eq {n r : ℕ} {x : Fin n → R} (hx : x ≠ 0)
    (hr : strongSignChanges x = r) {idx : Fin (r + 1) → Fin n} (hidx : StrictMono idx) {θ : ℤˣ}
    (hsign : ∀ j : Fin (r + 1), 0 ≤ (θ : R) * (-1 : R) ^ j.val * x (idx j)) :
    SignType.sign (θ : ℤ) = firstStrongSign x := by
  have hn : 0 < n := pos_of_ne_zero_fn hx
  obtain ⟨s, hs, hsf⟩ := extendSignCompletion hidx.injective
    (isSignCompletion_comp_of_alt_nonneg hsign)
  have hvar_t : weakSignChanges ((fun i : Fin n ↦ (s i : ℤ)) ∘ idx) = r := by
    change weakSignChanges (fun j ↦ ((s ∘ idx) j : ℤ)) = r; rw [hsf]
    exact weakSignChanges_alt_unitsInt r θ
  have hmax : weakSignChanges (fun i : Fin n ↦ (s i : ℤ)) = strongSignChanges x :=
    le_antisymm (weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)
      (hr.symm ▸ hvar_t ▸ weakSignChanges_comp_strictMono_le _ hidx)
  have hfirst := firstNonzeroSign_comp_strictMono_eq_of_eq hidx
    (fun h0 ↦ unitsInt_coe_ne_zero (s (idx 0)) (by simpa using congr_fun h0 0))
    (hvar_t.trans (hr.symm.trans hmax.symm))
  rw [show ((fun i : Fin n ↦ (s i : ℤ)) ∘ idx) = fun j ↦ ((s ∘ idx) j : ℤ) from rfl, hsf,
    firstNonzeroSign_unitsInt (Nat.succ_pos r), firstNonzeroSign_unitsInt hn s,
    sign_zero_eq_firstStrongSign_of_strongSignChanges hn hx hs hmax] at hfirst; simpa using hfirst

end AlternatingAndPartition

/-! ### 7. Semicontinuity and limiting endpoint signs over `ℝ` -/

section Semicontinuity

private lemma eventually_sign_eq_of_tendsto {n : ℕ} {xSeq : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (htend : Filter.Tendsto xSeq Filter.atTop (nhds x)) :
    ∀ᶠ k in Filter.atTop,
      ∀ i : Fin n, x i ≠ 0 → SignType.sign (xSeq k i) = SignType.sign (x i) := by
  rw [Filter.eventually_all]; intro i; by_cases hi : x i = 0
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd hi h
  · have ht := (tendsto_pi_nhds.mp htend) i
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · filter_upwards [ht.eventually (isOpen_Iio.mem_nhds hneg)] with k hk _
      rw [sign_neg hk, sign_neg hneg]
    · filter_upwards [ht.eventually (isOpen_Ioi.mem_nhds hpos)] with k hk _
      rw [sign_pos hk, sign_pos hpos]
private lemma ne_zero_of_sign_agree {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0)
    (hagree : ∀ i : Fin n, x i ≠ 0 → SignType.sign (y i) = SignType.sign (x i)) : y ≠ 0 := by
  by_contra h0; apply hx; ext i; by_contra hi
  have hs := hagree i hi; have hyi : y i = 0 := congr_fun h0 i
  rw [hyi, sign_zero] at hs; exact sign_ne_zero.mpr hi hs.symm
private lemma mul_alt_pos_of_sign_agree {n : ℕ} {x y : Fin n → ℝ} {θ : ℤˣ} {k : ℕ} {i : Fin n}
    (hagree : ∀ i : Fin n, x i ≠ 0 → SignType.sign (y i) = SignType.sign (x i))
    (hpos : 0 < (θ : ℝ) * (-1 : ℝ) ^ k * x i) : 0 < (θ : ℝ) * (-1 : ℝ) ^ k * y i := by
  have hs := sign_eq_of_mul_alt_pos hpos
  have hne : x i ≠ 0 := fun h0 ↦ mul_ne_zero (sign_unitsInt_ne_zero θ)
    (signType_neg_one_pow_ne_zero k) (by rw [h0, sign_zero] at hs; exact hs.symm)
  exact mul_alt_pos_of_sign_eq ((hagree i hne).trans hs)

/-- Semicontinuity of `weakSignChanges` and `strongSignChanges` along convergent sequences in
`Fin n → ℝ`: eventually `S⁻(x) ≤ S⁻(x_k)` and `S⁺(x_k) ≤ S⁺(x)`. -/
theorem eventually_weakSignChanges_le_and_strongSignChanges_ge {n : ℕ}
    {xSeq : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (htend : Filter.Tendsto xSeq Filter.atTop (nhds x)) :
    ∀ᶠ k in Filter.atTop,
      weakSignChanges x ≤ weakSignChanges (xSeq k) ∧
        strongSignChanges (xSeq k) ≤ strongSignChanges x := by
  filter_upwards [eventually_sign_eq_of_tendsto htend] with k hagree
  by_cases hx : x = 0
  · subst hx; exact ⟨by simp, by simpa using strongSignChanges_le (xSeq k)⟩
  · have hxk : xSeq k ≠ 0 := ne_zero_of_sign_agree hx hagree
    refine ⟨?_, ?_⟩
    · obtain ⟨idx, θ, hidx, hpos⟩ :=
        (le_weakSignChanges_iff_exists_strictMono hx (weakSignChanges x)).mp le_rfl
      exact (le_weakSignChanges_iff_exists_strictMono hxk (weakSignChanges x)).mpr
        ⟨idx, θ, hidx, fun j ↦ mul_alt_pos_of_sign_agree hagree (hpos j)⟩
    · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hxk
      rw [← hmax]
      refine weakSignChanges_le_strongSignChanges_of_isSignCompletion hx fun i hi ↦ ?_
      have hyi : xSeq k i ≠ 0 := fun h0 ↦
        sign_ne_zero.mpr hi (by have := hagree i hi; rw [h0, sign_zero] at this; exact this.symm)
      exact (hagree i hi).symm.trans (hs i hyi)

/-- Lower semicontinuity of `weakSignChanges` in `liminf` form over `ℝ`. -/
theorem weakSignChanges_le_liminf {n : ℕ} {xSeq : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (htend : Filter.Tendsto xSeq Filter.atTop (nhds x)) :
    weakSignChanges x ≤ Filter.liminf (fun k ↦ weakSignChanges (xSeq k)) Filter.atTop :=
  Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun k ↦
    (weakSignChanges_le_strongSignChanges (xSeq k)).trans (strongSignChanges_le (xSeq k)))
    ((eventually_weakSignChanges_le_and_strongSignChanges_ge htend).mono fun _ hk ↦ hk.1)
/-- Upper semicontinuity of `strongSignChanges` in `limsup` form over `ℝ`. -/
theorem limsup_strongSignChanges_le {n : ℕ} {xSeq : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (htend : Filter.Tendsto xSeq Filter.atTop (nhds x)) :
    Filter.limsup (fun k ↦ strongSignChanges (xSeq k)) Filter.atTop ≤ strongSignChanges x :=
  Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ Nat.zero_le _)
    ((eventually_weakSignChanges_le_and_strongSignChanges_ge htend).mono fun _ hk ↦ hk.2)
/-- Along a sequence `xSeq → x ≠ 0` in `Fin n → ℝ`, eventually `xSeq k ≠ 0`, and whenever
`strongSignChanges (xSeq k) = weakSignChanges x`, the strong endpoint signs of `xSeq k` coincide
with the nonzero endpoint signs of `x`. -/
theorem eventually_firstStrongSign_eq_firstNonzeroSign {n : ℕ}
    {xSeq : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (htend : Filter.Tendsto xSeq Filter.atTop (nhds x)) (hx : x ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      xSeq k ≠ 0 ∧
        (strongSignChanges (xSeq k) = weakSignChanges x →
          firstStrongSign (xSeq k) = firstNonzeroSign x ∧
            lastStrongSign (xSeq k) = lastNonzeroSign x) := by
  obtain ⟨idx, θ, hidx, hpos⟩ :=
    (le_weakSignChanges_iff_exists_strictMono hx (weakSignChanges x)).mp le_rfl
  have hθ := sign_eq_firstNonzeroSign_of_weakSignChanges_eq rfl hidx hpos
  filter_upwards [eventually_sign_eq_of_tendsto htend] with k hagree
  have hxk : xSeq k ≠ 0 := ne_zero_of_sign_agree hx hagree
  refine ⟨hxk, fun heq ↦ ?_⟩
  have hfirst : firstStrongSign (xSeq k) = firstNonzeroSign x := by
    rw [← sign_eq_firstStrongSign_of_strongSignChanges_eq hxk heq hidx
      (fun j ↦ (mul_alt_pos_of_sign_agree hagree (hpos j)).le), hθ]
  exact ⟨hfirst, by rw [lastStrongSign_eq_pow_mul_firstStrongSign,
    lastNonzeroSign_eq_pow_mul_firstNonzeroSign, heq, hfirst]⟩

end Semicontinuity

/-! ### 8. Concrete benchmark witnesses -/

section Witnesses

/-- Concrete benchmark evaluation on `![1, 0, -2, 3]`: `S⁻ = S⁺ = 2` despite an interior zero,
with `firstStrongSign = 1` and `lastStrongSign = 1`. -/
theorem signVariations_witness_one_zero_negTwo_three :
    let x : Fin 4 → ℝ := ![1, 0, -2, 3]
    weakSignChanges x = 2 ∧ strongSignChanges x = 2 ∧
      firstStrongSign x = 1 ∧ lastStrongSign x = 1 := by
  intro x; have hx : x ≠ 0 := fun h ↦ by simpa [x] using congr_fun h 0
  have hw : weakSignChanges x = 2 := by
    rw [weakSignChanges_def, show List.ofFn x = [(1 : ℝ), 0, -2, 3] by simp [x, List.ofFn_succ],
      List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_pos (show (0 : ℝ) < 1 by norm_num), sign_neg (show (-2 : ℝ) < 0 by norm_num),
      sign_pos (show (0 : ℝ) < 3 by norm_num)]
  have hstrong : strongSignChanges x = 2 := by
    refine le_antisymm ?_ (hw ▸ weakSignChanges_le_strongSignChanges x)
    obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
    rw [← hmax, weakSignChanges_def]
    have hs0 : s 0 = 1 := (sign_unitsInt_eq_iff _ _).mp <|
      (hs 0 (by norm_num [x])).symm.trans (sign_pos (by norm_num [x]))
    have hs2 : s 2 = -1 := (sign_unitsInt_eq_iff _ _).mp <|
      (hs 2 (by norm_num [x])).symm.trans (sign_neg (by norm_num [x]))
    have hs3 : s 3 = 1 := (sign_unitsInt_eq_iff _ _).mp <|
      (hs 3 (by norm_num [x])).symm.trans (sign_pos (by norm_num [x]))
    have hof : List.ofFn (fun i : Fin 4 ↦ (s i : ℤ)) = [1, (s 1 : ℤ), -1, 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      change [(s 0 : ℤ), (s 1 : ℤ), (s 2 : ℤ), (s 3 : ℤ)] = _; simp [hs0, hs2, hs3]
    have hv1 : List.signVariations [(1 : ℤ), 1, -1, 1] = 2 := by decide
    have hv2 : List.signVariations [(1 : ℤ), -1, -1, 1] = 2 := by decide
    rw [hof]; rcases Int.units_eq_one_or (s 1) with hs1 | hs1
    · rw [hs1, Units.val_one, hv1]
    · rw [hs1, Units.val_neg, Units.val_one, hv2]
  exact ⟨hw, hstrong, (firstStrongSign_eq_sign_zero_of_ne_zero (by decide) (by norm_num [x])).trans
    (sign_pos (by norm_num [x])), (lastStrongSign_eq_sign_last_of_ne_zero (by decide)
      (by norm_num [x])).trans (sign_pos (by norm_num [x]))⟩

/-- Concrete benchmark evaluation on `![1, 0, 1, 0]`: `S⁻ = 0`, `S⁺ = 3`, `firstStrongSign = 1`,
and `lastStrongSign = -1`. -/
theorem signVariations_witness_one_zero_one_zero :
    let x : Fin 4 → ℝ := ![1, 0, 1, 0]
    weakSignChanges x = 0 ∧ strongSignChanges x = 3 ∧
      firstStrongSign x = 1 ∧ lastStrongSign x = -1 := by
  intro x; have hx : x ≠ 0 := fun h ↦ by simpa [x] using congr_fun h 0
  have hw : weakSignChanges x = 0 := by
    rw [weakSignChanges_def, show List.ofFn x = [(1 : ℝ), 0, 1, 0] by simp [x, List.ofFn_succ],
      List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_singleton]; simp
  let s : Fin 4 → ℤˣ := fun i ↦ (-1 : ℤˣ) ^ i.val
  have hs : IsSignCompletion x s := fun i hi ↦ by fin_cases i <;> simp [x, s] at hi ⊢
  have hval : weakSignChanges (fun i : Fin 4 ↦ (s i : ℤ)) = 3 := by
    simpa [s] using weakSignChanges_alt_unitsInt 3 1
  have hstrong : strongSignChanges x = 3 := le_antisymm (strongSignChanges_le_sub_one_of_ne_zero hx)
    (hval ▸ weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)
  have hfirst : firstStrongSign x = 1 := (firstStrongSign_eq_sign_zero_of_ne_zero (by decide)
    (by norm_num [x])).trans (sign_pos (by norm_num [x]))
  exact ⟨hw, hstrong, hfirst, by
    rw [lastStrongSign_eq_pow_mul_firstStrongSign, hstrong, hfirst]; decide⟩

/-- Concrete benchmark evaluation on `![0, 1, 0]`: `S⁻ = 0`, `S⁺ = 2`, and both endpoint strong
signs equal `-1`. -/
theorem signVariations_witness_zero_one_zero :
    let x : Fin 3 → ℝ := ![0, 1, 0]
    weakSignChanges x = 0 ∧ strongSignChanges x = 2 ∧
      firstStrongSign x = -1 ∧ lastStrongSign x = -1 := by
  intro x; have hx : x ≠ 0 := fun h ↦ by simpa [x] using congr_fun h 1
  have hw : weakSignChanges x = 0 := by
    rw [weakSignChanges_def, show List.ofFn x = [(0 : ℝ), 1, 0] by simp [x, List.ofFn_succ],
      List.signVariations_zero_cons, List.signVariations_cons_zero_cons,
      List.signVariations_singleton]
  let s : Fin 3 → ℤˣ := fun i ↦ (-1 : ℤˣ) * (-1 : ℤˣ) ^ i.val
  have hs : IsSignCompletion x s := fun i hi ↦ by fin_cases i <;> simp [x, s] at hi ⊢
  have hval : weakSignChanges (fun i : Fin 3 ↦ (s i : ℤ)) = 2 := weakSignChanges_alt_unitsInt 2 (-1)
  have hstrong : strongSignChanges x = 2 := le_antisymm (strongSignChanges_le_sub_one_of_ne_zero hx)
    (hval ▸ weakSignChanges_le_strongSignChanges_of_isSignCompletion hx hs)
  have hfirst : firstStrongSign x = -1 := by
    rw [← sign_zero_eq_firstStrongSign_of_strongSignChanges (by decide) hx hs
      (hval.trans hstrong.symm)]; decide
  exact ⟨hw, hstrong, hfirst, by
    rw [lastStrongSign_eq_pow_mul_firstStrongSign, hstrong, hfirst]; decide⟩

/-- Concrete benchmark evaluation on `(0 : Fin 3 → ℝ)`: `S⁻ = 0`, `S⁺ = 3` (matching the convention
`S⁺(0) = n`), and both strong endpoint signs vanish. -/
theorem signVariations_witness_zero_finThree :
    let x : Fin 3 → ℝ := 0
    weakSignChanges x = 0 ∧ strongSignChanges x = 3 ∧
      firstStrongSign x = 0 ∧ lastStrongSign x = 0 :=
  ⟨weakSignChanges_zero, strongSignChanges_zero, firstStrongSign_zero, lastStrongSign_zero⟩
end Witnesses
end Matrix
