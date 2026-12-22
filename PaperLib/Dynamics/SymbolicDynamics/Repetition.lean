module

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Data.ENat.Lattice

/-!
# Bugeaud--Kim Repetition Exponents and Prefix Factorizations

This module develops the Bugeaud--Kim repetition function and repetition exponent on infinite words
`ℕ → A`, eventual periodicity, word and sequence shuffles, and the combinatorial `W U V U` prefix
factorization and even-length left-mismatch dichotomy theorems.

## Main declarations

* `SymbolicDynamics.FullShift.HasDisjointRepeatAt`,
  `SymbolicDynamics.FullShift.firstDisjointRepeat`, `SymbolicDynamics.FullShift.repetitionExponent`:
  non-overlapping length-`n` repeats, first repeat index in `ℕ∞`, and repetition exponent in `ℝ≥0∞`.
* `SymbolicDynamics.FullShift.IsEventuallyPeriodic`, `SymbolicDynamics.FullShift.shuffleList`,
  `SymbolicDynamics.FullShift.shuffleSeq`: eventual periodicity and interleaved shuffles.
* `SymbolicDynamics.FullShift.exists_prefix_wuvu_of_repetitionExponent_lt_top`,
  `SymbolicDynamics.FullShift.exists_even_wuvu_dichotomy_of_repetitionExponent_lt_top`: `W U V U`
  prefix factorizations and Bugeaud's even-length left-mismatch dichotomy.

## References

* Felipe García-Ramos, Gerardo González Robert, Mumtaz Hussain, *Transcendence and normality of
  complex numbers via Hurwitz continued fractions*, arXiv:2310.20029 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open ENNReal Filter Function Set Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Eventual periodicity and word/sequence shuffles -/

section EventualPeriodicity
variable {A B : Type*}

/-- An infinite sequence `a : ℕ → A` is **eventually periodic** if there exist `p ≥ 1` and `N` such
that `a (n + p) = a n` for all `n ≥ N`. -/
def IsEventuallyPeriodic (a : ℕ → A) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + p) = a n

theorem isEventuallyPeriodic_def (a : ℕ → A) :
    IsEventuallyPeriodic a = (∃ p : ℕ, 1 ≤ p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + p) = a n) := rfl

@[simp, grind =] theorem isEventuallyPeriodic_iff {a : ℕ → A} :
    IsEventuallyPeriodic a ↔ ∃ p : ℕ, 1 ≤ p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + p) = a n := Iff.rfl

private theorem iterate_period {x : ℕ → A} {p N : ℕ} (h : ∀ n, N ≤ n → x (n + p) = x n) :
    ∀ c n, N ≤ n → x (n + c * p) = x n
  | 0, _, _ => by simp
  | c + 1, n, hn => by
    rw [show n + (c + 1) * p = (n + c * p) + p by ring, h _ (by omega), iterate_period h c n hn]

/-- Constant sequences are eventually periodic (with period `1` and preperiod `0`). -/
theorem isEventuallyPeriodic_const (c : A) : IsEventuallyPeriodic (fun _ : ℕ ↦ c) :=
  ⟨1, le_rfl, 0, fun _ _ ↦ rfl⟩

theorem isEventuallyPeriodic_shift_iff (a : ℕ → A) (k : ℕ) :
    IsEventuallyPeriodic (shift k a) ↔ IsEventuallyPeriodic a :=
  ⟨fun ⟨p, hp, N, hN⟩ ↦ ⟨p, hp, k + N, fun n hn ↦ by
      have h := hN (n - k) (by omega); simp only [shift_apply] at h
      rwa [show k + (n - k + p) = n + p by omega, show k + (n - k) = n by omega] at h⟩,
    fun ⟨p, hp, N, hN⟩ ↦ ⟨p, hp, N, fun n hn ↦ by
      simpa [shift_apply, show k + (n + p) = (k + n) + p by omega] using hN (k + n) (by omega)⟩⟩

/-- Composing an eventually periodic sequence with any map preserves eventual periodicity. -/
theorem IsEventuallyPeriodic.comp {a : ℕ → A} (ha : IsEventuallyPeriodic a) (f : A → B) :
    IsEventuallyPeriodic (f ∘ a) := by
  rcases ha with ⟨p, hp, N, hN⟩; exact ⟨p, hp, N, fun n hn ↦ congrArg f (hN n hn)⟩

/-- Eventual periodicity is preserved and reflected by post-composition with an injective map. -/
theorem Function.Injective.isEventuallyPeriodic_comp_iff {f : A → B} (hf : Injective f)
    {a : ℕ → A} : IsEventuallyPeriodic (f ∘ a) ↔ IsEventuallyPeriodic a :=
  ⟨fun ⟨p, hp, N, hN⟩ ↦ ⟨p, hp, N, fun n hn ↦ hf (hN n hn)⟩, fun ha ↦ ha.comp f⟩

/-- An injective sequence `a : ℕ → A` is never eventually periodic. -/
theorem not_isEventuallyPeriodic_of_injective {a : ℕ → A} (ha : Injective a) :
    ¬ IsEventuallyPeriodic a := fun ⟨_, _, N, hN⟩ ↦ by have := ha (hN N le_rfl); omega

/-- The identity sequence `id : ℕ → ℕ` is not eventually periodic. -/
theorem not_isEventuallyPeriodic_id : ¬ IsEventuallyPeriodic (id : ℕ → ℕ) :=
  not_isEventuallyPeriodic_of_injective injective_id

/-- Over any nontrivial alphabet `A`, there exist both an eventually periodic sequence and a
non-eventually-periodic sequence `ℕ → A`. -/
theorem exists_isEventuallyPeriodic_and_not [Nontrivial A] :
    (∃ a : ℕ → A, IsEventuallyPeriodic a) ∧ (∃ b : ℕ → A, ¬ IsEventuallyPeriodic b) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  let s : ℕ → ℕ := fun k ↦ k * k
  have hs : StrictMono s := fun _ _ hij ↦ Nat.mul_lt_mul'' hij hij
  let b : ℕ → A := by classical exact fun n ↦ if n ∈ Set.range s then x else y
  refine ⟨⟨fun _ ↦ x, isEventuallyPeriodic_const x⟩, b, fun ⟨p, hp, N, hN⟩ ↦ ?_⟩
  let k := N + p + 1; have hk_le : N + p + 1 ≤ s k := hs.id_le k
  have hs_next : s (k + 1) = s k + 2 * (N + p + 1) + 1 := by dsimp [s, k]; ring
  have hnot : s k + p ∉ Set.range s := fun ⟨m, hm⟩ ↦ by
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have := hs hmk; omega
    · omega
    · have : s (k + 1) ≤ s m := hs.monotone (Nat.succ_le_of_lt hkm); omega
  have hb_sk : b (s k) = x := by simp [b, show s k ∈ Set.range s from ⟨k, rfl⟩]
  have hb_skp : b (s k + p) = y := by simp [b, hnot]
  exact hxy (hb_sk.symm.trans ((hN (s k) (by omega)).symm.trans hb_skp))
end EventualPeriodicity

section Shuffle
variable {A : Type*}

/-- Interleaved shuffle of two finite words `u, v : List A`, alternating letters `u₀, v₀, u₁, v₁, …`
and truncating when either input list is exhausted. -/
def shuffleList : List A → List A → List A
  | [], _ => []
  | _, [] => []
  | a :: u, b :: v => a :: b :: shuffleList u v

@[simp, grind =] theorem shuffleList_nil_left (v : List A) : shuffleList ([] : List A) v = [] := rfl

@[simp, grind =] theorem shuffleList_nil_right (u : List A) : shuffleList u ([] : List A) = [] := by
  cases u <;> rfl

@[simp, grind =] theorem shuffleList_cons_cons (a b : A) (u v : List A) :
    shuffleList (a :: u) (b :: v) = a :: b :: shuffleList u v := rfl

@[simp, grind =] theorem length_shuffleList_eq_two_mul_min (u v : List A) :
    (shuffleList u v).length = 2 * min u.length v.length := by
  induction u generalizing v with
  | nil => simp
  | cons _ _ ih => cases v with
    | nil => simp | cons _ _ => simp only [shuffleList_cons_cons, List.length_cons, ih]; omega

/-- When `u` and `v` have equal length, `shuffleList u v` has length `2 * u.length`. -/
theorem length_shuffleList {u v : List A} (h : u.length = v.length) :
    (shuffleList u v).length = 2 * u.length := by
  rw [length_shuffleList_eq_two_mul_min, h, min_self]

/-- `shuffleList` distributes over `++` whenever the left prefix words have equal length. -/
theorem shuffleList_append {u₁ u₂ v₁ v₂ : List A} (h : u₁.length = v₁.length) :
    shuffleList (u₁ ++ u₂) (v₁ ++ v₂) = shuffleList u₁ v₁ ++ shuffleList u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil => cases v₁ with | nil => simp | cons _ _ => simp at h
  | cons a u₁ ih => cases v₁ with
    | nil => simp at h
    | cons b v₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h; simp [List.cons_append, ih h]

/-- Interleaved shuffle of two infinite sequences `a, b : ℕ → A`, placing `a` at even coordinates
and `b` at odd coordinates. -/
def shuffleSeq (a b : ℕ → A) : ℕ → A := fun k ↦ if k % 2 = 0 then a (k / 2) else b (k / 2)

theorem shuffleSeq_def (a b : ℕ → A) :
    shuffleSeq a b = fun k ↦ if k % 2 = 0 then a (k / 2) else b (k / 2) := rfl

theorem shuffleSeq_apply (a b : ℕ → A) (k : ℕ) :
    shuffleSeq a b k = if k % 2 = 0 then a (k / 2) else b (k / 2) := rfl

@[simp, grind =] theorem shuffleSeq_two_mul (a b : ℕ → A) (m : ℕ) :
    shuffleSeq a b (2 * m) = a m := by simp [shuffleSeq]

@[simp, grind =] theorem shuffleSeq_two_mul_add_one (a b : ℕ → A) (m : ℕ) :
    shuffleSeq a b (2 * m + 1) = b m := by
  simp [shuffleSeq, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

@[simp, grind =] theorem shuffleSeq_zero (a b : ℕ → A) : shuffleSeq a b 0 = a 0 :=
  shuffleSeq_two_mul a b 0

@[simp, grind =] theorem shuffleSeq_one (a b : ℕ → A) : shuffleSeq a b 1 = b 0 :=
  shuffleSeq_two_mul_add_one a b 0

@[simp, grind =] theorem shift_two_mul_shuffleSeq (a b : ℕ → A) (m : ℕ) :
    shift (2 * m) (shuffleSeq a b) = shuffleSeq (shift m a) (shift m b) := by
  ext k; simp [shift_apply, shuffleSeq, show (2 * m + k) % 2 = k % 2 by omega,
    show (2 * m + k) / 2 = m + k / 2 by omega]

/-- Odd shift of `shuffleSeq a b` swaps the two interleaved streams. -/
theorem shift_two_mul_add_one_shuffleSeq (a b : ℕ → A) (m : ℕ) :
    shift (2 * m + 1) (shuffleSeq a b) = shuffleSeq (shift m b) (shift (m + 1) a) := by
  ext k; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    simp [shift_apply, shuffleSeq, hk, show (2 * m + 1 + k) % 2 = 1 - k % 2 by omega,
      show (2 * m + 1 + k) / 2 = m + k % 2 + k / 2 by omega]

@[simp, grind =] theorem prefixWord_shuffleSeq (a b : ℕ → A) (m : ℕ) :
    prefixWord (shuffleSeq a b) (2 * m) = shuffleList (prefixWord a m) (prefixWord b m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, prefixWord_add, ih, prefixWord_succ a m,
      prefixWord_succ b m, shuffleList_append (by simp), shift_two_mul_shuffleSeq,
      show (2 : ℕ) = 1 + 1 from rfl, prefixWord_succ, prefixWord_succ, prefixWord_zero]; simp

/-- `shuffleSeq a b` is eventually periodic iff both `a` and `b` are eventually periodic. -/
theorem isEventuallyPeriodic_shuffleSeq_iff {a b : ℕ → A} :
    IsEventuallyPeriodic (shuffleSeq a b) ↔ IsEventuallyPeriodic a ∧ IsEventuallyPeriodic b := by
  refine ⟨fun ⟨p, hp, N, hN⟩ ↦ ⟨⟨p, hp, N, fun n hn ↦ ?_⟩, ⟨p, hp, N, fun n hn ↦ ?_⟩⟩,
    fun ⟨⟨p₁, hp₁, N₁, hN₁⟩, ⟨p₂, hp₂, N₂, hN₂⟩⟩ ↦ ⟨2 * (p₁ * p₂), by nlinarith, 2 * max N₁ N₂,
      fun k hk ↦ ?_⟩⟩
  · simpa [show 2 * n + 2 * p = 2 * (n + p) by ring] using iterate_period hN 2 (2 * n) (by omega)
  · simpa [show 2 * n + 1 + 2 * p = 2 * (n + p) + 1 by ring] using
      iterate_period hN 2 (2 * n + 1) (by omega)
  · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · rw [show k = 2 * (k / 2) by omega,
        show 2 * (k / 2) + 2 * (p₁ * p₂) = 2 * (k / 2 + p₂ * p₁) by ring]
      simpa using iterate_period hN₁ p₂ (k / 2) (by omega)
    · rw [show k = 2 * (k / 2) + 1 by omega,
        show 2 * (k / 2) + 1 + 2 * (p₁ * p₂) = 2 * (k / 2 + p₁ * p₂) + 1 by ring]
      simpa using iterate_period hN₂ p₁ (k / 2) (by omega)
end Shuffle

/-! ### 2. Non-overlapping factor repeats and Bugeaud--Kim repetition exponent -/

section DisjointRepeats
variable {A : Type*}

/-- `HasDisjointRepeatAt a n m` states that the length-`n` factor of `a : ℕ → A` starting at
position `m` already occurred earlier as a non-overlapping length-`n` factor at some `i + n ≤ m`. -/
def HasDisjointRepeatAt (a : ℕ → A) (n m : ℕ) : Prop :=
  ∃ i : ℕ, i + n ≤ m ∧ prefixWord (shift i a) n = prefixWord (shift m a) n

theorem hasDisjointRepeatAt_def (a : ℕ → A) (n m : ℕ) : HasDisjointRepeatAt a n m =
    (∃ i : ℕ, i + n ≤ m ∧ prefixWord (shift i a) n = prefixWord (shift m a) n) := rfl

@[simp, grind =] theorem hasDisjointRepeatAt_iff {a : ℕ → A} {n m : ℕ} : HasDisjointRepeatAt a n m ↔
    ∃ i : ℕ, i + n ≤ m ∧ prefixWord (shift i a) n = prefixWord (shift m a) n := Iff.rfl

theorem hasDisjointRepeatAt_zero (a : ℕ → A) (m : ℕ) : HasDisjointRepeatAt a 0 m :=
  ⟨0, by omega, by simp⟩

/-- Any non-overlapping repeat of a length-`n` factor at position `m` satisfies `n ≤ m`. -/
theorem le_of_hasDisjointRepeatAt {a : ℕ → A} {n m : ℕ} (h : HasDisjointRepeatAt a n m) :
    n ≤ m := by rcases h with ⟨_, hi, _⟩; omega

/-- Coordinatewise characterization of `HasDisjointRepeatAt a n m`. -/
theorem hasDisjointRepeatAt_iff_forall_lt {a : ℕ → A} {n m : ℕ} :
    HasDisjointRepeatAt a n m ↔ ∃ i : ℕ, i + n ≤ m ∧ ∀ j < n, a (i + j) = a (m + j) := by
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_; rw [prefixWord_eq_iff]; simp [shift_apply]

/-- Shrinking the window length preserves `HasDisjointRepeatAt` at the same repeat index `m`. -/
theorem HasDisjointRepeatAt.mono_left {a : ℕ → A} {n₁ n₂ m : ℕ} (h : HasDisjointRepeatAt a n₂ m)
    (hn : n₁ ≤ n₂) : HasDisjointRepeatAt a n₁ m := by
  rcases hasDisjointRepeatAt_iff_forall_lt.mp h with ⟨i, hi, hcoord⟩
  exact hasDisjointRepeatAt_iff_forall_lt.mpr ⟨i, by omega, fun j hj ↦ hcoord j (by omega)⟩

/-- If `a : ℕ → A` is injective and `1 ≤ n`, no non-overlapping length-`n` repeat exists. -/
theorem not_hasDisjointRepeatAt_of_injective {a : ℕ → A} (ha : Injective a) {n m : ℕ}
    (hn : 1 ≤ n) : ¬ HasDisjointRepeatAt a n m := by
  rw [hasDisjointRepeatAt_iff_forall_lt]; rintro ⟨_, _, hc⟩; have := ha (hc 0 (by omega)); omega

/-- For `id : ℕ → ℕ` and `1 ≤ n`, `{m | HasDisjointRepeatAt id n m} = ∅` (showing that an unguarded
`sInf` in `ℕ` would evaluate to the totalized junk value `0`). -/
theorem setOf_hasDisjointRepeatAt_id_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | HasDisjointRepeatAt (id : ℕ → ℕ) n m} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ not_hasDisjointRepeatAt_of_injective injective_id hn

/-- Over `(Set.range a).Finite`, every factor length `n` admits `HasDisjointRepeatAt a n m`. -/
theorem exists_hasDisjointRepeatAt_of_finite_range {a : ℕ → A} (ha : (Set.range a).Finite)
    (n : ℕ) : ∃ m : ℕ, HasDisjointRepeatAt a n m := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, hasDisjointRepeatAt_zero a 0⟩
  · classical
    let R := ha.toFinset
    let block : ℕ → (Fin n → R) := fun k j ↦ ⟨a (k * n + j.val), ha.mem_toFinset.mpr ⟨_, rfl⟩⟩
    obtain ⟨u, v, huv_ne, huv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Fin (R.card ^ n + 1) ↦ block u.val) (by simp [Fintype.card_pi, Fintype.card_coe])
    wlog huv_lt : u.val < v.val generalizing u v
    · exact this v u huv_ne.symm huv_eq.symm (by omega)
    exact ⟨v.val * n, hasDisjointRepeatAt_iff_forall_lt.mpr ⟨u.val * n,
      (show u.val * n + n = (u.val + 1) * n by ring) ▸ Nat.mul_le_mul_right n huv_lt,
      fun j hj ↦ congrArg (fun f : Fin n → R ↦ (f ⟨j, hj⟩).val) huv_eq⟩⟩

/-- The **first disjoint repeat position** `r₀(n, a) ∈ ℕ∞` of length-`n` factors in `a : ℕ → A`,
valued in `ℕ∞` so that absence of repeats over infinite alphabets yields `⊤` rather than `0`. -/
def firstDisjointRepeat (a : ℕ → A) (n : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | HasDisjointRepeatAt a n m})

theorem firstDisjointRepeat_def (a : ℕ → A) (n : ℕ) : firstDisjointRepeat a n =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | HasDisjointRepeatAt a n m}) := rfl

@[simp, grind =] theorem firstDisjointRepeat_zero (a : ℕ → A) : firstDisjointRepeat a 0 = 0 :=
  ENat.sInf_eq_zero.mpr ⟨0, hasDisjointRepeatAt_zero a 0, Nat.cast_zero⟩

/-- Every disjoint repeat index `m` bounds `firstDisjointRepeat a n` from above. -/
theorem firstDisjointRepeat_le_of_hasDisjointRepeatAt {a : ℕ → A} {n m : ℕ}
    (h : HasDisjointRepeatAt a n m) : firstDisjointRepeat a n ≤ m := sInf_le ⟨m, h, rfl⟩

/-- `firstDisjointRepeat a n` is always at least `n`. -/
theorem le_firstDisjointRepeat (a : ℕ → A) (n : ℕ) : (n : ℕ∞) ≤ firstDisjointRepeat a n := by
  refine le_sInf ?_; rintro _ ⟨_, hm, rfl⟩; exact Nat.cast_le.mpr (le_of_hasDisjointRepeatAt hm)

/-- `firstDisjointRepeat a` is monotone in the factor length `n`. -/
theorem firstDisjointRepeat_mono (a : ℕ → A) : Monotone (firstDisjointRepeat a) := fun _ _ hn ↦ by
  refine le_sInf ?_; rintro _ ⟨m, hm, rfl⟩; exact sInf_le ⟨m, hm.mono_left hn, rfl⟩

/-- `firstDisjointRepeat a n < ⊤` iff some `m : ℕ` satisfies `HasDisjointRepeatAt a n m`. -/
theorem firstDisjointRepeat_lt_top_iff {a : ℕ → A} {n : ℕ} :
    firstDisjointRepeat a n < ⊤ ↔ ∃ m : ℕ, HasDisjointRepeatAt a n m := by
  rw [firstDisjointRepeat_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨m, hm, rfl⟩, _⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, ⟨m, hm, rfl⟩, ENat.natCast_lt_top m⟩⟩

/-- Over `(Set.range a).Finite`, `firstDisjointRepeat a n < ⊤` for every `n : ℕ`. -/
theorem firstDisjointRepeat_lt_top_of_finite_range {a : ℕ → A} (ha : (Set.range a).Finite)
    (n : ℕ) : firstDisjointRepeat a n < ⊤ :=
  firstDisjointRepeat_lt_top_iff.mpr (exists_hasDisjointRepeatAt_of_finite_range ha n)

/-- For `id : ℕ → ℕ` and `1 ≤ n`, `firstDisjointRepeat (id : ℕ → ℕ) n = ⊤`. -/
theorem firstDisjointRepeat_id_eq_top {n : ℕ} (hn : 1 ≤ n) :
    firstDisjointRepeat (id : ℕ → ℕ) n = ⊤ := by
  rw [firstDisjointRepeat_def, setOf_hasDisjointRepeatAt_id_eq_empty hn, image_empty, sInf_empty]

/-- Characterization of `firstDisjointRepeat a n = m` for a finite natural number `m : ℕ`. -/
theorem firstDisjointRepeat_eq_natCast_iff {a : ℕ → A} {n m : ℕ} :
    firstDisjointRepeat a n = (m : ℕ∞) ↔
      HasDisjointRepeatAt a n m ∧ ∀ k : ℕ, HasDisjointRepeatAt a n k → m ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hmin⟩ ↦
    le_antisymm (firstDisjointRepeat_le_of_hasDisjointRepeatAt hm) (le_sInf ?_)⟩
  · obtain ⟨m₀, hm₀⟩ := firstDisjointRepeat_lt_top_iff.mp (h ▸ ENat.natCast_lt_top m)
    have hne : ({k : ℕ | HasDisjointRepeatAt a n k}).Nonempty := ⟨m₀, hm₀⟩
    have hcsInf : ((sInf {k : ℕ | HasDisjointRepeatAt a n k} : ℕ) : ℕ∞) =
        firstDisjointRepeat a n := by
      rw [firstDisjointRepeat_def, ENat.natCast_sInf hne, sInf_image]
    exact ⟨Nat.cast_injective (hcsInf.trans h) ▸ Nat.sInf_mem hne,
      fun k hk ↦ Nat.cast_le.mp (h ▸ firstDisjointRepeat_le_of_hasDisjointRepeatAt hk)⟩
  · rintro _ ⟨k, hk, rfl⟩; exact Nat.cast_le.mpr (hmin k hk)

/-- Whenever `firstDisjointRepeat a n < ⊤`, its `ENat.toNat` satisfies `HasDisjointRepeatAt`. -/
theorem hasDisjointRepeatAt_toNat_firstDisjointRepeat {a : ℕ → A} {n : ℕ}
    (h : firstDisjointRepeat a n < ⊤) :
    HasDisjointRepeatAt a n (firstDisjointRepeat a n).toNat :=
  (firstDisjointRepeat_eq_natCast_iff.mp (ENat.natCast_toNat h.ne).symm).1

/-! ### 3. The Bugeaud--Kim repetition exponent -/

/-- The **Bugeaud--Kim repetition exponent** of an infinite word `a : ℕ → A`, defined in `ℝ≥0∞` as
`liminf_{n → ∞} firstDisjointRepeat a n / n`. -/
noncomputable def repetitionExponent (a : ℕ → A) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦ (firstDisjointRepeat a n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop

theorem repetitionExponent_def (a : ℕ → A) : repetitionExponent a =
    Filter.liminf (fun n : ℕ ↦ (firstDisjointRepeat a n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop := rfl

/-- For every infinite sequence `a : ℕ → A`, `1 ≤ repetitionExponent a`. -/
theorem one_le_repetitionExponent (a : ℕ → A) : 1 ≤ repetitionExponent a := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr (by omega)))
    (.inl (ENNReal.natCast_ne_top n)), one_mul]
  exact_mod_cast le_firstDisjointRepeat a n

@[simp, grind =] theorem repetitionExponent_id : repetitionExponent (id : ℕ → ℕ) = ⊤ := by
  refine (liminf_congr ?_).trans (liminf_const (⊤ : ℝ≥0∞))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [firstDisjointRepeat_id_eq_top hn, ENat.toENNReal_top,
    ENNReal.top_div_of_lt_top (ENNReal.natCast_lt_top n)]

/-- Every eventually periodic sequence `a : ℕ → A` satisfies `repetitionExponent a ≤ 1`. -/
theorem repetitionExponent_le_of_eventuallyPeriodic {a : ℕ → A} (ha : IsEventuallyPeriodic a) :
    repetitionExponent a ≤ 1 := by
  rcases ha with ⟨p, hp, N, hN⟩
  have hrep : ∀ n : ℕ, HasDisjointRepeatAt a n (N + n + p - 1) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hasDisjointRepeatAt_zero a _
    · let c := (n + p - 1) / p
      have hc_ge : n ≤ c * p := by
        have hdiv : p * c + (n + p - 1) % p = n + p - 1 := Nat.div_add_mod (n + p - 1) p
        have := Nat.mod_lt (n + p - 1) (by omega : 0 < p); rw [mul_comm] at hdiv; omega
      have hc_le : c * p ≤ n + p - 1 := Nat.div_mul_le_self (n + p - 1) p
      refine hasDisjointRepeatAt_iff_forall_lt.mpr ⟨N + n + p - 1 - c * p, by omega, fun j hj ↦ ?_⟩
      rw [← show (N + n + p - 1 - c * p) + j + c * p = N + n + p - 1 + j by omega]
      exact (iterate_period hN c _ (by omega)).symm
  have hbound : ∀ᶠ n : ℕ in atTop, (firstDisjointRepeat a n : ℝ≥0∞) / (n : ℝ≥0∞) ≤
      1 + ((N + p : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : (firstDisjointRepeat a n : ℝ≥0∞) ≤ (n : ℝ≥0∞) + ((N + p : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (firstDisjointRepeat_le_of_hasDisjointRepeatAt (hrep n)).trans
        (Nat.cast_le.mpr (by omega : N + n + p - 1 ≤ n + (N + p)))
    refine (ENNReal.div_le_div_right hle _).trans_eq ?_
    rw [ENNReal.add_div, ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top n), div_eq_mul_inv]
  have htend : Tendsto (fun n : ℕ ↦ ((N + p : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (.inr (ENNReal.natCast_ne_top (N + p)))
  exact (liminf_le_liminf hbound).trans_eq <|
    (ENNReal.liminf_add_of_right_tendsto_zero htend (fun _ : ℕ ↦ (1 : ℝ≥0∞))).trans (liminf_const 1)

/-- Every eventually periodic sequence has repetition exponent equal to `1` (hence `< ⊤`). -/
theorem repetitionExponent_eq_one_of_eventuallyPeriodic {a : ℕ → A}
    (ha : IsEventuallyPeriodic a) : repetitionExponent a = 1 :=
  le_antisymm (repetitionExponent_le_of_eventuallyPeriodic ha) (one_le_repetitionExponent a)

/-- Invariance of the Bugeaud--Kim repetition exponent under the `1`-indexed / `(n + 2)`-length
window convention `liminf_{n → ∞} (r₀(n + 2, a) + 1) / n = repetitionExponent a`. -/
theorem liminf_firstDisjointRepeat_add_two_succ_div (a : ℕ → A) :
    Filter.liminf (fun n : ℕ ↦ ((firstDisjointRepeat a (n + 2) + 1 : ℕ∞) : ℝ≥0∞) / (n : ℝ≥0∞))
      Filter.atTop = repetitionExponent a := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ (firstDisjointRepeat a n : ℝ≥0∞) / (n : ℝ≥0∞)
  have hu_shift : liminf (fun n : ℕ ↦ u (n + 2)) atTop = repetitionExponent a := liminf_nat_add u 2
  let g : ℕ → ℝ≥0∞ := fun n ↦ ((n + 2 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)
  apply le_antisymm
  · have hdecomp : ∀ᶠ n : ℕ in atTop,
        ((firstDisjointRepeat a (n + 2) + 1 : ℕ∞) : ℝ≥0∞) / (n : ℝ≥0∞) =
          g n * u (n + 2) + (n : ℝ≥0∞)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ENat.toENNReal_add, ENat.toENNReal_one, ENNReal.add_div, one_div]; congr 1; dsimp [g, u]
      have h1 : (((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 2 : ℕ) : ℝ≥0∞)) = 1 :=
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (n + 2))
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        show (firstDisjointRepeat a (n + 2) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ =
          (firstDisjointRepeat a (n + 2) : ℝ≥0∞) * 1 * (n : ℝ≥0∞)⁻¹ by ring, ← h1]; ring
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (.inr ENNReal.ofNat_ne_top)
    have hfactor : Tendsto g atTop (𝓝 1) := by
      refine (add_zero (1 : ℝ≥0∞) ▸ tendsto_const_nhds.add h2).congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      dsimp only [g]; rw [Nat.cast_add, Nat.cast_ofNat, ENNReal.add_div,
        ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n),
        div_eq_mul_inv]
    have hlimsup_one : limsup g atTop = 1 := hfactor.limsup_eq
    let f₁ : ℕ → ℝ≥0∞ := fun n ↦ g n * u (n + 2)
    have hadd_zero := ENNReal.liminf_add_of_right_tendsto_zero ENNReal.tendsto_inv_nat_nhds_zero f₁
    change liminf (fun n : ℕ ↦ f₁ n + (n : ℝ≥0∞)⁻¹) atTop = liminf f₁ atTop at hadd_zero
    rw [liminf_congr hdecomp, hadd_zero]
    exact (ENNReal.liminf_mul_le (u := g) (v := fun n ↦ u (n + 2))
      (.inl (by rw [hlimsup_one]; exact one_ne_zero))
      (.inl (by rw [hlimsup_one]; exact ENNReal.one_ne_top))).trans_eq
      (by rw [hlimsup_one, one_mul, hu_shift])
  · refine hu_shift ▸ liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ENNReal.div_le_div (by exact_mod_cast (le_self_add : firstDisjointRepeat a (n + 2) ≤ _))
      (by exact_mod_cast Nat.le_add_right n 2)
end DisjointRepeats

/-! ### 4. Combinatorial `W U V U` prefix factorizations and Bugeaud's left-mismatch dichotomy -/

section PrefixFactorizations
variable {A : Type*}

private theorem prefixWord_wuvu_of_repeat (a : ℕ → A) (i n d : ℕ)
    (hrep : prefixWord (shift i a) n = prefixWord (shift (i + n + d) a) n) :
    prefixWord a (prefixWord a i ++ prefixWord (shift i a) n ++
      prefixWord (shift (i + n) a) d ++ prefixWord (shift i a) n).length =
      prefixWord a i ++ prefixWord (shift i a) n ++
        prefixWord (shift (i + n) a) d ++ prefixWord (shift i a) n := by
  have hlen : (prefixWord a i ++ prefixWord (shift i a) n ++
      prefixWord (shift (i + n) a) d ++ prefixWord (shift i a) n).length = i + n + d + n := by
    simp; ring
  rw [hlen, prefixWord_add a (i + n + d) n, prefixWord_add a (i + n) d, prefixWord_add a i n, hrep]

private theorem repeat_of_prefixWord_wuvu {a : ℕ → A} {W U V : List A}
    (hpre : prefixWord a (W ++ U ++ V ++ U).length = W ++ U ++ V ++ U) :
    prefixWord (shift W.length a) U.length =
      prefixWord (shift (W.length + U.length + V.length) a) U.length := by
  have hlen : (W ++ U ++ V ++ U).length = W.length + U.length + V.length + U.length := by simp; ring
  rw [hlen, prefixWord_add a (W.length + U.length + V.length) U.length,
    prefixWord_add a (W.length + U.length) V.length, prefixWord_add a W.length U.length] at hpre
  have h1 := List.append_inj hpre (by simp)
  exact (List.append_inj (List.append_inj h1.1 (by simp)).1 (by simp)).2.trans h1.2.symm

private theorem frequently_finset_pigeonhole (P : ℕ → ℕ) :
    ∀ k : ℕ, (∃ᶠ n : ℕ in atTop, P n < k) → ∃ w < k, ∃ᶠ n : ℕ in atTop, P n = w
  | 0, h => False.elim (h (Eventually.of_forall fun _ hn ↦ by omega))
  | k + 1, h => by
    by_cases hk : ∃ᶠ n : ℕ in atTop, P n = k
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · rw [Filter.not_frequently] at hk
      obtain ⟨w, hw, hfreq⟩ :=
        frequently_finset_pigeonhole P k ((h.and_eventually hk).mono fun _ ⟨h1, h2⟩ ↦ by omega)
      exact ⟨w, Nat.lt_succ_of_lt hw, hfreq⟩

/-- **Bugeaud--Kim `W U V U` prefix factorization**: for any infinite word `a : ℕ → A` with
`repetitionExponent a < ⊤`, there exist word sequences `W U V : ℕ → List A` and `C : ℝ` (`0 < C`)
such that for every `n : ℕ`, `W n ++ U n ++ V n ++ U n` is a prefix of `a`, `1 ≤ (U n).length`,
`((W n).length + (V n).length : ℝ) ≤ C * ((U n).length : ℝ)`, and both `(W n).length` and
`(U n).length` tend to `∞`. -/
theorem exists_prefix_wuvu_of_repetitionExponent_lt_top {a : ℕ → A}
    (ha : repetitionExponent a < ⊤) :
    ∃ (W U V : ℕ → List A) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, prefixWord a (W n ++ U n ++ V n ++ U n).length = W n ++ U n ++ V n ++ U n ∧
        1 ≤ (U n).length ∧ ((W n).length + (V n).length : ℝ) ≤ C * ((U n).length : ℝ)) ∧
      Tendsto (fun n ↦ (W n).length) atTop atTop ∧ Tendsto (fun n ↦ (U n).length) atTop atTop := by
  let K : ℕ := Nat.floor (repetitionExponent a).toReal + 1
  have hrep_lt : repetitionExponent a < (K : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal ha.ne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _)
  have hfreq : ∃ᶠ L : ℕ in atTop, 2 ≤ L ∧
      (firstDisjointRepeat a L : ℝ≥0∞) / (L : ℝ≥0∞) < (K : ℝ≥0∞) :=
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hrep_lt).and_eventually
      (eventually_ge_atTop 2)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨Lseq, hL_mono, hL_spec⟩ := extraction_of_frequently_atTop hfreq
  have hraw : ∀ n : ℕ, ∃ i m : ℕ, i + Lseq n ≤ m ∧ m ≤ K * Lseq n ∧
      prefixWord (shift i a) (Lseq n) = prefixWord (shift m a) (Lseq n) := fun n ↦ by
    obtain ⟨hL2, hdiv⟩ := hL_spec n
    have hmul : (firstDisjointRepeat a (Lseq n) : ℝ≥0∞) < ((K * Lseq n : ℕ) : ℝ≥0∞) := by
      simpa [Nat.cast_mul] using (ENNReal.div_lt_iff
        (.inl (Nat.cast_ne_zero.mpr (by omega))) (.inl (ENNReal.natCast_ne_top (Lseq n)))).mp hdiv
    have hfin : firstDisjointRepeat a (Lseq n) < ⊤ :=
      (ENat.toENNReal_lt.mp (hmul.trans_eq (ENat.toENNReal_coe (K * Lseq n)).symm)).trans
        (ENat.natCast_lt_top _)
    let m := (firstDisjointRepeat a (Lseq n)).toNat
    have hm_cast : ((m : ℕ) : ℝ≥0∞) = (firstDisjointRepeat a (Lseq n) : ℝ≥0∞) := by
      exact_mod_cast ENat.natCast_toNat hfin.ne
    obtain ⟨i, hi_le, hpre⟩ := hasDisjointRepeatAt_toNat_firstDisjointRepeat hfin
    exact ⟨i, m, hi_le, le_of_lt (Nat.cast_lt.mp (hm_cast ▸ hmul)), hpre⟩
  choose idx mpos hidx_le hm_le hpre_eq using hraw
  let W : ℕ → List A := fun n ↦ prefixWord a (idx n + Lseq n / 2)
  let U : ℕ → List A := fun n ↦ prefixWord (shift (idx n + Lseq n / 2) a) (Lseq n - Lseq n / 2)
  let V : ℕ → List A := fun n ↦
    prefixWord (shift (idx n + Lseq n) a) ((mpos n - (idx n + Lseq n)) + Lseq n / 2)
  have half_top {f : ℕ → ℕ} (hf : ∀ n, Lseq n / 2 ≤ f n) : Tendsto f atTop atTop :=
    tendsto_atTop.mpr fun B ↦ by
      filter_upwards [hL_mono.tendsto_atTop (eventually_ge_atTop (2 * B))] with n hn
      change 2 * B ≤ Lseq n at hn; have := hf n; omega
  refine ⟨W, U, V, 2 * (K : ℝ) + 2, by positivity, fun n ↦ ?_,
    half_top fun n ↦ by simp [W], half_top fun n ↦ by simp [U]; omega⟩
  have hL2 : 2 ≤ Lseq n := (hL_spec n).1
  have hidx : idx n + Lseq n ≤ mpos n := hidx_le n
  have hmK : mpos n ≤ K * Lseq n := hm_le n
  let h := Lseq n / 2; let r := Lseq n - h
  have hrep_r : prefixWord (shift (idx n + h) a) r =
      prefixWord (shift ((idx n + h) + r + ((mpos n - (idx n + Lseq n)) + h)) a) r := by
    have hfull := hpre_eq n
    rw [show Lseq n = h + r by dsimp [r, h]; omega, prefixWord_add (shift (idx n) a) h r,
      prefixWord_add (shift (mpos n) a) h r] at hfull
    have hright := (List.append_inj hfull (by simp)).2
    rw [← shift_add (idx n) h a, ← shift_add (mpos n) h a] at hright
    rwa [show mpos n + h = (idx n + h) + r + ((mpos n - (idx n + Lseq n)) + h) by omega] at hright
  have hwuvu : prefixWord a (W n ++ U n ++ V n ++ U n).length = W n ++ U n ++ V n ++ U n := by
    have hw := prefixWord_wuvu_of_repeat a (idx n + h) r ((mpos n - (idx n + Lseq n)) + h) hrep_r
    rwa [show idx n + h + r = idx n + Lseq n by omega] at hw
  have hsum_nat : (W n).length + (V n).length ≤ (2 * K + 2) * (U n).length := by
    simp only [W, U, V, length_prefixWord]
    have h1 : (idx n + Lseq n / 2) + ((mpos n - (idx n + Lseq n)) + Lseq n / 2) ≤
        mpos n + Lseq n := by omega
    have h2 : Lseq n ≤ 2 * (Lseq n - Lseq n / 2) := by omega
    nlinarith
  exact ⟨hwuvu, by simp [U]; omega, by exact_mod_cast hsum_nat⟩

/-- **Bugeaud's even-length left-mismatch dichotomy**: for any infinite word `a : ℕ → A` with
`repetitionExponent a < ⊤`, there exists `C : ℝ` (`0 < C`) such that either (1) some constant
prefix `W₀` and sequences `U, V` give prefixes `W₀ ++ U n ++ V n ++ U n` with `2 ≤ (U n).length`,
`Even (U n).length`, `((V n).length : ℝ) ≤ C * ((U n).length : ℝ)`, and `StrictMono (U ·).length`,
or (2) sequences `W, U, V` give prefixes `W n ++ U n ++ V n ++ U n` with `1 ≤ (W n).length`,
`2 ≤ (U n).length`, `Even (U n).length`,
`((W n).length + (V n).length : ℝ) ≤ C * ((U n).length : ℝ)`, left mismatch
`a ((W n).length - 1) ≠ a ((W n).length - 1 + (U n).length + (V n).length)`, and both
`StrictMono (W ·).length` and `StrictMono (U ·).length`. -/
theorem exists_even_wuvu_dichotomy_of_repetitionExponent_lt_top {a : ℕ → A}
    (ha : repetitionExponent a < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ((∃ (W₀ : List A) (U V : ℕ → List A),
          (∀ n : ℕ, 2 ≤ (U n).length ∧ Even (U n).length ∧
            ((V n).length : ℝ) ≤ C * ((U n).length : ℝ) ∧
            prefixWord a (W₀ ++ U n ++ V n ++ U n).length = W₀ ++ U n ++ V n ++ U n) ∧
          StrictMono (fun n ↦ (U n).length)) ∨
        (∃ W U V : ℕ → List A,
          (∀ n : ℕ, 1 ≤ (W n).length ∧ 2 ≤ (U n).length ∧ Even (U n).length ∧
            ((W n).length + (V n).length : ℝ) ≤ C * ((U n).length : ℝ) ∧
            prefixWord a (W n ++ U n ++ V n ++ U n).length = W n ++ U n ++ V n ++ U n ∧
            a ((W n).length - 1) ≠ a ((W n).length - 1 + (U n).length + (V n).length)) ∧
          StrictMono (fun n ↦ (W n).length) ∧ StrictMono (fun n ↦ (U n).length))) := by
  classical
  obtain ⟨W₀, U₀, V₀, C₀, hC₀_pos, hspec₀, _, hU₀_top⟩ :=
    exists_prefix_wuvu_of_repetitionExponent_lt_top ha
  have hstep : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ (U₀ m).length + 4 ≤ (U₀ k).length := fun m ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hU₀_top (eventually_ge_atTop ((U₀ m).length + 4)))
    exact ⟨max (m + 1) N, by omega, hN _ (le_max_right _ _)⟩
  choose nextIdx _ hnext_len using hstep
  obtain ⟨kStart, hkStart⟩ := eventually_atTop.mp (hU₀_top (eventually_ge_atTop 4))
  let idx₁ : ℕ → ℕ := fun n ↦ Nat.rec kStart (fun _ prev ↦ nextIdx prev) n
  have hU₁_ge4 : ∀ n : ℕ, 4 ≤ (U₀ (idx₁ n)).length := fun n ↦ by
    induction n with
    | zero => exact hkStart kStart le_rfl
    | succ n _ =>
      have hlen : (U₀ (idx₁ n)).length + 4 ≤ (U₀ (idx₁ (n + 1))).length := hnext_len (idx₁ n); omega
  let uLen : ℕ → ℕ := fun n ↦ (U₀ (idx₁ n)).length; let vLen : ℕ → ℕ := fun n ↦ (V₀ (idx₁ n)).length
  have hex_rep : ∀ n : ℕ, ∃ k : ℕ,
      prefixWord (shift k a) (uLen n) = prefixWord (shift (k + uLen n + vLen n) a) (uLen n) :=
    fun n ↦ ⟨(W₀ (idx₁ n)).length, repeat_of_prefixWord_wuvu (hspec₀ (idx₁ n)).1⟩
  let wMin : ℕ → ℕ := fun n ↦ Nat.find (hex_rep n)
  have hwMin_spec : ∀ n : ℕ, prefixWord (shift (wMin n) a) (uLen n) =
      prefixWord (shift (wMin n + uLen n + vLen n) a) (uLen n) := fun n ↦ Nat.find_spec (hex_rep n)
  have hwMin_le : ∀ n : ℕ, wMin n ≤ (W₀ (idx₁ n)).length :=
    fun n ↦ Nat.find_min' (hex_rep n) (repeat_of_prefixWord_wuvu (hspec₀ (idx₁ n)).1)
  have hwMin_mismatch : ∀ n : ℕ, 1 ≤ wMin n →
      a (wMin n - 1) ≠ a (wMin n - 1 + uLen n + vLen n) := fun n hw1 heq ↦ by
    refine Nat.find_min (hex_rep n) (by omega : wMin n - 1 < wMin n)
      (prefixWord_eq_iff.mpr ⟨by simp, fun j hj ↦ ?_⟩)
    rw [length_prefixWord] at hj
    rw [shift_apply, getElem_prefixWord _ _ j (by simpa using hj), shift_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using heq
    · have hprev := (prefixWord_eq_iff.mp (hwMin_spec n)).2 (j - 1) (by simp; omega)
      rw [getElem_prefixWord, shift_apply, shift_apply] at hprev
      rwa [show wMin n + (j - 1) = wMin n - 1 + j by omega,
        show wMin n + uLen n + vLen n + (j - 1) = wMin n - 1 + uLen n + vLen n + j by omega]
        at hprev
  let uEven : ℕ → ℕ := fun n ↦ 2 * (uLen n / 2); let vEven : ℕ → ℕ := fun n ↦ vLen n + uLen n % 2
  have huEven_ge2 : ∀ n : ℕ, 2 ≤ uEven n := fun n ↦ by have := hU₁_ge4 n; dsimp [uEven, uLen]; omega
  have huEven_even : ∀ n : ℕ, Even (uEven n) := fun n ↦ ⟨uLen n / 2, by ring⟩
  have huEven_strict : StrictMono uEven := strictMono_nat_of_lt_succ fun n ↦ by
    have hgap : (U₀ (idx₁ n)).length + 4 ≤ (U₀ (idx₁ (n + 1))).length := hnext_len (idx₁ n)
    dsimp [uEven, uLen] at *; omega
  have hsum_eq : ∀ n : ℕ, uEven n + vEven n = uLen n + vLen n := fun n ↦ by
    dsimp [uEven, vEven]; omega
  have hrep_even : ∀ n : ℕ, prefixWord (shift (wMin n) a) (uEven n) =
      prefixWord (shift (wMin n + uEven n + vEven n) a) (uEven n) := fun n ↦ by
    have hfull := hwMin_spec n
    rw [show wMin n + uLen n + vLen n = wMin n + uEven n + vEven n by have := hsum_eq n; omega,
      show uLen n = uEven n + (uLen n - uEven n) by dsimp [uEven]; omega,
      prefixWord_add (shift (wMin n) a) (uEven n),
      prefixWord_add (shift (wMin n + uEven n + vEven n) a) (uEven n)] at hfull
    exact (List.append_inj hfull (by simp)).1
  let C : ℝ := 2 * C₀ + 2
  have hratio_even : ∀ n : ℕ, ((wMin n : ℝ) + (vEven n : ℝ)) ≤ C * (uEven n : ℝ) := fun n ↦ by
    have h0 := (hspec₀ (idx₁ n)).2.2
    have hw_le : (wMin n : ℝ) ≤ ((W₀ (idx₁ n)).length : ℝ) := by exact_mod_cast hwMin_le n
    have hv_le : (vEven n : ℝ) ≤ (vLen n : ℝ) + 1 :=
      by exact_mod_cast (show vEven n ≤ vLen n + 1 by dsimp [vEven]; omega)
    have hu_ge : (uLen n : ℝ) ≤ 2 * (uEven n : ℝ) :=
      by exact_mod_cast (show uLen n ≤ 2 * uEven n by have := hU₁_ge4 n; dsimp [uEven, uLen]; omega)
    have hu_ge2 : (2 : ℝ) ≤ (uEven n : ℝ) := by exact_mod_cast huEven_ge2 n
    dsimp [C, uLen, vLen] at *; nlinarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  by_cases hbdd : ∃ M : ℕ, ∃ᶠ n : ℕ in atTop, wMin n ≤ M
  · rcases hbdd with ⟨M, hfreqM⟩
    obtain ⟨w₀, _, hfreq_w₀⟩ :=
      frequently_finset_pigeonhole wMin (M + 1) (hfreqM.mono fun _ hn ↦ by omega)
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hfreq_w₀
    refine Or.inl ⟨prefixWord a w₀, fun k ↦ prefixWord (shift w₀ a) (uEven (φ k)),
      fun k ↦ prefixWord (shift (w₀ + uEven (φ k)) a) (vEven (φ k)), fun k ↦ ?_,
      fun _ _ hij ↦ by simp only [length_prefixWord]; exact huEven_strict (hφ_mono hij)⟩
    have hrep_k : prefixWord (shift w₀ a) (uEven (φ k)) =
        prefixWord (shift (w₀ + uEven (φ k) + vEven (φ k)) a) (uEven (φ k)) := by
      simpa [hφ_eq k] using hrep_even (φ k)
    have hv_bound : ((vEven (φ k) : ℕ) : ℝ) ≤ C * ((uEven (φ k) : ℕ) : ℝ) := by
      have := hratio_even (φ k); have : (0 : ℝ) ≤ (wMin (φ k) : ℝ) := Nat.cast_nonneg _; linarith
    exact ⟨by simpa using huEven_ge2 (φ k), by simpa using huEven_even (φ k),
      by simpa using hv_bound, prefixWord_wuvu_of_repeat a w₀ (uEven (φ k)) (vEven (φ k)) hrep_k⟩
  · push Not at hbdd
    have hw_top : Tendsto wMin atTop atTop := tendsto_atTop.mpr fun B ↦ by
      rcases eq_or_ne B 0 with rfl | hB0
      · exact Eventually.of_forall fun _ ↦ Nat.zero_le _
      · exact (hbdd (B - 1)).mono fun _ hn ↦ by omega
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hw_top (eventually_ge_atTop 1))
    obtain ⟨φ, hφ_mono, hw_strict⟩ :=
      strictMono_subseq_of_tendsto_atTop (hw_top.comp (tendsto_add_atTop_nat N₁))
    let ψ : ℕ → ℕ := fun k ↦ φ k + N₁
    refine Or.inr ⟨fun k ↦ prefixWord a (wMin (ψ k)),
      fun k ↦ prefixWord (shift (wMin (ψ k)) a) (uEven (ψ k)),
      fun k ↦ prefixWord (shift (wMin (ψ k) + uEven (ψ k)) a) (vEven (ψ k)), fun k ↦ ?_,
      fun _ _ hij ↦ by simp only [length_prefixWord]; exact hw_strict hij, fun _ _ hij ↦ by
        simp only [length_prefixWord]; exact huEven_strict (Nat.add_lt_add_right (hφ_mono hij) N₁)⟩
    have hw1 : 1 ≤ wMin (ψ k) := hN₁ (ψ k) (Nat.le_add_left N₁ (φ k))
    have hmis : a (wMin (ψ k) - 1) ≠ a (wMin (ψ k) - 1 + uEven (ψ k) + vEven (ψ k)) := by
      have hm := hwMin_mismatch (ψ k) hw1
      rwa [show wMin (ψ k) - 1 + uEven (ψ k) + vEven (ψ k) =
        wMin (ψ k) - 1 + uLen (ψ k) + vLen (ψ k) by have := hsum_eq (ψ k); omega]
    exact ⟨by simpa using hw1, by simpa using huEven_ge2 (ψ k), by simpa using huEven_even (ψ k),
      by simpa using hratio_even (ψ k),
      prefixWord_wuvu_of_repeat a (wMin (ψ k)) (uEven (ψ k)) (vEven (ψ k)) (hrep_even (ψ k)),
      by simpa using hmis⟩
end PrefixFactorizations

end SymbolicDynamics.FullShift
