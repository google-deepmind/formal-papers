module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.PisanoPeriod.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Generalized Horadam Pisano Periods and Fibonacci Order of Apparition

This module extends `PaperLib.NumberTheory.PisanoPeriod.Basic` in two complementary directions:

1. **Generalized $(a, b)$-Fibonacci (Horadam) Pisano periods (`Int.pisanoHoradam`)**:
   the least positive period of `n ↦ (LinearRecurrence.horadam a b 1 1 n : ZMod d)` for
   arbitrary integers `a b : ℤ` modulo `d > 0` (guarded by `0` at `d = 0`).
   We prove unconditional periodicity via the pigeonhole principle on `(ZMod d) × (ZMod d)`,
   establish the `Function.IsLeastPosPeriod`, divisibility, and congruence APIs, prove that
   `Int.pisanoHoradam a b d ≠ 2` unconditionally, specialize to `Nat.pisanoFib`,
   `Nat.pisanoLucas`, and scalar multiples `Int.pisanoHoradam 0 b d`, and establish exact
   shift invariance `Int.pisanoHoradam b (a + b) d = Int.pisanoHoradam a b d`.

2. **Parity of `Nat.pisanoFib` and the order of apparition `Nat.fibApparition`** ($z(d)$):
   following Trojovský, we prove `Even (Nat.pisanoFib d)` for all `d ≥ 3` (with sharpness at
   `d = 2`), define the least positive index `Nat.fibApparition d` with `d ∣ fib (fibApparition d)`,
   prove `fibApparition d ∣ n ↔ d ∣ fib n`, show that the number of multiples of `d` in one
   Pisano period `[0, pisanoFib d)` equals `pisanoFib d / fibApparition d`, and prove
   `pisanoFib d / fibApparition d ∈ {1, 2, 4}` for `d ≥ 3` with equality to `4` if and only if
   `Odd (fibApparition d)` (alongside concrete witnesses realizing `1`, `2`, `4`, and sharpness
   at `d = 2`).

## Main declarations

* `Int.periodic_zmod_horadam`, `Int.periodic_zmod_horadam_iff`, `Int.pisanoHoradam`,
  `Int.pisanoHoradam_def`, `Int.isLeastPosPeriod_zmod_horadam`,
  `Int.pisanoHoradam_dvd_iff_periodic`, `Int.pisanoHoradam_dvd_of_dvd`,
  `Int.pisanoHoradam_ne_two`, `Int.pisanoHoradam_zero_one_eq_pisanoFib`,
  `Int.pisanoHoradam_two_one_eq_pisanoLucas`, `Int.pisanoHoradam_shift`,
  `Int.pisanoHoradam_zero_mul_of_isUnit`, `Int.pisanoHoradam_zero_mul`.
* `Nat.even_pisanoFib`, `Nat.not_even_pisanoFib_two`, `Nat.fibApparition`,
  `Nat.fibApparition_def`, `Nat.fibApparition_dvd_iff`, `Nat.fibApparition_dvd_pisanoFib`,
  `Nat.card_filter_dvd_pisanoFib`, `Nat.pisanoFib_div_fibApparition_mem`,
  `Nat.pisanoFib_div_fibApparition_eq_four_iff`.

## References

* J. D. Andoyo, *(a,b)-Fibonacci-Legendre Cordial Graphs and k-Pisano-Legendre Primes*,
  arXiv:2601.10561 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

/-! ### Periodicity of `(a, b)`-Fibonacci (Horadam) sequences modulo `d` -/

private lemma periodic_iff_zero_one_of_twoStep_add {R : Type*} [AddCommMonoid R] {u : ℕ → R}
    (hrec : ∀ n, u (n + 2) = u n + u (n + 1)) {p : ℕ} :
    Function.Periodic u p ↔ u p = u 0 ∧ u (p + 1) = u 1 := by
  constructor
  · intro hper
    exact ⟨by simpa using hper 0, by simpa [add_comm] using hper 1⟩
  · rintro ⟨h0, h1⟩ n
    induction n using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa [add_comm] using h1
    | more n ih0 ih1 =>
      have hidx : n + 2 + p = n + p + 2 := by omega
      have hidx1 : n + 1 + p = n + p + 1 := by omega
      rw [hidx, hrec (n + p), hrec n, ← hidx1, ih0, ih1]

private lemma twoStep_add_shift_back {R : Type*} [AddCommGroup R] {u : ℕ → R}
    (hrec : ∀ n, u (n + 2) = u n + u (n + 1)) {i j : ℕ} (hij : i ≤ j)
    (h0 : u i = u j) (h1 : u (i + 1) = u (j + 1)) :
    ∀ t ≤ i, u (i - t) = u (j - t) ∧ u (i - t + 1) = u (j - t + 1) := by
  intro t ht
  induction t with
  | zero => simpa using ⟨h0, h1⟩
  | succ t ih =>
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hi1 : i - (t + 1) + 1 = i - t := by omega
    have hj1 : j - (t + 1) + 1 = j - t := by omega
    have hi2 : i - (t + 1) + 2 = i - t + 1 := by omega
    have hj2 : j - (t + 1) + 2 = j - t + 1 := by omega
    refine ⟨?_, by rw [hi1, hj1]; exact ih0⟩
    have hback_i : u (i - (t + 1)) = u (i - t + 1) - u (i - t) := by
      have hr := hrec (i - (t + 1))
      rw [hi1, hi2] at hr
      exact eq_sub_of_add_eq hr.symm
    have hback_j : u (j - (t + 1)) = u (j - t + 1) - u (j - t) := by
      have hr := hrec (j - (t + 1))
      rw [hj1, hj2] at hr
      exact eq_sub_of_add_eq hr.symm
    rw [hback_i, hback_j, ih0, ih1]

private lemma exists_pos_periodic_of_twoStep_add {d : ℕ} (hd : 0 < d) {u : ℕ → ZMod d}
    (hrec : ∀ n, u (n + 2) = u n + u (n + 1)) :
    ∃ p, 0 < p ∧ Function.Periodic u p := by
  have hnz : NeZero d := ⟨hd.ne'⟩
  let pair : Fin (d ^ 2 + 1) → ZMod d × ZMod d := fun r ↦ (u r.val, u (r.val + 1))
  have hcard : Fintype.card (ZMod d × ZMod d) < Fintype.card (Fin (d ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨r₁, r₂, hne, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
  have hwlog : ∃ i j : ℕ, i < j ∧ u i = u j ∧ u (i + 1) = u (j + 1) := by
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · exact ⟨r₁.val, r₂.val, hlt, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨r₂.val, r₁.val, hgt, (Prod.mk.inj hpair).1.symm, (Prod.mk.inj hpair).2.symm⟩
  obtain ⟨i, j, hij, h0, h1⟩ := hwlog
  have hback := twoStep_add_shift_back hrec hij.le h0 h1 i le_rfl
  rw [Nat.sub_self] at hback
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (periodic_iff_zero_one_of_twoStep_add hrec).mpr ?_⟩
  exact ⟨hback.1.symm, hback.2.symm⟩

private lemma horadam_zmod_add_two (a b : ℤ) (d n : ℕ) :
    ((LinearRecurrence.horadam a b 1 1 (n + 2) : ℤ) : ZMod d) =
      ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d) +
        ((LinearRecurrence.horadam a b 1 1 (n + 1) : ℤ) : ZMod d) := by
  rw [LinearRecurrence.horadam_add_two, one_mul, one_mul, Int.cast_add, add_comm]

/-- For all `a, b : ℤ` and every `d > 0`, the reduced `(a, b)`-Fibonacci sequence
`n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)` has a positive period. -/
theorem periodic_zmod_horadam (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    ∃ p, 0 < p ∧
      Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) p :=
  exists_pos_periodic_of_twoStep_add hd (horadam_zmod_add_two a b d)

/-- Periodicity characterization for `n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)`
via the initial pair at `p` and `p + 1`. -/
theorem periodic_zmod_horadam_iff (a b : ℤ) {d p : ℕ} :
    Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) p ↔
      ((LinearRecurrence.horadam a b 1 1 p : ℤ) : ZMod d) = (a : ZMod d) ∧
        ((LinearRecurrence.horadam a b 1 1 (p + 1) : ℤ) : ZMod d) = (b : ZMod d) := by
  simpa [LinearRecurrence.horadam_zero, LinearRecurrence.horadam_one] using
    periodic_iff_zero_one_of_twoStep_add
      (u := fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d))
      (horadam_zmod_add_two a b d) (p := p)

/-! ### Definition and core API of `Int.pisanoHoradam` -/

/-- The `(a, b)`-Fibonacci Pisano period $\pi_d(a, b)$: the least positive period of
`n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)` for `0 < d`, and `0` at `d = 0`. -/
noncomputable def pisanoHoradam (a b : ℤ) (d : ℕ) : ℕ :=
  if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_horadam a b hd) else 0

/-- Definitional unfolding of `Int.pisanoHoradam`. -/
theorem pisanoHoradam_def (a b : ℤ) (d : ℕ) :
    pisanoHoradam a b d =
      if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_horadam a b hd) else 0 :=
  rfl

/-- Boundary value `pisanoHoradam a b 0 = 0`. -/
@[simp, grind =]
theorem pisanoHoradam_zero (a b : ℤ) : pisanoHoradam a b 0 = 0 := by
  simp [pisanoHoradam_def]

/-- For every `d > 0`, `pisanoHoradam a b d` is the least positive period of the reduced
`(a, b)`-Fibonacci sequence modulo `d`. -/
theorem isLeastPosPeriod_zmod_horadam (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Function.IsLeastPosPeriod (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d))
      (pisanoHoradam a b d) := by
  rw [pisanoHoradam_def]
  split_ifs
  have hspec := @Nat.find_spec _ (Classical.decPred _) (periodic_zmod_horadam a b hd)
  refine ⟨hspec.1, hspec.2, fun q hq_pos hq ↦ ?_⟩
  exact @Nat.find_min' _ (Classical.decPred _) (periodic_zmod_horadam a b hd) q ⟨hq_pos, hq⟩

/-- Positivity `0 < pisanoHoradam a b d` for `0 < d`. -/
theorem pisanoHoradam_pos (a b : ℤ) {d : ℕ} (hd : 0 < d) : 0 < pisanoHoradam a b d :=
  (isLeastPosPeriod_zmod_horadam a b hd).1

/-- `0 < pisanoHoradam a b d` holds if and only if `0 < d`. -/
@[simp]
theorem pisanoHoradam_pos_iff (a b : ℤ) {d : ℕ} : 0 < pisanoHoradam a b d ↔ 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact ⟨fun _ ↦ hd, fun _ ↦ pisanoHoradam_pos a b hd⟩

/-- `pisanoHoradam a b d = 0` holds if and only if `d = 0`. -/
@[simp]
theorem pisanoHoradam_eq_zero_iff (a b : ℤ) {d : ℕ} : pisanoHoradam a b d = 0 ↔ d = 0 := by
  have h := pisanoHoradam_pos_iff a b (d := d)
  omega

/-- Base value `pisanoHoradam a b 1 = 1`. -/
@[simp, grind =]
theorem pisanoHoradam_one (a b : ℤ) : pisanoHoradam a b 1 = 1 := by
  have h1 :
      Function.IsLeastPosPeriod
        (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod 1)) 1 :=
    ⟨Nat.one_pos, fun _ ↦ Subsingleton.elim _ _, fun q hq _ ↦ hq⟩
  exact (isLeastPosPeriod_zmod_horadam a b Nat.one_pos).unique h1

/-- `pisanoHoradam a b d` is a period of
`n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)` for every `d : ℕ`
(including `d = 0`). -/
theorem periodic_zmod_horadam_pisanoHoradam (a b : ℤ) (d : ℕ) :
    Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d))
      (pisanoHoradam a b d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pisanoHoradam_zero]
    intro n
    simp
  · exact (isLeastPosPeriod_zmod_horadam a b hd).2.1

/-- For `0 < d`, `q` is a period of `n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)`
if and only if `pisanoHoradam a b d ∣ q`. -/
theorem pisanoHoradam_dvd_iff_periodic (a b : ℤ) {d : ℕ} (hd : 0 < d) {q : ℕ} :
    pisanoHoradam a b d ∣ q ↔
      Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) q := by
  constructor
  · rintro ⟨k, rfl⟩
    simpa [mul_comm] using (periodic_zmod_horadam_pisanoHoradam a b d).nat_mul k
  · intro hper
    exact (isLeastPosPeriod_zmod_horadam a b hd).dvd_of_periodic hper

/-- Shift congruence `horadam a b 1 1 (n + pisanoHoradam a b d) ≡ horadam a b 1 1 n [ZMOD d]`. -/
theorem horadam_add_pisanoHoradam_modEq (a b : ℤ) (d n : ℕ) :
    LinearRecurrence.horadam a b 1 1 (n + pisanoHoradam a b d) ≡
      LinearRecurrence.horadam a b 1 1 n [ZMOD d] :=
  (ZMod.intCast_eq_intCast_iff _ _ d).mp (periodic_zmod_horadam_pisanoHoradam a b d n)

/-- Multiple-shift congruence
`horadam a b 1 1 (n + k * pisanoHoradam a b d) ≡ horadam a b 1 1 n [ZMOD d]`. -/
theorem horadam_add_mul_pisanoHoradam_modEq (a b : ℤ) (d k n : ℕ) :
    LinearRecurrence.horadam a b 1 1 (n + k * pisanoHoradam a b d) ≡
      LinearRecurrence.horadam a b 1 1 n [ZMOD d] := by
  have hper :
      Function.Periodic (fun m ↦ ((LinearRecurrence.horadam a b 1 1 m : ℤ) : ZMod d))
        (k * pisanoHoradam a b d) :=
    (periodic_zmod_horadam_pisanoHoradam a b d).nat_mul k
  exact (ZMod.intCast_eq_intCast_iff _ _ d).mp (hper n)

/-- Divisibility monotonicity: `d₁ ∣ d₂ → pisanoHoradam a b d₁ ∣ pisanoHoradam a b d₂`. -/
theorem pisanoHoradam_dvd_of_dvd (a b : ℤ) {d₁ d₂ : ℕ} (h : d₁ ∣ d₂) :
    pisanoHoradam a b d₁ ∣ pisanoHoradam a b d₂ := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · obtain rfl : d₂ = 0 := zero_dvd_iff.mp h
    simp
  · rw [pisanoHoradam_dvd_iff_periodic a b hd₁]
    intro n
    have hmod :
        LinearRecurrence.horadam a b 1 1 (n + pisanoHoradam a b d₂) ≡
          LinearRecurrence.horadam a b 1 1 n [ZMOD d₁] :=
      (horadam_add_pisanoHoradam_modEq a b d₂ n).of_dvd (Int.natCast_dvd_natCast.mpr h)
    exact (ZMod.intCast_eq_intCast_iff _ _ d₁).mpr hmod

/-- No `(a, b)`-Fibonacci sequence has Pisano period equal to `2` modulo any `d : ℕ`:
periodicity at `2` forces `b ≡ 0 (mod d)` and `a ≡ 0 (mod d)`, making `1` already a period. -/
theorem pisanoHoradam_ne_two (a b : ℤ) (d : ℕ) : pisanoHoradam a b d ≠ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · intro h2
    have hper2 :
        Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) 2 := by
      simpa [h2] using periodic_zmod_horadam_pisanoHoradam a b d
    obtain ⟨h0, h1⟩ := (periodic_zmod_horadam_iff a b).mp hper2
    have h2z : LinearRecurrence.horadam a b 1 1 2 = b + a := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, LinearRecurrence.horadam_add_two, one_mul, one_mul,
        LinearRecurrence.horadam_zero, LinearRecurrence.horadam_one]
    have h3z : LinearRecurrence.horadam a b 1 1 3 = (b + a) + b := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, LinearRecurrence.horadam_add_two, one_mul, one_mul,
        LinearRecurrence.horadam_one, h2z]
    rw [h2z, Int.cast_add] at h0
    rw [show (2 + 1 : ℕ) = 3 from rfl, h3z, Int.cast_add, Int.cast_add] at h1
    have hb0 : (b : ZMod d) = 0 := by linear_combination h0
    have ha0 : (a : ZMod d) = 0 := by linear_combination h1 - h0
    have hper1 :
        Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) 1 := by
      rw [periodic_zmod_horadam_iff]
      refine ⟨?_, ?_⟩
      · simp [LinearRecurrence.horadam_one, ha0, hb0]
      · rw [show (1 + 1 : ℕ) = 2 from rfl, h2z]
        simp [ha0, hb0]
    have hdvd1 : pisanoHoradam a b d ∣ 1 := (pisanoHoradam_dvd_iff_periodic a b hd).mpr hper1
    rw [h2] at hdvd1
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by decide)

/-! ### Specializations and shift invariance -/

private lemma horadam_zero_one_eq_nat_fib (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) 1 1 1 n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.horadam_add_two, one_mul, one_mul, Nat.fib_add_two, Int.natCast_add,
      ih0, ih1]
    ring

private lemma horadam_two_one_eq_nat_lucas (n : ℕ) :
    LinearRecurrence.horadam (2 : ℤ) 1 1 1 n = (Nat.lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.horadam_add_two, one_mul, one_mul, Nat.lucas_add_two, Int.natCast_add,
      ih0, ih1]
    ring

private lemma horadam_zero_b_eq_mul_fib (b : ℤ) (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) b 1 1 n = b * (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.horadam_add_two, one_mul, one_mul, Nat.fib_add_two, Int.natCast_add,
      ih0, ih1]
    ring

/-- The `(0, 1)`-Fibonacci Pisano period coincides with `Nat.pisanoFib`. -/
theorem pisanoHoradam_zero_one_eq_pisanoFib (d : ℕ) :
    pisanoHoradam 0 1 d = Nat.pisanoFib d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hfn :
        (fun n ↦ ((LinearRecurrence.horadam (0 : ℤ) 1 1 1 n : ℤ) : ZMod d)) =
          (fun n ↦ (Nat.fib n : ZMod d)) := by
      funext n
      rw [horadam_zero_one_eq_nat_fib n]
      norm_cast
    have h1 := isLeastPosPeriod_zmod_horadam 0 1 hd
    rw [hfn] at h1
    exact h1.unique (Nat.isLeastPosPeriod_zmod_fib hd)

/-- The `(2, 1)`-Fibonacci Pisano period coincides with `Nat.pisanoLucas`. -/
theorem pisanoHoradam_two_one_eq_pisanoLucas (d : ℕ) :
    pisanoHoradam 2 1 d = Nat.pisanoLucas d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hfn :
        (fun n ↦ ((LinearRecurrence.horadam (2 : ℤ) 1 1 1 n : ℤ) : ZMod d)) =
          (fun n ↦ (Nat.lucas n : ZMod d)) := by
      funext n
      rw [horadam_two_one_eq_nat_lucas n]
      norm_cast
    have h1 := isLeastPosPeriod_zmod_horadam 2 1 hd
    rw [hfn] at h1
    exact h1.unique (Nat.isLeastPosPeriod_zmod_lucas hd)

/-- Shifting a `(a, b)`-Fibonacci sequence by one index replaces `(a, b)` by `(b, a + b)`. -/
@[simp]
theorem horadam_succ_eq_shift (a b : ℤ) (n : ℕ) :
    LinearRecurrence.horadam a b 1 1 (n + 1) = LinearRecurrence.horadam b (a + b) 1 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, LinearRecurrence.horadam_add_two, one_mul, one_mul,
      LinearRecurrence.horadam_zero, LinearRecurrence.horadam_one, LinearRecurrence.horadam_one]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl]
    rw [LinearRecurrence.horadam_add_two a b 1 1 (n + 1), one_mul, one_mul]
    rw [LinearRecurrence.horadam_add_two b (a + b) 1 1 n, one_mul, one_mul]
    rw [ih0, show n + 1 + 1 = n + 2 from rfl, ih1]

/-- Exact shift invariance of generalized Pisano periods:
`pisanoHoradam b (a + b) d = pisanoHoradam a b d`. -/
theorem pisanoHoradam_shift (a b : ℤ) (d : ℕ) :
    pisanoHoradam b (a + b) d = pisanoHoradam a b d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hper_iff : ∀ q : ℕ,
        Function.Periodic (fun n ↦ ((LinearRecurrence.horadam b (a + b) 1 1 n : ℤ) : ZMod d)) q ↔
          Function.Periodic (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d)) q := by
      intro q
      constructor
      · intro hq
        rw [periodic_zmod_horadam_iff a b]
        have hq0 := ((periodic_zmod_horadam_iff b (a + b)).mp hq).1
        have hq1 := ((periodic_zmod_horadam_iff b (a + b)).mp hq).2
        rw [← horadam_succ_eq_shift a b q] at hq0
        rw [← horadam_succ_eq_shift a b (q + 1)] at hq1
        have h2 : ((LinearRecurrence.horadam a b 1 1 (q + 2) : ℤ) : ZMod d) =
            ((LinearRecurrence.horadam a b 1 1 q : ℤ) : ZMod d) +
              ((LinearRecurrence.horadam a b 1 1 (q + 1) : ℤ) : ZMod d) :=
          horadam_zmod_add_two a b d q
        rw [show q + 1 + 1 = q + 2 from rfl, h2] at hq1
        push_cast at hq0 hq1
        refine ⟨?_, hq0⟩
        linear_combination hq1 - hq0
      · intro hq
        rw [periodic_zmod_horadam_iff b (a + b)]
        rw [← horadam_succ_eq_shift a b q, ← horadam_succ_eq_shift a b (q + 1)]
        have h1 : ((LinearRecurrence.horadam a b 1 1 (q + 1) : ℤ) : ZMod d) = (b : ZMod d) :=
          ((periodic_zmod_horadam_iff a b).mp hq).2
        have h2 : ((LinearRecurrence.horadam a b 1 1 (q + 1 + 1) : ℤ) : ZMod d) =
            ((a + b : ℤ) : ZMod d) := by
          have h0 := ((periodic_zmod_horadam_iff a b).mp hq).1
          rw [show q + 1 + 1 = q + 2 from rfl, horadam_zmod_add_two, h0, h1]
          push_cast
          ring
        exact ⟨h1, h2⟩
    have h1 := isLeastPosPeriod_zmod_horadam b (a + b) hd
    have h2 := isLeastPosPeriod_zmod_horadam a b hd
    have h1' : Function.IsLeastPosPeriod
        (fun n ↦ ((LinearRecurrence.horadam a b 1 1 n : ℤ) : ZMod d))
        (pisanoHoradam b (a + b) d) :=
      ⟨h1.1, (hper_iff _).mp h1.2.1, fun q hqp hq ↦ h1.2.2 q hqp ((hper_iff q).mpr hq)⟩
    exact h1'.unique h2

/-- When `b` is a unit modulo `d` (with `0 < d`), scaling `(0, 1)` to `(0, b)` preserves the
Pisano period: `pisanoHoradam 0 b d = Nat.pisanoFib d`. -/
theorem pisanoHoradam_zero_mul_of_isUnit (b : ℤ) {d : ℕ} (hd : 0 < d) (hb : IsUnit (b : ZMod d)) :
    pisanoHoradam 0 b d = Nat.pisanoFib d := by
  have hper_iff : ∀ q : ℕ,
      Function.Periodic (fun n ↦ ((LinearRecurrence.horadam (0 : ℤ) b 1 1 n : ℤ) : ZMod d)) q ↔
        Function.Periodic (fun n ↦ (Nat.fib n : ZMod d)) q := by
    intro q
    change (∀ n, ((LinearRecurrence.horadam (0 : ℤ) b 1 1 (n + q) : ℤ) : ZMod d) =
        ((LinearRecurrence.horadam (0 : ℤ) b 1 1 n : ℤ) : ZMod d)) ↔
      ∀ n, (Nat.fib (n + q) : ZMod d) = (Nat.fib n : ZMod d)
    simp_rw [horadam_zero_b_eq_mul_fib, Int.cast_mul, Int.cast_natCast]
    constructor
    · intro h n
      exact hb.mul_left_cancel (h n)
    · intro h n
      rw [h n]
  have h1 := isLeastPosPeriod_zmod_horadam 0 b hd
  have h2 := Nat.isLeastPosPeriod_zmod_fib hd
  have h1' : Function.IsLeastPosPeriod (fun n ↦ (Nat.fib n : ZMod d)) (pisanoHoradam 0 b d) :=
    ⟨h1.1, (hper_iff _).mp h1.2.1, fun q hqp hq ↦ h1.2.2 q hqp ((hper_iff q).mpr hq)⟩
  exact h1'.unique h2

/-- For every prime `p` not dividing `b`, `pisanoHoradam 0 b p = Nat.pisanoFib p`. -/
theorem pisanoHoradam_zero_mul (b : ℤ) {p : ℕ} (hp : p.Prime) (hb : ¬ (p : ℤ) ∣ b) :
    pisanoHoradam 0 b p = Nat.pisanoFib p := by
  have hcop : Nat.Coprime b.natAbs p :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ hb (Int.natCast_dvd.mpr h)).symm
  have hu : IsUnit (b.natAbs : ZMod p) := (ZMod.isUnit_iff_coprime b.natAbs p).mpr hcop
  have hunit : IsUnit (b : ZMod p) := by
    rcases Int.natAbs_eq b with heq | heq
    · have : (b : ZMod p) = (b.natAbs : ZMod p) := by
        conv_lhs => rw [heq]
        simp
      rwa [this]
    · have : (b : ZMod p) = -(b.natAbs : ZMod p) := by
        conv_lhs => rw [heq]
        simp
      rw [this]
      exact hu.neg
  exact pisanoHoradam_zero_mul_of_isUnit b hp.pos hunit

/-- Degenerate boundary witness: for `(a, b) = (0, 0)` and `0 < d`, `pisanoHoradam 0 0 d = 1`. -/
theorem pisanoHoradam_zero_zero {d : ℕ} (hd : 0 < d) : pisanoHoradam 0 0 d = 1 := by
  have hper :
      Function.Periodic (fun n ↦ ((LinearRecurrence.horadam (0 : ℤ) 0 1 1 n : ℤ) : ZMod d)) 1 := by
    rw [periodic_zmod_horadam_iff (0 : ℤ) 0]
    simp [LinearRecurrence.horadam_add_two]
  have hle : pisanoHoradam 0 0 d ≤ 1 :=
    Nat.le_of_dvd Nat.one_pos ((pisanoHoradam_dvd_iff_periodic 0 0 hd).mpr hper)
  have hpos : 0 < pisanoHoradam 0 0 d := pisanoHoradam_pos 0 0 hd
  omega

end Int

namespace Nat

/-! ### Parity of `Nat.pisanoFib` and the order of apparition `Nat.fibApparition` -/

/-- For every `d ≥ 3`, `Nat.pisanoFib d` is even. -/
theorem even_pisanoFib {d : ℕ} (hd : 3 ≤ d) : Even (pisanoFib d) := by
  set p := pisanoFib d
  have hp3 : 3 ≤ p := three_le_pisanoFib (by omega)
  have hcass := fib_add_one_mul_fib_sub_one_sub_sq (by omega : 1 ≤ p)
  have hper := periodic_zmod_fib_pisanoFib d
  obtain ⟨hp0, hp1⟩ := periodic_zmod_fib_iff.mp hper
  have hrec : (fib (p + 1) : ℤ) = fib (p - 1) + fib p := by
    have hr := fib_add_two (n := p - 1)
    rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at hr
    exact_mod_cast hr
  have hcast := congrArg (Int.cast (R := ZMod d)) hcass
  push_cast at hcast
  have hprev : (fib (p - 1) : ZMod d) = 1 := by
    have hr := congrArg (Int.cast (R := ZMod d)) hrec
    push_cast at hr
    rw [hp0, hp1, add_zero] at hr
    exact hr.symm
  rw [hp0, hp1, hprev, one_mul, zero_pow two_ne_zero, sub_zero] at hcast
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hcast
  have h20 : ((2 : ℕ) : ZMod d) = 0 := by
    push_cast
    linear_combination hcast
  have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h20
  have hle2 : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Sharpness of `Nat.even_pisanoFib` at `d = 2`: `pisanoFib 2 = 3` is odd. -/
theorem not_even_pisanoFib_two : ¬ Even (pisanoFib 2) := by
  rw [pisanoFib_two]
  decide

/-- For every `d > 0`, there exists a positive index `n` with `d ∣ fib n`,
witnessed by `n = pisanoFib d`. -/
theorem exists_pos_fib_dvd {d : ℕ} (hd : 0 < d) : ∃ n, 0 < n ∧ d ∣ fib n := by
  refine ⟨pisanoFib d, pisanoFib_pos hd, ?_⟩
  have h0 := (periodic_zmod_fib_iff.mp (periodic_zmod_fib_pisanoFib d)).1
  exact (ZMod.natCast_eq_zero_iff (fib (pisanoFib d)) d).mp h0

/-- The Fibonacci order of apparition $z(d)$: the smallest positive integer `n` such that
`d ∣ fib n` for `0 < d`, and `0` at `d = 0`. -/
noncomputable def fibApparition (d : ℕ) : ℕ :=
  if hd : 0 < d then
    @Nat.find _ (Classical.decPred _) (exists_pos_fib_dvd hd)
  else 0

/-- Definitional unfolding of `Nat.fibApparition`. -/
theorem fibApparition_def (d : ℕ) :
    fibApparition d =
      if hd : 0 < d then
        @Nat.find _ (Classical.decPred _) (exists_pos_fib_dvd hd)
      else 0 :=
  rfl

/-- Boundary value `fibApparition 0 = 0`. -/
@[simp, grind =]
theorem fibApparition_zero : fibApparition 0 = 0 := by
  simp [fibApparition]

/-- Base value `fibApparition 1 = 1`. -/
@[simp, grind =]
theorem fibApparition_one : fibApparition 1 = 1 := by
  rw [fibApparition]
  split_ifs with hd
  · apply le_antisymm
    · exact @Nat.find_min' _ (Classical.decPred _) (exists_pos_fib_dvd hd) 1
        ⟨Nat.one_pos, one_dvd _⟩
    · exact (@Nat.find_spec _ (Classical.decPred _) (exists_pos_fib_dvd hd)).1
  · exact absurd Nat.one_pos hd

/-- Positivity `0 < fibApparition d` for `0 < d`. -/
theorem fibApparition_pos {d : ℕ} (hd : 0 < d) : 0 < fibApparition d := by
  rw [fibApparition]
  split_ifs
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_pos_fib_dvd hd)).1

/-- `0 < fibApparition d` holds if and only if `0 < d`. -/
@[simp]
theorem fibApparition_pos_iff {d : ℕ} : 0 < fibApparition d ↔ 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact ⟨fun _ ↦ hd, fun _ ↦ fibApparition_pos hd⟩

/-- `fibApparition d = 0` holds if and only if `d = 0`. -/
@[simp]
theorem fibApparition_eq_zero_iff {d : ℕ} : fibApparition d = 0 ↔ d = 0 := by
  have h := fibApparition_pos_iff (d := d)
  omega

/-- Divisibility property at the order of apparition: `d ∣ fib (fibApparition d)`. -/
theorem dvd_fib_fibApparition (d : ℕ) : d ∣ fib (fibApparition d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [fibApparition]
    split_ifs with hd'
    · exact (@Nat.find_spec _ (Classical.decPred _) (exists_pos_fib_dvd hd')).2
    · exact absurd hd hd'

/-- Universal divisibility characterization of the order of apparition:
for all `d, n : ℕ`, `fibApparition d ∣ n ↔ d ∣ fib n`. -/
theorem fibApparition_dvd_iff (d n : ℕ) : fibApparition d ∣ n ↔ d ∣ fib n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · constructor
    · intro h
      exact (dvd_fib_fibApparition d).trans (fib_dvd _ _ h)
    · intro hdvd
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      · have hz_pos : 0 < fibApparition d := fibApparition_pos hd
        have hgcd_pos : 0 < Nat.gcd (fibApparition d) n := Nat.gcd_pos_of_pos_left n hz_pos
        have hgcd_dvd : d ∣ fib (Nat.gcd (fibApparition d) n) := by
          rw [fib_gcd]
          exact Nat.dvd_gcd (dvd_fib_fibApparition d) hdvd
        have hle : fibApparition d ≤ Nat.gcd (fibApparition d) n := by
          conv_lhs => rw [fibApparition]
          split_ifs with hd'
          · exact @Nat.find_min' _ (Classical.decPred _) (exists_pos_fib_dvd hd')
              (Nat.gcd (fibApparition d) n) ⟨hgcd_pos, hgcd_dvd⟩
          · exact absurd hd hd'
        have heq : Nat.gcd (fibApparition d) n = fibApparition d :=
          le_antisymm (Nat.gcd_le_left n hz_pos) hle
        rw [← heq]
        exact Nat.gcd_dvd_right (fibApparition d) n

/-- `fibApparition d` divides `pisanoFib d` for every `d : ℕ`. -/
theorem fibApparition_dvd_pisanoFib (d : ℕ) : fibApparition d ∣ pisanoFib d := by
  rw [fibApparition_dvd_iff]
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    (periodic_zmod_fib_iff.mp (periodic_zmod_fib_pisanoFib d)).1

/-- Concrete evaluation `fibApparition 2 = 3`. -/
theorem fibApparition_two : fibApparition 2 = 3 := by
  have hdvd : fibApparition 2 ∣ 3 := (fibApparition_dvd_iff 2 3).mpr (by decide)
  have hpos : 0 < fibApparition 2 := fibApparition_pos (by decide)
  have hle : fibApparition 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : fibApparition 2 ≠ 1 := fun h1 ↦ by
    have := dvd_fib_fibApparition 2
    rw [h1] at this
    exact absurd this (by decide)
  have hne2 : fibApparition 2 ≠ 2 := fun h2 ↦ by
    have := dvd_fib_fibApparition 2
    rw [h2] at this
    exact absurd this (by decide)
  omega

/-- Concrete evaluation `fibApparition 3 = 4`. -/
theorem fibApparition_three : fibApparition 3 = 4 := by
  have hdvd : fibApparition 3 ∣ 4 := (fibApparition_dvd_iff 3 4).mpr (by decide)
  have hpos : 0 < fibApparition 3 := fibApparition_pos (by decide)
  have hle : fibApparition 3 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : fibApparition 3 ≠ 1 := fun h1 ↦ by
    have := dvd_fib_fibApparition 3
    rw [h1] at this
    exact absurd this (by decide)
  have hne2 : fibApparition 3 ≠ 2 := fun h2 ↦ by
    have := dvd_fib_fibApparition 3
    rw [h2] at this
    exact absurd this (by decide)
  have hne3 : fibApparition 3 ≠ 3 := fun h3 ↦ by
    have := dvd_fib_fibApparition 3
    rw [h3] at this
    exact absurd this (by decide)
  omega

/-- Concrete evaluation `fibApparition 5 = 5`. -/
theorem fibApparition_five : fibApparition 5 = 5 := by
  have hdvd : fibApparition 5 ∣ 5 := (fibApparition_dvd_iff 5 5).mpr (by decide)
  have hpos : 0 < fibApparition 5 := fibApparition_pos (by decide)
  have hle : fibApparition 5 ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : fibApparition 5 ≠ 1 := fun h1 ↦ by
    have := dvd_fib_fibApparition 5
    rw [h1] at this
    exact absurd this (by decide)
  have hne2 : fibApparition 5 ≠ 2 := fun h2 ↦ by
    have := dvd_fib_fibApparition 5
    rw [h2] at this
    exact absurd this (by decide)
  have hne3 : fibApparition 5 ≠ 3 := fun h3 ↦ by
    have := dvd_fib_fibApparition 5
    rw [h3] at this
    exact absurd this (by decide)
  have hne4 : fibApparition 5 ≠ 4 := fun h4 ↦ by
    have := dvd_fib_fibApparition 5
    rw [h4] at this
    exact absurd this (by decide)
  omega

/-- Within one Pisano period `[0, pisanoFib d)`, the number of indices `i` with `d ∣ fib i` equals
`pisanoFib d / fibApparition d`. -/
theorem card_filter_dvd_pisanoFib {d : ℕ} (hd : 0 < d) :
    ((Finset.range (pisanoFib d)).filter fun i ↦ d ∣ fib i).card =
      pisanoFib d / fibApparition d := by
  set z := fibApparition d
  set π := pisanoFib d
  have hz_pos : 0 < z := fibApparition_pos hd
  have hzdvd : z ∣ π := fibApparition_dvd_pisanoFib d
  rw [← Finset.card_range (π / z)]
  refine Finset.card_bij (fun i _ ↦ i / z) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    have hlt : i < (π / z) * z := by
      rw [Nat.div_mul_cancel hzdvd]
      exact hi.1
    exact (Nat.div_lt_iff_lt_mul hz_pos).mpr hlt
  · rw [Finset.mem_filter] at hi₁ hi₂
    have hd1 : z ∣ i₁ := (fibApparition_dvd_iff d i₁).mpr hi₁.2
    have hd2 : z ∣ i₂ := (fibApparition_dvd_iff d i₂).mpr hi₂.2
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  · rw [Finset.mem_range] at hk
    refine ⟨k * z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
      Nat.mul_div_cancel k hz_pos⟩
    · calc
        k * z < (π / z) * z := Nat.mul_lt_mul_of_pos_right hk hz_pos
        _ = π := Nat.div_mul_cancel hzdvd
    · exact (fibApparition_dvd_iff d (k * z)).mp (dvd_mul_left z k)

private lemma zmod_fib_succ_sq_of_dvd {d m : ℕ} (hm : 1 ≤ m) (hdvd : d ∣ fib m) :
    (fib (m + 1) : ZMod d) ^ 2 = (-1 : ZMod d) ^ m := by
  have hcass := fib_add_one_mul_fib_sub_one_sub_sq hm
  have hrec : (fib (m + 1) : ℤ) = fib (m - 1) + fib m := by
    have hr := fib_add_two (n := m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hr
    exact_mod_cast hr
  have hcast := congrArg (Int.cast (R := ZMod d)) hcass
  push_cast at hcast
  have hm0 : (fib m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (fib m) d).mpr hdvd
  have hprev : (fib (m - 1) : ZMod d) = (fib (m + 1) : ZMod d) := by
    have hr := congrArg (Int.cast (R := ZMod d)) hrec
    push_cast at hr
    rw [hm0, add_zero] at hr
    exact hr.symm
  rw [hprev, hm0, zero_pow two_ne_zero, sub_zero, ← sq] at hcast
  exact hcast

private lemma zmod_fib_mul_add_one_of_dvd {d m : ℕ} (hdvd : d ∣ fib m) (k : ℕ) :
    (fib (k * m + 1) : ZMod d) = (fib (m + 1) : ZMod d) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : (k + 1) * m + 1 = k * m + m + 1 := by ring
    rw [hidx, fib_add (k * m) m]
    push_cast
    have hm0 : (fib m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (fib m) d).mpr hdvd
    rw [hm0, mul_zero, zero_add, ih, pow_succ]

private lemma two_mul_fibApparition_periodic_of_even {d : ℕ} (hd : 0 < d)
    (heven : Even (fibApparition d)) :
    Function.Periodic (fun n ↦ (fib n : ZMod d)) (2 * fibApparition d) := by
  set z := fibApparition d
  have hz_pos : 1 ≤ z := fibApparition_pos hd
  have hdvd : d ∣ fib z := dvd_fib_fibApparition d
  rw [periodic_zmod_fib_iff]
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mpr
      (hdvd.trans (fib_dvd z (2 * z) (dvd_mul_left z 2))), ?_⟩
  rw [zmod_fib_mul_add_one_of_dvd hdvd 2, zmod_fib_succ_sq_of_dvd hz_pos hdvd, heven.neg_one_pow]

private lemma four_mul_fibApparition_periodic {d : ℕ} (hd : 0 < d) :
    Function.Periodic (fun n ↦ (fib n : ZMod d)) (4 * fibApparition d) := by
  set z := fibApparition d
  have hz_pos : 1 ≤ z := fibApparition_pos hd
  have hdvd : d ∣ fib z := dvd_fib_fibApparition d
  rw [periodic_zmod_fib_iff]
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mpr
      (hdvd.trans (fib_dvd z (4 * z) (dvd_mul_left z 4))), ?_⟩
  rw [zmod_fib_mul_add_one_of_dvd hdvd 4, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    zmod_fib_succ_sq_of_dvd hz_pos hdvd, ← pow_mul, mul_comm z 2,
    (even_two_mul z).neg_one_pow]

/-- For every `d ≥ 3`, the ratio `pisanoFib d / fibApparition d` belongs to `{1, 2, 4}`. -/
theorem pisanoFib_div_fibApparition_mem {d : ℕ} (hd : 3 ≤ d) :
    pisanoFib d / fibApparition d ∈ ({1, 2, 4} : Set ℕ) := by
  set z := fibApparition d
  set π := pisanoFib d
  have hz_pos : 0 < z := fibApparition_pos (by omega)
  have hzdvd : z ∣ π := fibApparition_dvd_pisanoFib d
  have h4 : π ∣ 4 * z :=
    pisanoFib_dvd_iff_periodic.mpr (four_mul_fibApparition_periodic (by omega))
  have hq_pos : 0 < π / z := by
    have hπ_pos : 0 < π := pisanoFib_pos (by omega)
    rw [← Nat.div_mul_cancel hzdvd, mul_comm] at hπ_pos
    exact Nat.pos_of_mul_pos_left hπ_pos
  have hq_dvd4 : π / z ∣ 4 := by
    apply Nat.dvd_of_mul_dvd_mul_right hz_pos
    rwa [Nat.div_mul_cancel hzdvd]
  have hq_le4 : π / z ≤ 4 := Nat.le_of_dvd (by decide) hq_dvd4
  interval_cases hq : π / z
  · simp
  · simp
  · exact absurd hq_dvd4 (by decide)
  · simp

/-- **Trojovský's ratio characterization:** for every `d ≥ 3`,
`pisanoFib d / fibApparition d = 4` if and only if `Odd (fibApparition d)`. -/
theorem pisanoFib_div_fibApparition_eq_four_iff {d : ℕ} (hd : 3 ≤ d) :
    pisanoFib d / fibApparition d = 4 ↔ Odd (fibApparition d) := by
  set z := fibApparition d
  set π := pisanoFib d
  have hz_pos : 1 ≤ z := fibApparition_pos (by omega)
  have hzdvd : z ∣ π := fibApparition_dvd_pisanoFib d
  have hdvd_z : d ∣ fib z := dvd_fib_fibApparition d
  constructor
  · intro h4
    by_contra hnot
    have heven : Even z := Nat.not_odd_iff_even.mp hnot
    have h2 : π ∣ 2 * z :=
      pisanoFib_dvd_iff_periodic.mpr (two_mul_fibApparition_periodic_of_even (by omega) heven)
    have hq_dvd2 : π / z ∣ 2 := by
      apply Nat.dvd_of_mul_dvd_mul_right hz_pos
      rwa [Nat.div_mul_cancel hzdvd]
    rw [h4] at hq_dvd2
    exact absurd hq_dvd2 (by decide)
  · intro hodd
    have hnot2z : ¬ Function.Periodic (fun n ↦ (fib n : ZMod d)) (2 * z) := by
      intro hper2
      have h1 := (periodic_zmod_fib_iff.mp hper2).2
      rw [zmod_fib_mul_add_one_of_dvd hdvd_z 2, zmod_fib_succ_sq_of_dvd hz_pos hdvd_z,
        hodd.neg_one_pow] at h1
      have h20 : ((2 : ℕ) : ZMod d) = 0 := by
        push_cast
        linear_combination -h1
      have hdvd2 : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h20
      have hle2 : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      omega
    rcases pisanoFib_div_fibApparition_mem hd with h1 | h2 | h4
    · exfalso
      apply hnot2z
      rw [← pisanoFib_dvd_iff_periodic]
      refine ⟨2, ?_⟩
      change 2 * z = π * 2
      rw [← Nat.div_mul_cancel hzdvd, h1]
      ring
    · exfalso
      apply hnot2z
      rw [← pisanoFib_dvd_iff_periodic]
      refine ⟨1, ?_⟩
      change 2 * z = π * 1
      rw [← Nat.div_mul_cancel hzdvd, h2]
      ring
    · exact h4

/-- Sharpness of `Nat.pisanoFib_div_fibApparition_eq_four_iff` at `d = 2`: `Odd (fibApparition 2)`,
yet `pisanoFib 2 / fibApparition 2 = 1 ≠ 4`. -/
theorem pisanoFib_two_div_fibApparition_two : pisanoFib 2 / fibApparition 2 = 1 := by
  rw [pisanoFib_two, fibApparition_two]

/-- Witness realizing quotient `2 ∈ {1, 2, 4}`: `pisanoFib 3 / fibApparition 3 = 2`. -/
theorem pisanoFib_three_div_fibApparition_three : pisanoFib 3 / fibApparition 3 = 2 := by
  rw [pisanoFib_three, fibApparition_three]

/-- Witness realizing quotient `4 ∈ {1, 2, 4}`: `pisanoFib 5 / fibApparition 5 = 4`. -/
theorem pisanoFib_five_div_fibApparition_five : pisanoFib 5 / fibApparition 5 = 4 := by
  rw [pisanoFib_five, fibApparition_five]

/-- Witness realizing quotient `1 ∈ {1, 2, 4}` for `d ≥ 3`:
`pisanoFib 11 / fibApparition 11 = 1`. -/
theorem pisanoFib_eleven_div_fibApparition_eleven : pisanoFib 11 / fibApparition 11 = 1 := by
  have hπ_dvd : pisanoFib 11 ∣ 10 :=
    pisanoFib_dvd_iff_periodic.mpr (periodic_zmod_fib_iff.mpr (by decide))
  have hz_dvd : fibApparition 11 ∣ pisanoFib 11 := fibApparition_dvd_pisanoFib 11
  have hz_pos : 0 < fibApparition 11 := fibApparition_pos (by decide)
  have hz_dvd10 : fibApparition 11 ∣ 10 := hz_dvd.trans hπ_dvd
  have hfib_nz : ∀ k ∈ ({1, 2, 5} : Finset ℕ), ¬ 11 ∣ fib k := by decide
  have hz10 : fibApparition 11 = 10 := by
    have hdiv := dvd_fib_fibApparition 11
    have hne1 : fibApparition 11 ≠ 1 := fun h ↦ hfib_nz 1 (by decide) (h ▸ hdiv)
    have hne2 : fibApparition 11 ≠ 2 := fun h ↦ hfib_nz 2 (by decide) (h ▸ hdiv)
    have hne5 : fibApparition 11 ≠ 5 := fun h ↦ hfib_nz 5 (by decide) (h ▸ hdiv)
    rcases hz_dvd10 with ⟨m, hm⟩
    have hm_le : m ≤ 10 := by
      have : fibApparition 11 * m ≤ 10 := by omega
      nlinarith
    interval_cases m
    · omega
    · omega
    · exfalso; exact hne5 (by omega)
    · exfalso; have : 3 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; have : 4 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; exact hne2 (by omega)
    · exfalso; have : 6 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; have : 7 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; have : 8 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; have : 9 ∣ 10 := ⟨fibApparition 11, by omega⟩; exact absurd this (by decide)
    · exfalso; exact hne1 (by omega)
  have hle : pisanoFib 11 ≤ 10 := Nat.le_of_dvd (by decide) hπ_dvd
  have hge : 10 ≤ pisanoFib 11 := hz10 ▸ Nat.le_of_dvd (pisanoFib_pos (by decide)) hz_dvd
  have hπ10 : pisanoFib 11 = 10 := le_antisymm hle hge
  rw [hπ10, hz10]

end Nat
