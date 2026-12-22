module

public import PaperLib.Algebra.LinearRecurrence.AffineStep
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.LinearRecurrence.Lucas
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.NumberTheory.LegendreSymbol.Five

/-!
# Pisano Periods of Fibonacci and Lucas Sequences

This module develops the theory of **Pisano periods** for the Fibonacci sequence `Nat.fib` and
the companion Lucas sequence `Nat.lucas` modulo `d : ℕ`:

* `Nat.pisanoFib d` ($\pi(d)$) is the least positive period of `n ↦ (fib n : ZMod d)` for `0 < d`
  (and `0` at the boundary `d = 0`).
* `Nat.pisanoLucas d` ($\pi_L(d)$) is the least positive period of `n ↦ (lucas n : ZMod d)` for
  `0 < d` (and `0` at `d = 0`).

After proving unconditional periodicity modulo every `d > 0` via the pigeonhole principle on
`(ZMod d) × (ZMod d)` and backward/forward recurrence, we build the `Function.IsLeastPosPeriod`
and divisibility APIs for both `pisanoFib` and `pisanoLucas`, record small evaluations and lower
bounds `3 ≤ π(d)` / `3 ≤ π_L(d)` for `d ≥ 2`, establish **Wall's laws** ($\pi_L(d) \mid \pi(d)$,
equality when $5 \nmid d$, sharpness at $d = 5$, and $L_{k \pi_L(d) - 1} \equiv -1 \pmod{d}$),
prove **Wall's prime divisibility theorem** ($\pi(p) \mid p - 1$ for primes $p \equiv -1 \pmod{10}$
via quadratic reciprocity and the Binet formula over $\mathbb{F}_p$), and establish **Ehrlich's
exact formulas** $\pi(F_{2j}) = 4j$ and $\pi(F_{2j+1}) = 8j + 4$ for $j \ge 2$ together with
sharpness counterexamples at $j = 1$.

## Main declarations

* `Nat.periodic_zmod_fib`, `Nat.periodic_zmod_lucas`: existence of positive periods modulo `d > 0`.
* `Nat.pisanoFib`, `Nat.pisanoLucas`: Fibonacci and Lucas Pisano periods (guarded by `0` at
  `d = 0`).
* `Nat.isLeastPosPeriod_zmod_fib`, `Nat.isLeastPosPeriod_zmod_lucas`,
  `Nat.pisanoFib_dvd_iff_periodic`, `Nat.pisanoLucas_dvd_iff_periodic`: least-period and
  divisibility characterizations.
* `Nat.three_le_pisanoFib`, `Nat.three_le_pisanoLucas`, `Nat.pisanoFib_dvd_of_dvd`,
  `Nat.pisanoLucas_dvd_of_dvd`: lower bounds for `d ≥ 2` and divisibility monotonicity.
* `Nat.pisanoLucas_dvd_pisanoFib`, `Nat.pisanoFib_eq_pisanoLucas`,
  `Nat.pisanoFib_five_ne_pisanoLucas_five`, `Nat.lucas_mul_pisanoLucas_sub_one_zmod`,
  `Nat.lucas_mul_pisanoLucas_sub_one_modEq`: Wall's Fibonacci–Lucas period laws.
* `Nat.pisanoFib_dvd_prime_sub_one`, `Nat.pisanoLucas_dvd_prime_sub_one`: Wall's prime
  divisibility theorem for `p ≡ 9 [MOD 10]`.
* `Nat.four_mul_periodic_zmod_fib_two_mul`,
  `Nat.eight_mul_add_four_periodic_zmod_fib_two_mul_add_one`, `Nat.pisanoFib_fib_two_mul`,
  `Nat.pisanoFib_fib_two_mul_add_one`, `Nat.pisanoFib_fib_two_ne_four`,
  `Nat.pisanoFib_fib_three_ne_twelve`: Ehrlich's Pisano period formulas and $j = 1$ sharpness.

## References

* Kelly Lao, Steven J. Miller, Nicholas Rosa, Mark Shiliaev, Garrett Tresch, et al., *On
  Zeckendorf-Niven numbers and arithmetic progressions*, arXiv:2606.24006 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Existence of positive periods via pigeonhole -/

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

private lemma zmod_fib_add_two (d n : ℕ) :
    ((fib (n + 2) : ZMod d)) = (fib n : ZMod d) + (fib (n + 1) : ZMod d) := by
  rw [fib_add_two, Nat.cast_add]

private lemma zmod_lucas_add_two (d n : ℕ) :
    ((lucas (n + 2) : ZMod d)) = (lucas n : ZMod d) + (lucas (n + 1) : ZMod d) := by
  rw [lucas_add_two, Nat.cast_add]

/-- For every `d > 0`, the reduced Fibonacci sequence `n ↦ (fib n : ZMod d)` has a positive
period. -/
theorem periodic_zmod_fib {d : ℕ} (hd : 0 < d) :
    ∃ p, 0 < p ∧ Function.Periodic (fun n ↦ (fib n : ZMod d)) p :=
  exists_pos_periodic_of_twoStep_add hd (zmod_fib_add_two d)

/-- For every `d > 0`, the reduced Lucas sequence `n ↦ (lucas n : ZMod d)` has a positive
period. -/
theorem periodic_zmod_lucas {d : ℕ} (hd : 0 < d) :
    ∃ p, 0 < p ∧ Function.Periodic (fun n ↦ (lucas n : ZMod d)) p :=
  exists_pos_periodic_of_twoStep_add hd (zmod_lucas_add_two d)

/-- Characterization of periodicity of `n ↦ (fib n : ZMod d)` by the two initial congruences
`(fib p : ZMod d) = 0` and `(fib (p + 1) : ZMod d) = 1`. -/
theorem periodic_zmod_fib_iff {d p : ℕ} :
    Function.Periodic (fun n ↦ (fib n : ZMod d)) p ↔
      (fib p : ZMod d) = 0 ∧ (fib (p + 1) : ZMod d) = 1 := by
  simpa using periodic_iff_zero_one_of_twoStep_add (u := fun n ↦ (fib n : ZMod d))
    (zmod_fib_add_two d) (p := p)

/-- Characterization of periodicity of `n ↦ (lucas n : ZMod d)` by the two initial congruences
`(lucas p : ZMod d) = 2` and `(lucas (p + 1) : ZMod d) = 1`. -/
theorem periodic_zmod_lucas_iff {d p : ℕ} :
    Function.Periodic (fun n ↦ (lucas n : ZMod d)) p ↔
      (lucas p : ZMod d) = 2 ∧ (lucas (p + 1) : ZMod d) = 1 := by
  simpa using periodic_iff_zero_one_of_twoStep_add (u := fun n ↦ (lucas n : ZMod d))
    (zmod_lucas_add_two d) (p := p)

/-! ### Definitions of `pisanoFib` and `pisanoLucas` -/

/-- The Fibonacci Pisano period $\pi(d)$: the least positive period of `(fib n : ZMod d)` for
`0 < d`, and `0` at the boundary `d = 0`. -/
noncomputable def pisanoFib (d : ℕ) : ℕ :=
  if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_fib hd) else 0

/-- Definitional unfolding of `Nat.pisanoFib`. -/
theorem pisanoFib_def (d : ℕ) :
    pisanoFib d =
      if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_fib hd) else 0 :=
  rfl

/-- The Lucas Pisano period $\pi_L(d)$: the least positive period of `(lucas n : ZMod d)` for
`0 < d`, and `0` at the boundary `d = 0`. -/
noncomputable def pisanoLucas (d : ℕ) : ℕ :=
  if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_lucas hd) else 0

/-- Definitional unfolding of `Nat.pisanoLucas`. -/
theorem pisanoLucas_def (d : ℕ) :
    pisanoLucas d =
      if hd : 0 < d then @Nat.find _ (Classical.decPred _) (periodic_zmod_lucas hd) else 0 :=
  rfl

/-! ### Least-period, divisibility, and congruence API for `pisanoFib` -/

/-- Boundary value `pisanoFib 0 = 0`. -/
@[simp, grind =]
theorem pisanoFib_zero : pisanoFib 0 = 0 := by
  simp [pisanoFib_def]

/-- For every `d > 0`, `pisanoFib d` is the least positive period of `n ↦ (fib n : ZMod d)`. -/
theorem isLeastPosPeriod_zmod_fib {d : ℕ} (hd : 0 < d) :
    Function.IsLeastPosPeriod (fun n ↦ (fib n : ZMod d)) (pisanoFib d) := by
  rw [pisanoFib_def]
  split_ifs
  have hspec := @Nat.find_spec _ (Classical.decPred _) (periodic_zmod_fib hd)
  refine ⟨hspec.1, hspec.2, fun q hq_pos hq ↦ ?_⟩
  exact @Nat.find_min' _ (Classical.decPred _) (periodic_zmod_fib hd) q ⟨hq_pos, hq⟩

/-- Positivity `0 < pisanoFib d` for `0 < d`. -/
theorem pisanoFib_pos {d : ℕ} (hd : 0 < d) : 0 < pisanoFib d :=
  (isLeastPosPeriod_zmod_fib hd).pos

/-- `0 < pisanoFib d` holds if and only if `0 < d`. -/
@[simp]
theorem pisanoFib_pos_iff {d : ℕ} : 0 < pisanoFib d ↔ 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact ⟨fun _ ↦ hd, fun _ ↦ pisanoFib_pos hd⟩

/-- `pisanoFib d = 0` holds if and only if `d = 0`. -/
@[simp]
theorem pisanoFib_eq_zero_iff {d : ℕ} : pisanoFib d = 0 ↔ d = 0 := by
  have h := pisanoFib_pos_iff (d := d)
  omega

/-- `pisanoFib d` is a period of `n ↦ (fib n : ZMod d)` for every `d : ℕ` (including `d = 0`). -/
theorem periodic_zmod_fib_pisanoFib (d : ℕ) :
    Function.Periodic (fun n ↦ (fib n : ZMod d)) (pisanoFib d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pisanoFib_zero]
    intro n
    simp
  · exact (isLeastPosPeriod_zmod_fib hd).periodic

/-- Periodicity characterization: `p` is a period of `n ↦ (fib n : ZMod d)` if and only if
`pisanoFib d ∣ p`. -/
theorem pisanoFib_dvd_iff_periodic {d p : ℕ} :
    pisanoFib d ∣ p ↔ Function.Periodic (fun n ↦ (fib n : ZMod d)) p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pisanoFib_zero, zero_dvd_iff]
    constructor
    · rintro rfl n
      simp
    · intro hper
      have h2 : fib (p + 2) = fib 2 := by
        simpa [add_comm] using hper 2
      by_contra hp
      have hgt : fib 2 < fib (p + 2) := fib_add_two_strictMono (a := 0) (b := p) (by omega)
      omega
  · constructor
    · rintro ⟨k, rfl⟩
      simpa [mul_comm] using (periodic_zmod_fib_pisanoFib d).nat_mul k
    · intro hper
      exact (isLeastPosPeriod_zmod_fib hd).dvd_of_periodic hper

/-- Base value `pisanoFib 1 = 1`. -/
@[simp, grind =]
theorem pisanoFib_one : pisanoFib 1 = 1 := by
  have h1 : Function.IsLeastPosPeriod (fun n ↦ (fib n : ZMod 1)) 1 :=
    ⟨Nat.one_pos, fun _ ↦ Subsingleton.elim _ _, fun q hq _ ↦ hq⟩
  exact (isLeastPosPeriod_zmod_fib Nat.one_pos).unique h1

/-- For every `d ≥ 2`, `3 ≤ pisanoFib d`. -/
theorem three_le_pisanoFib {d : ℕ} (hd : 2 ≤ d) : 3 ≤ pisanoFib d := by
  have hpos : 0 < pisanoFib d := pisanoFib_pos (by omega)
  have hper := (periodic_zmod_fib_pisanoFib d)
  have hne1 : pisanoFib d ≠ 1 := by
    intro h1
    have h0 := (periodic_zmod_fib_iff.mp (h1 ▸ hper)).1
    rw [fib_one, Nat.cast_one, ZMod.one_eq_zero_iff] at h0
    omega
  have hne2 : pisanoFib d ≠ 2 := by
    intro h2
    have h0 := (periodic_zmod_fib_iff.mp (h2 ▸ hper)).1
    rw [fib_two, Nat.cast_one, ZMod.one_eq_zero_iff] at h0
    omega
  omega

/-- For every `d ≥ 2`, `2 ≤ pisanoFib d`. -/
theorem two_le_pisanoFib {d : ℕ} (hd : 2 ≤ d) : 2 ≤ pisanoFib d :=
  le_trans (by decide : 2 ≤ 3) (three_le_pisanoFib hd)

/-- Shift congruence `fib (n + pisanoFib d) ≡ fib n [MOD d]`. -/
theorem fib_add_pisanoFib_modEq (d n : ℕ) : fib (n + pisanoFib d) ≡ fib n [MOD d] :=
  (ZMod.natCast_eq_natCast_iff _ _ d).mp (periodic_zmod_fib_pisanoFib d n)

/-- Multiple-shift congruence `fib (n + k * pisanoFib d) ≡ fib n [MOD d]`. -/
theorem fib_add_mul_pisanoFib_modEq (d k n : ℕ) :
    fib (n + k * pisanoFib d) ≡ fib n [MOD d] := by
  have hper : Function.Periodic (fun m ↦ (fib m : ZMod d)) (k * pisanoFib d) :=
    (periodic_zmod_fib_pisanoFib d).nat_mul k
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp (hper n)

/-- Zero congruence along multiples of `pisanoFib d`: `fib (k * pisanoFib d) ≡ 0 [MOD d]`. -/
theorem fib_mul_pisanoFib_modEq_zero (d k : ℕ) : fib (k * pisanoFib d) ≡ 0 [MOD d] := by
  simpa using fib_add_mul_pisanoFib_modEq d k 0

/-- Divisibility monotonicity for `pisanoFib`: `a ∣ b → pisanoFib a ∣ pisanoFib b`. -/
theorem pisanoFib_dvd_of_dvd {a b : ℕ} (h : a ∣ b) : pisanoFib a ∣ pisanoFib b := by
  rw [pisanoFib_dvd_iff_periodic]
  intro n
  have hmod : fib (n + pisanoFib b) ≡ fib n [MOD a] :=
    (fib_add_pisanoFib_modEq b n).of_dvd h
  exact (ZMod.natCast_eq_natCast_iff _ _ a).mpr hmod

/-! ### Least-period, divisibility, and congruence API for `pisanoLucas` -/

/-- Boundary value `pisanoLucas 0 = 0`. -/
@[simp, grind =]
theorem pisanoLucas_zero : pisanoLucas 0 = 0 := by
  simp [pisanoLucas_def]

/-- For every `d > 0`, `pisanoLucas d` is the least positive period of `n ↦ (lucas n : ZMod d)`. -/
theorem isLeastPosPeriod_zmod_lucas {d : ℕ} (hd : 0 < d) :
    Function.IsLeastPosPeriod (fun n ↦ (lucas n : ZMod d)) (pisanoLucas d) := by
  rw [pisanoLucas_def]
  split_ifs
  have hspec := @Nat.find_spec _ (Classical.decPred _) (periodic_zmod_lucas hd)
  refine ⟨hspec.1, hspec.2, fun q hq_pos hq ↦ ?_⟩
  exact @Nat.find_min' _ (Classical.decPred _) (periodic_zmod_lucas hd) q ⟨hq_pos, hq⟩

/-- Positivity `0 < pisanoLucas d` for `0 < d`. -/
theorem pisanoLucas_pos {d : ℕ} (hd : 0 < d) : 0 < pisanoLucas d :=
  (isLeastPosPeriod_zmod_lucas hd).pos

/-- `0 < pisanoLucas d` holds if and only if `0 < d`. -/
@[simp]
theorem pisanoLucas_pos_iff {d : ℕ} : 0 < pisanoLucas d ↔ 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact ⟨fun _ ↦ hd, fun _ ↦ pisanoLucas_pos hd⟩

/-- `pisanoLucas d = 0` holds if and only if `d = 0`. -/
@[simp]
theorem pisanoLucas_eq_zero_iff {d : ℕ} : pisanoLucas d = 0 ↔ d = 0 := by
  have h := pisanoLucas_pos_iff (d := d)
  omega

/-- `pisanoLucas d` is a period of `n ↦ (lucas n : ZMod d)` for every `d : ℕ`. -/
theorem periodic_zmod_lucas_pisanoLucas (d : ℕ) :
    Function.Periodic (fun n ↦ (lucas n : ZMod d)) (pisanoLucas d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pisanoLucas_zero]
    intro n
    simp
  · exact (isLeastPosPeriod_zmod_lucas hd).periodic

/-- Periodicity characterization: `p` is a period of `n ↦ (lucas n : ZMod d)` if and only if
`pisanoLucas d ∣ p`. -/
theorem pisanoLucas_dvd_iff_periodic {d p : ℕ} :
    pisanoLucas d ∣ p ↔ Function.Periodic (fun n ↦ (lucas n : ZMod d)) p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pisanoLucas_zero, zero_dvd_iff]
    constructor
    · rintro rfl n
      simp
    · intro hper
      have h1 : lucas (p + 1) = lucas 1 := by
        simpa [add_comm] using hper 1
      by_contra hp
      have hgt : lucas 1 < lucas (p + 1) := lucas_add_one_strictMono (a := 0) (b := p) (by omega)
      omega
  · constructor
    · rintro ⟨k, rfl⟩
      simpa [mul_comm] using (periodic_zmod_lucas_pisanoLucas d).nat_mul k
    · intro hper
      exact (isLeastPosPeriod_zmod_lucas hd).dvd_of_periodic hper

/-- Base value `pisanoLucas 1 = 1`. -/
@[simp, grind =]
theorem pisanoLucas_one : pisanoLucas 1 = 1 := by
  have h1 : Function.IsLeastPosPeriod (fun n ↦ (lucas n : ZMod 1)) 1 :=
    ⟨Nat.one_pos, fun _ ↦ Subsingleton.elim _ _, fun q hq _ ↦ hq⟩
  exact (isLeastPosPeriod_zmod_lucas Nat.one_pos).unique h1

/-- For every `d ≥ 2`, `3 ≤ pisanoLucas d`. -/
theorem three_le_pisanoLucas {d : ℕ} (hd : 2 ≤ d) : 3 ≤ pisanoLucas d := by
  have hpos : 0 < pisanoLucas d := pisanoLucas_pos (by omega)
  have hper := periodic_zmod_lucas_pisanoLucas d
  have hne1 : pisanoLucas d ≠ 1 := by
    intro h1
    have h0 := (periodic_zmod_lucas_iff.mp (h1 ▸ hper)).1
    rw [lucas_one, Nat.cast_one] at h0
    have h10 : (1 : ZMod d) = 0 := by linear_combination -h0
    rw [ZMod.one_eq_zero_iff] at h10
    omega
  have hne2 : pisanoLucas d ≠ 2 := by
    intro h2
    have h0 := (periodic_zmod_lucas_iff.mp (h2 ▸ hper)).1
    rw [lucas_two] at h0
    have h10 : (1 : ZMod d) = 0 := by linear_combination h0
    rw [ZMod.one_eq_zero_iff] at h10
    omega
  omega

/-- For every `d ≥ 2`, `2 ≤ pisanoLucas d`. -/
theorem two_le_pisanoLucas {d : ℕ} (hd : 2 ≤ d) : 2 ≤ pisanoLucas d :=
  le_trans (by decide : 2 ≤ 3) (three_le_pisanoLucas hd)

/-- Shift congruence `lucas (n + pisanoLucas d) ≡ lucas n [MOD d]`. -/
theorem lucas_add_pisanoLucas_modEq (d n : ℕ) : lucas (n + pisanoLucas d) ≡ lucas n [MOD d] :=
  (ZMod.natCast_eq_natCast_iff _ _ d).mp (periodic_zmod_lucas_pisanoLucas d n)

/-- Multiple-shift congruence `lucas (n + k * pisanoLucas d) ≡ lucas n [MOD d]`. -/
theorem lucas_add_mul_pisanoLucas_modEq (d k n : ℕ) :
    lucas (n + k * pisanoLucas d) ≡ lucas n [MOD d] := by
  have hper : Function.Periodic (fun m ↦ (lucas m : ZMod d)) (k * pisanoLucas d) :=
    (periodic_zmod_lucas_pisanoLucas d).nat_mul k
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp (hper n)

/-- Divisibility monotonicity for `pisanoLucas`: `a ∣ b → pisanoLucas a ∣ pisanoLucas b`. -/
theorem pisanoLucas_dvd_of_dvd {a b : ℕ} (h : a ∣ b) : pisanoLucas a ∣ pisanoLucas b := by
  rw [pisanoLucas_dvd_iff_periodic]
  intro n
  have hmod : lucas (n + pisanoLucas b) ≡ lucas n [MOD a] :=
    (lucas_add_pisanoLucas_modEq b n).of_dvd h
  exact (ZMod.natCast_eq_natCast_iff _ _ a).mpr hmod

/-! ### Concrete small values -/

/-- Concrete evaluation `pisanoFib 2 = 3`. -/
theorem pisanoFib_two : pisanoFib 2 = 3 := by
  have h3 : Function.Periodic (fun n ↦ (fib n : ZMod 2)) 3 :=
    periodic_zmod_fib_iff.mpr (by decide)
  have hdvd : pisanoFib 2 ∣ 3 := pisanoFib_dvd_iff_periodic.mpr h3
  have hge : 3 ≤ pisanoFib 2 := three_le_pisanoFib (by decide)
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge

/-- Concrete evaluation `pisanoFib 3 = 8`. -/
theorem pisanoFib_three : pisanoFib 3 = 8 := by
  have h8 : Function.Periodic (fun n ↦ (fib n : ZMod 3)) 8 :=
    periodic_zmod_fib_iff.mpr (by decide)
  have hdvd : pisanoFib 3 ∣ 8 := pisanoFib_dvd_iff_periodic.mpr h8
  have hge : 3 ≤ pisanoFib 3 := three_le_pisanoFib (by decide)
  have hne4 : pisanoFib 3 ≠ 4 := fun h4 ↦ by
    have hper4 : Function.Periodic (fun n ↦ (fib n : ZMod 3)) 4 :=
      h4 ▸ periodic_zmod_fib_pisanoFib 3
    have h5 := (periodic_zmod_fib_iff.mp hper4).2
    exact absurd h5 (by decide)
  rcases hdvd with ⟨m, hm⟩
  have hm_le : m ≤ 2 := by nlinarith
  interval_cases m <;> omega

/-- Concrete evaluation `pisanoFib 4 = 6`. -/
theorem pisanoFib_four : pisanoFib 4 = 6 := by
  have h6 : Function.Periodic (fun n ↦ (fib n : ZMod 4)) 6 :=
    periodic_zmod_fib_iff.mpr (by decide)
  have hdvd : pisanoFib 4 ∣ 6 := pisanoFib_dvd_iff_periodic.mpr h6
  have hge : 3 ≤ pisanoFib 4 := three_le_pisanoFib (by decide)
  have hne3 : pisanoFib 4 ≠ 3 := fun h3 ↦ by
    have hper3 : Function.Periodic (fun n ↦ (fib n : ZMod 4)) 3 :=
      h3 ▸ periodic_zmod_fib_pisanoFib 4
    have h3z := (periodic_zmod_fib_iff.mp hper3).1
    exact absurd h3z (by decide)
  rcases hdvd with ⟨m, hm⟩
  have hm_le : m ≤ 2 := by nlinarith
  interval_cases m <;> omega

/-- Concrete evaluation `pisanoFib 5 = 20`. -/
theorem pisanoFib_five : pisanoFib 5 = 20 := by
  have h20 : Function.Periodic (fun n ↦ (fib n : ZMod 5)) 20 :=
    periodic_zmod_fib_iff.mpr (by decide)
  have hdvd : pisanoFib 5 ∣ 20 := pisanoFib_dvd_iff_periodic.mpr h20
  have hge : 3 ≤ pisanoFib 5 := three_le_pisanoFib (by decide)
  have hne4 : pisanoFib 5 ≠ 4 := fun h4 ↦ by
    have h4z := (periodic_zmod_fib_iff.mp (h4 ▸ periodic_zmod_fib_pisanoFib 5)).1
    exact absurd h4z (by decide)
  have hne5 : pisanoFib 5 ≠ 5 := fun h5 ↦ by
    have h6z := (periodic_zmod_fib_iff.mp (h5 ▸ periodic_zmod_fib_pisanoFib 5)).2
    exact absurd h6z (by decide)
  have hne10 : pisanoFib 5 ≠ 10 := fun h10 ↦ by
    have h11z := (periodic_zmod_fib_iff.mp (h10 ▸ periodic_zmod_fib_pisanoFib 5)).2
    exact absurd h11z (by decide)
  rcases hdvd with ⟨m, hm⟩
  have hm_le : m ≤ 6 := by nlinarith
  interval_cases m <;> omega

private lemma lucas_three_eq : lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucas_add_two, lucas_one, lucas_two]

private lemma lucas_four_eq : lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucas_add_two, lucas_two, lucas_three_eq]

private lemma lucas_five_eq : lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, lucas_add_two, lucas_three_eq, lucas_four_eq]

/-- Concrete evaluation `pisanoLucas 2 = 3`. -/
theorem pisanoLucas_two : pisanoLucas 2 = 3 := by
  have h3 : Function.Periodic (fun n ↦ (lucas n : ZMod 2)) 3 := by
    rw [periodic_zmod_lucas_iff, lucas_three_eq, show (3 + 1 : ℕ) = 4 from rfl, lucas_four_eq]
    decide
  have hdvd : pisanoLucas 2 ∣ 3 := pisanoLucas_dvd_iff_periodic.mpr h3
  have hge : 3 ≤ pisanoLucas 2 := three_le_pisanoLucas (by decide)
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge

/-- Concrete evaluation `pisanoLucas 5 = 4`. -/
theorem pisanoLucas_five : pisanoLucas 5 = 4 := by
  have h4 : Function.Periodic (fun n ↦ (lucas n : ZMod 5)) 4 := by
    rw [periodic_zmod_lucas_iff, lucas_four_eq, show (4 + 1 : ℕ) = 5 from rfl, lucas_five_eq]
    decide
  have hdvd : pisanoLucas 5 ∣ 4 := pisanoLucas_dvd_iff_periodic.mpr h4
  have hge : 3 ≤ pisanoLucas 5 := three_le_pisanoLucas (by decide)
  rcases hdvd with ⟨m, hm⟩
  have hm_le : m ≤ 1 := by nlinarith
  interval_cases m <;> omega

/-! ### Wall's Fibonacci--Lucas period laws -/

private lemma zmod_lucas_eq_two_mul_fib_succ_sub_fib (d n : ℕ) :
    (lucas n : ZMod d) = 2 * (fib (n + 1) : ZMod d) - (fib n : ZMod d) := by
  have h := congrArg (Nat.cast (R := ZMod d)) (two_mul_fib_succ n)
  push_cast at h
  exact eq_sub_of_add_eq' h.symm

private lemma five_mul_fib_add_lucas (n : ℕ) : 5 * fib n + lucas n = 2 * lucas (n + 1) := by
  have h1 := two_mul_fib_succ n
  have h2 := two_mul_fib_succ (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at h2
  have hrec : fib (n + 2) = fib n + fib (n + 1) := fib_add_two
  omega

/-- Wall's first law: `pisanoLucas d` divides `pisanoFib d` unconditionally for every `d : ℕ`. -/
theorem pisanoLucas_dvd_pisanoFib (d : ℕ) : pisanoLucas d ∣ pisanoFib d := by
  rw [pisanoLucas_dvd_iff_periodic]
  intro n
  dsimp only
  have hper := periodic_zmod_fib_pisanoFib d
  have h0 : (fib (n + pisanoFib d) : ZMod d) = (fib n : ZMod d) := hper n
  have h1 : (fib (n + 1 + pisanoFib d) : ZMod d) = (fib (n + 1) : ZMod d) := hper (n + 1)
  rw [zmod_lucas_eq_two_mul_fib_succ_sub_fib, zmod_lucas_eq_two_mul_fib_succ_sub_fib,
    h0, show n + pisanoFib d + 1 = n + 1 + pisanoFib d by omega, h1]

/-- Wall's equality law: whenever `5` does not divide `d`, `pisanoFib d = pisanoLucas d`. -/
theorem pisanoFib_eq_pisanoLucas {d : ℕ} (hd : ¬ 5 ∣ d) : pisanoFib d = pisanoLucas d := by
  apply Nat.dvd_antisymm _ (pisanoLucas_dvd_pisanoFib d)
  rw [pisanoFib_dvd_iff_periodic]
  intro n
  have hcop : Nat.Coprime 5 d := Nat.prime_five.coprime_iff_not_dvd.mpr hd
  have hunit : IsUnit (5 : ZMod d) := (ZMod.isUnit_iff_coprime 5 d).mpr hcop
  apply hunit.mul_left_cancel
  have hper := periodic_zmod_lucas_pisanoLucas d
  have h1 := congrArg (Nat.cast (R := ZMod d)) (five_mul_fib_add_lucas (n + pisanoLucas d))
  have h2 := congrArg (Nat.cast (R := ZMod d)) (five_mul_fib_add_lucas n)
  push_cast at h1 h2
  have hstep1 : (lucas (n + pisanoLucas d + 1) : ZMod d) = (lucas (n + 1) : ZMod d) := by
    rw [show n + pisanoLucas d + 1 = n + 1 + pisanoLucas d by omega]
    exact hper (n + 1)
  have hstep0 : (lucas (n + pisanoLucas d) : ZMod d) = (lucas n : ZMod d) := hper n
  linear_combination h1 - h2 - hstep0 + 2 * hstep1

/-- Sharpness of Wall's equality law: at `d = 5`, `pisanoFib 5 ≠ pisanoLucas 5` (`20 ≠ 4`). -/
theorem pisanoFib_five_ne_pisanoLucas_five : pisanoFib 5 ≠ pisanoLucas 5 := by
  rw [pisanoFib_five, pisanoLucas_five]
  decide

/-- Negative-offset Lucas congruence in `ZMod d`: for `0 < d` and `1 ≤ k`,
`lucas (k * pisanoLucas d - 1) ≡ -1` in `ZMod d`. -/
theorem lucas_mul_pisanoLucas_sub_one_zmod {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    (lucas (k * pisanoLucas d - 1) : ZMod d) = -1 := by
  have hpos : 1 ≤ k * pisanoLucas d := Nat.mul_pos hk (pisanoLucas_pos hd)
  have hper : Function.Periodic (fun n ↦ (lucas n : ZMod d)) (k * pisanoLucas d) :=
    (periodic_zmod_lucas_pisanoLucas d).nat_mul k
  obtain ⟨h0, h1⟩ := periodic_zmod_lucas_iff.mp hper
  have hrec := congrArg (Nat.cast (R := ZMod d)) (lucas_add_two (k * pisanoLucas d - 1))
  push_cast at hrec
  rw [show k * pisanoLucas d - 1 + 2 = k * pisanoLucas d + 1 by omega,
    show k * pisanoLucas d - 1 + 1 = k * pisanoLucas d by omega, h0, h1] at hrec
  linear_combination -hrec

/-- Negative-offset Lucas congruence in `Int.ModEq`: for `0 < d` and `1 ≤ k`,
`(lucas (k * pisanoLucas d - 1) : ℤ) ≡ -1 [ZMOD d]`. -/
theorem lucas_mul_pisanoLucas_sub_one_modEq {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    (lucas (k * pisanoLucas d - 1) : ℤ) ≡ -1 [ZMOD d] := by
  have hz := lucas_mul_pisanoLucas_sub_one_zmod hd hk
  exact (ZMod.intCast_eq_intCast_iff _ _ d).mp (by simpa using hz)

/-! ### Wall's prime divisibility theorem -/

/-- For every prime `p` with `p % 5 = 1 ∨ p % 5 = 4`, `pisanoFib p ∣ p - 1`. -/
theorem pisanoFib_dvd_prime_sub_one_of_mod_five {p : ℕ} (hp : p.Prime)
    (hmod : p % 5 = 1 ∨ p % 5 = 4) : pisanoFib p ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hfact : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p 5 = 1 := (TauCeti.legendreSym_five_eq_one_iff hp2).mpr hmod
  have h5_ne : ((5 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hp2' : 2 ≤ p := hp.two_le
    rcases (Nat.dvd_prime Nat.prime_five).mp h0 with rfl | rfl <;> omega
  have hsq : IsSquare ((5 : ℕ) : ZMod p) := by
    have h5z : ((5 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast h5_ne
    exact_mod_cast (legendreSym.eq_one_iff p h5z).mp hleg
  obtain ⟨s, hs⟩ := hsq
  have hs_sq : s ^ 2 = 5 := by
    rw [sq, ← hs]
    norm_cast
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero] at hs_sq
    exact h5_ne (by exact_mod_cast hs_sq.symm)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.ne_one)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have hadd : α + β = 1 := by
    dsimp [α, β]
    field_simp [h2_ne]
    ring
  have hmul : α * β = -1 := by
    dsimp [α, β]
    field_simp [h2_ne]
    linear_combination -hs_sq
  have hsub : α - β = s := by
    dsimp [α, β]
    field_simp [h2_ne]
    ring
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    rw [hα0, zero_mul] at hmul
    exact zero_ne_one (neg_eq_zero.mp hmul.symm).symm
  have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
    rw [hβ0, mul_zero] at hmul
    exact zero_ne_one (neg_eq_zero.mp hmul.symm).symm
  have hα_flt : α ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hα_ne
  have hβ_flt : β ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hβ_ne
  have hbinet : ∀ n, s * (fib n : ZMod p) = α ^ n - β ^ n := by
    intro n
    have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n
    rwa [hsub, hadd, hmul, LinearRecurrence.lucasU_one_neg_one_eq_fib] at h
  rw [pisanoFib_dvd_iff_periodic]
  intro n
  apply mul_left_cancel₀ hs_ne
  rw [hbinet, hbinet, pow_add, pow_add, hα_flt, hβ_flt, mul_one, mul_one]

/-- **Wall's prime divisibility theorem (Fibonacci):** for every prime `p ≡ -1 [MOD 10]`
(i.e. `p ≡ 9 [MOD 10]`), `pisanoFib p ∣ p - 1`. -/
theorem pisanoFib_dvd_prime_sub_one {p : ℕ} (hp : p.Prime) (hmod : p ≡ 9 [MOD 10]) :
    pisanoFib p ∣ p - 1 := by
  have hmod' : p % 10 = 9 := by simpa [Nat.ModEq] using hmod
  exact pisanoFib_dvd_prime_sub_one_of_mod_five hp (Or.inr (by omega))

/-- **Wall's prime divisibility theorem (Lucas):** for every prime `p ≡ -1 [MOD 10]`
(i.e. `p ≡ 9 [MOD 10]`), `pisanoLucas p ∣ p - 1`. -/
theorem pisanoLucas_dvd_prime_sub_one {p : ℕ} (hp : p.Prime) (hmod : p ≡ 9 [MOD 10]) :
    pisanoLucas p ∣ p - 1 :=
  (pisanoLucas_dvd_pisanoFib p).trans (pisanoFib_dvd_prime_sub_one hp hmod)

/-! ### Ehrlich's Pisano period formulas at Fibonacci moduli -/

private lemma zmod_fib_succ_sq {m : ℕ} (hm : 1 ≤ m) :
    (fib (m + 1) : ZMod (fib m)) ^ 2 = (-1 : ZMod (fib m)) ^ m := by
  have hcass := fib_add_one_mul_fib_sub_one_sub_sq hm
  have hrec : (fib (m + 1) : ℤ) = fib (m - 1) + fib m := by
    have hr := fib_add_two (n := m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hr
    exact_mod_cast hr
  have hcast := congrArg (Int.cast (R := ZMod (fib m))) hcass
  push_cast at hcast
  have hm0 : (fib m : ZMod (fib m)) = 0 := by simp
  have hprev : (fib (m - 1) : ZMod (fib m)) = (fib (m + 1) : ZMod (fib m)) := by
    have hr := congrArg (Int.cast (R := ZMod (fib m))) hrec
    push_cast at hr
    rw [hm0, add_zero] at hr
    exact hr.symm
  rw [hprev, hm0, zero_pow two_ne_zero, sub_zero, ← sq] at hcast
  exact hcast

private lemma zmod_fib_mul_add_one (m k : ℕ) :
    (fib (k * m + 1) : ZMod (fib m)) = (fib (m + 1) : ZMod (fib m)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : (k + 1) * m + 1 = k * m + m + 1 := by ring
    rw [hidx, fib_add (k * m) m]
    push_cast
    have hm0 : (fib m : ZMod (fib m)) = 0 := by simp
    rw [hm0, mul_zero, zero_add, ih, pow_succ]

private lemma zmod_fib_mul_eq_zero (m k : ℕ) : (fib (k * m) : ZMod (fib m)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (fib_dvd m (k * m) (dvd_mul_left m k))

private lemma fib_dvd_fib_iff_dvd {m p : ℕ} (hm : 3 ≤ m) : fib m ∣ fib p ↔ m ∣ p := by
  constructor
  · intro hdvd
    have hgcd : fib (Nat.gcd m p) = fib m := by
      rw [fib_gcd, Nat.gcd_eq_left hdvd]
    have hle : Nat.gcd m p ≤ m := Nat.gcd_le_left p (by omega)
    have hge : m ≤ Nat.gcd m p := by
      by_contra hlt
      have hlt_sub : Nat.gcd m p ≤ m - 1 := by omega
      have hmono : fib (Nat.gcd m p) ≤ fib (m - 1) := fib_mono hlt_sub
      have hstrict : fib (m - 1) < fib m := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using fib_lt_fib_succ (by omega : 2 ≤ m - 1)
      omega
    have heq : Nat.gcd m p = m := le_antisymm hle hge
    rw [← heq]
    exact Nat.gcd_dvd_right m p
  · exact fib_dvd m p

/-- Unconditional periodicity of `4 * j` for `n ↦ (fib n : ZMod (fib (2 * j)))`. -/
theorem four_mul_periodic_zmod_fib_two_mul (j : ℕ) :
    Function.Periodic (fun n ↦ (fib n : ZMod (fib (2 * j)))) (4 * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [periodic_zmod_fib_iff, show 4 * j = 2 * (2 * j) by ring]
    refine ⟨zmod_fib_mul_eq_zero (2 * j) 2, ?_⟩
    rw [zmod_fib_mul_add_one (2 * j) 2, zmod_fib_succ_sq (by omega),
      (even_two_mul j).neg_one_pow]

/-- Unconditional periodicity of `8 * j + 4` for `n ↦ (fib n : ZMod (fib (2 * j + 1)))`. -/
theorem eight_mul_add_four_periodic_zmod_fib_two_mul_add_one (j : ℕ) :
    Function.Periodic (fun n ↦ (fib n : ZMod (fib (2 * j + 1)))) (8 * j + 4) := by
  rw [periodic_zmod_fib_iff, show 8 * j + 4 = 4 * (2 * j + 1) by ring]
  refine ⟨zmod_fib_mul_eq_zero (2 * j + 1) 4, ?_⟩
  rw [zmod_fib_mul_add_one (2 * j + 1) 4, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    zmod_fib_succ_sq (by omega), ((even_two_mul j).add_one).neg_one_pow]
  norm_num

/-- **Ehrlich's even-index formula:** for every `j ≥ 2`, `pisanoFib (fib (2 * j)) = 4 * j`. -/
theorem pisanoFib_fib_two_mul {j : ℕ} (hj : 2 ≤ j) : pisanoFib (fib (2 * j)) = 4 * j := by
  set m := 2 * j
  have hm3 : 3 ≤ m := by omega
  have hdvd_4j : pisanoFib (fib m) ∣ 2 * m := by
    rw [show 2 * m = 4 * j by ring]
    exact pisanoFib_dvd_iff_periodic.mpr (four_mul_periodic_zmod_fib_two_mul j)
  have hper := periodic_zmod_fib_pisanoFib (fib m)
  have hfib_dvd : fib m ∣ fib (pisanoFib (fib m)) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (periodic_zmod_fib_iff.mp hper).1
  have hm_dvd : m ∣ pisanoFib (fib m) := (fib_dvd_fib_iff_dvd hm3).mp hfib_dvd
  obtain ⟨k, hk⟩ := hm_dvd
  have hfib_pos : 0 < fib m := fib_pos.mpr (by omega)
  have hk_pos : 0 < k := by
    have hp := pisanoFib_pos hfib_pos
    rw [hk] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hk_dvd : k ∣ 2 := by
    rw [hk, mul_comm m k] at hdvd_4j
    exact Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < m) hdvd_4j
  rcases (Nat.dvd_prime Nat.prime_two).mp hk_dvd with rfl | rfl
  · exfalso
    have hper_m : Function.Periodic (fun n ↦ (fib n : ZMod (fib m))) m := by
      rw [hk, mul_one] at hper
      exact hper
    have h1 := (periodic_zmod_fib_iff.mp hper_m).2
    have hrec : fib (m + 1) = fib (m - 1) + fib m := by
      have h := fib_add_two (n := m - 1)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h
      exact h
    have hsub : fib m ∣ fib (m - 1) - 1 := by
      have h1' : ((fib (m + 1) - 1 : ℕ) : ZMod (fib m)) = 0 := by
        have hpos1 : 1 ≤ fib (m + 1) := fib_pos.mpr (by omega)
        rw [Nat.cast_sub hpos1, h1, Nat.cast_one, sub_self]
      have hdvd' := (ZMod.natCast_eq_zero_iff _ _).mp h1'
      have hpos_prev : 1 ≤ fib (m - 1) := fib_pos.mpr (by omega)
      have heq : fib (m + 1) - 1 = fib (m - 1) - 1 + fib m := by omega
      rwa [heq, Nat.dvd_add_self_right] at hdvd'
    have hprev_gt : 1 < fib (m - 1) := by
      calc
        1 < fib 3 := by decide
        _ ≤ fib (m - 1) := fib_mono (by omega)
    have hprev_lt : fib (m - 1) < fib m := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using fib_lt_fib_succ (by omega : 2 ≤ m - 1)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub
  · rw [hk]
    ring

/-- **Ehrlich's odd-index formula:** for every `j ≥ 2`, `pisanoFib (fib (2 * j + 1)) = 8 * j + 4`.
-/
theorem pisanoFib_fib_two_mul_add_one {j : ℕ} (hj : 2 ≤ j) :
    pisanoFib (fib (2 * j + 1)) = 8 * j + 4 := by
  set m := 2 * j + 1
  have hm5 : 5 ≤ m := by omega
  have hdvd_4m : pisanoFib (fib m) ∣ 4 * m := by
    rw [show 4 * m = 8 * j + 4 by ring]
    exact pisanoFib_dvd_iff_periodic.mpr (eight_mul_add_four_periodic_zmod_fib_two_mul_add_one j)
  have hper := periodic_zmod_fib_pisanoFib (fib m)
  have hfib_dvd : fib m ∣ fib (pisanoFib (fib m)) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (periodic_zmod_fib_iff.mp hper).1
  have hm_dvd : m ∣ pisanoFib (fib m) := (fib_dvd_fib_iff_dvd (by omega)).mp hfib_dvd
  obtain ⟨k, hk⟩ := hm_dvd
  have hfib_pos : 0 < fib m := fib_pos.mpr (by omega)
  have hk_pos : 0 < k := by
    have hp := pisanoFib_pos hfib_pos
    rw [hk] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hk_dvd : k ∣ 4 := by
    rw [hk, mul_comm m k] at hdvd_4m
    exact Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < m) hdvd_4m
  have hk_le : k ≤ 4 := Nat.le_of_dvd (by decide) hk_dvd
  have hk4 : k = 4 := by
    have hnot2m : ¬ Function.Periodic (fun n ↦ (fib n : ZMod (fib m))) (2 * m) := by
      intro hper2
      have h1 := (periodic_zmod_fib_iff.mp hper2).2
      rw [zmod_fib_mul_add_one m 2, zmod_fib_succ_sq (by omega),
        ((even_two_mul j).add_one).neg_one_pow] at h1
      have h20 : ((2 : ℕ) : ZMod (fib m)) = 0 := by
        push_cast
        linear_combination -h1
      have hdvd2 := (ZMod.natCast_eq_zero_iff 2 (fib m)).mp h20
      have hle2 : fib m ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hge5 : 5 ≤ fib m := by
        calc
          5 = fib 5 := by decide
          _ ≤ fib m := fib_mono hm5
      omega
    interval_cases k
    · exact absurd ((pisanoFib_dvd_iff_periodic).mp ⟨2, by rw [hk]; ring⟩) hnot2m
    · exact absurd ((pisanoFib_dvd_iff_periodic).mp ⟨1, by rw [hk]; ring⟩) hnot2m
    · simp at hk_dvd
    · rfl
  rw [hk, hk4]
  ring

/-- Sharpness counterexample for Ehrlich's even-index formula at `j = 1`:
`pisanoFib (fib 2) = 1 ≠ 4`. -/
theorem pisanoFib_fib_two_ne_four : pisanoFib (fib 2) ≠ 4 := by
  rw [fib_two, pisanoFib_one]
  decide

/-- Sharpness counterexample for Ehrlich's odd-index formula at `j = 1`:
`pisanoFib (fib 3) = 3 ≠ 12`. -/
theorem pisanoFib_fib_three_ne_twelve : pisanoFib (fib 3) ≠ 12 := by
  rw [show fib 3 = 2 by decide, pisanoFib_two]
  decide

end Nat
