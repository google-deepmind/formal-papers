module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction
public import PaperLib.RingTheory.PowerSeries.StieltjesFraction

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Hankel Determinants, Super δ-Fractions, and Han's Determinant Formula

This module develops shifted Hankel determinants of univariate formal power series over arbitrary
commutative rings `R`, formal C-fractions, S-fractions, generalized J-fractions, Guoniu Han's
super `δ`-fractions and H-fractions in `R⟦X⟧`, and Han's characteristic-free Hankel determinant
formula, together with Catalan, Motzkin, and degree-sharpness applications.

## Main declarations

* `PowerSeries.cfLimit_eq_add_mul_inv_of_succ`, `PowerSeries.map_cfLimit_of_succ`,
  `PowerSeries.eq_cfLimit_of_shift_succ`, `PowerSeries.eq_cfLimit_of_periodic_tail`,
  `PowerSeries.eq_cfLimit_of_periodic_shift`, `PowerSeries.eq_cfLimit_of_periodic_shift_succ`:
  head-unrestricted shift equation, functoriality, and periodic uniqueness for `cfLimit`.
* `PowerSeries.cFraction`, `PowerSeries.genSFraction`, `PowerSeries.genJFraction`,
  `PowerSeries.IsAdmissibleJFraction`, `PowerSeries.superDeltaFraction`,
  `PowerSeries.IsSuperDeltaAdmissible`, `PowerSeries.hFraction`,
  `PowerSeries.IsHFractionAdmissible`, `PowerSeries.cFraction_step`,
  `PowerSeries.superDeltaFraction_step`, `PowerSeries.hFraction_step`,
  `PowerSeries.eq_hFraction_of_periodic_succ`, `PowerSeries.eq_hFraction_of_periodic`.
* `PowerSeries.hankelMatrix`, `PowerSeries.hankelDet`,
  `PowerSeries.hankelDet_add_two_mul_hankelDet`,
  `PowerSeries.hankelDet_sub_coeff_mul_minor_eq_of_coeff_eq_lt`,
  `PowerSeries.eq_of_forall_isUnit_hankelDet_minor`.
* `PowerSeries.hankelDet_X_pow_mul_inv_sub_eq_zero`, `PowerSeries.hankelDet_X_pow_mul_inv_sub`,
  `PowerSeries.hFractionIndex`, `PowerSeries.hFractionSignExp`,
  `PowerSeries.hankelDet_hFraction_index`, `PowerSeries.hankelDet_hFraction_eq_zero_of_not_mem`.
* `PowerSeries.hankelDet_catalanSeries_zero`, `PowerSeries.hankelDet_catalanSeries_one`,
  `PowerSeries.hankelDet_catalanSeries_two`, `PowerSeries.motzkinSeries_eq_hFraction`,
  `PowerSeries.hankelDet_motzkinSeries_zero`, `PowerSeries.hankelDet_motzkinSeries_add_three_one`,
  `PowerSeries.hankelDet_one_add_X_sq_inv_two_int`.

## References

* Valentin Ovsienko, Emmanuel Pedon, *Continued fractions for $q$-deformed real numbers,
  $\{-1,0,1\}$-Hankel determinants, and Somos-Gale-Robinson sequences*, arXiv:2312.17009 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

namespace PowerSeries

/-! ### 1. Head-unrestricted shift equations and periodic continued-fraction uniqueness -/

section ContinuedFractionHeadAndPeriodic

variable {R : Type*} [CommRing R]

/-- **Head-unrestricted shift equation** for `PowerSeries.cfLimit`: if `a (k + 1)` has unit
constant coefficient and `constantCoeff (b (k + 1)) = 0` for all `k : ℕ` (with `a 0, b 0 : R⟦X⟧`
arbitrary), then `cfLimit a b = a 0 + b 0 * Ring.inverse (cfLimit (a ∘ succ) (b ∘ succ))`. -/
theorem cfLimit_eq_add_mul_inv_of_succ {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0) :
    cfLimit a b = a 0 + b 0 * Ring.inverse (cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))) := by
  have hb'1 : ∀ k, ∀ i < 1, coeff i (b (k + 1)) = 0 := fun k i hi ↦ by
    rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff_apply, hb k]
  ext n; rw [coeff_cfLimit, cfConv_succ]
  set D : R⟦X⟧ := cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
  set Cn : R⟦X⟧ := cfConv (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n
  have huD : IsUnit D := isUnit_cfLimit (ha 0) (hb 0)
  have huC : IsUnit Cn := isUnit_cfConv (ha 0) (hb 0) n
  have hdiff : ((n + 1 : ℕ) : ℕ∞) ≤ (D - Cn).order := by
    simpa only [one_mul] using le_order_cfLimit_sub_cfConv ha hb'1 n
  have halg : (a 0 + b 0 * Ring.inverse Cn) - (a 0 + b 0 * Ring.inverse D) =
      (D - Cn) * b 0 * Ring.inverse Cn * Ring.inverse D := by
    calc (a 0 + b 0 * Ring.inverse Cn) - (a 0 + b 0 * Ring.inverse D)
        = b 0 * (D * Ring.inverse D) * Ring.inverse Cn -
            b 0 * (Cn * Ring.inverse Cn) * Ring.inverse D := by
          rw [Ring.mul_inverse_cancel D huD, Ring.mul_inverse_cancel Cn huC]; ring
      _ = (D - Cn) * b 0 * Ring.inverse Cn * Ring.inverse D := by ring
  have hord : ((n + 1 : ℕ) : ℕ∞) ≤
      ((a 0 + b 0 * Ring.inverse Cn) - (a 0 + b 0 * Ring.inverse D)).order :=
    halg ▸ hdiff.trans ((le_self_add.trans (le_order_mul _ _)).trans
      ((le_self_add.trans (le_order_mul _ _)).trans (le_self_add.trans (le_order_mul _ _))))
  exact sub_eq_zero.mp (by simpa using nat_le_order_iff.mp hord n (Nat.lt_succ_self n))

/-- Functoriality of `PowerSeries.cfLimit` under `PowerSeries.map f` with unrestricted `(a 0, b 0)`.
-/
theorem map_cfLimit_of_succ {S : Type*} [CommRing S] (f : R →+* S) {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0) :
    PowerSeries.map f (cfLimit a b) =
      cfLimit (fun k ↦ PowerSeries.map f (a k)) (fun k ↦ PowerSeries.map f (b k)) := by
  have haS : ∀ k, IsUnit (constantCoeff ((fun j ↦ PowerSeries.map f (a j)) (k + 1))) := fun k ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (ha k).map f
  have hbS : ∀ k, constantCoeff ((fun j ↦ PowerSeries.map f (b j)) (k + 1)) = 0 := fun k ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hb k, map_zero]
  have hu : IsUnit (cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))) :=
    isUnit_cfLimit (ha 0) (hb 0)
  rw [cfLimit_eq_add_mul_inv_of_succ ha hb,
    cfLimit_eq_add_mul_inv_of_succ (a := fun j ↦ PowerSeries.map f (a j))
      (b := fun j ↦ PowerSeries.map f (b j)) haS hbS,
    map_add, map_mul, hu.map_ringInverse (PowerSeries.map f), map_cfLimit f ha hb]

/-- **Head-unrestricted tail-sequence uniqueness**: if `g k = a k + b k * Ring.inverse (g (k + 1))`
for all `k : ℕ`, where `a (k + 1)` has unit constant term and `constantCoeff (b (k + 1)) = 0`,
then `g 0 = cfLimit a b`. -/
theorem eq_cfLimit_of_shift_succ {a b g : ℕ → R⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) : g 0 = cfLimit a b := by
  rw [hg 0, eq_cfLimit_of_shift ha hb (g := fun k ↦ g (k + 1)) (fun k ↦ hg (k + 1)),
    ← cfLimit_eq_add_mul_inv_of_succ ha hb]

private lemma shift_mul_period {α : Type*} {s : ℕ → α} {p : ℕ} (hs : ∀ k, s (k + p) = s k)
    (q k : ℕ) : s (q * p + k) = s k := by
  induction q with
  | zero => simp
  | succ q ih => rw [show (q + 1) * p + k = (q * p + k) + p by ring, hs, ih]

/-- **Periodic tail fixed-point uniqueness**: if `a` and `b` are `p`-periodic (`1 ≤ p`) with unit
constant denominators and zero-constant-term numerators, then `f = cfTail a b p f` implies
`f = cfLimit a b`. -/
theorem eq_cfLimit_of_periodic_tail {a b : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p)
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (ha_per : ∀ k, a (k + p) = a k) (hb_per : ∀ k, b (k + p) = b k)
    {f : R⟦X⟧} (hf : f = cfTail a b p f) : f = cfLimit a b := by
  have htf : IsUnit (constantCoeff f) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [hf, constantCoeff_cfTail_succ (hb 0)]; exact ha 0
  have hiter : ∀ q : ℕ, cfTail a b (q * p) f = f := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, cfTail_add, funext (shift_mul_period ha_per q),
        funext (shift_mul_period hb_per q), ← hf, ih]
  have hb1 : ∀ k, ∀ i < 1, coeff i (b k) = 0 := fun k i hi ↦ by
    rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff_apply, hb k]
  ext n
  have hn : n < 1 * ((n + 1) * p) := by have := Nat.le_mul_of_pos_right (n + 1) hp; omega
  rw [coeff_cfLimit_eq_coeff_cfTail ha hb1 htf hn, hiter (n + 1)]

/-- **Periodic finite-cycle uniqueness**: if `a, b` are `p`-periodic (`1 ≤ p`), `g p = g 0`, and
`g j = a j + b j * Ring.inverse (g (j + 1))` for `j < p`, then `g 0 = cfLimit a b`. -/
theorem eq_cfLimit_of_periodic_shift {a b g : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p)
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (ha_per : ∀ k, a (k + p) = a k) (hb_per : ∀ k, b (k + p) = b k)
    (hg_step : ∀ j < p, g j = a j + b j * Ring.inverse (g (j + 1))) (hg_per : g p = g 0) :
    g 0 = cfLimit a b := by
  have htail : ∀ j ≤ p, g 0 = cfTail a b j (g j) := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [cfTail_succ_right, ← hg_step j (Nat.lt_of_succ_le hj)]; exact ih (Nat.le_of_succ_le hj)
  exact eq_cfLimit_of_periodic_tail hp ha hb ha_per hb_per (by simpa [hg_per] using htail p le_rfl)

/-- Head-unrestricted periodic uniqueness via an inner tail fixed point. -/
theorem add_mul_inv_eq_cfLimit_of_periodic_tail {a b : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p)
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0)
    (ha_per : ∀ k, a (k + 1 + p) = a (k + 1)) (hb_per : ∀ k, b (k + 1 + p) = b (k + 1))
    {d : R⟦X⟧} (hd : d = cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) p d) :
    a 0 + b 0 * Ring.inverse d = cfLimit a b := by
  rw [eq_cfLimit_of_periodic_tail hp ha hb
      (fun k ↦ by simpa [Nat.add_right_comm k p 1] using ha_per k)
      (fun k ↦ by simpa [Nat.add_right_comm k p 1] using hb_per k) hd,
    ← cfLimit_eq_add_mul_inv_of_succ ha hb]

/-- Pure-quotient periodic uniqueness (`a 0 = 0`) via an inner tail fixed point. -/
theorem mul_inv_eq_cfLimit_of_periodic_tail {a b : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p) (ha0 : a 0 = 0)
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0)
    (ha_per : ∀ k, a (k + 1 + p) = a (k + 1)) (hb_per : ∀ k, b (k + 1 + p) = b (k + 1))
    {d : R⟦X⟧} (hd : d = cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) p d) :
    b 0 * Ring.inverse d = cfLimit a b := by
  simpa [ha0] using add_mul_inv_eq_cfLimit_of_periodic_tail hp ha hb ha_per hb_per hd

/-- **Head-unrestricted periodic finite-cycle uniqueness**: if `(a ∘ succ, b ∘ succ)` is
`p`-periodic (`1 ≤ p`), `g (p + 1) = g 1`, and `g j = a j + b j * Ring.inverse (g (j + 1))` for all
`j ≤ p`, then `g 0 = cfLimit a b`. -/
theorem eq_cfLimit_of_periodic_shift_succ {a b g : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p)
    (ha : ∀ k, IsUnit (constantCoeff (a (k + 1)))) (hb : ∀ k, constantCoeff (b (k + 1)) = 0)
    (ha_per : ∀ k, a (k + 1 + p) = a (k + 1)) (hb_per : ∀ k, b (k + 1 + p) = b (k + 1))
    (hg_step : ∀ j ≤ p, g j = a j + b j * Ring.inverse (g (j + 1))) (hg_per : g (p + 1) = g 1) :
    g 0 = cfLimit a b := by
  have hg1 : g 1 = cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) :=
    eq_cfLimit_of_periodic_shift (g := fun k ↦ g (k + 1)) hp ha hb
      (fun k ↦ by simpa [Nat.add_right_comm k p 1] using ha_per k)
      (fun k ↦ by simpa [Nat.add_right_comm k p 1] using hb_per k)
      (fun j hj ↦ by simpa [Nat.add_assoc] using hg_step (j + 1) (Nat.succ_le_of_lt hj))
      (by simpa [Nat.add_comm p 1] using hg_per)
  rw [hg_step 0 (Nat.zero_le p), hg1, ← cfLimit_eq_add_mul_inv_of_succ ha hb]

end ContinuedFractionHeadAndPeriodic

/-! ### 2. Formal C-fractions, S-fractions, J-fractions, super δ-fractions, and H-fractions -/

section ContinuedFractionFamilies

variable {R : Type*} [CommRing R]

private lemma constantCoeff_X_pow_of_pos {n : ℕ} (hn : 1 ≤ n) :
    constantCoeff ((X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow (by omega)]

/-- Formal **generalized J-fraction**
`b_0 / (1 + X A_0(X) - b_1 X^{p_0} / (1 + X A_1(X) - ...))` in `R⟦X⟧`. -/
noncomputable def genJFraction (b : ℕ → R) (p : ℕ → ℕ) (A : ℕ → R[X]) : R⟦X⟧ :=
  cfLimit (fun i ↦ if i = 0 then 0 else 1 + X * (A (i - 1) : R⟦X⟧))
    (fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1))

/-- Definitional expansion of `PowerSeries.genJFraction`. -/
theorem genJFraction_def (b : ℕ → R) (p : ℕ → ℕ) (A : ℕ → R[X]) :
    genJFraction b p A = cfLimit (fun i ↦ if i = 0 then 0 else 1 + X * (A (i - 1) : R⟦X⟧))
      (fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1)) := by rfl

/-- Leighton--Scott formal **C-fraction**
`b_0 / (1 - b_1 X^{p_0} / (1 - b_2 X^{p_1} / ...))` in `R⟦X⟧`,
factored through `genJFraction`. -/
noncomputable def cFraction (b : ℕ → R) (p : ℕ → ℕ) : R⟦X⟧ :=
  genJFraction b p (fun _ ↦ 0)

/-- Definitional expansion of `PowerSeries.cFraction`. -/
theorem cFraction_def (b : ℕ → R) (p : ℕ → ℕ) :
    cFraction b p = cfLimit (fun i ↦ if i = 0 then 0 else 1)
      (fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1)) := by
  simp [cFraction, genJFraction_def]

/-- Arbitrary-head formal **S-fraction** `b_0 / (1 - b_1 X / (1 - b_2 X / ...))` in `R⟦X⟧`,
factored through `PowerSeries.stieltjesFraction`. -/
noncomputable def genSFraction (b : ℕ → R) : R⟦X⟧ := stieltjesFraction b

/-- At `A ≡ 0`, `PowerSeries.genJFraction` specializes directly to `PowerSeries.cFraction`. -/
@[simp, grind =]
theorem genJFraction_zero (b : ℕ → R) (p : ℕ → ℕ) :
    genJFraction b p (fun _ ↦ 0) = cFraction b p := by rfl

/-- Outer quotient form of `PowerSeries.genJFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem genJFraction_eq_mul_inv {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) (A : ℕ → R[X]) :
    genJFraction b p A = C (b 0) * Ring.inverse
      (cfLimit (fun i ↦ 1 + X * (A i : R⟦X⟧)) (fun i ↦ -C (b (i + 1)) * X ^ p i)) := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (A (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1)
  have ha : ∀ k, IsUnit (constantCoeff (a (k + 1))) := fun _ ↦ by simp [a]
  have hb : ∀ k, constantCoeff (β (k + 1)) = 0 := fun k ↦ by
    simp [β, constantCoeff_X_pow_of_pos (hp k)]
  simpa [genJFraction_def, a, β] using cfLimit_eq_add_mul_inv_of_succ (a := a) (b := β) ha hb

/-- Outer quotient form of `PowerSeries.cFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem cFraction_eq_mul_inv {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) :
    cFraction b p =
      C (b 0) * Ring.inverse (cfLimit (fun _ ↦ 1) (fun i ↦ -C (b (i + 1)) * X ^ p i)) := by
  simpa using genJFraction_eq_mul_inv (b := b) hp (fun _ : ℕ ↦ (0 : R[X]))

/-- Definitional expansion of `PowerSeries.genSFraction`. -/
theorem genSFraction_def (b : ℕ → R) : genSFraction b = cFraction b (fun _ ↦ 1) := by
  rw [genSFraction, stieltjesFraction_def, stieltjesUnit_def, cFraction_eq_mul_inv (fun _ ↦ le_rfl)]
  congr 2
  funext i
  simp

/-- **Step equation** for `PowerSeries.genJFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem genJFraction_step {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) (A : ℕ → R[X]) :
    genJFraction b p A = C (b 0) * Ring.inverse (1 + X * (A 0 : R⟦X⟧) -
      X ^ p 0 *
        genJFraction (fun i ↦ b (i + 1)) (fun i ↦ p (i + 1)) (fun i ↦ A (i + 1))) := by
  have ha' : ∀ k : ℕ, IsUnit (constantCoeff (1 + X * (A k : R⟦X⟧))) := fun _ ↦ by simp
  have hb' : ∀ k : ℕ, constantCoeff (-C (b (k + 1)) * (X : R⟦X⟧) ^ p k) = 0 := fun k ↦ by
    simp [constantCoeff_X_pow_of_pos (hp k)]
  rw [genJFraction_eq_mul_inv hp A, cfLimit_eq_add_mul_inv ha' hb',
    genJFraction_eq_mul_inv (b := fun i ↦ b (i + 1)) (p := fun i ↦ p (i + 1))
      (fun i ↦ hp (i + 1))]
  congr 2; ring

/-- **Step equation** for `PowerSeries.cFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem cFraction_step {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) :
    cFraction b p =
      C (b 0) * Ring.inverse (1 - X ^ p 0 * cFraction (fun i ↦ b (i + 1)) (fun i ↦ p (i + 1))) := by
  simpa using genJFraction_step (b := b) hp (fun _ : ℕ ↦ (0 : R[X]))

/-- **Step equation** for `PowerSeries.genSFraction`. -/
theorem genSFraction_step (b : ℕ → R) :
    genSFraction b = C (b 0) * Ring.inverse (1 - X * genSFraction (fun i ↦ b (i + 1))) :=
  stieltjesFraction_eq_C_mul_inv b

/-- Constant coefficient of `PowerSeries.genJFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem constantCoeff_genJFraction {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) (A : ℕ → R[X]) :
    constantCoeff (genJFraction b p A) = b 0 := by
  rw [genJFraction_step hp A, map_mul, constantCoeff_C]
  have hunit : constantCoeff (1 + X * (A 0 : R⟦X⟧) - X ^ p 0 *
      genJFraction (fun i ↦ b (i + 1)) (fun i ↦ p (i + 1)) (fun i ↦ A (i + 1))) = 1 := by
    simp [constantCoeff_X_pow_of_pos (hp 0)]
  have hu : IsUnit (1 + X * (A 0 : R⟦X⟧) - X ^ p 0 *
      genJFraction (fun i ↦ b (i + 1)) (fun i ↦ p (i + 1)) (fun i ↦ A (i + 1))) := by
    rw [isUnit_iff_constantCoeff, hunit]; exact isUnit_one
  rw [hu.map_ringInverse constantCoeff, hunit, Ring.inverse_one, mul_one]

/-- Constant coefficient of `PowerSeries.cFraction` when `1 ≤ p i` for all `i : ℕ`. -/
theorem constantCoeff_cFraction {b : ℕ → R} {p : ℕ → ℕ} (hp : ∀ i, 1 ≤ p i) :
    constantCoeff (cFraction b p) = b 0 := by
  simpa using constantCoeff_genJFraction (b := b) hp (fun _ : ℕ ↦ (0 : R[X]))

/-- Constant coefficient of `PowerSeries.genSFraction`. -/
@[simp, grind =]
theorem constantCoeff_genSFraction (b : ℕ → R) : constantCoeff (genSFraction b) = b 0 :=
  constantCoeff_stieltjesFraction b

/-- Functoriality of `PowerSeries.genJFraction` under ring homomorphisms. -/
theorem map_genJFraction {S : Type*} [CommRing S] (f : R →+* S) {b : ℕ → R} {p : ℕ → ℕ}
    (hp : ∀ i, 1 ≤ p i) (A : ℕ → R[X]) :
    PowerSeries.map f (genJFraction b p A) =
      genJFraction (fun i ↦ f (b i)) p (fun i ↦ (A i).map f) := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (A (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1)
  have ha : ∀ k, IsUnit (constantCoeff (a (k + 1))) := fun _ ↦ by simp [a]
  have hb : ∀ k, constantCoeff (β (k + 1)) = 0 := fun k ↦ by
    simp [β, constantCoeff_X_pow_of_pos (hp k)]
  have hcoe : ∀ q : R[X], PowerSeries.map f (q : R⟦X⟧) = ((q.map f : S[X]) : S⟦X⟧) := fun q ↦ by
    ext n; simp
  rw [genJFraction_def, map_cfLimit_of_succ f (a := a) (b := β) ha hb, genJFraction_def]; congr 1
  · ext (_ | i); · simp [a]
    simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add, map_one, map_mul,
      map_X, hcoe]
  · ext (_ | i) <;> simp [β]

/-- Functoriality of `PowerSeries.cFraction` under ring homomorphisms. -/
theorem map_cFraction {S : Type*} [CommRing S] (f : R →+* S) {b : ℕ → R} {p : ℕ → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    PowerSeries.map f (cFraction b p) = cFraction (fun i ↦ f (b i)) p := by
  simpa using map_genJFraction f (b := b) hp (fun _ : ℕ ↦ (0 : R[X]))

/-- Functoriality of `PowerSeries.genSFraction` under ring homomorphisms. -/
theorem map_genSFraction {S : Type*} [CommRing S] (f : R →+* S) (b : ℕ → R) :
    PowerSeries.map f (genSFraction b) = genSFraction (fun i ↦ f (b i)) :=
  map_stieltjesFraction f b

end ContinuedFractionFamilies

section AdmissibilityJ

variable {R : Type*} [Semiring R]

/-- Admissibility of a generalized J-fraction pair `(p, A)`: `1 ≤ p i` and `(A i).coeff d = 0`
whenever `p i ≤ d + 1`. -/
def IsAdmissibleJFraction (p : ℕ → ℕ) (A : ℕ → R[X]) : Prop :=
  (∀ i, 1 ≤ p i) ∧ ∀ i d, p i ≤ d + 1 → (A i).coeff d = 0

/-- Definitional unfolding of `PowerSeries.IsAdmissibleJFraction`. -/
theorem isAdmissibleJFraction_def (p : ℕ → ℕ) (A : ℕ → R[X]) :
    IsAdmissibleJFraction p A ↔ (∀ i, 1 ≤ p i) ∧ ∀ i d, p i ≤ d + 1 → (A i).coeff d = 0 := Iff.rfl

/-- Characterization of `PowerSeries.IsAdmissibleJFraction` via `Polynomial.degree` in `WithBot ℕ`.
-/
theorem isAdmissibleJFraction_iff_degree_lt (p : ℕ → ℕ) (A : ℕ → R[X]) :
    IsAdmissibleJFraction p A ↔
      (∀ i, 1 ≤ p i) ∧ ∀ i, (A i).degree < ((p i - 1 : ℕ) : WithBot ℕ) := by
  rw [isAdmissibleJFraction_def]
  refine and_congr_right fun hp ↦ forall_congr' fun i ↦ ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  have := hp i; exact forall_congr' fun d ↦ imp_congr_left (by omega)

/-- Characterization of `PowerSeries.IsAdmissibleJFraction` via `Polynomial.degree` mapped into
`WithBot ℤ`: `(A i).degree < p i - 1`. -/
theorem isAdmissibleJFraction_iff_degree_lt_int (p : ℕ → ℕ) (A : ℕ → R[X]) :
    IsAdmissibleJFraction p A ↔ (∀ i, 1 ≤ p i) ∧
      ∀ i, (A i).degree.map (Nat.cast : ℕ → ℤ) < (((p i : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  rw [isAdmissibleJFraction_iff_degree_lt]
  refine and_congr_right fun hp ↦ forall_congr' fun i ↦ ?_
  have := hp i
  rw [show (((p i : ℤ) - 1 : ℤ) : WithBot ℤ) = (((p i - 1 : ℕ) : ℤ) : WithBot ℤ) by congr 1; omega]
  cases (A i).degree <;> simp [Nat.cast_withBot, Nat.cast_lt]

/-- Zero polynomial sequences satisfy `IsAdmissibleJFraction p 0` iff `∀ i, 1 ≤ p i`. -/
theorem isAdmissibleJFraction_zero (p : ℕ → ℕ) :
    IsAdmissibleJFraction p (fun _ : ℕ ↦ (0 : R[X])) ↔ ∀ i, 1 ≤ p i := by
  simp [isAdmissibleJFraction_def]

end AdmissibilityJ

section SuperDeltaAndHFractions

variable {R : Type*} [CommRing R]

/-- Guoniu Han's formal **super `δ`-fraction** in `R⟦X⟧`:
`v_0 X^{k_0} / (1 + X U_0(X) - v_1 X^{k_0 + k_1 + δ} / (1 + X U_1(X) - ...))`. -/
noncomputable def superDeltaFraction (δ : ℕ) (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) : R⟦X⟧ :=
  cfLimit (fun i ↦ if i = 0 then 0 else 1 + X * (U (i - 1) : R⟦X⟧))
    (fun i ↦ if i = 0 then C (v 0) * X ^ k 0 else -C (v i) * X ^ (k (i - 1) + k i + δ))

/-- Definitional expansion of `PowerSeries.superDeltaFraction`. -/
theorem superDeltaFraction_def (δ : ℕ) (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    superDeltaFraction δ v k U = cfLimit (fun i ↦ if i = 0 then 0 else 1 + X * (U (i - 1) : R⟦X⟧))
      (fun i ↦ if i = 0 then C (v 0) * X ^ k 0 else -C (v i) * X ^ (k (i - 1) + k i + δ)) := by rfl

/-- At `k ≡ 0`, `PowerSeries.superDeltaFraction` specializes to `PowerSeries.genJFraction`. -/
@[simp, grind =]
theorem superDeltaFraction_const_zero (δ : ℕ) (v : ℕ → R) (U : ℕ → R[X]) :
    superDeltaFraction δ v (fun _ ↦ 0) U = genJFraction v (fun _ ↦ δ) U := by
  simp [superDeltaFraction_def, genJFraction_def]

/-- At `δ = 1`, `k ≡ 0`, and `U ≡ 0`, `PowerSeries.superDeltaFraction` specializes to
`genSFraction`. -/
theorem superDeltaFraction_one_zero_zero (v : ℕ → R) :
    superDeltaFraction 1 v (fun _ ↦ 0) (fun _ ↦ 0) = genSFraction v := by
  simp [genSFraction_def]

/-- Outer quotient form of `PowerSeries.superDeltaFraction` when `1 ≤ δ`. -/
theorem superDeltaFraction_eq_mul_inv {δ : ℕ} (hδ : 1 ≤ δ) (v : ℕ → R) (k : ℕ → ℕ)
    (U : ℕ → R[X]) :
    superDeltaFraction δ v k U = C (v 0) * X ^ k 0 * Ring.inverse
      (cfLimit (fun i ↦ 1 + X * (U i : R⟦X⟧))
        (fun i ↦ -C (v (i + 1)) * X ^ (k i + k (i + 1) + δ))) := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (U (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ :=
    fun i ↦ if i = 0 then C (v 0) * X ^ k 0 else -C (v i) * X ^ (k (i - 1) + k i + δ)
  have ha : ∀ j, IsUnit (constantCoeff (a (j + 1))) := fun _ ↦ by simp [a]
  have hb : ∀ j, constantCoeff (β (j + 1)) = 0 := fun j ↦ by
    simp [β, map_pow, constantCoeff_X, zero_pow (by omega : k j + k (j + 1) + δ ≠ 0)]
  simpa [superDeltaFraction_def, a, β] using cfLimit_eq_add_mul_inv_of_succ (a := a) (b := β) ha hb

/-- **Step equation** for `PowerSeries.superDeltaFraction` when `1 ≤ δ`. -/
theorem superDeltaFraction_step {δ : ℕ} (hδ : 1 ≤ δ) (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    superDeltaFraction δ v k U = C (v 0) * X ^ k 0 * Ring.inverse (1 + X * (U 0 : R⟦X⟧) -
      X ^ (k 0 + δ) * superDeltaFraction δ (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1))
        (fun i ↦ U (i + 1))) := by
  have ha' : ∀ j : ℕ, IsUnit (constantCoeff (1 + X * (U j : R⟦X⟧))) := fun _ ↦ by simp
  have hb' : ∀ j : ℕ, constantCoeff
      (-C (v (j + 1)) * (X : R⟦X⟧) ^ (k j + k (j + 1) + δ)) = 0 := fun j ↦ by
    simp [map_pow, constantCoeff_X, zero_pow (by omega : k j + k (j + 1) + δ ≠ 0)]
  rw [superDeltaFraction_eq_mul_inv hδ v k U, cfLimit_eq_add_mul_inv ha' hb',
    superDeltaFraction_eq_mul_inv hδ (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U (i + 1))]
  congr 2; rw [show k 0 + k 1 + δ = (k 0 + δ) + k 1 by omega, pow_add]; ring

/-- Functoriality of `PowerSeries.superDeltaFraction` under ring homomorphisms when `1 ≤ δ`. -/
theorem map_superDeltaFraction {S : Type*} [CommRing S] (f : R →+* S) {δ : ℕ} (hδ : 1 ≤ δ)
    (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    PowerSeries.map f (superDeltaFraction δ v k U) =
      superDeltaFraction δ (fun i ↦ f (v i)) k (fun i ↦ (U i).map f) := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (U (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ :=
    fun i ↦ if i = 0 then C (v 0) * X ^ k 0 else -C (v i) * X ^ (k (i - 1) + k i + δ)
  have ha : ∀ j, IsUnit (constantCoeff (a (j + 1))) := fun _ ↦ by simp [a]
  have hb : ∀ j, constantCoeff (β (j + 1)) = 0 := fun j ↦ by
    simp [β, map_pow, constantCoeff_X, zero_pow (by omega : k j + k (j + 1) + δ ≠ 0)]
  have hcoe : ∀ q : R[X], PowerSeries.map f (q : R⟦X⟧) = ((q.map f : S[X]) : S⟦X⟧) := fun q ↦ by
    ext n; simp
  rw [superDeltaFraction_def, map_cfLimit_of_succ f (a := a) (b := β) ha hb, superDeltaFraction_def]
  congr 1
  · ext (_ | i); · simp [a]
    simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add, map_one, map_mul,
      map_X, hcoe]
  · ext (_ | i) <;> simp [β]

end SuperDeltaAndHFractions

section AdmissibilitySuperDelta

variable {R : Type*} [Semiring R]

/-- Admissibility of `(δ, k, U)`: `1 ≤ δ` and `(U i).coeff d = 0` whenever `k i + δ ≤ d + 1`. -/
def IsSuperDeltaAdmissible (δ : ℕ) (k : ℕ → ℕ) (U : ℕ → R[X]) : Prop :=
  1 ≤ δ ∧ ∀ i d, k i + δ ≤ d + 1 → (U i).coeff d = 0

/-- Definitional unfolding of `PowerSeries.IsSuperDeltaAdmissible`. -/
theorem isSuperDeltaAdmissible_def (δ : ℕ) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsSuperDeltaAdmissible δ k U ↔ 1 ≤ δ ∧ ∀ i d, k i + δ ≤ d + 1 → (U i).coeff d = 0 := Iff.rfl

/-- Characterization of `PowerSeries.IsSuperDeltaAdmissible` via `Polynomial.degree` in `WithBot ℕ`.
-/
theorem isSuperDeltaAdmissible_iff_degree_lt (δ : ℕ) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsSuperDeltaAdmissible δ k U ↔
      1 ≤ δ ∧ ∀ i, (U i).degree < ((k i + δ - 1 : ℕ) : WithBot ℕ) := by
  rw [isSuperDeltaAdmissible_def]
  refine and_congr_right fun hδ ↦ forall_congr' fun i ↦ ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact forall_congr' fun d ↦ imp_congr_left (by omega)

/-- Characterization of `PowerSeries.IsSuperDeltaAdmissible` via `Polynomial.degree` mapped into
`WithBot ℤ`: `(U i).degree ≤ k i + δ - 2`. -/
theorem isSuperDeltaAdmissible_iff_degree_le_int (δ : ℕ) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsSuperDeltaAdmissible δ k U ↔ 1 ≤ δ ∧
      ∀ i, (U i).degree.map (Nat.cast : ℕ → ℤ) ≤ (((k i : ℤ) + (δ : ℤ) - 2 : ℤ) : WithBot ℤ) := by
  rw [isSuperDeltaAdmissible_iff_degree_lt]
  refine and_congr_right fun hδ ↦ forall_congr' fun i ↦ ?_
  cases (U i).degree with
  | bot => simp
  | coe m =>
    simp only [Nat.cast_withBot, WithBot.map_coe, WithBot.coe_lt_coe, WithBot.coe_le_coe]; omega

/-- At `k ≡ 0`, `IsSuperDeltaAdmissible δ 0 U` matches `IsAdmissibleJFraction (fun _ ↦ δ) U`. -/
@[simp, grind =]
theorem isSuperDeltaAdmissible_const_zero (δ : ℕ) (U : ℕ → R[X]) :
    IsSuperDeltaAdmissible δ (fun _ ↦ 0) U ↔ IsAdmissibleJFraction (fun _ ↦ δ) U := by
  simp [isSuperDeltaAdmissible_def, isAdmissibleJFraction_def]

/-- Admissibility of an H-fraction pair `(k, U)`: `(U i).coeff d = 0` for all `d ≥ k i + 1`
(equivalently `deg (U i) ≤ k i`). -/
def IsHFractionAdmissible (k : ℕ → ℕ) (U : ℕ → R[X]) : Prop :=
  ∀ i d, k i + 1 ≤ d → (U i).coeff d = 0

/-- Definitional unfolding of `PowerSeries.IsHFractionAdmissible`. -/
theorem isHFractionAdmissible_def (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsHFractionAdmissible k U ↔ ∀ i d, k i + 1 ≤ d → (U i).coeff d = 0 := Iff.rfl

/-- `IsSuperDeltaAdmissible 2 k U` coincides with `IsHFractionAdmissible k U`. -/
@[simp, grind =]
theorem isSuperDeltaAdmissible_two (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsSuperDeltaAdmissible 2 k U ↔ IsHFractionAdmissible k U := by
  rw [isSuperDeltaAdmissible_def, isHFractionAdmissible_def]
  simp only [Nat.one_le_ofNat, true_and]
  exact forall_congr' fun i ↦ forall_congr' fun d ↦ imp_congr_left (by omega)

/-- Characterization of `PowerSeries.IsHFractionAdmissible` via `Polynomial.degree` in `WithBot ℕ`.
-/
theorem isHFractionAdmissible_iff_degree_le (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsHFractionAdmissible k U ↔ ∀ i, (U i).degree ≤ (k i : WithBot ℕ) := by
  rw [isHFractionAdmissible_def]
  refine forall_congr' fun i ↦ ?_
  rw [Polynomial.degree_le_iff_coeff_zero]
  exact forall_congr' fun d ↦ imp_congr_left (by rw [Nat.cast_lt]; omega)

/-- Characterization of `PowerSeries.IsHFractionAdmissible` via `Polynomial.natDegree`. -/
theorem isHFractionAdmissible_iff_natDegree_le (k : ℕ → ℕ) (U : ℕ → R[X]) :
    IsHFractionAdmissible k U ↔ ∀ i, (U i).natDegree ≤ k i := by
  rw [isHFractionAdmissible_iff_degree_le]
  exact forall_congr' fun i ↦ Polynomial.natDegree_le_iff_degree_le.symm

/-- Shifting `(k, U)` by `1` preserves `IsHFractionAdmissible`. -/
theorem IsHFractionAdmissible.shift {k : ℕ → ℕ} {U : ℕ → R[X]} (h : IsHFractionAdmissible k U) :
    IsHFractionAdmissible (fun i ↦ k (i + 1)) (fun i ↦ U (i + 1)) :=
  fun i d hd ↦ h (i + 1) d hd

end AdmissibilitySuperDelta

section PeriodicSuperDeltaAndH

variable {R : Type*} [CommRing R]

/-- **Periodic uniqueness from index `1`** for `PowerSeries.superDeltaFraction`. -/
theorem eq_superDeltaFraction_of_periodic_succ {δ p : ℕ} (hδ : 1 ≤ δ) (hp : 1 ≤ p)
    {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]} {H : ℕ → R⟦X⟧}
    (hv_per : ∀ i, v (i + 1 + p) = v (i + 1)) (hk_per : ∀ i, k (i + p) = k i)
    (hU_per : ∀ i, U (i + p) = U i)
    (hH_step : ∀ j < p,
      H j = C (v j) * X ^ k j * Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + δ) * H (j + 1)))
    (hH_per :
      H p = C (v p) * X ^ k 0 * Ring.inverse (1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + δ) * H 1)) :
    H 0 = superDeltaFraction δ v k U := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (U (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ := fun i ↦
    if i = 0 then C (v 0) * X ^ k 0 else -C (v i) * X ^ (k (i - 1) + k i + δ)
  let g : ℕ → R⟦X⟧ := fun j ↦
    if j = 0 then H 0
    else if j ≤ p then 1 + X * (U (j - 1) : R⟦X⟧) - X ^ (k (j - 1) + δ) * H j
    else 1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + δ) * H 1
  have ha : ∀ j, IsUnit (constantCoeff (a (j + 1))) := fun _ ↦ by simp [a]
  have hβ : ∀ j, constantCoeff (β (j + 1)) = 0 := fun j ↦ by
    simp [β, map_pow, constantCoeff_X, zero_pow (by omega : k j + k (j + 1) + δ ≠ 0)]
  have ha_per : ∀ j, a (j + 1 + p) = a (j + 1) := fun j ↦ by
    simp [a, show j + 1 + p - 1 = j + p by omega, hU_per j]
  have hβ_per : ∀ j, β (j + 1 + p) = β (j + 1) := fun j ↦ by
    have hk1 : k (j + 1 + p) = k (j + 1) := by
      simpa [Nat.add_right_comm j 1 p] using hk_per (j + 1)
    simp [β, show j + 1 + p - 1 = j + p by omega, hv_per j, hk_per j, hk1]
  change g 0 = cfLimit a β
  refine eq_cfLimit_of_periodic_shift_succ hp ha hβ ha_per hβ_per (fun j hj ↦ ?_) (by simp [g])
  rcases j with _ | i
  · simp [g, a, β, hH_step 0 hp]
  · rcases lt_or_eq_of_le hj with hlt | rfl
    · have hg2 : g (i + 2) = 1 + X * (U (i + 1) : R⟦X⟧) - X ^ (k (i + 1) + δ) * H (i + 2) := by
        simp [g, show i + 2 ≤ p by omega]
      simp only [g, Nat.succ_ne_zero, hj, ↓reduceIte, Nat.add_sub_cancel, hg2, a, β]
      rw [hH_step (i + 1) hlt, show k i + k (i + 1) + δ = (k i + δ) + k (i + 1) by omega, pow_add]
      ring
    · have hg2 : g (i + 2) = 1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + δ) * H 1 := by
        simp [g, show ¬ (i + 2 ≤ i + 1) by omega]
      simp only [g, Nat.succ_ne_zero, le_rfl, ↓reduceIte, Nat.add_sub_cancel, hg2, a, β]
      rw [hH_per, show k (i + 1) = k 0 by simpa using hk_per 0,
        show k i + k 0 + δ = (k i + δ) + k 0 by omega, pow_add]; ring

/-- **Fully `p`-periodic uniqueness** for `PowerSeries.superDeltaFraction` (`H p = H 0`). -/
theorem eq_superDeltaFraction_of_periodic {δ p : ℕ} (hδ : 1 ≤ δ) (hp : 1 ≤ p)
    {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]} {H : ℕ → R⟦X⟧}
    (hv_per : ∀ i, v (i + p) = v i) (hk_per : ∀ i, k (i + p) = k i)
    (hU_per : ∀ i, U (i + p) = U i)
    (hH_step : ∀ j < p,
      H j = C (v j) * X ^ k j * Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + δ) * H (j + 1)))
    (hH_per : H p = H 0) : H 0 = superDeltaFraction δ v k U := by
  refine eq_superDeltaFraction_of_periodic_succ hδ hp (fun i ↦ hv_per (i + 1)) hk_per hU_per
    hH_step ?_
  rw [hH_per, show v p = v 0 by simpa using hv_per 0, hH_step 0 hp]

/-- Periodic uniqueness for `PowerSeries.genSFraction` from index `1`. -/
theorem eq_genSFraction_of_periodic_succ {b : ℕ → R} {S : ℕ → R⟦X⟧} {p : ℕ} (hp : 1 ≤ p)
    (hb_per : ∀ i, b (i + 1 + p) = b (i + 1))
    (hS_step : ∀ j < p, S j = C (b j) * Ring.inverse (1 - X * S (j + 1)))
    (hS_per : S p = C (b p) * Ring.inverse (1 - X * S 1)) : S 0 = genSFraction b := by
  rw [← superDeltaFraction_one_zero_zero b]
  exact eq_superDeltaFraction_of_periodic_succ le_rfl hp hb_per (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j hj ↦ by simpa using hS_step j hj) (by simpa using hS_per)

/-- Guoniu Han's formal **H-fraction** (`δ = 2` specialization of `superDeltaFraction`). -/
noncomputable def hFraction (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) : R⟦X⟧ :=
  superDeltaFraction 2 v k U

/-- Definitional expansion of `PowerSeries.hFraction`. -/
theorem hFraction_def (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    hFraction v k U = superDeltaFraction 2 v k U := by rfl

/-- **Step equation** for `PowerSeries.hFraction`. -/
theorem hFraction_step (v : ℕ → R) (k : ℕ → ℕ) (U : ℕ → R[X]) :
    hFraction v k U = C (v 0) * X ^ k 0 * Ring.inverse (1 + X * (U 0 : R⟦X⟧) -
      X ^ (k 0 + 2) * hFraction (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U (i + 1))) :=
  superDeltaFraction_step (by omega) v k U

/-- Functoriality of `PowerSeries.hFraction` under ring homomorphisms. -/
theorem map_hFraction {S : Type*} [CommRing S] (f : R →+* S) (v : ℕ → R) (k : ℕ → ℕ)
    (U : ℕ → R[X]) :
    PowerSeries.map f (hFraction v k U) = hFraction (fun i ↦ f (v i)) k (fun i ↦ (U i).map f) :=
  map_superDeltaFraction f (by omega) v k U

/-- **Periodic uniqueness from index `1`** for `PowerSeries.hFraction` (allowing `v 0` to differ
from `v p`, e.g. by a sign). -/
theorem eq_hFraction_of_periodic_succ {p : ℕ} (hp : 1 ≤ p)
    {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]} {H : ℕ → R⟦X⟧}
    (hv_per : ∀ i, v (i + 1 + p) = v (i + 1)) (hk_per : ∀ i, k (i + p) = k i)
    (hU_per : ∀ i, U (i + p) = U i)
    (hH_step : ∀ j < p,
      H j = C (v j) * X ^ k j * Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))
    (hH_per :
      H p = C (v p) * X ^ k 0 * Ring.inverse (1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + 2) * H 1)) :
    H 0 = hFraction v k U :=
  eq_superDeltaFraction_of_periodic_succ (by omega) hp hv_per hk_per hU_per hH_step hH_per

/-- Normalized `v 0 = 1` periodic uniqueness from index `1` for `PowerSeries.hFraction`
(`H p = C (v p) * H 0`). -/
theorem eq_hFraction_of_periodic_one_head {p : ℕ} (hp : 1 ≤ p)
    {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]} {H : ℕ → R⟦X⟧}
    (hv0 : v 0 = 1) (hv_per : ∀ i, v (i + 1 + p) = v (i + 1))
    (hk_per : ∀ i, k (i + p) = k i) (hU_per : ∀ i, U (i + p) = U i)
    (hH_step : ∀ j < p,
      H j = C (v j) * X ^ k j * Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))
    (hH_per : H p = C (v p) * H 0) : H 0 = hFraction v k U := by
  refine eq_hFraction_of_periodic_succ hp hv_per hk_per hU_per hH_step ?_
  rw [hH_per, hH_step 0 hp, hv0, map_one, one_mul, zero_add, ← mul_assoc]

/-- **Fully `p`-periodic uniqueness** for `PowerSeries.hFraction` (`H p = H 0`). -/
theorem eq_hFraction_of_periodic {p : ℕ} (hp : 1 ≤ p)
    {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]} {H : ℕ → R⟦X⟧}
    (hv_per : ∀ i, v (i + p) = v i) (hk_per : ∀ i, k (i + p) = k i)
    (hU_per : ∀ i, U (i + p) = U i)
    (hH_step : ∀ j < p,
      H j = C (v j) * X ^ k j * Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))
    (hH_per : H p = H 0) : H 0 = hFraction v k U :=
  eq_superDeltaFraction_of_periodic (by omega) hp hv_per hk_per hU_per hH_step hH_per

end PeriodicSuperDeltaAndH

/-! ### 3. Shifted Hankel determinants of power series, uniqueness, and Han's theorems -/

section HankelCalculusAndUniqueness

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The `n × n` shifted Hankel matrix `(coeff (ℓ + i + j) f)_{0 ≤ i, j < n}` of `f : R⟦X⟧`. -/
noncomputable def hankelMatrix (f : R⟦X⟧) (n ℓ : ℕ) : Matrix (Fin n) (Fin n) R :=
  PaperLib.NumberWall.hankelMatrix (fun i ↦ coeff i f) n ℓ

/-- Definitional expansion of `PowerSeries.hankelMatrix`. -/
theorem hankelMatrix_def (f : R⟦X⟧) (n ℓ : ℕ) :
    hankelMatrix f n ℓ = PaperLib.NumberWall.hankelMatrix (fun i ↦ coeff i f) n ℓ := by rfl

/-- Entrywise evaluation of `PowerSeries.hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply (f : R⟦X⟧) (n ℓ : ℕ) (i j : Fin n) :
    hankelMatrix f n ℓ i j = coeff (ℓ + i + j) f :=
  PaperLib.NumberWall.hankelMatrix_apply _ n ℓ i j

end Semiring

variable [CommRing R]

/-- The `n × n` shifted Hankel determinant `det (hankelMatrix f n ℓ)` of `f : R⟦X⟧` at offset `ℓ`.
-/
noncomputable def hankelDet (f : R⟦X⟧) (n ℓ : ℕ) : R :=
  PaperLib.NumberWall.hankelDet (fun i ↦ coeff i f) n ℓ

/-- Definitional expansion of `PowerSeries.hankelDet`. -/
theorem hankelDet_def (f : R⟦X⟧) (n ℓ : ℕ) :
    hankelDet f n ℓ = PaperLib.NumberWall.hankelDet (fun i ↦ coeff i f) n ℓ := by rfl

/-- `PowerSeries.hankelDet` equals `(PowerSeries.hankelMatrix f n ℓ).det`. -/
theorem hankelDet_eq_det (f : R⟦X⟧) (n ℓ : ℕ) :
    hankelDet f n ℓ = (hankelMatrix f n ℓ).det := PaperLib.NumberWall.hankelDet_def _ n ℓ

/-- Size-`0` Hankel determinant of any formal power series equals `1`. -/
@[simp, grind =]
theorem hankelDet_zero (f : R⟦X⟧) (ℓ : ℕ) : hankelDet f 0 ℓ = 1 :=
  PaperLib.NumberWall.hankelDet_zero _ ℓ

/-- Size-`1` Hankel determinant at offset `ℓ` equals `coeff ℓ f`. -/
@[simp, grind =]
theorem hankelDet_one (f : R⟦X⟧) (ℓ : ℕ) : hankelDet f 1 ℓ = coeff ℓ f := by
  rw [hankelDet_eq_det, Matrix.det_fin_one, hankelMatrix_apply]; simp

/-- Size-`2` Hankel determinant `coeff ℓ f * coeff (ℓ + 2) f - coeff (ℓ + 1) f ^ 2`. -/
theorem hankelDet_two (f : R⟦X⟧) (ℓ : ℕ) :
    hankelDet f 2 ℓ = coeff ℓ f * coeff (ℓ + 2) f - coeff (ℓ + 1) f ^ 2 := by
  rw [hankelDet_eq_det, Matrix.det_fin_two]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one, add_zero]
  rw [show ℓ + 1 + 1 = ℓ + 2 by omega]; ring

/-- Scalar multiplication law `hankelDet (C c * f) n ℓ = c ^ n * hankelDet f n ℓ`. -/
theorem hankelDet_C_mul (c : R) (f : R⟦X⟧) (n ℓ : ℕ) :
    hankelDet (C c * f) n ℓ = c ^ n * hankelDet f n ℓ := by
  rw [hankelDet_eq_det, hankelDet_eq_det]
  have hsmul : hankelMatrix (C c * f) n ℓ = c • hankelMatrix f n ℓ := by
    ext i j; simp [hankelMatrix_apply]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin]

/-- Negation law `hankelDet (-f) n ℓ = (-1 : R) ^ n * hankelDet f n ℓ`. -/
theorem hankelDet_neg (f : R⟦X⟧) (n ℓ : ℕ) :
    hankelDet (-f) n ℓ = (-1 : R) ^ n * hankelDet f n ℓ := by
  rw [show (-f : R⟦X⟧) = C (-1 : R) * f by simp, hankelDet_C_mul]

/-- Degree-shift identity: if `coeff i g = coeff (i + d) f` for all `i`, then
`hankelDet g n ℓ = hankelDet f n (ℓ + d)`. -/
theorem hankelDet_shift {f g : R⟦X⟧} {d : ℕ} (h : ∀ i, coeff i g = coeff (i + d) f) (n ℓ : ℕ) :
    hankelDet g n ℓ = hankelDet f n (ℓ + d) := by
  rw [hankelDet_eq_det, hankelDet_eq_det]; congr 1; ext i j
  rw [hankelMatrix_apply, hankelMatrix_apply, h]; congr 2; omega

/-- Ring-homomorphism functoriality for `PowerSeries.hankelDet`. -/
theorem map_hankelDet {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) (n ℓ : ℕ) :
    φ (hankelDet f n ℓ) = hankelDet (PowerSeries.map φ f) n ℓ := by
  rw [hankelDet_eq_det, hankelDet_eq_det, φ.map_det]; rfl

/-- **Desnanot--Jacobi condensation for Hankel determinants** over any commutative ring `R`. -/
theorem hankelDet_add_two_mul_hankelDet (f : R⟦X⟧) (m ℓ : ℕ) :
    hankelDet f m (ℓ + 2) * hankelDet f (m + 2) ℓ =
      hankelDet f (m + 1) ℓ * hankelDet f (m + 1) (ℓ + 2) - hankelDet f (m + 1) (ℓ + 1) ^ 2 := by
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) R := hankelMatrix f (m + 2) ℓ
  have hcore : A.interiorCore = hankelMatrix f m (ℓ + 2) := by
    ext i j; simp only [A, Matrix.interiorCore_apply, hankelMatrix_apply, Fin.val_succ,
      Fin.val_castSucc]; congr 2; omega
  have hll : A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      hankelMatrix f (m + 1) ℓ := by ext i j; simp [A, hankelMatrix_apply]
  have h00 : A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
      hankelMatrix f (m + 1) (ℓ + 2) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.zero_succAbove, hankelMatrix_apply,
      Fin.val_succ]; congr 2; omega
  have hl0 : A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
      hankelMatrix f (m + 1) (ℓ + 1) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove,
      hankelMatrix_apply, Fin.val_castSucc, Fin.val_succ]; congr 2; omega
  have h0l : A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove =
      hankelMatrix f (m + 1) (ℓ + 1) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last,
      hankelMatrix_apply, Fin.val_succ, Fin.val_castSucc]; congr 2; omega
  have hdj := Matrix.det_interiorCore_mul_det A
  rw [hcore, hll, h00, hl0, h0l, ← sq] at hdj
  simpa only [hankelDet_eq_det, A] using hdj

/-- Agreement of `hankelDet g n ℓ` and `hankelDet f n ℓ` when coefficients agree below
`ℓ + 2 * n - 1`. -/
theorem hankelDet_eq_of_coeff_eq_lt {f g : R⟦X⟧} {n ℓ : ℕ}
    (h : ∀ j < ℓ + 2 * n - 1, coeff j g = coeff j f) : hankelDet g n ℓ = hankelDet f n ℓ := by
  cases n with
  | zero => simp
  | succ r =>
    rw [hankelDet_eq_det, hankelDet_eq_det]; congr 1; ext i j
    exact h (ℓ + i + j) (by have := i.isLt; have := j.isLt; omega)

/-- **Leading-entry isolation for Hankel determinants**: for `1 ≤ n`, the remainder
`hankelDet f n ℓ - coeff (ℓ + 2 * n - 2) f * hankelDet f (n - 1) ℓ` depends exclusively on
`coeff j f` for `j < ℓ + 2 * n - 2`. -/
theorem hankelDet_sub_coeff_mul_minor_eq_of_coeff_eq_lt {f g : R⟦X⟧} {n ℓ : ℕ} (hn : 1 ≤ n)
    (h : ∀ j < ℓ + 2 * n - 2, coeff j g = coeff j f) :
    hankelDet g n ℓ - coeff (ℓ + 2 * n - 2) g * hankelDet g (n - 1) ℓ =
      hankelDet f n ℓ - coeff (ℓ + 2 * n - 2) f * hankelDet f (n - 1) ℓ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : ℓ + 2 * (r + 1) - 2 = ℓ + 2 * r := by omega
  rw [hm] at h; rw [hm, show r + 1 - 1 = r by omega]
  have hexpand : ∀ φ : R⟦X⟧, hankelDet φ (r + 1) ℓ - coeff (ℓ + 2 * r) φ * hankelDet φ r ℓ =
      ∑ i : Fin r, (-1 : R) ^ ((i : ℕ) + r) * coeff (ℓ + i + r) φ *
        ((hankelMatrix φ (r + 1) ℓ).submatrix i.castSucc.succAbove (Fin.last r).succAbove).det :=
    fun φ ↦ by
      rw [hankelDet_eq_det φ (r + 1) ℓ,
        Matrix.det_succ_column (hankelMatrix φ (r + 1) ℓ) (Fin.last r), Fin.sum_univ_castSucc]
      have hsign : (-1 : R) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (hankelMatrix φ (r + 1) ℓ).submatrix
          (Fin.last r).succAbove (Fin.last r).succAbove = hankelMatrix φ r ℓ := by
        ext p q; simp [hankelMatrix_apply]
      rw [hsign, one_mul, hsub, ← hankelDet_eq_det φ r ℓ, hankelMatrix_apply, Fin.val_last,
        show ℓ + r + r = ℓ + 2 * r by omega]
      simp only [Fin.val_castSucc, Fin.val_last, hankelMatrix_apply]; ring
  rw [hexpand g, hexpand f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h (ℓ + i + r) (by have := i.isLt; omega)]; congr 2; ext p q
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, hankelMatrix_apply]
  exact h _ (by have := (i.castSucc.succAbove p).isLt; have := q.isLt; omega)

/-- **Upper-left minor uniqueness theorem for formal power series**: if for every degree `m : ℕ`
there exist `n ≥ 1` and `ℓ : ℕ` with `ℓ + 2 * n - 2 = m`, `IsUnit (hankelDet f (n - 1) ℓ)`, and
`hankelDet g n ℓ = hankelDet f n ℓ`, then `g = f`. -/
theorem eq_of_forall_isUnit_hankelDet_minor {f g : R⟦X⟧}
    (h : ∀ m : ℕ, ∃ n ℓ : ℕ, 1 ≤ n ∧ ℓ + 2 * n - 2 = m ∧
      IsUnit (hankelDet f (n - 1) ℓ) ∧ hankelDet g n ℓ = hankelDet f n ℓ) : g = f := by
  ext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨n, ℓ, hn, hm, hu, hdet⟩ := h m
    have hrem := hankelDet_sub_coeff_mul_minor_eq_of_coeff_eq_lt (f := f) (g := g) hn
      (fun j hj ↦ ih j (hm ▸ hj))
    have hminor : hankelDet g (n - 1) ℓ = hankelDet f (n - 1) ℓ := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · exact hankelDet_eq_of_coeff_eq_lt fun j hj ↦ ih j (by omega)
    rw [hm, hdet, hminor] at hrem
    have hmul : (coeff m g - coeff m f) * hankelDet f (n - 1) ℓ = 0 := by linear_combination -hrem
    obtain ⟨u, hu_eq⟩ := hu
    refine sub_eq_zero.mp ?_
    calc coeff m g - coeff m f = ((coeff m g - coeff m f) * hankelDet f (n - 1) ℓ) * ↑u⁻¹ := by
          rw [← hu_eq]; simp [mul_assoc]
      _ = 0 := by rw [hmul, zero_mul]

end HankelCalculusAndUniqueness

/-! ### 4. Guoniu Han's Lemma 2.2 and Theorem 2.1 -/

section HanTheorem

variable {R : Type*} [CommRing R]

/-- **Han's single-step Hankel reduction, part (a)**: for `1 ≤ n ≤ k`,
`hankelDet (X ^ k * Ring.inverse (P - X ^ (k + 2) * G)) n 0 = 0`. -/
theorem hankelDet_X_pow_mul_inv_sub_eq_zero {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) (P G : R⟦X⟧) :
    hankelDet (X ^ k * Ring.inverse (P - X ^ (k + 2) * G)) n 0 = 0 := by
  rw [hankelDet_eq_det]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn1⟩ fun j ↦ ?_
  rw [hankelMatrix_apply, zero_add, zero_add, coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr (lt_of_lt_of_le j.isLt hnk))]

private lemma det_upper_toeplitz_unit {m : ℕ} {F' : R⟦X⟧} (hF0 : coeff 0 F' = 1) :
    (Matrix.of fun (γ β : Fin m) ↦ if (γ : ℕ) ≤ (β : ℕ) then coeff ((β : ℕ) - (γ : ℕ)) F'
      else 0).det = 1 := by
  have htri : (Matrix.of fun (γ β : Fin m) ↦
      if (γ : ℕ) ≤ (β : ℕ) then coeff ((β : ℕ) - (γ : ℕ)) F' else 0).IsUpperTriangular :=
    fun γ β hβγ ↦ by
      have hlt : (β : ℕ) < (γ : ℕ) := hβγ
      simp only [Matrix.of_apply]; exact ite_eq_right (Nat.not_le.mpr hlt)
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun γ _ ↦ by simp [hF0]

private lemma det_lower_toeplitz_unit {N : ℕ} {H : R⟦X⟧} (hH0 : coeff 0 H = 1) :
    (Matrix.of fun (i r : Fin N) ↦ if (r : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - (r : ℕ)) H
      else 0).det = 1 := by
  rw [← Matrix.det_transpose]; exact det_upper_toeplitz_unit hH0

private lemma det_antiDiag_fin (k : ℕ) :
    (Matrix.of fun (α β : Fin (k + 1)) ↦
      if (α : ℕ) + (β : ℕ) = k then (1 : R) else 0).det = (-1 : R) ^ (k * (k + 1) / 2) := by
  have heq : (Matrix.of fun (α β : Fin (k + 1)) ↦ if (α : ℕ) + (β : ℕ) = k then (1 : R) else 0) =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).submatrix Fin.revPerm id := by
    ext α β
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, Matrix.one_apply,
      Fin.ext_iff, Fin.val_rev]
    have := α.isLt; have := β.isLt
    by_cases h : (α : ℕ) + (β : ℕ) = k
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [heq, Matrix.det_permute, Matrix.det_one, mul_one, Fin.sign_revPerm, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]; simp [Units.val_pow_eq_pow_val]

private lemma sum_fin_ite_le {M : Type*} [AddCommMonoid M] {N m : ℕ} (hm : m < N) (f : ℕ → M) :
    (∑ r : Fin N, if (r : ℕ) ≤ m then f r else 0) = ∑ r ∈ Finset.range (m + 1), f r := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r ≤ m then f r else 0),
    show N = (m + 1) + (N - (m + 1)) by omega, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (N - (m + 1)), if m + 1 + x ≤ m then f (m + 1 + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

private lemma cauchy_split_hankel (H F : R⟦X⟧) (i b : ℕ) :
    ∑ r ∈ Finset.range (i + 1), coeff (i - r) H * coeff (r + b) F =
      coeff (i + b) (H * F) - ∑ u ∈ Finset.range b, coeff (i + b - u) H * coeff u F := by
  have hconv : coeff (i + b) (H * F) =
      (∑ u ∈ Finset.range b, coeff (i + b - u) H * coeff u F) +
        ∑ r ∈ Finset.range (i + 1), coeff (i - r) H * coeff (r + b) F := by
    rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ coeff p.1 H * coeff p.2 F)]
    dsimp only [Prod.swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦ coeff v H * coeff u F),
      Nat.succ_eq_add_one, show i + b + 1 = b + (i + 1) by omega, Finset.sum_range_add]
    have h2 : ∑ x ∈ Finset.range (i + 1), coeff (i + b - (b + x)) H * coeff (b + x) F =
        ∑ r ∈ Finset.range (i + 1), coeff (i - r) H * coeff (r + b) F :=
      Finset.sum_congr rfl fun r _ ↦ by rw [show i + b - (b + r) = i - r by omega, add_comm b r]
    rw [h2]
  rw [hconv]; ring

/-- **Han's single-step Hankel determinant reduction, part (b)** (Han 2016): over any commutative
ring `R`, if `constantCoeff P = 1` and `coeff d P = 0` for all `d ≥ k + 2`, then for every
`m : ℕ` and `G : R⟦X⟧`,
`hankelDet (X ^ k * Ring.inverse (P - X ^ (k + 2) * G)) (m + k + 1) 0 =`
`(-1) ^ (k * (k + 1) / 2) * hankelDet G m 0`. -/
theorem hankelDet_X_pow_mul_inv_sub {k : ℕ} {P : R⟦X⟧} (hP0 : constantCoeff P = 1)
    (hP : ∀ d, k + 2 ≤ d → coeff d P = 0) (G : R⟦X⟧) (m : ℕ) :
    hankelDet (X ^ k * Ring.inverse (P - X ^ (k + 2) * G)) (m + k + 1) 0 =
      (-1 : R) ^ (k * (k + 1) / 2) * hankelDet G m 0 := by
  set H : R⟦X⟧ := P - X ^ (k + 2) * G
  set F' : R⟦X⟧ := Ring.inverse H
  set F : R⟦X⟧ := X ^ k * F'
  have hH_const : constantCoeff H = 1 := by
    simp [H, hP0, constantCoeff_X_pow_of_pos (by omega : 1 ≤ k + 2)]
  have huH : IsUnit H := by rw [isUnit_iff_constantCoeff, hH_const]; exact isUnit_one
  have hHF' : H * F' = 1 := Ring.mul_inverse_cancel H huH
  have hHF : H * F = X ^ k := by
    calc H * F = X ^ k * (H * F') := by dsimp [F]; ring
      _ = X ^ k := by rw [hHF', mul_one]
  have hH0 : coeff 0 H = 1 := by rwa [coeff_zero_eq_constantCoeff_apply]
  have hF'0 : coeff 0 F' = 1 := by
    have h1 := congrArg constantCoeff hHF'
    rwa [map_mul, hH_const, one_mul, constantCoeff_one, ← coeff_zero_eq_constantCoeff_apply] at h1
  have hF_lt : ∀ u < k, coeff u F = 0 := fun u hu ↦ by
    dsimp [F]; rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  have hF_add : ∀ v : ℕ, coeff (k + v) F = coeff v F' := fun v ↦ by
    rw [Nat.add_comm k v]; exact coeff_X_pow_mul F' k v
  have hH_high : ∀ t : ℕ, coeff (k + 2 + t) H = -coeff t G := fun t ↦ by
    dsimp [H]; rw [map_sub, hP (k + 2 + t) (by omega), Nat.add_comm (k + 2) t, coeff_X_pow_mul,
      zero_sub]
  have hN_eq : hankelDet F (m + k + 1) 0 = (hankelMatrix F ((k + 1) + m) 0).det := by
    rw [hankelDet_eq_det]
    let ec : Fin ((k + 1) + m) ≃ Fin (m + k + 1) := finCongr (by omega)
    have hsub : (hankelMatrix F (m + k + 1) 0).submatrix ec ec =
        hankelMatrix F ((k + 1) + m) 0 := by ext i j; simp [ec, hankelMatrix_apply]
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hN_eq]
  let L : Matrix (Fin ((k + 1) + m)) (Fin ((k + 1) + m)) R :=
    Matrix.of fun i r ↦ if (r : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - (r : ℕ)) H else 0
  let M : Matrix (Fin ((k + 1) + m)) (Fin ((k + 1) + m)) R := hankelMatrix F ((k + 1) + m) 0
  have hLM_apply : ∀ i b : Fin ((k + 1) + m), (L * M) i b =
      (if (i : ℕ) + (b : ℕ) = k then 1 else 0) -
        ∑ u ∈ Finset.range (b : ℕ), coeff ((i : ℕ) + (b : ℕ) - u) H * coeff u F := fun i b ↦ by
    rw [Matrix.mul_apply]; simp only [L, M, Matrix.of_apply, hankelMatrix_apply, zero_add]
    have hite : (∑ r : Fin ((k + 1) + m),
        (if (r : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - (r : ℕ)) H else 0) * coeff ((r : ℕ) + b) F) =
        ∑ r : Fin ((k + 1) + m),
          if (r : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - (r : ℕ)) H * coeff ((r : ℕ) + b) F else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hite, sum_fin_ite_le i.isLt (fun r ↦ coeff ((i : ℕ) - r) H * coeff (r + b) F),
      cauchy_split_hankel, hHF, coeff_X_pow]
  let A₁₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun α β ↦ if (α : ℕ) + (β : ℕ) = k then 1 else 0
  let A₁₂ : Matrix (Fin (k + 1)) (Fin m) R :=
    Matrix.of fun α β ↦ (L * M) (finSumFinEquiv (Sum.inl α)) (finSumFinEquiv (Sum.inr β))
  let W : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun γ β ↦ if (γ : ℕ) ≤ (β : ℕ) then coeff ((β : ℕ) - (γ : ℕ)) F' else 0
  have hblocks : (L * M).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A₁₁ A₁₂ 0 (hankelMatrix G m 0 * W) := by
    ext (α | α) (β | β)
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        A₁₁, Matrix.of_apply, hLM_apply, Fin.val_castAdd]
      rw [Finset.sum_eq_zero fun u hu ↦ by
        rw [hF_lt u (lt_of_lt_of_le (Finset.mem_range.mp hu) (Nat.le_of_lt_succ β.isLt)),
          mul_zero], sub_zero]
    · rfl
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hLM_apply, Fin.val_natAdd, Fin.val_castAdd]
      rw [Finset.sum_eq_zero fun u hu ↦ by
        rw [hF_lt u (lt_of_lt_of_le (Finset.mem_range.mp hu) (Nat.le_of_lt_succ β.isLt)),
          mul_zero], sub_zero, ite_eq_right (by omega)]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        hLM_apply, Fin.val_natAdd]
      rw [ite_eq_right (by omega), zero_sub, show k + 1 + (β : ℕ) = k + ((β : ℕ) + 1) by omega,
        Finset.sum_range_add, Finset.sum_eq_zero (fun u hu ↦ by
          rw [hF_lt u (Finset.mem_range.mp hu), mul_zero]), zero_add, ← Finset.sum_neg_distrib]
      have hmid : ∑ v ∈ Finset.range ((β : ℕ) + 1),
          -(coeff (k + 1 + (α : ℕ) + (k + ((β : ℕ) + 1)) - (k + v)) H * coeff (k + v) F) =
          ∑ v ∈ Finset.range ((β : ℕ) + 1), coeff ((α : ℕ) + ((β : ℕ) - v)) G * coeff v F' :=
        Finset.sum_congr rfl fun v hv ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          rw [show k + 1 + (α : ℕ) + (k + ((β : ℕ) + 1)) - (k + v) =
            k + 2 + ((α : ℕ) + ((β : ℕ) - v)) by omega, hH_high, hF_add]; ring
      rw [hmid, ← Finset.sum_range_reflect (fun v ↦ coeff ((α : ℕ) + ((β : ℕ) - v)) G * coeff v F')
        ((β : ℕ) + 1), Matrix.mul_apply]
      simp only [Nat.add_sub_cancel, W, Matrix.of_apply, hankelMatrix_apply, zero_add]
      have hite : (∑ γ : Fin m, coeff ((α : ℕ) + γ) G *
          (if (γ : ℕ) ≤ (β : ℕ) then coeff ((β : ℕ) - γ) F' else 0)) =
          ∑ γ : Fin m, if (γ : ℕ) ≤ (β : ℕ) then coeff ((α : ℕ) + γ) G * coeff ((β : ℕ) - γ) F'
            else 0 := Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hite, sum_fin_ite_le β.isLt (fun γ ↦ coeff ((α : ℕ) + γ) G * coeff ((β : ℕ) - γ) F')]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hγ)
      rw [show (β : ℕ) - ((β : ℕ) - γ) = γ by omega]
  calc M.det = (L * M).det := by rw [Matrix.det_mul, det_lower_toeplitz_unit hH0, one_mul]
    _ = ((L * M).submatrix finSumFinEquiv finSumFinEquiv).det :=
      ((L * M).det_submatrix_equiv_self finSumFinEquiv).symm
    _ = A₁₁.det * (hankelMatrix G m 0 * W).det := by rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
    _ = (-1 : R) ^ (k * (k + 1) / 2) * hankelDet G m 0 := by
      rw [det_antiDiag_fin, Matrix.det_mul, det_upper_toeplitz_unit hF'0, mul_one,
        ← hankelDet_eq_det]

/-- Corollary of `hankelDet_X_pow_mul_inv_sub` indexed by `n ≥ k + 1`. -/
theorem hankelDet_X_pow_mul_inv_sub_of_le {k n : ℕ} (hn : k + 1 ≤ n) {P : R⟦X⟧}
    (hP0 : constantCoeff P = 1) (hP : ∀ d, k + 2 ≤ d → coeff d P = 0) (G : R⟦X⟧) :
    hankelDet (X ^ k * Ring.inverse (P - X ^ (k + 2) * G)) n 0 =
      (-1 : R) ^ (k * (k + 1) / 2) * hankelDet G (n - k - 1) 0 := by
  conv_lhs => rw [show n = (n - k - 1) + k + 1 by omega]
  exact hankelDet_X_pow_mul_inv_sub hP0 hP G (n - k - 1)

/-- Polynomial specialization of `hankelDet_X_pow_mul_inv_sub_eq_zero` for `P = 1 + X * U`. -/
theorem hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (U : R[X]) (G : R⟦X⟧) :
    hankelDet (X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * G)) n 0 = 0 :=
  hankelDet_X_pow_mul_inv_sub_eq_zero hn1 hnk _ G

/-- Polynomial specialization of `hankelDet_X_pow_mul_inv_sub` for `P = 1 + X * U` (`deg U ≤ k`).
-/
theorem hankelDet_X_pow_mul_inv_one_add_X_mul {k : ℕ} {U : R[X]}
    (hU : ∀ d, k + 1 ≤ d → U.coeff d = 0) (G : R⟦X⟧) (m : ℕ) :
    hankelDet (X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * G)) (m + k + 1) 0 =
      (-1 : R) ^ (k * (k + 1) / 2) * hankelDet G m 0 := by
  refine hankelDet_X_pow_mul_inv_sub (by simp) (fun d hd ↦ ?_) G m
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero d'), zero_add, coeff_succ_X_mul,
    Polynomial.coeff_coe]
  exact hU d' (by omega)

/-- Cumulative non-vanishing Hankel index sequence `s_n(k) = ∑_{i < n} k_i + n` for an H-fraction.
-/
def hFractionIndex (k : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, k i + n

/-- Definitional expansion of `PowerSeries.hFractionIndex`. -/
theorem hFractionIndex_def (k : ℕ → ℕ) (n : ℕ) :
    hFractionIndex k n = ∑ i ∈ Finset.range n, k i + n := by rfl

/-- Base case `hFractionIndex k 0 = 0`. -/
@[simp, grind =]
theorem hFractionIndex_zero (k : ℕ → ℕ) : hFractionIndex k 0 = 0 := by simp [hFractionIndex_def]

/-- Successor recurrence `hFractionIndex k (n + 1) = hFractionIndex k n + k n + 1`. -/
theorem hFractionIndex_succ (k : ℕ → ℕ) (n : ℕ) :
    hFractionIndex k (n + 1) = hFractionIndex k n + k n + 1 := by
  rw [hFractionIndex_def, hFractionIndex_def, Finset.sum_range_succ]; omega

/-- Shift recurrence `hFractionIndex k (n + 1) = hFractionIndex (k ∘ succ) n + k 0 + 1`. -/
theorem hFractionIndex_succ_shift (k : ℕ → ℕ) (n : ℕ) :
    hFractionIndex k (n + 1) = hFractionIndex (fun i ↦ k (i + 1)) n + k 0 + 1 := by
  rw [hFractionIndex_def, hFractionIndex_def, Finset.sum_range_succ']; omega

/-- For constant `k ≡ 0`, `hFractionIndex (fun _ ↦ 0) n = n`. -/
@[simp, grind =]
theorem hFractionIndex_const_zero (n : ℕ) : hFractionIndex (fun _ ↦ 0) n = n := by
  simp [hFractionIndex_def]

/-- `PowerSeries.hFractionIndex k` is strictly increasing. -/
theorem strictMono_hFractionIndex (k : ℕ → ℕ) : StrictMono (hFractionIndex k) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [hFractionIndex_succ]; omega

/-- Cumulative sign exponent sequence `ε_n(k) = ∑_{i < n} k_i (k_i + 1) / 2` for an H-fraction. -/
def hFractionSignExp (k : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, k i * (k i + 1) / 2

/-- Definitional expansion of `PowerSeries.hFractionSignExp`. -/
theorem hFractionSignExp_def (k : ℕ → ℕ) (n : ℕ) :
    hFractionSignExp k n = ∑ i ∈ Finset.range n, k i * (k i + 1) / 2 := by rfl

/-- Base case `hFractionSignExp k 0 = 0`. -/
@[simp, grind =]
theorem hFractionSignExp_zero (k : ℕ → ℕ) : hFractionSignExp k 0 = 0 := by
  simp [hFractionSignExp_def]

/-- Shift recurrence for `PowerSeries.hFractionSignExp`. -/
theorem hFractionSignExp_succ_shift (k : ℕ → ℕ) (n : ℕ) :
    hFractionSignExp k (n + 1) = k 0 * (k 0 + 1) / 2 + hFractionSignExp (fun i ↦ k (i + 1)) n := by
  rw [hFractionSignExp_def, hFractionSignExp_def, Finset.sum_range_succ', add_comm]

/-- For constant `k ≡ 0`, `hFractionSignExp (fun _ ↦ 0) n = 0`. -/
@[simp, grind =]
theorem hFractionSignExp_const_zero (n : ℕ) : hFractionSignExp (fun _ ↦ 0) n = 0 := by
  simp [hFractionSignExp_def]

/-- **Guoniu Han's Hankel determinant formula for H-fractions, part (a)** (Han 2016). -/
theorem hankelDet_hFraction_index {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]}
    (hU : IsHFractionAdmissible k U) (n : ℕ) :
    hankelDet (hFraction v k U) (hFractionIndex k n) 0 =
      (-1 : R) ^ hFractionSignExp k n *
        ∏ i ∈ Finset.range n, v i ^ (hFractionIndex k n - hFractionIndex k i) := by
  induction n generalizing v k U with
  | zero => simp
  | succ n ih =>
    let v' : ℕ → R := fun i ↦ v (i + 1)
    let k' : ℕ → ℕ := fun i ↦ k (i + 1)
    let U' : ℕ → R[X] := fun i ↦ U (i + 1)
    rw [show hFraction v k U = C (v 0) * (X ^ k 0 * Ring.inverse
        (1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + 2) * hFraction v' k' U')) by
          rw [hFraction_step, mul_assoc],
      hankelDet_C_mul, hFractionIndex_succ_shift,
      hankelDet_X_pow_mul_inv_one_add_X_mul (hU 0) (hFraction v' k' U') (hFractionIndex k' n),
      ih hU.shift, hFractionSignExp_succ_shift, pow_add, Finset.prod_range_succ',
      hFractionIndex_zero, Nat.sub_zero]
    have hprod : ∏ i ∈ Finset.range n,
        v (i + 1) ^ ((hFractionIndex k' n + k 0 + 1) - hFractionIndex k (i + 1)) =
        ∏ i ∈ Finset.range n, v' i ^ (hFractionIndex k' n - hFractionIndex k' i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hFractionIndex_succ_shift k i]; dsimp only [v', k']; congr 1; omega
    rw [hprod]; ring

/-- **Guoniu Han's Hankel determinant formula for H-fractions, part (b)** (Han 2016): if `m` does
not belong to the range of `hFractionIndex k`, then `hankelDet (hFraction v k U) m 0 = 0`. -/
theorem hankelDet_hFraction_eq_zero_of_not_mem {v : ℕ → R} {k : ℕ → ℕ} {U : ℕ → R[X]}
    (hU : IsHFractionAdmissible k U) {m : ℕ} (hm : ∀ n : ℕ, m ≠ hFractionIndex k n) :
    hankelDet (hFraction v k U) m 0 = 0 := by
  induction m using Nat.strong_induction_on generalizing v k U with
  | ind m ih =>
    have hm1 : 1 ≤ m := by have h0 := hm 0; rw [hFractionIndex_zero] at h0; omega
    let v' : ℕ → R := fun i ↦ v (i + 1)
    let k' : ℕ → ℕ := fun i ↦ k (i + 1)
    let U' : ℕ → R[X] := fun i ↦ U (i + 1)
    rw [show hFraction v k U = C (v 0) * (X ^ k 0 * Ring.inverse
        (1 + X * (U 0 : R⟦X⟧) - X ^ (k 0 + 2) * hFraction v' k' U')) by
          rw [hFraction_step, mul_assoc], hankelDet_C_mul]
    rcases le_or_gt m (k 0) with hle | hgt
    · rw [hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero hm1 hle, mul_zero]
    · have hz := ih (m - k 0 - 1) (by omega) (v := v') hU.shift fun n heq ↦
        hm (n + 1) (by rw [hFractionIndex_succ_shift, ← heq]; omega)
      conv_lhs => rw [show m = (m - k 0 - 1) + k 0 + 1 by omega]
      rw [hankelDet_X_pow_mul_inv_one_add_X_mul (hU 0) (hFraction v' k' U') (m - k 0 - 1), hz,
        mul_zero, mul_zero]

end HanTheorem

/-! ### 5. Catalan and Motzkin Hankel determinants and sharpness witnesses -/

section CatalanMotzkinAndSharpness

private lemma eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (h : u * v = 1) : u = Ring.inverse v := by
  have hv : IsUnit v := (Units.mkOfMulEqOne v u (mul_comm u v ▸ h)).isUnit
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = Ring.inverse v := by rw [← mul_assoc, h, one_mul]

private lemma coe_two_poly {R : Type*} [CommRing R] : ((2 : R[X]) : R⟦X⟧) = 2 := by
  rw [show (2 : R[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num

/-- Over any commutative ring `R`, the Catalan generating series equals `genSFraction (fun _ ↦ 1)`.
-/
theorem catalanSeries_map_eq_genSFraction (R : Type*) [CommRing R] :
    catalanSeries.map (Nat.castRingHom R) = genSFraction (fun _ ↦ (1 : R)) := by
  let CR : R⟦X⟧ := catalanSeries.map (Nat.castRingHom R)
  have hcat : CR ^ 2 * X + 1 = CR := by
    simpa [CR] using congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  have hinv : CR = C (1 : R) * Ring.inverse (1 - X * CR) := by
    rw [map_one, one_mul]; exact eq_ringInverse_of_mul_eq_one (by linear_combination -hcat)
  exact eq_genSFraction_of_periodic_succ (S := fun _ ↦ CR) le_rfl (fun _ ↦ rfl)
    (fun _ _ ↦ hinv) hinv

/-- Over any commutative ring `R`, `(catalanSeries.map ...)^2` equals
`hFraction (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -2)`. -/
theorem catalanSeries_map_sq_eq_hFraction (R : Type*) [CommRing R] :
    (catalanSeries.map (Nat.castRingHom R)) ^ 2 =
      hFraction (fun _ ↦ (1 : R)) (fun _ ↦ 0) (fun _ ↦ -2) := by
  let CR : R⟦X⟧ := catalanSeries.map (Nat.castRingHom R)
  let GR : R⟦X⟧ := CR ^ 2
  have hcat : GR * X + 1 = CR := by
    simpa [CR, GR] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  have hGsq : GR * (1 - 2 * X - X ^ 2 * GR) = 1 := by
    have h1 : (1 + X * GR) ^ 2 = GR := by rw [show 1 + X * GR = CR by linear_combination hcat]
    linear_combination -h1
  have hstep : GR = C (1 : R) * X ^ 0 *
      Ring.inverse (1 + X * ((-2 : R[X]) : R⟦X⟧) - X ^ (0 + 2) * GR) := by
    rw [pow_zero, map_one, one_mul, one_mul, Polynomial.coe_neg, coe_two_poly,
      show 1 + X * (-2 : R⟦X⟧) - X ^ (0 + 2) * GR = 1 - 2 * X - X ^ 2 * GR by ring]
    exact eq_ringInverse_of_mul_eq_one hGsq
  exact eq_hFraction_of_periodic (H := fun _ ↦ GR) le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ hstep) rfl

/-- Over any commutative ring `R`, the Catalan generating series equals
`hFraction (fun _ ↦ 1) (fun _ ↦ 0) (fun i ↦ if i = 0 then -1 else -2)`. -/
theorem catalanSeries_map_eq_hFraction (R : Type*) [CommRing R] :
    catalanSeries.map (Nat.castRingHom R) =
      hFraction (fun _ ↦ (1 : R)) (fun _ ↦ 0) (fun i ↦ if i = 0 then -1 else -2) := by
  let CR : R⟦X⟧ := catalanSeries.map (Nat.castRingHom R)
  have hcat : CR ^ 2 * X + 1 = CR := by
    simpa [CR] using congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  rw [hFraction_step, show (fun i ↦ if i + 1 = 0 then (-1 : R[X]) else -2) = fun _ ↦ (-2 : R[X])
    from funext fun _ ↦ by simp, ← catalanSeries_map_sq_eq_hFraction R, pow_zero, map_one, one_mul,
    one_mul]
  have hden : 1 + X * (((if (0 : ℕ) = 0 then (-1 : R[X]) else -2) : R[X]) : R⟦X⟧) -
      X ^ (0 + 2) * CR ^ 2 = 1 - X - X ^ 2 * CR ^ 2 := by
    simp only [↓reduceIte, Polynomial.coe_neg, Polynomial.coe_one]; ring
  rw [hden]; exact eq_ringInverse_of_mul_eq_one (by linear_combination -(1 + X * CR) * hcat)

/-- **Aigner's Catalan Hankel determinant at offset `0`**. -/
theorem hankelDet_catalanSeries_zero (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (catalanSeries.map (Nat.castRingHom R)) n 0 = 1 := by
  have hadm : IsHFractionAdmissible (fun _ ↦ 0)
      (fun i ↦ if i = 0 then (-1 : R[X]) else -2) := by
    rw [isHFractionAdmissible_iff_natDegree_le]; intro i; by_cases hi : i = 0 <;> simp [hi]
  have h := hankelDet_hFraction_index (v := fun _ ↦ (1 : R)) hadm n
  rw [← catalanSeries_map_eq_hFraction R, hFractionIndex_const_zero,
    hFractionSignExp_const_zero] at h
  simpa using h

/-- **Aigner's Catalan Hankel determinant at offset `1`**. -/
theorem hankelDet_catalanSeries_one (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (catalanSeries.map (Nat.castRingHom R)) n 1 = 1 := by
  let CR : R⟦X⟧ := catalanSeries.map (Nat.castRingHom R)
  have hcat : CR ^ 2 * X + 1 = CR := by
    simpa [CR] using congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  have hshift : ∀ i, coeff i (CR ^ 2) = coeff (i + 1) CR := fun i ↦ by
    simpa [coeff_succ_mul_X] using congrArg (coeff (i + 1)) hcat
  have hadm : IsHFractionAdmissible (fun _ ↦ 0) (fun _ ↦ (-2 : R[X])) := by
    rw [isHFractionAdmissible_iff_natDegree_le]; intro _; simp
  rw [← zero_add 1, ← hankelDet_shift hshift n 0, catalanSeries_map_sq_eq_hFraction R]
  have h := hankelDet_hFraction_index (v := fun _ ↦ (1 : R)) hadm n
  rw [hFractionIndex_const_zero, hFractionSignExp_const_zero] at h; simpa using h

/-- **Aigner's Catalan Hankel determinant at offset `2`**. -/
theorem hankelDet_catalanSeries_two (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (catalanSeries.map (Nat.castRingHom R)) n 2 = n + 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hdj := hankelDet_add_two_mul_hankelDet (catalanSeries.map (Nat.castRingHom R)) m 0
    rw [zero_add, zero_add, hankelDet_catalanSeries_zero R (m + 2),
      hankelDet_catalanSeries_zero R (m + 1), hankelDet_catalanSeries_one R (m + 1), ih] at hdj
    push_cast; linear_combination -hdj

/-- Over any commutative ring `R`,
`motzkinSeries R = hFraction (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1)`. -/
theorem motzkinSeries_eq_hFraction (R : Type*) [CommRing R] :
    motzkinSeries R = hFraction (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1) := by
  let MR : R⟦X⟧ := motzkinSeries R
  have hstep : MR = C (1 : R) * X ^ 0 *
      Ring.inverse (1 + X * ((-1 : R[X]) : R⟦X⟧) - X ^ (0 + 2) * MR) := by
    rw [pow_zero, map_one, one_mul, one_mul, Polynomial.coe_neg, Polynomial.coe_one,
      show 1 + X * (-1 : R⟦X⟧) - X ^ (0 + 2) * MR = 1 - X - X ^ 2 * MR by ring]
    exact eq_ringInverse_of_mul_eq_one (by linear_combination -(motzkinSeries_eq R))
  exact eq_hFraction_of_periodic (H := fun _ ↦ MR) le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ hstep) rfl

/-- **Aigner's Motzkin Hankel determinant at offset `0`**. -/
theorem hankelDet_motzkinSeries_zero (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (motzkinSeries R) n 0 = 1 := by
  have hadm : IsHFractionAdmissible (fun _ ↦ 0) (fun _ ↦ (-1 : R[X])) := by
    rw [isHFractionAdmissible_iff_natDegree_le]; intro _; simp
  rw [motzkinSeries_eq_hFraction R]
  have h := hankelDet_hFraction_index (v := fun _ ↦ (1 : R)) hadm n
  rw [hFractionIndex_const_zero, hFractionSignExp_const_zero] at h; simpa using h

private noncomputable def motzkinShift (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ coeff (i + 1) (motzkinSeries R)

private noncomputable def motzkinAux (R : Type*) [CommRing R] : R⟦X⟧ :=
  X * motzkinShift R * Ring.inverse (1 + X)

private lemma motzkinShift_system (R : Type*) [CommRing R] :
    motzkinShift R = Ring.inverse (1 - 2 * X - X ^ 2 * motzkinAux R) ∧
      motzkinAux R = X * Ring.inverse (1 - X - 2 * X ^ 2 - X ^ 3 * motzkinShift R) := by
  let M₁ : R⟦X⟧ := motzkinShift R
  let H₁ : R⟦X⟧ := motzkinAux R
  have hM : motzkinSeries R = 1 + X * M₁ := by
    ext (_ | n); · simp
    simp [M₁, motzkinShift, coeff_succ_X_mul]
  have hXeq : X * ((1 - X - 2 * X ^ 2) * M₁ - (1 + X + X ^ 3 * M₁ ^ 2)) = 0 := by
    have hm := motzkinSeries_eq R; rw [hM] at hm; linear_combination -hm
  have hrel : (1 - X - 2 * X ^ 2) * M₁ = 1 + X + X ^ 3 * M₁ ^ 2 := by
    apply sub_eq_zero.mp; ext n
    simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hXeq
  have hu1X : IsUnit (1 + X : R⟦X⟧) := by rw [isUnit_iff_constantCoeff]; simp
  have hH1_mul : H₁ * (1 + X) = X * M₁ := by
    dsimp [H₁, motzkinAux, M₁]; rw [mul_assoc, Ring.inverse_mul_cancel _ hu1X, mul_one]
  have hden0_mul : M₁ * (1 - 2 * X - X ^ 2 * H₁) = 1 := by
    have h1 : M₁ * (1 - 2 * X - X ^ 2 * H₁) * (1 + X) = 1 + X := by
      calc M₁ * (1 - 2 * X - X ^ 2 * H₁) * (1 + X)
          = (1 - 2 * X) * (1 + X) * M₁ - X ^ 2 * (H₁ * (1 + X)) * M₁ := by ring
        _ = (1 - X - 2 * X ^ 2) * M₁ - X ^ 3 * M₁ ^ 2 := by rw [hH1_mul]; ring
        _ = 1 + X := by linear_combination hrel
    calc M₁ * (1 - 2 * X - X ^ 2 * H₁)
        = M₁ * (1 - 2 * X - X ^ 2 * H₁) * ((1 + X) * Ring.inverse (1 + X)) := by
          rw [Ring.mul_inverse_cancel _ hu1X, mul_one]
      _ = (1 + X) * Ring.inverse (1 + X) := by rw [← mul_assoc, h1]
      _ = 1 := Ring.mul_inverse_cancel _ hu1X
  have hden1_mul : (1 - X - 2 * X ^ 2 - X ^ 3 * M₁) * H₁ = X := by
    calc (1 - X - 2 * X ^ 2 - X ^ 3 * M₁) * H₁
        = ((1 - X - 2 * X ^ 2) * M₁ - X ^ 3 * M₁ ^ 2) * X * Ring.inverse (1 + X) := by
          dsimp [H₁, motzkinAux, M₁]; ring
      _ = X * ((1 + X) * Ring.inverse (1 + X)) := by
        rw [show (1 - X - 2 * X ^ 2) * M₁ - X ^ 3 * M₁ ^ 2 = 1 + X by linear_combination hrel]; ring
      _ = X := by rw [Ring.mul_inverse_cancel _ hu1X, mul_one]
  have hu1 : IsUnit (1 - X - 2 * X ^ 2 - X ^ 3 * M₁) := by
    simp [isUnit_iff_constantCoeff, constantCoeff_X_pow_of_pos (by omega : 1 ≤ 2),
      constantCoeff_X_pow_of_pos (by omega : 1 ≤ 3)]
  refine ⟨eq_ringInverse_of_mul_eq_one hden0_mul, ?_⟩
  calc H₁ = ((1 - X - 2 * X ^ 2 - X ^ 3 * M₁) * H₁) *
        Ring.inverse (1 - X - 2 * X ^ 2 - X ^ 3 * M₁) := by
        rw [mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ hu1, one_mul]
    _ = X * Ring.inverse (1 - X - 2 * X ^ 2 - X ^ 3 * M₁) := by rw [hden1_mul]

/-- The shifted Motzkin generating series `∑_{i ≥ 0} M_{i + 1} X^i` equals the `2`-periodic
admissible H-fraction `hFraction (fun _ ↦ 1) (fun i ↦ i % 2)`
`(fun i ↦ if i % 2 = 0 then -2 else -1 - 2 * Polynomial.X)`. -/
theorem motzkinSeries_shift_eq_hFraction (R : Type*) [CommRing R] :
    (PowerSeries.mk fun i ↦ coeff (i + 1) (motzkinSeries R)) =
      hFraction (fun _ ↦ 1) (fun i ↦ i % 2)
        (fun i ↦ if i % 2 = 0 then -2 else -1 - 2 * Polynomial.X) := by
  obtain ⟨hM1_eq, hH1_eq⟩ := motzkinShift_system R
  let H : ℕ → R⟦X⟧ := fun j ↦ if j % 2 = 0 then motzkinShift R else motzkinAux R
  refine eq_hFraction_of_periodic (H := H) (p := 2) (by omega)
    (fun _ ↦ rfl) (fun i ↦ Nat.add_mod_right i 2) (fun i ↦ by simp [Nat.add_mod_right])
    (fun j hj ↦ ?_) rfl
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [H, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero, pow_zero, map_one, one_mul,
      zero_add, Polynomial.coe_neg, coe_two_poly]
    rw [show 1 + X * (-2 : R⟦X⟧) - X ^ 2 * motzkinAux R = 1 - 2 * X - X ^ 2 * motzkinAux R by ring]
    exact hM1_eq
  · simp only [H, Nat.one_mod, one_ne_zero, ↓reduceIte, Nat.mod_self, pow_one, map_one, one_mul,
      Polynomial.coe_sub, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul, coe_two_poly,
      Polynomial.coe_X]
    rw [show 1 + X * (-1 - 2 * X) - X ^ (1 + 2) * motzkinShift R =
      1 - X - 2 * X ^ 2 - X ^ 3 * motzkinShift R by ring]
    exact hH1_eq

/-- Initial shifted Motzkin Hankel determinant `hankelDet (motzkinSeries R) 0 1 = 1`. -/
theorem hankelDet_motzkinSeries_zero_one (R : Type*) [CommRing R] :
    hankelDet (motzkinSeries R) 0 1 = 1 := hankelDet_zero _ 1

/-- Initial shifted Motzkin Hankel determinant `hankelDet (motzkinSeries R) 1 1 = 1`. -/
theorem hankelDet_motzkinSeries_one_one (R : Type*) [CommRing R] :
    hankelDet (motzkinSeries R) 1 1 = 1 := by simp

/-- Initial shifted Motzkin Hankel determinant `hankelDet (motzkinSeries R) 2 1 = 0`. -/
theorem hankelDet_motzkinSeries_two_one (R : Type*) [CommRing R] :
    hankelDet (motzkinSeries R) 2 1 = 0 := by
  obtain ⟨hM1_eq, hH1_eq⟩ := motzkinShift_system R
  rw [← zero_add 1, ← hankelDet_shift (g := motzkinShift R) (fun i ↦ coeff_mk i _) 2 0, hM1_eq]
  have hP : ∀ d, 0 + 2 ≤ d → coeff d (1 - 2 * X : R⟦X⟧) = 0 := fun d hd ↦ by
    rcases d with _ | _ | d <;> [omega; omega; simp [coeff_X]]
  have h1 := hankelDet_X_pow_mul_inv_sub (k := 0) (P := 1 - 2 * X) (by simp) hP (motzkinAux R) 1
  simp only [pow_zero, one_mul, zero_mul, Nat.zero_div] at h1
  have hH1' : motzkinAux R =
      X ^ 1 * Ring.inverse ((1 - X - 2 * X ^ 2) - X ^ (1 + 2) * motzkinShift R) := by
    rw [pow_one]; exact hH1_eq
  rw [show (2 : ℕ) = 1 + 0 + 1 from rfl, h1, hH1']
  exact hankelDet_X_pow_mul_inv_sub_eq_zero (k := 1) (n := 1) le_rfl le_rfl
    (1 - X - 2 * X ^ 2 : R⟦X⟧) (motzkinShift R)

/-- **Aigner's `3`-antiperiodicity for shifted Motzkin Hankel determinants**: over any commutative
ring `R`, `hankelDet (motzkinSeries R) (n + 3) 1 = -hankelDet (motzkinSeries R) n 1`. -/
theorem hankelDet_motzkinSeries_add_three_one (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (motzkinSeries R) (n + 3) 1 = -hankelDet (motzkinSeries R) n 1 := by
  obtain ⟨hM1_eq, hH1_eq⟩ := motzkinShift_system R
  rw [← zero_add 1, ← hankelDet_shift (g := motzkinShift R) (fun i ↦ coeff_mk i _) (n + 3) 0,
    ← hankelDet_shift (g := motzkinShift R) (fun i ↦ coeff_mk i _) n 0]
  have hP0 : ∀ d, 0 + 2 ≤ d → coeff d (1 - 2 * X : R⟦X⟧) = 0 := fun d hd ↦ by
    rcases d with _ | _ | d <;> [omega; omega; simp [coeff_X]]
  have hP1 : ∀ d, 1 + 2 ≤ d → coeff d (1 - X - 2 * X ^ 2 : R⟦X⟧) = 0 := fun d hd ↦ by
    rcases d with _ | _ | _ | d <;> [omega; omega; omega; simp [coeff_X, coeff_X_pow]]
  have hs1 := hankelDet_X_pow_mul_inv_sub (k := 0) (P := 1 - 2 * X) (by simp) hP0
    (motzkinAux R) (n + 2)
  have hs2 := hankelDet_X_pow_mul_inv_sub (k := 1) (P := 1 - X - 2 * X ^ 2) (by simp) hP1
    (motzkinShift R) n
  simp only [pow_zero, one_mul, zero_mul, Nat.zero_div] at hs1
  have hH1' : motzkinAux R =
      X ^ 1 * Ring.inverse ((1 - X - 2 * X ^ 2) - X ^ (1 + 2) * motzkinShift R) := by
    rw [pow_one]; exact hH1_eq
  conv_lhs => rw [hM1_eq, show n + 3 = (n + 2) + 0 + 1 by omega, hs1, hH1',
    show n + 2 = n + 1 + 1 by omega]
  rw [hs2]; norm_num

/-- **Degree-bound sharpness witness over `ℤ`**: at `k = 0`, `U = Polynomial.X` (`deg U = 1 > k`),
and `G = 0`, `F := Ring.inverse (1 + X * U - X ^ 2 * G) = Ring.inverse (1 + X ^ 2)` has
`hankelDet F 2 0 = -1 ≠ 0 = hankelDet G 1 0`. -/
theorem hankelDet_one_add_X_sq_inv_two_int :
    let U : ℤ[X] := Polynomial.X
    let G : ℤ⟦X⟧ := 0
    let F : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 0 * Ring.inverse (1 + X * (U : ℤ⟦X⟧) - X ^ (0 + 2) * G)
    U.degree = 1 ∧ ¬ IsHFractionAdmissible (fun _ ↦ 0) (fun _ ↦ U) ∧
      hankelDet F 2 0 = -1 ∧ hankelDet G 1 0 = 0 ∧
      hankelDet F (1 + 0 + 1) 0 ≠ (-1 : ℤ) ^ (0 * (0 + 1) / 2) * hankelDet G 1 0 := by
  intro U G F
  set F0 : ℤ⟦X⟧ := Ring.inverse (1 + (X : ℤ⟦X⟧) ^ 2)
  have hF_eq : F = F0 := by dsimp [F, U, G, F0]; simp [pow_two]
  have hu : IsUnit (1 + (X : ℤ⟦X⟧) ^ 2) := by
    rw [isUnit_iff_constantCoeff, map_add, constantCoeff_one,
      constantCoeff_X_pow_of_pos (by omega), add_zero]
    exact isUnit_one
  have hmul : (1 + (X : ℤ⟦X⟧) ^ 2) * F0 = 1 := Ring.mul_inverse_cancel _ hu
  have hc0 : coeff 0 F0 = 1 := by
    have h0 := congrArg constantCoeff hmul
    rw [map_mul, map_add, constantCoeff_one, constantCoeff_X_pow_of_pos (by omega), add_zero,
      one_mul] at h0
    rwa [coeff_zero_eq_constantCoeff_apply]
  have hc1 : coeff 1 F0 = 0 := by
    have h1 := congrArg (coeff 1) hmul
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', ite_eq_right (by decide), add_zero] at h1
    simpa using h1
  have hc2 : coeff 2 F0 = -1 := by
    have h2 := congrArg (coeff 2) hmul
    rw [add_mul, one_mul, map_add, show (2 : ℕ) = 0 + 2 from rfl, coeff_X_pow_mul, hc0] at h2
    simp only [Nat.zero_add, coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at h2; omega
  have hdetF : hankelDet F 2 0 = -1 := by
    rw [hF_eq, hankelDet_two, zero_add, zero_add, hc0, hc1, hc2]; norm_num
  have hdetG : hankelDet G 1 0 = 0 := by simp [G]
  have hnot_adm : ¬ IsHFractionAdmissible (fun _ ↦ 0) (fun _ ↦ U) := fun hadm ↦ by
    have h0 := hadm 0 1 le_rfl; simp [U] at h0
  exact ⟨Polynomial.degree_X, hnot_adm, hdetF, hdetG, by
    rw [show 1 + 0 + 1 = 2 from rfl, hdetF, hdetG]; simp⟩

end CatalanMotzkinAndSharpness

end PowerSeries
