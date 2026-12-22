module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedAfeVerify
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.EulerMaclaurinZeta

/-!
# Sound Pure-`Nat` Euler–Maclaurin Verifier for Hardy's $Z$-Function

This module implements a pure-`Nat` fixed-point sign verifier for Hardy's $Z$-function $Z(t)$
via the order-3 Euler–Maclaurin formula (`EulerMaclaurinZeta`) for $13.5 \le t \le 100$,
reusing the kernel-verified lookup table `afeTab` from `FixedAfeVerify`, together with a (Lean with
standard axioms) soundness theorem.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.emSumAux`: accumulator for Dirichlet sum terms in `zetaEM3`.
- `Nat.ExplicitPrimeAbundancy.checkEmPoint`: point verifier for $Z(m / 1000)$.
- `Nat.ExplicitPrimeAbundancy.checkEmChunk`: batch verifier for Euler–Maclaurin sign points.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

/-! ### Pure-`Nat` Euler–Maclaurin Checker -/

/-- One signed Dirichlet summand in `emSumAux`. -/
def emTerm (m logn invSqrt : ℕ) (th : Bool × ℕ) : Bool × ℕ :=
  let cs := (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).1
  (cs.1, (cs.2 * invSqrt) / 1000000000)

/-- Non-tail-recursive accumulator for `N` Dirichlet terms in `zetaEM3`. -/
def emSumAux (m : ℕ) (th : Bool × ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | 0, _ => (0, 0)
  | _, [] => (0, 0)
  | N + 1, (_, logn, invSqrt) :: rest =>
    let restSum := emSumAux m th N rest
    let tm := emTerm m logn invSqrt th
    (cond tm.1 (restSum.1 + tm.2) restSum.1, cond tm.1 restSum.2 (restSum.2 + tm.2))

/-- Pure-`Nat` boundary combination and error-budget sign comparison taking `pn0`, `invSqrtN`,
and `csSn` opaquely. -/
def checkEmCore (m N : ℕ) (wantPos : Bool) (pn0 : ℕ × ℕ) (invSqrtN : ℕ)
    (csSn : (Bool × ℕ) × (Bool × ℕ)) : Bool :=
  let S := 1000000000
  let csN := csSn.1
  let snN := csSn.2
  let den4 := 4 * m * m + 1000000
  let sqrtN := N * invSqrtN
  let b2c := (2000000 * ((sqrtN * csN.2) / S)) / den4
  let p1 := cond csN.1 pn0.1 (pn0.1 + b2c)
  let n1 := cond csN.1 (pn0.2 + b2c) pn0.2
  let b2s := (4000 * m * ((sqrtN * snN.2) / S)) / den4
  let p2 := cond snN.1 (p1 + b2s) p1
  let n2 := cond snN.1 n1 (n1 + b2s)
  let b3 := (csN.2 * invSqrtN) / (2 * S)
  let p3 := cond csN.1 p2 (p2 + b3)
  let n3 := cond csN.1 (n2 + b3) n2
  let b4c := ((csN.2 * invSqrtN) / S) / (24 * N)
  let p4 := cond csN.1 (p3 + b4c) p3
  let n4 := cond csN.1 n3 (n3 + b4c)
  let b4s := (m * ((snN.2 * invSqrtN) / S)) / (12000 * N)
  let posSum := cond snN.1 p4 (p4 + b4s)
  let negSum := cond snN.1 (n4 + b4s) n4
  let thErr := 10 + ((200000 * S) / (m * m) + (3 * m) / 1000)
  let errPhase := (N + 3) * thErr
  let m3 := m + 3000
  let errT5 := 1 + (m3 * m3 * m3 * (1 + invSqrtN)) / (720000000000 * N * N * N)
  let m5 := m + 5000
  let errRem := 1 + (m5 ^ 5 * (1 + invSqrtN)) / (18000000000000000000 * N ^ 4)
  let errTot := (500 * N + 2000) + (errPhase + (errT5 + errRem))
  match wantPos with
  | true => Nat.blt (errTot + negSum) posSum
  | false => Nat.blt (errTot + posSum) negSum

/-- Pure-`Nat` sign certificate check for `hardyZ (m / 1000)` via `EulerMaclaurinZeta`. -/
def checkEmPoint (m N : ℕ) (wantPos : Bool) : Bool :=
  match Nat.ble 13500 m with
  | false => false
  | true =>
    match Nat.ble m 100000 with
    | false => false
    | true =>
      match Nat.ble 15 N with
      | false => false
      | true =>
        match Nat.ble N 80 with
        | false => false
        | true =>
          let th := thetaFix m
          let entN := getEntry (N - 1) afeTab
          checkEmCore m N wantPos (emSumAux m th N afeTab) entN.2.2
            (cosSinSigned (fxSignedSub th ((m * entN.2.1) / 1000)))

/-- Batch checker for a list of Euler–Maclaurin sign-change points `(m, N, wantPos)`. -/
def checkEmChunk : List (ℕ × ℕ × Bool) → Bool
  | [] => true
  | (m, N, wantPos) :: rest =>
    match checkEmPoint m N wantPos with
    | true => checkEmChunk rest
    | false => false

/-- Empty EM chunk trivially passes. -/
@[simp] theorem checkEmChunk_nil : checkEmChunk [] = true := rfl


private lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Real.cos_sub_cos x y
  rw [h, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by norm_num)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

private lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Real.sin_sub_sin x y
  rw [h, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

/-! ### Soundness of the Euler–Maclaurin Verifier -/

private lemma emTerm_re (t θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (Complex.exp ((θ : ℂ) * I) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))).re =
      Real.cos (θ - t * Real.log n) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
    ← Complex.exp_add]
  have harg : (θ : ℂ) * I + (Real.log n : ℂ) * -((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) + ((θ - t * Real.log n : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp <;> ring
  rw [harg, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero,
    show -(1 / 2 : ℝ) * Real.log n = -(Real.log n / 2) by ring, Real.exp_neg,
    show Real.exp (Real.log n / 2) = Real.sqrt n by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, one_div],
    inv_mul_eq_div]

private lemma cond_sub_step (p q : ℕ) (b : Bool) (m : ℕ) :
    (((cond b (p + m) p : ℕ) : ℝ) - ((cond b q (q + m) : ℕ) : ℝ)) / 1000000000 =
      ((p : ℝ) - (q : ℝ)) / 1000000000 + fxVal (b, m) := by
  cases b <;> simp [fxVal_true, fxVal_false] <;> ring

private lemma cond_sub_step_neg (p q : ℕ) (b : Bool) (m : ℕ) :
    (((cond b p (p + m) : ℕ) : ℝ) - ((cond b (q + m) q : ℕ) : ℝ)) / 1000000000 =
      ((p : ℝ) - (q : ℝ)) / 1000000000 + fxVal (!b, m) := by
  cases b <;> simp [fxVal_true, fxVal_false] <;> ring

private lemma fxVal_scale_err (b : Bool) (y a : ℕ) (c e : ℝ)
    (h : |(y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)| ≤ e) :
    |fxVal (b, y) - c * fxVal (b, a)| ≤ e := by
  cases b <;> simp only [fxVal_true, fxVal_false]
  · rw [show -((y : ℝ) / 1000000000) - c * -((a : ℝ) / 1000000000) =
        -((y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)) by ring, abs_neg]
    exact h
  · exact h

private lemma fxVal_neg_scale_err (b : Bool) (y a : ℕ) (c e : ℝ)
    (h : |(y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)| ≤ e) :
    |fxVal (!b, y) - (-c) * fxVal (b, a)| ≤ e := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, fxVal_true, fxVal_false]
  · rw [show (y : ℝ) / 1000000000 - -c * -((a : ℝ) / 1000000000) =
        (y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000) by ring]
    exact h
  · rw [show -((y : ℝ) / 1000000000) - -c * ((a : ℝ) / 1000000000) =
        -((y : ℝ) / 1000000000 - c * ((a : ℝ) / 1000000000)) by ring, abs_neg]
    exact h

private lemma emTerm_sound {m n c4 logn invSqrt : ℕ} {th : Bool × ℕ}
    (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 100000) (hth_mag : th.2 ≤ 6000000000000)
    (hn1 : 1 ≤ n) (hn80 : n ≤ 80) (hv : afeEntryValid n (c4, logn, invSqrt)) :
    |fxVal (emTerm m logn invSqrt th) -
        Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log n) / Real.sqrt n| ≤
      500 / 1000000000 := by
  have ⟨hinv_le, hinv_err, _, hlog_err, hlog_le, _⟩ := afeEntryValid_props hn1 hn80 hv
  set t : ℝ := (m : ℝ) / 1000
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 100 := by dsimp [t]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
  have hang_mag : (fxSignedSub th ((m * logn) / 1000)).2 ≤ 20000000000000 := by
    have htlog_le : (m * logn) / 1000 ≤ 1000000000000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
    have hsub := fxSignedSub_mag_le th ((m * logn) / 1000)
    omega
  have hang_err : |fxVal (fxSignedSub th ((m * logn) / 1000)) -
      (fxVal th - t * Real.log n)| ≤ 201 / 1000000000 := by
    rw [fxVal_fxSignedSub,
      show fxVal th - (((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 - (fxVal th - t * Real.log n) =
        -((((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 - t * Real.log n) by ring, abs_neg]
    have hdiv := abs_natDiv_scale_le (a := m * logn) (b := 1000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |(((m * logn) / 1000 : ℕ) : ℝ) / 1000000000 -
        t * ((logn : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
      have : ((m * logn : ℕ) : ℝ) / (1000 : ℕ) / 1000000000 =
          t * ((logn : ℝ) / 1000000000) := by dsimp [t]; push_cast; ring
      rwa [this] at hdiv
    have hmul : |t * ((logn : ℝ) / 1000000000) - t * Real.log n| ≤ 200 / 1000000000 := by
      rw [← mul_sub, abs_mul, abs_of_pos ht_pos]
      calc _ ≤ 100 * (2 / 1000000000) :=
            _root_.mul_le_mul ht_le hlog_err (abs_nonneg _) (by norm_num)
        _ = 200 / 1000000000 := by norm_num
    exact (abs_sub_le _ (t * ((logn : ℝ) / 1000000000)) _).trans (by linarith)
  have hcs_err : |fxVal (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).1 -
      Real.cos (fxVal th - t * Real.log n)| ≤ 246 / 1000000000 := by
    have h1 := (abs_cos_sub_le (fxVal (fxSignedSub th ((m * logn) / 1000)))
      (fxVal th - t * Real.log n)).trans hang_err
    have h2 := (cosSinSigned_sound hang_mag).1
    exact (abs_sub_le _ (Real.cos (fxVal (fxSignedSub th ((m * logn) / 1000)))) _).trans
      (by linarith)
  have hinv_r1 : |(invSqrt : ℝ) / 1000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hinv_le
  dsimp only [emTerm]
  have h := signed_mul_err
    (s := (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).1.1)
    (a := (cosSinSigned (fxSignedSub th ((m * logn) / 1000))).1.2)
    (b := invSqrt)
    (A := Real.cos (fxVal th - t * Real.log n)) (B := 1 / Real.sqrt n) (C := 1) (D := 1)
    (Real.abs_cos_le_one _) hinv_r1 hcs_err hinv_err
  rw [mul_one_div] at h
  exact h.trans (by linarith)

private lemma emSumAux_step_bound {restSum : ℕ × ℕ} {tm : Bool × ℕ}
    {sRest sTerm err : ℝ} {N : ℕ}
    (hrec : |((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest| ≤ (N : ℝ) * err)
    (hterm : |fxVal tm - sTerm| ≤ err) :
    let pn := (cond tm.1 (restSum.1 + tm.2) restSum.1, cond tm.1 restSum.2 (restSum.2 + tm.2))
    |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 - (sTerm + sRest)| ≤ ((N + 1 : ℕ) : ℝ) * err := by
  dsimp only
  rw [cond_sub_step restSum.1 restSum.2 tm.1 tm.2,
    show (((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 + fxVal (tm.1, tm.2)) -
        (sTerm + sRest) =
      (((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest) + (fxVal tm - sTerm) by
      cases tm; ring]
  calc |(((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest) + (fxVal tm - sTerm)|
      ≤ |((restSum.1 : ℝ) - (restSum.2 : ℝ)) / 1000000000 - sRest| +
        |fxVal tm - sTerm| := abs_add_le _ _
    _ ≤ (N : ℝ) * err + err := _root_.add_le_add hrec hterm
    _ = ((N + 1 : ℕ) : ℝ) * err := by push_cast; ring

private lemma emSumAux_sound {m : ℕ} {th : Bool × ℕ}
    (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 100000) (hth_mag : th.2 ≤ 6000000000000) :
    ∀ (N n : ℕ) (tab : List (ℕ × ℕ × ℕ)),
      1 ≤ n → n + N ≤ 81 → N ≤ tab.length → checkAfeTabAux n tab = true →
      let pn := emSumAux m th N tab
      |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
          ∑ k ∈ Finset.Ico n (n + N),
            Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log k) / Real.sqrt k| ≤
        (N : ℝ) * (500 / 1000000000) := by
  intro N
  induction N with
  | zero => intro n tab _ _ _ _; simp [emSumAux]
  | succ N ih =>
    intro n tab hn1 hn81 hlen htab
    cases tab with
    | nil => simp at hlen
    | cons e rest =>
      rcases e with ⟨c4, logn, invSqrt⟩
      have ⟨hv, hrest⟩ := checkAfeTabAux_cons htab
      have hrec := ih (n + 1) rest (by omega) (by omega) (by simpa using hlen) hrest
      have hterm := emTerm_sound hm_lo hm_hi hth_mag hn1 (by omega) hv
      have hsum_split : ∑ k ∈ Finset.Ico n (n + (N + 1)),
            Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log k) / Real.sqrt k =
          Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log n) / Real.sqrt n +
            ∑ k ∈ Finset.Ico (n + 1) (n + 1 + N),
              Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log k) / Real.sqrt k := by
        rw [show n + (N + 1) = n + 1 + N by omega,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + 1 + N)]
      dsimp only [emSumAux]
      rw [hsum_split]
      exact emSumAux_step_bound hrec hterm

private lemma emBoundary_re (t θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let ψ : ℝ := θ - t * Real.log N
    (Complex.exp ((θ : ℂ) * I) * ((N : ℂ) ^ (1 - s) / (s - 1))).re =
        Real.sqrt N / (1 / 4 + t ^ 2) * (-(1 / 2 : ℝ) * Real.cos ψ + t * Real.sin ψ) ∧
    (Complex.exp ((θ : ℂ) * I) * (-(1 / 2 : ℂ) * (N : ℂ) ^ (-s))).re =
        -(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N ∧
    (Complex.exp ((θ : ℂ) * I) * ((s / 12) * (N : ℂ) ^ (-s - 1))).re =
        (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ - t * Real.sin ψ) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqN : Real.exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, div_eq_mul_inv, one_div]
  have hpow_m : Complex.exp ((θ : ℂ) * I) * (N : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ((1 / Real.sqrt N : ℝ) : ℂ) * Complex.exp (((θ - t * Real.log N : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hN0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le,
      ← Complex.exp_add, show (θ : ℂ) * I + (Real.log N : ℂ) * -((1 / 2 : ℂ) + (t : ℂ) * I) =
        ((-(Real.log N / 2) : ℝ) : ℂ) + ((θ - t * Real.log N : ℝ) : ℂ) * I by
          apply Complex.ext <;> simp <;> ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, hsqN, one_div]
  have hpow_p : Complex.exp ((θ : ℂ) * I) * (N : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ((Real.sqrt N : ℝ) : ℂ) * Complex.exp (((θ - t * Real.log N : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hN0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le,
      ← Complex.exp_add, show (θ : ℂ) * I + (Real.log N : ℂ) * (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        (((Real.log N / 2 : ℝ) : ℂ)) + ((θ - t * Real.log N : ℝ) : ℂ) * I by
          apply Complex.ext <;> simp <;> ring,
      Complex.exp_add, ← Complex.ofReal_exp, hsqN]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, hpow_p]
    have hden : (1 / 2 : ℂ) + (t : ℂ) * I - 1 = (-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    have hinv : ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ =
        ((-(1 / 2 : ℝ) / (1 / 4 + t ^ 2) : ℝ) : ℂ) + ((-(t / (1 / 4 + t ^ 2)) : ℝ) : ℂ) * I := by
      have hd : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
      apply inv_eq_of_mul_eq_one_right
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] <;>
        field_simp [hd] <;> ring
    rw [hden, div_eq_mul_inv, hinv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
    ring
  · rw [mul_left_comm, hpow_m]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · have hpow_m1 : (N : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 1) =
        (N : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * (N : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_neg_one]
    rw [hpow_m1, show Complex.exp ((θ : ℂ) * I) * ((((1 / 2 : ℂ) + (t : ℂ) * I) / 12) *
          ((N : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * (N : ℂ)⁻¹)) =
        ((((1 / 2 : ℂ) + (t : ℂ) * I) / 12) * (N : ℂ)⁻¹) *
          (Complex.exp ((θ : ℂ) * I) * (N : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) by ring,
      hpow_m, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
    field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
    ring

private lemma norm_zetaEM3_le {N : ℕ} (hN15 : 15 ≤ N) (hN80 : N ≤ 80)
    {t : ℝ} (ht_lo : 135 / 10 ≤ t) (ht_hi : t ≤ 100) :
    ‖zetaEM3 N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ (N : ℝ) + 3 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : (15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN15
  have hN_le : (N : ℝ) ≤ 80 := by exact_mod_cast hN80
  have hsqN : Real.sqrt N ≤ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs_le : ∀ k : ℝ, 0 ≤ k → ‖s + (k : ℂ)‖ ≤ t + k + 1 := by
    intro k hk
    have hsq : ‖s + (k : ℂ)‖ ^ 2 ≤ (t + k + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (s + (k : ℂ)).re = 1 / 2 + k := by simp [s]
      have him : (s + (k : ℂ)).im = t := by simp [s]
      rw [hre, him]; nlinarith
    nlinarith [norm_nonneg (s + (k : ℂ))]
  have hb0 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hle1 : ∀ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Complex.norm_natCast_cpow_of_pos hn1]
      have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
      rw [hre, Real.rpow_neg (Nat.cast_nonneg n)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (N : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; simp
  have hb1 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hN1,
      show (1 - s).re = 1 / 2 by simp [s]; norm_num, ← Real.sqrt_eq_rpow]
    have hden : t ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = t := by simp [s]
      rw [him, abs_of_pos (by linarith)] at this; exact this
    rw [div_le_one (by linarith)]; linarith
  have hb2 : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_natCast_cpow_of_pos hN1,
      show (-s).re = -(1 / 2 : ℝ) by simp [s], Real.rpow_neg hN_pos.le]
    have : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
    linarith
  have hb3 : ‖(s / 12) * (N : ℂ) ^ (-s - 1)‖ ≤ 3 / 5 := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_natCast_cpow_of_pos hN1,
      show (-s - 1).re = -(3 / 2 : ℝ) by simp [s]; norm_num, Real.rpow_neg hN_pos.le]
    have hs0 : ‖s‖ ≤ 101 := by simpa using hs_le 0 le_rfl |>.trans (by linarith)
    have hN32 : (15 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      have : (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by linarith : (1 : ℝ) ≤ N) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
    have hinv : ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 1 / 15 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN32
    calc (‖s‖ / 12) * ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ (101 / 12) * (1 / 15) :=
          _root_.mul_le_mul (by linarith) hinv (by positivity) (by norm_num)
      _ ≤ 3 / 5 := by norm_num
  have hb4 : ‖(s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast_cpow_of_pos hN1,
      show (-s - 3).re = -(7 / 2 : ℝ) by simp [s]; norm_num, Real.rpow_neg hN_pos.le]
    have hs0 : ‖s‖ ≤ 101 := by simpa using hs_le 0 le_rfl |>.trans (by linarith)
    have hs1 : ‖s + 1‖ ≤ 102 := by simpa using hs_le 1 (by norm_num) |>.trans (by linarith)
    have hs2 : ‖s + 2‖ ≤ 103 := by simpa using hs_le 2 (by norm_num) |>.trans (by linarith)
    have hN72 : (3375 : ℝ) ≤ (N : ℝ) ^ (7 / 2 : ℝ) := by
      have h1 : (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (7 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
      calc (3375 : ℝ) = 15 ^ 3 := by norm_num
        _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN_ge 3
        _ ≤ (N : ℝ) ^ (7 / 2 : ℝ) := h1
    have hinv : ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤ 1 / 3375 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN72
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 101 * 102 * 103 :=
      _root_.mul_le_mul (_root_.mul_le_mul hs0 hs1 (norm_nonneg _) (by norm_num))
        hs2 (norm_nonneg _) (by norm_num)
    calc (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 720) * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹
        ≤ (101 * 102 * 103 / 720) * (1 / 3375) :=
          _root_.mul_le_mul (by linarith) hinv (by positivity) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  rw [zetaEM3_def]
  have h1 := norm_sub_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1))
      ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))
  have h2 := norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) ((s / 12) * (N : ℂ) ^ (-s - 1))
  have h3 := norm_sub_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1))
      ((1 / 2 : ℂ) * (N : ℂ) ^ (-s))
  have h4 := norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))
  linarith

private lemma emBoundary_err {m N invSqrtN : ℕ} {th : Bool × ℕ}
    {csSn : (Bool × ℕ) × (Bool × ℕ)}
    (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 100000) (hN15 : 15 ≤ N) (hN80 : N ≤ 80)
    (hinv_le : invSqrtN ≤ 1000000000)
    (hinv_err : |((invSqrtN : ℕ) : ℝ) / 1000000000 - 1 / Real.sqrt N| ≤ 1 / 1000000000)
    (hcosN_err : |fxVal csSn.1 - Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log N)| ≤
      246 / 1000000000)
    (hsinN_err : |fxVal csSn.2 - Real.sin (fxVal th - ((m : ℝ) / 1000) * Real.log N)| ≤
      246 / 1000000000) :
    let S := 1000000000
    let sqrtN := N * invSqrtN
    let den4 := 4 * m * m + 1000000
    let b2c := (2000000 * ((sqrtN * csSn.1.2) / S)) / den4
    let b2s := (4000 * m * ((sqrtN * csSn.2.2) / S)) / den4
    let b3 := (csSn.1.2 * invSqrtN) / (2 * S)
    let b4c := ((csSn.1.2 * invSqrtN) / S) / (24 * N)
    let b4s := (m * ((csSn.2.2 * invSqrtN) / S)) / (12000 * N)
    let t : ℝ := (m : ℝ) / 1000
    let ψ : ℝ := fxVal th - t * Real.log N
    |fxVal (!csSn.1.1, b2c) - (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2))| ≤
        50 / 1000000000 ∧
    |fxVal (csSn.2.1, b2s) - (t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2))| ≤
        250 / 1000000000 ∧
    |fxVal (!csSn.1.1, b3) - (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N)| ≤
        250 / 1000000000 ∧
    |fxVal (csSn.1.1, b4c) -
        (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ)| ≤
        250 / 1000000000 ∧
    |fxVal (!csSn.2.1, b4s) -
        (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ))| ≤
        250 / 1000000000 := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  set S : ℕ := 1000000000
  set t : ℝ := (m : ℝ) / 1000
  have ht_lo : 135 / 10 ≤ t := by
    have hm_r : (13500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    dsimp [t]; linarith
  have ht_hi : t ≤ 100 := by
    dsimp [t]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
  have ht_pos : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : (15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN15
  have hN_le : (N : ℝ) ≤ 80 := by exact_mod_cast hN80
  set csN := csSn.1
  set snN := csSn.2
  set ψ : ℝ := fxVal th - t * Real.log N
  have hinv_r1 : |(invSqrtN : ℝ) / 1000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hinv_le
  set sqrtN := N * invSqrtN
  have hsqrtN_err : |(sqrtN : ℝ) / 1000000000 - Real.sqrt N| ≤ 80 / 1000000000 := by
    have hrew : (sqrtN : ℝ) / 1000000000 - Real.sqrt N =
        (N : ℝ) * ((invSqrtN : ℝ) / 1000000000 - 1 / Real.sqrt N) := by
      dsimp [sqrtN]; push_cast
      have hsq : (N : ℝ) / Real.sqrt N = Real.sqrt N := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
      rw [mul_sub, mul_one_div, hsq]; ring
    rw [hrew, abs_mul, abs_of_pos hN_pos]
    calc _ ≤ 80 * (1 / 1000000000) :=
          _root_.mul_le_mul hN_le hinv_err (abs_nonneg _) (by norm_num)
      _ = 80 / 1000000000 := by ring
  have hsqrtN_ub : |(sqrtN : ℝ) / 1000000000| ≤ 9 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (sqrtN : ℝ) / 1000000000 ≤ Real.sqrt N + 80 / 1000000000 := by
      linarith [(abs_le.mp hsqrtN_err).2]
    have hsq895 : Real.sqrt N ≤ 895 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  set den4 := 4 * m * m + 1000000
  have hden4_r : (den4 : ℝ) = 4000000 * (1 / 4 + t ^ 2) := by
    dsimp [den4, t]; push_cast; ring
  have hden4_ge : (180 : ℝ) ≤ 1 / 4 + t ^ 2 := by nlinarith only [ht_lo]
  -- Boundary term 2c: -1/2 * sqrt N * cos ψ / (1/4 + t^2)
  set b2c := (2000000 * ((sqrtN * csN.2) / S)) / den4
  have hb2c : |fxVal (!csN.1, b2c) -
      (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2))| ≤
      50 / 1000000000 := by
    have hm1 := signed_mul_err (s := csN.1) (a := csN.2) (b := sqrtN)
      (A := Real.cos ψ) (B := Real.sqrt N) (C := 1) (D := 9)
      (Real.abs_cos_le_one _) hsqrtN_ub hcosN_err hsqrtN_err
    rw [Nat.mul_comm csN.2 sqrtN] at hm1
    have hdiv := abs_natDiv_scale_le (a := 2000000 * ((sqrtN * csN.2) / S)) (b := den4)
      (by positivity) (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |fxVal (!csN.1, b2c) -
        (-(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2))| ≤
        1 / 1000000000 := by
      have hrew : ((2000000 * ((sqrtN * csN.2) / S) : ℕ) : ℝ) / (den4 : ℝ) / 1000000000 =
          ((1 / 2 : ℝ) / (1 / 4 + t ^ 2)) *
            ((((sqrtN * csN.2) / S : ℕ) : ℝ) / 1000000000) := by
        rw [hden4_r]; push_cast
        have hne : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew] at hdiv
      have hsc := fxVal_neg_scale_err csN.1 b2c ((sqrtN * csN.2) / S)
        ((1 / 2 : ℝ) / (1 / 4 + t ^ 2)) (1 / 1000000000) hdiv
      have hrew2 : -((1 / 2 : ℝ) / (1 / 4 + t ^ 2)) *
            fxVal (csN.1, (sqrtN * csN.2) / S) =
          -(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2) := by ring
      rwa [hrew2] at hsc
    have hdiff : |-(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2) -
        (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2))| ≤
        49 / 1000000000 := by
      rw [show -(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2) -
            (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2)) =
          -((1 / 2 : ℝ) * (fxVal (csN.1, (sqrtN * csN.2) / S) -
            Real.cos ψ * Real.sqrt N) / (1 / 4 + t ^ 2)) by ring,
        abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 + t ^ 2)]
      calc _ ≤ (1 / 2 * (9 * (246 / 1000000000) + 1 * (80 / 1000000000) + 1 / 1000000000)) /
            180 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm1 (by norm_num))
            (by norm_num) hden4_ge
        _ ≤ 49 / 1000000000 := by norm_num
    have hsp : fxVal (!csN.1, b2c) -
          (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2)) =
        (fxVal (!csN.1, b2c) -
          (-(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2))) +
        (-(1 / 2 : ℝ) * fxVal (csN.1, (sqrtN * csN.2) / S) / (1 / 4 + t ^ 2) -
          (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2))) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  -- Boundary term 2s: t * sqrt N * sin ψ / (1/4 + t^2)
  set b2s := (4000 * m * ((sqrtN * snN.2) / S)) / den4
  have hb2s : |fxVal (snN.1, b2s) -
      (t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2))| ≤ 250 / 1000000000 := by
    have hm1 := signed_mul_err (s := snN.1) (a := snN.2) (b := sqrtN)
      (A := Real.sin ψ) (B := Real.sqrt N) (C := 1) (D := 9)
      (Real.abs_sin_le_one _) hsqrtN_ub hsinN_err hsqrtN_err
    rw [Nat.mul_comm snN.2 sqrtN] at hm1
    have hdiv := abs_natDiv_scale_le (a := 4000 * m * ((sqrtN * snN.2) / S)) (b := den4)
      (by positivity) (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |fxVal (snN.1, b2s) -
        t * fxVal (snN.1, (sqrtN * snN.2) / S) / (1 / 4 + t ^ 2)| ≤ 1 / 1000000000 := by
      have hrew : ((4000 * m * ((sqrtN * snN.2) / S) : ℕ) : ℝ) / (den4 : ℝ) / 1000000000 =
          (t / (1 / 4 + t ^ 2)) * ((((sqrtN * snN.2) / S : ℕ) : ℝ) / 1000000000) := by
        rw [hden4_r]; dsimp [t]; push_cast
        have hne : (1 / 4 : ℝ) + ((m : ℝ) / 1000) ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew] at hdiv
      have hsc := fxVal_scale_err snN.1 b2s ((sqrtN * snN.2) / S)
        (t / (1 / 4 + t ^ 2)) (1 / 1000000000) hdiv
      rwa [div_mul_eq_mul_div] at hsc
    have hdiff : |t * fxVal (snN.1, (sqrtN * snN.2) / S) / (1 / 4 + t ^ 2) -
        t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2)| ≤ 249 / 1000000000 := by
      rw [show t * fxVal (snN.1, (sqrtN * snN.2) / S) / (1 / 4 + t ^ 2) -
            t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2) =
          (t / (1 / 4 + t ^ 2)) *
            (fxVal (snN.1, (sqrtN * snN.2) / S) - Real.sin ψ * Real.sqrt N) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < t / (1 / 4 + t ^ 2))]
      have ht_rat : t / (1 / 4 + t ^ 2) ≤ 1 / 13 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [ht_lo]
      calc _ ≤ (1 / 13) *
            (9 * (246 / 1000000000) + 1 * (80 / 1000000000) + 1 / 1000000000) :=
          _root_.mul_le_mul ht_rat hm1 (abs_nonneg _) (by norm_num)
        _ ≤ 249 / 1000000000 := by norm_num
    have hsp : fxVal (snN.1, b2s) - t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2) =
        (fxVal (snN.1, b2s) - t * fxVal (snN.1, (sqrtN * snN.2) / S) / (1 / 4 + t ^ 2)) +
        (t * fxVal (snN.1, (sqrtN * snN.2) / S) / (1 / 4 + t ^ 2) -
          t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2)) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  -- Boundary term 3: -1/2 * cos ψ / sqrt N
  set b3 := (csN.2 * invSqrtN) / (2 * S)
  have hb3 : |fxVal (!csN.1, b3) - (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N)| ≤
      250 / 1000000000 := by
    have hm1 := signed_mul_err (s := csN.1) (a := csN.2) (b := invSqrtN)
      (A := Real.cos ψ) (B := 1 / Real.sqrt N) (C := 1) (D := 1)
      (Real.abs_cos_le_one _) hinv_r1 hcosN_err hinv_err
    rw [mul_one_div] at hm1
    have hdiv := abs_natDiv_scale_le (a := (csN.2 * invSqrtN) / S) (b := 2) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hb3_eq : b3 = ((csN.2 * invSqrtN) / S) / 2 := by
      dsimp [b3]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm S 2]
    have hdiv' : |fxVal (!csN.1, b3) -
        (-(1 / 2 : ℝ) * fxVal (csN.1, (csN.2 * invSqrtN) / S))| ≤ 1 / 1000000000 := by
      rw [hb3_eq]
      have hrew : ((((csN.2 * invSqrtN) / S : ℕ) : ℝ) / (2 : ℕ)) / 1000000000 =
          (1 / 2 : ℝ) * ((((csN.2 * invSqrtN) / S : ℕ) : ℝ) / 1000000000) := by
        push_cast; ring
      rw [hrew] at hdiv
      exact fxVal_neg_scale_err csN.1 (((csN.2 * invSqrtN) / S) / 2)
        ((csN.2 * invSqrtN) / S) (1 / 2) (1 / 1000000000) hdiv
    have hdiff : |-(1 / 2 : ℝ) * fxVal (csN.1, (csN.2 * invSqrtN) / S) -
        (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N)| ≤ 249 / 1000000000 := by
      rw [show -(1 / 2 : ℝ) * fxVal (csN.1, (csN.2 * invSqrtN) / S) -
            (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N) =
          -(1 / 2 : ℝ) * (fxVal (csN.1, (csN.2 * invSqrtN) / S) -
            Real.cos ψ / Real.sqrt N) by ring, abs_mul]
      norm_num; linarith
    have hsp : fxVal (!csN.1, b3) - (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N) =
        (fxVal (!csN.1, b3) - -(1 / 2 : ℝ) * fxVal (csN.1, (csN.2 * invSqrtN) / S)) +
        (-(1 / 2 : ℝ) * fxVal (csN.1, (csN.2 * invSqrtN) / S) -
          -(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  -- Boundary term 4c: (1 / (24 * N * sqrt N)) * cos ψ
  set b4c := ((csN.2 * invSqrtN) / S) / (24 * N)
  have hb4c : |fxVal (csN.1, b4c) -
      (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ)| ≤
      250 / 1000000000 := by
    have hm1 := signed_mul_err (s := csN.1) (a := csN.2) (b := invSqrtN)
      (A := Real.cos ψ) (B := 1 / Real.sqrt N) (C := 1) (D := 1)
      (Real.abs_cos_le_one _) hinv_r1 hcosN_err hinv_err
    rw [mul_one_div] at hm1
    have hdiv := abs_natDiv_scale_le (a := (csN.2 * invSqrtN) / S) (b := 24 * N)
      (by positivity) (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |fxVal (csN.1, b4c) -
        fxVal (csN.1, (csN.2 * invSqrtN) / S) / (24 * (N : ℝ))| ≤ 1 / 1000000000 := by
      have hrew : ((((csN.2 * invSqrtN) / S : ℕ) : ℝ) / ((24 * N : ℕ) : ℝ)) / 1000000000 =
          (1 / (24 * (N : ℝ))) * ((((csN.2 * invSqrtN) / S : ℕ) : ℝ) / 1000000000) := by
        push_cast; ring
      rw [hrew] at hdiv
      have hsc := fxVal_scale_err csN.1 b4c ((csN.2 * invSqrtN) / S)
        (1 / (24 * (N : ℝ))) (1 / 1000000000) hdiv
      rwa [one_div_mul_eq_div] at hsc
    have hdiff : |fxVal (csN.1, (csN.2 * invSqrtN) / S) / (24 * (N : ℝ)) -
        (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ)| ≤
        249 / 1000000000 := by
      rw [show fxVal (csN.1, (csN.2 * invSqrtN) / S) / (24 * (N : ℝ)) -
            (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ) =
          (fxVal (csN.1, (csN.2 * invSqrtN) / S) - Real.cos ψ / Real.sqrt N) /
            (24 * (N : ℝ)) by ring,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * (N : ℝ))]
      calc _ ≤ ((246 : ℝ) / 1000000000 + 1 / 1000000000 + 1 / 1000000000) / 1 :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
        _ ≤ 249 / 1000000000 := by norm_num
    have hsp : fxVal (csN.1, b4c) -
          (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ) =
        (fxVal (csN.1, b4c) - fxVal (csN.1, (csN.2 * invSqrtN) / S) / (24 * (N : ℝ))) +
        (fxVal (csN.1, (csN.2 * invSqrtN) / S) / (24 * (N : ℝ)) -
          (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ)) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  -- Boundary term 4s: -(t / (12 * N * sqrt N)) * sin ψ
  set b4s := (m * ((snN.2 * invSqrtN) / S)) / (12000 * N)
  have hb4s : |fxVal (!snN.1, b4s) -
      (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ))| ≤
      250 / 1000000000 := by
    have hm1 := signed_mul_err (s := snN.1) (a := snN.2) (b := invSqrtN)
      (A := Real.sin ψ) (B := 1 / Real.sqrt N) (C := 1) (D := 1)
      (Real.abs_sin_le_one _) hinv_r1 hsinN_err hinv_err
    rw [mul_one_div] at hm1
    have hdiv := abs_natDiv_scale_le (a := m * ((snN.2 * invSqrtN) / S)) (b := 12000 * N)
      (by positivity) (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |fxVal (!snN.1, b4s) -
        (-(t / (12 * (N : ℝ))) * fxVal (snN.1, (snN.2 * invSqrtN) / S))| ≤
        1 / 1000000000 := by
      have hrew : ((m * ((snN.2 * invSqrtN) / S) : ℕ) : ℝ) / ((12000 * N : ℕ) : ℝ) /
            1000000000 =
          (t / (12 * (N : ℝ))) * ((((snN.2 * invSqrtN) / S : ℕ) : ℝ) / 1000000000) := by
        dsimp [t]; push_cast; ring
      rw [hrew] at hdiv
      exact fxVal_neg_scale_err snN.1 b4s ((snN.2 * invSqrtN) / S)
        (t / (12 * (N : ℝ))) (1 / 1000000000) hdiv
    have hdiff : |-(t / (12 * (N : ℝ))) * fxVal (snN.1, (snN.2 * invSqrtN) / S) -
        (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ))| ≤
        249 / 1000000000 := by
      rw [show -(t / (12 * (N : ℝ))) * fxVal (snN.1, (snN.2 * invSqrtN) / S) -
            (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ)) =
          -(t / (12 * (N : ℝ))) *
            (fxVal (snN.1, (snN.2 * invSqrtN) / S) - Real.sin ψ / Real.sqrt N) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity : 0 < t / (12 * (N : ℝ)))]
      have ht12N : t / (12 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc _ ≤ 1 * (1 * (246 / 1000000000) + 1 * (1 / 1000000000) + 1 / 1000000000) :=
            _root_.mul_le_mul ht12N hm1 (abs_nonneg _) zero_le_one
        _ ≤ 249 / 1000000000 := by norm_num
    have hsp : fxVal (!snN.1, b4s) -
          (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ)) =
        (fxVal (!snN.1, b4s) -
          -(t / (12 * (N : ℝ))) * fxVal (snN.1, (snN.2 * invSqrtN) / S)) +
        (-(t / (12 * (N : ℝ))) * fxVal (snN.1, (snN.2 * invSqrtN) / S) -
          (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ))) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hb2c, hb2s, hb3, hb4c, hb4s⟩

private lemma emTail_bounds {m N invSqrtN : ℕ} {th : Bool × ℕ}
    (hm_lo : 13500 ≤ m) (hN1 : 1 ≤ N)
    (hinv_hi : 1 / Real.sqrt N ≤ ((invSqrtN + 1 : ℕ) : ℝ) / 1000000000) :
    let t : ℝ := (m : ℝ) / 1000
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    |(Complex.exp ((fxVal th : ℂ) * I) *
        ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))).re| ≤
      (((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1) /
        (720000000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 ∧
    (‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ *
      ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(7 / 2 : ℂ) + (t : ℂ) * I‖ *
      ‖(9 / 2 : ℂ) + (t : ℂ) * I‖) / (18000 * (N : ℝ) ^ (9 / 2 : ℝ)) ≤
      (((m + 5000) ^ 5 * (invSqrtN + 1) / (18000000000000000000 * N ^ 4) + 1 : ℕ) : ℝ) /
        1000000000 := by
  intro t s
  have ht_lo : 135 / 10 ≤ t := by
    have hm_r : (13500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hnorm_sk : ∀ k : ℝ, 0 ≤ k → ‖((1 / 2 + k : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ t + k + 1 := by
    intro k hk
    have hsq : ‖((1 / 2 + k : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2 ≤ (t + k + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith only [ht_lo, hk]
    nlinarith only [hsq, norm_nonneg (((1 / 2 + k : ℝ) : ℂ) + (t : ℂ) * I), ht_lo, hk]
  have ht5_bd : |(Complex.exp ((fxVal th : ℂ) * I) *
      ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))).re| ≤
      (((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1) /
        (720000000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_div,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast_cpow_of_pos hN1,
      show (-s - 3).re = -(7 / 2 : ℝ) by simp [s]; norm_num, Real.rpow_neg hN_pos.le,
      show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hN_pos,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have h0 : ‖s‖ ≤ t + 3 := by
      have := hnorm_sk 0 le_rfl; simpa [s] using this.trans (by linarith)
    have h1' : ‖s + 1‖ ≤ t + 3 := by
      have := hnorm_sk 1 (by norm_num)
      have heq : ((1 / 2 + 1 : ℝ) : ℂ) + (t : ℂ) * I = s + 1 := by
        dsimp [s]; push_cast; ring
      rw [heq] at this; linarith
    have h2' : ‖s + 2‖ ≤ t + 3 := by
      have := hnorm_sk 2 (by norm_num)
      have heq : ((1 / 2 + 2 : ℝ) : ℂ) + (t : ℂ) * I = s + 2 := by
        dsimp [s]; push_cast; ring
      rw [heq] at this; linarith
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (t + 3) ^ 3 := by
      have hp2 := _root_.mul_le_mul h0 h1' (norm_nonneg _) (by positivity)
      have hp3 := _root_.mul_le_mul hp2 h2' (norm_nonneg _) (by positivity)
      linarith [show (t + 3) * (t + 3) * (t + 3) = (t + 3) ^ 3 by ring]
    have hd := real_div_sub_natDiv_lt_one
      ((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1))
      (720000000000 * N * N * N) (by positivity)
    calc (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 720) * ((N : ℝ) ^ 3 * Real.sqrt N)⁻¹
        = (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / (720 * (N : ℝ) ^ 3)) * (1 / Real.sqrt N) := by
            rw [mul_inv]; ring
      _ ≤ ((t + 3) ^ 3 / (720 * (N : ℝ) ^ 3)) *
            (((invSqrtN + 1 : ℕ) : ℝ) / 1000000000) :=
            _root_.mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity))
              hinv_hi (by positivity) (by positivity)
      _ = ((((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1) : ℕ) : ℝ) /
            ((720000000000 * N * N * N : ℕ) : ℝ)) / 1000000000 := by
            dsimp [t]; push_cast; field_simp [hN_pos.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by push_cast at hd ⊢; linarith) (by norm_num)
  have hrem_bd : (‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ *
      ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(7 / 2 : ℂ) + (t : ℂ) * I‖ *
      ‖(9 / 2 : ℂ) + (t : ℂ) * I‖) / (18000 * (N : ℝ) ^ (9 / 2 : ℝ)) ≤
      (((m + 5000) ^ 5 * (invSqrtN + 1) / (18000000000000000000 * N ^ 4) + 1 : ℕ) : ℝ) /
        1000000000 := by
    have h0 : ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ t + 5 := by
      have := hnorm_sk 0 le_rfl; norm_num at this; linarith
    have h1' : ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ ≤ t + 5 := by
      have := hnorm_sk 1 (by norm_num)
      have heq : ((1 / 2 + 1 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; norm_num
      rw [heq] at this; linarith
    have h2' : ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ ≤ t + 5 := by
      have := hnorm_sk 2 (by norm_num)
      have heq : ((1 / 2 + 2 : ℝ) : ℂ) = (5 / 2 : ℂ) := by push_cast; norm_num
      rw [heq] at this; linarith
    have h3' : ‖(7 / 2 : ℂ) + (t : ℂ) * I‖ ≤ t + 5 := by
      have := hnorm_sk 3 (by norm_num)
      have heq : ((1 / 2 + 3 : ℝ) : ℂ) = (7 / 2 : ℂ) := by push_cast; norm_num
      rw [heq] at this; linarith
    have h4' : ‖(9 / 2 : ℂ) + (t : ℂ) * I‖ ≤ t + 5 := by
      have := hnorm_sk 4 (by norm_num)
      have heq : ((1 / 2 + 4 : ℝ) : ℂ) = (9 / 2 : ℂ) := by push_cast; norm_num
      rw [heq] at this; linarith
    have hnum : ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ *
        ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(7 / 2 : ℂ) + (t : ℂ) * I‖ *
        ‖(9 / 2 : ℂ) + (t : ℂ) * I‖ ≤ (t + 5) ^ 5 := by
      have p2 := _root_.mul_le_mul h0 h1' (norm_nonneg _) (by positivity)
      have p3 := _root_.mul_le_mul p2 h2' (norm_nonneg _) (by positivity)
      have p4 := _root_.mul_le_mul p3 h3' (norm_nonneg _) (by positivity)
      have p5 := _root_.mul_le_mul p4 h4' (norm_nonneg _) (by positivity)
      linarith [show (t + 5) * (t + 5) * (t + 5) * (t + 5) * (t + 5) = (t + 5) ^ 5 by ring]
    have hN92 : (N : ℝ) ^ (9 / 2 : ℝ) = (N : ℝ) ^ 4 * Real.sqrt N := by
      rw [show (9 / 2 : ℝ) = (4 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hN_pos,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hN92]
    have hd := real_div_sub_natDiv_lt_one ((m + 5000) ^ 5 * (invSqrtN + 1))
      (18000000000000000000 * N ^ 4) (by positivity)
    calc _ = (‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ *
            ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ * ‖(7 / 2 : ℂ) + (t : ℂ) * I‖ *
            ‖(9 / 2 : ℂ) + (t : ℂ) * I‖ / (18000 * (N : ℝ) ^ 4)) * (1 / Real.sqrt N) := by
              ring
      _ ≤ ((t + 5) ^ 5 / (18000 * (N : ℝ) ^ 4)) *
            (((invSqrtN + 1 : ℕ) : ℝ) / 1000000000) :=
            _root_.mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity))
              hinv_hi (by positivity) (by positivity)
      _ = ((((m + 5000) ^ 5 * (invSqrtN + 1) : ℕ) : ℝ) /
            ((18000000000000000000 * N ^ 4 : ℕ) : ℝ)) / 1000000000 := by
            dsimp [t]; push_cast; field_simp [hN_pos.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by push_cast at hd ⊢; linarith) (by norm_num)
  exact ⟨ht5_bd, hrem_bd⟩

private lemma hardyZ_sign_of_checkEmCore {m N invSqrtN : ℕ} {wantPos : Bool}
    {th : Bool × ℕ} {pn0 : ℕ × ℕ} {csSn : (Bool × ℕ) × (Bool × ℕ)}
    (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 100000) (hN15 : 15 ≤ N) (hN80 : N ≤ 80)
    (hinv_le : invSqrtN ≤ 1000000000)
    (hinv_err : |((invSqrtN : ℕ) : ℝ) / 1000000000 - 1 / Real.sqrt N| ≤ 1 / 1000000000)
    (hinv_hi : 1 / Real.sqrt N ≤ ((invSqrtN + 1 : ℕ) : ℝ) / 1000000000)
    (hth_sd : |fxVal th - riemannSiegelTheta ((m : ℝ) / 1000)| ≤
      ((((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000))
    (hsum : |((pn0.1 : ℝ) - (pn0.2 : ℝ)) / 1000000000 -
        ∑ k ∈ Finset.Icc 1 N,
          Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log k) / Real.sqrt k| ≤
      (N : ℝ) * (500 / 1000000000))
    (hcosN_err : |fxVal csSn.1 - Real.cos (fxVal th - ((m : ℝ) / 1000) * Real.log N)| ≤
      246 / 1000000000)
    (hsinN_err : |fxVal csSn.2 - Real.sin (fxVal th - ((m : ℝ) / 1000) * Real.log N)| ≤
      246 / 1000000000)
    (hok : checkEmCore m N wantPos pn0 invSqrtN csSn = true) :
    if wantPos then 0 < hardyZ ((m : ℝ) / 1000) else hardyZ ((m : ℝ) / 1000) < 0 := by
  have hN1 : 1 ≤ N := by omega
  set S : ℕ := 1000000000
  set t : ℝ := (m : ℝ) / 1000
  have ht_lo : 135 / 10 ≤ t := by
    have hm_r : (13500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    dsimp [t]; linarith
  have ht_hi : t ≤ 100 := by
    dsimp [t]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
  set csN := csSn.1
  set snN := csSn.2
  set ψ : ℝ := fxVal th - t * Real.log N
  set sqrtN := N * invSqrtN
  set den4 := 4 * m * m + 1000000
  set b2c := (2000000 * ((sqrtN * csN.2) / S)) / den4
  set b2s := (4000 * m * ((sqrtN * snN.2) / S)) / den4
  set b3 := (csN.2 * invSqrtN) / (2 * S)
  set b4c := ((csN.2 * invSqrtN) / S) / (24 * N)
  set b4s := (m * ((snN.2 * invSqrtN) / S)) / (12000 * N)
  have ⟨hb2c, hb2s, hb3, hb4c, hb4s⟩ :=
    emBoundary_err hm_lo hm_hi hN15 hN80 hinv_le hinv_err hcosN_err hsinN_err
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have ⟨ht5_bd, hrem_bd⟩ := emTail_bounds (th := th) hm_lo hN1 hinv_hi
  -- Combine all pieces with `abs_hardyZ_sub_em3_le`
  have hem := abs_hardyZ_sub_em3_le hN1 t (fxVal th)
  have hnorm_em := norm_zetaEM3_le hN15 hN80 ht_lo ht_hi
  set thErr := (200000 * S) / (m * m) + (3 * m) / 1000 + 10
  have hph_bd : |RiemannSiegel.theta t - fxVal th| * ‖zetaEM3 N s‖ ≤
      (((N + 3) * thErr : ℕ) : ℝ) / 1000000000 := by
    have hth_eq : RiemannSiegel.theta t = riemannSiegelTheta t := by
      rw [RiemannSiegel.theta_def, riemannSiegelTheta]
      push_cast
      rfl
    rw [hth_eq, abs_sub_comm]
    calc |fxVal th - riemannSiegelTheta t| * ‖zetaEM3 N s‖
        ≤ ((thErr : ℝ) / 1000000000) * ((N : ℝ) + 3) :=
          _root_.mul_le_mul hth_sd hnorm_em (norm_nonneg _) (by positivity)
      _ = (((N + 3) * thErr : ℕ) : ℝ) / 1000000000 := by push_cast; ring
  -- Relate `(posSum - negSum) / S` to `emSumAux` + 5 boundary terms
  set p1 := cond csN.1 pn0.1 (pn0.1 + b2c)
  set n1 := cond csN.1 (pn0.2 + b2c) pn0.2
  set p2 := cond snN.1 (p1 + b2s) p1
  set n2 := cond snN.1 n1 (n1 + b2s)
  set p3 := cond csN.1 p2 (p2 + b3)
  set n3 := cond csN.1 (n2 + b3) n2
  set p4 := cond csN.1 (p3 + b4c) p3
  set n4 := cond csN.1 n3 (n3 + b4c)
  set posSum := cond snN.1 p4 (p4 + b4s)
  set negSum := cond snN.1 (n4 + b4s) n4
  have hcomb : ((posSum : ℝ) - (negSum : ℝ)) / 1000000000 =
      ((pn0.1 : ℝ) - (pn0.2 : ℝ)) / 1000000000 +
      fxVal (!csN.1, b2c) + fxVal (snN.1, b2s) + fxVal (!csN.1, b3) +
      fxVal (csN.1, b4c) + fxVal (!snN.1, b4s) := by
    dsimp only [posSum, negSum, p4, n4, p3, n3, p2, n2, p1, n1]
    rw [cond_sub_step_neg, cond_sub_step, cond_sub_step_neg, cond_sub_step,
      cond_sub_step_neg]
  have hre_em : (Complex.exp ((fxVal th : ℂ) * I) * zetaEM3 N s).re =
      (∑ k ∈ Finset.Icc 1 N, Real.cos (fxVal th - t * Real.log k) / Real.sqrt k) +
      Real.sqrt N / (1 / 4 + t ^ 2) * (-(1 / 2 : ℝ) * Real.cos ψ + t * Real.sin ψ) +
      (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N) +
      (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ - t * Real.sin ψ) -
      (Complex.exp ((fxVal th : ℂ) * I) *
        ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))).re := by
    rw [zetaEM3_def]
    have hmul : Complex.exp ((fxVal th : ℂ) * I) *
          ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
            (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1) -
            (s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)) =
        (∑ n ∈ Finset.Icc 1 N, Complex.exp ((fxVal th : ℂ) * I) * (n : ℂ) ^ (-s)) +
        Complex.exp ((fxVal th : ℂ) * I) * ((N : ℂ) ^ (1 - s) / (s - 1)) +
        Complex.exp ((fxVal th : ℂ) * I) * (-(1 / 2 : ℂ) * (N : ℂ) ^ (-s)) +
        Complex.exp ((fxVal th : ℂ) * I) * ((s / 12) * (N : ℂ) ^ (-s - 1)) -
        Complex.exp ((fxVal th : ℂ) * I) *
          ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)) := by
      simp only [mul_sub, mul_add, Finset.mul_sum]; ring
    rw [hmul, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.re_sum]
    have ⟨hb2_re, hb3_re, hb4_re⟩ := emBoundary_re t (fxVal th) hN1
    rw [hb2_re, hb3_re, hb4_re]
    congr 4
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact emTerm_re t (fxVal th) (Finset.mem_Icc.mp hk).1
  set thErr' := 10 + ((200000 * 1000000000) / (m * m) + (3 * m) / 1000)
  set errTot :=
    (500 * N + 2000) +
    ((N + 3) * thErr' +
      ((1 + ((m + 3000) * (m + 3000) * (m + 3000) * (1 + invSqrtN)) /
          (720000000000 * N * N * N)) +
        (1 + ((m + 5000) ^ 5 * (1 + invSqrtN)) / (18000000000000000000 * N ^ 4))))
  have htot : |hardyZ t - ((posSum : ℝ) - (negSum : ℝ)) / 1000000000| ≤
      (errTot : ℝ) / 1000000000 := by
    have happrox : |((posSum : ℝ) - (negSum : ℝ)) / 1000000000 -
        (Complex.exp ((fxVal th : ℂ) * I) * zetaEM3 N s).re| ≤
        ((500 * N + 2000 : ℕ) : ℝ) / 1000000000 +
        (((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1) /
          (720000000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 := by
      rw [hcomb, hre_em]
      have hsp : (((pn0.1 : ℝ) - (pn0.2 : ℝ)) / 1000000000 +
            fxVal (!csN.1, b2c) + fxVal (snN.1, b2s) + fxVal (!csN.1, b3) +
            fxVal (csN.1, b4c) + fxVal (!snN.1, b4s)) -
          ((∑ k ∈ Finset.Icc 1 N, Real.cos (fxVal th - t * Real.log k) / Real.sqrt k) +
            Real.sqrt N / (1 / 4 + t ^ 2) * (-(1 / 2 : ℝ) * Real.cos ψ + t * Real.sin ψ) +
            (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N) +
            (1 / (12 * (N : ℝ) * Real.sqrt N)) *
              ((1 / 2 : ℝ) * Real.cos ψ - t * Real.sin ψ) -
            (Complex.exp ((fxVal th : ℂ) * I) *
              ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))).re) =
          (((pn0.1 : ℝ) - (pn0.2 : ℝ)) / 1000000000 -
            ∑ k ∈ Finset.Icc 1 N, Real.cos (fxVal th - t * Real.log k) / Real.sqrt k) +
          (fxVal (!csN.1, b2c) -
            (-(1 / 2 : ℝ) * Real.sqrt N * Real.cos ψ / (1 / 4 + t ^ 2))) +
          (fxVal (snN.1, b2s) - t * Real.sqrt N * Real.sin ψ / (1 / 4 + t ^ 2)) +
          (fxVal (!csN.1, b3) - (-(1 / 2 : ℝ) * Real.cos ψ / Real.sqrt N)) +
          (fxVal (csN.1, b4c) -
            (1 / (12 * (N : ℝ) * Real.sqrt N)) * ((1 / 2 : ℝ) * Real.cos ψ)) +
          (fxVal (!snN.1, b4s) -
            (-(1 / (12 * (N : ℝ) * Real.sqrt N)) * (t * Real.sin ψ))) +
          (Complex.exp ((fxVal th : ℂ) * I) *
            ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))).re := by ring
      rw [hsp]
      have htri7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
          |x1 + x2 + x3 + x4 + x5 + x6 + x7| ≤
            |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := fun x1 x2 x3 x4 x5 x6 x7 ↦ by
        linarith [abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7,
          abs_add_le (x1 + x2 + x3 + x4 + x5) x6, abs_add_le (x1 + x2 + x3 + x4) x5,
          abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
      refine (htri7 _ _ _ _ _ _ _).trans ?_
      have h500 : (N : ℝ) * (500 / 1000000000) + 50 / 1000000000 + 250 / 1000000000 +
          250 / 1000000000 + 250 / 1000000000 + 250 / 1000000000 ≤
          ((500 * N + 2000 : ℕ) : ℝ) / 1000000000 := by push_cast; linarith
      dsimp only [b2c, b2s, b3, b4c, b4s, sqrtN, den4, csN, snN, ψ, s, t, S]
      linarith [hsum, hb2c, hb2s, hb3, hb4c, hb4s, ht5_bd, h500]
    have hsp : hardyZ t - ((posSum : ℝ) - (negSum : ℝ)) / 1000000000 =
        (hardyZ t - (Complex.exp ((fxVal th : ℂ) * I) * zetaEM3 N s).re) -
        (((posSum : ℝ) - (negSum : ℝ)) / 1000000000 -
          (Complex.exp ((fxVal th : ℂ) * I) * zetaEM3 N s).re) := by ring
    rw [hsp]
    refine (abs_sub _ _).trans ?_
    have hth_eq : thErr' = thErr := by dsimp only [thErr', thErr, S]; omega
    have heq_tot : errTot =
        (N + 3) * thErr +
        (((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1)) /
          (720000000000 * N * N * N) + 1) +
        (((m + 5000) ^ 5 * (invSqrtN + 1)) / (18000000000000000000 * N ^ 4) + 1) +
        (500 * N + 2000) := by
      dsimp only [errTot]
      rw [hth_eq, Nat.add_comm 1 invSqrtN]
      ring
    have hrhs : (errTot : ℝ) / 1000000000 =
        (((N + 3) * thErr : ℕ) : ℝ) / 1000000000 +
        (((m + 3000) * (m + 3000) * (m + 3000) * (invSqrtN + 1) /
          (720000000000 * N * N * N) + 1 : ℕ) : ℝ) / 1000000000 +
        (((m + 5000) ^ 5 * (invSqrtN + 1) /
          (18000000000000000000 * N ^ 4) + 1 : ℕ) : ℝ) / 1000000000 +
        ((500 * N + 2000 : ℕ) : ℝ) / 1000000000 := by
      rw [heq_tot]; push_cast; ring
    dsimp only [s, t] at hem hph_bd happrox ⊢
    linarith [hem, hph_bd, hrem_bd, happrox, hrhs]
  dsimp only [checkEmCore] at hok
  cases wantPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : errTot + posSum < negSum := blt_true hok
    have hlt_r : (errTot : ℝ) + (posSum : ℝ) < (negSum : ℝ) := by exact_mod_cast hlt
    linarith [(abs_le.mp htot).2]
  · simp only [↓reduceIte]
    have hlt : errTot + negSum < posSum := blt_true hok
    have hlt_r : (errTot : ℝ) + (negSum : ℝ) < (posSum : ℝ) := by exact_mod_cast hlt
    linarith [(abs_le.mp htot).1]

/-- Soundness of `checkEmPoint` for the sign of `hardyZ (m / 1000)`. -/
theorem hardyZ_sign_of_checkEmPoint {m N : ℕ} {wantPos : Bool}
    (hok : checkEmPoint m N wantPos = true) :
    if wantPos then 0 < hardyZ ((m : ℝ) / 1000) else hardyZ ((m : ℝ) / 1000) < 0 := by
  dsimp only [checkEmPoint] at hok
  rcases Bool.eq_false_or_eq_true (Nat.ble 13500 m) with h1 | h1
  · rw [h1] at hok
    rcases Bool.eq_false_or_eq_true (Nat.ble m 100000) with h2 | h2
    · rw [h2] at hok
      rcases Bool.eq_false_or_eq_true (Nat.ble 15 N) with h3 | h3
      · rw [h3] at hok
        rcases Bool.eq_false_or_eq_true (Nat.ble N 80) with h4 | h4
        · rw [h4] at hok
          have hm_lo : 13500 ≤ m := ble_true h1
          have hm_hi : m ≤ 100000 := ble_true h2
          have hN15 : 15 ≤ N := ble_true h3
          have hN80 : N ≤ 80 := ble_true h4
          have hN1 : 1 ≤ N := by omega
          have ht_pos : (0 : ℝ) < (m : ℝ) / 1000 := by
            have : (13500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
            linarith
          have ht_hi : (m : ℝ) / 1000 ≤ 100 := by
            rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
          have hth_sd := thetaFix_sound hm_lo (by omega : m ≤ 2003000)
          have hth_mag := thetaFix_mag_le hm_lo (by omega : m ≤ 2003000)
          have hsum := emSumAux_sound hm_lo hm_hi hth_mag N 1 afeTab (le_refl 1) (by omega)
            (by rw [afeTab_length]; exact hN80) afeTab_ok
          rw [show Finset.Ico 1 (1 + N) = Finset.Icc 1 N by
            ext k; simp [Finset.mem_Ico, Finset.mem_Icc]; omega] at hsum
          have hN_ent := getEntry_valid (N - 1) 1 afeTab afeTab_ok
            (by rw [afeTab_length]; omega)
          rw [show 1 + (N - 1) = N by omega] at hN_ent
          have ⟨hinv_le, hinv_err, hinv_hi, hlog_err, hlog_le, _⟩ :=
            afeEntryValid_props hN1 hN80 hN_ent
          have hangN_mag : (fxSignedSub (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)).2 ≤ 20000000000000 := by
            have htlog_le : (m * (getEntry (N - 1) afeTab).2.1) / 1000 ≤ 1000000000000 := by
              rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith only [hm_hi, hlog_le]
            have hsub := fxSignedSub_mag_le (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)
            omega
          have hangN_err : |fxVal (fxSignedSub (thetaFix m)
                ((m * (getEntry (N - 1) afeTab).2.1) / 1000)) -
              (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N)| ≤ 201 / 1000000000 := by
            rw [fxVal_fxSignedSub, show fxVal (thetaFix m) -
                (((m * (getEntry (N - 1) afeTab).2.1) / 1000 : ℕ) : ℝ) / 1000000000 -
                (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N) =
                -((((m * (getEntry (N - 1) afeTab).2.1) / 1000 : ℕ) : ℝ) / 1000000000 -
                  ((m : ℝ) / 1000) * Real.log N) by ring, abs_neg]
            have hdiv := abs_natDiv_scale_le (a := m * (getEntry (N - 1) afeTab).2.1) (b := 1000)
              (by omega) (by norm_num : (0 : ℝ) < 1000000000)
            have hdiv' : |(((m * (getEntry (N - 1) afeTab).2.1) / 1000 : ℕ) : ℝ) / 1000000000 -
                ((m : ℝ) / 1000) * (((getEntry (N - 1) afeTab).2.1 : ℝ) / 1000000000)| ≤
                1 / 1000000000 := by
              have : ((m * (getEntry (N - 1) afeTab).2.1 : ℕ) : ℝ) / (1000 : ℕ) / 1000000000 =
                  ((m : ℝ) / 1000) * (((getEntry (N - 1) afeTab).2.1 : ℝ) / 1000000000) := by
                push_cast; ring
              rwa [this] at hdiv
            have hmul : |((m : ℝ) / 1000) * (((getEntry (N - 1) afeTab).2.1 : ℝ) / 1000000000) -
                ((m : ℝ) / 1000) * Real.log N| ≤ 200 / 1000000000 := by
              rw [← mul_sub, abs_mul, abs_of_pos ht_pos]
              calc _ ≤ 100 * (2 / 1000000000) :=
                    _root_.mul_le_mul ht_hi hlog_err (abs_nonneg _) (by norm_num)
                _ = 200 / 1000000000 := by norm_num
            exact (abs_sub_le _ (((m : ℝ) / 1000) *
              (((getEntry (N - 1) afeTab).2.1 : ℝ) / 1000000000)) _).trans (by linarith)
          have hcsN_sd := cosSinSigned_sound hangN_mag
          have hcosN_err : |fxVal (cosSinSigned (fxSignedSub (thetaFix m)
                ((m * (getEntry (N - 1) afeTab).2.1) / 1000))).1 -
              Real.cos (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N)| ≤
              246 / 1000000000 := by
            have h1 := (abs_cos_sub_le (fxVal (fxSignedSub (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)))
              (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N)).trans hangN_err
            exact (abs_sub_le _ (Real.cos (fxVal (fxSignedSub (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)))) _).trans (by linarith [hcsN_sd.1])
          have hsinN_err : |fxVal (cosSinSigned (fxSignedSub (thetaFix m)
                ((m * (getEntry (N - 1) afeTab).2.1) / 1000))).2 -
              Real.sin (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N)| ≤
              246 / 1000000000 := by
            have h1 := (abs_sin_sub_le (fxVal (fxSignedSub (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)))
              (fxVal (thetaFix m) - ((m : ℝ) / 1000) * Real.log N)).trans hangN_err
            exact (abs_sub_le _ (Real.sin (fxVal (fxSignedSub (thetaFix m)
              ((m * (getEntry (N - 1) afeTab).2.1) / 1000)))) _).trans (by linarith [hcsN_sd.2])
          exact hardyZ_sign_of_checkEmCore hm_lo hm_hi hN15 hN80 hinv_le hinv_err hinv_hi
            hth_sd hsum hcosN_err hsinN_err hok
        · rw [h4] at hok; cases hok
      · rw [h3] at hok; cases hok
    · rw [h2] at hok; cases hok
  · rw [h1] at hok; cases hok

/-- Soundness of `checkEmChunk` for every point in a verified chunk. -/
theorem hardyZ_sign_of_checkEmChunk : ∀ (pts : List (ℕ × ℕ × Bool)),
    checkEmChunk pts = true →
    ∀ pt ∈ pts,
      if pt.2.2 then 0 < hardyZ ((pt.1 : ℝ) / 1000) else hardyZ ((pt.1 : ℝ) / 1000) < 0 := by
  intro pts
  induction pts with
  | nil => intro _ pt hmem; cases hmem
  | cons pt rest ih =>
    intro hok q hq
    rcases pt with ⟨m, N, b⟩
    dsimp [checkEmChunk] at hok
    rcases Bool.eq_false_or_eq_true (checkEmPoint m N b) with h1 | h1
    · rw [h1] at hok
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hardyZ_sign_of_checkEmPoint h1
      · exact ih hok q hmem
    · rw [h1] at hok; cases hok

end Nat.ExplicitPrimeAbundancy
