module

public import PaperLib.Analysis.OrthogonalPolynomials.HypergeometricDifference

/-!
# Terminating Hypergeometric Weight Summations and Mirror Reflections

This module develops finite hypergeometric convolution identities, pole-free very-well-poised
summation formulas, discrete orthogonality weight total-mass evaluations, and lattice
mirror-reflection symmetries for classical finite hypergeometric orthogonal polynomial families
under standard Lean axioms:

1. **Terminating Chu–Vandermonde, Pfaff–Saalschütz, and Dougall `₅F₄(1)` summations**:
   ring-level additive Chu–Vandermonde, Hahn finite weight summation, ratio Chu–Vandermonde,
   terminating Pfaff–Saalschütz convolution, pole-free `Hypergeometric.racahWeightFactor`,
   pole-free Dougall terminating very-well-poised `₅F₄(1)` summation (valid even at `d = 0`),
   Racah weight summation, and pole-free / standard dual Hahn weight summations.
2. **Mirror-reflection transformations and non-vacuity witness**:
   `x ↦ N - x` parity reflections `(-1)^n` for symmetric Krawtchouk (`p = 1 / 2`) and diagonal
   Hahn (`a = b`), together with a concrete rational evaluation at the `d = 0` Dougall pole.

## Main declarations

* `Hypergeometric.sum_choose_ascPochhammer_chuVandermonde`, `Hypergeometric.sum_hahn_weight`,
  `Hypergeometric.sum_ratio_chuVandermonde`, `Hypergeometric.sum_pfaffSaalschutz`.
* `Hypergeometric.racahWeightFactor`, `Hypergeometric.racahWeightFactor_def`,
  `Hypergeometric.racahWeightFactor_zero`, `Hypergeometric.racahWeightFactor_of_one_le`,
  `Hypergeometric.racahWeightFactor_eq_mul_div`.
* `Hypergeometric.sum_dougall_5F4_poleFree`, `Hypergeometric.sum_racah_weight`,
  `Hypergeometric.sum_dualHahn_weight_poleFree`, `Hypergeometric.sum_dualHahn_weight`.
* `Hypergeometric.krawtchoukHypergeom_half_sub`, `Hypergeometric.hahnHypergeom_diag_sub`,
  `Hypergeometric.dougall_5F4_zero_pole_witness`.

## References

* Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, arXiv:2106.03284
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial

/-! ### Private Combinatorial and Fraction Helpers -/

private lemma ascPochhammer_add_eval {R : Type*} [CommSemiring R] (n m : ℕ) (a : R) :
    (ascPochhammer R (n + m)).eval a =
      (ascPochhammer R n).eval a * (ascPochhammer R m).eval (a + (n : R)) := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul (S := R) n m)
  simpa [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] using h.symm

private lemma ascPochhammer_succ_left_eval {R : Type*} [CommSemiring R] (k : ℕ) (a : R) :
    (ascPochhammer R (k + 1)).eval a = a * (ascPochhammer R k).eval (a + 1) := by
  simpa [add_comm 1 k, ascPochhammer_one, eval_X] using ascPochhammer_add_eval 1 k a

private lemma ascPochhammer_eval_ne_zero_of_le {R : Type*} [CommSemiring R]
    {a : R} {k m : ℕ} (hkm : k ≤ m) (hm : (ascPochhammer R m).eval a ≠ 0) :
    (ascPochhammer R k).eval a ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (ascPochhammer_add_eval k r a ▸ hm)

private lemma ascPochhammer_eval_neg_natCast_eq_fact_choose {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k.factorial : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (hkN : k ≤ N) : (ascPochhammer K k).eval (-(N : K)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast_eq_fact_choose]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')

private lemma neg_one_pow_ascPochhammer_reflect {R : Type*} [CommRing R] (k : ℕ) (a : R) :
    (-1 : R) ^ k * (ascPochhammer R k).eval (1 - (k : R) - a) = (ascPochhammer R k).eval a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hshift : 1 - ((k + 1 : ℕ) : R) - a = 1 - (k : R) - (a + 1) := by push_cast; ring
    rw [pow_succ', hshift, ascPochhammer_succ_eval, ascPochhammer_succ_left_eval k a]
    rw [show 1 - (k : R) - (a + 1) + (k : R) = -a by ring]
    linear_combination a * ih (a + 1)

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ range (N + 1), ∑ j ∈ range (k + 1), f k j) =
      ∑ j ∈ range (N + 1), ∑ r ∈ range (N - j + 1), f (j + r) j := by
  trans ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), if j ≤ k then f k j else 0
  · rw [sum_comm]; refine sum_congr rfl fun k hk ↦ ?_
    have hkN := mem_range.mp hk
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [mem_range, mem_filter]; omega
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjN := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← sum_filter]; symm
    refine sum_nbij (fun r ↦ j + r)
      (fun r hr ↦ by simp only [mem_range] at hr; simp only [mem_filter, mem_range]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun k hk ↦ by
        simp only [mem_coe, mem_filter, mem_range] at hk
        exact ⟨k - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

private lemma sum_mul_ite_zero {R : Type*} [Semiring R] (N : ℕ) (g : ℕ → R) :
    (∑ n ∈ range (N + 1), g n * (if n = 0 then 1 else 0)) = g 0 := by
  rw [sum_eq_single 0]
  · simp
  · intro n _ hn; simp [hn]
  · simp

private lemma ascPochhammer_add_two_mul_sub {K : Type*} [Field K] {N x : ℕ} (hx : x ≤ N)
    {u : K} (hu : (ascPochhammer K (2 * N)).eval u ≠ 0) :
    (ascPochhammer K (N + x)).eval u =
        (ascPochhammer K (2 * x)).eval u * (ascPochhammer K (N - x)).eval (u + 2 * (x : K)) ∧
      (ascPochhammer K (N + x)).eval u ≠ 0 ∧
      (ascPochhammer K (2 * x)).eval u ≠ 0 ∧
      (ascPochhammer K (N - x)).eval (u + 2 * (x : K)) ≠ 0 := by
  have h := ascPochhammer_add_eval (2 * x) (N - x) u
  rw [show 2 * x + (N - x) = N + x by omega, Nat.cast_mul, Nat.cast_ofNat] at h
  have hNx := ascPochhammer_eval_ne_zero_of_le (by omega : N + x ≤ 2 * N) hu
  exact ⟨h, hNx, left_ne_zero_of_mul (h ▸ hNx), right_ne_zero_of_mul (h ▸ hNx)⟩

private lemma ascPochhammer_two_mul_mul_eval {K : Type*} [Field K] {N x k : ℕ}
    (hx : x ≤ N) (hk : k ≤ N - x) {u : K} (hu : (ascPochhammer K (2 * N)).eval u ≠ 0) :
    (ascPochhammer K (2 * x)).eval u * (ascPochhammer K k).eval (u + 2 * (x : K)) =
      (ascPochhammer K ((x + k) + x)).eval u ∧
      (ascPochhammer K k).eval (u + 2 * (x : K)) ≠ 0 := by
  have h := (ascPochhammer_add_eval (2 * x) k u).symm
  rw [show 2 * x + k = (x + k) + x by omega, Nat.cast_mul, Nat.cast_ofNat] at h
  exact ⟨h, right_ne_zero_of_mul (h.symm ▸
    ascPochhammer_eval_ne_zero_of_le (by omega : (x + k) + x ≤ 2 * N) hu)⟩

private lemma pfaff_inner_term_eq {K : Type*} [Field K]
    (A B C D E s jf rf mrf mjf cr : K)
    (hjf : jf ≠ 0) (hrf : rf ≠ 0) (hmrf : mrf ≠ 0) (hmjf : mjf ≠ 0) (hE : E ≠ 0)
    (hc : cr * rf * mrf = mjf) :
    (A / mrf) * (B * C) * (s * D / (rf * jf * E)) =
      (s * B * D / (mjf * jf * E)) * (cr * C * A) := by
  subst hc
  have hcr : cr ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hmjf)
  field_simp [hjf, hrf, hmrf, hcr, hE]

private lemma dougall_outer_term_eq {K : Type*} [Field K]
    (W Pa Pb s Nf xf Nxf D2x D2x_t DN DN_xt Da Da_t Db Db_t : K)
    (hxf : xf ≠ 0) (hNxf : Nxf ≠ 0) (hD2x : D2x ≠ 0) (hD2x_t : D2x_t ≠ 0)
    (hDN_t : DN_xt ≠ 0) (hDa : Da ≠ 0) (hDa_t : Da_t ≠ 0)
    (hDb : Db ≠ 0) (hDb_t : Db_t ≠ 0) (hd_eq : DN * DN_xt = D2x * D2x_t) :
    W * (Pa * Pb * (s * Nf / Nxf) / (xf * Da * Db * DN_xt)) =
      (s * W / (xf * D2x)) * (Pa * Pb) * (Da_t * Db_t / (Nxf * D2x_t)) *
        (Nf * DN / ((Da * Da_t) * (Db * Db_t))) := by
  field_simp [hxf, hNxf, hD2x, hD2x_t, hDN_t, hDa, hDa_t, hDb, hDb_t]
  calc W * Pa * Pb * s * Nf * D2x * D2x_t = W * Pa * Pb * s * Nf * (D2x * D2x_t) := by ring
    _ = W * Pa * Pb * s * Nf * (DN * DN_xt) := by rw [hd_eq]
    _ = _ := by ring

private lemma dougall_rhs_eq {K : Type*} [Field K]
    (s P Nf DN DN_t Da Db : K)
    (hs : s * s = 1) (hNf : Nf ≠ 0) (hDN_t : DN_t ≠ 0) (hDa : Da ≠ 0) (hDb : Db ≠ 0) :
    (s * P) / Nf * (Nf * DN / (Da * Db)) =
      (DN * DN_t) * P / (s * Da * Db * DN_t) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  field_simp [hs0, hNf, hDN_t, hDa, hDb]
  linear_combination DN * P * hs

private lemma dougall_inner_term_eq {K : Type*} [Field K]
    (s W xf D2x Pa Pb P_rem rem_f Pa_k Pb_k kf Dk : K)
    (hxf : xf ≠ 0) (hkf : kf ≠ 0) (hD2x : D2x ≠ 0) (hDk : Dk ≠ 0) :
    (s * W / (xf * D2x)) * (Pa * Pb) * ((P_rem / rem_f) * (Pa_k * Pb_k / (kf * Dk))) =
      (P_rem / rem_f) * ((Pa * Pa_k) * (Pb * Pb_k)) * (s * W / (xf * kf * (D2x * Dk))) := by
  field_simp [hxf, hkf, hD2x, hDk]

private lemma dualHahn_outer_term_eq {K : Type*} [Field K]
    (ch W Pa Pb Pb_t DN DN_xt D2x D2x_t s xf Nxf Nf : K)
    (hxf : xf ≠ 0) (hNxf : Nxf ≠ 0) (hD2x : D2x ≠ 0) (hD2x_t : D2x_t ≠ 0)
    (hDN_t : DN_xt ≠ 0) (hPb : Pb ≠ 0) (hPb_t : Pb_t ≠ 0)
    (hchoose : ch * xf * Nxf = Nf) (hsq : s * s = 1) (hd_eq : DN * DN_xt = D2x * D2x_t) :
    ch * W * Pa / (Pb * DN_xt) =
      (s * W / (xf * D2x)) * (s * Pa) * (Pb_t / (Nxf * D2x_t)) *
        (Nf * DN / (Pb * Pb_t)) := by
  subst hchoose
  field_simp [hxf, hNxf, hD2x, hD2x_t, hDN_t, hPb, hPb_t]
  calc ch * W * Pa * D2x * D2x_t = ch * W * Pa * (D2x * D2x_t) * 1 := by ring
    _ = ch * W * Pa * (DN * DN_xt) * (s * s) := by rw [← hd_eq, ← hsq]
    _ = _ := by ring

private lemma dualHahn_inner_term_eq {K : Type*} [Field K]
    (sx sk W xf D2x Pa Pa_k rem_f kf Dk : K)
    (hxf : xf ≠ 0) (hkf : kf ≠ 0) (hrem : rem_f ≠ 0) (hD2x : D2x ≠ 0) (hDk : Dk ≠ 0) :
    (sx * W / (xf * D2x)) * (sx * Pa) * (sk * Pa_k / (rem_f * kf * Dk)) =
      ((sx * sk) * (Pa * Pa_k) / rem_f) * (sx * W / (xf * kf * (D2x * Dk))) := by
  field_simp [hxf, hkf, hrem, hD2x, hDk]

/-! ### 1. Terminating Chu–Vandermonde, Pfaff–Saalschütz, and Dougall `₅F₄(1)` Summations -/

section Summations

/-- **Additive Chu–Vandermonde rising-Pochhammer identity** over any commutative ring `R`:
`∑ x ∈ range (N + 1), C(N, x) (a)_x (b)_{N - x} = (a + b)_N`. -/
theorem sum_choose_ascPochhammer_chuVandermonde {R : Type*} [CommRing R] (N : ℕ) (a b : R) :
    (∑ x ∈ range (N + 1),
        (N.choose x : R) * (ascPochhammer R x).eval a * (ascPochhammer R (N - x)).eval b) =
      (ascPochhammer R N).eval (a + b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ' _ (N + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one,
      Nat.sub_zero]
    have hsplit :
        (∑ x ∈ range (N + 1),
            ((N + 1).choose (x + 1) : R) * (ascPochhammer R (x + 1)).eval a *
              (ascPochhammer R (N + 1 - (x + 1))).eval b) =
          (∑ x ∈ range (N + 1),
            (N.choose (x + 1) : R) * (ascPochhammer R (x + 1)).eval a *
              (ascPochhammer R (N - x)).eval b) +
          ∑ x ∈ range (N + 1),
            (N.choose x : R) * (ascPochhammer R (x + 1)).eval a *
              (ascPochhammer R (N - x)).eval b := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ' N x, Nat.cast_add]; ring
    have hfirst :
        (∑ x ∈ range (N + 1),
            (N.choose (x + 1) : R) * (ascPochhammer R (x + 1)).eval a *
              (ascPochhammer R (N - x)).eval b) + (ascPochhammer R (N + 1)).eval b =
          ∑ x ∈ range (N + 1),
            (N.choose x : R) * (ascPochhammer R x).eval a *
              (ascPochhammer R (N + 1 - x)).eval b := by
      rw [sum_range_succ _ N, Nat.choose_succ_self N, Nat.cast_zero, zero_mul, zero_mul, add_zero,
        sum_range_succ' _ N]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one,
        Nat.sub_zero]
      exact congrArg (· + (ascPochhammer R (N + 1)).eval b)
        (sum_congr rfl fun x _ ↦ by rw [show N + 1 - (x + 1) = N - x by omega])
    rw [hsplit, add_right_comm, hfirst, ← sum_add_distrib]
    trans (∑ x ∈ range (N + 1),
        (N.choose x : R) * (ascPochhammer R x).eval a * (ascPochhammer R (N - x)).eval b) *
        (a + b + (N : R))
    · rw [sum_mul]; refine sum_congr rfl fun x hx ↦ ?_
      have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hcast : ((N - x : ℕ) : R) = (N : R) - (x : R) := Nat.cast_sub hxN
      rw [show N + 1 - x = (N - x) + 1 by omega, ascPochhammer_succ_eval (N - x) b,
        ascPochhammer_succ_eval x a, hcast]; ring
    · rw [ih, ascPochhammer_succ_eval N (a + b)]

/-- **Hahn finite weight summation**: when `(b)_N ≠ 0`,
`∑ x ∈ range (N + 1), C(N, x) (a)_x (b)_{N - x} / (b)_N = (a + b)_N / (b)_N`. -/
theorem sum_hahn_weight {K : Type*} [Field K] (N : ℕ) (a : K) {b : K}
    (hb : (ascPochhammer K N).eval b ≠ 0) :
    (∑ x ∈ range (N + 1),
        (N.choose x : K) * (ascPochhammer K x).eval a *
          (ascPochhammer K (N - x)).eval b / (ascPochhammer K N).eval b) =
      (ascPochhammer K N).eval (a + b) / (ascPochhammer K N).eval b := by
  rw [eq_div_iff hb, sum_mul]
  have hcancel : ∀ x ∈ range (N + 1),
      (N.choose x : K) * (ascPochhammer K x).eval a *
        (ascPochhammer K (N - x)).eval b / (ascPochhammer K N).eval b *
        (ascPochhammer K N).eval b =
      (N.choose x : K) * (ascPochhammer K x).eval a *
        (ascPochhammer K (N - x)).eval b := fun _ _ ↦ div_mul_cancel₀ _ hb
  rw [sum_congr rfl hcancel, sum_choose_ascPochhammer_chuVandermonde]

/-- **Ratio Chu–Vandermonde identity**: over a characteristic-zero field `K`, when `(z)_m ≠ 0`,
`∑ j ∈ range (m + 1), (-1)^j (x)_j / ((m - j)! j! (z)_j) = (z - x)_m / (m! (z)_m)`. -/
theorem sum_ratio_chuVandermonde {K : Type*} [Field K] [CharZero K] (m : ℕ) (x : K) {z : K}
    (hz : (ascPochhammer K m).eval z ≠ 0) :
    (∑ j ∈ range (m + 1),
        (-1 : K) ^ j * (ascPochhammer K j).eval x /
          (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval z)) =
      (ascPochhammer K m).eval (z - x) / ((m.factorial : K) * (ascPochhammer K m).eval z) := by
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero hmf hz), sum_mul]
  trans (-1 : K) ^ m * ∑ j ∈ range (m + 1),
      (m.choose j : K) * (ascPochhammer K j).eval x *
        (ascPochhammer K (m - j)).eval (1 - (m : K) - z)
  · rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmjf : ((m - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hzj := ascPochhammer_eval_ne_zero_of_le hjm hz
    have hz_split : (ascPochhammer K m).eval z =
        (ascPochhammer K j).eval z * (ascPochhammer K (m - j)).eval (z + (j : K)) := by
      simpa [Nat.add_sub_of_le hjm] using ascPochhammer_add_eval j (m - j) z
    have hchoose : (m.factorial : K) = (m.choose j : K) * (j.factorial : K) *
        ((m - j).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjm).symm
    have hrefl : (-1 : K) ^ (m - j) *
        (ascPochhammer K (m - j)).eval (1 - (m : K) - z) =
        (ascPochhammer K (m - j)).eval (z + (j : K)) := by
      have harg : 1 - (m : K) - z = 1 - ((m - j : ℕ) : K) - (z + (j : K)) := by
        rw [Nat.cast_sub hjm]; ring
      rw [harg, neg_one_pow_ascPochhammer_reflect]
    have hpow : (-1 : K) ^ m = (-1 : K) ^ j * (-1 : K) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    rw [hz_split, hchoose, hpow]
    calc ((-1 : K) ^ j * (ascPochhammer K j).eval x /
            (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval z)) *
          (((m.choose j : K) * (j.factorial : K) * ((m - j).factorial : K)) *
            ((ascPochhammer K j).eval z * (ascPochhammer K (m - j)).eval (z + (j : K))))
        = (-1 : K) ^ j * (m.choose j : K) * (ascPochhammer K j).eval x *
            (ascPochhammer K (m - j)).eval (z + (j : K)) := by
          field_simp [hjf, hmjf, hzj]
      _ = (-1 : K) ^ j * (m.choose j : K) * (ascPochhammer K j).eval x *
            ((-1 : K) ^ (m - j) * (ascPochhammer K (m - j)).eval (1 - (m : K) - z)) := by
          rw [hrefl]
      _ = (-1 : K) ^ j * (-1 : K) ^ (m - j) *
            ((m.choose j : K) * (ascPochhammer K j).eval x *
              (ascPochhammer K (m - j)).eval (1 - (m : K) - z)) := by ring
  · rw [sum_choose_ascPochhammer_chuVandermonde]
    have harg : x + (1 - (m : K) - z) = 1 - (m : K) - (z - x) := by ring
    rw [harg, neg_one_pow_ascPochhammer_reflect]

/-- **Terminating Pfaff–Saalschütz convolution**: over a characteristic-zero field `K`, when
`(c)_m ≠ 0`,
`∑ k ∈ range (m + 1), ((u + v - c)_{m - k} / (m - k)!) ((c - u)_k (c - v)_k / (k! (c)_k))`
equals `(u)_m (v)_m / (m! (c)_m)`. -/
theorem sum_pfaffSaalschutz {K : Type*} [Field K] [CharZero K] (m : ℕ) (u v : K) {c : K}
    (hc : (ascPochhammer K m).eval c ≠ 0) :
    (∑ k ∈ range (m + 1),
        ((ascPochhammer K (m - k)).eval (u + v - c) / ((m - k).factorial : K)) *
          ((ascPochhammer K k).eval (c - u) * (ascPochhammer K k).eval (c - v) /
            ((k.factorial : K) * (ascPochhammer K k).eval c))) =
      (ascPochhammer K m).eval u * (ascPochhammer K m).eval v /
        ((m.factorial : K) * (ascPochhammer K m).eval c) := by
  trans ∑ k ∈ range (m + 1), ∑ j ∈ range (k + 1),
      ((ascPochhammer K (m - k)).eval (u + v - c) / ((m - k).factorial : K)) *
        (ascPochhammer K k).eval (c - u) *
        ((-1 : K) ^ j * (ascPochhammer K j).eval v /
          (((k - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval c))
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck := ascPochhammer_eval_ne_zero_of_le hkm hc
    rw [← mul_sum, sum_ratio_chuVandermonde k v hck]; ring
  · rw [sum_range_triangular_swap]
    trans ∑ j ∈ range (m + 1),
        (ascPochhammer K m).eval v *
          ((-1 : K) ^ j * (ascPochhammer K j).eval (c - u) /
            (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval c))
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hmjf : ((m - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
      have hcj := ascPochhammer_eval_ne_zero_of_le hjm hc
      have hinner :
          (∑ r ∈ range (m - j + 1),
              ((ascPochhammer K (m - (j + r))).eval (u + v - c) /
                  ((m - (j + r)).factorial : K)) *
                (ascPochhammer K (j + r)).eval (c - u) *
                ((-1 : K) ^ j * (ascPochhammer K j).eval v /
                  (((j + r - j).factorial : K) * (j.factorial : K) *
                    (ascPochhammer K j).eval c))) =
            ((-1 : K) ^ j * (ascPochhammer K j).eval (c - u) * (ascPochhammer K j).eval v /
                (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval c)) *
              ∑ r ∈ range (m - j + 1),
                ((m - j).choose r : K) * (ascPochhammer K r).eval (c - u + (j : K)) *
                  (ascPochhammer K (m - j - r)).eval (u + v - c) := by
        rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
        have hrmj : r ≤ m - j := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        have hmrf : ((m - j - r).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (m - j - r).factorial_ne_zero
        have hc_eq : ((m - j).choose r : K) * (r.factorial : K) *
            ((m - j - r).factorial : K) = ((m - j).factorial : K) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrmj
        rw [show m - (j + r) = m - j - r by omega, Nat.add_sub_cancel_left j r,
          ascPochhammer_add_eval j r (c - u)]
        exact pfaff_inner_term_eq _ _ _ _ _ _ _ _ _ _ _ hjf hrf hmrf hmjf hcj hc_eq
      rw [hinner, sum_choose_ascPochhammer_chuVandermonde]
      have harg : c - u + (j : K) + (u + v - c) = v + (j : K) := by ring
      have hv_split : (ascPochhammer K j).eval v * (ascPochhammer K (m - j)).eval (v + (j : K)) =
          (ascPochhammer K m).eval v := by
        simpa [Nat.add_sub_of_le hjm] using (ascPochhammer_add_eval j (m - j) v).symm
      rw [harg]
      calc ((-1 : K) ^ j * (ascPochhammer K j).eval (c - u) * (ascPochhammer K j).eval v /
              (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval c)) *
            (ascPochhammer K (m - j)).eval (v + (j : K))
          = ((ascPochhammer K j).eval v * (ascPochhammer K (m - j)).eval (v + (j : K))) *
              ((-1 : K) ^ j * (ascPochhammer K j).eval (c - u) /
                (((m - j).factorial : K) * (j.factorial : K) * (ascPochhammer K j).eval c)) := by
            ring
        _ = _ := by rw [hv_split]
    · rw [← mul_sum, sum_ratio_chuVandermonde m (c - u) hc]
      have hcu : c - (c - u) = u := by ring
      rw [hcu]; ring

/-- Pole-free Racah / Dougall very-well-poised weight factor: `1` at `x = 0` and
`(2x + d) (d + 1)_{x - 1}` for `x ≥ 1` (removing the removable `1 / d` singularity of
`((d)_x / d) (2x + d)` at `d = 0`). -/
noncomputable def racahWeightFactor {R : Type*} [CommRing R] (d : R) (x : ℕ) : R :=
  if x = 0 then 1 else (2 * (x : R) + d) * (ascPochhammer R (x - 1)).eval (d + 1)

/-- Definitional expansion of `Hypergeometric.racahWeightFactor`. -/
theorem racahWeightFactor_def {R : Type*} [CommRing R] (d : R) (x : ℕ) :
    racahWeightFactor d x =
      if x = 0 then 1 else (2 * (x : R) + d) * (ascPochhammer R (x - 1)).eval (d + 1) := by rfl

/-- Initial value `racahWeightFactor d 0 = 1`. -/
@[simp, grind =]
theorem racahWeightFactor_zero {R : Type*} [CommRing R] (d : R) :
    racahWeightFactor d 0 = 1 := by simp [racahWeightFactor_def]

/-- Positive-index formula `racahWeightFactor d x = (2 * x + d) * (d + 1)_{x - 1}` for `1 ≤ x`. -/
theorem racahWeightFactor_of_one_le {R : Type*} [CommRing R] (d : R) {x : ℕ} (hx : 1 ≤ x) :
    racahWeightFactor d x = (2 * (x : R) + d) * (ascPochhammer R (x - 1)).eval (d + 1) := by
  rw [racahWeightFactor_def, ite_eq_right_iff.mpr (by omega)]

/-- For `d ≠ 0` over a field `K`, `racahWeightFactor d x = (d)_x * (2 * x + d) / d`. -/
theorem racahWeightFactor_eq_mul_div {K : Type*} [Field K] {d : K} (hd : d ≠ 0) (x : ℕ) :
    racahWeightFactor d x = (ascPochhammer K x).eval d * (2 * (x : K) + d) / d := by
  rcases x with _ | r
  · simp [div_self hd]
  · rw [racahWeightFactor_of_one_le d (x := r + 1) (by omega), Nat.add_sub_cancel,
      ascPochhammer_succ_left_eval r d]
    field_simp [hd]

private lemma dougall_delta_partial_sum {K : Type*} [Field K] [CharZero K] {d : K} {N : ℕ}
    (hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0) {n : ℕ} (hnN : n ≤ N)
    (R : ℕ) (hRn : R < n) :
    (∑ r ∈ range (R + 1),
        (-1 : K) ^ r * racahWeightFactor d r /
          ((r.factorial : K) * ((n - r).factorial : K) *
            (ascPochhammer K (n + r)).eval (d + 1))) =
      (-1 : K) ^ R * (ascPochhammer K R).eval (d + 1) /
        ((n : K) * (R.factorial : K) * ((n - 1 - R).factorial : K) *
          (ascPochhammer K (n + R)).eval (d + 1)) := by
  have hn_pos : 1 ≤ n := by omega
  have hn_ne : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  induction R with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, racahWeightFactor_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one, Nat.sub_zero, ascPochhammer_zero, eval_one]
    have hfac : (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show n - 1 + 1 = n by omega]; push_cast; ring
    have hnf : ((n - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero
    have hdn := ascPochhammer_eval_ne_zero_of_le (by omega : n ≤ 2 * N) hd2N
    rw [hfac]; field_simp [hn_ne, hnf, hdn]
  | succ R ih =>
    rw [sum_range_succ, ih (by omega), racahWeightFactor_of_one_le d (x := R + 1) (by omega),
      Nat.add_sub_cancel]
    have hsub : n - 1 - R = (n - 1 - (R + 1)) + 1 := by omega
    have hfac_sub : ((n - 1 - R).factorial : K) =
        (((n - 1 - R : ℕ) : K)) * ((n - 1 - (R + 1)).factorial : K) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]; push_cast; ring
    have hsub_cast : ((n - 1 - R : ℕ) : K) = (n : K) - 1 - (R : K) := by
      have h1 : 1 ≤ n := hn_pos
      have h2 : R ≤ n - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
    have hfac_R : ((R + 1).factorial : K) = ((R : K) + 1) * (R.factorial : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hRf : (R.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr R.factorial_ne_zero
    have hR1 : ((R : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero R
    have hsub2_f : ((n - 1 - (R + 1)).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - 1 - (R + 1)).factorial_ne_zero
    have hsub1_ne : (n : K) - 1 - (R : K) ≠ 0 := by
      rw [← hsub_cast]; exact_mod_cast (by omega : n - 1 - R ≠ 0)
    have hdnR1 := ascPochhammer_eval_ne_zero_of_le (by omega : n + R + 1 ≤ 2 * N) hd2N
    have hdnR : (ascPochhammer K (n + R)).eval (d + 1) ≠ 0 :=
      left_ne_zero_of_mul (ascPochhammer_succ_eval (n + R) (d + 1) ▸ hdnR1)
    have hdstep : d + 1 + ((n + R : ℕ) : K) ≠ 0 :=
      right_ne_zero_of_mul (ascPochhammer_succ_eval (n + R) (d + 1) ▸ hdnR1)
    rw [show n - (R + 1) = n - 1 - R by omega,
      show n + (R + 1) = (n + R) + 1 by omega,
      ascPochhammer_succ_eval (n + R) (d + 1), ascPochhammer_succ_eval R (d + 1),
      hfac_sub, hsub_cast, hfac_R, pow_succ (-1 : K) R]
    field_simp [hn_ne, hRf, hR1, hsub2_f, hsub1_ne, hdnR, hdstep]
    push_cast; ring

private lemma dougall_delta_sum {K : Type*} [Field K] [CharZero K] {d : K} {N : ℕ}
    (hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0) {n : ℕ} (hnN : n ≤ N) :
    (∑ x ∈ range (n + 1),
        (-1 : K) ^ x * racahWeightFactor d x /
          ((x.factorial : K) * ((n - x).factorial : K) *
            (ascPochhammer K (n + x)).eval (d + 1))) =
      if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sum_range_succ,
      dougall_delta_partial_sum hd2N hnN m (Nat.lt_succ_self m),
      racahWeightFactor_of_one_le d (x := m + 1) (by omega),
      Nat.add_sub_cancel, Nat.sub_self m, Nat.sub_self (m + 1),
      Nat.factorial_zero, Nat.cast_one, mul_one, mul_one,
      show m + 1 + (m + 1) = (m + 1 + m) + 1 by omega,
      ascPochhammer_succ_eval (m + 1 + m) (d + 1), pow_succ (-1 : K) m]
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1f : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hd2m2 := ascPochhammer_eval_ne_zero_of_le (by omega : m + 1 + m + 1 ≤ 2 * N) hd2N
    have hd2m1 : (ascPochhammer K (m + 1 + m)).eval (d + 1) ≠ 0 :=
      left_ne_zero_of_mul (ascPochhammer_succ_eval (m + 1 + m) (d + 1) ▸ hd2m2)
    have hdstep : d + 1 + ((m + 1 + m : ℕ) : K) ≠ 0 :=
      right_ne_zero_of_mul (ascPochhammer_succ_eval (m + 1 + m) (d + 1) ▸ hd2m2)
    rw [hm1f]; field_simp [hm1_ne, hmf, hd2m1, hdstep]
    push_cast; ring

private lemma collapse_dougall_triangular {K : Type*} [Field K] [CharZero K] {d : K} {N : ℕ}
    (hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0) (g : ℕ → K) :
    (∑ x ∈ range (N + 1), ∑ k ∈ range (N - x + 1),
        g (x + k) * ((-1 : K) ^ x * racahWeightFactor d x /
          ((x.factorial : K) * ((x + k - x).factorial : K) *
            (ascPochhammer K ((x + k) + x)).eval (d + 1)))) = g 0 := by
  rw [← sum_range_triangular_swap N (fun n x ↦
    g n * ((-1 : K) ^ x * racahWeightFactor d x /
      ((x.factorial : K) * ((n - x).factorial : K) *
        (ascPochhammer K (n + x)).eval (d + 1))))]
  have h : ∀ n ∈ range (N + 1),
      (∑ x ∈ range (n + 1), g n * ((-1 : K) ^ x * racahWeightFactor d x /
        ((x.factorial : K) * ((n - x).factorial : K) *
          (ascPochhammer K (n + x)).eval (d + 1)))) =
        g n * (if n = 0 then 1 else 0) := fun n hn ↦ by
    rw [← mul_sum, dougall_delta_sum hd2N (Nat.lt_succ_iff.mp (mem_range.mp hn))]
  rw [sum_congr rfl h, sum_mul_ite_zero]

/-- **Pole-free Dougall terminating very-well-poised `₅F₄(1)` summation**: over any field `K` of
characteristic zero, valid even at the pole `d = 0` via `Hypergeometric.racahWeightFactor`. -/
theorem sum_dougall_5F4_poleFree {K : Type*} [Field K] [CharZero K] {N : ℕ} {a b d : K}
    (hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0)
    (hda : (ascPochhammer K N).eval (1 + d - a) ≠ 0)
    (hdb : (ascPochhammer K N).eval (1 + d - b) ≠ 0) :
    (∑ x ∈ range (N + 1),
        racahWeightFactor d x *
          ((ascPochhammer K x).eval a * (ascPochhammer K x).eval b *
              (ascPochhammer K x).eval (-(N : K)) /
            ((x.factorial : K) * (ascPochhammer K x).eval (1 + d - a) *
              (ascPochhammer K x).eval (1 + d - b) *
              (ascPochhammer K x).eval (1 + d + (N : K))))) =
      (ascPochhammer K (2 * N)).eval (d + 1) *
        (ascPochhammer K N).eval (a + b - (N : K) - d) /
        ((-1 : K) ^ N * (ascPochhammer K N).eval (1 + d - a) *
          (ascPochhammer K N).eval (1 + d - b) *
          (ascPochhammer K N).eval (1 + d + (N : K))) := by
  have hd_split_2N : (ascPochhammer K (2 * N)).eval (d + 1) =
      (ascPochhammer K N).eval (d + 1) * (ascPochhammer K N).eval (1 + d + (N : K)) := by
    have h := ascPochhammer_add_eval N N (d + 1)
    rwa [show N + N = 2 * N by omega, show d + 1 + (N : K) = 1 + d + (N : K) by ring] at h
  have hdN_tail : (ascPochhammer K N).eval (1 + d + (N : K)) ≠ 0 :=
    right_ne_zero_of_mul (hd_split_2N ▸ hd2N)
  have hNf : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  suffices hkey :
      (∑ x ∈ range (N + 1),
          ((-1 : K) ^ x * racahWeightFactor d x /
              ((x.factorial : K) * (ascPochhammer K (2 * x)).eval (d + 1))) *
            ((ascPochhammer K x).eval a * (ascPochhammer K x).eval b) *
            ((ascPochhammer K (N - x)).eval (1 + d - a + (x : K)) *
              (ascPochhammer K (N - x)).eval (1 + d - b + (x : K)) /
              (((N - x).factorial : K) *
                (ascPochhammer K (N - x)).eval (d + 1 + 2 * (x : K))))) =
        (ascPochhammer K N).eval (1 + d - a - b) / (N.factorial : K) by
    have hrefl_N : (-1 : K) ^ N * (ascPochhammer K N).eval (a + b - (N : K) - d) =
        (ascPochhammer K N).eval (1 + d - a - b) := by
      rw [show a + b - (N : K) - d = 1 - (N : K) - (1 + d - a - b) by ring,
        neg_one_pow_ascPochhammer_reflect]
    have hmul := congrArg (fun t ↦
      t * ((N.factorial : K) * (ascPochhammer K N).eval (d + 1) /
        ((ascPochhammer K N).eval (1 + d - a) * (ascPochhammer K N).eval (1 + d - b)))) hkey
    rw [sum_mul] at hmul
    refine (sum_congr rfl fun x hx ↦ ?_).trans (hmul.trans ?_)
    · have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
      have hNxf : ((N - x).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
      have hda_s : (ascPochhammer K N).eval (1 + d - a) =
          (ascPochhammer K x).eval (1 + d - a) *
            (ascPochhammer K (N - x)).eval (1 + d - a + (x : K)) := by
        simpa [Nat.add_sub_of_le hxN] using ascPochhammer_add_eval x (N - x) (1 + d - a)
      have hdb_s : (ascPochhammer K N).eval (1 + d - b) =
          (ascPochhammer K x).eval (1 + d - b) *
            (ascPochhammer K (N - x)).eval (1 + d - b + (x : K)) := by
        simpa [Nat.add_sub_of_le hxN] using ascPochhammer_add_eval x (N - x) (1 + d - b)
      have hd_nx1 : (ascPochhammer K (N + x)).eval (d + 1) =
          (ascPochhammer K N).eval (d + 1) * (ascPochhammer K x).eval (1 + d + (N : K)) := by
        have h := ascPochhammer_add_eval N x (d + 1)
        rwa [show d + 1 + (N : K) = 1 + d + (N : K) by ring] at h
      obtain ⟨hd_nx2, hdNx_ne, hd2x_ne, hd2x_tail⟩ := ascPochhammer_add_two_mul_sub hxN hd2N
      have hnegN : (ascPochhammer K x).eval (-(N : K)) =
          (-1 : K) ^ x * (N.factorial : K) / ((N - x).factorial : K) := by
        rw [ascPochhammer_eval_neg_natCast_eq_fact_choose, eq_div_iff hNxf]
        have hc : (N.choose x : K) * (x.factorial : K) * ((N - x).factorial : K) =
            (N.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxN
        linear_combination (-1 : K) ^ x * hc
      rw [hnegN, hda_s, hdb_s]
      exact dougall_outer_term_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hxf hNxf hd2x_ne hd2x_tail (right_ne_zero_of_mul (hd_nx1 ▸ hdNx_ne))
        (left_ne_zero_of_mul (hda_s ▸ hda)) (right_ne_zero_of_mul (hda_s ▸ hda))
        (left_ne_zero_of_mul (hdb_s ▸ hdb)) (right_ne_zero_of_mul (hdb_s ▸ hdb))
        (hd_nx1.symm.trans hd_nx2)
    · have hsqN : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by rw [← mul_pow]; norm_num
      rw [hd_split_2N, ← hrefl_N]
      exact dougall_rhs_eq _ _ _ _ _ _ _ hsqN hNf hdN_tail hda hdb
  trans ∑ x ∈ range (N + 1), ∑ k ∈ range (N - x + 1),
      ((ascPochhammer K (N - (x + k))).eval (1 + d - a - b) / ((N - (x + k)).factorial : K)) *
        ((ascPochhammer K (x + k)).eval a * (ascPochhammer K (x + k)).eval b) *
        ((-1 : K) ^ x * racahWeightFactor d x /
          ((x.factorial : K) * ((x + k - x).factorial : K) *
            (ascPochhammer K ((x + k) + x)).eval (d + 1)))
  · refine sum_congr rfl fun x hx ↦ ?_
    have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
    obtain ⟨_, _, hd2x_ne, hd2x_tail⟩ := ascPochhammer_add_two_mul_sub hxN hd2N
    have hps := sum_pfaffSaalschutz (N - x) (1 + d - a + (x : K)) (1 + d - b + (x : K)) hd2x_tail
    rw [show d + 1 + 2 * (x : K) - (1 + d - a + (x : K)) = a + (x : K) by ring,
      show d + 1 + 2 * (x : K) - (1 + d - b + (x : K)) = b + (x : K) by ring,
      show 1 + d - a + (x : K) + (1 + d - b + (x : K)) - (d + 1 + 2 * (x : K)) =
        1 + d - a - b by ring] at hps
    rw [← hps, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkNx : k ≤ N - x := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    obtain ⟨hd_add, hdk_ne⟩ := ascPochhammer_two_mul_mul_eval hxN hkNx hd2N
    rw [show N - x - k = N - (x + k) by omega, Nat.add_sub_cancel_left,
      ascPochhammer_add_eval x k a, ascPochhammer_add_eval x k b, ← hd_add]
    exact dougall_inner_term_eq _ _ _ _ _ _ _ _ _ _ _ _ hxf hkf hd2x_ne hdk_ne
  · rw [collapse_dougall_triangular hd2N (fun n ↦
      ((ascPochhammer K (N - n)).eval (1 + d - a - b) / ((N - n).factorial : K)) *
        ((ascPochhammer K n).eval a * (ascPochhammer K n).eval b))]
    simp only [Nat.sub_zero, ascPochhammer_zero, eval_one, mul_one]

/-- **Racah finite weight summation** (standard `(d)_x (2x + d) / d` form when `d ≠ 0`). -/
theorem sum_racah_weight {K : Type*} [Field K] [CharZero K] {N : ℕ} {a b d : K}
    (hd : d ≠ 0) (hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0)
    (hda : (ascPochhammer K N).eval (1 + d - a) ≠ 0)
    (hdb : (ascPochhammer K N).eval (1 + d - b) ≠ 0) :
    (∑ x ∈ range (N + 1),
        ((ascPochhammer K x).eval a * (ascPochhammer K x).eval b *
            (ascPochhammer K x).eval (-(N : K)) * (ascPochhammer K x).eval d /
          ((x.factorial : K) * (ascPochhammer K x).eval (1 + d - a) *
            (ascPochhammer K x).eval (1 + d - b) *
            (ascPochhammer K x).eval (1 + d + (N : K)))) *
          ((2 * (x : K) + d) / d)) =
      (ascPochhammer K (2 * N)).eval (d + 1) *
        (ascPochhammer K N).eval (a + b - (N : K) - d) /
        ((-1 : K) ^ N * (ascPochhammer K N).eval (1 + d - a) *
          (ascPochhammer K N).eval (1 + d - b) *
          (ascPochhammer K N).eval (1 + d + (N : K))) := by
  rw [← sum_dougall_5F4_poleFree hd2N hda hdb]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [racahWeightFactor_eq_mul_div hd x]; ring

/-- **Pole-free dual Hahn finite weight summation**: valid even at `a + b = 1` via
`racahWeightFactor (a + b - 1) x`. -/
theorem sum_dualHahn_weight_poleFree {K : Type*} [Field K] [CharZero K] {N : ℕ} {a b : K}
    (hb : (ascPochhammer K N).eval b ≠ 0)
    (hab2N : (ascPochhammer K (2 * N)).eval (a + b) ≠ 0) :
    (∑ x ∈ range (N + 1),
        (N.choose x : K) * racahWeightFactor (a + b - 1) x * (ascPochhammer K x).eval a /
          ((ascPochhammer K x).eval b * (ascPochhammer K x).eval ((N : K) + a + b))) =
      (ascPochhammer K N).eval (a + b) / (ascPochhammer K N).eval b := by
  let d : K := a + b - 1
  have hd1 : d + 1 = a + b := by dsimp [d]; ring
  have hd2N : (ascPochhammer K (2 * N)).eval (d + 1) ≠ 0 := hd1.symm ▸ hab2N
  have hNf : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  suffices hkey :
      (∑ x ∈ range (N + 1),
          ((-1 : K) ^ x * racahWeightFactor d x /
              ((x.factorial : K) * (ascPochhammer K (2 * x)).eval (d + 1))) *
            ((-1 : K) ^ x * (ascPochhammer K x).eval a) *
            ((ascPochhammer K (N - x)).eval (b + (x : K)) /
              (((N - x).factorial : K) *
                (ascPochhammer K (N - x)).eval (d + 1 + 2 * (x : K))))) =
        1 / (N.factorial : K) by
    have hmul := congrArg (fun t ↦
      t * ((N.factorial : K) * (ascPochhammer K N).eval (d + 1) /
        (ascPochhammer K N).eval b)) hkey
    rw [sum_mul] at hmul
    refine (sum_congr rfl fun x hx ↦ ?_).trans (hmul.trans ?_)
    · have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
      have hNxf : ((N - x).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
      have hb_s : (ascPochhammer K N).eval b =
          (ascPochhammer K x).eval b * (ascPochhammer K (N - x)).eval (b + (x : K)) := by
        simpa [Nat.add_sub_of_le hxN] using ascPochhammer_add_eval x (N - x) b
      have hd_nx1 : (ascPochhammer K (N + x)).eval (d + 1) =
          (ascPochhammer K N).eval (d + 1) * (ascPochhammer K x).eval ((N : K) + a + b) := by
        have h := ascPochhammer_add_eval N x (d + 1)
        rwa [show d + 1 + (N : K) = (N : K) + a + b by dsimp [d]; ring] at h
      obtain ⟨hd_nx2, hdNx_ne, hd2x_ne, hd2x_tail⟩ := ascPochhammer_add_two_mul_sub hxN hd2N
      have hchoose : (N.choose x : K) * (x.factorial : K) * ((N - x).factorial : K) =
          (N.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxN
      have hsq : (-1 : K) ^ x * (-1 : K) ^ x = 1 := by rw [← mul_pow]; norm_num
      change (N.choose x : K) * racahWeightFactor d x * (ascPochhammer K x).eval a /
          ((ascPochhammer K x).eval b * (ascPochhammer K x).eval ((N : K) + a + b)) = _
      conv_rhs => rw [hb_s]
      exact dualHahn_outer_term_eq _ _ _ _ _ _ _ _ _ _ _ _ _
        hxf hNxf hd2x_ne hd2x_tail (right_ne_zero_of_mul (hd_nx1 ▸ hdNx_ne))
        (left_ne_zero_of_mul (hb_s ▸ hb)) (right_ne_zero_of_mul (hb_s ▸ hb))
        hchoose hsq (hd_nx1.symm.trans hd_nx2)
    · rw [hd1, one_div_mul_eq_div, div_right_comm, mul_div_cancel_left₀ _ hNf]
  trans ∑ x ∈ range (N + 1), ∑ k ∈ range (N - x + 1),
      ((-1 : K) ^ (x + k) * (ascPochhammer K (x + k)).eval a / ((N - (x + k)).factorial : K)) *
        ((-1 : K) ^ x * racahWeightFactor d x /
          ((x.factorial : K) * ((x + k - x).factorial : K) *
            (ascPochhammer K ((x + k) + x)).eval (d + 1)))
  · refine sum_congr rfl fun x hx ↦ ?_
    have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
    obtain ⟨_, _, hd2x_ne, hd2x_tail⟩ := ascPochhammer_add_two_mul_sub hxN hd2N
    have hrcv := sum_ratio_chuVandermonde (N - x) (a + (x : K)) hd2x_tail
    rw [show d + 1 + 2 * (x : K) - (a + (x : K)) = b + (x : K) by dsimp [d]; ring] at hrcv
    rw [← hrcv, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkNx : k ≤ N - x := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hNkx_f : ((N - (x + k)).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (N - (x + k)).factorial_ne_zero
    obtain ⟨hd_add, hdk_ne⟩ := ascPochhammer_two_mul_mul_eval hxN hkNx hd2N
    rw [show N - x - k = N - (x + k) by omega, Nat.add_sub_cancel_left,
      pow_add (-1 : K) x k, ascPochhammer_add_eval x k a, ← hd_add]
    exact dualHahn_inner_term_eq _ _ _ _ _ _ _ _ _ _ hxf hkf hNkx_f hd2x_ne hdk_ne
  · rw [collapse_dougall_triangular hd2N (fun n ↦
      (-1 : K) ^ n * (ascPochhammer K n).eval a / ((N - n).factorial : K))]
    simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, Nat.sub_zero]

/-- **Dual Hahn finite weight summation** in `(x + a + b - 1)_{N + 1}` form when
`a + b - 1 ≠ 0` and `(a + b)_{2N} ≠ 0`. -/
theorem sum_dualHahn_weight {K : Type*} [Field K] [CharZero K] {N : ℕ} {a b : K}
    (hab1 : a + b - 1 ≠ 0) (hb : (ascPochhammer K N).eval b ≠ 0)
    (hab2N : (ascPochhammer K (2 * N)).eval (a + b) ≠ 0) :
    (∑ x ∈ range (N + 1),
        (N.choose x : K) * (ascPochhammer K x).eval a *
          (2 * (x : K) + a + b - 1) * (ascPochhammer K N).eval (a + b) /
          ((ascPochhammer K x).eval b *
            (ascPochhammer K (N + 1)).eval ((x : K) + a + b - 1))) =
      (ascPochhammer K N).eval (a + b) / (ascPochhammer K N).eval b := by
  rw [← sum_dualHahn_weight_poleFree hb hab2N]
  refine sum_congr rfl fun x hx ↦ ?_
  have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hbx := ascPochhammer_eval_ne_zero_of_le hxN hb
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Nat.cast_zero, mul_zero, zero_add, racahWeightFactor_zero, ascPochhammer_zero,
      eval_one, mul_one, one_mul]
    have h0 : (ascPochhammer K (N + 1)).eval (a + b - 1) =
        (a + b - 1) * (ascPochhammer K N).eval (a + b) := by
      simpa [sub_add_cancel] using ascPochhammer_succ_left_eval N (a + b - 1)
    have habN := ascPochhammer_eval_ne_zero_of_le (by omega : N ≤ 2 * N) hab2N
    rw [h0]; field_simp [hab1, habN]
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
    rw [racahWeightFactor_of_one_le (a + b - 1) hx1]
    have htop : (ascPochhammer K N).eval (a + b) =
        (ascPochhammer K (x - 1)).eval (a + b) *
          (ascPochhammer K (N + 1 - x)).eval ((x : K) + a + b - 1) := by
      have h := ascPochhammer_add_eval (x - 1) (N + 1 - x) (a + b)
      rwa [show x - 1 + (N + 1 - x) = N by omega,
        show a + b + ((x - 1 : ℕ) : K) = (x : K) + a + b - 1 by rw [Nat.cast_sub hx1]; ring] at h
    have hbot : (ascPochhammer K (N + 1)).eval ((x : K) + a + b - 1) =
        (ascPochhammer K (N + 1 - x)).eval ((x : K) + a + b - 1) *
          (ascPochhammer K x).eval ((N : K) + a + b) := by
      have h := ascPochhammer_add_eval (N + 1 - x) x ((x : K) + a + b - 1)
      rwa [show N + 1 - x + x = N + 1 by omega, show (x : K) + a + b - 1 +
        ((N + 1 - x : ℕ) : K) = (N : K) + a + b by
          rw [Nat.cast_sub (by omega : x ≤ N + 1)]; push_cast; ring] at h
    have hab_nx : (ascPochhammer K (N + x)).eval (a + b) =
        (ascPochhammer K N).eval (a + b) * (ascPochhammer K x).eval ((N : K) + a + b) := by
      have h := ascPochhammer_add_eval N x (a + b)
      rwa [show a + b + (N : K) = (N : K) + a + b by ring] at h
    have habNx_ne := ascPochhammer_eval_ne_zero_of_le (by omega : N + x ≤ 2 * N) hab2N
    have habN_ne := left_ne_zero_of_mul (hab_nx ▸ habNx_ne)
    have hN_tail := right_ne_zero_of_mul (hab_nx ▸ habNx_ne)
    have hmid_ne := right_ne_zero_of_mul (htop ▸ habN_ne)
    rw [show a + b - 1 + 1 = a + b by ring, show 2 * (x : K) + (a + b - 1) =
      2 * (x : K) + a + b - 1 by ring, htop, hbot]
    field_simp [hbx, hmid_ne, hN_tail]

end Summations

/-! ### 2. Mirror-Reflection Hypergeometric Identities and Non-Vacuity Witness -/

section Reflections

variable {K : Type*} [Field K] [CharZero K]

/-- **Symmetric Krawtchouk mirror reflection (`p = 1 / 2`)**: for `n ≤ N` and `x ≤ N`,
`krawtchoukHypergeom N (1 / 2) n (N - x) = (-1)^n * krawtchoukHypergeom N (1 / 2) n x`. -/
theorem krawtchoukHypergeom_half_sub {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    krawtchoukHypergeom N (1 / 2 : K) n (N - x) =
      (-1 : K) ^ n * krawtchoukHypergeom N (1 / 2 : K) n x := by
  have hinv : (1 / 2 : K)⁻¹ = 2 := by norm_num
  rw [krawtchoukHypergeom_def, krawtchoukHypergeom_def, hinv, terminatingGeneralized_def,
    terminatingGeneralized_def]
  have hexp_lhs :
      (∑ k ∈ range (n + 1), generalizedCoeff ![-(n : K), -((N - x : ℕ) : K)] ![-(N : K)] 2 k) =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          (ascPochhammer K k).eval (-(n : K)) * (2 : K) ^ k *
            ((-1 : K) ^ j * (ascPochhammer K j).eval (-(x : K)) /
              (((k - j).factorial : K) * (j.factorial : K) *
                (ascPochhammer K j).eval (-(N : K)))) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hNk := ascPochhammer_eval_neg_natCast_ne_zero (K := K) (le_trans hkn hn)
    rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -((N - x : ℕ) : K) = -(N : K) - (-(x : K)) by rw [Nat.cast_sub hx]; ring,
      ← mul_sum, sum_ratio_chuVandermonde k (-(x : K)) hNk]; ring
  rw [hexp_lhs, sum_range_triangular_swap, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hNj := ascPochhammer_eval_neg_natCast_ne_zero (K := K) (le_trans hjn hn)
  have hinner :
      (∑ r ∈ range (n - j + 1),
          (ascPochhammer K (j + r)).eval (-(n : K)) * (2 : K) ^ (j + r) *
            ((-1 : K) ^ j * (ascPochhammer K j).eval (-(x : K)) /
              (((j + r - j).factorial : K) * (j.factorial : K) *
                (ascPochhammer K j).eval (-(N : K))))) =
        ((ascPochhammer K j).eval (-(n : K)) * (2 : K) ^ j * (-1 : K) ^ j *
            (ascPochhammer K j).eval (-(x : K)) /
            ((j.factorial : K) * (ascPochhammer K j).eval (-(N : K)))) *
          ∑ r ∈ range (n - j + 1), (-2 : K) ^ r * (1 : K) ^ (n - j - r) *
            ((n - j).choose r : K) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    rw [Nat.add_sub_cancel_left, ascPochhammer_add_eval j r (-(n : K)),
      show -(n : K) + (j : K) = -((n - j : ℕ) : K) by rw [Nat.cast_sub hjn]; ring,
      ascPochhammer_eval_neg_natCast_eq_fact_choose (n - j) r, pow_add (2 : K) j r, one_pow,
      mul_one, show (-2 : K) = (-1 : K) * 2 by norm_num, mul_pow]
    field_simp [hjf, hNj, hrf]
  have hbinom : (∑ r ∈ range (n - j + 1), (-2 : K) ^ r * (1 : K) ^ (n - j - r) *
      ((n - j).choose r : K)) = (-1 : K) ^ (n - j) := by
    rw [← add_pow (-2 : K) 1 (n - j)]; norm_num
  rw [hinner, hbinom, generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← show (-1 : K) ^ j * (-1 : K) ^ (n - j) = (-1 : K) ^ n by
    rw [← pow_add, Nat.add_sub_of_le hjn]]; ring

/-- **Symmetric Hahn mirror reflection (`a = b`)**: for `n ≤ N`, `x ≤ N`, and `(a)_n ≠ 0`,
`hahnHypergeom N a a n (N - x) = (-1)^n * hahnHypergeom N a a n x`. -/
theorem hahnHypergeom_diag_sub {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) {a : K}
    (ha : (ascPochhammer K n).eval a ≠ 0) :
    hahnHypergeom N a a n (N - x) = (-1 : K) ^ n * hahnHypergeom N a a n x := by
  rw [hahnHypergeom_def, hahnHypergeom_def, terminatingGeneralized_def, terminatingGeneralized_def]
  have hexp_lhs :
      (∑ k ∈ range (n + 1),
          generalizedCoeff ![-(n : K), (n : K) + a + a - 1, -((N - x : ℕ) : K)]
            ![a, -(N : K)] 1 k) =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((ascPochhammer K k).eval (-(n : K)) *
              (ascPochhammer K k).eval ((n : K) + a + a - 1) / (ascPochhammer K k).eval a) *
            ((-1 : K) ^ j * (ascPochhammer K j).eval (-(x : K)) /
              (((k - j).factorial : K) * (j.factorial : K) *
                (ascPochhammer K j).eval (-(N : K)))) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hak := ascPochhammer_eval_ne_zero_of_le hkn ha
    have hNk := ascPochhammer_eval_neg_natCast_ne_zero (K := K) (le_trans hkn hn)
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [show -((N - x : ℕ) : K) = -(N : K) - (-(x : K)) by rw [Nat.cast_sub hx]; ring,
      ← mul_sum, sum_ratio_chuVandermonde k (-(x : K)) hNk]
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hkf, hak, hNk]
  rw [hexp_lhs, sum_range_triangular_swap, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmjf : ((n - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have haj := ascPochhammer_eval_ne_zero_of_le hjn ha
  have ha_split : (ascPochhammer K n).eval a =
      (ascPochhammer K j).eval a * (ascPochhammer K (n - j)).eval (a + (j : K)) := by
    simpa [Nat.add_sub_of_le hjn] using ascPochhammer_add_eval j (n - j) a
  have haj_tail : (ascPochhammer K (n - j)).eval (a + (j : K)) ≠ 0 :=
    right_ne_zero_of_mul (ha_split ▸ ha)
  have hNj := ascPochhammer_eval_neg_natCast_ne_zero (K := K) (le_trans hjn hn)
  have hinner :
      (∑ r ∈ range (n - j + 1),
          ((ascPochhammer K (j + r)).eval (-(n : K)) *
              (ascPochhammer K (j + r)).eval ((n : K) + a + a - 1) /
              (ascPochhammer K (j + r)).eval a) *
            ((-1 : K) ^ j * (ascPochhammer K j).eval (-(x : K)) /
              (((j + r - j).factorial : K) * (j.factorial : K) *
                (ascPochhammer K j).eval (-(N : K))))) =
        (((ascPochhammer K j).eval (-(n : K)) *
            (ascPochhammer K j).eval ((n : K) + a + a - 1) *
            (-1 : K) ^ j * (ascPochhammer K j).eval (-(x : K)) /
            ((j.factorial : K) * (ascPochhammer K j).eval a *
              (ascPochhammer K j).eval (-(N : K)))) * ((n - j).factorial : K)) *
          ∑ r ∈ range (n - j + 1),
            (-1 : K) ^ r * (ascPochhammer K r).eval ((n : K) + a + a - 1 + (j : K)) /
              (((n - j - r).factorial : K) * (r.factorial : K) *
                (ascPochhammer K r).eval (a + (j : K))) := by
    rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    have hrnj : r ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hnjrf : ((n - j - r).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - j - r).factorial_ne_zero
    have har := ascPochhammer_eval_ne_zero_of_le hrnj haj_tail
    have hchoose : (((n - j).choose r : K) * (r.factorial : K) * ((n - j - r).factorial : K)) =
        ((n - j).factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrnj
    rw [Nat.add_sub_cancel_left, ascPochhammer_add_eval j r (-(n : K)),
      show -(n : K) + (j : K) = -((n - j : ℕ) : K) by rw [Nat.cast_sub hjn]; ring,
      ascPochhammer_eval_neg_natCast_eq_fact_choose (n - j) r,
      ascPochhammer_add_eval j r ((n : K) + a + a - 1), ascPochhammer_add_eval j r a, ← hchoose]
    have hcr_ne : (((n - j).choose r : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrnj).ne'
    field_simp [hjf, haj, hNj, hrf, hnjrf, har, hcr_ne]
  rw [hinner, sum_ratio_chuVandermonde (n - j) ((n : K) + a + a - 1 + (j : K)) haj_tail]
  have hrefl : (ascPochhammer K (n - j)).eval
      (a + (j : K) - ((n : K) + a + a - 1 + (j : K))) =
      (-1 : K) ^ (n - j) * (ascPochhammer K (n - j)).eval (a + (j : K)) := by
    have hsq : (-1 : K) ^ (n - j) * (-1 : K) ^ (n - j) = 1 := by rw [← mul_pow]; norm_num
    rw [show a + (j : K) - ((n : K) + a + a - 1 + (j : K)) =
      1 - ((n - j : ℕ) : K) - (a + (j : K)) by rw [Nat.cast_sub hjn]; ring,
      ← neg_one_pow_ascPochhammer_reflect (n - j) (a + (j : K)), ← mul_assoc, hsq, one_mul]
  rw [hrefl, generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  field_simp [hjf, hmjf, haj, hNj, haj_tail]
  rw [← show (-1 : K) ^ j * (-1 : K) ^ (n - j) = (-1 : K) ^ n by
    rw [← pow_add, Nat.add_sub_of_le hjn]]; ring

/-- Concrete non-vacuity witness over `ℚ`: verifies pole-free Dougall `₅F₄(1)` at the `d = 0` pole
(`N = 2`, `a = 1 / 2`, `b = 1 / 3`), yielding `7 / 15`, and symmetric Hahn mirror reflection
(`N = 2`, `a = 3 / 2`, `n = 1`, `x = 0`), yielding `-1`. -/
theorem dougall_5F4_zero_pole_witness :
    (∑ x ∈ range 3,
        racahWeightFactor (0 : ℚ) x *
          ((ascPochhammer ℚ x).eval (1 / 2) * (ascPochhammer ℚ x).eval (1 / 3) *
              (ascPochhammer ℚ x).eval (-2) /
            ((x.factorial : ℚ) * (ascPochhammer ℚ x).eval (1 / 2) *
              (ascPochhammer ℚ x).eval (2 / 3) * (ascPochhammer ℚ x).eval 3))) = 7 / 15 ∧
      hahnHypergeom 2 (3 / 2 : ℚ) (3 / 2) 1 2 = -1 := by
  have hd : (ascPochhammer ℚ (2 * 2)).eval ((0 : ℚ) + 1) ≠ 0 := by
    simp [ascPochhammer_succ_eval]; norm_num
  have hda : (ascPochhammer ℚ 2).eval (1 + (0 : ℚ) - 1 / 2) ≠ 0 := by
    simp [ascPochhammer_succ_eval]; norm_num
  have hdb : (ascPochhammer ℚ 2).eval (1 + (0 : ℚ) - 1 / 3) ≠ 0 := by
    simp [ascPochhammer_succ_eval]; norm_num
  have hdoug := sum_dougall_5F4_poleFree (K := ℚ) (N := 2) (a := 1 / 2) (b := 1 / 3) (d := 0)
    hd hda hdb
  have hhahn := hahnHypergeom_diag_sub (K := ℚ) (N := 2) (n := 1) (x := 0) (a := 3 / 2)
    (by omega) (by omega) (by simp [ascPochhammer_one])
  simp only [Nat.sub_zero, pow_one, hahnHypergeom_zero_right, mul_one] at hhahn
  exact ⟨by norm_num [ascPochhammer_succ_eval] at hdoug ⊢; exact hdoug, hhahn⟩

end Reflections

end Hypergeometric
