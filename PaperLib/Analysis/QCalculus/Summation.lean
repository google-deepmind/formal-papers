module

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss

/-!
# Classical $q$-Series Summations, Transformations, and Bilateral Differentiation

Layer 3 development of odd-index $q$-Pochhammer duplication and Euler's analytic partition identity,
classical telescoping $q$-series summations (Andrews--Subbarao--Vidyasagar and Chan--Mao),
Ramanujan's quadratic--linear $q$-series transformation, and complex bilateral $q$-Pochhammer
differentiation at $x = -1$ on top of `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, and
`QCalculus.hasSum_qBinomial`.

## Main declarations

* Parity & Euler: `QCalculus.qPochhammer_two_mul_add_one`,
  `QCalculus.qPochhammerInf_neg_mul_odd_eq_one`, `QCalculus.qPochhammerInf_neg_eq_inv_odd`.
* Andrews--Subbarao--Vidyasagar (1972): `QCalculus.andrewsSubbaraoVidyasagar_telescope`,
  `QCalculus.hasSum_andrewsSubbaraoVidyasagar`, `QCalculus.tsum_andrewsSubbaraoVidyasagar`.
* Chan--Mao (2012): `QCalculus.chanMao_telescope`, `QCalculus.hasSum_chanMao`,
  `QCalculus.tsum_chanMao`, `QCalculus.hasSum_chanMao_oddNeg`, `QCalculus.tsum_chanMao_oddNeg`.
* Ramanujan quadratic--linear transformation: `QCalculus.summable_ramanujan_lhs`,
  `QCalculus.summable_ramanujan_rhs`, `QCalculus.ramanujan_quadratic_linear_core`,
  `QCalculus.ramanujan_quadratic_linear_mul`, `QCalculus.ramanujan_quadratic_linear`.
* Bilateral differentiation on $\mathbb{C}$: `QCalculus.hasDerivAt_qPochhammer_mul_div_neg_one`,
  `QCalculus.hasDerivAt_qPochhammerInf_mul_div_neg_one`,
  `QCalculus.hasDerivAt_tsum_chanMao_oddNeg_neg_one`.
* Non-vacuity & sharpness witnesses: `QCalculus.hasSum_andrewsSubbaraoVidyasagar_witness`,
  `QCalculus.hasSum_chanMao_oddNeg_witness`,
  `QCalculus.not_summable_andrewsSubbaraoVidyasagar_at_one`.

## References

* H Kaur, M Rana, *Partitions with unique largest part and their generating functions*,
  arXiv:2506.11447 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Odd-index $q$-Pochhammer duplication and Euler's identity -/

section ParityAndEuler

/-- Odd-index duplication identity $(a; q)_{2n + 1} = (1 - a) (a q; q^2)_n (a q^2; q^2)_n$ in any
commutative ring `R`. -/
theorem qPochhammer_two_mul_add_one {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q (2 * n + 1) =
      (1 - a) * TauCeti.qPochhammer (a * q) (q ^ 2) n *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 2) n := by
  rw [TauCeti.qPochhammer_succ', qPochhammer_two_mul, mul_assoc a q q, ← sq, mul_assoc]

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Euler's analytic partition identity in `TauCeti.qPochhammerInf` form: for $\lVert q \rVert < 1$
in a complete normed field `𝕜`, $(-q; q)_\infty (q; q^2)_\infty = 1$. -/
theorem qPochhammerInf_neg_mul_odd_eq_one {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
  have hq2 := norm_sq_lt_one hq
  refine mul_right_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) ?_
  calc
    TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = TauCeti.qPochhammerInf (-q) q *
            (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q * q) (q ^ 2)) := by
          rw [sq]; ring
    _ = 1 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
          rw [← qPochhammerInf_eq_mul_even_odd q hq, mul_comm,
            ← qPochhammerInf_sq_eq_mul_neg q hq, one_mul]

/-- Reciprocal form of Euler's analytic partition identity: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`, $(-q; q)_\infty = (q; q^2)_\infty^{-1}$. -/
theorem qPochhammerInf_neg_eq_inv_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left (qPochhammerInf_neg_mul_odd_eq_one hq)

end ParityAndEuler

/-! ### Andrews--Subbarao--Vidyasagar (1972) summation identity -/

section AndrewsSubbaraoVidyasagar

/-- Finite telescoping identity underlying the Andrews--Subbarao--Vidyasagar summation over any
field `K`: whenever $(b; q)_{n + 1} \ne 0$,
$\frac{(a; q)_{n+1}}{(b; q)_n} - \frac{(a; q)_{n+2}}{(b; q)_{n+1}} =
(a q - b) \frac{(a; q)_{n+1}}{(b; q)_{n+1}} q^n$. -/
theorem andrewsSubbaraoVidyasagar_telescope {K : Type*} [Field K] (a b q : K) (n : ℕ)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) :
    TauCeti.qPochhammer a q (n + 1) / TauCeti.qPochhammer b q n -
        TauCeti.qPochhammer a q (n + 2) / TauCeti.qPochhammer b q (n + 1) =
      (a * q - b) * (TauCeti.qPochhammer a q (n + 1) / TauCeti.qPochhammer b q (n + 1)) *
        q ^ n := by
  have hb_split := TauCeti.qPochhammer_succ b q n
  have h1b : 1 - b * q ^ n ≠ 0 := right_ne_zero_of_mul (hb_split ▸ hb)
  rw [TauCeti.qPochhammer_succ a q (n + 1), hb_split, pow_succ,
    ← mul_div_mul_right (TauCeti.qPochhammer a q (n + 1)) (TauCeti.qPochhammer b q n) h1b,
    ← sub_div, mul_div_assoc', div_mul_eq_mul_div]
  congr 1; ring

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {a q : 𝕜} (hq : ‖q‖ < 1) (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n] at ha; exact left_ne_zero_of_mul ha

private lemma summable_norm_mul_pow_of_tendsto {𝕜 : Type*} [NormedField 𝕜] {f : ℕ → 𝕜} {L q : 𝕜}
    (hq : ‖q‖ < 1) (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖f n * q ^ n‖ := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖L‖ + 1)) ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds L one_pos)] with n hn
  rw [dist_eq_norm] at hn
  rw [norm_norm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add (f n) L])
    (pow_nonneg (norm_nonneg q) n)

private lemma hasSum_of_telescope {𝕜 : Type*} [NormedField 𝕜]
    {g v : ℕ → 𝕜} {c vinf : 𝕜} (hc : c ≠ 0) (hnorm : Summable fun n : ℕ ↦ ‖g n‖)
    (htel : ∀ n : ℕ, v n - v (n + 1) = c * g n) (hv : Filter.Tendsto v Filter.atTop (nhds vinf)) :
    HasSum g ((v 0 - vinf) / c) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm]
  refine ((tendsto_const_nhds.sub hv).div_const c).congr fun N ↦ (eq_div_of_mul_eq hc ?_).symm
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_congr rfl fun n _ ↦ htel n, Finset.sum_range_sub' v N]

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Andrews--Subbarao--Vidyasagar (1972) summation identity (`HasSum` form) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$, $b \ne 0$, $a q \ne b$, and $(b; q)_\infty \ne 0$,
$\sum_{n=0}^\infty \frac{(a; q)_n}{(b; q)_n} q^n =
\frac{q (a; q)_\infty}{b (b; q)_\infty (1 - a q / b)} + \frac{1 - q / b}{1 - a q / b}$. -/
theorem hasSum_andrewsSubbaraoVidyasagar {a b q : 𝕜} (hq : ‖q‖ < 1) (hb0 : b ≠ 0)
    (hab : a * q ≠ b) (hb : TauCeti.qPochhammerInf b q ≠ 0) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * q ^ n)
      (q * TauCeti.qPochhammerInf a q / (b * TauCeti.qPochhammerInf b q * (1 - a * q / b)) +
        (1 - q / b) / (1 - a * q / b)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : HasSum (fun n : ℕ ↦
        TauCeti.qPochhammer a (0 : 𝕜) n / TauCeti.qPochhammer b (0 : 𝕜) n * (0 : 𝕜) ^ n) 1 :=
      (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ by
        cases n with
        | zero => simp
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    convert hsum using 1; simp
  · have hbaq : b - a * q ≠ 0 := sub_ne_zero.mpr hab.symm
    have htail_norm : Summable fun n : ℕ ↦
        ‖TauCeti.qPochhammer a q (n + 1) / TauCeti.qPochhammer b q (n + 1) * q ^ n‖ :=
      summable_norm_mul_pow_of_tendsto hq
        (((TauCeti.tendsto_qPochhammer hq a).comp (Filter.tendsto_add_atTop_nat 1)).div
          ((TauCeti.tendsto_qPochhammer hq b).comp (Filter.tendsto_add_atTop_nat 1)) hb)
    have htail : HasSum
        (fun n : ℕ ↦ TauCeti.qPochhammer a q (n + 1) / TauCeti.qPochhammer b q (n + 1) * q ^ n)
        ((1 - a - TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf b q) / (a * q - b)) := by
      have h := hasSum_of_telescope (sub_ne_zero.mpr hab) htail_norm
        (v := fun n ↦ TauCeti.qPochhammer a q (n + 1) / TauCeti.qPochhammer b q n)
        (fun n ↦ by
          simpa only [mul_assoc] using andrewsSubbaraoVidyasagar_telescope a b q n
            (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hb (n + 1)))
        (((TauCeti.tendsto_qPochhammer hq a).comp (Filter.tendsto_add_atTop_nat 1)).div
          (TauCeti.tendsto_qPochhammer hq b) hb)
      simpa only [zero_add, TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero, div_one] using h
    have hval : 1 + q * ((1 - a - TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf b q) /
        (a * q - b)) =
        q * TauCeti.qPochhammerInf a q / (b * TauCeti.qPochhammerInf b q * (1 - a * q / b)) +
          (1 - q / b) / (1 - a * q / b) := by
      have hbaq' : b - q * a ≠ 0 := by rwa [mul_comm]
      rw [one_sub_div hb0, show a * q - b = -(b - a * q) by ring]
      field_simp [hb0, hb, hbaq, hbaq']; ring
    rw [← hval]
    refine (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
        TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * q ^ n)).mp ?_
    simpa only [Finset.sum_range_one, TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one,
      add_sub_cancel_left] using (htail.mul_left q).congr_fun fun n ↦ by rw [pow_succ']; ring

/-- Andrews--Subbarao--Vidyasagar (1972) summation identity (`tsum` form) over any complete normed
field `𝕜`. -/
theorem tsum_andrewsSubbaraoVidyasagar {a b q : 𝕜} (hq : ‖q‖ < 1) (hb0 : b ≠ 0) (hab : a * q ≠ b)
    (hb : TauCeti.qPochhammerInf b q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * q ^ n) =
      q * TauCeti.qPochhammerInf a q / (b * TauCeti.qPochhammerInf b q * (1 - a * q / b)) +
        (1 - q / b) / (1 - a * q / b) :=
  (hasSum_andrewsSubbaraoVidyasagar hq hb0 hab hb).tsum_eq

end AndrewsSubbaraoVidyasagar

/-! ### Chan--Mao (2012) bilateral-pair summation identity -/

section ChanMao

/-- Finite telescoping identity underlying the Chan--Mao bilateral-pair summation over any field
`K`: whenever $x \ne 0$, $z \ne 0$, $(z; q)_{n+1} \ne 0$, and $(q / z; q)_{n+1} \ne 0$,
$\frac{(x; q)_n (q / x; q)_n}{(z; q)_n (q / z; q)_n} -
\frac{(x; q)_{n+1} (q / x; q)_{n+1}}{(z; q)_{n+1} (q / z; q)_{n+1}} =
x (1 - z / x)(1 - q / (x z)) \frac{(x; q)_n (q / x; q)_n q^n}{(z; q)_{n+1} (q / z; q)_{n+1}}$. -/
theorem chanMao_telescope {K : Type*} [Field K] {x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (q : K)
    (n : ℕ) (hz1 : TauCeti.qPochhammer z q (n + 1) ≠ 0)
    (hz2 : TauCeti.qPochhammer (q / z) q (n + 1) ≠ 0) :
    (TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) /
          (TauCeti.qPochhammer z q n * TauCeti.qPochhammer (q / z) q n) -
        (TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (q / x) q (n + 1)) /
          (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1)) =
      (x * (1 - z / x) * (1 - q / (x * z))) *
        (TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
          (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1))) := by
  have hz1_s := TauCeti.qPochhammer_succ z q n
  have hz2_s := TauCeti.qPochhammer_succ (q / z) q n
  have hprod_ne : (1 - z * q ^ n) * (1 - q / z * q ^ n) ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (hz1_s ▸ hz1)) (right_ne_zero_of_mul (hz2_s ▸ hz2))
  have hdiff : (1 - z * q ^ n) * (1 - q / z * q ^ n) -
      (1 - x * q ^ n) * (1 - q / x * q ^ n) =
      x * (1 - z / x) * (1 - q / (x * z)) * q ^ n := by field_simp [hx, hz]; ring
  rw [TauCeti.qPochhammer_succ x q n, TauCeti.qPochhammer_succ (q / x) q n, hz1_s, hz2_s,
    show TauCeti.qPochhammer z q n * (1 - z * q ^ n) *
        (TauCeti.qPochhammer (q / z) q n * (1 - q / z * q ^ n)) =
      (TauCeti.qPochhammer z q n * TauCeti.qPochhammer (q / z) q n) *
        ((1 - z * q ^ n) * (1 - q / z * q ^ n)) by ring,
    ← mul_div_mul_right _ _ hprod_ne, ← sub_div, mul_div_assoc']
  congr 1
  linear_combination TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * hdiff

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Chan--Mao (2012) bilateral-pair summation identity (`HasSum` form) over any complete normed
field `𝕜`. -/
theorem hasSum_chanMao {x z q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z)
    (hqxz : q ≠ x * z) (hz1 : TauCeti.qPochhammerInf z q ≠ 0)
    (hz2 : TauCeti.qPochhammerInf (q / z) q ≠ 0) :
    HasSum
      (fun n : ℕ ↦ TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1)))
      (1 / (x * (1 - z / x) * (1 - q / (x * z))) +
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) /
          (z * (1 - x / z) * (1 - q / (x * z)) *
            (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q))) := by
  have hxz_sub : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hqxz_sub : x * z - q ≠ 0 := sub_ne_zero.mpr hqxz.symm
  have h1zx : 1 - z / x = (x - z) / x := one_sub_div hx
  have h1qxz : 1 - q / (x * z) = (x * z - q) / (x * z) := one_sub_div (mul_ne_zero hx hz)
  have hc : x * (1 - z / x) * (1 - q / (x * z)) ≠ 0 := by
    rw [h1zx, h1qxz]
    exact mul_ne_zero (mul_ne_zero hx (div_ne_zero hxz_sub hx))
      (div_ne_zero hqxz_sub (mul_ne_zero hx hz))
  have hnorm : Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1))‖ :=
    (summable_norm_mul_pow_of_tendsto hq
      (((TauCeti.tendsto_qPochhammer hq x).mul (TauCeti.tendsto_qPochhammer hq (q / x))).div
        (((TauCeti.tendsto_qPochhammer hq z).comp (Filter.tendsto_add_atTop_nat 1)).mul
          ((TauCeti.tendsto_qPochhammer hq (q / z)).comp (Filter.tendsto_add_atTop_nat 1)))
        (mul_ne_zero hz1 hz2))).congr fun n ↦ by
      change ‖(TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) /
        (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1)) * q ^ n‖ = _
      rw [div_mul_eq_mul_div]
  have hsum := hasSum_of_telescope hc hnorm
    (fun n ↦ chanMao_telescope hx hz q n
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hz1 (n + 1))
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hz2 (n + 1)))
    (((TauCeti.tendsto_qPochhammer hq x).mul (TauCeti.tendsto_qPochhammer hq (q / x))).div
      ((TauCeti.tendsto_qPochhammer hq z).mul (TauCeti.tendsto_qPochhammer hq (q / z)))
      (mul_ne_zero hz1 hz2))
  convert hsum using 1
  simp only [TauCeti.qPochhammer_zero, mul_one, div_one]
  rw [h1zx, show 1 - x / z = -(x - z) / z by rw [one_sub_div hz]; ring, h1qxz]
  field_simp [hx, hz, hxz_sub, hqxz_sub, hz1, hz2]; ring

/-- Chan--Mao (2012) bilateral-pair summation identity (`tsum` form) over any complete normed field
`𝕜`. -/
theorem tsum_chanMao {x z q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z)
    (hqxz : q ≠ x * z) (hz1 : TauCeti.qPochhammerInf z q ≠ 0)
    (hz2 : TauCeti.qPochhammerInf (q / z) q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        (TauCeti.qPochhammer z q (n + 1) * TauCeti.qPochhammer (q / z) q (n + 1))) =
      1 / (x * (1 - z / x) * (1 - q / (x * z))) +
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) /
          (z * (1 - x / z) * (1 - q / (x * z)) *
            (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q)) :=
  (hasSum_chanMao hq hx hz hxz hqxz hz1 hz2).tsum_eq

private lemma chanMao_oddNeg_telescope {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (q : K) (n : ℕ)
    (hd : TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) ≠ 0) :
    (TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) /
          TauCeti.qPochhammer (-q) (q ^ 2) n -
        (TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (q / x) q (n + 1)) /
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) =
      ((x ^ 2 + q) / x) *
        (TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
  have hd_s := TauCeti.qPochhammer_succ (-q) (q ^ 2) n
  have h1d : 1 - -q * (q ^ 2) ^ n ≠ 0 := right_ne_zero_of_mul (hd_s ▸ hd)
  have hdiff : (1 - -q * (q ^ 2) ^ n) - (1 - x * q ^ n) * (1 - q / x * q ^ n) =
      ((x ^ 2 + q) / x) * q ^ n := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]; field_simp [hx]; ring
  rw [TauCeti.qPochhammer_succ x q n, TauCeti.qPochhammer_succ (q / x) q n, hd_s,
    ← mul_div_mul_right _ (TauCeti.qPochhammer (-q) (q ^ 2) n) h1d, ← sub_div, mul_div_assoc']
  congr 1
  linear_combination TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * hdiff

/-- Square-root-free Chan--Mao specialization (`HasSum` form) over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$, $x \ne 0$, and $x^2 + q \ne 0$,
$\sum_{n=0}^\infty \frac{(x; q)_n (q / x; q)_n q^n}{(-q; q^2)_{n+1}} =
\frac{x}{x^2 + q} \left(1 - \frac{(x; q)_\infty (q / x; q)_\infty}{(-q; q^2)_\infty}\right)$. -/
theorem hasSum_chanMao_oddNeg {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hxq : x ^ 2 + q ≠ 0) :
    HasSum
      (fun n : ℕ ↦ TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1))
      (x / (x ^ 2 + q) *
        (1 - (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) /
          TauCeti.qPochhammerInf (-q) (q ^ 2))) := by
  have hq2 := norm_sq_lt_one hq
  have hden : TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  have hnorm : Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)‖ :=
    (summable_norm_mul_pow_of_tendsto hq
      (((TauCeti.tendsto_qPochhammer hq x).mul (TauCeti.tendsto_qPochhammer hq (q / x))).div
        ((TauCeti.tendsto_qPochhammer hq2 (-q)).comp (Filter.tendsto_add_atTop_nat 1))
        hden)).congr fun n ↦ by
      change ‖(TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) /
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) * q ^ n‖ = _
      rw [div_mul_eq_mul_div]
  have hsum := hasSum_of_telescope (div_ne_zero hxq hx) hnorm
    (fun n ↦ chanMao_oddNeg_telescope hx q n
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hden (n + 1)))
    (((TauCeti.tendsto_qPochhammer hq x).mul (TauCeti.tendsto_qPochhammer hq (q / x))).div
      (TauCeti.tendsto_qPochhammer hq2 (-q)) hden)
  convert hsum using 1
  simp only [TauCeti.qPochhammer_zero, mul_one, div_one]; field_simp [hx, hxq]

/-- Square-root-free Chan--Mao specialization (`tsum` form) over any complete normed field `𝕜`. -/
theorem tsum_chanMao_oddNeg {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hxq : x ^ 2 + q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) =
      x / (x ^ 2 + q) *
        (1 - (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) /
          TauCeti.qPochhammerInf (-q) (q ^ 2)) :=
  (hasSum_chanMao_oddNeg hq hx hxq).tsum_eq

end ChanMao

/-! ### Ramanujan's quadratic--linear $q$-series transformation identity -/

section RamanujanTransformation

private lemma norm_qPochhammerInf_mul_pow_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (c : 𝕜) (m : ℕ) :
    ‖TauCeti.qPochhammerInf (c * q ^ m) q‖ ≤
      (1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖)) := by
  have hcm : ‖c * q ^ m‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)
  exact (TauCeti.norm_qPochhammerInf_le hq (c * q ^ m)).trans <|
    mul_le_mul ((norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcm (norm_nonneg q)) (sub_pos.mpr hq).le)
      (Real.exp_pos _).le (by positivity)

private lemma norm_qPochhammerInf_pow_odd_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (a : 𝕜) (m : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2)‖ ≤
      (1 + ‖a * q ^ 3‖) * Real.exp (‖q ^ 2‖ * ‖a * q ^ 3‖ / (1 - ‖q ^ 2‖)) := by
  rw [show a * q ^ (2 * m + 3) = a * q ^ 3 * (q ^ 2) ^ m by
    rw [mul_assoc, ← pow_mul, ← pow_add]; congr 2; omega]
  exact norm_qPochhammerInf_mul_pow_le (norm_sq_lt_one hq) (a * q ^ 3) m

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma exists_bound_inv_qPochhammer {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hq a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a q)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]
  · have hball := hN n (by omega); rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q n)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]

/-- Absolute summability of the left-hand side of Ramanujan's quadratic--linear transformation
(denominator-free form) for $\lVert q \rVert < 1$ and arbitrary $a, b \in \mathbb{K}$. -/
theorem summable_ramanujan_lhs (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n *
        TauCeti.qPochhammerInf (a * q ^ (2 * n + 3)) (q ^ 2) * q ^ n := by
  set C : ℝ := Real.exp (‖-q‖ / (1 - ‖q‖)) * Real.exp (‖-b * q‖ / (1 - ‖q‖)) *
    ((1 + ‖a * q ^ 3‖) * Real.exp (‖q ^ 2‖ * ‖a * q ^ 3‖ / (1 - ‖q ^ 2‖)))
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp (-q) hq n
  have h2 := norm_qPochhammer_le_exp (-b * q) hq n
  have h3 := norm_qPochhammerInf_pow_odd_le hq a n
  exact mul_le_mul_of_nonneg_right (by dsimp only [C]; gcongr) (pow_nonneg (norm_nonneg q) n)

/-- Absolute summability of the right-hand side of Ramanujan's quadratic--linear transformation
(denominator-free form) for $\lVert q \rVert < 1$ and arbitrary $a, b \in \mathbb{K}$. -/
theorem summable_ramanujan_rhs (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
        TauCeti.qPochhammerInf (-b * q ^ (2 * n + 2)) q * q ^ (2 * n) := by
  have hq2 := norm_sq_lt_one hq
  set C : ℝ := Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) * Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)) *
    ((1 + ‖-b * q ^ 2‖) * Real.exp (‖q‖ * ‖-b * q ^ 2‖ / (1 - ‖q‖)))
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, pow_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp q hq2 n
  have h2 := norm_qPochhammer_le_exp (a * q) hq2 n
  have h3 := norm_qPochhammerInf_mul_pow_le hq (-b * q ^ 2) (2 * n)
  rw [show -b * q ^ 2 * q ^ (2 * n) = -b * q ^ (2 * n + 2) by
    rw [mul_assoc, ← pow_add, add_comm]] at h3
  exact mul_le_mul_of_nonneg_right (by dsimp only [C]; gcongr)
    (pow_nonneg (norm_nonneg (q ^ 2)) n)

private lemma summable_prod_geometric (A B : ℝ) {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂ : r₂ < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable fun p : ℕ × ℕ ↦ (A * r₁ ^ p.1) * (B * r₂ ^ p.2) :=
  ((summable_geometric_of_lt_one hr₁0 hr₁).mul_left A).mul_of_nonneg
    ((summable_geometric_of_lt_one hr₂0 hr₂).mul_left B)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- Core denominator-free step of Ramanujan's quadratic--linear transformation: for
$\lVert q \rVert < 1$, any $a \in \mathbb{K}$, and any $k \in \mathbb{N}$,
$(q; q^2)_\infty \sum_{m=0}^\infty (-q; q)_m (a q^{2m+3}; q^2)_\infty q^{(k+1)m} =
\sum_{n=0}^\infty (q; q^2)_n (a q; q^2)_n (q^{2n+1}; q)_k q^{2n}$. -/
theorem ramanujan_quadratic_linear_core (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammerInf q (q ^ 2) *
        (∑' m : ℕ, TauCeti.qPochhammer (-q) q m *
          TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) * q ^ ((k + 1) * m)) =
      ∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 * n + 1)) q k * q ^ (2 * n) := by
  have hq2 := norm_sq_lt_one hq
  let f : ℕ → ℕ → 𝕜 := fun m n ↦
    TauCeti.qPochhammerInf q q * (q ^ ((k + 1) * m) / TauCeti.qPochhammer q q m) *
      (TauCeti.qPochhammer (a * q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        q ^ ((2 * m + 2) * n))
  have hf_sum : Summable (Function.uncurry f) := by
    obtain ⟨c1, hc1_pos, hc1⟩ := exists_bound_inv_qPochhammer hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    obtain ⟨c2, hc2_pos, hc2⟩ := exists_bound_inv_qPochhammer hq2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    refine Summable.of_norm_bounded (summable_prod_geometric (‖TauCeti.qPochhammerInf q q‖ * c1)
      (Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)) * c2) (norm_nonneg q) hq (norm_nonneg (q ^ 2)) hq2
      (by positivity) (by positivity)) fun p ↦ ?_
    change ‖f p.1 p.2‖ ≤ _
    dsimp only [f]
    rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_pow]
    have h1 := hc1 p.1; have h2 := norm_qPochhammer_le_exp (a * q) hq2 p.2; have h3 := hc2 p.2
    have hp1 : ‖q‖ ^ ((k + 1) * p.1) ≤ ‖q‖ ^ p.1 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left p.1 (by omega))
    have hp2 : ‖q‖ ^ ((2 * p.1 + 2) * p.2) ≤ ‖q ^ 2‖ ^ p.2 := by
      rw [norm_pow, ← pow_mul]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    exact (show _ ≤ ‖TauCeti.qPochhammerInf q q‖ * (‖q‖ ^ p.1 * c1) *
      (Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)) * c2 * ‖q ^ 2‖ ^ p.2) by gcongr).trans_eq (by ring)
  have hsum_n : ∀ m : ℕ, (∑' n : ℕ, f m n) = TauCeti.qPochhammerInf q (q ^ 2) *
      (TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) *
        q ^ ((k + 1) * m)) := fun m ↦ by
    have hz : ‖q ^ (2 * m + 2)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hpull : (∑' n : ℕ, f m n) =
        TauCeti.qPochhammerInf q q * (q ^ ((k + 1) * m) / TauCeti.qPochhammer q q m) *
          (TauCeti.qPochhammerInf (a * q * q ^ (2 * m + 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2)) := by
      rw [← tsum_qBinomial (a * q) hq2 hz, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by simp only [f, ← pow_mul]
    have hq2_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) m
    rw [show q ^ 2 * (q ^ 2) ^ m = q ^ (2 * m + 2) by
      rw [← pow_mul, ← pow_add]; congr 1; omega] at hq2_split
    rw [hpull, show TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) by
      simpa only [sq] using qPochhammerInf_eq_mul_even_odd q hq,
      hq2_split, qPochhammer_sq_sq q q m,
      show a * q * q ^ (2 * m + 2) = a * q ^ (2 * m + 3) by rw [mul_assoc, ← pow_succ']]
    field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz,
      qPochhammer_self_ne_zero_of_norm_lt_one hq m]
  have hsum_m : ∀ n : ℕ, (∑' m : ℕ, f m n) = TauCeti.qPochhammer q (q ^ 2) n *
      TauCeti.qPochhammer (a * q) (q ^ 2) n * TauCeti.qPochhammer (q ^ (2 * n + 1)) q k *
        q ^ (2 * n) := fun n ↦ by
    have ht : ‖q ^ (2 * n + k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hpull : (∑' m : ℕ, f m n) =
        (TauCeti.qPochhammerInf q q *
          (TauCeti.qPochhammer (a * q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
          q ^ (2 * n)) * (1 / TauCeti.qPochhammerInf (q ^ (2 * n + k + 1)) q) := by
      rw [← tsum_inv_qPochhammer_mul_pow hq ht, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hp : q ^ ((k + 1) * m) * q ^ ((2 * m + 2) * n) =
          q ^ (2 * n) * (q ^ (2 * n + k + 1)) ^ m := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      dsimp only [f]
      rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div,
        ← div_mul_eq_mul_div]
      linear_combination (TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammer (a * q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) /
        TauCeti.qPochhammer q q m) * hp
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (2 * n + k)
    rw [show q * q ^ (2 * n + k) = q ^ (2 * n + k + 1) by rw [← pow_succ'],
      TauCeti.qPochhammer_add q q (2 * n) k, ← pow_succ',
      show TauCeti.qPochhammer q q (2 * n) =
        TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n by
        simpa only [sq] using qPochhammer_two_mul q q n] at hsplit
    rw [hpull, hsplit]
    field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht,
      qPochhammer_self_ne_zero_of_norm_lt_one hq2 n]
  calc
    TauCeti.qPochhammerInf q (q ^ 2) *
        (∑' m : ℕ, TauCeti.qPochhammer (-q) q m *
          TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) * q ^ ((k + 1) * m))
        = ∑' m : ℕ, ∑' n : ℕ, f m n := by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ (hsum_n m).symm
    _ = ∑' n : ℕ, ∑' m : ℕ, f m n := hf_sum.tsum_comm.symm
    _ = _ := tsum_congr hsum_m

/-- Ramanujan's quadratic--linear $q$-series transformation (denominator-free form) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$, $\lVert b q \rVert < 1$, and any
$a \in \mathbb{K}$,
$(q; q^2)_\infty \sum_{n=0}^\infty (-q; q)_n (-b q; q)_n (a q^{2n+3}; q^2)_\infty q^n =
\sum_{n=0}^\infty (q; q^2)_n (a q; q^2)_n (-b q^{2n+2}; q)_\infty q^{2n}$. -/
theorem ramanujan_quadratic_linear_mul (a : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) *
        (∑' n : ℕ, TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n *
          TauCeti.qPochhammerInf (a * q ^ (2 * n + 3)) (q ^ 2) * q ^ n) =
      ∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
        TauCeti.qPochhammerInf (-b * q ^ (2 * n + 2)) q * q ^ (2 * n) := by
  have hq2 := norm_sq_lt_one hq
  have hnbq : ‖-b * q‖ < 1 := by simpa only [neg_mul, norm_neg] using hbq
  have hnbq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hnbq
  obtain ⟨c1, hc1_pos, hc1⟩ := exists_bound_inv_qPochhammer hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  let g : ℕ → ℕ → 𝕜 := fun m k ↦
    TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-b * q) q *
      (TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) *
        q ^ ((k + 1) * m)) * ((-b * q) ^ k / TauCeti.qPochhammer q q k)
  have hg_sum : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded (summable_prod_geometric
      (‖TauCeti.qPochhammerInf q (q ^ 2)‖ * ‖TauCeti.qPochhammerInf (-b * q) q‖ *
        Real.exp (‖-q‖ / (1 - ‖q‖)) *
        ((1 + ‖a * q ^ 3‖) * Real.exp (‖q ^ 2‖ * ‖a * q ^ 3‖ / (1 - ‖q ^ 2‖))))
      c1 (norm_nonneg q) hq (norm_nonneg (-b * q)) hnbq (by positivity) hc1_pos.le) fun p ↦ ?_
    change ‖g p.1 p.2‖ ≤ _; dsimp only [g]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_pow]
    have h1 := norm_qPochhammer_le_exp (-q) hq p.1
    have h2 := norm_qPochhammerInf_pow_odd_le hq a p.1; have h3 := hc1 p.2
    have hpow : ‖q‖ ^ ((p.2 + 1) * p.1) ≤ ‖q‖ ^ p.1 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left p.1 (by omega))
    exact (show _ ≤ ‖TauCeti.qPochhammerInf q (q ^ 2)‖ * ‖TauCeti.qPochhammerInf (-b * q) q‖ *
        (Real.exp (‖-q‖ / (1 - ‖q‖)) * ((1 + ‖a * q ^ 3‖) *
          Real.exp (‖q ^ 2‖ * ‖a * q ^ 3‖ / (1 - ‖q ^ 2‖))) * ‖q‖ ^ p.1) *
        (‖-b * q‖ ^ p.2 * c1) by gcongr).trans_eq (by ring)
  let h : ℕ → ℕ → 𝕜 := fun k n ↦
    TauCeti.qPochhammerInf (-b * q) q *
      (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n * q ^ (2 * n)) *
      (TauCeti.qPochhammer (q ^ (2 * n + 1)) q k / TauCeti.qPochhammer q q k * (-b * q) ^ k)
  have hh_sum : Summable (Function.uncurry h) := by
    refine Summable.of_norm_bounded (summable_prod_geometric (Real.exp (1 / (1 - ‖q‖)) * c1)
      (‖TauCeti.qPochhammerInf (-b * q) q‖ * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) *
        Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)))
      (norm_nonneg (-b * q)) hnbq (norm_nonneg (q ^ 2)) hq2 (by positivity) (by positivity))
      fun p ↦ ?_
    change ‖h p.1 p.2‖ ≤ _; dsimp only [h]
    rw [div_eq_mul_inv, pow_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow (q ^ 2), norm_pow (-b * q)]
    have h1 := norm_qPochhammer_le_exp q hq2 p.2
    have h2 := norm_qPochhammer_le_exp (a * q) hq2 p.2; have h4 := hc1 p.1
    have h3 : ‖TauCeti.qPochhammer (q ^ (2 * p.2 + 1)) q p.1‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp (q ^ (2 * p.2 + 1)) hq p.1).trans <| Real.exp_le_exp.mpr <|
        div_le_div_of_nonneg_right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)
          (sub_pos.mpr hq).le
    exact (show _ ≤ ‖TauCeti.qPochhammerInf (-b * q) q‖ * (Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) *
        Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)) * ‖q ^ 2‖ ^ p.2) *
        (Real.exp (1 / (1 - ‖q‖)) * c1 * ‖-b * q‖ ^ p.1) by gcongr).trans_eq (by ring)
  have hg_k : ∀ m : ℕ, (∑' k : ℕ, g m k) = TauCeti.qPochhammerInf q (q ^ 2) *
      (TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer (-b * q) q m *
        TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) * q ^ m) := fun m ↦ by
    have ht : ‖-b * q * q ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt
        hnbq
    have hpull : (∑' k : ℕ, g m k) =
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-b * q) q *
          (TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) *
            q ^ m)) * (1 / TauCeti.qPochhammerInf (-b * q * q ^ m) q) := by
      rw [← tsum_inv_qPochhammer_mul_pow hq ht, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hp : q ^ ((k + 1) * m) * (-b * q) ^ k = q ^ m * (-b * q * q ^ m) ^ k := by
        rw [add_mul, one_mul, pow_add, mul_pow (-b * q) (q ^ m) k, ← pow_mul, mul_comm m k]; ring
      dsimp only [g]; rw [mul_div_assoc', mul_div_assoc']
      linear_combination (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-b * q) q *
        (TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2)) /
        TauCeti.qPochhammer q q k) * hp
    rw [hpull, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-b * q) m, mul_one_div,
      div_eq_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht)]; ring
  have hg_eq_h : ∀ k : ℕ, (∑' m : ℕ, g m k) = ∑' n : ℕ, h k n := fun k ↦ by
    calc
      (∑' m : ℕ, g m k)
          = TauCeti.qPochhammerInf (-b * q) q * ((-b * q) ^ k / TauCeti.qPochhammer q q k) *
              (TauCeti.qPochhammerInf q (q ^ 2) *
                ∑' m : ℕ, TauCeti.qPochhammer (-q) q m *
                  TauCeti.qPochhammerInf (a * q ^ (2 * m + 3)) (q ^ 2) * q ^ ((k + 1) * m)) := by
            rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by dsimp only [g]; ring
      _ = ∑' n : ℕ, h k n := by
            rw [ramanujan_quadratic_linear_core a hq k, ← tsum_mul_left]
            exact tsum_congr fun _ ↦ by dsimp only [h]; ring
  have hh_k : ∀ n : ℕ, (∑' k : ℕ, h k n) = TauCeti.qPochhammer q (q ^ 2) n *
      TauCeti.qPochhammer (a * q) (q ^ 2) n * TauCeti.qPochhammerInf (-b * q ^ (2 * n + 2)) q *
        q ^ (2 * n) := fun n ↦ by
    dsimp only [h]
    rw [tsum_mul_left, tsum_qBinomial (q ^ (2 * n + 1)) hq hnbq,
      show q ^ (2 * n + 1) * (-b * q) = -b * q ^ (2 * n + 2) by rw [pow_succ]; ring,
      mul_div_assoc', div_eq_iff hnbq_inf]; ring
  calc
    TauCeti.qPochhammerInf q (q ^ 2) *
        (∑' n : ℕ, TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n *
          TauCeti.qPochhammerInf (a * q ^ (2 * n + 3)) (q ^ 2) * q ^ n)
        = ∑' m : ℕ, ∑' k : ℕ, g m k := by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ (hg_k m).symm
    _ = ∑' k : ℕ, ∑' m : ℕ, g m k := hg_sum.tsum_comm.symm
    _ = ∑' k : ℕ, ∑' n : ℕ, h k n := tsum_congr hg_eq_h
    _ = ∑' n : ℕ, ∑' k : ℕ, h k n := hh_sum.tsum_comm.symm
    _ = _ := tsum_congr hh_k

private lemma qPochhammerInf_mul_div_qPochhammer {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (c : 𝕜) (k : ℕ) :
    TauCeti.qPochhammerInf a q * (c / TauCeti.qPochhammer a q k) =
      c * TauCeti.qPochhammerInf (a * q ^ k) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k, mul_div_assoc',
    div_eq_iff (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq ha k)]; ring

/-- Ramanujan's quadratic--linear $q$-series transformation (textbook quotient form) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$, $\lVert b q \rVert < 1$, and
$(a q; q^2)_\infty \ne 0$,
$(q; q^2)_\infty (a q; q^2)_\infty \sum_{n=0}^\infty \frac{(-q; q)_n (-b q; q)_n q^n}
{(a q; q^2)_{n+1}} =
(-b q; q)_\infty \sum_{n=0}^\infty \frac{(q; q^2)_n (a q; q^2)_n q^{2n}}
{(-b q; q)_{2n+1}}$. -/
theorem ramanujan_quadratic_linear {a b q : 𝕜} (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1)
    (haq : TauCeti.qPochhammerInf (a * q) (q ^ 2) ≠ 0) :
    TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (a * q) (q ^ 2) *
        (∑' n : ℕ, TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n * q ^ n /
          TauCeti.qPochhammer (a * q) (q ^ 2) (n + 1)) =
      TauCeti.qPochhammerInf (-b * q) q *
        (∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
          q ^ (2 * n) / TauCeti.qPochhammer (-b * q) q (2 * n + 1)) := by
  have hq2 := norm_sq_lt_one hq
  have hnbq_inf : TauCeti.qPochhammerInf (-b * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa only [neg_mul, norm_neg] using hbq)
  rw [mul_assoc]
  calc
    TauCeti.qPochhammerInf q (q ^ 2) * (TauCeti.qPochhammerInf (a * q) (q ^ 2) *
        ∑' n : ℕ, TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n * q ^ n /
          TauCeti.qPochhammer (a * q) (q ^ 2) (n + 1))
        = TauCeti.qPochhammerInf q (q ^ 2) *
            ∑' n : ℕ, TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-b * q) q n *
              TauCeti.qPochhammerInf (a * q ^ (2 * n + 3)) (q ^ 2) * q ^ n := by
          rw [← tsum_mul_left]; congr 1; refine tsum_congr fun n ↦ ?_
          rw [qPochhammerInf_mul_div_qPochhammer hq2 haq _ (n + 1),
            show a * q * (q ^ 2) ^ (n + 1) = a * q ^ (2 * n + 3) by
              rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by omega]]
          ring
    _ = ∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
          TauCeti.qPochhammerInf (-b * q ^ (2 * n + 2)) q * q ^ (2 * n) :=
          ramanujan_quadratic_linear_mul a hq hbq
    _ = TauCeti.qPochhammerInf (-b * q) q *
          ∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n *
            q ^ (2 * n) / TauCeti.qPochhammer (-b * q) q (2 * n + 1) := by
          rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
          rw [qPochhammerInf_mul_div_qPochhammer hq hnbq_inf _ (2 * n + 1),
            show -b * q * q ^ (2 * n + 1) = -b * q ^ (2 * n + 2) by rw [mul_assoc, ← pow_succ']]
          ring

end RamanujanTransformation

/-! ### Bilateral $q$-Pochhammer derivatives at $x = -1$ and termwise differentiation -/

section BilateralDifferentiation

private lemma differentiableAt_qPochhammer_comp {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x)
    (q : ℂ) (n : ℕ) : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.qPochhammer (f z) q n) x := by
  induction n with
  | zero => simpa only [TauCeti.qPochhammer_zero] using differentiableAt_const (1 : ℂ)
  | succ n ih =>
    rw [show (fun z : ℂ ↦ TauCeti.qPochhammer (f z) q (n + 1)) =
        fun z : ℂ ↦ TauCeti.qPochhammer (f z) q n * (1 - f z * q ^ n) from
      funext fun z ↦ TauCeti.qPochhammer_succ (f z) q n]
    exact ih.mul ((differentiableAt_const (1 : ℂ)).sub (hf.mul_const (q ^ n)))

private lemma hasDerivAt_inv_symm_zero {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f (-1))
    (hsym : ∀ᶠ x : ℂ in nhds (-1), f x⁻¹ = f x) : HasDerivAt f 0 (-1) := by
  have hinv : HasDerivAt (fun x : ℂ ↦ x⁻¹) (-1) (-1) := by
    simpa using hasDerivAt_inv (show (-1 : ℂ) ≠ 0 by norm_num)
  have hcomp : HasDerivAt (fun x : ℂ ↦ f x⁻¹) (-deriv f (-1)) (-1) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (show HasDerivAt f (deriv f (-1)) ((-1 : ℂ)⁻¹) by simpa using hf.hasDerivAt).comp (-1) hinv
  have hzero : deriv f (-1) = 0 := by
    linear_combination (1 / 2 : ℂ) *
      hf.hasDerivAt.unique (hcomp.congr_of_eventuallyEq (hsym.mono fun _ hx ↦ hx.symm))
  simpa only [hzero] using hf.hasDerivAt

private lemma hasDerivAt_qPochhammer_prod_symm (q : ℂ) (n : ℕ) :
    HasDerivAt (fun x : ℂ ↦ TauCeti.qPochhammer (x * q) q n * TauCeti.qPochhammer (q / x) q n)
      0 (-1) :=
  hasDerivAt_inv_symm_zero
    ((differentiableAt_qPochhammer_comp ((differentiableAt_id (x := (-1 : ℂ))).mul_const q) q n).mul
      (differentiableAt_qPochhammer_comp
        ((differentiableAt_const q).div (differentiableAt_id (x := (-1 : ℂ))) (by norm_num)) q n))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [div_inv_eq_mul, mul_comm q x, div_eq_mul_inv, mul_comm x⁻¹ q, mul_comm])

/-- Derivative at $x = -1$ of the finite bilateral $q$-Pochhammer product
$x \mapsto (x; q)_{n+1} (q / x; q)_{n+1}$ on $\mathbb{C}$: for every $q \in \mathbb{C}$ and
$n \in \mathbb{N}$, the derivative equals $(q^{n+1} - 1) (-q; q)_n^2$. -/
theorem hasDerivAt_qPochhammer_mul_div_neg_one (q : ℂ) (n : ℕ) :
    HasDerivAt
      (fun x : ℂ ↦ TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (q / x) q (n + 1))
      ((q ^ (n + 1) - 1) * TauCeti.qPochhammer (-q) q n ^ 2) (-1) := by
  rw [show (fun x : ℂ ↦ TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (q / x) q (n + 1)) =
      fun x : ℂ ↦ ((1 - x) * (1 - q / x * q ^ n)) *
        (TauCeti.qPochhammer (x * q) q n * TauCeti.qPochhammer (q / x) q n) from funext fun x ↦ by
    rw [TauCeti.qPochhammer_succ' x q n, TauCeti.qPochhammer_succ (q / x) q n]; ring]
  have h1 : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) (-1) := by
    simpa using (hasDerivAt_id (-1 : ℂ)).const_sub 1
  have h2 : HasDerivAt (fun x : ℂ ↦ 1 - q / x * q ^ n) (q ^ (n + 1)) (-1) := by
    have hinv : HasDerivAt (fun x : ℂ ↦ x⁻¹) (-1) (-1) := by
      simpa using hasDerivAt_inv (show (-1 : ℂ) ≠ 0 by norm_num)
    have hdiv : HasDerivAt (fun x : ℂ ↦ q / x) (-q) (-1) := by
      simpa only [div_eq_mul_inv, mul_neg, mul_one] using hinv.const_mul q
    simpa only [neg_mul, pow_succ', neg_neg] using (hdiv.mul_const (q ^ n)).const_sub 1
  have h12 : HasDerivAt (fun x : ℂ ↦ (1 - x) * (1 - q / x * q ^ n)) (q ^ (n + 1) - 1) (-1) := by
    convert h1.mul h2 using 1
    rw [div_neg, div_one, neg_mul, sub_neg_eq_add, pow_succ']; ring
  convert h12.mul (hasDerivAt_qPochhammer_prod_symm q n) using 1
  simp only [div_neg, div_one, neg_one_mul, mul_zero, add_zero, sq]

/-- Derivative at $x = -1$ of the infinite bilateral $q$-Pochhammer product
$x \mapsto (x; q)_\infty (q / x; q)_\infty$ on $\mathbb{C}$: for $\lVert q \rVert < 1$,
the derivative equals $-(-q; q)_\infty^2$. -/
theorem hasDerivAt_qPochhammerInf_mul_div_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun x : ℂ ↦ TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q)
      (-(TauCeti.qPochhammerInf (-q) q ^ 2)) (-1) := by
  rw [show (fun x : ℂ ↦ TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) =
      fun x : ℂ ↦ (1 - x) *
        (TauCeti.qPochhammerInf (x * q) q * TauCeti.qPochhammerInf (q / x) q) from funext fun x ↦ by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq x, mul_assoc]]
  have hH : HasDerivAt
      (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * q) q * TauCeti.qPochhammerInf (q / x) q) 0 (-1) :=
    hasDerivAt_inv_symm_zero
      (((TauCeti.differentiable_qPochhammerInf_left hq _).comp (-1 : ℂ)
        (differentiableAt_id.mul (differentiableAt_const q))).mul
        ((TauCeti.differentiable_qPochhammerInf_left hq _).comp (-1 : ℂ)
          ((differentiableAt_const q).div differentiableAt_id (by norm_num))))
      (Filter.Eventually.of_forall fun x ↦ by
        rw [div_inv_eq_mul, mul_comm q x, div_eq_mul_inv, mul_comm x⁻¹ q, mul_comm])
  have h1 : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) (-1) := by
    simpa using (hasDerivAt_id (-1 : ℂ)).const_sub 1
  convert h1.mul hH using 1
  simp only [neg_one_mul, div_neg, div_one, mul_zero, add_zero, sq]

/-- Termwise differentiation at $x = -1$ of the square-root-free Chan--Mao bilateral series on
$\mathbb{C}$ for $\lVert q \rVert < 1$: the series is complex-differentiable at $x = -1$ and its
derivative equals the termwise sum of derivatives. -/
theorem hasDerivAt_tsum_chanMao_oddNeg_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt
      (fun x : ℂ ↦ ∑' n : ℕ,
        TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1))
      (∑' n : ℕ,
        deriv (fun x : ℂ ↦ TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) (-1) *
          q ^ n / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) (-1) := by
  have hq2 := norm_sq_lt_one hq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_inv_qPochhammer (a := -q) hq2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg]))
  let U : Set ℂ := Metric.ball (-1 : ℂ) (1 / 2)
  have hU_ne0 : ∀ w ∈ U, w ≠ 0 := fun w hw h0 ↦ by
    rw [Metric.mem_ball, h0, dist_eq_norm, zero_sub, neg_neg, norm_one] at hw; norm_num at hw
  let F : ℕ → ℂ → ℂ := fun n x ↦
    TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n * q ^ n /
      TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n w hw ↦
    ((((differentiableAt_qPochhammer_comp (differentiableAt_id (x := w)) q n).mul
      (differentiableAt_qPochhammer_comp
        ((differentiableAt_const q).div differentiableAt_id (hU_ne0 w hw)) q n)).mul_const
          (q ^ n)).div_const _).differentiableWithinAt
  set M : ℝ := Real.exp ((3 / 2 : ℝ) / (1 - ‖q‖)) * Real.exp ((2 * ‖q‖) / (1 - ‖q‖)) * C
  have hu : Summable fun n : ℕ ↦ M * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ M * ‖q‖ ^ n := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_le : ‖w‖ ≤ 3 / 2 := by
      have h1 := norm_le_norm_sub_add w (-1 : ℂ); rw [norm_neg, norm_one] at h1; linarith
    have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
      have h1 := norm_le_norm_sub_add (-1 : ℂ) w
      rw [norm_neg, norm_one, norm_sub_rev] at h1; linarith
    have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    have h1 : ‖TauCeti.qPochhammer w q n‖ ≤ Real.exp ((3 / 2 : ℝ) / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp w hq n).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hw_le h1q.le))
    have h2 : ‖TauCeti.qPochhammer (q / w) q n‖ ≤ Real.exp ((2 * ‖q‖) / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp (q / w) hq n).trans <| Real.exp_le_exp.mpr <|
        div_le_div_of_nonneg_right (by
          rw [norm_div]
          exact (div_le_div_of_nonneg_left (norm_nonneg q) (by norm_num) hw_ge).trans_eq (by ring))
          h1q.le
    have h3 := hC (n + 1)
    dsimp only [F]; rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
    exact (show _ ≤ Real.exp ((3 / 2 : ℝ) / (1 - ‖q‖)) * Real.exp ((2 * ‖q‖) / (1 - ‖q‖)) *
      ‖q‖ ^ n * C by gcongr).trans_eq (by dsimp only [M]; ring)
  have hneg1 : (-1 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hdiff : DifferentiableAt ℂ (fun x : ℂ ↦ ∑' n : ℕ, F n x) (-1) :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball
      hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds hneg1)
  have hderiv_eq : deriv (fun x : ℂ ↦ ∑' n : ℕ, F n x) (-1) =
      ∑' n : ℕ,
        deriv (fun x : ℂ ↦ TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) (-1) *
          q ^ n / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
    rw [← (Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le hneg1).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [show F n = fun x : ℂ ↦ (TauCeti.qPochhammer x q n * TauCeti.qPochhammer (q / x) q n) *
          (q ^ n / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) from funext fun _ ↦ by
        dsimp only [F]; ring, deriv_mul_const_field, mul_div_assoc]
  exact hderiv_eq ▸ hdiff.hasDerivAt

end BilateralDifferentiation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete convergent nonzero witness for the Andrews--Subbarao--Vidyasagar summation on
$\mathbb{C}$ at $(a, b, q) = (0, 1 / 2, 1 / 2)$. -/
theorem hasSum_andrewsSubbaraoVidyasagar_witness :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer (0 : ℂ) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2) (1 / 2) n * (1 / 2) ^ n)
      (1 / TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ∧
      (1 / TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hb := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine ⟨?_, one_div_ne_zero hb⟩
  convert hasSum_andrewsSubbaraoVidyasagar (a := (0 : ℂ)) (b := (1 / 2 : ℂ)) (q := (1 / 2 : ℂ))
    hq (by norm_num) (by norm_num) hb using 1
  simp only [TauCeti.qPochhammerInf_zero_left]; field_simp [hb]; norm_num

/-- Concrete convergent nonzero witness for the square-root-free Chan--Mao summation on
$\mathbb{C}$ at $(x, q) = (1, 1 / 2)$: the series collapses to its $n = 0$ term and evaluates to
$2 / 3$. -/
theorem hasSum_chanMao_oddNeg_witness :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer (1 : ℂ) (1 / 2) n *
        TauCeti.qPochhammer ((1 / 2) / 1) (1 / 2) n * (1 / 2) ^ n /
        TauCeti.qPochhammer (-(1 / 2)) ((1 / 2) ^ 2) (n + 1))
      (2 / 3 : ℂ) ∧ (2 / 3 : ℂ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  convert hasSum_chanMao_oddNeg (x := (1 : ℂ)) (q := (1 / 2 : ℂ))
    (by norm_num) one_ne_zero (by norm_num) using 1
  simp only [TauCeti.qPochhammerInf_one_left, zero_mul, zero_div, sub_zero, mul_one]; norm_num

/-- Sharpness boundary divergence witness at $q = 1$: the Andrews--Subbarao--Vidyasagar series
with $a = 0$ and $b = 1 / 2$ diverges at $q = 1$ since its $n$-th term has norm $2^n \ge 1$. -/
theorem not_summable_andrewsSubbaraoVidyasagar_at_one :
    ¬ Summable fun n : ℕ ↦
      TauCeti.qPochhammer (0 : ℂ) 1 n / TauCeti.qPochhammer (1 / 2 : ℂ) 1 n * (1 : ℂ) ^ n := by
  intro hs
  have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using hs.tendsto_atTop_zero.norm) (Filter.Eventually.of_forall fun n ↦ by
      rw [show ‖(1 : ℂ) - 2⁻¹‖ = 1 / 2 by norm_num, one_div_pow, inv_div, div_one]
      exact one_le_pow₀ (by norm_num))
  linarith

end Witnesses

end QCalculus
