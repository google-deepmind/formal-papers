module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PaperLib.Analysis.QCalculus.RogersFine

/-!
# The Rogers--Fine Identity and Triangular-Exponent Specialization

Specializations and triangular-exponent corollary of `QCalculus.tsum_rogersFine_prod` (from
`PaperLib.Analysis.QCalculus.RogersFine`) over any complete normed field `𝕜`, under standard Lean
axioms:

1. **Contiguous recurrence and product-form Rogers--Fine**: `QCalculus.summable_rogersFine_lhs'`,
   `QCalculus.rogersFine_recurrence`, and `QCalculus.tsum_rogersFine_mul_prod`, exported in
   parameter order `(a, b, t, q)` directly from `QCalculus.summable_rogersFine_rhs`,
   `QCalculus.rogersFine_contiguous`, and `QCalculus.tsum_rogersFine_prod`.
2. **Triangular-exponent specialization**: specializing `(a, b, t, q) ↦ (x q, x q^2, x q, q^2)`
   yields
   $$\sum_{n=0}^\infty x^n q^{n(n+1)/2} =
     \sum_{n=0}^\infty \frac{(x q; q^2)_n}{(x q^2; q^2)_n} (x q)^n$$
   whenever $\lVert q \rVert < 1$ and $\lVert x q \rVert < 1$.

## Main declarations

* `QCalculus.summable_rogersFine_lhs'`, `QCalculus.rogersFine_recurrence`,
  `QCalculus.tsum_rogersFine_mul_prod`: parameter-order specializations of the consolidated
  Rogers--Fine theory.
* `QCalculus.summable_norm_triangular_pow`, `QCalculus.summable_triangular_pow`: absolute and
  ordinary summability of $\sum_{n=0}^\infty x^n q^{n(n+1)/2}$.
* `QCalculus.tsum_rogersFine_triangular`: the triangular-exponent specialization of the
  Rogers--Fine identity.

## References

* Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions*, arXiv:2601.08456
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

section Normed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Non-vanishing of `1 - b * q ^ k` from `b * q ^ k ≠ 1`. -/
private lemma one_sub_mul_pow_ne_zero {b q : 𝕜} (hb : ∀ k : ℕ, b * q ^ k ≠ 1) (k : ℕ) :
    1 - b * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (hb k).symm

/-- Non-vanishing of `t * q ^ k ≠ 1` when `‖q‖ < 1` and `‖t‖ < 1`. -/
private lemma mul_pow_ne_one_of_norm_lt_one {t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (k : ℕ) :
    t * q ^ k ≠ 1 := by
  intro h
  have h1 : ‖t * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖t‖ * ‖q‖ ^ k ≤ ‖t‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg t)
      _ = ‖t‖ := mul_one _
      _ < 1 := ht
  rw [h, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Absolute summability of the triangular-exponent series `∑' n, x ^ n * q ^ (n * (n + 1) / 2)`
for `‖q‖ < 1`. -/
theorem summable_norm_triangular_pow (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖x ^ n * q ^ (n * (n + 1) / 2)‖ := by
  have hhalf : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hhalf ?_
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n + 1) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖x‖ * ‖q‖ ^ ((n + 1) / 2)) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp hdiv
    simpa using hpow.const_mul ‖x‖
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_pow]
  have hexp : n * ((n + 1) / 2) ≤ n * (n + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    have h2 : (n + 1) / 2 * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
    calc
      n * ((n + 1) / 2) * 2 = n * ((n + 1) / 2 * 2) := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul_left n h2
  calc
    ‖x‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2)
      ≤ ‖x‖ ^ n * ‖q‖ ^ (n * ((n + 1) / 2)) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (pow_nonneg (norm_nonneg x) n)
    _ = (‖x‖ * ‖q‖ ^ ((n + 1) / 2)) ^ n := by rw [mul_pow, ← pow_mul, mul_comm ((n + 1) / 2) n]
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg x) (pow_nonneg (norm_nonneg q) _)) hn.le n

/-- Pure field cancellation in the triangular-exponent specialization of Rogers--Fine. -/
private lemma rf_triangular_cancel {A B D u v w z : 𝕜} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    (A * (v * B) * w * z * (D * u)) / (B * (A * D)) = v * w * z * u := by
  field_simp

/-- Term-level simplification for the triangular-exponent specialization of Rogers--Fine. -/
private lemma rogersFine_triangular_term {x q : 𝕜} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) (n : ℕ) :
    x ^ (2 * n) * q ^ ((2 * n) * (2 * n + 1) / 2) +
        x ^ (2 * n + 1) * q ^ ((2 * n + 1) * (2 * n + 1 + 1) / 2) =
      (TauCeti.qPochhammer (x * q) (q ^ 2) n *
          (∏ k ∈ Finset.range n, (x * q ^ 2 - (x * q) * (x * q) * (q ^ 2) ^ (k + 1))) *
          (x * q) ^ n * (q ^ 2) ^ (n * (n - 1)) * (1 - (x * q) * (x * q) * (q ^ 2) ^ (2 * n))) /
        (TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (x * q) (q ^ 2) (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hxq2 : ‖x * q ^ 2‖ < 1 := by
    have hmul : x * q ^ 2 = (x * q) * q := by ring
    rw [hmul, norm_mul]
    calc
      ‖x * q‖ * ‖q‖ ≤ ‖x * q‖ * 1 := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ = ‖x * q‖ := mul_one _
      _ < 1 := hxq
  have hb : ∀ k : ℕ, (x * q ^ 2) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq2
  have ha : ∀ k : ℕ, (x * q) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq
  have hprod :
      (∏ k ∈ Finset.range n, (x * q ^ 2 - (x * q) * (x * q) * (q ^ 2) ^ (k + 1))) =
        (x * q ^ 2) ^ n * TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n := by
    have hpow : (x * q ^ 2) ^ n = ∏ _k ∈ Finset.range n, (x * q ^ 2) := by simp
    rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  have hbn : TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k
  have han : TauCeti.qPochhammer (x * q) (q ^ 2) n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ ha k
  have h1an : (1 - (x * q) * (q ^ 2) ^ n : 𝕜) ≠ 0 := one_sub_mul_pow_ne_zero ha n
  have hdiff :
      1 - (x * q) * (x * q) * (q ^ 2) ^ (2 * n) =
        (1 - (x * q) * (q ^ 2) ^ n) * (1 + (x * q) * (q ^ 2) ^ n) := by
    rw [two_mul, pow_add]
    ring
  rw [hprod, TauCeti.qPochhammer_succ (x * q) (q ^ 2) n, hdiff,
    rf_triangular_cancel han hbn h1an]
  have hq_even : 3 * n + 2 * (n * (n - 1)) = (2 * n) * (2 * n + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hdiv : (2 * (m + 1)) * (2 * (m + 1) + 1) / 2 = (m + 1) * (2 * (m + 1) + 1) := by
        rw [mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      rw [hdiv]
      simp only [Nat.add_sub_cancel]
      ring
  have hq_odd :
      (2 * n) * (2 * n + 1) / 2 + (2 * n + 1) = (2 * n + 1) * (2 * n + 1 + 1) / 2 := by
    have hdiv1 : (2 * n) * (2 * n + 1) / 2 = n * (2 * n + 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    have hdiv2 : (2 * n + 1) * (2 * n + 1 + 1) / 2 = (2 * n + 1) * (n + 1) := by
      have hfac : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
      rw [hfac, ← mul_assoc, mul_comm (2 * n + 1) 2, mul_assoc,
        Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [hdiv1, hdiv2]
    ring
  have hbase :
      (x * q ^ 2) ^ n * (x * q) ^ n * (q ^ 2) ^ (n * (n - 1)) =
        x ^ (2 * n) * q ^ ((2 * n) * (2 * n + 1) / 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← hq_even]
    calc
      x ^ n * q ^ (2 * n) * (x ^ n * q ^ n) * q ^ (2 * (n * (n - 1)))
        = (x ^ n * x ^ n) * (q ^ (2 * n) * q ^ n * q ^ (2 * (n * (n - 1)))) := by ring
      _ = x ^ (2 * n) * q ^ (3 * n + 2 * (n * (n - 1))) := by
          rw [← pow_add, ← two_mul, ← pow_add, ← pow_add]
          congr 2
          ring
  rw [hbase, mul_add, mul_one, ← pow_mul, pow_succ, ← hq_odd, pow_add, pow_add, pow_one]
  ring_nf

end Normed

section Complete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the left-hand series in the Rogers--Fine identity. -/
theorem summable_rogersFine_lhs' (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n :=
  summable_rogersFine_rhs a hq ht hb

/-- The one-step contiguous recurrence for the Rogers--Fine series, without dividing by `b`. -/
theorem rogersFine_recurrence (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (1 - t) * (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      (1 - a * t) +
        (1 - a) * (b - a * t * q) * t / (1 - b) *
          (∑' n : ℕ, TauCeti.qPochhammer (a * q) q n /
            TauCeti.qPochhammer (b * q) q n * (t * q) ^ n) :=
  rogersFine_contiguous a hq ht hb

/-- **General Rogers--Fine identity (denominator-free product form)** over any complete normed
field `𝕜`, valid for all `b : 𝕜` (including `b = 0`) with `∀ k, b * q ^ k ≠ 1`. -/
theorem tsum_rogersFine_mul_prod (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      ∑' n : ℕ,
        (TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
            t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1)) := by
  rw [← tsum_rogersFine_prod a hq ht hb]
  refine tsum_congr fun n ↦ ?_
  have hexp : n ^ 2 - n = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, sq, Nat.mul_succ, Nat.add_sub_cancel]
  rw [hexp]
  ring

/-- Summability of the triangular-exponent series `∑' n, x ^ n * q ^ (n * (n + 1) / 2)` for
`‖q‖ < 1`. -/
theorem summable_triangular_pow (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ x ^ n * q ^ (n * (n + 1) / 2) :=
  (summable_norm_triangular_pow x hq).of_norm

/-- **Triangular-exponent specialization of the Rogers--Fine identity**:
for `‖q‖ < 1` and `‖x * q‖ < 1`,
`∑' n, x ^ n * q ^ (n * (n + 1) / 2) = ∑' n, (x * q; q^2)_n / (x * q^2; q^2)_n * (x * q)^n`. -/
theorem tsum_rogersFine_triangular {x q : 𝕜} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    (∑' n : ℕ, x ^ n * q ^ (n * (n + 1) / 2)) =
      ∑' n : ℕ,
        TauCeti.qPochhammer (x * q) (q ^ 2) n /
          TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n * (x * q) ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hxq2 : ‖x * q ^ 2‖ < 1 := by
    have hmul : x * q ^ 2 = (x * q) * q := by ring
    rw [hmul, norm_mul]
    calc
      ‖x * q‖ * ‖q‖ ≤ ‖x * q‖ * 1 := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ = ‖x * q‖ := mul_one _
      _ < 1 := hxq
  have hb : ∀ k : ℕ, (x * q ^ 2) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq2
  rw [tsum_rogersFine_mul_prod (x * q) hq2 hxq hb]
  let f : ℕ → 𝕜 := fun m ↦ x ^ m * q ^ (m * (m + 1) / 2)
  have hs : Summable f := summable_triangular_pow x hq
  have heven : Summable fun n : ℕ ↦ f (2 * n) := hs.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun n : ℕ ↦ f (2 * n + 1) := hs.comp_injective fun _ _ h ↦ by omega
  change (∑' m : ℕ, f m) = _
  rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
  exact tsum_congr (rogersFine_triangular_term hq hxq)

end Complete

/-- Concrete non-vacuity and non-vanishing witness for `QCalculus.tsum_rogersFine_triangular`
on `ℂ` at `q = 1 / 2`, `x = -1`. -/
private theorem tsum_rogersFine_triangular_witness :
    (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) =
      (∑' n : ℕ,
        TauCeti.qPochhammer (-1 / 2 : ℂ) (1 / 4) n /
          TauCeti.qPochhammer (-1 / 4) (1 / 4) n * (-1 / 2) ^ n) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hxq : ‖(-1 : ℂ) * (1 / 2 : ℂ)‖ < 1 := by norm_num
  constructor
  · have h := tsum_rogersFine_triangular hq hxq
    have h1 : (-1 : ℂ) * (1 / 2 : ℂ) = -1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ) ^ 2 = 1 / 4 := by norm_num
    have h3 : (-1 : ℂ) * (1 / 4 : ℂ) = -1 / 4 := by norm_num
    simpa only [h1, h2, h3] using h
  · intro hzero
    have hs : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) :=
      summable_triangular_pow (-1 : ℂ) hq
    have hs1 : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ ((n + 1) * (n + 2) / 2) :=
      hs.comp_injective Nat.succ_injective
    have hsplit :
        (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) =
          (1 / 2 : ℂ) +
            ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2) := by
      rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
      have hhead :
          (-1 : ℂ) ^ 0 * (1 / 2 : ℂ) ^ (0 * (0 + 1) / 2) +
              (-1 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ (1 * (1 + 1) / 2) = 1 / 2 := by norm_num
      rw [← add_assoc, hhead]
    rw [hsplit] at hzero
    have htail_eq :
        -(1 / 2 : ℂ) = ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2) :=
      (eq_neg_of_add_eq_zero_right hzero).symm
    have hsn :
        Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ := by
      have hinj : Function.Injective (fun k : ℕ ↦ k + 2) := fun a b h ↦ by
        dsimp only at h
        omega
      exact (summable_norm_triangular_pow (-1 : ℂ) hq).comp_injective hinj
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3) := by
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hle :
        ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ ≤ 1 / 4 := by
      calc
        ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖
          ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ :=
            norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 3) := by
            refine hsn.tsum_le_tsum (fun k ↦ ?_) hgeom
            rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
            rw [hnorm_half]
            refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
            rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
            nlinarith
        _ = (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2 : ℝ)⁻¹ := by
            simp_rw [pow_add]
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
        _ = 1 / 4 := by norm_num
    rw [← htail_eq, norm_neg] at hle
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_norm] at hle
    linarith

end QCalculus

end
