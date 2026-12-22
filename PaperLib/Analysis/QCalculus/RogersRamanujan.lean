module

public import PaperLib.Analysis.QCalculus.Airy
public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Heine Transformations, Sears--Hall ${}_3\phi_2$, and the Rogers--Ramanujan Identities

Foundational development of Heine's second and third ${}_2\phi_1$ transformations,
Gasper--Rahman's ${}_3\phi_2$ transformations `(III.9)` and Sears--Hall `(III.10)`, Andrews's
${}_3\phi_2$ representation of the Rogers--Ramanujan function, and the first and second
Rogers--Ramanujan identities over complete normed fields and $\mathbb{C}$:

1. **Symmetries and Heine transformations**: argument-swap symmetry for ${}_2\phi_1$ and
   ${}_3\phi_2$, and Heine's second and third ${}_2\phi_1$ transformations over any complete
   normed field.
2. **Balanced ${}_3\phi_2$ transformations**: Gasper--Rahman's `(III.9)` transformation and
   Sears--Hall's `(III.10)` transformation for ${}_3\phi_2(a, b, c; d, e; q, de/(abc))$ over any
   complete normed field.
3. **Rogers--Ramanujan--Andrews identity and Rogers--Ramanujan identities**: the singularity-free
   analytic kernel `rogersRamanujanKernel q z` on $\mathbb{C}$, holomorphy on
   $|z| < |q^5|^{-1}$, the $q$-difference equation on $|z| < |q|$, analytic continuation yielding
   $(z q; q)_\infty \mathcal{R}_q(z) = H^*(z)$ on $|z q^5| < 1$, the ${}_3\phi_2$ formula away from
   denominator zeros, the first and second Rogers--Ramanujan identities, and concrete non-vacuity
   witnesses.

## Main declarations

* `QCalculus.phi21_comm`, `QCalculus.heine_second_transform`, `QCalculus.heine_third_transform`.
* `QCalculus.phi32_comm_left`, `QCalculus.phi32_comm_right`, `QCalculus.phi32_comm_bot`,
  `QCalculus.phi32_transform_III9`, `QCalculus.phi32_sears_hall_III10`.
* `QCalculus.qPochhammer_five_mul`, `QCalculus.qPochhammerInf_eq_mul_quintic`,
  `QCalculus.rogersRamanujanKernel`, `QCalculus.rogersRamanujanKernel_def`,
  `QCalculus.rogersRamanujanKernel_zero_right`, `QCalculus.rogersRamanujanKernel_eq_phi32`,
  `QCalculus.rogersRamanujanKernel_shift_eq`,
  `QCalculus.qPochhammerInf_mul_ramanujanAq_neg_eq_rogersRamanujanKernel`,
  `QCalculus.ramanujanAq_neg_eq_phi32`, `QCalculus.rogersRamanujan_first`,
  `QCalculus.rogersRamanujan_second`, `QCalculus.rogersRamanujan_first_witness`,
  `QCalculus.rogersRamanujan_andrews_witness`.

## References

* Ronald Orozco López, *Generalizing the Index of the $u$-Deformed Homogeneous Polynomials and
  Generating Functions for $\mathrm{R}_{-n}(x,y;q|u)$*, arXiv:2408.08943 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

open PaperLib.QCalculus (qPochhammer_ne_zero_of_norm_lt_one ramanujanAq ramanujanAq_eq_tsum
  ramanujanAq_shift_relation)

/-! ### Symmetries, Heine II/III transformations, and Gasper--Rahman ${}_3\phi_2$ transforms -/

section BasicHypergeomTransforms

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Symmetry of ${}_2\phi_1(a_1, a_2; b; q, z)$ in its first two upper parameters. -/
theorem phi21_comm (a₁ a₂ b q z : 𝕜) : phi21 a₁ a₂ b q z = phi21 a₂ a₁ b q z := by
  simp only [phi21_eq_tsum]; exact tsum_congr fun k ↦ by ring

/-- Symmetry of ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2; q, z)$ in its first two upper parameters. -/
theorem phi32_comm_left (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₂ a₁ a₃ b₁ b₂ q z := by
  simp only [phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

/-- Symmetry of ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2; q, z)$ in its last two upper parameters. -/
theorem phi32_comm_right (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₁ a₃ a₂ b₁ b₂ q z := by
  simp only [phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

/-- Symmetry of ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2; q, z)$ in its two lower parameters. -/
theorem phi32_comm_bot (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₁ a₂ a₃ b₂ b₁ q z := by
  simp only [phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

@[simp, grind =]
theorem phi21_zero_right (a₁ a₂ b q : 𝕜) : phi21 a₁ a₂ b q 0 = 1 := by
  rw [phi21_eq_tsum, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

private lemma norm_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_mul_lt_one' {a b : 𝕜} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans_lt ha

private lemma norm_mul_pow_lt_one' {w q : 𝕜} (hw : ‖w‖ < 1) (hq : ‖q‖ ≤ 1) (k : ℕ) :
    ‖w * q ^ k‖ < 1 := by
  have hqk : ‖q ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
  exact norm_mul_lt_one' hw hqk

private lemma mul_pow_ne_one_of_norm_lt_one' {w q : 𝕜} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    w * q ^ k ≠ 1 := fun hk ↦ by
  have hlt := norm_mul_pow_lt_one' hw hq.le k
  rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_ne_zero_of_norm_lt_one' {w : 𝕜} (hw : ‖w‖ < 1) : 1 - w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hw; exact lt_irrefl 1 hw

variable [CompleteSpace 𝕜]

private lemma qPochhammerInf_mul_div_self' {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q =
      (TauCeti.qPochhammer c q n)⁻¹ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n
  rw [hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ hc), right_ne_zero_of_mul (hfac ▸ hc)]

private lemma norm_inv_qPochhammer_le' {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    ‖(TauCeti.qPochhammer c q n)⁻¹‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖ := by
  rw [← qPochhammerInf_mul_div_self' hq hc n, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hcn := norm_mul_pow_le' hq c n
  have h1 : ‖1 - c * q ^ n‖ ≤ 1 + ‖c‖ :=
    (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖c * q ^ n‖ / (1 - ‖q‖) ≤ ‖c‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hcn) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (c * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma qPochhammerInf_mul_pow_ne_zero' {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ n) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n ▸ hc)

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) : TauCeti.qPochhammer c q n ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n ▸ hc)

/-- Heine's second ${}_2\phi_1$ transformation over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert b \rVert < 1$, $\lVert c / b \rVert < 1$,
$b \ne 0$, $c \ne 0$, and $c q^k \ne 1$, $a z q^k \ne 1$,
${}_2\phi_1(a, b; c; q, z) = \frac{(c / b; q)_\infty (b z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
\,{}_2\phi_1(a b z / c, b; b z; q, c / b)$. -/
theorem heine_second_transform (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hcb : ‖c / b‖ < 1) (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        phi21 (a * b * z / c) b (b * z) q (c / b) := by
  have h1 := heine_first_transform a hq hz hb hb0 hc haz
  have hcb0 : c / b ≠ 0 := div_ne_zero hc0 hb0
  have hbz_norm : ‖b * z‖ < 1 := norm_mul_lt_one' hb hz.le
  have hbz := mul_pow_ne_one_of_norm_lt_one' hbz_norm hq
  have h2 := heine_first_transform z hq hb hcb hcb0 haz
    (fun k ↦ by simpa only [mul_comm z b] using hbz k)
  rw [show (a * z) / (c / b) = a * b * z / c by field_simp [hb0, hc0], mul_comm z b] at h2
  rw [phi21_comm (c / b) z (a * z) q b, h2] at h1
  have haz_inf := TauCeti.qPochhammerInf_ne_zero hq haz
  have hb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hb
  rw [h1]; field_simp [haz_inf, hb_inf]

/-- Heine's third ${}_2\phi_1$ transformation over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert b \rVert < 1$, $\lVert c / b \rVert < 1$,
$\lVert a b z / c \rVert < 1$, $a, b, c \ne 0$, and $c q^k \ne 1$, $a z q^k \ne 1$,
${}_2\phi_1(a, b; c; q, z) = \frac{(a b z / c; q)_\infty}{(z; q)_\infty}
\,{}_2\phi_1(c / a, c / b; c; q, a b z / c)$. -/
theorem heine_third_transform {a b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ‖b‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcb : ‖c / b‖ < 1) (hw : ‖a * b * z / c‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q *
        phi21 (c / a) (c / b) c q (a * b * z / c) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have h2 := heine_second_transform a hq hz hb hb0 hcb hc0 hc haz
    have hbz_norm : ‖b * z‖ < 1 := norm_mul_lt_one' hb hz.le
    have hbz := mul_pow_ne_one_of_norm_lt_one' hbz_norm hq
    have hw0 : a * b * z / c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hz0) hc0
    have h3 := heine_first_transform b hq hcb hw hw0 hbz
      (fun k hk ↦ by rw [show b * (c / b) = c by field_simp [hb0]] at hk; exact hc k hk)
    rw [phi21_comm (a * b * z / c) b (b * z) q (c / b), h3] at h2
    rw [show b * (c / b) = c by field_simp [hb0],
      show (b * z) / (a * b * z / c) = c / a by field_simp [ha0, hb0, hc0, hz0]] at h2
    have hcb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcb
    have hbz_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbz_norm
    have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
    rw [h2]; field_simp [hcb_inf, hbz_inf, hc_inf]

/-- Gasper--Rahman ${}_3\phi_2$ transformation `(III.9)` over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $\lVert c \rVert < 1$,
$\lVert d e / (a b c) \rVert < 1$, $\lVert d / c \rVert < 1$, $\lVert e / a \rVert < 1$,
nonzero $a, b, c, d, e$, and nonvanishing $(d; q)_\infty$, $(e; q)_\infty$,
$(d e / (b c); q)_\infty$,
$${}_3\phi_2(a, b, c; d, e; q, de/(abc)) =
  \frac{(e/a; q)_\infty (de/(bc); q)_\infty}{(e; q)_\infty (de/(abc); q)_\infty}
  {}_3\phi_2(a, d/b, d/c; d, de/(bc); q, e/a).$$ -/
theorem phi32_transform_III9 {a b c d e q : 𝕜} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc : ‖c‖ < 1) (hc0 : c ≠ 0)
    (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hw : ‖d * e / (a * b * c)‖ < 1) (hdc : ‖d / c‖ < 1) (hea : ‖e / a‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1)
    (hdebc : ∀ k : ℕ, (d * e / (b * c)) * q ^ k ≠ 1) :
    phi32 a b c d e q (d * e / (a * b * c)) =
      TauCeti.qPochhammerInf (e / a) q * TauCeti.qPochhammerInf (d * e / (b * c)) q /
        (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf (d * e / (a * b * c)) q) *
        phi32 a (d / b) (d / c) d (d * e / (b * c)) q (e / a) := by
  set w := d * e / (a * b * c)
  set s := e / a
  set t := d * e / (b * c)
  have hd_inf := TauCeti.qPochhammerInf_ne_zero hq hd
  have he_inf := TauCeti.qPochhammerInf_ne_zero hq he
  have ht_inf := TauCeti.qPochhammerInf_ne_zero hq hdebc
  have hw_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hw
  have ha_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hs_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hea
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let F : ℕ → ℕ → 𝕜 := fun n m ↦
    (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n) *
      (TauCeti.qPochhammer s q m / TauCeti.qPochhammer q q m * (a * q ^ n) ^ m)
  have hF_sum : Summable (Function.uncurry F) := by
    let Cn : ℝ := Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) *
      (((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
        ((1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖))
    have hs1 : Summable fun n : ℕ ↦ Cn * ‖w‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left Cn
    have hs2 : Summable fun m : ℕ ↦ ‖TauCeti.qPochhammer s q m / TauCeti.qPochhammer q q m‖ *
        ‖a‖ ^ m :=
      (summable_norm_qBinomial_term s hq ha).congr fun m ↦ by rw [norm_mul, norm_pow]
    refine Summable.of_norm_bounded (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) fun ⟨n, m⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul]
    have hstep1 : ‖TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n‖ ≤ Cn * ‖w‖ ^ n := by
      rw [norm_mul, norm_pow, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]
      have hb_le := norm_qPochhammer_le_exp b hq n
      have hc_le := norm_qPochhammer_le_exp c hq n
      have hqi_le := norm_inv_qPochhammer_le' hq hqq_inf n
      have hdi_le := norm_inv_qPochhammer_le' hq hd_inf n
      dsimp only [Cn]; gcongr
    have hstep2 : ‖TauCeti.qPochhammer s q m / TauCeti.qPochhammer q q m * (a * q ^ n) ^ m‖ ≤
        ‖TauCeti.qPochhammer s q m / TauCeti.qPochhammer q q m‖ * ‖a‖ ^ m := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_pow_le' hq a n) m)
        (norm_nonneg _)
    exact mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
  have hLHS : phi32 a b c d e q w =
      (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) * ∑' n : ℕ, ∑' m : ℕ, F n m := by
    rw [phi32_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have han : ‖a * q ^ n‖ < 1 := (norm_mul_pow_le' hq a n).trans_lt ha
    have han_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq han
    have hsum_m : (∑' m : ℕ, F n m) =
        (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * w ^ n) *
        (TauCeti.qPochhammerInf (e * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q) := by
      dsimp only [F]
      rw [tsum_mul_left, tsum_qBinomial s hq han,
        show s * (a * q ^ n) = e * q ^ n by dsimp only [s]; field_simp [ha0]]
    rw [hsum_m, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq e n]
    have hen_inf := qPochhammerInf_mul_pow_ne_zero' hq he_inf n
    have hen_inf' : TauCeti.qPochhammerInf (q ^ n * e) q ≠ 0 := by rwa [mul_comm]
    have hen_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq he_inf n
    have hdn_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq hd_inf n
    have hqn_fin := qPochhammer_self_ne_zero_of_norm_lt_one hq n
    field_simp [han_inf, hen_inf, hen_inf', hen_fin, hdn_fin, hqn_fin]
  have hcomm_F := hF_sum.tsum_comm
  let G : ℕ → ℕ → 𝕜 := fun m k ↦
    (TauCeti.qPochhammer w q m / TauCeti.qPochhammer q q m * a ^ m) *
      (TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * (s * q ^ m) ^ k)
  have hG_sum : Summable (Function.uncurry G) := by
    let Ck : ℝ := Real.exp (‖d / b‖ / (1 - ‖q‖)) * Real.exp (‖d / c‖ / (1 - ‖q‖)) *
      (((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
        ((1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖))
    have hs1 : Summable fun m : ℕ ↦ ‖TauCeti.qPochhammer w q m / TauCeti.qPochhammer q q m‖ *
        ‖a‖ ^ m :=
      (summable_norm_qBinomial_term w hq ha).congr fun m ↦ by rw [norm_mul, norm_pow]
    have hs2 : Summable fun k : ℕ ↦ Ck * ‖s‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg s) hea).mul_left Ck
    refine Summable.of_norm_bounded (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) fun ⟨m, k⟩ ↦ ?_
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, norm_pow]
    have hstep2 : ‖TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k)‖ * ‖s * q ^ m‖ ^ k ≤
        Ck * ‖s‖ ^ k := by
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]
      have hdb_le := norm_qPochhammer_le_exp (d / b) hq k
      have hdc_le := norm_qPochhammer_le_exp (d / c) hq k
      have hqi_le := norm_inv_qPochhammer_le' hq hqq_inf k
      have hdi_le := norm_inv_qPochhammer_le' hq hd_inf k
      have hsqm : ‖s * q ^ m‖ ^ k ≤ ‖s‖ ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mul_pow_le' hq s m) k
      dsimp only [Ck]; gcongr
    rw [norm_mul, norm_pow]
    exact mul_le_mul le_rfl hstep2 (by positivity) (by positivity)
  have hcol_F : ∀ m : ℕ, (∑' n : ℕ, F n m) =
      (TauCeti.qPochhammerInf s q / TauCeti.qPochhammerInf w q) * ∑' k : ℕ, G m k := fun m ↦ by
    have hwm : ‖w * q ^ m‖ < 1 := (norm_mul_pow_le' hq w m).trans_lt hw
    have hsm : ‖b * c * (w * q ^ m) / d‖ < 1 := by
      rw [show b * c * (w * q ^ m) / d = s * q ^ m by
        dsimp only [w, s]; field_simp [ha0, hb0, hc0, hd0]]
      exact (norm_mul_pow_le' hq s m).trans_lt hea
    have hbw_norm : ‖b * w‖ < 1 := by
      rw [show b * w = (d / c) * s by dsimp only [w, s]; field_simp [ha0, hb0, hc0]]
      exact norm_mul_lt_one' hdc hea.le
    have hbwm : ∀ k : ℕ, b * (w * q ^ m) * q ^ k ≠ 1 := fun k hk ↦ by
      rw [show b * (w * q ^ m) * q ^ k = (b * w) * q ^ (m + k) by rw [pow_add]; ring] at hk
      exact mul_pow_ne_one_of_norm_lt_one' hbw_norm hq (m + k) hk
    have heine := heine_third_transform (a := b) (b := c) (c := d) hq hwm hc hb0 hc0 hd0 hdc
      hsm hd hbwm
    rw [show b * c * (w * q ^ m) / d = s * q ^ m by
      dsimp only [w, s]; field_simp [ha0, hb0, hc0, hd0]] at heine
    have hrew : (fun n : ℕ ↦ F n m) = fun n : ℕ ↦
        (TauCeti.qPochhammer s q m / TauCeti.qPochhammer q q m * a ^ m) *
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) * (w * q ^ m) ^ n) := by
      ext n; dsimp only [F]; rw [mul_pow, ← pow_mul, mul_comm n m]; ring
    rw [hrew, tsum_mul_left, ← phi21_eq_tsum, heine, phi21_eq_tsum]
    have hsm_inf := qPochhammerInf_mul_pow_ne_zero' hq hs_inf m
    have hsm_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq hs_inf m
    have hwm_inf := qPochhammerInf_mul_pow_ne_zero' hq hw_inf m
    have hwm_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq hw_inf m
    have hqm_fin := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    rw [← mul_assoc]; simp only [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [G]
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq s m,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w m]
    field_simp [hw_inf, hwm_inf, hqm_fin, hwm_fin, hs_inf, hsm_inf, hsm_fin]
  have hRHS : (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) *
      ((TauCeti.qPochhammerInf s q / TauCeti.qPochhammerInf w q) * ∑' k : ℕ, ∑' m : ℕ, G m k) =
      TauCeti.qPochhammerInf s q * TauCeti.qPochhammerInf t q /
        (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf w q) *
        phi32 a (d / b) (d / c) d t q s := by
    rw [phi32_eq_tsum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hak : ‖a * q ^ k‖ < 1 := (norm_mul_pow_le' hq a k).trans_lt ha
    have hak_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hak
    have hsum_m : (∑' m : ℕ, G m k) =
        (TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * s ^ k) *
        (TauCeti.qPochhammerInf (t * q ^ k) q / TauCeti.qPochhammerInf (a * q ^ k) q) := by
      have hterm : (fun m : ℕ ↦ G m k) = fun m : ℕ ↦
          (TauCeti.qPochhammer (d / b) q k * TauCeti.qPochhammer (d / c) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k) * s ^ k) *
            (TauCeti.qPochhammer w q m / TauCeti.qPochhammer q q m * (a * q ^ k) ^ m) := by
        ext m; dsimp only [G]; rw [mul_pow, ← pow_mul, mul_comm m k]; ring
      rw [hterm, tsum_mul_left, tsum_qBinomial w hq hak, show w * (a * q ^ k) = t * q ^ k by
        dsimp only [w, t]; field_simp [ha0]]
    rw [hsum_m, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq t k]
    have htk_inf := qPochhammerInf_mul_pow_ne_zero' hq ht_inf k
    have htk_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq ht_inf k
    have hdk_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq hd_inf k
    have hqk_fin := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    field_simp [he_inf, hw_inf, ha_inf, hak_inf, htk_inf, htk_fin, hdk_fin, hqk_fin]
  calc phi32 a b c d e q w
      = (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) *
          ∑' n : ℕ, ∑' m : ℕ, F n m := hLHS
    _ = (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) *
          ∑' m : ℕ, ∑' n : ℕ, F n m := by rw [← hcomm_F]
    _ = (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) *
          ((TauCeti.qPochhammerInf s q / TauCeti.qPochhammerInf w q) *
            ∑' m : ℕ, ∑' k : ℕ, G m k) := by
          rw [tsum_congr hcol_F, tsum_mul_left]
    _ = (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf e q) *
          ((TauCeti.qPochhammerInf s q / TauCeti.qPochhammerInf w q) *
            ∑' k : ℕ, ∑' m : ℕ, G m k) := by
          rw [hG_sum.tsum_comm]
    _ = _ := hRHS

/-- Sears--Hall ${}_3\phi_2$ transformation `(III.10)` over any complete normed field `𝕜`:
$${}_3\phi_2(a, b, c; d, e; q, de/(abc)) =
  \frac{(b; q)_\infty (de/(ab); q)_\infty (de/(bc); q)_\infty}
    {(d; q)_\infty (e; q)_\infty (de/(abc); q)_\infty}
  {}_3\phi_2(d/b, e/b, de/(abc); de/(ab), de/(bc); q, b).$$ -/
theorem phi32_sears_hall_III10 {a b c d e q : 𝕜} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hc : ‖c‖ < 1) (hc0 : c ≠ 0)
    (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hw : ‖d * e / (a * b * c)‖ < 1)
    (hdb : ‖d / b‖ < 1) (hdc : ‖d / c‖ < 1)
    (hea : ‖e / a‖ < 1) (heb : ‖e / b‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1)
    (hdeab : ∀ k : ℕ, (d * e / (a * b)) * q ^ k ≠ 1)
    (hdebc : ∀ k : ℕ, (d * e / (b * c)) * q ^ k ≠ 1) :
    phi32 a b c d e q (d * e / (a * b * c)) =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (d * e / (a * b)) q *
          TauCeti.qPochhammerInf (d * e / (b * c)) q) /
        (TauCeti.qPochhammerInf d q * TauCeti.qPochhammerInf e q *
          TauCeti.qPochhammerInf (d * e / (a * b * c)) q) *
        phi32 (d / b) (e / b) (d * e / (a * b * c)) (d * e / (a * b)) (d * e / (b * c)) q b := by
  have h1 := phi32_transform_III9 hq ha ha0 hb0 hc hc0 hd0 he0 hw hdc hea hd he hdebc
  have h2 := phi32_transform_III9 (a := d / b) (b := a) (c := d / c) (d := d * e / (b * c))
    (e := d) hq hdb (div_ne_zero hd0 hb0) ha0 hdc (div_ne_zero hd0 hc0)
    (div_ne_zero (mul_ne_zero hd0 he0) (mul_ne_zero hb0 hc0)) hd0
    (by rw [show (d * e / (b * c)) * d / (d / b * a * (d / c)) = e / a by
      field_simp [ha0, hb0, hc0, hd0]]; exact hea)
    (by rw [show (d * e / (b * c)) / (d / c) = e / b by field_simp [hb0, hc0, hd0]]; exact heb)
    (by rw [show d / (d / b) = b by field_simp [hb0, hd0]]; exact hb)
    hdebc hd
    (by rw [show (d * e / (b * c)) * d / (a * (d / c)) = d * e / (a * b) by
      field_simp [ha0, hb0, hc0, hd0]]; exact hdeab)
  rw [show (d * e / (b * c)) * d / (d / b * a * (d / c)) = e / a by field_simp [ha0, hb0, hc0, hd0],
    show d / (d / b) = b by field_simp [hb0, hd0],
    show (d * e / (b * c)) / a = d * e / (a * b * c) by ring,
    show (d * e / (b * c)) / (d / c) = e / b by field_simp [hb0, hc0, hd0],
    show (d * e / (b * c)) * d / (a * (d / c)) = d * e / (a * b) by
      field_simp [ha0, hb0, hc0, hd0]] at h2
  rw [phi32_comm_left a (d / b) (d / c), phi32_comm_bot (d / b) a (d / c) d (d * e / (b * c)),
    h2, phi32_comm_right (d / b) (d * e / (a * b * c)) (e / b),
    phi32_comm_bot (d / b) (e / b) (d * e / (a * b * c)) (d * e / (b * c)) (d * e / (a * b))]
    at h1
  have hd_inf := TauCeti.qPochhammerInf_ne_zero hq hd
  have he_inf := TauCeti.qPochhammerInf_ne_zero hq he
  have hdeb_inf := TauCeti.qPochhammerInf_ne_zero hq hdebc
  have hw_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hw
  have hea_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hea
  rw [h1]; field_simp [hd_inf, he_inf, hdeb_inf, hw_inf, hea_inf]

end BasicHypergeomTransforms

/-! ### Quintic $q$-Pochhammer splitting and Rogers--Ramanujan--Andrews identity -/

section RogersRamanujanAndrews

/-- Finite quintic base-splitting identity
$(a; q)_{5k} = \prod_{j = 0}^4 (a q^j; q^5)_k$ in any commutative ring `R`. -/
theorem qPochhammer_five_mul {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (5 * k) =
      TauCeti.qPochhammer a (q ^ 5) k * TauCeti.qPochhammer (a * q) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) k * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h5 : 5 * (k + 1) = ((((5 * k + 1) + 1) + 1) + 1) + 1 := by omega
    rw [h5]
    simp only [TauCeti.qPochhammer_succ]
    rw [ih]
    have hp : ∀ j : ℕ, q ^ (5 * k + j) = q ^ j * (q ^ 5) ^ k := fun j ↦ by
      rw [pow_add, ← pow_mul]; ring
    rw [show q ^ (5 * k) = (q ^ 5) ^ k by rw [← pow_mul],
      hp 1, hp 2, hp 3, hp 4]
    ring

private lemma tendsto_five_mul_atTop :
    Filter.Tendsto (fun k : ℕ ↦ 5 * k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 5 h)
    fun b ↦ ⟨b, by omega⟩

/-- Infinite quintic splitting identity
$(a; q)_\infty = (a; q^5)_\infty (a q; q^5)_\infty (a q^2; q^5)_\infty
(a q^3; q^5)_\infty (a q^4; q^5)_\infty$ for $\lVert q \rVert < 1$ over any complete normed
field `𝕜`. -/
theorem qPochhammerInf_eq_mul_quintic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a : 𝕜)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 5) * TauCeti.qPochhammerInf (a * q) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (a * q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 4) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq a).comp tendsto_five_mul_atTop)
    ((((((TauCeti.tendsto_qPochhammer hq5 a).mul (TauCeti.tendsto_qPochhammer hq5 (a * q))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 2))).mul
        (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 3))).mul
          (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 4))).congr
      fun k ↦ (qPochhammer_five_mul a q k).symm)

/-- Singularity-free analytic kernel for Andrews's ${}_3\phi_2$ representation of the
Rogers--Ramanujan function on $\mathbb{C}$:
$H^*(q, z) = (z q^5; q^5)_\infty \sum_{k=0}^\infty \frac{(z/q, z, z q; q^5)_k}{(q^5; q^5)_k}
(z^2 q^{5k+2}, z^2 q^{5k+3}; q^5)_\infty (z q^5)^k$. -/
noncomputable def rogersRamanujanKernel (q z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5) *
    ∑' k : ℕ,
      (TauCeti.qPochhammer (z / q) (q ^ 5) k * TauCeti.qPochhammer z (q ^ 5) k *
          TauCeti.qPochhammer (z * q) (q ^ 5) k / TauCeti.qPochhammer (q ^ 5) (q ^ 5) k) *
        (TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 2)) (q ^ 5) *
          TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 3)) (q ^ 5)) *
        (z * q ^ 5) ^ k

/-- Defining formula for `QCalculus.rogersRamanujanKernel`. -/
theorem rogersRamanujanKernel_def (q z : ℂ) :
    rogersRamanujanKernel q z =
      TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5) *
        ∑' k : ℕ,
          (TauCeti.qPochhammer (z / q) (q ^ 5) k * TauCeti.qPochhammer z (q ^ 5) k *
              TauCeti.qPochhammer (z * q) (q ^ 5) k / TauCeti.qPochhammer (q ^ 5) (q ^ 5) k) *
            (TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 2)) (q ^ 5) *
              TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 3)) (q ^ 5)) *
            (z * q ^ 5) ^ k :=
  rfl

/-- Evaluation at $z = 0$: `rogersRamanujanKernel q 0 = 1`. -/
@[simp, grind =]
theorem rogersRamanujanKernel_zero_right (q : ℂ) : rogersRamanujanKernel q 0 = 1 := by
  rw [rogersRamanujanKernel_def, zero_mul, TauCeti.qPochhammerInf_zero_left, one_mul,
    tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- Away from the denominator zeros $z^2 q^{5k+2} = 1$ and $z^2 q^{5k+3} = 1$,
`rogersRamanujanKernel q z` equals
$(z q^5, z^2 q^2, z^2 q^3; q^5)_\infty \, {}_3\phi_2(z/q, z, z q; z^2 q^2, z^2 q^3; q^5, z q^5)$. -/
theorem rogersRamanujanKernel_eq_phi32 {q z : ℂ} (hq : ‖q‖ < 1)
    (hz2 : ∀ k : ℕ, (z ^ 2 * q ^ 2) * (q ^ 5) ^ k ≠ 1)
    (hz3 : ∀ k : ℕ, (z ^ 2 * q ^ 3) * (q ^ 5) ^ k ≠ 1) :
    rogersRamanujanKernel q z =
      TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5) *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ 3) (q ^ 5) *
        phi32 (z / q) z (z * q) (z ^ 2 * q ^ 2) (z ^ 2 * q ^ 3) (q ^ 5) (z * q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hinf2 := TauCeti.qPochhammerInf_ne_zero hq5 hz2
  have hinf3 := TauCeti.qPochhammerInf_ne_zero hq5 hz3
  rw [rogersRamanujanKernel_def, phi32_eq_tsum,
    mul_assoc (TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5)),
    mul_assoc (TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5))]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq5 (z ^ 2 * q ^ 2) k
  have hfac3 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq5 (z ^ 2 * q ^ 3) k
  have hk2_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq5 hinf2 k
  have hk3_fin := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero' hq5 hinf3 k
  have hexp2 : z ^ 2 * q ^ (5 * k + 2) = z ^ 2 * q ^ 2 * (q ^ 5) ^ k := by
    rw [pow_add, ← pow_mul]; ring
  have hexp3 : z ^ 2 * q ^ (5 * k + 3) = z ^ 2 * q ^ 3 * (q ^ 5) ^ k := by
    rw [pow_add, ← pow_mul]; ring
  rw [hexp2, hexp3, hfac2, hfac3]
  field_simp [hk2_fin, hk3_fin]

private lemma differentiable_qPochhammer_mul_const (c q : ℂ) (k : ℕ) :
    Differentiable ℂ fun z : ℂ ↦ TauCeti.qPochhammer (z * c) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul
      ((differentiable_const 1).sub (((differentiable_id.mul_const c).mul_const (q ^ k))))

private lemma analyticOnNhd_rogersRamanujanKernel {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (rogersRamanujanKernel q) (Metric.ball 0 ‖q ^ 5‖⁻¹) := by
  have hq5_pos : 0 < ‖q ^ 5‖ := norm_pos_iff.mpr (pow_ne_zero 5 hq0)
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hQinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set R : ℝ := (‖z₀‖ + ‖q ^ 5‖⁻¹) / 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hz₀_R : z₀ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  have hRQ : R * ‖q ^ 5‖ < 1 := by
    have hlt : R < ‖q ^ 5‖⁻¹ := by dsimp only [R]; linarith
    calc R * ‖q ^ 5‖ < ‖q ^ 5‖⁻¹ * ‖q ^ 5‖ := mul_lt_mul_of_pos_right hlt hq5_pos
      _ = 1 := inv_mul_cancel₀ hq5_pos.ne'
  set Q := q ^ 5
  let f : ℕ → ℂ → ℂ := fun k z ↦
    (TauCeti.qPochhammer (z / q) Q k * TauCeti.qPochhammer z Q k *
        TauCeti.qPochhammer (z * q) Q k / TauCeti.qPochhammer Q Q k) *
      (TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 2)) Q *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + 3)) Q) *
      (z * Q) ^ k
  let CQ := (1 + ‖Q‖) * Real.exp (‖Q‖ / (1 - ‖Q‖)) / ‖TauCeti.qPochhammerInf Q Q‖
  let C : ℝ := Real.exp ((R / ‖q‖) / (1 - ‖Q‖)) * Real.exp (R / (1 - ‖Q‖)) *
    Real.exp ((R * ‖q‖) / (1 - ‖Q‖)) * CQ *
    (((1 + R ^ 2) * Real.exp (R ^ 2 / (1 - ‖Q‖))) *
      ((1 + R ^ 2) * Real.exp (R ^ 2 / (1 - ‖Q‖))))
  have hf_diff : ∀ k : ℕ, DifferentiableOn ℂ (f k) (Metric.ball 0 R) := fun k ↦ by
    have hd1 : Differentiable ℂ fun z : ℂ ↦ TauCeti.qPochhammer (z / q) Q k := by
      simpa only [div_eq_mul_inv] using differentiable_qPochhammer_mul_const q⁻¹ Q k
    have hd2 : Differentiable ℂ fun z : ℂ ↦ TauCeti.qPochhammer z Q k := by
      simpa only [mul_one] using differentiable_qPochhammer_mul_const 1 Q k
    have hd3 := differentiable_qPochhammer_mul_const q Q k
    have hd4 := (TauCeti.differentiable_qPochhammerInf_left hq5).comp
      ((differentiable_pow 2).mul_const (q ^ (5 * k + 2)))
    have hd5 := (TauCeti.differentiable_qPochhammerInf_left hq5).comp
      ((differentiable_pow 2).mul_const (q ^ (5 * k + 3)))
    have hd6 : Differentiable ℂ fun z : ℂ ↦ (z * Q) ^ k :=
      (differentiable_id.mul_const Q).pow k
    exact (((((hd1.mul hd2).mul hd3).div_const _).mul (hd4.mul hd5)).mul hd6).differentiableOn
  have hf_bound : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball 0 R → ‖f k z‖ ≤ C * (R * ‖Q‖) ^ k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzdivq : ‖z / q‖ ≤ R / ‖q‖ := by
      rw [norm_div]; exact div_le_div_of_nonneg_right hz.le (norm_nonneg _)
    have hzq : ‖z * q‖ ≤ R * ‖q‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
    have h1 : ‖TauCeti.qPochhammer (z / q) Q k‖ ≤ Real.exp ((R / ‖q‖) / (1 - ‖Q‖)) :=
      (norm_qPochhammer_le_exp (z / q) hq5 k).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hzdivq (sub_pos.mpr hq5).le))
    have h2 : ‖TauCeti.qPochhammer z Q k‖ ≤ Real.exp (R / (1 - ‖Q‖)) :=
      (norm_qPochhammer_le_exp z hq5 k).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz.le (sub_pos.mpr hq5).le))
    have h3 : ‖TauCeti.qPochhammer (z * q) Q k‖ ≤ Real.exp ((R * ‖q‖) / (1 - ‖Q‖)) :=
      (norm_qPochhammer_le_exp (z * q) hq5 k).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hzq (sub_pos.mpr hq5).le))
    have h4 : ‖(TauCeti.qPochhammer Q Q k)⁻¹‖ ≤ CQ := norm_inv_qPochhammer_le' hq5 hQinf k
    have hInf_le : ∀ j : ℕ, ‖TauCeti.qPochhammerInf (z ^ 2 * q ^ (5 * k + j)) Q‖ ≤
        (1 + R ^ 2) * Real.exp (R ^ 2 / (1 - ‖Q‖)) := fun j ↦ by
      have hnorm : ‖z ^ 2 * q ^ (5 * k + j)‖ ≤ R ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow]
        exact (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg _) hq.le)).trans (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
      have hsub : ‖1 - z ^ 2 * q ^ (5 * k + j)‖ ≤ 1 + R ^ 2 :=
        (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
      have hexp : ‖Q‖ * ‖z ^ 2 * q ^ (5 * k + j)‖ / (1 - ‖Q‖) ≤ R ^ 2 / (1 - ‖Q‖) :=
        div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (norm_nonneg _) hq5.le).trans hnorm) (sub_pos.mpr hq5).le
      exact (TauCeti.norm_qPochhammerInf_le hq5 _).trans
        (mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity))
    have h5 := hInf_le 2
    have h6 := hInf_le 3
    have h7 : ‖(z * Q) ^ k‖ ≤ (R * ‖Q‖) ^ k := by
      rw [norm_pow, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)) k
    dsimp only [f]
    rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
    dsimp only [C]; gcongr
  have hsum_u : Summable fun k : ℕ ↦ C * (R * ‖Q‖) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hRQ).mul_left C
  have hts_diff : DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, f k z) (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum_u hf_diff Metric.isOpen_ball hf_bound
  have hkern_diff : DifferentiableOn ℂ (rogersRamanujanKernel q) (Metric.ball 0 R) := by
    have hpre : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * Q) Q)
        (Metric.ball 0 R) :=
      ((TauCeti.differentiable_qPochhammerInf_left hq5).comp
        (differentiable_id.mul_const Q)).differentiableOn
    exact (hpre.mul hts_diff).congr fun z _ ↦ rfl
  exact (hkern_diff.analyticOnNhd Metric.isOpen_ball) z₀ hz₀_R

private lemma qPochhammerInf_shift_mul' {q : ℂ} (hq : ‖q‖ < 1) {a b : ℂ} (h : a * q = b) :
    TauCeti.qPochhammerInf a q = (1 - a) * TauCeti.qPochhammerInf b q :=
  h ▸ TauCeti.qPochhammerInf_eq_mul_shift hq a

/-- On the open disk `‖z‖ < ‖q‖` (for `q ≠ 0`, `‖q‖ < 1`), `rogersRamanujanKernel q z`
satisfies the $q$-difference equation
$H^*(q, z) = (1 - z q) H^*(q, q z) + q z (1 - z q) (1 - z q^2) H^*(q, q^2 z)$. -/
theorem rogersRamanujanKernel_shift_eq {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz : ‖z‖ < ‖q‖) :
    rogersRamanujanKernel q z =
      (1 - z * q) * rogersRamanujanKernel q (q * z) +
        q * z * (1 - z * q) * (1 - z * q ^ 2) * rogersRamanujanKernel q (q ^ 2 * z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · set Q := q ^ 5
    have hq5 : ‖Q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hz_lt1 : ‖z‖ < 1 := hz.trans hq
    have hz2_lt1 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz_lt1 two_ne_zero
    have hzpow : ∀ m : ℕ, ‖z * q ^ m‖ < 1 := fun m ↦ norm_mul_pow_lt_one' hz_lt1 hq.le m
    have hzq1 : ‖z * q‖ < 1 := by simpa using hzpow 1
    have hz2pow : ∀ m : ℕ, ‖z ^ 2 * q ^ m‖ < 1 := fun m ↦ norm_mul_pow_lt_one' hz2_lt1 hq.le m
    have hnb_lt : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ k : ℕ, w * Q ^ k ≠ 1 := fun hw k ↦
      mul_pow_ne_one_of_norm_lt_one' hw hq5 k
    have hn_lt : ∀ (w : ℂ) (m : ℕ), ‖w‖ < ‖q‖ →
        ∀ k : ℕ, (w ^ 2 * q ^ m) * Q ^ k ≠ 1 := fun w m hw k ↦ by
      have hw2 : ‖w ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hw.trans hq) two_ne_zero
      exact hnb_lt (norm_mul_pow_lt_one' hw2 hq.le m) k
    have hqz_norm : ‖q * z‖ < ‖q‖ := by
      rw [norm_mul]; exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hq0) hz_lt1
    have hq2z_norm : ‖q ^ 2 * z‖ < ‖q‖ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hz
    have hH0 := rogersRamanujanKernel_eq_phi32 hq (hn_lt z 2 hz) (hn_lt z 3 hz)
    have hH1 := rogersRamanujanKernel_eq_phi32 hq (hn_lt (q * z) 2 hqz_norm)
      (hn_lt (q * z) 3 hqz_norm)
    have hH2 := rogersRamanujanKernel_eq_phi32 hq (hn_lt (q ^ 2 * z) 2 hq2z_norm)
      (hn_lt (q ^ 2 * z) 3 hq2z_norm)
    have hzdivq_lt : ‖z / q‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hq0)]; exact hz
    have hS0 := phi32_sears_hall_III10 (a := z / q) (b := z * q) (c := z)
      (d := z ^ 2 * q ^ 2) (e := z ^ 2 * q ^ 3) hq5
      hzdivq_lt (div_ne_zero hz0 hq0) hzq1 (mul_ne_zero hz0 hq0) hz_lt1 hz0
      (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 2 hq0))
      (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 3 hq0))
      (by rw [show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z / q) * (z * q) * z) = z * q ^ 5 by
        field_simp [hq0, hz0]]; exact hzpow 5)
      (by rw [show (z ^ 2 * q ^ 2) / (z * q) = z * q by field_simp [hq0, hz0]]; exact hzq1)
      (by rw [show (z ^ 2 * q ^ 2) / z = z * q ^ 2 by field_simp [hz0]]; exact hzpow 2)
      (by rw [show (z ^ 2 * q ^ 3) / (z / q) = z * q ^ 4 by field_simp [hq0, hz0]]; exact hzpow 4)
      (by rw [show (z ^ 2 * q ^ 3) / (z * q) = z * q ^ 2 by field_simp [hq0, hz0]]; exact hzpow 2)
      (hnb_lt (hz2pow 2)) (hnb_lt (hz2pow 3))
      (by rw [show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z / q) * (z * q)) = z ^ 2 * q ^ 5 by
        field_simp [hq0, hz0]]; exact hnb_lt (hz2pow 5))
      (by rw [show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z * q) * z) = z ^ 2 * q ^ 4 by
        field_simp [hq0, hz0]]; exact hnb_lt (hz2pow 4))
    rw [show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z / q) * (z * q) * z) = z * Q by
        dsimp only [Q]; field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z / q) * (z * q)) = z ^ 2 * q ^ 5 by
        field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 2) * (z ^ 2 * q ^ 3) / ((z * q) * z) = z ^ 2 * q ^ 4 by
        field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 2) / (z * q) = z * q by field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 3) / (z * q) = z * q ^ 2 by field_simp [hq0, hz0]] at hS0
    have hS2 := phi32_sears_hall_III10 (a := z * q ^ 2) (b := z * q) (c := z * q ^ 3)
      (d := z ^ 2 * q ^ 6) (e := z ^ 2 * q ^ 7) hq5
      (hzpow 2) (mul_ne_zero hz0 (pow_ne_zero 2 hq0)) hzq1 (mul_ne_zero hz0 hq0)
      (hzpow 3) (mul_ne_zero hz0 (pow_ne_zero 3 hq0))
      (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 6 hq0))
      (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 7 hq0))
      (by rw [show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q ^ 2) * (z * q) * (z * q ^ 3)) =
        z * q ^ 7 by field_simp [hq0, hz0]]; exact hzpow 7)
      (by rw [show (z ^ 2 * q ^ 6) / (z * q) = z * q ^ 5 by field_simp [hq0, hz0]]; exact hzpow 5)
      (by rw [show (z ^ 2 * q ^ 6) / (z * q ^ 3) = z * q ^ 3 by field_simp [hq0, hz0]]
          exact hzpow 3)
      (by rw [show (z ^ 2 * q ^ 7) / (z * q ^ 2) = z * q ^ 5 by field_simp [hq0, hz0]]
          exact hzpow 5)
      (by rw [show (z ^ 2 * q ^ 7) / (z * q) = z * q ^ 6 by field_simp [hq0, hz0]]; exact hzpow 6)
      (hnb_lt (hz2pow 6)) (hnb_lt (hz2pow 7))
      (by rw [show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q ^ 2) * (z * q)) = z ^ 2 * q ^ 10 by
        field_simp [hq0, hz0]]; exact hnb_lt (hz2pow 10))
      (by rw [show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q) * (z * q ^ 3)) = z ^ 2 * q ^ 9 by
        field_simp [hq0, hz0]]; exact hnb_lt (hz2pow 9))
    rw [phi32_comm_right (z / q) z (z * q), hS0] at hH0
    have hqz_div : (q * z) / q = z := by field_simp [hq0]
    rw [hqz_div, show (q * z) * q = z * q ^ 2 by ring, show (q * z) * q ^ 5 = z * q ^ 6 by ring,
      show (q * z) ^ 2 * q ^ 2 = z ^ 2 * q ^ 4 by ring,
      show (q * z) ^ 2 * q ^ 3 = z ^ 2 * q ^ 5 by ring, show q * z = z * q by ring] at hH1
    rw [show (q ^ 2 * z) / q = z * q by field_simp [hq0],
      show (q ^ 2 * z) * q = z * q ^ 3 by ring,
      show (q ^ 2 * z) ^ 2 * q ^ 2 = z ^ 2 * q ^ 6 by ring,
      show (q ^ 2 * z) ^ 2 * q ^ 3 = z ^ 2 * q ^ 7 by ring,
      show (q ^ 2 * z) * q ^ 5 = z * q ^ 7 by ring,
      show (q ^ 2 * z) = z * q ^ 2 by ring] at hH2
    rw [show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q ^ 2) * (z * q) * (z * q ^ 3)) =
        z * q ^ 7 by field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 6) / (z * q) = z * q ^ 5 by field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 7) / (z * q) = z * q ^ 6 by field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q ^ 2) * (z * q)) = z ^ 2 * q ^ 10 by
        field_simp [hq0, hz0],
      show (z ^ 2 * q ^ 6) * (z ^ 2 * q ^ 7) / ((z * q) * (z * q ^ 3)) = z ^ 2 * q ^ 9 by
        field_simp [hq0, hz0]] at hS2
    rw [phi32_comm_left (z * q) (z * q ^ 2) (z * q ^ 3), hS2] at hH2
    rw [show q ^ 5 = Q from rfl] at hH0 hH1 hH2
    set P := TauCeti.qPochhammerInf (z * q) Q * TauCeti.qPochhammerInf (z ^ 2 * q ^ 4) Q *
      TauCeti.qPochhammerInf (z ^ 2 * q ^ 5) Q
    have hH0_eq : rogersRamanujanKernel q z =
        P * phi32 (z * q) (z * q ^ 2) (z * Q) (z ^ 2 * q ^ 5) (z ^ 2 * q ^ 4) Q (z * q) := by
      have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hz2pow 2)
      have hne3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hz2pow 3)
      have hne5 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hzpow 5)
      rw [hH0]; dsimp only [P]
      rw [show z ^ 2 * Q = z ^ 2 * q ^ 5 from rfl]
      set A := TauCeti.qPochhammerInf (z * Q) Q
      set B := TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) Q
      set C := TauCeti.qPochhammerInf (z ^ 2 * q ^ 3) Q
      have hAne : A ≠ 0 := hne5
      rw [show z * Q = z * q ^ 5 from rfl]
      calc (A * B * C) *
            ((TauCeti.qPochhammerInf (z * q) Q * TauCeti.qPochhammerInf (z ^ 2 * q ^ 5) Q *
              TauCeti.qPochhammerInf (z ^ 2 * q ^ 4) Q) / (B * C * A) *
            phi32 (z * q) (z * q ^ 2) (z * q ^ 5) (z ^ 2 * q ^ 5) (z ^ 2 * q ^ 4) Q (z * q))
          = ((A * B * C) / (B * C * A)) *
              ((TauCeti.qPochhammerInf (z * q) Q * TauCeti.qPochhammerInf (z ^ 2 * q ^ 4) Q *
                TauCeti.qPochhammerInf (z ^ 2 * q ^ 5) Q) *
              phi32 (z * q) (z * q ^ 2) (z * q ^ 5) (z ^ 2 * q ^ 5) (z ^ 2 * q ^ 4) Q (z * q)) := by
            ring
        _ = _ := by
            rw [show B * C * A = A * B * C by ring,
              div_self (mul_ne_zero (mul_ne_zero hAne hne2) hne3), one_mul]
    have hH1_eq : (1 - z * q) * rogersRamanujanKernel q (q * z) =
        P * phi32 z (z * q) (z * q ^ 2) (z ^ 2 * q ^ 4) (z ^ 2 * q ^ 5) Q (z * q ^ 6) := by
      rw [show q * z = z * q by ring, hH1]; dsimp only [P]
      rw [qPochhammerInf_shift_mul' hq5 (show z * q * Q = z * q ^ 6 by dsimp only [Q]; ring)]
      ring
    have h1_4 := one_sub_ne_zero_of_norm_lt_one' (hz2pow 4)
    have h1_5 := one_sub_ne_zero_of_norm_lt_one' (hz2pow 5)
    have hH2_eq : q * z * (1 - z * q) * (1 - z * q ^ 2) * rogersRamanujanKernel q (q ^ 2 * z) =
        P * ((q * z * (1 - z * q) * (1 - z * q ^ 2) / ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5))) *
          phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7) (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q
            (z * q)) := by
      have hne6 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hz2pow 6)
      have hne7 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hz2pow 7)
      have hnez7 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (hzpow 7)
      rw [show q ^ 2 * z = z * q ^ 2 by ring, hH2]
      dsimp only [P]
      rw [show z * Q = z * q ^ 5 from rfl,
        qPochhammerInf_shift_mul' hq5
          (show z ^ 2 * q ^ 4 * Q = z ^ 2 * q ^ 9 by dsimp only [Q]; ring),
        qPochhammerInf_shift_mul' hq5
          (show z ^ 2 * q ^ 5 * Q = z ^ 2 * q ^ 10 by dsimp only [Q]; ring)]
      set P₀ := TauCeti.qPochhammerInf (z * q) Q * TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q
      set D₀ := TauCeti.qPochhammerInf (z * q ^ 7) Q * TauCeti.qPochhammerInf (z ^ 2 * q ^ 6) Q *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ 7) Q
      set D₁ := TauCeti.qPochhammerInf (z ^ 2 * q ^ 6) Q *
        TauCeti.qPochhammerInf (z ^ 2 * q ^ 7) Q * TauCeti.qPochhammerInf (z * q ^ 7) Q
      have hD₀ : D₀ ≠ 0 := mul_ne_zero (mul_ne_zero hnez7 hne6) hne7
      have h1_45 : (1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5) ≠ 0 := mul_ne_zero h1_4 h1_5
      have hD₁_eq : D₁ = D₀ := by dsimp only [D₁, D₀]; ring
      rw [hD₁_eq]
      calc q * z * (1 - z * q) * (1 - z * q ^ 2) * (D₀ * (P₀ / D₀ *
              phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7) (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q)))
          = (D₀ / D₀) * (((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5)) /
              ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5))) *
              (TauCeti.qPochhammerInf (z * q) Q *
                ((1 - z ^ 2 * q ^ 4) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q) *
                ((1 - z ^ 2 * q ^ 5) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q) *
              ((q * z * (1 - z * q) * (1 - z * q ^ 2) /
                ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5))) *
                phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7) (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q
                  (z * q))) := by
            dsimp only [P₀]
            have hinv : ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5)) /
                  ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5)) = 1 := div_self h1_45
            have hlin : (1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5) *
                (q * z * (1 - z * q) * (1 - z * q ^ 2) /
                  ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5))) =
                q * z * (1 - z * q) * (1 - z * q ^ 2) := mul_div_cancel₀ _ h1_45
            calc q * z * (1 - z * q) * (1 - z * q ^ 2) *
                    (D₀ * ((TauCeti.qPochhammerInf (z * q) Q *
                      TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q *
                      TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q) / D₀ *
                      phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7)
                        (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q)))
                = (D₀ / D₀) * (q * z * (1 - z * q) * (1 - z * q ^ 2) *
                    (TauCeti.qPochhammerInf (z * q) Q *
                      TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q *
                      TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q *
                      phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7)
                        (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q))) := by ring
              _ = _ := by
                  rw [hinv, mul_one]
                  calc (D₀ / D₀) * (q * z * (1 - z * q) * (1 - z * q ^ 2) *
                          (TauCeti.qPochhammerInf (z * q) Q *
                            TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q *
                            TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q *
                            phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7)
                              (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q)))
                      = (D₀ / D₀) * ((TauCeti.qPochhammerInf (z * q) Q *
                            TauCeti.qPochhammerInf (z ^ 2 * q ^ 9) Q *
                            TauCeti.qPochhammerInf (z ^ 2 * q ^ 10) Q) *
                          (((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5)) *
                            (q * z * (1 - z * q) * (1 - z * q ^ 2) /
                              ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5)))) *
                          phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7)
                            (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q)) := by rw [hlin]; ring
                    _ = _ := by ring
        _ = _ := by rw [div_self hD₀, div_self h1_45, one_mul, one_mul]
    rw [hH0_eq, hH1_eq, hH2_eq, ← mul_add]
    congr 1
    let U : ℕ → ℂ := fun k ↦
      (TauCeti.qPochhammer z Q k * TauCeti.qPochhammer (z * q) Q k *
          TauCeti.qPochhammer (z * q ^ 2) Q k /
        (TauCeti.qPochhammer Q Q k *
          (TauCeti.qPochhammer (z ^ 2 * q ^ 4) Q k * TauCeti.qPochhammer (z ^ 2 * q ^ 5) Q k))) *
        (z * q) ^ k
    have hsum_U : Summable U := by
      refine (summable_norm_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl
        ![z, z * q, z * q ^ 2] (b := ![z ^ 2 * q ^ 4, z ^ 2 * q ^ 5]) hq5 hzq1
        (fun j k ↦ by
          fin_cases j <;> [exact hnb_lt (hz2pow 4) k; exact hnb_lt (hz2pow 5) k])).of_norm.congr
        fun k ↦ by
          rw [basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two,
            show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring
    have h1z := one_sub_ne_zero_of_norm_lt_one' hz_lt1
    have h1zq := one_sub_ne_zero_of_norm_lt_one' hzq1
    have h1zq2 := one_sub_ne_zero_of_norm_lt_one' (hzpow 2)
    let T₁ : ℕ → ℂ := fun k ↦ ((1 - z * Q ^ k) / (1 - z)) * U k
    let T₂ : ℕ → ℂ := fun k ↦ Q ^ k * U k
    let T₃ : ℕ → ℂ := fun k ↦
      (q * z * (1 - z * Q ^ k) * (1 - z * q * Q ^ k) * (1 - z * q ^ 2 * Q ^ k) /
        ((1 - z) * (1 - z ^ 2 * q ^ 4 * Q ^ k) * (1 - z ^ 2 * q ^ 5 * Q ^ k))) * U k
    have hT1_eq : phi32 (z * q) (z * q ^ 2) (z * Q) (z ^ 2 * q ^ 5) (z ^ 2 * q ^ 4) Q (z * q) =
        ∑' k : ℕ, T₁ k := by
      rw [phi32_eq_tsum]; refine tsum_congr fun k ↦ ?_
      dsimp only [T₁, U]
      have hsh : TauCeti.qPochhammer (z * Q) Q k =
          (1 - z * Q ^ k) / (1 - z) * TauCeti.qPochhammer z Q k := by
        rw [div_mul_eq_mul_div, eq_div_iff h1z, mul_comm _ (1 - z),
          ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ, mul_comm]
      rw [hsh]; ring
    have hT2_eq : phi32 z (z * q) (z * q ^ 2) (z ^ 2 * q ^ 4) (z ^ 2 * q ^ 5) Q (z * q ^ 6) =
        ∑' k : ℕ, T₂ k := by
      rw [phi32_eq_tsum]; refine tsum_congr fun k ↦ ?_
      dsimp only [T₂, U]
      rw [show z * q ^ 6 = (z * q) * Q by dsimp only [Q]; ring, mul_pow]; ring
    have hT3_eq : (q * z * (1 - z * q) * (1 - z * q ^ 2) /
          ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5))) *
          phi32 (z * q ^ 5) (z * q ^ 6) (z * q ^ 7) (z ^ 2 * q ^ 10) (z ^ 2 * q ^ 9) Q (z * q) =
        ∑' k : ℕ, T₃ k := by
      rw [phi32_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      dsimp only [T₃, U]
      have hsh : ∀ a : ℂ, TauCeti.qPochhammer (a * Q) Q k * (1 - a) =
          (1 - a * Q ^ k) * TauCeti.qPochhammer a Q k := fun a ↦ by
        rw [mul_comm _ (1 - a), ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ,
          mul_comm]
      have hsh0 : TauCeti.qPochhammer (z * q ^ 5) Q k * (1 - z) =
          (1 - z * Q ^ k) * TauCeti.qPochhammer z Q k := hsh z
      have hsh1 : TauCeti.qPochhammer (z * q ^ 6) Q k * (1 - z * q) =
          (1 - z * q * Q ^ k) * TauCeti.qPochhammer (z * q) Q k := by
        rw [show z * q ^ 6 = (z * q) * Q by dsimp only [Q]; ring]; exact hsh (z * q)
      have hsh2 : TauCeti.qPochhammer (z * q ^ 7) Q k * (1 - z * q ^ 2) =
          (1 - z * q ^ 2 * Q ^ k) * TauCeti.qPochhammer (z * q ^ 2) Q k := by
        rw [show z * q ^ 7 = (z * q ^ 2) * Q by dsimp only [Q]; ring]; exact hsh (z * q ^ 2)
      have hsh4 : TauCeti.qPochhammer (z ^ 2 * q ^ 9) Q k * (1 - z ^ 2 * q ^ 4) =
          (1 - z ^ 2 * q ^ 4 * Q ^ k) * TauCeti.qPochhammer (z ^ 2 * q ^ 4) Q k := by
        rw [show z ^ 2 * q ^ 9 = (z ^ 2 * q ^ 4) * Q by dsimp only [Q]; ring]
        exact hsh (z ^ 2 * q ^ 4)
      have hsh5 : TauCeti.qPochhammer (z ^ 2 * q ^ 10) Q k * (1 - z ^ 2 * q ^ 5) =
          (1 - z ^ 2 * q ^ 5 * Q ^ k) * TauCeti.qPochhammer (z ^ 2 * q ^ 5) Q k := by
        rw [show z ^ 2 * q ^ 10 = (z ^ 2 * q ^ 5) * Q by dsimp only [Q]; ring]
        exact hsh (z ^ 2 * q ^ 5)
      have hQk := qPochhammer_self_ne_zero_of_norm_lt_one hq5 k
      have hz4k := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 4) hq5 k
      have hz5k := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 5) hq5 k
      have hne4 := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 9) hq5 k
      have hne5 := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 10) hq5 k
      have h1_zq4k : 1 - z ^ 2 * q ^ 4 * Q ^ k ≠ 0 :=
        sub_ne_zero.mpr (hnb_lt (hz2pow 4) k).symm
      have h1_zq5k : 1 - z ^ 2 * q ^ 5 * Q ^ k ≠ 0 :=
        sub_ne_zero.mpr (hnb_lt (hz2pow 5) k).symm
      rw [div_mul_eq_mul_div _ _ ((z * q) ^ k), div_mul_eq_mul_div _ _ ((z * q) ^ k),
        div_mul_div_comm, div_mul_div_comm]
      refine (div_eq_div_iff
        (mul_ne_zero (mul_ne_zero h1_4 h1_5) (mul_ne_zero hQk (mul_ne_zero hne5 hne4)))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h1z h1_zq4k) h1_zq5k)
          (mul_ne_zero hQk (mul_ne_zero hz4k hz5k)))).mpr ?_
      calc q * z * (1 - z * q) * (1 - z * q ^ 2) *
              (TauCeti.qPochhammer (z * q ^ 5) Q k * TauCeti.qPochhammer (z * q ^ 6) Q k *
                TauCeti.qPochhammer (z * q ^ 7) Q k * (z * q) ^ k) *
              ((1 - z) * (1 - z ^ 2 * q ^ 4 * Q ^ k) * (1 - z ^ 2 * q ^ 5 * Q ^ k) *
                (TauCeti.qPochhammer Q Q k *
                  (TauCeti.qPochhammer (z ^ 2 * q ^ 4) Q k *
                    TauCeti.qPochhammer (z ^ 2 * q ^ 5) Q k)))
          = q * z *
              ((TauCeti.qPochhammer (z * q ^ 5) Q k * (1 - z)) *
                (TauCeti.qPochhammer (z * q ^ 6) Q k * (1 - z * q)) *
                (TauCeti.qPochhammer (z * q ^ 7) Q k * (1 - z * q ^ 2))) *
              ((1 - z ^ 2 * q ^ 4 * Q ^ k) * TauCeti.qPochhammer (z ^ 2 * q ^ 4) Q k) *
              ((1 - z ^ 2 * q ^ 5 * Q ^ k) * TauCeti.qPochhammer (z ^ 2 * q ^ 5) Q k) *
              TauCeti.qPochhammer Q Q k * (z * q) ^ k := by ring
        _ = q * z *
              (((1 - z * Q ^ k) * TauCeti.qPochhammer z Q k) *
                ((1 - z * q * Q ^ k) * TauCeti.qPochhammer (z * q) Q k) *
                ((1 - z * q ^ 2 * Q ^ k) * TauCeti.qPochhammer (z * q ^ 2) Q k)) *
              (TauCeti.qPochhammer (z ^ 2 * q ^ 9) Q k * (1 - z ^ 2 * q ^ 4)) *
              (TauCeti.qPochhammer (z ^ 2 * q ^ 10) Q k * (1 - z ^ 2 * q ^ 5)) *
              TauCeti.qPochhammer Q Q k * (z * q) ^ k := by
            rw [hsh0, hsh1, hsh2, ← hsh4, ← hsh5]
        _ = q * z * (1 - z * Q ^ k) * (1 - z * q * Q ^ k) * (1 - z * q ^ 2 * Q ^ k) *
              (TauCeti.qPochhammer z Q k * TauCeti.qPochhammer (z * q) Q k *
                TauCeti.qPochhammer (z * q ^ 2) Q k * (z * q) ^ k) *
              ((1 - z ^ 2 * q ^ 4) * (1 - z ^ 2 * q ^ 5) *
                (TauCeti.qPochhammer Q Q k *
                  (TauCeti.qPochhammer (z ^ 2 * q ^ 10) Q k *
                    TauCeti.qPochhammer (z ^ 2 * q ^ 9) Q k))) := by ring
    have hs_T1 : Summable T₁ := by
      refine Summable.of_norm_bounded ((hsum_U.norm).mul_left ((1 + ‖z‖) / ‖1 - z‖)) fun k ↦ ?_
      dsimp only [T₁]; rw [norm_mul, norm_div]
      have hnum : ‖1 - z * Q ^ k‖ ≤ 1 + ‖z‖ :=
        (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith [norm_mul_pow_le' hq5 z k])
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (norm_nonneg _))
        (norm_nonneg _)
    have hs_T2 : Summable T₂ := by
      refine Summable.of_norm_bounded hsum_U.norm fun k ↦ ?_
      dsimp only [T₂]; rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq5.le)
    rw [hT1_eq, hT2_eq, hT3_eq]
    refine eq_add_of_sub_eq' ?_
    rw [← hs_T1.tsum_sub hs_T2, (hs_T1.sub hs_T2).tsum_eq_zero_add]
    have h0 : T₁ 0 - T₂ 0 = 0 := by
      dsimp only [T₁, T₂]
      rw [pow_zero, mul_one, one_mul, div_self h1z, one_mul, sub_self]
    rw [h0, zero_add]
    refine tsum_congr fun k ↦ ?_
    dsimp only [T₁, T₂, T₃, U]
    have hdiff_coeff : (1 - z * Q ^ (k + 1)) / (1 - z) - Q ^ (k + 1) =
        (1 - Q ^ (k + 1)) / (1 - z) := by field_simp [h1z]; ring
    rw [← sub_mul, hdiff_coeff]
    have h1_Qk1 : 1 - Q ^ (k + 1) ≠ 0 := one_sub_ne_zero_of_norm_lt_one' (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq5 (Nat.succ_ne_zero k))
    have hQk := qPochhammer_self_ne_zero_of_norm_lt_one hq5 k
    have hz4k := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 4) hq5 k
    have hz5k := qPochhammer_ne_zero_of_norm_lt_one (hz2pow 5) hq5 k
    have h1_zq4k : 1 - z ^ 2 * q ^ 4 * Q ^ k ≠ 0 :=
      sub_ne_zero.mpr (hnb_lt (hz2pow 4) k).symm
    have h1_zq5k : 1 - z ^ 2 * q ^ 5 * Q ^ k ≠ 0 :=
      sub_ne_zero.mpr (hnb_lt (hz2pow 5) k).symm
    rw [TauCeti.qPochhammer_succ z Q k, TauCeti.qPochhammer_succ (z * q) Q k,
      TauCeti.qPochhammer_succ (z * q ^ 2) Q k, TauCeti.qPochhammer_succ Q Q k,
      TauCeti.qPochhammer_succ (z ^ 2 * q ^ 4) Q k, TauCeti.qPochhammer_succ (z ^ 2 * q ^ 5) Q k,
      ← pow_succ' Q k, pow_succ (z * q) k]
    field_simp [h1z, h1_Qk1, hQk, hz4k, hz5k, h1_zq4k, h1_zq5k]

private lemma qPochhammerInf_mul_ramanujanAq_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    TauCeti.qPochhammerInf (z * q) q * ramanujanAq q (-z) =
      (1 - z * q) * (TauCeti.qPochhammerInf ((q * z) * q) q * ramanujanAq q (-(q * z))) +
        q * z * (1 - z * q) * (1 - z * q ^ 2) *
          (TauCeti.qPochhammerInf ((q ^ 2 * z) * q) q * ramanujanAq q (-(q ^ 2 * z))) := by
  have hs := ramanujanAq_shift_relation hq (-z)
  rw [show q * (-z) = -(q * z) by ring, show q ^ 2 * (-z) = -(q ^ 2 * z) by ring] at hs
  have hAq : ramanujanAq q (-z) =
      ramanujanAq q (-(q * z)) + q * z * ramanujanAq q (-(q ^ 2 * z)) := by
    linear_combination hs
  have hp1 := qPochhammerInf_shift_mul' hq (show z * q * q = (q * z) * q by ring)
  have hp2 := qPochhammerInf_shift_mul' hq (show (q * z) * q * q = (q ^ 2 * z) * q by ring)
  calc TauCeti.qPochhammerInf (z * q) q * ramanujanAq q (-z)
      = TauCeti.qPochhammerInf (z * q) q * ramanujanAq q (-(q * z)) +
          q * z * TauCeti.qPochhammerInf (z * q) q * ramanujanAq q (-(q ^ 2 * z)) := by
        rw [hAq]; ring
    _ = (1 - z * q) * (TauCeti.qPochhammerInf ((q * z) * q) q * ramanujanAq q (-(q * z))) +
          q * z * ((1 - z * q) * TauCeti.qPochhammerInf ((q * z) * q) q) *
            ramanujanAq q (-(q ^ 2 * z)) := by rw [hp1]; ring
    _ = _ := by rw [hp2]; ring

private lemma differentiable_ramanujanAq_neg {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ fun z : ℂ ↦ ramanujanAq q (-z) := by
  have heq : (fun z : ℂ ↦ ramanujanAq q (-z)) =
      fun z ↦ ∑' n : ℕ, (q ^ (n ^ 2) / TauCeti.qPochhammer q q n) * z ^ n := by
    ext z; rw [ramanujanAq_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [← mul_pow]; ring]
    have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ n * q ^ (n ^ 2) * ((-1 : ℂ) ^ n * z ^ n) / TauCeti.qPochhammer q q n
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * q ^ (n ^ 2) * z ^ n /
            TauCeti.qPochhammer q q n := by ring
      _ = q ^ (n ^ 2) / TauCeti.qPochhammer q q n * z ^ n := by rw [hneg, one_mul]; ring
  rw [heq, ← differentiableOn_univ]
  intro z _
  set R : ℝ := ‖z‖ + 1
  have hqqInf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  set Cq := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hs_u : Summable fun n : ℕ ↦ ‖q ^ (n ^ 2) / TauCeti.qPochhammer q q n‖ * R ^ n := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * R) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const R
    have hratio : Summable fun n : ℕ ↦ ‖q‖ ^ (n ^ 2) * R ^ n := by
      refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        hsq, pow_add, pow_succ R n]
      have hq2n : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc ‖q‖ ^ (n ^ 2) * ‖q‖ ^ (2 * n + 1) * (R ^ n * R)
          ≤ ‖q‖ ^ (n ^ 2) * ‖q‖ ^ n * (R ^ n * R) := by gcongr
        _ = (‖q‖ ^ n * R) * (‖q‖ ^ (n ^ 2) * R ^ n) := by ring
        _ ≤ (1 / 2) * (‖q‖ ^ (n ^ 2) * R ^ n) := mul_le_mul_of_nonneg_right hn.le (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hratio.mul_left Cq)
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    have hqi := norm_inv_qPochhammer_le' hq hqqInf n
    calc ‖q‖ ^ (n ^ 2) * ‖(TauCeti.qPochhammer q q n)⁻¹‖ * R ^ n
        ≤ ‖q‖ ^ (n ^ 2) * Cq * R ^ n := by gcongr
      _ = Cq * (‖q‖ ^ (n ^ 2) * R ^ n) := by ring
  have hdiff_ball : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, (q ^ (n ^ 2) / TauCeti.qPochhammer q q n) * w ^ n)
      (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hs_u
      (fun n ↦ (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
      Metric.isOpen_ball fun n w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (norm_nonneg _)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)).differentiableWithinAt

/-- Andrews's singularity-free identity for the Rogers--Ramanujan function on $\mathbb{C}$:
for $q \ne 0$, $\lVert q \rVert < 1$, and $\lVert z q^5 \rVert < 1$,
$$(z q; q)_\infty \sum_{n = 0}^\infty \frac{q^{n^2} z^n}{(q; q)_n} =
  \mathrm{rogersRamanujanKernel}(q, z).$$ -/
theorem qPochhammerInf_mul_ramanujanAq_neg_eq_rogersRamanujanKernel {q z : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : ‖z * q ^ 5‖ < 1) :
    TauCeti.qPochhammerInf (z * q) q * ramanujanAq q (-z) = rogersRamanujanKernel q z := by
  have hq5_pos : 0 < ‖q ^ 5‖ := norm_pos_iff.mpr (pow_ne_zero 5 hq0)
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let G : ℂ → ℂ := fun w ↦ TauCeti.qPochhammerInf (w * q) q * ramanujanAq q (-w)
  let D : ℂ → ℂ := fun w ↦ G w - rogersRamanujanKernel q w
  have hG_an : AnalyticOnNhd ℂ G Set.univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    exact (((TauCeti.differentiable_qPochhammerInf_left hq).comp
      (differentiable_id.mul_const q)).mul (differentiable_ramanujanAq_neg hq)).differentiableOn
  have hH_an : AnalyticOnNhd ℂ (rogersRamanujanKernel q) (Metric.ball 0 ‖q ^ 5‖⁻¹) :=
    analyticOnNhd_rogersRamanujanKernel hq0 hq
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ‖q ^ 5‖⁻¹ := by
    rw [Metric.mem_ball, dist_self]; exact inv_pos.mpr hq5_pos
  have hD_an : AnalyticAt ℂ D 0 := (hG_an 0 trivial).sub (hH_an 0 h0_mem)
  have hD0 : D 0 = 0 := by simp [D, G]
  have hDeq : ∀ᶠ w in nhds (0 : ℂ), D w =
      (1 - w * q) * D (q * w) + q * w * (1 - w * q) * (1 - w * q ^ 2) * D (q ^ 2 * w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hq_pos] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [D, G]
    rw [qPochhammerInf_mul_ramanujanAq_shift hq w, rogersRamanujanKernel_shift_eq hq0 hq hw]
    ring
  have hD_top : analyticOrderAt D 0 = ⊤ := by
    by_contra hnt
    obtain ⟨g, hg_an, hg0, hDg⟩ := hD_an.analyticOrderAt_ne_top.mp hnt
    set n := analyticOrderNatAt D 0
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have hn : n = 0 := by omega
      have h0eq : D 0 = g 0 := by simpa [hn] using hDg.self_of_nhds
      exact hg0 (h0eq.symm.trans hD0)
    have hqz_lim : Filter.Tendsto (fun w : ℂ ↦ q * w) (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := q)).mul
        (Filter.tendsto_id : Filter.Tendsto id (nhds (0 : ℂ)) (nhds 0))
    have hq2z_lim : Filter.Tendsto (fun w : ℂ ↦ q ^ 2 * w) (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := q ^ 2)).mul
        (Filter.tendsto_id : Filter.Tendsto id (nhds (0 : ℂ)) (nhds 0))
    have hDg1 := hDg.comp_tendsto hqz_lim
    have hDg2 := hDg.comp_tendsto hq2z_lim
    have hg_eq_within : ∀ᶠ w in nhdsWithin (0 : ℂ) ({0}ᶜ),
        g w = (1 - w * q) * q ^ n * g (q * w) +
          q ^ (2 * n + 1) * w * (1 - w * q) * (1 - w * q ^ 2) * g (q ^ 2 * w) := by
      filter_upwards [nhdsWithin_le_nhds (hDeq.and (hDg.and (hDg1.and hDg2))),
        self_mem_nhdsWithin] with w ⟨heq, hw0, hw1, hw2⟩ hw_ne
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw_ne
      simp only [Function.comp_apply, sub_zero, smul_eq_mul] at hw0 hw1 hw2
      have hwn : w ^ n ≠ 0 := pow_ne_zero n hw_ne
      have hfac : w ^ n * g w = w ^ n * ((1 - w * q) * q ^ n * g (q * w) +
          q ^ (2 * n + 1) * w * (1 - w * q) * (1 - w * q ^ 2) * g (q ^ 2 * w)) := by
        calc w ^ n * g w = D w := hw0.symm
          _ = (1 - w * q) * D (q * w) +
                q * w * (1 - w * q) * (1 - w * q ^ 2) * D (q ^ 2 * w) := heq
          _ = (1 - w * q) * ((q * w) ^ n * g (q * w)) +
                q * w * (1 - w * q) * (1 - w * q ^ 2) * ((q ^ 2 * w) ^ n * g (q ^ 2 * w)) := by
              rw [hw1, hw2]
          _ = w ^ n * ((1 - w * q) * q ^ n * g (q * w) +
                q ^ (2 * n + 1) * w * (1 - w * q) * (1 - w * q ^ 2) * g (q ^ 2 * w)) := by
              rw [mul_pow, mul_pow, ← pow_mul]
              have hp : 2 * n + 1 = 1 + 2 * n := by omega
              rw [hp, pow_add]; ring
      exact mul_left_cancel₀ hwn hfac
    have hlhs : Filter.Tendsto g (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds (g 0)) :=
      hg_an.continuousAt.continuousWithinAt.tendsto
    have hgc1 : Filter.Tendsto (fun w : ℂ ↦ g (q * w)) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds (g 0)) :=
      (hg_an.continuousAt.tendsto.comp hqz_lim).mono_left nhdsWithin_le_nhds
    have hgc2 : Filter.Tendsto (fun w : ℂ ↦ g (q ^ 2 * w)) (nhdsWithin (0 : ℂ) ({0}ᶜ))
        (nhds (g 0)) :=
      (hg_an.continuousAt.tendsto.comp hq2z_lim).mono_left nhdsWithin_le_nhds
    have hrhs : Filter.Tendsto (fun w : ℂ ↦ (1 - w * q) * q ^ n * g (q * w) +
        q ^ (2 * n + 1) * w * (1 - w * q) * (1 - w * q ^ 2) * g (q ^ 2 * w))
        (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds (q ^ n * g 0)) := by
      have hid : Filter.Tendsto (fun w : ℂ ↦ w) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      have ht1 :=
        (((tendsto_const_nhds (x := (1 : ℂ))).sub (hid.mul_const q)).mul_const (q ^ n)).mul hgc1
      have ht2 := ((((tendsto_const_nhds (x := q ^ (2 * n + 1))).mul hid).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (hid.mul_const q))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (hid.mul_const (q ^ 2)))).mul hgc2
      simpa using ht1.add ht2
    have hlim_eq : g 0 = q ^ n * g 0 := tendsto_nhds_unique (hlhs.congr' hg_eq_within) hrhs
    have h1qn : 1 - q ^ n ≠ 0 := one_sub_ne_zero_of_norm_lt_one' (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))
    exact hg0 (mul_left_cancel₀ h1qn (by linear_combination hlim_eq))
  have hD_ev : ∀ᶠ w in nhds (0 : ℂ), G w = rogersRamanujanKernel q w := by
    filter_upwards [analyticOrderAt_eq_top.mp hD_top] with w hw
    exact sub_eq_zero.mp hw
  have hz_ball : z ∈ Metric.ball (0 : ℂ) ‖q ^ 5‖⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, inv_eq_one_div, lt_div_iff₀ hq5_pos]
    rwa [← norm_mul]
  exact (hG_an.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq hH_an
    (convex_ball 0 ‖q ^ 5‖⁻¹).isPreconnected h0_mem hD_ev hz_ball

/-- Andrews's ${}_3\phi_2$ transformation for the Rogers--Ramanujan function on $\mathbb{C}$:
for $q \ne 0$, $\lVert q \rVert < 1$, $\lVert z q^5 \rVert < 1$, and nonvanishing denominator
factors $(z q; q)_\infty \ne 0$, $(z^2 q^2; q^5)_\infty \ne 0$, $(z^2 q^3; q^5)_\infty \ne 0$,
$$\sum_{n=0}^\infty \frac{q^{n^2} z^n}{(q; q)_n} =
  \frac{(z q^5, z^2 q^2, z^2 q^3; q^5)_\infty}{(z q; q)_\infty}
  {}_3\phi_2(z/q, z, z q; z^2 q^2, z^2 q^3; q^5, z q^5).$$ -/
theorem ramanujanAq_neg_eq_phi32 {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : ‖z * q ^ 5‖ < 1)
    (hzq : ∀ k : ℕ, (z * q) * q ^ k ≠ 1)
    (hz2 : ∀ k : ℕ, (z ^ 2 * q ^ 2) * (q ^ 5) ^ k ≠ 1)
    (hz3 : ∀ k : ℕ, (z ^ 2 * q ^ 3) * (q ^ 5) ^ k ≠ 1) :
    ramanujanAq q (-z) =
      (TauCeti.qPochhammerInf (z * q ^ 5) (q ^ 5) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (z ^ 2 * q ^ 3) (q ^ 5) / TauCeti.qPochhammerInf (z * q) q) *
        phi32 (z / q) z (z * q) (z ^ 2 * q ^ 2) (z ^ 2 * q ^ 3) (q ^ 5) (z * q ^ 5) := by
  have hinf := TauCeti.qPochhammerInf_ne_zero hq hzq
  have hk := qPochhammerInf_mul_ramanujanAq_neg_eq_rogersRamanujanKernel hq0 hq hz
  rw [rogersRamanujanKernel_eq_phi32 hq hz2 hz3] at hk
  have hdiv := eq_div_of_mul_eq hinf (by rw [mul_comm, hk])
  rwa [mul_div_right_comm] at hdiv

/-- First Rogers--Ramanujan identity on $\mathbb{C}$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^\infty \frac{q^{n^2}}{(q; q)_n} = \frac{1}{(q; q^5)_\infty (q^4; q^5)_\infty}.$$ -/
theorem rogersRamanujan_first {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  have hsum_eq : (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) = ramanujanAq q (-1) := by
    rw [ramanujanAq_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show (-1 : ℂ) ^ n * q ^ (n ^ 2) * (-1 : ℂ) ^ n =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * q ^ (n ^ 2) by ring,
      show (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
      one_mul]
  rw [hsum_eq]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hand := ramanujanAq_neg_eq_phi32 (z := 1) hq0 hq (by simpa using hq5)
      (by simpa using mul_pow_ne_one_of_norm_lt_one' hq hq)
      (by simpa using mul_pow_ne_one_of_norm_lt_one' hq2 hq5)
      (by simpa using mul_pow_ne_one_of_norm_lt_one' hq3 hq5)
    have hphi :
        phi32 (1 / q) 1 (1 * q) (1 ^ 2 * q ^ 2) (1 ^ 2 * q ^ 3) (q ^ 5) (1 * q ^ 5) = 1 := by
      rw [phi32_eq_tsum, tsum_eq_single 0]
      · simp
      · intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp
    rw [hphi] at hand
    simp only [one_mul, mul_one, one_pow] at hand
    rw [hand]
    have hqu := qPochhammerInf_eq_mul_quintic q hq
    rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
      show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] at hqu
    have h1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
    have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq2
    have h3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq3
    have h4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq4
    have h5 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
    rw [hqu]
    field_simp [h1, h2, h3, h4, h5]

/-- Second Rogers--Ramanujan identity on $\mathbb{C}$: for $\lVert q \rVert < 1$,
$$\sum_{n=0}^\infty \frac{q^{n^2 + n}}{(q; q)_n} =
  \frac{1}{(q^2; q^5)_\infty (q^3; q^5)_\infty}.$$ -/
theorem rogersRamanujan_second {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  have hsum_eq : (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
      ramanujanAq q (-q) := by
    rw [ramanujanAq_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show (-q) ^ n = (-1 : ℂ) ^ n * q ^ n by rw [← mul_pow]; ring,
      show (-1 : ℂ) ^ n * q ^ (n ^ 2) * ((-1 : ℂ) ^ n * q ^ n) =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (q ^ (n ^ 2) * q ^ n) by ring,
      show (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
      one_mul, ← pow_add]
  rw [hsum_eq]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hand := ramanujanAq_neg_eq_phi32 (z := q) hq0 hq
      (by rw [show q * q ^ 5 = q ^ 6 by ring]; exact hq6)
      (by simpa [← sq] using mul_pow_ne_one_of_norm_lt_one' hq2 hq)
      (by simpa only [show q ^ 2 * q ^ 2 = q ^ 4 by ring] using
        mul_pow_ne_one_of_norm_lt_one' hq4 hq5)
      (by simpa only [show q ^ 2 * q ^ 3 = q ^ 5 by ring] using
        mul_pow_ne_one_of_norm_lt_one' hq5 hq5)
    have hphi :
        phi32 (q / q) q (q * q) (q ^ 2 * q ^ 2) (q ^ 2 * q ^ 3) (q ^ 5) (q * q ^ 5) = 1 := by
      rw [div_self hq0, phi32_eq_tsum, tsum_eq_single 0]
      · simp
      · intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp
    rw [hphi, mul_one] at hand
    rw [hand, show q * q ^ 5 = q ^ 6 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
      show q ^ 2 * q ^ 3 = q ^ 5 by ring, show q * q = q ^ 2 by ring]
    have hs1 := qPochhammerInf_shift_mul' hq5 (show q * q ^ 5 = q ^ 6 by ring)
    have hsq := qPochhammerInf_shift_mul' hq (show q * q = q ^ 2 by ring)
    have hqu := qPochhammerInf_eq_mul_quintic q hq
    rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
      show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] at hqu
    have h1q := one_sub_ne_zero_of_norm_lt_one' hq
    have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq2
    have h3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq3
    have h4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq4
    have h5 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
    have hcomb : (1 - q) * TauCeti.qPochhammerInf (q ^ 2) q =
        (1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
      calc (1 - q) * TauCeti.qPochhammerInf (q ^ 2) q = TauCeti.qPochhammerInf q q := hsq.symm
        _ = _ := by rw [hqu, hs1]
    have hq2_eq : TauCeti.qPochhammerInf (q ^ 2) q =
        TauCeti.qPochhammerInf (q ^ 6) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) :=
      mul_left_cancel₀ h1q (by linear_combination hcomb)
    rw [hq2_eq]
    have h6 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq6
    field_simp [h2, h3, h4, h5, h6]

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the first Rogers--Ramanujan identity at $q = 1 / 2$ on
$\mathbb{C}$, verifying both equality and nonvanishing. -/
theorem rogersRamanujan_first_witness :
    (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) / TauCeti.qPochhammer (1 / 2) (1 / 2) n) =
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 32) *
          TauCeti.qPochhammerInf (1 / 16) (1 / 32))⁻¹ ∧
      (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) / TauCeti.qPochhammer (1 / 2) (1 / 2) n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq5 : ‖(1 / 32 : ℂ)‖ < 1 := by norm_num
  have hq4 : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have h := rogersRamanujan_first hq
  rw [show (1 / 2 : ℂ) ^ 5 = 1 / 32 by norm_num, show (1 / 2 : ℂ) ^ 4 = 1 / 16 by norm_num] at h
  exact ⟨h, h ▸ inv_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq4))⟩

/-- Concrete non-vacuity witness for Andrews's ${}_3\phi_2$ Rogers--Ramanujan representation at
$(q, z) = (1 / 2, 1 / 2)$ on $\mathbb{C}$ (where all parameters lie strictly inside the unit
disk and ${}_3\phi_2$ is non-terminating), verifying both equality and nonvanishing. -/
theorem rogersRamanujan_andrews_witness :
    ramanujanAq (1 / 2 : ℂ) (-(1 / 2)) =
      (TauCeti.qPochhammerInf (1 / 64 : ℂ) (1 / 32) * TauCeti.qPochhammerInf (1 / 16) (1 / 32) *
          TauCeti.qPochhammerInf (1 / 32) (1 / 32) / TauCeti.qPochhammerInf (1 / 4) (1 / 2)) *
        phi32 1 (1 / 2) (1 / 4) (1 / 16) (1 / 32) (1 / 32) (1 / 64) ∧
      ramanujanAq (1 / 2 : ℂ) (-(1 / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq5 : ‖(1 / 32 : ℂ)‖ < 1 := by norm_num
  have h14 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have h116 : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have h132 : ‖(1 / 32 : ℂ)‖ < 1 := by norm_num
  have h := ramanujanAq_neg_eq_phi32 (q := (1 / 2 : ℂ)) (z := (1 / 2 : ℂ)) (by norm_num) hq
    (by norm_num)
    (fun k hk ↦ mul_pow_ne_one_of_norm_lt_one' h14 hq k (by convert hk using 1; norm_num))
    (fun k hk ↦ mul_pow_ne_one_of_norm_lt_one' h116 hq5 k (by convert hk using 1; norm_num))
    (fun k hk ↦ mul_pow_ne_one_of_norm_lt_one' h132 hq5 k (by convert hk using 1; norm_num))
  norm_num at h
  refine ⟨h, ?_⟩
  have hne := rogersRamanujan_second hq
  rw [show (1 / 2 : ℂ) ^ 5 = 1 / 32 by norm_num, show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num,
    show (1 / 2 : ℂ) ^ 3 = 1 / 8 by norm_num] at hne
  have hsum : ramanujanAq (1 / 2 : ℂ) (-(1 / 2)) =
      ∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2 + n) / TauCeti.qPochhammer (1 / 2) (1 / 2) n := by
    rw [ramanujanAq_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show (-(1 / 2 : ℂ)) ^ n = (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n by rw [← mul_pow]; ring,
      show (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n ^ 2) * ((-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((1 / 2 : ℂ) ^ (n ^ 2) * (1 / 2 : ℂ) ^ n) by ring,
      show (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
      one_mul, ← pow_add]
  rw [hsum, hne]
  exact inv_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))

end Witnesses

end RogersRamanujanAndrews

end QCalculus
