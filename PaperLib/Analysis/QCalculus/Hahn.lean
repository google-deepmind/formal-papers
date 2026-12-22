module

public import PaperLib.Analysis.QCalculus.ChenLiu

/-!
# Homogeneous Hahn Polynomials and Rogers--Szegő Polynomials

Reusable development of Liu's homogeneous Hahn polynomials $\Phi_n^{(\alpha)}(x, y \mid q)$ and
Rogers--Szegő polynomials $\mathrm{r}_n(x, y \mid q)$ on top of `QAnalogue.qBinom`,
`TauCeti.qPochhammer`, and `Polynomial.adaptedQDerivative`:

1. **Homogeneous Hahn polynomials**: `hahnPoly`, explicit finite-sum expansion, boundary and base
   evaluations, homogeneity, univariate polynomial lift `hahnPolyX`, Chen--Liu $D_q$ lowering in
   both the second and first variables, and norm upper bounds for $\lVert q \rVert < 1$.
2. **Rogers--Szegő polynomials**: `rogersSzego`, specialization $\mathrm{r}_n(x, y \mid q) =
   \Phi_n^{(0)}(x, y \mid q)$, symmetry $\mathrm{r}_n(x, y \mid q) = \mathrm{r}_n(y, x \mid q)$,
   homogeneity, three-term recurrence, Chen--Liu $D_q$ lowering, and the $\alpha = q^m \to 0$
   limit $\lim_{m \to \infty} \Phi_n^{(q^m)}(x, y \mid q) = \mathrm{r}_n(x, y \mid q)$ for
   $\lVert q \rVert < 1$.

## Main declarations

* `QCalculus.hahnPoly`, `QCalculus.hahnPoly_def`, `QCalculus.hahnPoly_zero`,
  `QCalculus.hahnPoly_one`, `QCalculus.hahnPoly_zero_left`, `QCalculus.hahnPoly_zero_right`,
  `QCalculus.hahnPoly_one_param`, `QCalculus.hahnPoly_smul`, `QCalculus.hahnPolyX`,
  `QCalculus.eval_hahnPolyX`, `QCalculus.adaptedQDerivative_hahnPolyX`,
  `QCalculus.chenLiuDeriv_hahnPoly_right`, `QCalculus.norm_qBinom_le`,
  `QCalculus.norm_hahnPoly_le`.
* `QCalculus.rogersSzego`, `QCalculus.rogersSzego_def`, `QCalculus.rogersSzego_eq_hahnPoly_zero`,
  `QCalculus.rogersSzego_comm`, `QCalculus.rogersSzego_zero`, `QCalculus.rogersSzego_one`,
  `QCalculus.rogersSzego_succ_eq`, `QCalculus.tendsto_hahnPoly_pow_rogersSzego`.

## References

* Ronald Orozco López, *On the Heine Binomial Operators*, arXiv:2410.18058 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

open scoped Polynomial

/-! ### Homogeneous Hahn polynomials $\Phi_n^{(\alpha)}(x, y \mid q)$ -/

section HahnCommRing

variable {R : Type*} [CommRing R]

private lemma qBinom_mul_one_sub_pow_sub {q : R} (n k : ℕ) :
    QAnalogue.qBinom q (n + 1) k * (1 - q ^ (n + 1 - k)) =
      (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
  rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
  linear_combination (1 - q) * QAnalogue.qBinom_mul_qInt_sub q n k

/-- Liu's homogeneous Hahn polynomial
$\Phi_n^{(\alpha)}(x, y \mid q) = \sum_{k=0}^n \binom{n}{k}_q (\alpha; q)_k x^k y^{n-k}$ over any
commutative ring `R`. -/
def hahnPoly (n : ℕ) (q α x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * x ^ k * y ^ (n - k)

/-- Explicit finite-sum definition of `QCalculus.hahnPoly`. -/
theorem hahnPoly_def (n : ℕ) (q α x y : R) :
    hahnPoly n q α x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * x ^ k * y ^ (n - k) :=
  rfl

@[simp, grind =]
theorem hahnPoly_zero (q α x y : R) : hahnPoly 0 q α x y = 1 := by
  simp [hahnPoly_def]

@[simp, grind =]
theorem hahnPoly_one (q α x y : R) : hahnPoly 1 q α x y = y + (1 - α) * x := by
  rw [hahnPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, pow_zero,
    pow_one, one_mul, mul_one, Nat.sub_self, QAnalogue.qBinom_self, TauCeti.qPochhammer_one]

@[simp, grind =]
theorem hahnPoly_zero_left (n : ℕ) (q α y : R) : hahnPoly n q α 0 y = y ^ n := by
  rw [hahnPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [zero_pow hk, mul_zero, zero_mul]
  · simp

@[simp, grind =]
theorem hahnPoly_zero_right (n : ℕ) (q α x : R) :
    hahnPoly n q α x 0 = TauCeti.qPochhammer α q n * x ^ n := by
  rw [hahnPoly_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · simp

/-- At parameter $\alpha = 1$, $(1; q)_k = 0$ for all $k \ge 1$, so $\Phi_n^{(1)}(x, y \mid q) =
y^n$. -/
@[simp, grind =]
theorem hahnPoly_one_param (n : ℕ) (q x y : R) : hahnPoly n q 1 x y = y ^ n := by
  rw [hahnPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [TauCeti.qPochhammer_one_left]
  · simp

/-- Degree-$n$ homogeneity $\Phi_n^{(\alpha)}(c x, c y \mid q) = c^n \Phi_n^{(\alpha)}(x, y \mid
q)$. -/
theorem hahnPoly_smul (n : ℕ) (q α c x y : R) :
    hahnPoly n q α (c * x) (c * y) = c ^ n * hahnPoly n q α x y := by
  rw [hahnPoly_def, hahnPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow, show c ^ n = c ^ k * c ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  ring

/-- Polynomial lift of the homogeneous Hahn polynomial in its second variable $Y \in R[X]$:
$\Phi_n^{(\alpha)}(b, X \mid q) \in R[X]$. -/
noncomputable def hahnPolyX (n : ℕ) (q α b : R) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * b ^ k) *
      Polynomial.X ^ (n - k)

theorem hahnPolyX_def (n : ℕ) (q α b : R) :
    hahnPolyX n q α b =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * b ^ k) *
          Polynomial.X ^ (n - k) :=
  rfl

@[simp, grind =]
theorem eval_hahnPolyX (n : ℕ) (q α b x : R) :
    (hahnPolyX n q α b).eval x = hahnPoly n q α b x := by
  rw [hahnPolyX_def, Polynomial.eval_finsetSum, hahnPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Adapted $q$-derivative lowering of `hahnPolyX` in its polynomial variable $X$:
$D'_q(\Phi_{n+1}^{(\alpha)}(b, X \mid q)) = (1 - q^{n+1}) \Phi_n^{(\alpha)}(b, X \mid q)$. -/
theorem adaptedQDerivative_hahnPolyX (n : ℕ) (q α b : R) :
    Polynomial.adaptedQDerivative q (hahnPolyX (n + 1) q α b) =
      (1 - q ^ (n + 1)) • hahnPolyX n q α b := by
  rw [hahnPolyX_def, map_sum, Finset.sum_range_succ _ (n + 1)]
  have hlast :
      Polynomial.adaptedQDerivative q
        (Polynomial.C (QAnalogue.qBinom q (n + 1) (n + 1) *
          TauCeti.qPochhammer α q (n + 1) * b ^ (n + 1)) *
          Polynomial.X ^ (n + 1 - (n + 1))) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, Polynomial.adaptedQDerivative_C]
  rw [hlast, add_zero, hahnPolyX_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.adaptedQDerivative_X_pow, hsub,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
    ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  calc
    QAnalogue.qBinom q (n + 1) k * TauCeti.qPochhammer α q k * b ^ k * (1 - q ^ (n + 1 - k))
        = (QAnalogue.qBinom q (n + 1) k * (1 - q ^ (n + 1 - k))) *
            TauCeti.qPochhammer α q k * b ^ k := by ring
    _ = (1 - q ^ (n + 1)) * (QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * b ^ k) := by
          rw [qBinom_mul_one_sub_pow_sub]; ring

end HahnCommRing

/-! ### Rogers--Szegő polynomials $\mathrm{r}_n(x, y \mid q)$ -/

section RogersSzegoCommRing

variable {R : Type*} [CommRing R]

/-- Homogeneous bivariate Rogers--Szegő polynomial
$\mathrm{r}_n(x, y \mid q) = \sum_{k=0}^n \binom{n}{k}_q x^k y^{n-k}$ over any commutative ring
`R`. -/
def rogersSzego (n : ℕ) (q x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k * y ^ (n - k)

/-- Explicit finite-sum definition of `QCalculus.rogersSzego`. -/
theorem rogersSzego_def (n : ℕ) (q x y : R) :
    rogersSzego n q x y =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k * y ^ (n - k) :=
  rfl

/-- Specialization $\mathrm{r}_n(x, y \mid q) = \Phi_n^{(0)}(x, y \mid q)$. -/
theorem rogersSzego_eq_hahnPoly_zero (n : ℕ) (q x y : R) :
    rogersSzego n q x y = hahnPoly n q 0 x y := by
  simp [rogersSzego_def, hahnPoly_def]

@[simp, grind =]
theorem rogersSzego_zero (q x y : R) : rogersSzego 0 q x y = 1 := by
  simp [rogersSzego_def]

@[simp, grind =]
theorem rogersSzego_one (q x y : R) : rogersSzego 1 q x y = y + x := by
  simp [rogersSzego_eq_hahnPoly_zero]

@[simp, grind =]
theorem rogersSzego_zero_left (n : ℕ) (q y : R) : rogersSzego n q 0 y = y ^ n := by
  simp [rogersSzego_eq_hahnPoly_zero]

@[simp, grind =]
theorem rogersSzego_zero_right (n : ℕ) (q x : R) : rogersSzego n q x 0 = x ^ n := by
  simp [rogersSzego_eq_hahnPoly_zero]

/-- Symmetry $\mathrm{r}_n(x, y \mid q) = \mathrm{r}_n(y, x \mid q)$ of the homogeneous
Rogers--Szegő polynomials. -/
theorem rogersSzego_comm (n : ℕ) (q x y : R) :
    rogersSzego n q x y = rogersSzego n q y x := by
  rw [rogersSzego_def, rogersSzego_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, QAnalogue.qBinom_sub_self q hkn,
    Nat.sub_sub_self hkn]
  ring

/-- Pascal-type recurrence
$\mathrm{r}_{n+1}(x, y \mid q) = y \mathrm{r}_n(q x, y \mid q) + x \mathrm{r}_n(x, y \mid q)$. -/
theorem rogersSzego_succ_eq (n : ℕ) (q x y : R) :
    rogersSzego (n + 1) q x y =
      y * rogersSzego n q (q * x) y + x * rogersSzego n q x y := by
  rw [rogersSzego_def (n + 1), Finset.sum_range_succ' _ (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, pow_zero, Nat.sub_zero, one_mul]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (n + 1) (k + 1) * x ^ (k + 1) * y ^ (n + 1 - (k + 1))) =
        (∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * x ^ (k + 1) * y ^ (n - k)) +
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, QAnalogue.qBinom_succ_succ]
    ring
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * x ^ (k + 1) * y ^ (n - k)) +
        y ^ (n + 1) =
      y * rogersSzego n q (q * x) y := by
    rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
      mul_zero, zero_mul, zero_mul, add_zero, rogersSzego_def, Finset.mul_sum,
      Finset.sum_range_succ' _ n]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, Nat.sub_zero, one_mul, ← pow_succ']
    refine congrArg (· + y ^ (n + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hlt : k + 1 ≤ n := Finset.mem_range.mp hk
    have hy : y ^ (n - k) = y * y ^ (n - (k + 1)) := by
      rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
    rw [mul_pow, hy]
    ring
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n - k)) =
      x * rogersSzego n q x y := by
    rw [rogersSzego_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  rw [hsplit, add_right_comm, h1, h2]

end RogersSzegoCommRing

/-! ### Scalar differentiation, uniform $q$-binomial bounds, and $\alpha = q^m \to 0$ limits -/

section HahnAnalytic

/-- Scalar Chen--Liu differentiation of `hahnPoly` in its second variable $x$:
$D_q(t \mapsto \Phi_{n+1}^{(\alpha)}(b, t \mid q))(x) = (1 - q^{n+1}) \Phi_n^{(\alpha)}(b, x \mid
q)$. -/
theorem chenLiuDeriv_hahnPoly_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (q α b x : 𝕜) :
    chenLiuDeriv q (fun t ↦ hahnPoly (n + 1) q α b t) x =
      (1 - q ^ (n + 1)) * hahnPoly n q α b x := by
  have hfn : (fun t : 𝕜 ↦ hahnPoly (n + 1) q α b t) = fun t ↦ (hahnPolyX (n + 1) q α b).eval t :=
    funext fun t ↦ (eval_hahnPolyX (n + 1) q α b t).symm
  rw [hfn, chenLiuDeriv_eval_poly, adaptedQDerivative_hahnPolyX, Polynomial.eval_smul,
    eval_hahnPolyX, smul_eq_mul]

/-- Uniform upper bound on Gaussian $q$-binomial coefficients in a complete normed field `𝕜` with
$\lVert q \rVert < 1$: for all $n, k \in \mathbb{N}$,
$\lVert \binom{n}{k}_q \rVert \le \frac{2 \exp(2 / (1 - \lVert q \rVert))}{\lVert (q; q)_\infty
\rVert}$. -/
theorem norm_qBinom_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n k : ℕ) :
    ‖QAnalogue.qBinom q n k‖ ≤
      2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hq_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hpos : 0 < 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ :=
    div_pos (by positivity) (norm_pos_iff.mpr hq_inf)
  by_cases hkn : k ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hprod : QAnalogue.qBinom q (k + r) k * TauCeti.qPochhammer q q k =
        TauCeti.qPochhammer (q ^ (r + 1)) q k := by
      rw [add_comm k r]
      have hdiv := qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_left k r)
      have hadd := TauCeti.qPochhammer_add q q r k
      rw [← pow_succ' q r] at hadd
      have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
      have hqr := qPochhammer_self_ne_zero_of_norm_lt_one hq r
      rw [hdiv, Nat.add_sub_cancel, hadd]
      field_simp [hqk, hqr]
    have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hbin_eq : QAnalogue.qBinom q (k + r) k =
        TauCeti.qPochhammer (q ^ (r + 1)) q k *
          (TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q) := by
      have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
      have htail_ne : TauCeti.qPochhammerInf (q * q ^ k) q ≠ 0 :=
        right_ne_zero_of_mul (hfac ▸ hq_inf)
      rw [eq_div_of_mul_eq hqk_ne hprod, hfac]
      field_simp [hqk_ne, htail_ne]
    rw [hbin_eq, norm_mul, norm_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hqr1 : ‖q ^ (r + 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have h1 : ‖TauCeti.qPochhammer (q ^ (r + 1)) q k‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
      refine (norm_qPochhammer_le_exp (q ^ (r + 1)) hq k).trans (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_right hqr1 (sub_pos.mpr hq).le
    have hqqk : ‖q * q ^ k‖ ≤ 1 := by
      rw [← pow_succ', norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have h2 : ‖TauCeti.qPochhammerInf (q * q ^ k) q‖ ≤ 2 * Real.exp (1 / (1 - ‖q‖)) := by
      have hsub : ‖1 - q * q ^ k‖ ≤ 2 :=
        (norm_sub_le (1 : 𝕜) (q * q ^ k)).trans (by rw [norm_one]; linarith)
      have hexp : ‖q‖ * ‖q * q ^ k‖ / (1 - ‖q‖) ≤ 1 / (1 - ‖q‖) := by
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
        exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hqqk
      exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ k)).trans
        (mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by norm_num))
    calc
      ‖TauCeti.qPochhammer (q ^ (r + 1)) q k‖ * ‖TauCeti.qPochhammerInf (q * q ^ k) q‖
          ≤ Real.exp (1 / (1 - ‖q‖)) * (2 * Real.exp (1 / (1 - ‖q‖))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp (2 / (1 - ‖q‖)) := by
            rw [mul_left_comm, ← Real.exp_add, show 1 / (1 - ‖q‖) + 1 / (1 - ‖q‖) =
              2 / (1 - ‖q‖) by ring]
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hkn), norm_zero]
    exact hpos.le

/-- Polynomial-growth norm bound on `hahnPoly n q α x y` for $\lVert q \rVert < 1$:
$\lVert \Phi_n^{(\alpha)}(x, y \mid q) \rVert \le C_{q, \alpha} (n + 1) \max(\lVert x \rVert,
\lVert y \rVert)^n$. -/
theorem norm_hahnPoly_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (α x y : 𝕜) (n : ℕ) :
    ‖hahnPoly n q α x y‖ ≤
      (2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
        (n + 1 : ℝ) * (max ‖x‖ ‖y‖) ^ n := by
  rw [hahnPoly_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * x ^ k * y ^ (n - k)‖ ≤
        (2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
          (max ‖x‖ ‖y‖) ^ n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hb := norm_qBinom_le hq n k
    have hp := norm_qPochhammer_le_exp α hq k
    have hxy : ‖x‖ ^ k * ‖y‖ ^ (n - k) ≤ (max ‖x‖ ‖y‖) ^ n := by
      calc
        ‖x‖ ^ k * ‖y‖ ^ (n - k)
            ≤ (max ‖x‖ ‖y‖) ^ k * (max ‖x‖ ‖y‖) ^ (n - k) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) k)
                (pow_le_pow_left₀ (norm_nonneg y) (le_max_right _ _) (n - k))
                (pow_nonneg (norm_nonneg y) _)
                (pow_nonneg (le_trans (norm_nonneg x) (le_max_left _ _)) _)
        _ = (max ‖x‖ ‖y‖) ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hcoef :
        ‖QAnalogue.qBinom q n k‖ * ‖TauCeti.qPochhammer α q k‖ ≤
          2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
      calc
        ‖QAnalogue.qBinom q n k‖ * ‖TauCeti.qPochhammer α q k‖
            ≤ (2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
                Real.exp (‖α‖ / (1 - ‖q‖)) :=
              mul_le_mul hb hp (norm_nonneg _)
                (div_nonneg (by positivity) (norm_nonneg _))
        _ = 2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
              rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
                show 2 / (1 - ‖q‖) + ‖α‖ / (1 - ‖q‖) = (2 + ‖α‖) / (1 - ‖q‖) by ring]
    calc
      ‖QAnalogue.qBinom q n k‖ * ‖TauCeti.qPochhammer α q k‖ * ‖x‖ ^ k * ‖y‖ ^ (n - k)
          = (‖QAnalogue.qBinom q n k‖ * ‖TauCeti.qPochhammer α q k‖) *
              (‖x‖ ^ k * ‖y‖ ^ (n - k)) := by ring
      _ ≤ (2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
            (max ‖x‖ ‖y‖) ^ n :=
          mul_le_mul hcoef hxy (by positivity) (div_nonneg (by positivity) (norm_nonneg _))
  calc
    (∑ k ∈ Finset.range (n + 1),
        ‖QAnalogue.qBinom q n k * TauCeti.qPochhammer α q k * x ^ k * y ^ (n - k)‖)
        ≤ ∑ _k ∈ Finset.range (n + 1),
            (2 * Real.exp ((2 + ‖α‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
              (max ‖x‖ ‖y‖) ^ n := Finset.sum_le_sum hterm
    _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

/-- Pointwise limit $\lim_{m \to \infty} \Phi_n^{(q^m)}(x, y \mid q) = \mathrm{r}_n(x, y \mid q)$
in any normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_hahnPoly_pow_rogersSzego {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) (x y : 𝕜) :
    Filter.Tendsto (fun m : ℕ ↦ hahnPoly n q (q ^ m) x y) Filter.atTop
      (nhds (rogersSzego n q x y)) := by
  simp only [hahnPoly_def, rogersSzego_def]
  refine tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_
  have hqp : Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (q ^ m) q k) Filter.atTop
      (nhds 1) := by
    have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hprod := tendsto_finsetProd (Finset.range k) fun j _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (hq0.mul_const (q ^ j))
    rw [Finset.prod_const_one] at hprod
    simpa only [TauCeti.qPochhammer_def] using hprod
  simpa using ((tendsto_const_nhds.mul hqp).mul_const (x ^ k)).mul_const (y ^ (n - k))

end HahnAnalytic

end QCalculus
