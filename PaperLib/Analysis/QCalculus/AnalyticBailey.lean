module

public import PaperLib.Analysis.QCalculus.BaileyChain
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Analytic Univariate, Multi-Fold, and Doubled Bailey Lemmas

Analytic Layer 3 theory of univariate and $l$-fold Bailey lemmas over complete normed fields,
combining `PaperLib.Analysis.QCalculus.BaileyChain` with Heine's $q$-Gauss, 1-parameter
confluent $q$-Gauss, and Euler--Durfee summation theorems from
`PaperLib.Analysis.QCalculus.QGauss`.

## Main declarations

* Uniform bounds & Fubini: `QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero`,
  `QCalculus.norm_inv_qPochhammer_le`, `QCalculus.summable_range_triangular`,
  `QCalculus.tsum_range_triangular`, `QCalculus.summable_Iic_triangular`,
  `QCalculus.tsum_Iic_triangular`, `QCalculus.tsum_pi_prod`.
* Univariate Bailey lemmas: `QCalculus.tsum_bailey_lemma`, `QCalculus.tsum_bailey_lemma_one_param`,
  `QCalculus.tsum_weak_bailey_lemma`, and their `summable_*_lhs` / `summable_*_rhs` companions.
* $l$-fold Bailey lemmas: `QCalculus.tsum_multi_bailey_lemma`,
  `QCalculus.tsum_multi_bailey_lemma_one_param`, `QCalculus.tsum_weak_multi_bailey_lemma`, and
  their `summable_*_lhs` / `summable_*_rhs` companions.
* Doubled reductions, $l = 2$ specializations, & witnesses:
  `QCalculus.tsum_weak_doubled_multi_bailey`, `QCalculus.tsum_one_param_doubled_multi_bailey`,
  `QCalculus.tsum_two_bailey_lemma`, `QCalculus.tsum_two_bailey_lemma_one_param`,
  `QCalculus.tsum_weak_two_bailey_lemma`, `QCalculus.tsum_weak_bailey_unit_witness`,
  `QCalculus.tsum_weak_two_bailey_unit_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Uniform $q$-Pochhammer bounds and triangular Fubini summation -/

section BoundsAndFubini

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- If $\lVert q \rVert < 1$ and $(a; q)_\infty \ne 0$, then every finite prefix $(a; q)_n$ is
nonzero. -/
theorem qPochhammer_ne_zero_of_qPochhammerInf_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (n : ℕ) : qPochhammer a q n ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n ▸ ha)

private lemma qPochhammerInf_mul_pow_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (n : ℕ) : qPochhammerInf (a * q ^ n) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n ▸ ha)

/-- Uniform reciprocal norm bound for $(a; q)_n^{-1}$ when $\lVert q \rVert < 1$ and
$(a; q)_\infty \ne 0$ over a complete normed field `𝕜`. -/
theorem norm_inv_qPochhammer_le {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (n : ℕ) :
    ‖(qPochhammer a q n)⁻¹‖ ≤
      (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n
  have hinv : qPochhammerInf (a * q ^ n) q / qPochhammerInf a q = (qPochhammer a q n)⁻¹ := by
    rw [hfac]; field_simp [left_ne_zero_of_mul (hfac ▸ ha), right_ne_zero_of_mul (hfac ▸ ha)]
  rw [← hinv, norm_div]
  have haq : ‖a * q ^ n‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 : ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le (1 : 𝕜) (a * q ^ n)).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans haq) (by linarith)
  exact div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))) (norm_nonneg _)

private lemma summable_norm_pow_tri_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k * (k - 1) / 2) * ‖z‖ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_norm_euler_qPochhammerInf hq z).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖qPochhammer q q k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hq k)
  simp only [Nat.choose_two_right, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  have hle := mul_le_mul_of_nonneg_right (norm_qPochhammer_le_exp q hq k)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ (k * (k - 1) / 2) * ‖z‖ ^ k)
      (norm_nonneg (qPochhammer q q k)))
  rwa [mul_div_cancel₀ _ hne] at hle

private lemma summable_norm_pow_sq_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖z‖ ^ k * ‖q‖ ^ (k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_norm_pow_tri_mul_pow hq z)
  rw [mul_comm (‖z‖ ^ k)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_) (by positivity)
  exact (Nat.div_le_self _ 2).trans ((Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans_eq (sq k).symm)

end BoundsAndFubini

section TriangularAndPiFubini

private def finOneEquiv : ℕ ≃ (Fin 1 → ℕ) where
  toFun n _ := n; invFun v := v 0
  left_inv _ := rfl; right_inv v := funext fun i ↦ by rw [Fin.eq_zero i]

private lemma sum_Iic_finOne {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ r ∈ Finset.Iic (finOneEquiv n), f (r 0)) = ∑ r ∈ Finset.range (n + 1), f r :=
  Finset.sum_nbij (fun r ↦ r 0)
    (fun _ hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hr 0)))
    (fun _ _ _ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    (fun k hk ↦ ⟨finOneEquiv k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr fun i ↦ by
      rw [Fin.eq_zero i]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩) (fun _ _ ↦ rfl)

private lemma iic_triangular_ext {E : Type*} [NormedAddCommGroup E] {l : ℕ}
    {F : (Fin l → ℕ) → (Fin l → ℕ) → E}
    (hF : Summable fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ F (p.1 + p.2) p.1) :
    Summable (fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ if p.2 ≤ p.1 then F p.1 p.2 else 0) ∧
      (∀ n : Fin l → ℕ, (∑' r : Fin l → ℕ, if r ≤ n then F n r else 0) =
        ∑ r ∈ Finset.Iic n, F n r) ∧
      (∑' p : (Fin l → ℕ) × (Fin l → ℕ), if p.2 ≤ p.1 then F p.1 p.2 else 0) =
        ∑' p : (Fin l → ℕ) × (Fin l → ℕ), F (p.1 + p.2) p.1 := by
  have hinj : Function.Injective (fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ (p.1 + p.2, p.1)) := by
    rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (funext fun i ↦ Nat.add_left_cancel
      (by simpa only [Pi.add_apply, h.2] using congr_fun h.1 i))
  let g : (Fin l → ℕ) × (Fin l → ℕ) → E := fun p ↦ if p.2 ≤ p.1 then F p.1 p.2 else 0
  have hsupp : ∀ p, p ∉ Set.range (fun q : (Fin l → ℕ) × (Fin l → ℕ) ↦ (q.1 + q.2, q.1)) →
      g p = 0 := by
    rintro ⟨n, r⟩ hne
    by_cases hrn : r ≤ n
    · exact (hne ⟨(r, n - r), Prod.ext (funext fun i ↦ Nat.add_sub_of_le (hrn i)) rfl⟩).elim
    · exact ite_eq_right_iff.mpr fun h ↦ (hrn h).elim
  have hdiag : ∀ p : (Fin l → ℕ) × (Fin l → ℕ), g (p.1 + p.2, p.1) = F (p.1 + p.2) p.1 := fun p ↦
    ite_eq_left_iff.mpr fun h ↦ (h fun i ↦ Nat.le_add_right _ _).elim
  refine ⟨(hinj.summable_iff hsupp).mp (hF.congr fun p ↦ (hdiag p).symm), fun n ↦ ?_,
    (hinj.tsum_eq fun p hp ↦ by_contra fun h ↦ hp (hsupp p h)).symm.trans (tsum_congr hdiag)⟩
  rw [tsum_eq_sum (s := Finset.Iic n)]
  · exact Finset.sum_congr rfl fun _ hr ↦
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Iic.mp hr)).elim
  · exact fun _ hr ↦ ite_eq_right_iff.mpr fun h ↦ (hr (Finset.mem_Iic.mpr h)).elim

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Summability of multi-index triangular sums $\sum_{r \le n} F(n, r)$ on `Fin l → ℕ` from
shifted-diagonal summability of $(r, k) \mapsto F(r + k, r)$. -/
theorem summable_Iic_triangular {l : ℕ} {F : (Fin l → ℕ) → (Fin l → ℕ) → E}
    (hF : Summable fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ F (p.1 + p.2) p.1) :
    Summable fun n : Fin l → ℕ ↦ ∑ r ∈ Finset.Iic n, F n r := by
  obtain ⟨hg, hrow, _⟩ := iic_triangular_ext hF
  exact (hg.hasSum.prod_fiberwise fun n ↦ (hg.prod_factor n).hasSum).summable.congr hrow

/-- Multi-index triangular Fubini identity on `Fin l → ℕ`: under summability of
$(r, k) \mapsto F(r + k, r)$, $\sum_n \sum_{r \le n} F(n, r) = \sum_r \sum_k F(r + k, r)$. -/
theorem tsum_Iic_triangular {l : ℕ} {F : (Fin l → ℕ) → (Fin l → ℕ) → E}
    (hF : Summable fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦ F (p.1 + p.2) p.1) :
    (∑' n : Fin l → ℕ, ∑ r ∈ Finset.Iic n, F n r) =
      ∑' r : Fin l → ℕ, ∑' k : Fin l → ℕ, F (r + k) r := by
  obtain ⟨hg, hrow, hbij⟩ := iic_triangular_ext hF
  rw [tsum_congr fun n ↦ (hrow n).symm, ← hg.tsum_prod, hbij, hF.tsum_prod]

/-- Summability of triangular partial sums $\sum_{r = 0}^n F(n, r)$ from shifted-diagonal
summability of $(r, k) \mapsto F(r + k, r)$. -/
theorem summable_range_triangular {F : ℕ → ℕ → E}
    (hF : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1) :
    Summable fun n : ℕ ↦ ∑ r ∈ Finset.range (n + 1), F n r :=
  (finOneEquiv.summable_iff.mpr (summable_Iic_triangular (F := fun n r : Fin 1 → ℕ ↦ F (n 0) (r 0))
    ((finOneEquiv.prodCongr finOneEquiv).summable_iff.mp hF))).congr fun n ↦ sum_Iic_finOne n (F n)

/-- Triangular-index Fubini identity on $\mathbb{N}$: under summability of
$(r, k) \mapsto F(r + k, r)$,
$\sum_{n = 0}^\infty \sum_{r = 0}^n F(n, r) = \sum_{r = 0}^\infty \sum_{k = 0}^\infty F(r + k, r)$.
-/
theorem tsum_range_triangular {F : ℕ → ℕ → E}
    (hF : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1) :
    (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), F n r) = ∑' r : ℕ, ∑' k : ℕ, F (r + k) r := by
  have h1 := tsum_Iic_triangular (F := fun n r : Fin 1 → ℕ ↦ F (n 0) (r 0))
    ((finOneEquiv.prodCongr finOneEquiv).summable_iff.mp hF)
  rw [← finOneEquiv.tsum_eq, ← finOneEquiv.tsum_eq] at h1
  exact (tsum_congr fun n ↦ (sum_Iic_finOne n (F n)).symm).trans
    (h1.trans (tsum_congr fun r ↦ (finOneEquiv.tsum_eq fun k : Fin 1 → ℕ ↦ F (r + k 0) r).symm))

private def finSuccEquiv (l : ℕ) : ℕ × (Fin l → ℕ) ≃ (Fin (l + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2; invFun v := (v 0, Fin.tail v)
  left_inv _ := Prod.ext rfl (by ext _; rfl); right_inv v := Fin.cons_self_tail v

private lemma summable_pi_prod_nonneg {l : ℕ} {f : Fin l → ℕ → ℝ}
    (hnn : ∀ i k, 0 ≤ f i k) (hf : ∀ i, Summable (f i)) :
    Summable fun k : Fin l → ℕ ↦ ∏ i : Fin l, f i (k i) := by
  induction l with
  | zero => exact (hasSum_fintype _).summable
  | succ l ih =>
    refine (finSuccEquiv l).summable_iff.mp (((hf 0).mul_of_nonneg
      (ih (fun j k ↦ hnn j.succ k) (fun j ↦ hf j.succ)) (hnn 0)
      (fun v ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (v j))).congr fun _ ↦ ?_)
    dsimp only [Function.comp_apply, finSuccEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]; simp

/-- Fubini factorization of a multi-index series whose summand is a product over coordinates
`i : Fin l`, under coordinatewise absolute summability over a complete normed field `𝕜`. -/
theorem tsum_pi_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {l : ℕ}
    {f : Fin l → ℕ → 𝕜} (hf : ∀ i : Fin l, Summable fun m : ℕ ↦ ‖f i m‖) :
    (∑' k : Fin l → ℕ, ∏ i : Fin l, f i (k i)) = ∏ i : Fin l, ∑' m : ℕ, f i m := by
  induction l with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp
  | succ l ih =>
    have htail : Summable fun v : Fin l → ℕ ↦ ‖∏ j : Fin l, f j.succ (v j)‖ :=
      (summable_pi_prod_nonneg (fun j m ↦ norm_nonneg (f j.succ m))
        (fun j ↦ hf j.succ)).congr fun v ↦ (norm_prod _ _).symm
    calc (∑' k : Fin (l + 1) → ℕ, ∏ i : Fin (l + 1), f i (k i))
        = ∑' p : ℕ × (Fin l → ℕ), f 0 p.1 * ∏ j : Fin l, f j.succ (p.2 j) :=
          ((finSuccEquiv l).tsum_eq _).symm.trans
            (tsum_congr fun _ ↦ by rw [Fin.prod_univ_succ]; rfl)
      _ = (∑' m : ℕ, f 0 m) * ∑' v : Fin l → ℕ, ∏ j : Fin l, f j.succ (v j) :=
          (tsum_mul_tsum_of_summable_norm (hf 0) htail).symm
      _ = ∏ i : Fin (l + 1), ∑' m : ℕ, f i m := by
          rw [ih (fun j ↦ hf j.succ), Fin.prod_univ_succ (f := fun i ↦ ∑' m : ℕ, f i m)]

end TriangularAndPiFubini

/-! ### Private kernel bounds, evaluations, and unified multi-fold engine -/

section PrivateEngines

private lemma tri_add_eq (r k : ℕ) :
    (r + k) * (r + k - 1) / 2 = r * (r - 1) / 2 + r * k + k * (k - 1) / 2 := by
  simp only [← Nat.choose_two_right]; induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (r + k) 1, Nat.choose_one_right,
      Nat.choose_succ_succ' k 1, Nat.choose_one_right, ih]; ring

private lemma tri_double_add_sq (r : ℕ) :
    r * (r - 1) / 2 + r * (r - 1) / 2 + r ^ 2 = 2 * r ^ 2 - r := by
  rw [← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  cases r with | zero => simp | succ r =>
    simp only [Nat.add_sub_cancel]; zify [show r + 1 ≤ 2 * (r + 1) ^ 2 by nlinarith]; ring

variable {𝕜 : Type*} [NormedField 𝕜]

private abbrev baileyW2 (a ρ₁ ρ₂ q : 𝕜) (n : ℕ) : 𝕜 :=
  qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n

private abbrev baileyV2 (a ρ₁ ρ₂ q : 𝕜) (n : ℕ) : 𝕜 :=
  baileyW2 a ρ₁ ρ₂ q n / (qPochhammer (a * q / ρ₁) q n * qPochhammer (a * q / ρ₂) q n)

private abbrev baileyW1 (a ρ₁ q : 𝕜) (n : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n * (a * q / ρ₁) ^ n

private abbrev baileyV1 (a ρ₁ q : 𝕜) (n : ℕ) : 𝕜 :=
  baileyW1 a ρ₁ q n / qPochhammer (a * q / ρ₁) q n

private noncomputable abbrev invPochBound (a q : 𝕜) : ℝ :=
  (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖

private lemma invPochBound_nonneg (a q : 𝕜) : 0 ≤ invPochBound a q := by positivity

private lemma two_param_weight_bound (a ρ₁ ρ₂ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (r k : ℕ) :
    ‖baileyW2 a ρ₁ ρ₂ q (r + k)‖ ≤
      ((Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖))) *
        ‖a * q / (ρ₁ * ρ₂)‖ ^ r) * ‖a * q / (ρ₁ * ρ₂)‖ ^ k := by
  rw [baileyW2, pow_add, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 := norm_qPochhammer_le_exp ρ₁ hq (r + k); have h2 := norm_qPochhammer_le_exp ρ₂ hq (r + k)
  calc _ ≤ Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) *
          (‖a * q / (ρ₁ * ρ₂)‖ ^ r * ‖a * q / (ρ₁ * ρ₂)‖ ^ k) := by gcongr
    _ = _ := by ring

private lemma one_param_weight_bound (a ρ₁ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (r k : ℕ) :
    ‖baileyW1 a ρ₁ q (r + k)‖ ≤
      (Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * (‖q‖ ^ (r * (r - 1) / 2) * ‖a * q / ρ₁‖ ^ r)) *
        (‖q‖ ^ (k * (k - 1) / 2) * ‖a * q / ρ₁‖ ^ k) := by
  rw [baileyW1, tri_add_eq, pow_add q, pow_add q, pow_add (a * q / ρ₁), norm_mul, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow]
  have h1 := norm_qPochhammer_le_exp ρ₁ hq (r + k)
  have hrk : ‖q‖ ^ (r * k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc _ ≤ ‖q‖ ^ (r * (r - 1) / 2) * 1 * ‖q‖ ^ (k * (k - 1) / 2) * Real.exp (‖ρ₁‖ / (1 - ‖q‖)) *
          (‖a * q / ρ₁‖ ^ r * ‖a * q / ρ₁‖ ^ k) := by gcongr
    _ = _ := by ring

private lemma weak_weight_bound (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (r k : ℕ) :
    ‖a ^ (r + k) * q ^ ((r + k) ^ 2)‖ ≤
      ((1 : ℝ) * (‖a‖ ^ r * ‖q‖ ^ (r ^ 2))) * (‖a‖ ^ k * ‖q‖ ^ (k ^ 2)) := by
  rw [show (r + k) ^ 2 = r ^ 2 + 2 * r * k + k ^ 2 by ring, pow_add a, pow_add q, pow_add q,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow]
  have hrk : ‖q‖ ^ (2 * r * k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc _ ≤ ‖a‖ ^ r * ‖a‖ ^ k * (‖q‖ ^ (r ^ 2) * 1 * ‖q‖ ^ (k ^ 2)) := by gcongr
    _ = _ := by ring

variable [CompleteSpace 𝕜]

private lemma bailey_denom_bound {a q : 𝕜} (hq : ‖q‖ < 1) (haq : qPochhammerInf (a * q) q ≠ 0)
    {K M N : ℝ} {x : 𝕜} (r k : ℕ) (hx : ‖x‖ ≤ (K * M) * N) :
    ‖x / (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)‖ ≤
      ((invPochBound (a * q) q * invPochBound q q * K) * M) * N := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have ha0 := invPochBound_nonneg (a * q) q; have hq0 := invPochBound_nonneg q q
  have h1 := norm_inv_qPochhammer_le hq haq (2 * r + k)
  have h2 := norm_inv_qPochhammer_le hq hqinf k
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, mul_comm ‖x‖]
  calc _ ≤ invPochBound (a * q) q * invPochBound q q * ((K * M) * N) := by gcongr
    _ = _ := by ring

private lemma two_param_rhs_bound (a ρ₁ ρ₂ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0) (h2 : qPochhammerInf (a * q / ρ₂) q ≠ 0) (n : ℕ) :
    ‖baileyV2 a ρ₁ ρ₂ q n‖ ≤
      (Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) *
        invPochBound (a * q / ρ₁) q * invPochBound (a * q / ρ₂) q) * ‖a * q / (ρ₁ * ρ₂)‖ ^ n := by
  have hd1 := invPochBound_nonneg (a * q / ρ₁) q
  rw [baileyV2, baileyW2, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have hb1 := norm_qPochhammer_le_exp ρ₁ hq n; have hb2 := norm_qPochhammer_le_exp ρ₂ hq n
  have hi1 := norm_inv_qPochhammer_le hq h1 n; have hi2 := norm_inv_qPochhammer_le hq h2 n
  calc _ = ‖qPochhammer ρ₁ q n‖ * ‖qPochhammer ρ₂ q n‖ * ‖(qPochhammer (a * q / ρ₁) q n)⁻¹‖ *
          ‖(qPochhammer (a * q / ρ₂) q n)⁻¹‖ * ‖a * q / (ρ₁ * ρ₂)‖ ^ n := by ring
    _ ≤ _ := by gcongr

private lemma one_param_rhs_bound (a ρ₁ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0) (n : ℕ) :
    ‖baileyV1 a ρ₁ q n‖ ≤
      (Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * invPochBound (a * q / ρ₁) q) *
        (‖q‖ ^ (n * (n - 1) / 2) * ‖a * q / ρ₁‖ ^ n) := by
  rw [baileyV1, baileyW1, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
  have hb1 := norm_qPochhammer_le_exp ρ₁ hq n; have hi1 := norm_inv_qPochhammer_le hq h1 n
  calc _ = ‖qPochhammer ρ₁ q n‖ * ‖(qPochhammer (a * q / ρ₁) q n)⁻¹‖ *
          (‖q‖ ^ (n * (n - 1) / 2) * ‖a * q / ρ₁‖ ^ n) := by ring
    _ ≤ _ := by gcongr

private lemma two_param_kernel_tsum {a ρ₁ ρ₂ q : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖a * q / (ρ₁ * ρ₂)‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (haq : qPochhammerInf (a * q) q ≠ 0)
    (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0) (h2 : qPochhammerInf (a * q / ρ₂) q ≠ 0) (r : ℕ) :
    (∑' k : ℕ, baileyW2 a ρ₁ ρ₂ q (r + k) /
        (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
      (qPochhammerInf (a * q / ρ₁) q * qPochhammerInf (a * q / ρ₂) q /
        (qPochhammerInf (a * q) q * qPochhammerInf (a * q / (ρ₁ * ρ₂)) q)) *
        baileyV2 a ρ₁ ρ₂ q r := by
  set x := a * q / (ρ₁ * ρ₂)
  have hprod_x : ρ₁ * q ^ r * (ρ₂ * q ^ r) * x = a * q * q ^ (2 * r) := by
    dsimp only [x]; rw [two_mul, pow_add]; field_simp [hρ₁, hρ₂]
  rw [tsum_congr fun k ↦ show baileyW2 a ρ₁ ρ₂ q (r + k) /
      (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k) =
      (baileyW2 a ρ₁ ρ₂ q r / qPochhammer (a * q) q (2 * r)) *
      (qPochhammer (ρ₁ * q ^ r) q k * qPochhammer (ρ₂ * q ^ r) q k /
        (qPochhammer q q k * qPochhammer (ρ₁ * q ^ r * (ρ₂ * q ^ r) * x) q k) * x ^ k) from by
      rw [baileyW2, baileyW2, TauCeti.qPochhammer_add ρ₁ q r k, TauCeti.qPochhammer_add ρ₂ q r k,
        TauCeti.qPochhammer_add (a * q) q (2 * r) k, hprod_x, pow_add]; ring,
    tsum_mul_left, tsum_qGauss (ρ₁ * q ^ r) (ρ₂ * q ^ r) hq hx
      (hprod_x.symm ▸ qPochhammerInf_mul_pow_ne_zero hq haq (2 * r)),
    show ρ₁ * q ^ r * x = a * q / ρ₂ * q ^ r by dsimp only [x]; field_simp [hρ₁, hρ₂],
    show ρ₂ * q ^ r * x = a * q / ρ₁ * q ^ r by dsimp only [x]; field_simp [hρ₁, hρ₂],
    hprod_x, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q) (2 * r),
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / ρ₁) r,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / ρ₂) r, baileyV2]
  field_simp [qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq (2 * r),
    qPochhammerInf_mul_pow_ne_zero hq haq (2 * r),
    qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq h1 r,
    qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq h2 r,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hx]

private lemma one_param_kernel_tsum {a ρ₁ q : 𝕜} (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0)
    (haq : qPochhammerInf (a * q) q ≠ 0) (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0) (r : ℕ) :
    (∑' k : ℕ, baileyW1 a ρ₁ q (r + k) /
        (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
      (qPochhammerInf (a * q / ρ₁) q / qPochhammerInf (a * q) q) * baileyV1 a ρ₁ q r := by
  set y := a * q / ρ₁
  have hprod_y : ρ₁ * q ^ r * (y * q ^ r) = a * q * q ^ (2 * r) := by
    dsimp only [y]; rw [two_mul, pow_add]; field_simp [hρ₁]
  rw [tsum_congr fun k ↦ show baileyW1 a ρ₁ q (r + k) /
      (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k) =
      (baileyW1 a ρ₁ q r / qPochhammer (a * q) q (2 * r)) *
      ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * qPochhammer (ρ₁ * q ^ r) q k /
        (qPochhammer q q k * qPochhammer (ρ₁ * q ^ r * (y * q ^ r)) q k) * (y * q ^ r) ^ k) from by
      rw [baileyW1, baileyW1, tri_add_eq, Nat.choose_two_right, pow_add (-1 : 𝕜), pow_add q,
        pow_add q, pow_add y, mul_pow, ← pow_mul, TauCeti.qPochhammer_add ρ₁ q r k,
        TauCeti.qPochhammer_add (a * q) q (2 * r) k, hprod_y]; ring,
    tsum_mul_left, tsum_confluent_qGauss (ρ₁ * q ^ r) (y * q ^ r) hq
      (hprod_y.symm ▸ qPochhammerInf_mul_pow_ne_zero hq haq (2 * r)), hprod_y,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q) (2 * r),
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq y r, baileyV1]
  dsimp only [y] at h1 ⊢
  field_simp [qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq (2 * r),
    qPochhammerInf_mul_pow_ne_zero hq haq (2 * r),
    qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq h1 r]

private lemma weak_kernel_tsum {a q : 𝕜} (hq : ‖q‖ < 1)
    (haq : qPochhammerInf (a * q) q ≠ 0) (r : ℕ) :
    (∑' k : ℕ, a ^ (r + k) * q ^ ((r + k) ^ 2) /
        (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
      (qPochhammerInf (a * q) q)⁻¹ * (a ^ r * q ^ (r ^ 2)) := by
  rw [tsum_congr fun k ↦ show a ^ (r + k) * q ^ ((r + k) ^ 2) /
      (qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k) =
      (a ^ r * q ^ (r ^ 2) / qPochhammer (a * q) q (2 * r)) *
      (q ^ (k * (k - 1)) * (a * q * q ^ (2 * r)) ^ k /
        (qPochhammer q q k * qPochhammer (a * q * q ^ (2 * r)) q k)) from by
      have hexp : (r + k) ^ 2 = r ^ 2 + k * (k - 1) + (2 * r + 1) * k := by
        cases k with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      rw [hexp, pow_add a, pow_add q, pow_add q, mul_pow, mul_pow, ← pow_mul,
        show (2 * r + 1) * k = k + 2 * r * k by ring, pow_add q k,
        TauCeti.qPochhammer_add (a * q) q (2 * r) k]; ring,
    tsum_mul_left, tsum_durfee hq (qPochhammerInf_mul_pow_ne_zero hq haq (2 * r)),
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q) (2 * r)]; ring

omit [CompleteSpace 𝕜] in
private lemma multi_bailey_term_eq {l : ℕ} (a : Fin l → 𝕜) (q : 𝕜) (w : Fin l → ℕ → 𝕜)
    (c : 𝕜) (r k : Fin l → ℕ) :
    (∏ i : Fin l, w i ((r + k) i)) *
      (c / ∏ i : Fin l, (qPochhammer (a i * q) q ((r + k) i + r i) *
        qPochhammer q q ((r + k) i - r i))) =
      c * ∏ i : Fin l, (w i (r i + k i) /
        (qPochhammer (a i * q) q (2 * r i + k i) * qPochhammer q q (k i))) := by
  rw [mul_div_assoc', mul_comm _ c, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Nat.add_sub_cancel_left, show r i + k i + r i = 2 * r i + k i by omega]

private lemma multi_bailey_F_summable {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜} (hq : ‖q‖ < 1) (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (w : Fin l → ℕ → 𝕜) (K : Fin l → ℝ) (M : Fin l → ℕ → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hM : ∀ i r, 0 ≤ M i r)
    (hbound : ∀ i r k, ‖w i (r + k)‖ ≤ (K i * M i r) * M i k) (hM_sum : ∀ i, Summable (M i))
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, M i (r i)) :
    Summable fun p : (Fin l → ℕ) × (Fin l → ℕ) ↦
      (∏ i : Fin l, w i ((p.1 + p.2) i)) *
        (α p.1 / ∏ i : Fin l, (qPochhammer (a i * q) q ((p.1 + p.2) i + p.1 i) *
          qPochhammer q q ((p.1 + p.2) i - p.1 i))) := by
  let B : Fin l → ℝ := fun i ↦ invPochBound (a i * q) q * invPochBound q q * K i
  have hB : ∀ i, 0 ≤ B i := fun i ↦
    mul_nonneg (mul_nonneg (invPochBound_nonneg _ _) (invPochBound_nonneg _ _)) (hK i)
  have hαB : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, (B i * M i (r i)) :=
    (hα.mul_left (∏ i : Fin l, B i)).congr fun _ ↦ by
      rw [Finset.prod_mul_distrib (f := B), mul_left_comm]
  refine Summable.of_norm_bounded (hαB.mul_of_nonneg (summable_pi_prod_nonneg hM hM_sum)
    (fun r ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hB i) (hM i _)))
    (fun k ↦ Finset.prod_nonneg fun i _ ↦ hM i (k i))) fun ⟨r, k⟩ ↦ ?_
  rw [multi_bailey_term_eq, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  gcongr with i _; exact bailey_denom_bound hq (haq i) (r i) (k i) (hbound i (r i) (k i))

private lemma summable_multi_bailey_engine {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0) (w : Fin l → ℕ → 𝕜) (K : Fin l → ℝ)
    (M : Fin l → ℕ → ℝ) (hK : ∀ i, 0 ≤ K i) (hM : ∀ i r, 0 ≤ M i r)
    (hbound : ∀ i r k, ‖w i (r + k)‖ ≤ (K i * M i r) * M i k) (hM_sum : ∀ i, Summable (M i))
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, M i (r i)) :
    Summable fun n : Fin l → ℕ ↦ (∏ i : Fin l, w i (n i)) * β n :=
  (summable_Iic_triangular
    (F := fun n r ↦ (∏ i : Fin l, w i (n i)) *
      (α r / ∏ i : Fin l, (qPochhammer (a i * q) q (n i + r i) * qPochhammer q q (n i - r i))))
    (multi_bailey_F_summable hq haq w K M hK hM hbound hM_sum hα)).congr fun n ↦ by
      rw [hpair n, Finset.mul_sum]

private lemma summable_multi_bailey_rhs_engine {l : ℕ} {α : (Fin l → ℕ) → 𝕜}
    (v : Fin l → ℕ → 𝕜) (D : Fin l → ℝ) (M : Fin l → ℕ → ℝ)
    (hbound : ∀ i n, ‖v i n‖ ≤ D i * M i n)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, M i (r i)) :
    Summable fun n : Fin l → ℕ ↦ (∏ i : Fin l, v i (n i)) * α n :=
  Summable.of_norm_bounded (hα.mul_left (∏ i : Fin l, D i)) fun n ↦ by
    rw [norm_mul, norm_prod, mul_comm _ ‖α n‖, mul_left_comm, ← Finset.prod_mul_distrib]
    gcongr with i _; exact hbound i (n i)

private lemma tsum_multi_bailey_engine {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0) (w v : Fin l → ℕ → 𝕜) (c : Fin l → 𝕜)
    (K : Fin l → ℝ) (M : Fin l → ℕ → ℝ) (hK : ∀ i, 0 ≤ K i) (hM : ∀ i r, 0 ≤ M i r)
    (hbound : ∀ i r k, ‖w i (r + k)‖ ≤ (K i * M i r) * M i k)
    (hinner : ∀ i r, (∑' k : ℕ, w i (r + k) /
        (qPochhammer (a i * q) q (2 * r + k) * qPochhammer q q k)) = c i * v i r)
    (hM_sum : ∀ i, Summable (M i))
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, M i (r i)) :
    (∑' n : Fin l → ℕ, (∏ i : Fin l, w i (n i)) * β n) =
      (∏ i : Fin l, c i) * ∑' r : Fin l → ℕ, (∏ i : Fin l, v i (r i)) * α r := by
  let F : (Fin l → ℕ) → (Fin l → ℕ) → 𝕜 := fun n r ↦ (∏ i : Fin l, w i (n i)) *
    (α r / ∏ i : Fin l, (qPochhammer (a i * q) q (n i + r i) * qPochhammer q q (n i - r i)))
  have hF := multi_bailey_F_summable hq haq w K M hK hM hbound hM_sum hα
  calc (∑' n : Fin l → ℕ, (∏ i : Fin l, w i (n i)) * β n)
      = ∑' n : Fin l → ℕ, ∑ r ∈ Finset.Iic n, F n r :=
        tsum_congr fun n ↦ by rw [hpair n, Finset.mul_sum]
    _ = ∑' r : Fin l → ℕ, ∑' k : Fin l → ℕ, F (r + k) r := tsum_Iic_triangular (F := F) hF
    _ = ∑' r : Fin l → ℕ, α r * ∑' k : Fin l → ℕ, ∏ i : Fin l,
          (w i (r i + k i) / (qPochhammer (a i * q) q (2 * r i + k i) * qPochhammer q q (k i))) :=
        tsum_congr fun r ↦ by
          rw [← tsum_mul_left]; exact tsum_congr fun k ↦ multi_bailey_term_eq a q w (α r) r k
    _ = ∑' r : Fin l → ℕ, α r * ∏ i : Fin l, (c i * v i (r i)) :=
        tsum_congr fun r ↦ by
          rw [tsum_pi_prod (fun i ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun k ↦ bailey_denom_bound hq (haq i) (r i) k (hbound i (r i) k))
            ((hM_sum i).mul_left _))]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ hinner i (r i)
    _ = (∏ i : Fin l, c i) * ∑' r : Fin l → ℕ, (∏ i : Fin l, v i (r i)) * α r :=
        (tsum_congr fun r ↦ by rw [Finset.prod_mul_distrib]; ring).trans tsum_mul_left

end PrivateEngines

/-! ### General $l$-fold analytic Bailey lemmas -/

section MultiAnalyticBailey

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the left-hand side of the $l$-fold 2-parameter analytic Bailey lemma. -/
theorem summable_multi_bailey_lemma_lhs {l : ℕ} {a ρ₁ ρ₂ : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (hx : ∀ i : Fin l, ‖a i * q / (ρ₁ i * ρ₂ i)‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r i) :
    Summable fun n : Fin l → ℕ ↦
      (∏ i : Fin l, qPochhammer (ρ₁ i) q (n i) * qPochhammer (ρ₂ i) q (n i) *
        (a i * q / (ρ₁ i * ρ₂ i)) ^ n i) * β n :=
  summable_multi_bailey_engine hpair hq haq (fun i ↦ baileyW2 (a i) (ρ₁ i) (ρ₂ i) q)
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂ i‖ / (1 - ‖q‖)))
    (fun i r ↦ ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun i ↦ two_param_weight_bound (a i) (ρ₁ i) (ρ₂ i) hq)
    (fun i ↦ summable_geometric_of_lt_one (norm_nonneg _) (hx i)) hα

/-- Summability of the right-hand side of the $l$-fold 2-parameter analytic Bailey lemma. -/
theorem summable_multi_bailey_lemma_rhs {l : ℕ} {a ρ₁ ρ₂ : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜} (hq : ‖q‖ < 1)
    (h1 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q ≠ 0)
    (h2 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₂ i) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r i) :
    Summable fun n : Fin l → ℕ ↦
      (∏ i : Fin l, qPochhammer (ρ₁ i) q (n i) * qPochhammer (ρ₂ i) q (n i) *
        (a i * q / (ρ₁ i * ρ₂ i)) ^ n i /
          (qPochhammer (a i * q / ρ₁ i) q (n i) * qPochhammer (a i * q / ρ₂ i) q (n i))) * α n :=
  summable_multi_bailey_rhs_engine (fun i ↦ baileyV2 (a i) (ρ₁ i) (ρ₂ i) q)
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂ i‖ / (1 - ‖q‖)) *
      invPochBound (a i * q / ρ₁ i) q * invPochBound (a i * q / ρ₂ i) q)
    (fun i r ↦ ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r)
    (fun i ↦ two_param_rhs_bound (a i) (ρ₁ i) (ρ₂ i) hq (h1 i) (h2 i)) hα

/-- General $l$-fold 2-parameter analytic Bailey lemma over any complete normed field `𝕜`. -/
theorem tsum_multi_bailey_lemma {l : ℕ} {a ρ₁ ρ₂ : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (hx : ∀ i : Fin l, ‖a i * q / (ρ₁ i * ρ₂ i)‖ < 1)
    (hρ₁ : ∀ i : Fin l, ρ₁ i ≠ 0) (hρ₂ : ∀ i : Fin l, ρ₂ i ≠ 0)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (h1 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q ≠ 0)
    (h2 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₂ i) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r i) :
    (∑' n : Fin l → ℕ, (∏ i : Fin l, qPochhammer (ρ₁ i) q (n i) * qPochhammer (ρ₂ i) q (n i) *
        (a i * q / (ρ₁ i * ρ₂ i)) ^ n i) * β n) =
      (∏ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q * qPochhammerInf (a i * q / ρ₂ i) q /
        (qPochhammerInf (a i * q) q * qPochhammerInf (a i * q / (ρ₁ i * ρ₂ i)) q)) *
        ∑' n : Fin l → ℕ, (∏ i : Fin l, qPochhammer (ρ₁ i) q (n i) * qPochhammer (ρ₂ i) q (n i) *
          (a i * q / (ρ₁ i * ρ₂ i)) ^ n i /
            (qPochhammer (a i * q / ρ₁ i) q (n i) * qPochhammer (a i * q / ρ₂ i) q (n i))) *
          α n :=
  tsum_multi_bailey_engine hpair hq haq
    (fun i ↦ baileyW2 (a i) (ρ₁ i) (ρ₂ i) q) (fun i ↦ baileyV2 (a i) (ρ₁ i) (ρ₂ i) q)
    (fun i ↦ qPochhammerInf (a i * q / ρ₁ i) q * qPochhammerInf (a i * q / ρ₂ i) q /
      (qPochhammerInf (a i * q) q * qPochhammerInf (a i * q / (ρ₁ i * ρ₂ i)) q))
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂ i‖ / (1 - ‖q‖)))
    (fun i r ↦ ‖a i * q / (ρ₁ i * ρ₂ i)‖ ^ r) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun i ↦ two_param_weight_bound (a i) (ρ₁ i) (ρ₂ i) hq)
    (fun i r ↦ two_param_kernel_tsum hq (hx i) (hρ₁ i) (hρ₂ i) (haq i) (h1 i) (h2 i) r)
    (fun i ↦ summable_geometric_of_lt_one (norm_nonneg _) (hx i)) hα

/-- Summability of the LHS of the $l$-fold 1-parameter confluent analytic Bailey lemma. -/
theorem summable_multi_bailey_lemma_one_param_lhs {l : ℕ} {a ρ₁ : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦
      ‖α r‖ * ∏ i : Fin l, ‖q‖ ^ (r i * (r i - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r i) :
    Summable fun n : Fin l → ℕ ↦
      (∏ i : Fin l, (-1 : 𝕜) ^ n i * q ^ (n i * (n i - 1) / 2) *
        qPochhammer (ρ₁ i) q (n i) * (a i * q / ρ₁ i) ^ n i) * β n :=
  summable_multi_bailey_engine hpair hq haq (fun i ↦ baileyW1 (a i) (ρ₁ i) q)
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)))
    (fun i r ↦ ‖q‖ ^ (r * (r - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r)
    (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun i ↦ one_param_weight_bound (a i) (ρ₁ i) hq)
    (fun i ↦ summable_norm_pow_tri_mul_pow hq (a i * q / ρ₁ i)) hα

/-- Summability of the RHS of the $l$-fold 1-parameter confluent analytic Bailey lemma. -/
theorem summable_multi_bailey_lemma_one_param_rhs {l : ℕ} {a ρ₁ : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜} (hq : ‖q‖ < 1)
    (h1 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦
      ‖α r‖ * ∏ i : Fin l, ‖q‖ ^ (r i * (r i - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r i) :
    Summable fun n : Fin l → ℕ ↦
      (∏ i : Fin l, (-1 : 𝕜) ^ n i * q ^ (n i * (n i - 1) / 2) *
        qPochhammer (ρ₁ i) q (n i) * (a i * q / ρ₁ i) ^ n i /
          qPochhammer (a i * q / ρ₁ i) q (n i)) * α n :=
  summable_multi_bailey_rhs_engine (fun i ↦ baileyV1 (a i) (ρ₁ i) q)
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)) * invPochBound (a i * q / ρ₁ i) q)
    (fun i r ↦ ‖q‖ ^ (r * (r - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r)
    (fun i ↦ one_param_rhs_bound (a i) (ρ₁ i) hq (h1 i)) hα

/-- General $l$-fold 1-parameter confluent analytic Bailey lemma over a complete normed field. -/
theorem tsum_multi_bailey_lemma_one_param {l : ℕ} {a ρ₁ : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (hρ₁ : ∀ i : Fin l, ρ₁ i ≠ 0)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (h1 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦
      ‖α r‖ * ∏ i : Fin l, ‖q‖ ^ (r i * (r i - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r i) :
    (∑' n : Fin l → ℕ, (∏ i : Fin l, (-1 : 𝕜) ^ n i * q ^ (n i * (n i - 1) / 2) *
        qPochhammer (ρ₁ i) q (n i) * (a i * q / ρ₁ i) ^ n i) * β n) =
      (∏ i : Fin l, qPochhammerInf (a i * q / ρ₁ i) q / qPochhammerInf (a i * q) q) *
        ∑' n : Fin l → ℕ, (∏ i : Fin l, (-1 : 𝕜) ^ n i * q ^ (n i * (n i - 1) / 2) *
          qPochhammer (ρ₁ i) q (n i) * (a i * q / ρ₁ i) ^ n i /
            qPochhammer (a i * q / ρ₁ i) q (n i)) * α n :=
  tsum_multi_bailey_engine hpair hq haq
    (fun i ↦ baileyW1 (a i) (ρ₁ i) q) (fun i ↦ baileyV1 (a i) (ρ₁ i) q)
    (fun i ↦ qPochhammerInf (a i * q / ρ₁ i) q / qPochhammerInf (a i * q) q)
    (fun i ↦ Real.exp (‖ρ₁ i‖ / (1 - ‖q‖)))
    (fun i r ↦ ‖q‖ ^ (r * (r - 1) / 2) * ‖a i * q / ρ₁ i‖ ^ r)
    (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun i ↦ one_param_weight_bound (a i) (ρ₁ i) hq)
    (fun i r ↦ one_param_kernel_tsum hq (hρ₁ i) (haq i) (h1 i) r)
    (fun i ↦ summable_norm_pow_tri_mul_pow hq (a i * q / ρ₁ i)) hα

/-- Summability of the left-hand side of the $l$-fold weak analytic Bailey lemma. -/
theorem summable_weak_multi_bailey_lemma_lhs {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i‖ ^ r i * ‖q‖ ^ (r i ^ 2)) :
    Summable fun n : Fin l → ℕ ↦ (∏ i : Fin l, a i ^ n i * q ^ (n i ^ 2)) * β n :=
  summable_multi_bailey_engine hpair hq haq (fun i n ↦ a i ^ n * q ^ (n ^ 2)) (fun _ ↦ 1)
    (fun i r ↦ ‖a i‖ ^ r * ‖q‖ ^ (r ^ 2)) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun i ↦ weak_weight_bound (a i) hq) (fun i ↦ summable_norm_pow_sq_mul_pow hq (a i)) hα

/-- Summability of the right-hand side of the $l$-fold weak analytic Bailey lemma. -/
theorem summable_weak_multi_bailey_lemma_rhs {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜}
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i‖ ^ r i * ‖q‖ ^ (r i ^ 2)) :
    Summable fun n : Fin l → ℕ ↦ (∏ i : Fin l, a i ^ n i * q ^ (n i ^ 2)) * α n :=
  Summable.of_norm_bounded hα fun n ↦ by
    rw [norm_mul, norm_prod, mul_comm]
    exact le_of_eq (congrArg (‖α n‖ * ·) (Finset.prod_congr rfl fun _ _ ↦ by
      rw [norm_mul, norm_pow, norm_pow]))

/-- General $l$-fold weak analytic Bailey lemma over any complete normed field `𝕜`. -/
theorem tsum_weak_multi_bailey_lemma {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, ‖a i‖ ^ r i * ‖q‖ ^ (r i ^ 2)) :
    (∑' n : Fin l → ℕ, (∏ i : Fin l, a i ^ n i * q ^ (n i ^ 2)) * β n) =
      (∏ i : Fin l, qPochhammerInf (a i * q) q)⁻¹ *
        ∑' n : Fin l → ℕ, (∏ i : Fin l, a i ^ n i * q ^ (n i ^ 2)) * α n := by
  have h := tsum_multi_bailey_engine hpair hq haq
    (fun i n ↦ a i ^ n * q ^ (n ^ 2)) (fun i n ↦ a i ^ n * q ^ (n ^ 2))
    (fun i ↦ (qPochhammerInf (a i * q) q)⁻¹) (fun _ ↦ 1) (fun i r ↦ ‖a i‖ ^ r * ‖q‖ ^ (r ^ 2))
    (fun _ ↦ by positivity) (fun _ _ ↦ by positivity) (fun i ↦ weak_weight_bound (a i) hq)
    (fun i r ↦ weak_kernel_tsum hq (haq i) r) (fun i ↦ summable_norm_pow_sq_mul_pow hq (a i)) hα
  rwa [Finset.prod_inv_distrib] at h

end MultiAnalyticBailey

/-! ### Univariate analytic Bailey lemmas -/

section UnivariateAnalyticBailey

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the left-hand side of the 2-parameter analytic Bailey lemma. -/
theorem summable_bailey_lemma_lhs {a q ρ₁ ρ₂ : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (hx : ‖a * q / (ρ₁ * ρ₂)‖ < 1)
    (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a * q / (ρ₁ * ρ₂)‖ ^ r) :
    Summable fun n : ℕ ↦
      qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n * β n :=
  (finOneEquiv.summable_iff.mpr (summable_multi_bailey_lemma_lhs (ρ₁ := fun _ ↦ ρ₁)
    (ρ₂ := fun _ ↦ ρ₂) ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq
    (fun _ ↦ hx) (fun _ ↦ haq)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv])))).congr
    fun _ ↦ by simp [finOneEquiv]

/-- Summability of the right-hand side of the 2-parameter analytic Bailey lemma. -/
theorem summable_bailey_lemma_rhs {a q ρ₁ ρ₂ : 𝕜} {α : ℕ → 𝕜}
    (hq : ‖q‖ < 1) (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0)
    (h2 : qPochhammerInf (a * q / ρ₂) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a * q / (ρ₁ * ρ₂)‖ ^ r) :
    Summable fun n : ℕ ↦
      qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n * α n /
        (qPochhammer (a * q / ρ₁) q n * qPochhammer (a * q / ρ₂) q n) :=
  (finOneEquiv.summable_iff.mpr (summable_multi_bailey_lemma_rhs (a := fun _ : Fin 1 ↦ a)
    (ρ₁ := fun _ ↦ ρ₁) (ρ₂ := fun _ ↦ ρ₂) (α := fun r ↦ α (r 0)) hq (fun _ ↦ h1) (fun _ ↦ h2)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv])))).congr
    fun _ ↦ by simp [finOneEquiv]; ring

/-- The 2-parameter analytic Bailey lemma over any complete normed field `𝕜`. -/
theorem tsum_bailey_lemma {a q ρ₁ ρ₂ : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (hx : ‖a * q / (ρ₁ * ρ₂)‖ < 1)
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (haq : qPochhammerInf (a * q) q ≠ 0)
    (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0) (h2 : qPochhammerInf (a * q / ρ₂) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a * q / (ρ₁ * ρ₂)‖ ^ r) :
    (∑' n : ℕ, qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n * β n) =
      (qPochhammerInf (a * q / ρ₁) q * qPochhammerInf (a * q / ρ₂) q /
        (qPochhammerInf (a * q) q * qPochhammerInf (a * q / (ρ₁ * ρ₂)) q)) *
        ∑' n : ℕ, qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a * q / (ρ₁ * ρ₂)) ^ n * α n /
          (qPochhammer (a * q / ρ₁) q n * qPochhammer (a * q / ρ₂) q n) := by
  have hm := tsum_multi_bailey_lemma (ρ₁ := fun _ ↦ ρ₁) (ρ₂ := fun _ ↦ ρ₂)
    ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq (fun _ ↦ hx) (fun _ ↦ hρ₁)
    (fun _ ↦ hρ₂) (fun _ ↦ haq) (fun _ ↦ h1) (fun _ ↦ h2)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]))
  rw [← finOneEquiv.tsum_eq, ← finOneEquiv.tsum_eq, Fin.prod_univ_one] at hm
  exact (tsum_congr fun _ ↦ by simp [finOneEquiv]).trans
    (hm.trans (congrArg _ (tsum_congr fun _ ↦ by simp [finOneEquiv]; ring)))

/-- Summability of the left-hand side of the 1-parameter confluent analytic Bailey lemma. -/
theorem summable_bailey_lemma_one_param_lhs {a q ρ₁ : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ (r * (r - 1) / 2) * ‖a * q / ρ₁‖ ^ r) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n * (a * q / ρ₁) ^ n * β n :=
  (finOneEquiv.summable_iff.mpr (summable_multi_bailey_lemma_one_param_lhs (ρ₁ := fun _ ↦ ρ₁)
    ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq (fun _ ↦ haq)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]; ring)))).congr
    fun _ ↦ by simp [finOneEquiv]

/-- Summability of the right-hand side of the 1-parameter confluent analytic Bailey lemma. -/
theorem summable_bailey_lemma_one_param_rhs {a q ρ₁ : 𝕜} {α : ℕ → 𝕜}
    (hq : ‖q‖ < 1) (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ (r * (r - 1) / 2) * ‖a * q / ρ₁‖ ^ r) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n * (a * q / ρ₁) ^ n * α n /
        qPochhammer (a * q / ρ₁) q n :=
  (finOneEquiv.summable_iff.mpr (summable_multi_bailey_lemma_one_param_rhs (a := fun _ : Fin 1 ↦ a)
    (ρ₁ := fun _ ↦ ρ₁) (α := fun r ↦ α (r 0)) hq (fun _ ↦ h1)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]; ring)))).congr
    fun _ ↦ by simp [finOneEquiv]; ring

/-- The 1-parameter confluent analytic Bailey lemma ($\rho_2 \to \infty$) over a complete normed
field `𝕜`, requiring no norm bound on $\rho_1$ or $a q / \rho_1$. -/
theorem tsum_bailey_lemma_one_param {a q ρ₁ : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0)
    (haq : qPochhammerInf (a * q) q ≠ 0) (h1 : qPochhammerInf (a * q / ρ₁) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ (r * (r - 1) / 2) * ‖a * q / ρ₁‖ ^ r) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n *
        (a * q / ρ₁) ^ n * β n) =
      (qPochhammerInf (a * q / ρ₁) q / qPochhammerInf (a * q) q) *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n *
          (a * q / ρ₁) ^ n * α n / qPochhammer (a * q / ρ₁) q n := by
  have hm := tsum_multi_bailey_lemma_one_param (ρ₁ := fun _ ↦ ρ₁)
    ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq (fun _ ↦ hρ₁) (fun _ ↦ haq)
    (fun _ ↦ h1) (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]; ring))
  rw [← finOneEquiv.tsum_eq, ← finOneEquiv.tsum_eq, Fin.prod_univ_one] at hm
  exact (tsum_congr fun _ ↦ by simp [finOneEquiv]).trans
    (hm.trans (congrArg _ (tsum_congr fun _ ↦ by simp [finOneEquiv]; ring)))

/-- Summability of the left-hand side of the weak analytic Bailey lemma. -/
theorem summable_weak_bailey_lemma_lhs {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a‖ ^ r * ‖q‖ ^ (r ^ 2)) :
    Summable fun n : ℕ ↦ a ^ n * q ^ (n ^ 2) * β n :=
  (finOneEquiv.summable_iff.mpr (summable_weak_multi_bailey_lemma_lhs
    ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq (fun _ ↦ haq)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]; ring)))).congr
    fun _ ↦ by simp [finOneEquiv]

/-- Summability of the right-hand side of the weak analytic Bailey lemma. -/
theorem summable_weak_bailey_lemma_rhs {a q : 𝕜} {α : ℕ → 𝕜}
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a‖ ^ r * ‖q‖ ^ (r ^ 2)) :
    Summable fun n : ℕ ↦ a ^ n * q ^ (n ^ 2) * α n :=
  (finOneEquiv.summable_iff.mpr (summable_weak_multi_bailey_lemma_rhs (a := fun _ : Fin 1 ↦ a)
    (q := q) (α := fun r ↦ α (r 0)) (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by
      simp [finOneEquiv]; ring)))).congr fun _ ↦ by simp [finOneEquiv]

/-- The weak analytic Bailey lemma ($\rho_1, \rho_2 \to \infty$) over a complete normed field `𝕜`,
requiring no norm bound on $a$. -/
theorem tsum_weak_bailey_lemma {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : IsBaileyPair a q α β) (hq : ‖q‖ < 1) (haq : qPochhammerInf (a * q) q ≠ 0)
    (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖a‖ ^ r * ‖q‖ ^ (r ^ 2)) :
    (∑' n : ℕ, a ^ n * q ^ (n ^ 2) * β n) =
      (qPochhammerInf (a * q) q)⁻¹ * ∑' n : ℕ, a ^ n * q ^ (n ^ 2) * α n := by
  have hm := tsum_weak_multi_bailey_lemma
    ((isBaileyPair_iff_isMultiBaileyPair_one a q α β).mp hpair) hq (fun _ ↦ haq)
    (finOneEquiv.summable_iff.mp (hα.congr fun _ ↦ by simp [finOneEquiv]; ring))
  rw [← finOneEquiv.tsum_eq, ← finOneEquiv.tsum_eq, Fin.prod_univ_one] at hm
  exact (tsum_congr fun _ ↦ by simp [finOneEquiv]).trans
    (hm.trans (congrArg _ (tsum_congr fun _ ↦ by simp [finOneEquiv])))

end UnivariateAnalyticBailey

/-! ### Doubled $2l$-to-$l$ analytic reductions and $l = 2$ specializations -/

section DoubledAndTwoFold

private lemma doubledParam_injective {l : ℕ} :
    Function.Injective (doubledParam (α := ℕ) (l := l)) := fun _ _ h ↦
  funext fun i ↦ by simpa using congr_fun h (evenIdx i)

private lemma mem_range_doubledParam_of_diag {l : ℕ} {n : Fin (2 * l) → ℕ}
    (hn : ∀ i : Fin l, n (evenIdx i) = n (oddIdx i)) :
    n ∈ Set.range (doubledParam (α := ℕ) (l := l)) := by
  refine ⟨fun i ↦ n (evenIdx i), funext fun j ↦ ?_⟩
  by_cases hpar : j.val % 2 = 0
  · rw [show j = evenIdx ⟨j.val / 2, by omega⟩ by apply Fin.ext; rw [evenIdx_val]; dsimp; omega,
      doubledParam_evenIdx]
  · rw [show j = oddIdx ⟨j.val / 2, by omega⟩ by apply Fin.ext; rw [oddIdx_val]; dsimp; omega,
      doubledParam_oddIdx, hn]

private lemma tsum_diag_collapse {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {l : ℕ}
    {f : (Fin (2 * l) → ℕ) → M}
    (hoff : ∀ n : Fin (2 * l) → ℕ, (∃ i : Fin l, n (evenIdx i) ≠ n (oddIdx i)) → f n = 0) :
    (∑' n : Fin (2 * l) → ℕ, f n) = ∑' r : Fin l → ℕ, f (doubledParam r) :=
  (doubledParam_injective.tsum_eq fun n hne ↦ by
    by_cases h : ∀ i, n (evenIdx i) = n (oddIdx i)
    · exact mem_range_doubledParam_of_diag h
    · exact (hne (hoff n (not_forall.mp h))).elim).symm

private lemma summable_diag_of_comp {l : ℕ} {f : (Fin (2 * l) → ℕ) → ℝ}
    (hoff : ∀ n : Fin (2 * l) → ℕ, (∃ i : Fin l, n (evenIdx i) ≠ n (oddIdx i)) → f n = 0)
    (hf : Summable fun r : Fin l → ℕ ↦ f (doubledParam r)) : Summable f :=
  (doubledParam_injective.summable_iff fun n hne ↦ by
    by_cases h : ∀ i, n (evenIdx i) = n (oddIdx i)
    · exact (hne (mem_range_doubledParam_of_diag h)).elim
    · exact hoff n (not_forall.mp h)).mp hf

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma summable_doubled_alpha_norm {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜} (f : Fin (2 * l) → ℕ → ℝ) (g : Fin l → ℕ → ℝ)
    (hfg : ∀ (i : Fin l) (r : ℕ),
      (‖q‖ ^ (r ^ 2) * ‖a i‖ ^ r) * (f (evenIdx i) r * f (oddIdx i) r) = g i r)
    (hα : Summable fun r : Fin l → ℕ ↦ ‖α r‖ * ∏ i : Fin l, g i (r i)) :
    Summable fun n : Fin (2 * l) → ℕ ↦
      ‖doubledBaileyAlpha a q α n‖ * ∏ j : Fin (2 * l), f j (n j) :=
  summable_diag_of_comp (fun n hn ↦ by rw [doubledBaileyAlpha_of_ne a q α hn]; simp)
    (hα.congr fun r ↦ by
      rw [doubledBaileyAlpha_doubledParam, norm_mul, norm_prod, prod_fin_two_mul]
      simp only [doubledParam_evenIdx, doubledParam_oddIdx]
      rw [mul_comm _ ‖α r‖, mul_assoc, ← Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_mul, norm_pow, norm_pow, hfg i (r i)]))

private lemma tsum_doubled_alpha_diag {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α : (Fin l → ℕ) → 𝕜} (f : Fin (2 * l) → ℕ → 𝕜) (g : Fin l → ℕ → 𝕜)
    (hfg : ∀ (i : Fin l) (r : ℕ),
      (f (evenIdx i) r * f (oddIdx i) r) * (q ^ (r ^ 2) * a i ^ r) = g i r) :
    (∑' n : Fin (2 * l) → ℕ, (∏ j : Fin (2 * l), f j (n j)) * doubledBaileyAlpha a q α n) =
      ∑' r : Fin l → ℕ, (∏ i : Fin l, g i (r i)) * α r := by
  rw [tsum_diag_collapse (fun n hn ↦ by rw [doubledBaileyAlpha_of_ne a q α hn, mul_zero])]
  refine tsum_congr fun r ↦ ?_
  rw [doubledBaileyAlpha_doubledParam, prod_fin_two_mul]
  simp only [doubledParam_evenIdx, doubledParam_oddIdx]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * α r) (Finset.prod_congr rfl fun i _ ↦ hfg i (r i))

private def finTwoEquiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]; invFun v := (v 0, v 1)
  left_inv _ := rfl; right_inv v := by ext i; fin_cases i <;> rfl

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1

private lemma summable_finTwo_of {α : (Fin 2 → ℕ) → 𝕜} (f : Fin 2 → ℕ → ℝ)
    (hα : Summable fun p : ℕ × ℕ ↦ ‖α ![p.1, p.2]‖ * (f 0 p.1 * f 1 p.2)) :
    Summable fun r : Fin 2 → ℕ ↦ ‖α r‖ * ∏ i : Fin 2, f i (r i) :=
  finTwoEquiv.summable_iff.mp (hα.congr fun _ ↦ by
    dsimp only [Function.comp_apply, finTwoEquiv, Equiv.coe_fn_mk]; rw [Fin.prod_univ_two]; rfl)

variable [CompleteSpace 𝕜]

private lemma tsum_finTwo_eq {f : (Fin 2 → ℕ) → 𝕜} (hf : Summable f) :
    (∑' v : Fin 2 → ℕ, f v) = ∑' n : ℕ, ∑' m : ℕ, f ![n, m] :=
  (finTwoEquiv.tsum_eq f).symm.trans (finTwoEquiv.summable_iff.mpr hf).tsum_prod

/-- Doubled $2l$-to-$l$ weak analytic Bailey reduction: applying the $2l$-fold weak Bailey lemma
to the doubled Bailey pair collapses the right-hand side to an $l$-fold diagonal series. -/
theorem tsum_weak_doubled_multi_bailey {l : ℕ} {a : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦
      ‖α r‖ * ∏ i : Fin l, ‖a i‖ ^ (3 * r i) * ‖q‖ ^ (3 * r i ^ 2)) :
    (∑' n : Fin (2 * l) → ℕ,
        (∏ j : Fin (2 * l), doubledParam a j ^ n j * q ^ (n j ^ 2)) *
          doubledBaileyBeta a q β n) =
      (∏ i : Fin l, qPochhammerInf (a i * q) q ^ 2)⁻¹ *
        ∑' r : Fin l → ℕ, (∏ i : Fin l, a i ^ (3 * r i) * q ^ (3 * r i ^ 2)) * α r := by
  have hd := hpair.doubled (qPochhammer_self_ne_zero_of_norm_lt_one hq)
    (fun i m ↦ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq (haq i) m)
  have hα_d := summable_doubled_alpha_norm (a := a) (q := q) (α := α)
    (fun j m ↦ ‖doubledParam a j‖ ^ m * ‖q‖ ^ (m ^ 2))
    (fun i r ↦ ‖a i‖ ^ (3 * r) * ‖q‖ ^ (3 * r ^ 2)) (fun i r ↦ by
      simp only [doubledParam_evenIdx, doubledParam_oddIdx]
      rw [show 3 * r = r + r + r by omega, show 3 * r ^ 2 = r ^ 2 + r ^ 2 + r ^ 2 by omega,
        pow_add, pow_add, pow_add, pow_add]; ring) hα
  rw [tsum_weak_multi_bailey_lemma hd hq (fun j ↦ haq ⟨j.val / 2, by omega⟩) hα_d, prod_fin_two_mul,
    tsum_doubled_alpha_diag (a := a) (q := q) (α := α)
      (fun j m ↦ doubledParam a j ^ m * q ^ (m ^ 2)) (fun i r ↦ a i ^ (3 * r) * q ^ (3 * r ^ 2))
      (fun i r ↦ by
        simp only [doubledParam_evenIdx, doubledParam_oddIdx]
        rw [show 3 * r = r + r + r by omega, show 3 * r ^ 2 = r ^ 2 + r ^ 2 + r ^ 2 by omega,
          pow_add, pow_add, pow_add, pow_add]; ring)]
  congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by
    simp only [doubledParam_evenIdx, doubledParam_oddIdx, sq]

/-- Doubled $2l$-to-$l$ 1-parameter confluent analytic Bailey reduction with symmetric parameters
`doubledParam ρ`: collapses the $2l$-fold series to an $l$-fold diagonal series. -/
theorem tsum_one_param_doubled_multi_bailey {l : ℕ} {a ρ : Fin l → 𝕜} {q : 𝕜}
    {α β : (Fin l → ℕ) → 𝕜} (hpair : IsMultiBaileyPair a q α β) (hq : ‖q‖ < 1)
    (hρ : ∀ i : Fin l, ρ i ≠ 0) (haq : ∀ i : Fin l, qPochhammerInf (a i * q) q ≠ 0)
    (h1 : ∀ i : Fin l, qPochhammerInf (a i * q / ρ i) q ≠ 0)
    (hα : Summable fun r : Fin l → ℕ ↦
      ‖α r‖ * ∏ i : Fin l, ‖q‖ ^ (2 * r i ^ 2 - r i) * ‖a i‖ ^ r i * ‖a i * q / ρ i‖ ^ (2 * r i)) :
    (∑' n : Fin (2 * l) → ℕ,
        (∏ j : Fin (2 * l), (-1 : 𝕜) ^ n j * q ^ (n j * (n j - 1) / 2) *
          qPochhammer (doubledParam ρ j) q (n j) *
          (doubledParam a j * q / doubledParam ρ j) ^ n j) *
        doubledBaileyBeta a q β n) =
      (∏ i : Fin l, (qPochhammerInf (a i * q / ρ i) q / qPochhammerInf (a i * q) q) ^ 2) *
        ∑' r : Fin l → ℕ,
          (∏ i : Fin l, q ^ (2 * r i ^ 2 - r i) * a i ^ r i * (a i * q / ρ i) ^ (2 * r i) *
            qPochhammer (ρ i) q (r i) ^ 2 / qPochhammer (a i * q / ρ i) q (r i) ^ 2) * α r := by
  have hd := hpair.doubled (qPochhammer_self_ne_zero_of_norm_lt_one hq)
    (fun i m ↦ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq (haq i) m)
  have hα_d := summable_doubled_alpha_norm (a := a) (q := q) (α := α)
    (fun j m ↦ ‖q‖ ^ (m * (m - 1) / 2) * ‖doubledParam a j * q / doubledParam ρ j‖ ^ m)
    (fun i r ↦ ‖q‖ ^ (2 * r ^ 2 - r) * ‖a i‖ ^ r * ‖a i * q / ρ i‖ ^ (2 * r)) (fun i r ↦ by
      simp only [doubledParam_evenIdx, doubledParam_oddIdx]
      rw [← tri_double_add_sq r, show 2 * r = r + r by omega, pow_add ‖q‖, pow_add ‖q‖,
        pow_add ‖a i * q / ρ i‖]; ring) hα
  rw [tsum_multi_bailey_lemma_one_param (ρ₁ := doubledParam ρ) hd hq
    (fun j ↦ hρ ⟨j.val / 2, by omega⟩) (fun j ↦ haq ⟨j.val / 2, by omega⟩)
    (fun j ↦ h1 ⟨j.val / 2, by omega⟩) hα_d, prod_fin_two_mul,
    tsum_doubled_alpha_diag (a := a) (q := q) (α := α)
      (fun j ↦ baileyV1 (doubledParam a j) (doubledParam ρ j) q)
      (fun i r ↦ q ^ (2 * r ^ 2 - r) * a i ^ r * (a i * q / ρ i) ^ (2 * r) *
        qPochhammer (ρ i) q r ^ 2 / qPochhammer (a i * q / ρ i) q r ^ 2) (fun i r ↦ by
        simp only [baileyV1, baileyW1, doubledParam_evenIdx, doubledParam_oddIdx]
        have hsign : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [← tri_double_add_sq r, show 2 * r = r + r by omega, pow_add q, pow_add q,
          pow_add (a i * q / ρ i), sq (qPochhammer (ρ i) q r), sq (qPochhammer (a i * q / ρ i) q r)]
        trans ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r) * (q ^ (r * (r - 1) / 2) * q ^ (r * (r - 1) / 2) *
          q ^ (r ^ 2) * a i ^ r * ((a i * q / ρ i) ^ r * (a i * q / ρ i) ^ r) *
          (qPochhammer (ρ i) q r * qPochhammer (ρ i) q r) /
          (qPochhammer (a i * q / ρ i) q r * qPochhammer (a i * q / ρ i) q r))
        · ring
        · rw [hsign, one_mul])]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
    simp only [doubledParam_evenIdx, doubledParam_oddIdx, sq]

/-- Explicit $l = 2$ double-series specialization of the 2-parameter analytic Bailey lemma. -/
theorem tsum_two_bailey_lemma {a₁ a₂ q ρ₁ ρ₂ σ₁ σ₂ : 𝕜} {α β : (Fin 2 → ℕ) → 𝕜}
    (hpair : IsMultiBaileyPair ![a₁, a₂] q α β) (hq : ‖q‖ < 1)
    (hx₁ : ‖a₁ * q / (ρ₁ * ρ₂)‖ < 1) (hx₂ : ‖a₂ * q / (σ₁ * σ₂)‖ < 1)
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (haq₁ : qPochhammerInf (a₁ * q) q ≠ 0) (haq₂ : qPochhammerInf (a₂ * q) q ≠ 0)
    (h1 : qPochhammerInf (a₁ * q / ρ₁) q ≠ 0) (h2 : qPochhammerInf (a₁ * q / ρ₂) q ≠ 0)
    (h3 : qPochhammerInf (a₂ * q / σ₁) q ≠ 0) (h4 : qPochhammerInf (a₂ * q / σ₂) q ≠ 0)
    (hα : Summable fun p : ℕ × ℕ ↦
      ‖α ![p.1, p.2]‖ * (‖a₁ * q / (ρ₁ * ρ₂)‖ ^ p.1 * ‖a₂ * q / (σ₁ * σ₂)‖ ^ p.2)) :
    (∑' n : ℕ, ∑' m : ℕ,
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a₁ * q / (ρ₁ * ρ₂)) ^ n) *
        (qPochhammer σ₁ q m * qPochhammer σ₂ q m * (a₂ * q / (σ₁ * σ₂)) ^ m) * β ![n, m]) =
      ((qPochhammerInf (a₁ * q / ρ₁) q * qPochhammerInf (a₁ * q / ρ₂) q /
          (qPochhammerInf (a₁ * q) q * qPochhammerInf (a₁ * q / (ρ₁ * ρ₂)) q)) *
        (qPochhammerInf (a₂ * q / σ₁) q * qPochhammerInf (a₂ * q / σ₂) q /
          (qPochhammerInf (a₂ * q) q * qPochhammerInf (a₂ * q / (σ₁ * σ₂)) q))) *
      ∑' n : ℕ, ∑' m : ℕ,
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (a₁ * q / (ρ₁ * ρ₂)) ^ n /
          (qPochhammer (a₁ * q / ρ₁) q n * qPochhammer (a₁ * q / ρ₂) q n)) *
        (qPochhammer σ₁ q m * qPochhammer σ₂ q m * (a₂ * q / (σ₁ * σ₂)) ^ m /
          (qPochhammer (a₂ * q / σ₁) q m * qPochhammer (a₂ * q / σ₂) q m)) * α ![n, m] := by
  have hx := forall_fin2 (P := fun i ↦ ‖![a₁, a₂] i * q / (![ρ₁, σ₁] i * ![ρ₂, σ₂] i)‖ < 1) hx₁ hx₂
  have haq := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q) q ≠ 0) haq₁ haq₂
  have h1' := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q / ![ρ₁, σ₁] i) q ≠ 0) h1 h3
  have h2' := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q / ![ρ₂, σ₂] i) q ≠ 0) h2 h4
  have hα' := summable_finTwo_of (fun i m ↦ ‖![a₁, a₂] i * q / (![ρ₁, σ₁] i * ![ρ₂, σ₂] i)‖ ^ m) hα
  have hm := tsum_multi_bailey_lemma hpair hq hx (forall_fin2 hρ₁ hσ₁) (forall_fin2 hρ₂ hσ₂)
    haq h1' h2' hα'
  rw [tsum_finTwo_eq (summable_multi_bailey_lemma_lhs hpair hq hx haq hα'),
    tsum_finTwo_eq (summable_multi_bailey_lemma_rhs hq h1' h2' hα'), Fin.prod_univ_two] at hm
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hm

/-- Explicit $l = 2$ double-series specialization of the 1-parameter confluent Bailey lemma. -/
theorem tsum_two_bailey_lemma_one_param {a₁ a₂ q ρ₁ σ₁ : 𝕜} {α β : (Fin 2 → ℕ) → 𝕜}
    (hpair : IsMultiBaileyPair ![a₁, a₂] q α β) (hq : ‖q‖ < 1)
    (hρ₁ : ρ₁ ≠ 0) (hσ₁ : σ₁ ≠ 0)
    (haq₁ : qPochhammerInf (a₁ * q) q ≠ 0) (haq₂ : qPochhammerInf (a₂ * q) q ≠ 0)
    (h1 : qPochhammerInf (a₁ * q / ρ₁) q ≠ 0) (h2 : qPochhammerInf (a₂ * q / σ₁) q ≠ 0)
    (hα : Summable fun p : ℕ × ℕ ↦
      ‖α ![p.1, p.2]‖ *
        ((‖q‖ ^ (p.1 * (p.1 - 1) / 2) * ‖a₁ * q / ρ₁‖ ^ p.1) *
          (‖q‖ ^ (p.2 * (p.2 - 1) / 2) * ‖a₂ * q / σ₁‖ ^ p.2))) :
    (∑' n : ℕ, ∑' m : ℕ,
        ((-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n * (a₁ * q / ρ₁) ^ n) *
        ((-1 : 𝕜) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer σ₁ q m * (a₂ * q / σ₁) ^ m) *
        β ![n, m]) =
      ((qPochhammerInf (a₁ * q / ρ₁) q / qPochhammerInf (a₁ * q) q) *
        (qPochhammerInf (a₂ * q / σ₁) q / qPochhammerInf (a₂ * q) q)) *
      ∑' n : ℕ, ∑' m : ℕ,
        ((-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * qPochhammer ρ₁ q n * (a₁ * q / ρ₁) ^ n /
          qPochhammer (a₁ * q / ρ₁) q n) *
        ((-1 : 𝕜) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer σ₁ q m * (a₂ * q / σ₁) ^ m /
          qPochhammer (a₂ * q / σ₁) q m) * α ![n, m] := by
  have haq := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q) q ≠ 0) haq₁ haq₂
  have h1' := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q / ![ρ₁, σ₁] i) q ≠ 0) h1 h2
  have hα' := summable_finTwo_of
    (fun i m ↦ ‖q‖ ^ (m * (m - 1) / 2) * ‖![a₁, a₂] i * q / ![ρ₁, σ₁] i‖ ^ m) hα
  have hm := tsum_multi_bailey_lemma_one_param hpair hq (forall_fin2 hρ₁ hσ₁) haq h1' hα'
  rw [tsum_finTwo_eq (summable_multi_bailey_lemma_one_param_lhs hpair hq haq hα'),
    tsum_finTwo_eq (summable_multi_bailey_lemma_one_param_rhs hq h1' hα'), Fin.prod_univ_two] at hm
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hm

/-- Explicit $l = 2$ double-series specialization of the weak analytic Bailey lemma. -/
theorem tsum_weak_two_bailey_lemma {a₁ a₂ q : 𝕜} {α β : (Fin 2 → ℕ) → 𝕜}
    (hpair : IsMultiBaileyPair ![a₁, a₂] q α β) (hq : ‖q‖ < 1)
    (haq₁ : qPochhammerInf (a₁ * q) q ≠ 0) (haq₂ : qPochhammerInf (a₂ * q) q ≠ 0)
    (hα : Summable fun p : ℕ × ℕ ↦
      ‖α ![p.1, p.2]‖ * ((‖a₁‖ ^ p.1 * ‖q‖ ^ (p.1 ^ 2)) * (‖a₂‖ ^ p.2 * ‖q‖ ^ (p.2 ^ 2)))) :
    (∑' n : ℕ, ∑' m : ℕ, (a₁ ^ n * q ^ (n ^ 2)) * (a₂ ^ m * q ^ (m ^ 2)) * β ![n, m]) =
      (qPochhammerInf (a₁ * q) q * qPochhammerInf (a₂ * q) q)⁻¹ *
        ∑' n : ℕ, ∑' m : ℕ, (a₁ ^ n * q ^ (n ^ 2)) * (a₂ ^ m * q ^ (m ^ 2)) * α ![n, m] := by
  have haq := forall_fin2 (P := fun i ↦ qPochhammerInf (![a₁, a₂] i * q) q ≠ 0) haq₁ haq₂
  have hα' := summable_finTwo_of (fun i m ↦ ‖![a₁, a₂] i‖ ^ m * ‖q‖ ^ (m ^ 2)) hα
  have hm := tsum_weak_multi_bailey_lemma hpair hq haq hα'
  rw [tsum_finTwo_eq (summable_weak_multi_bailey_lemma_lhs hpair hq haq hα'),
    tsum_finTwo_eq (summable_weak_multi_bailey_lemma_rhs hα'), Fin.prod_univ_two] at hm
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hm

end DoubledAndTwoFold

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `QCalculus.tsum_weak_bailey_lemma` applied to the unit Bailey
pair at $a = 1$, $q = 1 / 2$ over $\mathbb{R}$, recovering the Euler--Durfee evaluation. -/
theorem tsum_weak_bailey_unit_witness :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2) / qPochhammer (1 / 2 : ℝ) (1 / 2) n ^ 2) =
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ ∧ (qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have haq : qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 2) ≠ 0 := by
    simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hα : Summable fun r : ℕ ↦
      ‖unitBaileyAlpha (F := ℝ) r‖ * ‖(1 : ℝ)‖ ^ r * ‖(1 / 2 : ℝ)‖ ^ (r ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
      rw [Finset.mem_singleton] at hr; simp [unitBaileyAlpha_def, hr]
  have h := tsum_weak_bailey_lemma (isBaileyPair_unit (1 : ℝ) (1 / 2)) hq haq hα
  have hrhs : (∑' n : ℕ, (1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n ^ 2) * unitBaileyAlpha (F := ℝ) n) = 1 := by
    rw [tsum_eq_single (0 : ℕ) (fun r hr ↦ by simp [unitBaileyAlpha_def, hr])]; simp
  rw [hrhs, mul_one, one_mul] at h
  refine ⟨(tsum_congr fun n ↦ ?_).trans h, inv_ne_zero (by simpa using haq)⟩
  rw [unitBaileyBeta_def, one_pow, one_mul, one_mul, sq (qPochhammer (1 / 2 : ℝ) (1 / 2) n),
    div_eq_mul_inv]

/-- Concrete 2-fold non-vacuity witness for `QCalculus.tsum_weak_two_bailey_lemma` applied to the
2-fold unit Bailey pair at $a_1 = a_2 = 1$, $q = 1 / 2$ over $\mathbb{R}$. -/
theorem tsum_weak_two_bailey_unit_witness :
    (∑' n : ℕ, ∑' m : ℕ, (1 / 2 : ℝ) ^ (n ^ 2) * (1 / 2 : ℝ) ^ (m ^ 2) /
        (qPochhammer (1 / 2 : ℝ) (1 / 2) n ^ 2 * qPochhammer (1 / 2 : ℝ) (1 / 2) m ^ 2)) =
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ ∧
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have haq : qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 2) ≠ 0 := by
    simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne0 : ∀ {n m : ℕ}, (n ≠ 0 ∨ m ≠ 0) → (![n, m] : Fin 2 → ℕ) ≠ 0 := by
    rintro n m (h | h) h0
    · exact h (by simpa using congr_fun h0 0)
    · exact h (by simpa using congr_fun h0 1)
  have hα : Summable fun p : ℕ × ℕ ↦
      ‖unitMultiBaileyAlpha (F := ℝ) (l := 2) ![p.1, p.2]‖ *
        ((‖(1 : ℝ)‖ ^ p.1 * ‖(1 / 2 : ℝ)‖ ^ (p.1 ^ 2)) *
          (‖(1 : ℝ)‖ ^ p.2 * ‖(1 / 2 : ℝ)‖ ^ (p.2 ^ 2))) :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun ⟨n, m⟩ hp ↦ by
      rw [Finset.mem_singleton] at hp
      have hor : n ≠ 0 ∨ m ≠ 0 := by by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
      simp [unitMultiBaileyAlpha_of_ne_zero (hne0 hor)]
  have h := tsum_weak_two_bailey_lemma (isMultiBaileyPair_unit ![1, 1] (1 / 2 : ℝ)) hq haq haq hα
  have hrhs : (∑' n : ℕ, ∑' m : ℕ, ((1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n ^ 2)) *
      ((1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m ^ 2)) * unitMultiBaileyAlpha (F := ℝ) (l := 2) ![n, m]) =
      1 := by
    rw [tsum_eq_single (0 : ℕ) fun n hn ↦ by
      simp [unitMultiBaileyAlpha_of_ne_zero (hne0 (Or.inl hn))],
      tsum_eq_single (0 : ℕ) fun m hm ↦ by
        simp [unitMultiBaileyAlpha_of_ne_zero (hne0 (Or.inr hm))]]
    have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
    simp [h0]
  rw [hrhs, mul_one, one_mul] at h
  refine ⟨?_, inv_ne_zero (mul_ne_zero (by simpa using haq) (by simpa using haq))⟩
  rw [← h]; refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  rw [unitMultiBaileyBeta_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, div_eq_mul_inv]; ring

end Witnesses

end QCalculus
