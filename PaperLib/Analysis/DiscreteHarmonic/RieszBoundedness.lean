module

public import PaperLib.Analysis.DiscreteHarmonic.FractionalBoundedness

/-!
# Weighted Strong-Type Boundedness of Discrete Riesz Potentials

This module establishes the weighted strong-type $(p, q)$ norm inequality for the discrete
Riesz potential $I_\alpha$ on $\mathbb{Z}$ (`discreteIntRieszPotential_strong_pq` and
`discreteIntRieszPotential_real_strong_pq`): for $0 < \alpha < 1$, $1 < p < 1 / \alpha$,
$1 / q = 1 / p - \alpha$, and $\omega \in \mathcal{A}(p, q)(\mathbb{Z})$, $I_\alpha$ maps
$\ell^p_{\omega^p}(\mathbb{Z})$ boundedly into $\ell^q_{\omega^q}(\mathbb{Z})$ via
Hedberg--Welland geometric-mean domination and open-endedness of $\mathcal{A}(p, q)(\mathbb{Z})$.

## References

- B. Muckenhoupt and R. L. Wheeden, *Weighted norm inequalities for fractional integrals*,
  Trans. Amer. Math. Soc. **192** (1974), 261--274.
- G. V. Welland, *Weighted norm inequalities for fractional integrals*, Proc. Amer. Math. Soc.
  **51** (1975), 143--148.
- X. B. Hao, S. Yang, and B. D. Li, *Estimates of discrete Riesz potentials on discrete weighted
  Lebesgue spaces*, Ann. Funct. Anal. **15** (2024), 51.
* Xiong Hu, Xuebing Hao, Baode Li, *Endpoint estimates of discrete fractional operators on
  discrete weighted Lebesgue spaces*, arXiv:2412.19402 (2024) (source licensed under CC BY 4.0).
-/

open scoped ENNReal NNReal

namespace MeasureTheory

public section

/-! ### 1. Open-Ended Perturbation in `q` and Finite-Support `I_α` Bound -/

private lemma isDiscreteApq_exists_eps_neighbors {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α) {ω : ℤ → ℝ} (hA : IsDiscreteApq p q ω) :
    ∃ ε > 0, ε < α ∧ α + ε < 1 ∧ p < 1 / (α + ε) ∧
      IsDiscreteApq p (1 / (1 / p - (α + ε))) ω ∧
      IsDiscreteApq p (1 / (1 / p - (α - ε))) ω := by
  have hω : IsDiscreteWeight ω := hA.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp1
  have h1p_gt : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
  have hα1 : α < 1 := by linarith
  have hq_inv_pos : 0 < 1 / q := by linarith
  have hq1 : 1 < q := by
    have := one_div_lt_one_div_of_lt hq_inv_pos (by linarith : 1 / q < 1)
    simpa [one_div] using this
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨r, hr1, hRH⟩ :=
    ((isDiscreteApq_iff_rpow_right hp1 hq1 hω).mp hA).isDiscreteAInfty.exists_isDiscreteRH
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h1r_lt : 1 / r < 1 := (div_lt_one hr0).mpr hr1
  set δ₀ : ℝ := min (α / 2) (min ((1 - α) / 2) ((1 / p - α) / 2))
  set ε : ℝ := min δ₀ ((1 / q) * (1 - 1 / r) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hε0 : 0 < ε := lt_min hδ₀ (by positivity)
  have hε_le_δ : ε ≤ δ₀ := min_le_left _ _
  have hε_α : ε < α := lt_of_le_of_lt (hε_le_δ.trans (min_le_left _ _)) (by linarith)
  have hαε1 : α + ε < 1 := by
    have h1 : ε ≤ (1 - α) / 2 := hε_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hαε_lt : α + ε < 1 / p := by
    have h1 : ε ≤ (1 / p - α) / 2 := hε_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hp_lt_inv : p < 1 / (α + ε) := (lt_one_div (add_pos hα0 hε0) hp0).mp hαε_lt
  set qPlus : ℝ := 1 / (1 / p - (α + ε))
  set qMinus : ℝ := 1 / (1 / p - (α - ε))
  have hqPlus_inv : 1 / qPlus = 1 / p - (α + ε) := one_div_one_div _
  have hqMinus_inv : 1 / qMinus = 1 / p - (α - ε) := one_div_one_div _
  have hqPlus_gt1 : 1 < qPlus := by
    have : 1 / qPlus < 1 := by rw [hqPlus_inv]; linarith
    have := one_div_lt_one_div_of_lt (by rw [hqPlus_inv]; linarith) this
    simpa [one_div] using this
  have hqMinus_gt1 : 1 < qMinus := by
    have : 1 / qMinus < 1 := by rw [hqMinus_inv]; linarith
    have := one_div_lt_one_div_of_lt (by rw [hqMinus_inv]; linarith) this
    simpa [one_div] using this
  have hqPlus_gt : q < qPlus := by
    dsimp [qPlus]
    rw [← one_div_one_div q]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hqMinus_le : qMinus ≤ q := by
    dsimp [qMinus]
    rw [← one_div_one_div q]
    exact one_div_le_one_div_of_le hq_inv_pos (by linarith)
  have hA_minus : IsDiscreteApq p qMinus ω := hA.mono_right hqMinus_gt1 hqMinus_le
  have hratio_gt : 1 < qPlus / q := (one_lt_div hq0).mpr hqPlus_gt
  have hratio_le : qPlus / q ≤ r := by
    have hε_r : ε ≤ (1 / q) * (1 - 1 / r) / 2 := min_le_right _ _
    have hlow : (1 / q) / r ≤ 1 / qPlus := by
      rw [hqPlus_inv, div_le_iff₀ hr0]
      have hdiv : 1 / q = 1 / p - α := hq
      nlinarith [div_mul_cancel₀ (1 : ℝ) hr0.ne']
    have h1 := one_div_le_one_div_of_le (div_pos hq_inv_pos hr0) hlow
    rw [one_div_one_div, one_div_div, le_div_iff₀ hq_inv_pos, mul_one_div, div_le_iff₀ hq0] at h1
    exact (div_le_iff₀ hq0).mpr h1
  have hRH' := hRH.mono hratio_gt hratio_le
  have hA_plus : IsDiscreteApq p qPlus ω := by
    refine ⟨hω, hp1, hqPlus_gt1, lt_of_le_of_lt
      (b := ENNReal.ofReal (discreteRHNorm (qPlus / q) (fun k ↦ (ω k) ^ q) ^ (1 / q) *
        discreteApqNorm p q ω)) ?_ ENNReal.ofReal_lt_top⟩
    refine discreteApqChar_le_iff.mpr fun J hJ ↦ ?_
    rw [discreteApqTerm_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hrh := hRH'.rpow_avg_le hJ; simp only [discreteWeightSum_def] at hrh
    have hsum_eq : ∑ k ∈ J, ((ω k) ^ q) ^ (qPlus / q) = ∑ k ∈ J, (ω k) ^ qPlus :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_mul (hω.nonneg k), mul_div_cancel₀ _ hq0.ne']
    rw [hsum_eq] at hrh
    have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hbase : 0 ≤ (∑ k ∈ J, (ω k) ^ qPlus) / (J.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _) hcard_pos.le
    have hSp' : 0 ≤ ((∑ k ∈ J, (ω k) ^ (-(p / (p - 1)))) / (J.card : ℝ)) ^ (1 / (p / (p - 1))) :=
      Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (hω.nonneg k) _) hcard_pos.le) _
    have hrh_pow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hrh (one_div_nonneg.mpr hq0.le)
    have hqPlus0 : 0 < qPlus := zero_lt_one.trans hqPlus_gt1
    rw [Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hRH'))
      (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _) hcard_pos.le),
      ← Real.rpow_mul hbase,
      show 1 / (qPlus / q) * (1 / q) = 1 / qPlus by field_simp [hq0.ne', hqPlus0.ne']] at hrh_pow
    have hR := Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hRH')) (1 / q)
    have hmul := mul_le_mul_of_nonneg_right hrh_pow hSp'
    have hterm := mul_le_mul_of_nonneg_left (hA.term_le_norm hJ) hR
    linarith
  exact ⟨ε, hε0, hε_α, hαε1, hp_lt_inv, hA_plus, hA_minus⟩

private lemma summable_trunc_finite {M : ℕ} (f : ℤ → ℝ) :
    Summable (fun i : ℤ ↦ if i ∈ discreteSymmInterval 0 M then f i else 0) :=
  summable_of_ne_finset_zero (s := discreteSymmInterval 0 M) fun _ hi ↦ by simp [hi]

private lemma discreteIntRieszPotential_trunc_nonneg {α : ℝ} (x : ℤ → ℝ) (M : ℕ) (k : ℤ) :
    0 ≤ discreteIntRieszPotential α
      (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k :=
  discreteIntRieszPotential_nonneg (fun i ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) k

private lemma trunc_finset_discreteIntRieszPotential_strong_pq {α p q : ℝ}
    (hα0 : 0 < α) (hp1 : 1 < p) (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ (M : ℕ) (x : ℤ → ℝ),
      Summable (fun k : ℤ ↦ discreteIntRieszPotential α
        (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q) ∧
      (∑' k : ℤ, discreteIntRieszPotential α
          (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q) ^ (1 / q) ≤
        C * (∑ i ∈ discreteSymmInterval 0 M, |x i| ^ p * ω i ^ p) ^ (1 / p) := by
  have hω : IsDiscreteWeight ω := hA.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p_gt : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
  have hq_inv_pos : 0 < 1 / q := by linarith
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  obtain ⟨ε, hε0, hε_α, hαε1, hp_plus, hA_plus, hA_minus⟩ :=
    isDiscreteApq_exists_eps_neighbors hα0 hp1 hpα hq hA
  set qPlus : ℝ := 1 / (1 / p - (α + ε))
  set qMinus : ℝ := 1 / (1 / p - (α - ε))
  have hp_minus : p < 1 / (α - ε) := by
    have : α - ε < 1 / p := by linarith
    exact (lt_one_div (sub_pos.mpr hε_α) hp0).mp this
  obtain ⟨Cplus, hCplus, hbd_plus⟩ := discreteIntFractionalMaximal_real_strong_pq
    (add_pos hα0 hε0) hp1 hp_plus (one_div_one_div _) hω hA_plus
  obtain ⟨Cminus, hCminus, hbd_minus⟩ := discreteIntFractionalMaximal_real_strong_pq
    (sub_pos.mpr hε_α) hp1 hp_minus (one_div_one_div _) hω hA_minus
  set K : ℝ := 2 * max (2 * (12 : ℝ) ^ (1 - (α - ε)) / ((2 : ℝ) ^ ε - 1))
    (2 * (12 : ℝ) ^ (1 - (α + ε)) / (1 - (2 : ℝ) ^ (-ε)))
  have hK_pos : 0 < K := by
    have h1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow one_lt_two hε0
    have h2 : 0 < 2 * (12 : ℝ) ^ (1 - (α - ε)) / ((2 : ℝ) ^ ε - 1) := by
      refine div_pos ?_ (sub_pos.mpr h1)
      positivity
    positivity
  set C : ℝ := K * (Cplus * Cminus) ^ ((1 : ℝ) / 2)
  have hC_pos : 0 < C := mul_pos hK_pos (Real.rpow_pos_of_pos (mul_pos hCplus hCminus) _)
  refine ⟨C, hC_pos, fun M x ↦ ?_⟩
  let y : ℤ → ℝ := fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0
  have hy_abs : ∀ i, |y i| = if i ∈ discreteSymmInterval 0 M then |x i| else 0 := fun i ↦ by
    dsimp [y]; split_ifs <;> simp [abs_abs]
  have hy_sum : Summable (fun i ↦ |y i|) := by
    simpa only [hy_abs] using summable_trunc_finite (fun i ↦ |x i|)
  have hy_p : Summable (fun i ↦ |y i| ^ p * ω i ^ p) := by
    have heq : (fun i ↦ |y i| ^ p * ω i ^ p) =
        fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| ^ p * ω i ^ p else 0 := by
      ext i; rw [hy_abs]; split_ifs <;> simp [Real.zero_rpow hp0.ne']
    rw [heq]
    exact summable_trunc_finite _
  have hy_norm_eq : ∑' i : ℤ, |y i| ^ p * ω i ^ p =
      ∑ i ∈ discreteSymmInterval 0 M, |x i| ^ p * ω i ^ p := by
    have heq : (fun i ↦ |y i| ^ p * ω i ^ p) =
        fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| ^ p * ω i ^ p else 0 := by
      ext i; rw [hy_abs]; split_ifs <;> simp [Real.zero_rpow hp0.ne']
    rw [heq, tsum_eq_sum (s := discreteSymmInterval 0 M) fun _ hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun _ hi ↦ by simp [hi]
  obtain ⟨_, hsum_plus, hbound_plus⟩ := hbd_plus y hy_p
  obtain ⟨_, hsum_minus, hbound_minus⟩ := hbd_minus y hy_p
  have h1p_plus : 0 < 1 / p - (α + ε) := by
    have : α + ε < 1 / p := (lt_one_div hp0 (add_pos hα0 hε0)).mp hp_plus
    linarith
  have hqPlus_pos : 0 < qPlus := one_div_pos.mpr h1p_plus
  have hqMinus_pos : 0 < qMinus := one_div_pos.mpr (by linarith : 0 < 1 / p - (α - ε))
  set r₁ : ℝ := 2 * qPlus / q
  set r₂ : ℝ := 2 * qMinus / q
  have hr₁_gt : 1 < r₁ := by
    have hq_lt : q < qPlus := by
      have hdiv : 1 / qPlus < 1 / q := by dsimp [qPlus]; rw [one_div_one_div, hq]; linarith
      have hpos : 0 < 1 / qPlus := by dsimp [qPlus]; rw [one_div_one_div]; exact h1p_plus
      rw [← one_div_one_div q, ← one_div_one_div qPlus]
      exact one_div_lt_one_div_of_lt hpos hdiv
    dsimp [r₁]
    rw [one_lt_div hq_pos]
    linarith
  have hinv_conj : 1 / r₁ + 1 / r₂ = 1 := by
    have hq1 : 1 / qPlus = 1 / p - (α + ε) := one_div_one_div _
    have hq2 : 1 / qMinus = 1 / p - (α - ε) := one_div_one_div _
    have hsum_inv : 1 / qPlus + 1 / qMinus = 2 / q := by
      rw [hq1, hq2, div_eq_mul_one_div 2 q, hq]; ring
    calc 1 / r₁ + 1 / r₂ = (q / 2) * (1 / qPlus + 1 / qMinus) := by
            dsimp [r₁, r₂]; field_simp [hq_pos.ne', hqPlus_pos.ne', hqMinus_pos.ne']
      _ = (q / 2) * (2 / q) := by rw [hsum_inv]
      _ = 1 := by field_simp [hq_pos.ne']
  have hr_conj : r₁.HolderConjugate r₂ :=
    Real.holderConjugate_iff.mpr ⟨hr₁_gt, by simpa [one_div] using hinv_conj⟩
  have hpt : ∀ k : ℤ, discreteIntRieszPotential α y k ^ q * ω k ^ q ≤
      K ^ q *
        ((discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) *
         (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2))) := by
    intro k
    have hgeom := discreteIntRieszPotential_abs_le_geom_mean hε0 hε_α.le hαε1 hy_sum k
    rw [abs_of_nonneg (discreteIntRieszPotential_trunc_nonneg x M k)] at hgeom
    have hpow := Real.rpow_le_rpow (discreteIntRieszPotential_trunc_nonneg x M k) hgeom hq_pos.le
    rw [Real.mul_rpow (le_of_lt hK_pos) (Real.rpow_nonneg (mul_nonneg
        (discreteIntFractionalMaximal_nonneg _ _ _) (discreteIntFractionalMaximal_nonneg _ _ _)) _),
      ← Real.rpow_mul (mul_nonneg (discreteIntFractionalMaximal_nonneg _ _ _)
        (discreteIntFractionalMaximal_nonneg _ _ _)),
      one_div_mul_eq_div,
      Real.mul_rpow (discreteIntFractionalMaximal_nonneg _ _ _)
        (discreteIntFractionalMaximal_nonneg _ _ _)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hω.nonneg k) q)
    refine hmul.trans_eq ?_
    have hwq : ω k ^ q = ω k ^ (q / 2) * ω k ^ (q / 2) := by
      rw [← Real.rpow_add (hω.pos k), add_halves]
    rw [hwq]
    dsimp [K]
    ring
  have hprod_sum : Summable (fun k : ℤ ↦
      K ^ q * ((discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) *
        (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)))) := by
    have hf : ∀ k : ℤ, 0 ≤ discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2) :=
      fun k ↦ mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
    have hg : ∀ k : ℤ, 0 ≤ discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2) :=
      fun k ↦ mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
    have hf_r₂ : Summable (fun k : ℤ ↦
        (discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₂) := by
      refine hsum_minus.congr fun k ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
          (Real.rpow_nonneg (hω.nonneg k) _),
        ← Real.rpow_mul (discreteIntFractionalMaximal_nonneg _ _ _),
        ← Real.rpow_mul (hω.nonneg k)]
      have hexp : q / 2 * r₂ = qMinus := by dsimp [r₂]; field_simp [hq_pos.ne']
      rw [hexp]
    have hg_r₁ : Summable (fun k : ℤ ↦
        (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₁) := by
      refine hsum_plus.congr fun k ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
          (Real.rpow_nonneg (hω.nonneg k) _),
        ← Real.rpow_mul (discreteIntFractionalMaximal_nonneg _ _ _),
        ← Real.rpow_mul (hω.nonneg k)]
      have hexp : q / 2 * r₁ = qPlus := by dsimp [r₁]; field_simp [hq_pos.ne']
      rw [hexp]
    have hyoung : ∀ k : ℤ,
        (discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) *
          (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)) ≤
        (discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₂ / r₂ +
          (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₁ / r₁ :=
      fun k ↦ Real.young_inequality_of_nonneg (hf k) (hg k) hr_conj.symm
    have hsum_maj : Summable (fun k : ℤ ↦
        (discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₂ / r₂ +
          (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)) ^ r₁ / r₁) :=
      (hf_r₂.div_const r₂).add (hg_r₁.div_const r₁)
    have hsum_fg : Summable (fun k : ℤ ↦
        (discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)) *
          (discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2))) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hf k) (hg k)) hyoung hsum_maj
    exact hsum_fg.const_smul (K ^ q)
  have hsum_riesz : Summable (fun k : ℤ ↦ discreteIntRieszPotential α y k ^ q * ω k ^ q) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
        (Real.rpow_nonneg (hω.nonneg k) q))
      hpt hprod_sum
  refine ⟨hsum_riesz, ?_⟩
  let f : ℤ → ℝ := fun k ↦ discreteIntFractionalMaximal (α + ε) y k ^ (q / 2) * ω k ^ (q / 2)
  let g : ℤ → ℝ := fun k ↦ discreteIntFractionalMaximal (α - ε) y k ^ (q / 2) * ω k ^ (q / 2)
  have hf_nonneg : ∀ k : ℤ, 0 ≤ f k := fun k ↦
    mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
      (Real.rpow_nonneg (hω.nonneg k) _)
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := fun k ↦
    mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
      (Real.rpow_nonneg (hω.nonneg k) _)
  set Splus : ℝ := ∑' k : ℤ, discreteIntFractionalMaximal (α + ε) y k ^ qPlus * ω k ^ qPlus
  set Sminus : ℝ := ∑' k : ℤ, discreteIntFractionalMaximal (α - ε) y k ^ qMinus * ω k ^ qMinus
  have hhol_fin : ∀ F : Finset ℤ,
      ∑ k ∈ F, discreteIntRieszPotential α y k ^ q * ω k ^ q ≤
        K ^ q * (Splus ^ (1 / r₁) * Sminus ^ (1 / r₂)) := by
    intro F
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg F hr_conj
      (fun k _ ↦ hf_nonneg k) (fun k _ ↦ hg_nonneg k)
    have h2 : ∑ k ∈ F, f k ^ r₁ ≤ Splus := by
      have heq : ∑ k ∈ F, f k ^ r₁ =
          ∑ k ∈ F, discreteIntFractionalMaximal (α + ε) y k ^ qPlus * ω k ^ qPlus := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [f]
        rw [Real.mul_rpow (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
            (Real.rpow_nonneg (hω.nonneg k) _),
          ← Real.rpow_mul (discreteIntFractionalMaximal_nonneg _ _ _),
          ← Real.rpow_mul (hω.nonneg k)]
        have hexp : q / 2 * r₁ = qPlus := by dsimp [r₁]; field_simp [hq_pos.ne']
        rw [hexp]
      rw [heq]
      exact hsum_plus.sum_le_tsum F fun k _ ↦ mul_nonneg
        (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
    have h3 : ∑ k ∈ F, g k ^ r₂ ≤ Sminus := by
      have heq : ∑ k ∈ F, g k ^ r₂ =
          ∑ k ∈ F, discreteIntFractionalMaximal (α - ε) y k ^ qMinus * ω k ^ qMinus := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [g]
        rw [Real.mul_rpow (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
            (Real.rpow_nonneg (hω.nonneg k) _),
          ← Real.rpow_mul (discreteIntFractionalMaximal_nonneg _ _ _),
          ← Real.rpow_mul (hω.nonneg k)]
        have hexp : q / 2 * r₂ = qMinus := by dsimp [r₂]; field_simp [hq_pos.ne']
        rw [hexp]
      rw [heq]
      exact hsum_minus.sum_le_tsum F fun k _ ↦ mul_nonneg
        (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
    have hp1' := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nonneg k) r₁) h2
      (one_div_nonneg.mpr hr_conj.pos.le)
    have hp2' := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hg_nonneg k) r₂) h3
      (one_div_nonneg.mpr hr_conj.symm.pos.le)
    calc ∑ k ∈ F, discreteIntRieszPotential α y k ^ q * ω k ^ q
        ≤ ∑ k ∈ F, K ^ q * (g k * f k) := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = K ^ q * ∑ k ∈ F, f k * g k := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ K ^ q * ((∑ k ∈ F, f k ^ r₁) ^ (1 / r₁) * (∑ k ∈ F, g k ^ r₂) ^ (1 / r₂)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK_pos.le q)
      _ ≤ K ^ q * (Splus ^ (1 / r₁) * Sminus ^ (1 / r₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp1' hp2'
            (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hg_nonneg k) r₂) _)
            (Real.rpow_nonneg (tsum_nonneg fun k ↦ mul_nonneg
              (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
              (Real.rpow_nonneg (hω.nonneg k) _)) _))
            (Real.rpow_nonneg hK_pos.le q)
  have htsum_bd : ∑' k : ℤ, discreteIntRieszPotential α y k ^ q * ω k ^ q ≤
      K ^ q * (Splus ^ (1 / r₁) * Sminus ^ (1 / r₂)) :=
    hsum_riesz.tsum_le_of_sum_le hhol_fin
  have hrpow_bd := Real.rpow_le_rpow
    (tsum_nonneg fun k ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
      (Real.rpow_nonneg (hω.nonneg k) q))
    htsum_bd (one_div_nonneg.mpr hq_pos.le)
  have hSplus_nonneg : 0 ≤ Splus :=
    tsum_nonneg fun k ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
      (Real.rpow_nonneg (hω.nonneg k) _)
  have hSminus_nonneg : 0 ≤ Sminus :=
    tsum_nonneg fun k ↦ mul_nonneg
      (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg _ _ _) _)
      (Real.rpow_nonneg (hω.nonneg k) _)
  rw [Real.mul_rpow (Real.rpow_nonneg hK_pos.le q)
      (mul_nonneg (Real.rpow_nonneg hSplus_nonneg _) (Real.rpow_nonneg hSminus_nonneg _)),
    ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hSplus_nonneg _) (Real.rpow_nonneg hSminus_nonneg _),
    ← Real.rpow_mul hSplus_nonneg, ← Real.rpow_mul hSminus_nonneg] at hrpow_bd
  have hexp1 : 1 / r₁ * (1 / q) = (1 / qPlus) * ((1 : ℝ) / 2) := by
    dsimp [r₁]; field_simp [hq_pos.ne', hqPlus_pos.ne']
  have hexp2 : 1 / r₂ * (1 / q) = (1 / qMinus) * ((1 : ℝ) / 2) := by
    dsimp [r₂]; field_simp [hq_pos.ne', hqMinus_pos.ne']
  rw [hexp1, hexp2, Real.rpow_mul hSplus_nonneg, Real.rpow_mul hSminus_nonneg] at hrpow_bd
  have hsub1 : (Splus ^ (1 / qPlus)) ^ ((1 : ℝ) / 2) ≤
      (Cplus * (∑' i : ℤ, |y i| ^ p * ω i ^ p) ^ (1 / p)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hSplus_nonneg _) hbound_plus (by positivity)
  have hsub2 : (Sminus ^ (1 / qMinus)) ^ ((1 : ℝ) / 2) ≤
      (Cminus * (∑' i : ℤ, |y i| ^ p * ω i ^ p) ^ (1 / p)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hSminus_nonneg _) hbound_minus (by positivity)
  set Np : ℝ := (∑ i ∈ discreteSymmInterval 0 M, |x i| ^ p * ω i ^ p) ^ (1 / p)
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p)) _
  have hhalf : Np ^ ((1 : ℝ) / 2) * Np ^ ((1 : ℝ) / 2) = Np := by
    rw [← Real.rpow_add' hNp_nonneg (by norm_num), show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num,
      Real.rpow_one]
  have hRHS_eq : K * ((Cplus * Np) ^ ((1 : ℝ) / 2) * (Cminus * Np) ^ ((1 : ℝ) / 2)) = C * Np := by
    rw [Real.mul_rpow hCplus.le hNp_nonneg, Real.mul_rpow hCminus.le hNp_nonneg]
    dsimp [C]
    rw [Real.mul_rpow hCplus.le hCminus.le]
    calc K * (Cplus ^ ((1 : ℝ) / 2) * Np ^ ((1 : ℝ) / 2) *
          (Cminus ^ ((1 : ℝ) / 2) * Np ^ ((1 : ℝ) / 2)))
        = K * (Cplus ^ ((1 : ℝ) / 2) * Cminus ^ ((1 : ℝ) / 2)) *
            (Np ^ ((1 : ℝ) / 2) * Np ^ ((1 : ℝ) / 2)) := by ring
      _ = K * (Cplus ^ ((1 : ℝ) / 2) * Cminus ^ ((1 : ℝ) / 2)) * Np := by rw [hhalf]
  have hy_rhs_nonneg : 0 ≤ (∑' i : ℤ, |y i| ^ p * ω i ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (tsum_nonneg fun i ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg i) p)) _
  calc (∑' k : ℤ, discreteIntRieszPotential α y k ^ q * ω k ^ q) ^ (1 / q)
      ≤ K * ((Splus ^ (1 / qPlus)) ^ ((1 : ℝ) / 2) * (Sminus ^ (1 / qMinus)) ^ ((1 : ℝ) / 2)) :=
        hrpow_bd
    _ ≤ K * ((Cplus * (∑' i : ℤ, |y i| ^ p * ω i ^ p) ^ (1 / p)) ^ ((1 : ℝ) / 2) *
          (Cminus * (∑' i : ℤ, |y i| ^ p * ω i ^ p) ^ (1 / p)) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsub1 hsub2
          (Real.rpow_nonneg (Real.rpow_nonneg hSminus_nonneg _) _)
          (Real.rpow_nonneg (mul_nonneg hCplus.le hy_rhs_nonneg) _)) hK_pos.le
    _ = C * Np := by rw [hy_norm_eq]; exact hRHS_eq

private lemma discreteIntRieszPotential_trunc_mono {α : ℝ} (x : ℤ → ℝ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (k : ℤ) :
    discreteIntRieszPotential α
        (fun i ↦ if i ∈ discreteSymmInterval 0 M₁ then |x i| else 0) k ≤
      discreteIntRieszPotential α
        (fun i ↦ if i ∈ discreteSymmInterval 0 M₂ then |x i| else 0) k := by
  rw [discreteIntRieszPotential_def, discreteIntRieszPotential_def]
  refine (summable_of_ne_finset_zero (s := discreteSymmInterval 0 M₁) fun i hi ↦ by
    split_ifs <;> simp).tsum_le_tsum (fun i ↦ ?_)
    (summable_of_ne_finset_zero (s := discreteSymmInterval 0 M₂) fun i hi ↦ by
      split_ifs <;> simp)
  split_ifs with h h1 h2 h2
  · exact le_rfl
  · exact le_rfl
  · exfalso; apply h2; rw [mem_discreteSymmInterval] at h1 ⊢; omega
  · exact div_le_div_of_nonneg_right (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_rfl

private lemma summable_discreteIntRieszPotential_trunc_finset_abs {α : ℝ}
    {x : ℤ → ℝ} {k : ℤ} {C : ℝ}
    (hbd : ∀ M : ℕ, discreteIntRieszPotential α
      (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ≤ C) :
    Summable (fun i : ℤ ↦ if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
  refine summable_of_sum_le (c := C) (fun i ↦ by
    split_ifs <;>
      [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
    fun F ↦ ?_
  let M : ℕ := F.sup (fun i ↦ i.natAbs)
  have hFM : F ⊆ discreteSymmInterval 0 M := fun i hiF ↦ by
    rw [mem_discreteSymmInterval_iff_abs, sub_zero]
    have hle : i.natAbs ≤ M := Finset.le_sup (f := fun j ↦ j.natAbs) hiF
    have habs : ((i.natAbs : ℤ)) = |i| := (Int.abs_eq_natAbs i).symm
    omega
  have hsub :
      ∑ i ∈ F, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤
        ∑ i ∈ discreteSymmInterval 0 M,
          (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFM fun i _ _ ↦ by
      split_ifs <;>
        [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have heq :
      ∑ i ∈ discreteSymmInterval 0 M,
        (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) =
      discreteIntRieszPotential α
        (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k := by
    rw [discreteIntRieszPotential_def,
      tsum_eq_sum (s := discreteSymmInterval 0 M) (fun i hi ↦ by split_ifs <;> simp)]
    exact Finset.sum_congr rfl fun i hi ↦ by split_ifs <;> simp
  exact hsub.trans (heq ▸ hbd M)

private lemma discreteIntRieszPotential_abs_le_tsum {α : ℝ} (x : ℤ → ℝ) (k : ℤ) :
    |discreteIntRieszPotential α x k| ≤
      ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
  by_cases hsum : Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α))
  · rw [discreteIntRieszPotential_def]
    have hnorm : Summable (fun i : ℤ ↦
        ‖if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)‖) := by
      refine hsum.abs.congr fun i ↦ ?_
      split_ifs with h
      · simp
      · simp [abs_div]
    have hle := norm_tsum_le_tsum_norm hnorm
    refine hle.trans_eq (tsum_congr fun i ↦ ?_)
    split_ifs with h
    · simp
    · simp only [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) (1 - α))]
  · rw [discreteIntRieszPotential_def, tsum_eq_zero_of_not_summable hsum, abs_zero]
    exact tsum_nonneg fun i ↦ by
      split_ifs <;>
        [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

private lemma summable_discreteIntRieszPotential_of_trunc_bound {α : ℝ}
    {x : ℤ → ℝ} {k : ℤ} (hsum : Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) :
    Summable (fun i : ℤ ↦ if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
  refine hsum.of_norm_bounded (g := fun i : ℤ ↦
      if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) fun i ↦ ?_
  split_ifs with h
  · simp
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- **Weighted strong-type `(p, q)` boundedness of `I_α`**: for `0 < α < 1`, `1 < p < 1 / α`,
`1 / q = 1 / p - α`, and `ω ∈ A(p, q)`, any `x ∈ ℓ^p_{ω^p}(ℤ)` has `I_α x` absolutely convergent
at every `k ∈ ℤ` and satisfies `‖I_α x‖_{ℓ^q_{ω^q}} ≤ C ‖x‖_{ℓ^p_{ω^p}}`. -/
theorem discreteIntRieszPotential_strong_pq {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ x : ℤ → ℝ, Summable (fun k ↦ |x k| ^ p * ω k ^ p) →
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
      Summable (fun k ↦ |discreteIntRieszPotential α x k| ^ q * ω k ^ q) ∧
      (∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * ω k ^ q) ^ (1 / q) ≤
        C * (∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p_gt : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
  have hq_pos : 0 < q := one_div_pos.mp (by linarith)
  obtain ⟨C, hC, htrunc⟩ := trunc_finset_discreteIntRieszPotential_strong_pq hα0 hp1 hpα hq hA
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  let Sx : ℝ := ∑' k : ℤ, |x k| ^ p * ω k ^ p
  have hSx_nonneg : 0 ≤ Sx := tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg k) p)
  have hM_bound : ∀ M : ℕ,
      Summable (fun k : ℤ ↦ discreteIntRieszPotential α
        (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q) ∧
      (∑' k : ℤ, discreteIntRieszPotential α
          (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q) ^ (1 / q) ≤
        C * Sx ^ (1 / p) := by
    intro M
    obtain ⟨hsm, hbm⟩ := htrunc M x
    refine ⟨hsm, hbm.trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p))
      (hx.sum_le_tsum (discreteSymmInterval 0 M) fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p))
      (one_div_nonneg.mpr hp0.le)) hC.le
  have hpt_bd : ∀ k : ℤ, ∀ M : ℕ,
      discreteIntRieszPotential α (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ≤
        (C * Sx ^ (1 / p)) / ω k := by
    intro k M
    obtain ⟨hsm, hbm⟩ := hM_bound M
    have hsingle : discreteIntRieszPotential α
          (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q ≤
        ∑' m : ℤ, discreteIntRieszPotential α
          (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) m ^ q * ω m ^ q :=
      hsm.le_tsum k fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M _) q)
        (Real.rpow_nonneg (hω.nonneg _) q)
    have hrpow := Real.rpow_le_rpow (mul_nonneg
      (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
      (Real.rpow_nonneg (hω.nonneg k) q)) hsingle (one_div_nonneg.mpr hq_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
        (Real.rpow_nonneg (hω.nonneg k) q),
      ← Real.rpow_mul (discreteIntRieszPotential_trunc_nonneg x M k),
      ← Real.rpow_mul (hω.nonneg k), mul_one_div_cancel hq_pos.ne',
      Real.rpow_one, Real.rpow_one] at hrpow
    exact (le_div_iff₀ (hω.pos k)).mpr (hrpow.trans hbm)
  have hconv : ∀ k : ℤ,
      Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)) := fun k ↦
    summable_discreteIntRieszPotential_of_trunc_bound
      (summable_discreteIntRieszPotential_trunc_finset_abs (hpt_bd k))
  refine ⟨hconv, ?_⟩
  have hfin_F : ∀ F : Finset ℤ,
      ∑ k ∈ F, |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤ (C * Sx ^ (1 / p)) ^ q := by
    intro F
    have hF_bd : ∀ M : ℕ,
        ∑ k ∈ F, discreteIntRieszPotential α
            (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q ≤
          (C * Sx ^ (1 / p)) ^ q := by
      intro M
      obtain ⟨hsm, hbm⟩ := hM_bound M
      have htsum_nonneg : 0 ≤ ∑' k : ℤ, discreteIntRieszPotential α
          (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q :=
        tsum_nonneg fun k ↦ mul_nonneg
          (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
          (Real.rpow_nonneg (hω.nonneg k) q)
      have hsum_le : ∑ k ∈ F, discreteIntRieszPotential α
            (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q ≤
          ∑' k : ℤ, discreteIntRieszPotential α
            (fun i ↦ if i ∈ discreteSymmInterval 0 M then |x i| else 0) k ^ q * ω k ^ q :=
        hsm.sum_le_tsum F fun k _ ↦ mul_nonneg
          (Real.rpow_nonneg (discreteIntRieszPotential_trunc_nonneg x M k) q)
          (Real.rpow_nonneg (hω.nonneg k) q)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg htsum_nonneg _) hbm hq_pos.le
      rw [← Real.rpow_mul htsum_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
      exact hsum_le.trans hpow
    have hpt_le_sup : ∀ k ∈ F, ∀ δ > 0, ∃ M_k : ℕ,
        |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤
          discreteIntRieszPotential α
            (fun i ↦ if i ∈ discreteSymmInterval 0 M_k then |x i| else 0) k ^ q * ω k ^ q + δ := by
      intro k _ δ hδ
      have hsum_abs_k := summable_discreteIntRieszPotential_trunc_finset_abs (hpt_bd k)
      set L : ℝ := ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ q * ω k ^ q) L :=
        (Real.continuousAt_rpow_const _ _ (Or.inr hq_pos.le)).mul continuousAt_const
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨η, hη, hη_bd⟩ := hcont δ hδ
      have hfin := Metric.tendsto_nhds.1 hsum_abs_k.hasSum η hη
      obtain ⟨G, hG⟩ := hfin.exists
      let M_k : ℕ := G.sup (fun i ↦ i.natAbs)
      refine ⟨M_k, ?_⟩
      have hGM : G ⊆ discreteSymmInterval 0 M_k := fun i hiG ↦ by
        rw [mem_discreteSymmInterval_iff_abs, sub_zero]
        have hle : i.natAbs ≤ M_k := Finset.le_sup (f := fun j ↦ j.natAbs) hiG
        have habs : ((i.natAbs : ℤ)) = |i| := (Int.abs_eq_natAbs i).symm
        omega
      let S_M : ℝ :=
        discreteIntRieszPotential α (fun i ↦ if i ∈ discreteSymmInterval 0 M_k then |x i| else 0) k
      have hS_eq : S_M = ∑ i ∈ discreteSymmInterval 0 M_k,
          (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
        dsimp [S_M]
        rw [discreteIntRieszPotential_def,
          tsum_eq_sum (s := discreteSymmInterval 0 M_k) (fun i hi ↦ by split_ifs <;> simp)]
        exact Finset.sum_congr rfl fun i hi ↦ by split_ifs <;> simp
      have hG_le_S :
          ∑ i ∈ G, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤ S_M := by
        rw [hS_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hGM fun i _ _ ↦ by
          split_ifs <;>
            [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have hS_le_L : S_M ≤ L := by
        rw [hS_eq]
        exact hsum_abs_k.sum_le_tsum _ fun i _ ↦ by
          split_ifs <;>
            [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      rw [Real.dist_eq] at hG
      have hdist_S : dist S_M L < η := by
        rw [Real.dist_eq, abs_lt]
        have hle := abs_lt.mp hG
        constructor <;> linarith
      have hpow_close := hη_bd hdist_S
      rw [Real.dist_eq, abs_lt] at hpow_close
      have habs_le_L : |discreteIntRieszPotential α x k| ≤ L :=
        discreteIntRieszPotential_abs_le_tsum x k
      have hpow_le : |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤ L ^ q * ω k ^ q :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) habs_le_L hq_pos.le)
          (Real.rpow_nonneg (hω.nonneg k) q)
      linarith
    have hsum_eps : ∀ ε > 0, ∑ k ∈ F, |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤
        (C * Sx ^ (1 / p)) ^ q + ε := by
      intro ε hε
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · simp only [Finset.sum_empty]
        positivity
      have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
      have hδ : 0 < ε / (F.card : ℝ) := div_pos hε hcard_pos
      have hex : ∀ k : ℤ, ∃ M_k : ℕ, k ∈ F →
          |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤
            discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 M_k then |x i| else 0) k ^ q * ω k ^ q +
              ε / (F.card : ℝ) := by
        intro k
        by_cases hk : k ∈ F
        · obtain ⟨M_k, hM_k⟩ := hpt_le_sup k hk (ε / (F.card : ℝ)) hδ
          exact ⟨M_k, fun _ ↦ hM_k⟩
        · exact ⟨0, fun h ↦ absurd h hk⟩
      choose Mf hMf using hex
      let M₀ : ℕ := F.sup Mf
      have hmono : ∀ k ∈ F,
          discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 (Mf k) then |x i| else 0) k ^ q * ω k ^ q ≤
            discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 M₀ then |x i| else 0) k ^ q * ω k ^ q := by
        intro k hk
        refine mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (discreteIntRieszPotential_trunc_nonneg x (Mf k) k)
            (discreteIntRieszPotential_trunc_mono x (Finset.le_sup hk) k) hq_pos.le)
          (Real.rpow_nonneg (hω.nonneg k) q)
      calc ∑ k ∈ F, |discreteIntRieszPotential α x k| ^ q * ω k ^ q
          ≤ ∑ k ∈ F, (discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 (Mf k) then |x i| else 0) k ^ q * ω k ^ q +
              ε / (F.card : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ hMf k hk
        _ = (∑ k ∈ F, discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 (Mf k) then |x i| else 0) k ^ q * ω k ^ q) +
              (F.card : ℝ) * (ε / (F.card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ k ∈ F, discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 (Mf k) then |x i| else 0) k ^ q * ω k ^ q) +
              ε := by rw [mul_div_cancel₀ _ hcard_pos.ne']
        _ ≤ (∑ k ∈ F, discreteIntRieszPotential α
              (fun i ↦ if i ∈ discreteSymmInterval 0 M₀ then |x i| else 0) k ^ q * ω k ^ q) +
              ε := add_le_add (Finset.sum_le_sum hmono) le_rfl
        _ ≤ (C * Sx ^ (1 / p)) ^ q + ε := add_le_add (hF_bd M₀) le_rfl
    exact le_of_forall_pos_le_add hsum_eps
  have hsumm_out : Summable (fun k ↦ |discreteIntRieszPotential α x k| ^ q * ω k ^ q) :=
    summable_of_sum_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (hω.nonneg k) q))
      hfin_F
  refine ⟨hsumm_out, ?_⟩
  have htsum_le : ∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * ω k ^ q ≤
      (C * Sx ^ (1 / p)) ^ q := hsumm_out.tsum_le_of_sum_le hfin_F
  have hrpow := Real.rpow_le_rpow (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (hω.nonneg k) q))
    htsum_le (one_div_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul (mul_nonneg hC.le (Real.rpow_nonneg hSx_nonneg _)),
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow

/-- **Weighted strong-type `(p, q)` boundedness of `I_α` in `MemDiscreteWeightedLp` /
`discreteWeightedLpNorm` form**: for `0 < α < 1`, `1 < p < 1 / α`, `1 / q = 1 / p - α`, and
`ω ∈ A(p, q)`, any `x ∈ ℓ^p_{ω^p}(ℤ)` satisfies `I_α x ∈ ℓ^q_{ω^q}(ℤ)` and
`‖I_α x‖_{ℓ^q_{ω^q}} ≤ C ‖x‖_{ℓ^p_{ω^p}}`. -/
theorem discreteIntRieszPotential_real_strong_pq {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ x : ℤ → ℝ, MemDiscreteWeightedLp p (fun k ↦ ω k ^ p) x →
      (∀ k : ℤ, Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
      MemDiscreteWeightedLp q (fun k ↦ ω k ^ q) (discreteIntRieszPotential α x) ∧
      discreteWeightedLpNorm q (fun k ↦ ω k ^ q) (discreteIntRieszPotential α x) ≤
        C * discreteWeightedLpNorm p (fun k ↦ ω k ^ p) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p_gt : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
  have hq_pos : 0 < q := one_div_pos.mp (by linarith)
  obtain ⟨C, hC, hbound⟩ := discreteIntRieszPotential_strong_pq hα0 hp1 hpα hq hω hA
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx_nonneg : ∀ k : ℤ, 0 ≤ |x k| ^ p * ω k ^ p := fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg k) p)
  have hx_lt_top : (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)) < ⊤ := by
    rw [memDiscreteWeightedLp_def, discreteWeightedLpENorm_def] at hx
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hx.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hx_summ : Summable (fun k : ℤ ↦ |x k| ^ p * ω k ^ p) := by
    refine (ENNReal.summable_toReal hx_lt_top.ne).congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (hx_nonneg k)
  obtain ⟨hconv, hsumm_q, hnorm_q⟩ := hbound x hx_summ
  have hLHS_nonneg : ∀ k : ℤ, 0 ≤ |discreteIntRieszPotential α x k| ^ q * ω k ^ q := fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (hω.nonneg k) q)
  have hLHS_eq :
      discreteWeightedLpENorm q (fun k ↦ ω k ^ q) (discreteIntRieszPotential α x) =
        ENNReal.ofReal
          ((∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * ω k ^ q) ^ (1 / q)) := by
    rw [discreteWeightedLpENorm_def, ← ENNReal.ofReal_tsum_of_nonneg hLHS_nonneg hsumm_q,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hLHS_nonneg) (one_div_nonneg.mpr hq_pos.le)]
  have hRHS_eq :
      discreteWeightedLpNorm p (fun k ↦ ω k ^ p) x =
        (∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p) := by
    rw [discreteWeightedLpNorm_def, discreteWeightedLpENorm_def,
      ← ENNReal.ofReal_tsum_of_nonneg hx_nonneg hx_summ,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hx_nonneg) (one_div_nonneg.mpr hp0.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (tsum_nonneg hx_nonneg) _)]
  refine ⟨hconv, ?_, ?_⟩
  · rw [memDiscreteWeightedLp_def, hLHS_eq]
    exact ENNReal.ofReal_lt_top
  · rw [discreteWeightedLpNorm_def, hLHS_eq,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (tsum_nonneg hLHS_nonneg) _), hRHS_eq]
    exact hnorm_q

end

end MeasureTheory

