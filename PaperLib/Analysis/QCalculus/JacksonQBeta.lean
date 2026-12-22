module

public import PaperLib.Analysis.QCalculus.ThreeTermTransform
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Lagrange

/-!
# Jackson $q$-Beta Two-Series ${}_2\phi_1(q)$ Identities

This module develops Jackson's confluent and three-parameter two-series ${}_2\phi_1(q)$ $q$-beta
identities:

1. **Confluent Jackson $q$-beta two-series identity** (`summable_jackson_qBeta_confluent_left`,
   `summable_jackson_qBeta_confluent_right`, `tsum_jackson_qBeta_confluent`) over arbitrary complete
   normed fields, via double-series Fubini and Jacobi's triple product.
2. **General three-parameter Jackson $q$-beta two-series identity**
   (`summable_jackson_qBeta_two_series_left`, `summable_jackson_qBeta_two_series_right`,
   `tsum_jackson_qBeta_two_series`) over $\mathbb{R}$, proved via Lagrange interpolation at
   $(a q^{k + 1})^{-1}, (c q^{k + 1})^{-1}$, Tannery dominated convergence, and Heine's third
   transformation (`QCalculus.tsum_heine_third_poleFree`).
3. **Non-vacuity boundary witness** (`QCalculus.tsum_jackson_qBeta_two_series_witness`) at
   $(a, b, c, q) = (1, 0, -1, 1 / 2)$.

## Main declarations

* `QCalculus.summable_jackson_qBeta_confluent_left`,
  `QCalculus.summable_jackson_qBeta_confluent_right`, `QCalculus.tsum_jackson_qBeta_confluent`.
* `QCalculus.summable_jackson_qBeta_two_series_left`,
  `QCalculus.summable_jackson_qBeta_two_series_right`, `QCalculus.tsum_jackson_qBeta_two_series`.
* `QCalculus.tsum_jackson_qBeta_two_series_witness`.

## References

* Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, arXiv:2106.03284
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

private lemma choose_two_succ' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

/-! ### Confluent Jackson $q$-beta two-series identity -/

section Confluent

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_norm_pow_div_qPochhammer_mul {q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : qPochhammerInf w q ≠ 0) :
    Summable fun n : ℕ ↦ ‖q ^ n / (qPochhammer q q n * qPochhammer w q n)‖ := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let B_w : ℝ := (1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖)) / ‖qPochhammerInf w q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (B_q * B_w))
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow]
  have h1 := norm_inv_qPochhammer_le hq hq_inf n
  have h2 := norm_inv_qPochhammer_le hq hw n
  have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
  calc _ = (‖(qPochhammer q q n)⁻¹‖ * ‖(qPochhammer w q n)⁻¹‖) * ‖q‖ ^ n := by ring
    _ ≤ (B_q * B_w) * ‖q‖ ^ n := by gcongr

/-- Summability of the first series in the confluent Jackson $q$-beta identity. -/
theorem summable_jackson_qBeta_confluent_left {q σ : 𝕜}
    (hq : ‖q‖ < 1) (hσ_inv : qPochhammerInf σ⁻¹ q ≠ 0) :
    Summable fun n : ℕ ↦ q ^ n / (qPochhammer q q n * qPochhammer (q / σ) q n) := by
  have hqσ : qPochhammerInf (q / σ) q ≠ 0 := by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq σ⁻¹
    rw [inv_mul_eq_div] at hshift
    exact right_ne_zero_of_mul (hshift ▸ hσ_inv)
  exact (summable_norm_pow_div_qPochhammer_mul hq hqσ).of_norm

/-- Summability of the second series in the confluent Jackson $q$-beta identity. -/
theorem summable_jackson_qBeta_confluent_right {q σ : 𝕜}
    (hq : ‖q‖ < 1) (hσ : qPochhammerInf σ q ≠ 0) :
    Summable fun n : ℕ ↦ q ^ n / (qPochhammer q q n * qPochhammer (σ * q) q n) := by
  have hσq := right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_mul_shift hq σ ▸ hσ)
  exact (summable_norm_pow_div_qPochhammer_mul hq hσq).of_norm

private lemma qPochhammerInf_mul_tsum_pow_div {q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : qPochhammerInf w q ≠ 0) :
    qPochhammerInf w q * (∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer w q n)) =
      (qPochhammerInf q q)⁻¹ * ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k := by
  let G : ℕ → ℕ → 𝕜 := fun n k ↦
    (q ^ n / qPochhammer q q n) *
      ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k / qPochhammer q q k) * q ^ (n * k)
  have hG_sum : Summable (Function.uncurry G) := by
    have h1 : Summable fun n : ℕ ↦ ‖q ^ n / qPochhammer q q n‖ := by
      refine (summable_norm_pow_div_qPochhammer_mul (w := 0) hq (by simp)).congr fun n ↦ ?_
      simp
    have hprod := h1.mul_of_nonneg (summable_norm_euler_qPochhammerInf hq w)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, G]
    have hqnk : ‖q ^ (p.1 * p.2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) hqnk
  calc qPochhammerInf w q * (∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer w q n))
      = ∑' n : ℕ, ∑' k : ℕ, G n k := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        have hwn := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hw n
        have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w n
        have hterm : qPochhammerInf w q * (q ^ n / (qPochhammer q q n * qPochhammer w q n)) =
            (q ^ n / qPochhammer q q n) * qPochhammerInf (w * q ^ n) q := by
          rw [hsplit]; field_simp [hwn]
        rw [hterm, ← tsum_euler_qPochhammerInf hq (w * q ^ n), ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [G]; rw [mul_pow, ← pow_mul]; ring
    _ = ∑' k : ℕ, ∑' n : ℕ, G n k := hG_sum.tsum_comm.symm
    _ = (qPochhammerInf q q)⁻¹ * ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k := by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        have hqk1 : ‖q ^ (k + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
        have hqk1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqk1
        have hqk_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq k
        have hq_split : qPochhammerInf q q =
            qPochhammer q q k * qPochhammerInf (q ^ (k + 1)) q := by
          simpa only [← pow_succ' q k] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
        have hinner : (∑' n : ℕ, G n k) =
            ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k / qPochhammer q q k) *
              (1 / qPochhammerInf (q ^ (k + 1)) q) := by
          rw [← tsum_inv_qPochhammer_mul_pow hq hqk1, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          dsimp only [G]
          have hp : q ^ n * q ^ (n * k) = (q ^ (k + 1)) ^ n := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          rw [← hp]; ring
        rw [hinner, hq_split]; field_simp [hqk_ne, hqk1_inf]

private def negNatSumPosEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ -(k : ℤ)) (fun k ↦ (k : ℤ) + 1)
  invFun n := if 0 < n then Sum.inr (n - 1).toNat else Sum.inl (-n).toNat
  left_inv x := by rcases x with k | k <;> simp
  right_inv n := by dsimp; split_ifs <;> simp <;> omega

private lemma int_tri_neg_nat (k : ℕ) :
    (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 = ((k.choose 2 + k : ℕ) : ℤ) := by
  have h2 : 2 * (k.choose 2 + k) = k * (k + 1) := by
    have hch : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    cases k with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel] at hch; nlinarith
  have hz : (-(k : ℤ)) * (-(k : ℤ) - 1) = 2 * ((k.choose 2 + k : ℕ) : ℤ) := by
    have h2z : ((2 * (k.choose 2 + k) : ℕ) : ℤ) = ((k * (k + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h2
    push_cast at h2z ⊢; linarith
  rw [hz, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma int_tri_succ_nat (k : ℕ) :
    ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2 = ((k.choose 2 + k : ℕ) : ℤ) := by
  have h := int_tri_neg_nat k
  have heq : ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) = (-(k : ℤ)) * (-(k : ℤ) - 1) := by ring
  rw [heq, h]

/-- **Confluent Jackson $q$-beta two-series identity** over any complete normed field `𝕜`:
for `‖q‖ < 1`, `σ ≠ 0`, `(σ; q)_∞ ≠ 0`, and `(σ⁻¹; q)_∞ ≠ 0`,
$(\sigma; q)_\infty^{-1} \sum_{n=0}^\infty \frac{q^n}{(q; q)_n (q / \sigma; q)_n} +
(\sigma^{-1}; q)_\infty^{-1} \sum_{n=0}^\infty \frac{q^n}{(q; q)_n (\sigma q; q)_n} = 1$. -/
theorem tsum_jackson_qBeta_confluent {q σ : 𝕜}
    (hq : ‖q‖ < 1) (hσ0 : σ ≠ 0)
    (hσ : qPochhammerInf σ q ≠ 0) (hσ_inv : qPochhammerInf σ⁻¹ q ≠ 0) :
    (qPochhammerInf σ q)⁻¹ *
        (∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer (q / σ) q n)) +
      (qPochhammerInf σ⁻¹ q)⁻¹ *
        (∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer (σ * q) q n)) = 1 := by
  have hshift_σ := TauCeti.qPochhammerInf_eq_mul_shift hq σ
  have hshift_inv := TauCeti.qPochhammerInf_eq_mul_shift hq σ⁻¹
  rw [inv_mul_eq_div] at hshift_inv
  have hσq : qPochhammerInf (σ * q) q ≠ 0 := right_ne_zero_of_mul (hshift_σ ▸ hσ)
  have hqσ : qPochhammerInf (q / σ) q ≠ 0 := right_ne_zero_of_mul (hshift_inv ▸ hσ_inv)
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have htheta_rel : qPochhammerInf σ q * qPochhammerInf (q / σ) q =
      -σ * qPochhammerInf σ⁻¹ q * qPochhammerInf (σ * q) q := by
    rw [hshift_σ, hshift_inv]
    have h1 : 1 - σ = -σ * (1 - σ⁻¹) := by field_simp [hσ0]; ring
    rw [h1]; ring
  set S₁ := ∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer (q / σ) q n)
  set S₂ := ∑' n : ℕ, q ^ n / (qPochhammer q q n * qPochhammer (σ * q) q n)
  have hF₁ := qPochhammerInf_mul_tsum_pow_div hq hqσ
  have hF₂ := qPochhammerInf_mul_tsum_pow_div hq hσq
  let J : ℤ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * σ ^ n
  have hJ_sum : Summable J := (summable_norm_jacobi_triple_product hq hσ0).of_norm
  have hJ_comp : Summable (fun x : ℕ ⊕ ℕ ↦ J (negNatSumPosEquiv x)) :=
    negNatSumPosEquiv.summable_iff.mpr hJ_sum
  have hJ_inl : Summable fun k : ℕ ↦ J (negNatSumPosEquiv (Sum.inl k)) :=
    hJ_comp.comp_injective Sum.inl_injective
  have hJ_inr : Summable fun k : ℕ ↦ J (negNatSumPosEquiv (Sum.inr k)) :=
    hJ_comp.comp_injective Sum.inr_injective
  let gNeg : ℕ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (q / σ) ^ k
  let gPos : ℕ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (σ * q) ^ k
  have hNeg_eq : ∀ k : ℕ, J (negNatSumPosEquiv (Sum.inl k)) = gNeg k := fun k ↦ by
    dsimp only [J, negNatSumPosEquiv, Equiv.coe_fn_mk, Sum.elim_inl, gNeg]
    have hneg1 : (-1 : 𝕜) ^ (-(k : ℤ)) = (-1 : 𝕜) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hneg1, int_tri_neg_nat k, zpow_natCast, pow_add q, zpow_neg, zpow_natCast, div_pow]; ring
  have hPos_eq : ∀ k : ℕ, J (negNatSumPosEquiv (Sum.inr k)) = (-σ) * gPos k := fun k ↦ by
    dsimp only [J, negNatSumPosEquiv, Equiv.coe_fn_mk, Sum.elim_inr, gPos]
    have hpos1 : (-1 : 𝕜) ^ ((k : ℤ) + 1) = -((-1 : 𝕜) ^ k) := by
      rw [← Nat.cast_succ, zpow_natCast, pow_succ]; ring
    rw [hpos1, int_tri_succ_nat k, zpow_natCast, pow_add q, ← Nat.cast_succ, zpow_natCast,
      pow_succ σ k, mul_pow]; ring
  have hsplit_J : (∑' n : ℤ, J n) = (∑' k : ℕ, gNeg k) + (-σ) * ∑' k : ℕ, gPos k := by
    have hcomp_sum : (∑' x : ℕ ⊕ ℕ, J (negNatSumPosEquiv x)) =
        (∑' k : ℕ, J (negNatSumPosEquiv (Sum.inl k))) +
          ∑' k : ℕ, J (negNatSumPosEquiv (Sum.inr k)) :=
      Summable.tsum_sum hJ_inl hJ_inr
    rw [← negNatSumPosEquiv.tsum_eq J, hcomp_sum, tsum_congr hNeg_eq, tsum_congr hPos_eq,
      tsum_mul_left]
  have hjtp : (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, J n) =
      qPochhammerInf σ q * qPochhammerInf (q / σ) q := by
    dsimp only [J]; rw [tsum_jacobi_triple_product hq hσ0]
    field_simp [hq_inf]
  have hcomb : qPochhammerInf (q / σ) q * S₁ + (-σ) * (qPochhammerInf (σ * q) q * S₂) =
      qPochhammerInf σ q * qPochhammerInf (q / σ) q := by
    rw [hF₁, hF₂, ← hjtp, hsplit_J]; ring
  refine mul_left_cancel₀ (mul_ne_zero hσ hqσ) ?_
  rw [mul_one, mul_add]
  have h1 : qPochhammerInf σ q * qPochhammerInf (q / σ) q * ((qPochhammerInf σ q)⁻¹ * S₁) =
      qPochhammerInf (q / σ) q * S₁ := by field_simp [hσ]
  have h2 : qPochhammerInf σ q * qPochhammerInf (q / σ) q * ((qPochhammerInf σ⁻¹ q)⁻¹ * S₂) =
      -σ * (qPochhammerInf (σ * q) q * S₂) := by
    rw [htheta_rel]; field_simp [hσ_inv]
  rw [h1, h2]; exact hcomb

end Confluent

/-! ### General three-parameter Jackson $q$-beta two-series identity -/

section GeneralTwoSeries

private lemma sum_lagrange_eval_zero {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : ι → F} (hw_inj : Function.Injective w) (hw0 : ∀ i, w i ≠ 0)
    {P : Polynomial F} (hdeg : P.degree < Fintype.card ι) :
    (∑ i : ι, P.eval (w i) / (∏ j ∈ Finset.univ.erase i, (1 - w i / w j))) = P.eval 0 := by
  have hinj : Set.InjOn w ↑(Finset.univ : Finset ι) := hw_inj.injOn
  have hcard : P.degree < (Finset.univ : Finset ι).card := by simpa using hdeg
  have hP := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hcard (f := P))
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hP
  rw [hP]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : w i ≠ w j := hw_inj.ne (Finset.ne_of_mem_erase hj).symm
  have hwj : w j ≠ 0 := hw0 j
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  field_simp [sub_ne_zero.mpr hij, hwj]; ring

private lemma degree_prod_one_sub_C_mul_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (s : Finset ℕ) (f : ℕ → R) :
    (∏ m ∈ s, (1 - Polynomial.C (f m) * Polynomial.X)).degree ≤ (s.card : WithBot ℕ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.prod_insert hm, Finset.card_insert_of_notMem hm, Nat.cast_add, Nat.cast_one,
      add_comm (s.card : WithBot ℕ) 1]
    refine (Polynomial.degree_mul_le _ _).trans (add_le_add ?_ ih)
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.degree_one]; exact zero_le_one
    · exact Polynomial.degree_C_mul_X_le (f m)

private noncomputable def qBetaNodes (a c q : ℝ) (N : ℕ) :
    Fin (N + 1) ⊕ Fin (N + 1) → ℝ
  | Sum.inl k => (a * q ^ (k.val + 1))⁻¹
  | Sum.inr k => (c * q ^ (k.val + 1))⁻¹

private noncomputable def qBetaPoly (u v q : ℝ) (N : ℕ) : Polynomial ℝ :=
  (∏ m ∈ Finset.range (N + 1), (1 - Polynomial.C (u * q ^ (m + 2)) * Polynomial.X)) *
    (∏ m ∈ Finset.range N, (1 - Polynomial.C (v * q ^ (m + 2)) * Polynomial.X))

private lemma qBetaNodes_ne_zero {a c q : ℝ} (hac : a * c < 0) (hq0 : 0 < q) (N : ℕ)
    (i : Fin (N + 1) ⊕ Fin (N + 1)) : qBetaNodes a c q N i ≠ 0 := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hac
  rcases i with k | k <;> simp [qBetaNodes, ha0, hc0, hq0.ne']

private lemma qBetaNodes_injective {a c q : ℝ} (hac : a * c < 0) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) : Function.Injective (qBetaNodes a c q N) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hac
  rintro (k₁ | k₁) (k₂ | k₂) h <;> simp only [qBetaNodes, inv_inj] at h
  · have hpow := mul_left_cancel₀ ha0 h
    exact congrArg Sum.inl (Fin.ext (Nat.succ.inj ((pow_right_strictAnti₀ hq0 hq1).injective hpow)))
  · exfalso
    have hmul : a ^ 2 * q ^ (k₁.val + 1) = (a * c) * q ^ (k₂.val + 1) := by linear_combination a * h
    have hpos : 0 < a ^ 2 * q ^ (k₁.val + 1) := mul_pos (sq_pos_of_ne_zero ha0) (pow_pos hq0 _)
    have hneg : (a * c) * q ^ (k₂.val + 1) < 0 := mul_neg_of_neg_of_pos hac (pow_pos hq0 _)
    linarith
  · exfalso
    have hmul : c ^ 2 * q ^ (k₁.val + 1) = (a * c) * q ^ (k₂.val + 1) := by linear_combination c * h
    have hpos : 0 < c ^ 2 * q ^ (k₁.val + 1) := mul_pos (sq_pos_of_ne_zero hc0) (pow_pos hq0 _)
    have hneg : (a * c) * q ^ (k₂.val + 1) < 0 := mul_neg_of_neg_of_pos hac (pow_pos hq0 _)
    linarith
  · have hpow := mul_left_cancel₀ hc0 h
    exact congrArg Sum.inr (Fin.ext (Nat.succ.inj ((pow_right_strictAnti₀ hq0 hq1).injective hpow)))

private lemma prod_univ_fin_erase {M : Type*} [CommMonoid M] {N : ℕ}
    (k : Fin (N + 1)) (g : ℕ → M) :
    (∏ m ∈ (Finset.univ : Finset (Fin (N + 1))).erase k, g m.val) =
      (∏ m ∈ Finset.range k.val, g m) *
        ∏ r ∈ Finset.range (N - k.val), g (k.val + 1 + r) := by
  have hbij1 : (∏ m ∈ ((Finset.univ : Finset (Fin (N + 1))).erase k).filter (fun m ↦ m.val < k.val),
      g m.val) = ∏ m ∈ Finset.range k.val, g m :=
    Finset.prod_nbij (fun m ↦ m.val)
      (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ by
        have hjk : j < k.val := Finset.mem_range.mp hj
        refine ⟨⟨j, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ (ne_of_lt hjk (congrArg Fin.val h)).elim,
            Finset.mem_univ _⟩, hjk⟩), rfl⟩)
      (fun _ _ ↦ rfl)
  have hbij2 : (∏ m ∈ ((Finset.univ : Finset (Fin (N +
      1))).erase k).filter (fun m ↦ ¬ m.val < k.val),
      g m.val) = ∏ r ∈ Finset.range (N - k.val), g (k.val + 1 + r) := by
    symm
    refine Finset.prod_nbij'
      (fun r ↦ if hr : r < N - k.val then ⟨k.val + 1 + r, by omega⟩ else k)
      (fun m ↦ m.val - (k.val + 1)) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      have hr' : r < N - k.val := Finset.mem_range.mp hr
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        hr', ↓reduceDIte]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have hne : m.val ≠ k.val := fun h ↦ hm.1 (Fin.ext h)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · intro r hr
      have hr' : r < N - k.val := Finset.mem_range.mp hr
      simp only [hr', ↓reduceDIte]; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have hne : m.val ≠ k.val := fun h ↦ hm.1 (Fin.ext h)
      have hlt : m.val - (k.val + 1) < N - k.val := by omega
      simp only [hlt, ↓reduceDIte]; ext; dsimp; omega
    · intro r hr
      have hr' : r < N - k.val := Finset.mem_range.mp hr
      simp only [hr', ↓reduceDIte]
  rw [← hbij1, ← hbij2, Finset.prod_filter_mul_prod_filter_not]

private lemma prod_one_sub_eval_head {u v q : ℝ} (hu : u ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (∏ m ∈ Finset.range k, (1 - v * q ^ (m + 2) * (u * q ^ (k + 1))⁻¹)) =
      (q ^ (k.choose 2))⁻¹ * ∏ i ∈ Finset.range k, (q ^ i - v * u⁻¹) := by
  rw [← Finset.prod_range_reflect _ k]
  calc (∏ i ∈ Finset.range k,
          (1 - v * q ^ (k - 1 - i + 2) * (u * q ^ (k + 1))⁻¹))
      = ∏ i ∈ Finset.range k, ((q ^ i)⁻¹ * (q ^ i - v * u⁻¹)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hqpow : q ^ (k + 1) = q ^ (k - 1 - i + 2) * q ^ i := by
          rw [← pow_add]; congr 1; omega
        rw [hqpow]; field_simp [hu, hq, pow_ne_zero i hq, pow_ne_zero (k - 1 - i + 2) hq]
    _ = (∏ i ∈ Finset.range k, (q ^ i)⁻¹) * ∏ i ∈ Finset.range k, (q ^ i - v * u⁻¹) :=
        Finset.prod_mul_distrib
    _ = (q ^ (k.choose 2))⁻¹ * ∏ i ∈ Finset.range k, (q ^ i - v * u⁻¹) := by
        congr 1; induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ih, choose_two_succ', pow_add, mul_inv]

private lemma prod_one_sub_eval_tail {u v q : ℝ} (hu : u ≠ 0) (hq : q ≠ 0) (k r : ℕ) :
    (∏ j ∈ Finset.range r, (1 - v * q ^ (k + j + 2) * (u * q ^ (k + 1))⁻¹)) =
      qPochhammer (v * u⁻¹ * q) q r := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hqpow : q ^ (k + j + 2) = q ^ (k + 1) * q * q ^ j := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hqpow]; field_simp [hu, hq, pow_ne_zero (k + 1) hq]

private lemma prod_one_sub_ratio_head {u v q : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    (∏ m ∈ Finset.range k, (1 - (u * q ^ (k + 1))⁻¹ / (v * q ^ (m + 1))⁻¹)) =
      ((-1 : ℝ) ^ k * (v * u⁻¹) ^ k * (q ^ ((k + 1).choose 2))⁻¹) *
        ∏ i ∈ Finset.range k, (1 - (u * v⁻¹ * q) * q ^ i) := by
  rw [← Finset.prod_range_reflect _ k]
  calc (∏ i ∈ Finset.range k,
          (1 - (u * q ^ (k + 1))⁻¹ / (v * q ^ (k - 1 - i + 1))⁻¹))
      = ∏ i ∈ Finset.range k, (-(v * u⁻¹ * (q ^ (i + 1))⁻¹) * (1 - (u * v⁻¹ * q) * q ^ i)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hqpow : q ^ (k + 1) = q ^ (k - 1 - i + 1) * q ^ (i + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hqpow]
        field_simp [hu, hv, hq, pow_ne_zero (k - 1 - i + 1) hq, pow_ne_zero (i + 1) hq]; ring
    _ = (∏ i ∈ Finset.range k, (-(v * u⁻¹ * (q ^ (i + 1))⁻¹))) *
          ∏ i ∈ Finset.range k, (1 - (u * v⁻¹ * q) * q ^ i) := Finset.prod_mul_distrib
    _ = _ := by
        congr 1; induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ih, choose_two_succ' (m + 1), pow_add, mul_inv,
            pow_succ (-1 : ℝ) m, pow_succ (v * u⁻¹) m]
          ring

private lemma prod_one_sub_ratio_tail {u v q : ℝ} (hu : u ≠ 0) (hq : q ≠ 0) (k r : ℕ) :
    (∏ j ∈ Finset.range r, (1 - (u * q ^ (k + 1))⁻¹ / (v * q ^ (k + 1 + j + 1))⁻¹)) =
      qPochhammer (v * u⁻¹ * q) q r := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hqpow : q ^ (k + 1 + j + 1) = q ^ (k + 1) * q * q ^ j := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hqpow]; field_simp [hu, hq, pow_ne_zero (k + 1) hq]

private lemma prod_one_sub_ratio_cross {u v q : ℝ} (hu : u ≠ 0) (hq : q ≠ 0)
    {k N : ℕ} (hkN : k ≤ N) :
    (∏ m ∈ Finset.range (N + 1), (1 - (u * q ^ (k + 1))⁻¹ / (v * q ^ (m + 1))⁻¹)) =
      (q ^ ((k + 1).choose 2))⁻¹ * (∏ i ∈ Finset.range (k + 1), (q ^ i - v * u⁻¹)) *
        qPochhammer (v * u⁻¹ * q) q (N - k) := by
  rw [show N + 1 = (k + 1) + (N - k) by omega, Finset.prod_range_add]
  congr 1
  · rw [← Finset.prod_range_reflect _ (k + 1)]
    calc (∏ i ∈ Finset.range (k + 1),
            (1 - (u * q ^ (k + 1))⁻¹ / (v * q ^ (k + 1 - 1 - i + 1))⁻¹))
        = ∏ i ∈ Finset.range (k + 1), ((q ^ i)⁻¹ * (q ^ i - v * u⁻¹)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have hqpow : q ^ (k + 1) = q ^ (k + 1 - 1 - i + 1) * q ^ i := by
            rw [← pow_add]; congr 1; omega
          rw [hqpow]; field_simp [hu, hq, pow_ne_zero i hq,
            pow_ne_zero (k + 1 - 1 - i + 1) hq]
      _ = (∏ i ∈ Finset.range (k + 1), (q ^ i)⁻¹) *
            ∏ i ∈ Finset.range (k + 1), (q ^ i - v * u⁻¹) := Finset.prod_mul_distrib
      _ = _ := by
          congr 1; clear hkN; induction k with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ, ih, choose_two_succ' (m + 1), pow_add, mul_inv,
              pow_add, mul_inv, pow_one]
            ring
  · rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hqpow : q ^ (k + 1 + j + 1) = q ^ (k + 1) * q * q ^ j := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hqpow]; field_simp [hu, hq, pow_ne_zero (k + 1) hq]

private lemma lagrange_term_inl_eq {a b c q : ℝ} (hac : a * c < 0) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (k : Fin (N + 1)) :
    (qBetaPoly (a * c) (a * b) q N).eval (qBetaNodes a c q N (Sum.inl k)) /
        (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inl k),
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N j)) =
      (qPochhammer (b * q) q (N - k.val) * qPochhammer (c * q) q (N - k.val + 1) /
          (qPochhammer q q (N - k.val) * qPochhammer (a⁻¹ * c) q (N - k.val + 1))) *
        (((∏ i ∈ Finset.range k.val, (a * q - a * c⁻¹ * q * q ^ i)) *
            (∏ i ∈ Finset.range k.val, (a * b * c⁻¹ * q - a * c⁻¹ * q * q ^ i)) /
          (qPochhammer q q k.val * qPochhammer (a * c⁻¹ * q) q k.val)) *
          (q / (a * c⁻¹ * q)) ^ k.val) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hac
  have hq_ne : q ≠ 0 := hq0.ne'
  set kv := k.val
  have hkvN : kv ≤ N := Nat.le_of_lt_succ k.isLt
  have hnum1 : (∏ m ∈ Finset.range (N + 1),
      (1 - (a * c) * q ^ (m + 2) * (a * q ^ (kv + 1))⁻¹)) =
      (q ^ (kv.choose 2))⁻¹ * (∏ i ∈ Finset.range kv, (q ^ i - c)) *
        qPochhammer (c * q) q (N - kv + 1) := by
    rw [show N + 1 = kv + (N - kv + 1) by omega, Finset.prod_range_add]
    congr 1
    · rw [prod_one_sub_eval_head ha0 hq_ne kv]
      have hc_eq : c = a * c * a⁻¹ := by field_simp [ha0]
      conv_rhs => rw [hc_eq]
    · have htail := prod_one_sub_eval_tail (u := a) (v := a * c) ha0 hq_ne kv (N - kv + 1)
      rw [show (a * c) * a⁻¹ * q = c * q by field_simp [ha0]] at htail
      exact htail
  have hnum2 : (∏ m ∈ Finset.range N,
      (1 - (a * b) * q ^ (m + 2) * (a * q ^ (kv + 1))⁻¹)) =
      (q ^ (kv.choose 2))⁻¹ * (∏ i ∈ Finset.range kv, (q ^ i - b)) *
        qPochhammer (b * q) q (N - kv) := by
    rw [show N = kv + (N - kv) by omega, Finset.prod_range_add]
    congr 1
    · rw [prod_one_sub_eval_head ha0 hq_ne kv]
      have hb_eq : b = a * b * a⁻¹ := by field_simp [ha0]
      conv_rhs => rw [hb_eq]
    · have htail := prod_one_sub_eval_tail (u := a) (v := a * b) ha0 hq_ne kv (N - kv)
      rw [show (a * b) * a⁻¹ * q = b * q by field_simp [ha0]] at htail
      rwa [Nat.add_sub_cancel_left]
  have herase :
      ((Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inl k)) =
        ((Finset.univ : Finset (Fin (N + 1))).erase k).image Sum.inl ∪
          (Finset.univ : Finset (Fin (N + 1))).image Sum.inr := by
    ext j; rcases j with j | j <;> simp
  have hdisj : Disjoint (((Finset.univ : Finset (Fin (N + 1))).erase k).image Sum.inl)
      ((Finset.univ : Finset (Fin (N + 1))).image Sum.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hden_inl :
      (∏ j ∈ (Finset.univ : Finset (Fin (N + 1))).erase k,
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N (Sum.inl j))) =
        ((-1 : ℝ) ^ kv * (q ^ ((kv + 1).choose 2))⁻¹ * qPochhammer q q kv) *
          qPochhammer q q (N - kv) := by
    change (∏ j ∈ (Finset.univ : Finset (Fin (N + 1))).erase k,
        (1 - (a * q ^ (kv + 1))⁻¹ / (a * q ^ (j.val + 1))⁻¹)) = _
    rw [prod_univ_fin_erase k (fun m ↦ 1 - (a * q ^ (kv + 1))⁻¹ / (a * q ^ (m + 1))⁻¹)]
    congr 1
    · have hh := prod_one_sub_ratio_head ha0 ha0 hq_ne kv
      rw [mul_inv_cancel₀ ha0, one_pow, mul_one, one_mul, ← TauCeti.qPochhammer_def] at hh
      exact hh
    · have ht := prod_one_sub_ratio_tail (u := a) (v := a) ha0 hq_ne kv (N - kv)
      rwa [mul_inv_cancel₀ ha0, one_mul] at ht
  have hden_inr :
      (∏ j : Fin (N + 1),
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N (Sum.inr j))) =
        (q ^ ((kv + 1).choose 2))⁻¹ * (∏ i ∈ Finset.range (kv + 1), (q ^ i - a⁻¹ * c)) *
          qPochhammer (a⁻¹ * c * q) q (N - kv) := by
    change (∏ j : Fin (N + 1),
        (1 - (a * q ^ (kv + 1))⁻¹ / (c * q ^ (j.val + 1))⁻¹)) = _
    rw [Fin.prod_univ_eq_prod_range (fun m ↦ 1 - (a * q ^ (kv + 1))⁻¹ / (c * q ^ (m + 1))⁻¹)
      (N + 1)]
    have hcr := prod_one_sub_ratio_cross (u := a) (v := c) ha0 hq_ne hkvN
    rwa [mul_comm c a⁻¹] at hcr
  have hrev_ic :
      (∏ i ∈ Finset.range (kv + 1), (q ^ i - a⁻¹ * c)) =
        (1 - a⁻¹ * c) * (-a⁻¹ * c) ^ kv * qPochhammer (a * c⁻¹ * q) q kv := by
    rw [Finset.prod_range_succ', pow_zero, mul_comm _ (1 - a⁻¹ * c), mul_assoc]
    congr 1; rw [TauCeti.qPochhammer_def]
    induction kv with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ (-a⁻¹ * c) m,
        pow_succ' q m]
      have hfac : q * q ^ m - a⁻¹ * c = (-a⁻¹ * c) * (1 - a * c⁻¹ * q * q ^ m) := by
        field_simp [ha0, hc0]; ring
      rw [hfac]; ring
  have hprod_c : (∏ i ∈ Finset.range kv, (a * q - a * c⁻¹ * q * q ^ i)) =
      (-a * c⁻¹ * q) ^ kv * ∏ i ∈ Finset.range kv, (q ^ i - c) := by
    induction kv with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ (-a * c⁻¹ * q) m]
      have hfac : a * q - a * c⁻¹ * q * q ^ m = (-a * c⁻¹ * q) * (q ^ m - c) := by
        field_simp [hc0]; ring
      rw [hfac]; ring
  have hprod_b : (∏ i ∈ Finset.range kv, (a * b * c⁻¹ * q - a * c⁻¹ * q * q ^ i)) =
      (-a * c⁻¹ * q) ^ kv * ∏ i ∈ Finset.range kv, (q ^ i - b) := by
    induction kv with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ (-a * c⁻¹ * q) m]
      have hfac : a * b * c⁻¹ * q - a * c⁻¹ * q * q ^ m = (-a * c⁻¹ * q) * (q ^ m - b) := by
        field_simp [hc0]; ring
      rw [hfac]; ring
  have hden_prod :
      (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inl k),
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N j)) =
        (∏ j ∈ (Finset.univ : Finset (Fin (N + 1))).erase k,
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N (Sum.inl j))) *
        (∏ j : Fin (N + 1),
          (1 - qBetaNodes a c q N (Sum.inl k) / qBetaNodes a c q N (Sum.inr j))) := by
    rw [herase, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  have haic_ne : ∀ m, qPochhammer (a⁻¹ * c) q m ≠ 0 := fun m ↦ by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun i _ h ↦ ?_
    have h1 : a⁻¹ * c < 0 := by
      have h2 : a⁻¹ * c = (a * c) / a ^ 2 := by field_simp [ha0]
      rw [h2]; exact div_neg_of_neg_of_pos hac (sq_pos_of_ne_zero ha0)
    have hneg : a⁻¹ * c * q ^ i < 0 := mul_neg_of_neg_of_pos h1 (pow_pos hq0 i)
    linarith
  have haci_ne : ∀ m, qPochhammer (a * c⁻¹ * q) q m ≠ 0 := fun m ↦ by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun i _ h ↦ ?_
    have h1 : a * c⁻¹ < 0 := by
      have h2 : a * c⁻¹ = (a * c) / c ^ 2 := by field_simp [hc0]
      rw [h2]; exact div_neg_of_neg_of_pos hac (sq_pos_of_ne_zero hc0)
    have hneg : a * c⁻¹ * q * q ^ i < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hq0) (pow_pos hq0 i)
    linarith
  have hq_ne_poch : ∀ m, qPochhammer q q m ≠ 0 :=
    fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0.le]) m
  have haic_split : (1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv) =
      qPochhammer (a⁻¹ * c) q (N - kv + 1) :=
    (TauCeti.qPochhammer_succ' (a⁻¹ * c) q (N - kv)).symm
  have hch_eq : q ^ ((kv + 1).choose 2) = q ^ (kv.choose 2) * q ^ kv := by
    rw [choose_two_succ', pow_add]
  have hq_pow_ne : q ^ (kv.choose 2) ≠ 0 := pow_ne_zero _ hq_ne
  rw [hden_prod, hden_inl, hden_inr, hrev_ic, qBetaPoly, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [qBetaNodes, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [hnum1, hnum2, hprod_c, hprod_b, hch_eq, ← haic_split]
  have hpow_neg : (-1 : ℝ) ^ kv * (-a⁻¹ * c) ^ kv = (a⁻¹ * c) ^ kv := by
    rw [← mul_pow]; congr 1; ring
  have hpow_rhs : (-a * c⁻¹ * q) ^ kv * (-a * c⁻¹ * q) ^ kv * (q / (a * c⁻¹ * q)) ^ kv =
      (a * c⁻¹) ^ kv * q ^ (2 * kv) := by
    have hb1 : (-a * c⁻¹ * q) * (-a * c⁻¹ * q) * (q / (a * c⁻¹ * q)) = (a * c⁻¹) * q ^ 2 := by
      field_simp [ha0, hc0, hq_ne]
    rw [← mul_pow, ← mul_pow, hb1, mul_pow, ← pow_mul, mul_comm 2 kv]
  have h1aic_ne : 1 - a⁻¹ * c ≠ 0 := by simpa using haic_ne 1
  have htail_aic_ne := right_ne_zero_of_mul (haic_split.symm ▸ haic_ne (N - kv + 1))
  have hq2kv : (q ^ kv) ^ 2 = q ^ (2 * kv) := by rw [← pow_mul, mul_comm kv 2]
  set P_num := (∏ i ∈ Finset.range kv, (q ^ i - c)) * qPochhammer (c * q) q (N - kv + 1) *
    ((∏ i ∈ Finset.range kv, (q ^ i - b)) * qPochhammer (b * q) q (N - kv))
  have hL : (P_num / ((q ^ kv.choose 2) ^ 2)) /
        (((-1 : ℝ) ^ kv * (q ^ (kv.choose 2) * q ^ kv)⁻¹ * qPochhammer q q kv *
            qPochhammer q q (N - kv)) *
          ((q ^ (kv.choose 2) * q ^ kv)⁻¹ *
            ((1 - a⁻¹ * c) * (-a⁻¹ * c) ^ kv * qPochhammer (a * c⁻¹ * q) q kv) *
            qPochhammer (a⁻¹ * c * q) q (N - kv))) =
      P_num * q ^ (2 * kv) * (a * c⁻¹) ^ kv /
        (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
          qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) := by
    have hpow_inv : ((-1 : ℝ) ^ kv * (-a⁻¹ * c) ^ kv) * (a * c⁻¹) ^ kv = 1 := by
      rw [hpow_neg, ← mul_pow, show a⁻¹ * c * (a * c⁻¹) = 1 by field_simp [ha0, hc0], one_pow]
    have hpow_inv_ne : (-1 : ℝ) ^ kv * (-a⁻¹ * c) ^ kv ≠ 0 := by
      rw [hpow_neg]; exact pow_ne_zero kv (mul_ne_zero (inv_ne_zero ha0) hc0)
    have hq2_ne : (q ^ kv.choose 2) ^ 2 ≠ 0 := pow_ne_zero 2 hq_pow_ne
    have hqkv_ne : q ^ kv ≠ 0 := pow_ne_zero kv hq_ne
    have hq2kv_ne : q ^ (2 * kv) ≠ 0 := pow_ne_zero (2 * kv) hq_ne
    have hden_prod_ne : qPochhammer q q (N - kv) *
        ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
        qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hq_ne_poch (N - kv))
        (mul_ne_zero h1aic_ne htail_aic_ne)) (hq_ne_poch kv)) (haci_ne kv)
    have hD_ne : (-1 : ℝ) ^ kv * (q ^ (kv.choose 2) * q ^ kv)⁻¹ * qPochhammer q q kv *
        qPochhammer q q (N - kv) * ((q ^ (kv.choose 2) * q ^ kv)⁻¹ *
          ((1 - a⁻¹ * c) * (-a⁻¹ * c) ^ kv * qPochhammer (a * c⁻¹ * q) q kv) *
          qPochhammer (a⁻¹ * c * q) q (N - kv)) ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1 | h1
        · rcases mul_eq_zero.mp h1 with h1 | h1
          · rcases mul_eq_zero.mp h1 with h1 | h1
            · exact pow_ne_zero kv (by norm_num) h1
            · exact inv_ne_zero (mul_ne_zero hq_pow_ne hqkv_ne) h1
          · exact hq_ne_poch kv h1
        · exact hq_ne_poch (N - kv) h1
      · rcases mul_eq_zero.mp h2 with h2 | h2
        · rcases mul_eq_zero.mp h2 with h2 | h2
          · exact inv_ne_zero (mul_ne_zero hq_pow_ne hqkv_ne) h2
          · rcases mul_eq_zero.mp h2 with h2 | h2
            · rcases mul_eq_zero.mp h2 with h2 | h2
              · exact h1aic_ne h2
              · exact pow_ne_zero kv (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha0)) hc0) h2
            · exact haci_ne kv h2
        · exact htail_aic_ne h2
    rw [div_eq_div_iff hD_ne hden_prod_ne]
    have hmul_inv_L : (P_num / ((q ^ kv.choose 2) ^ 2)) *
          (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
            qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) *
          ((q ^ kv.choose 2) ^ 2 * q ^ (2 * kv)) =
        P_num * q ^ (2 * kv) *
          (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
            qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) := by
      field_simp [hq2_ne]
    have hmul_inv_R : (P_num * q ^ (2 * kv) * (a * c⁻¹) ^ kv) *
          (((-1 : ℝ) ^ kv * (q ^ (kv.choose 2) * q ^ kv)⁻¹ * qPochhammer q q kv *
              qPochhammer q q (N - kv)) *
            ((q ^ (kv.choose 2) * q ^ kv)⁻¹ *
              ((1 - a⁻¹ * c) * (-a⁻¹ * c) ^ kv * qPochhammer (a * c⁻¹ * q) q kv) *
              qPochhammer (a⁻¹ * c * q) q (N - kv))) *
          ((q ^ kv.choose 2) ^ 2 * q ^ (2 * kv)) =
        P_num * q ^ (2 * kv) *
          (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
            qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) := by
      have hq_cancel : (q ^ (kv.choose 2) * q ^ kv)⁻¹ * (q ^ (kv.choose 2) * q ^ kv)⁻¹ *
          ((q ^ kv.choose 2) ^ 2 * q ^ (2 * kv)) = 1 := by
        rw [← hq2kv]; field_simp [hq_pow_ne, hqkv_ne]
      calc _ = P_num * q ^ (2 * kv) *
              (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
                qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) *
              (((-1 : ℝ) ^ kv * (-a⁻¹ * c) ^ kv) * (a * c⁻¹) ^ kv) *
              ((q ^ (kv.choose 2) * q ^ kv)⁻¹ * (q ^ (kv.choose 2) * q ^ kv)⁻¹ *
                ((q ^ kv.choose 2) ^ 2 * q ^ (2 * kv))) := by ring
        _ = _ := by rw [hpow_inv, hq_cancel, mul_one, mul_one]
    exact mul_right_cancel₀ (mul_ne_zero hq2_ne hq2kv_ne) (hmul_inv_L.trans hmul_inv_R.symm)
  have hR : (qPochhammer (b * q) q (N - kv) * qPochhammer (c * q) q (N - kv + 1) /
          (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)))) *
        (((-a * c⁻¹ * q) ^ kv * (∏ i ∈ Finset.range kv, (q ^ i - c)) *
            ((-a * c⁻¹ * q) ^ kv * (∏ i ∈ Finset.range kv, (q ^ i - b))) /
          (qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv)) *
          (q / (a * c⁻¹ * q)) ^ kv) =
      P_num * q ^ (2 * kv) * (a * c⁻¹) ^ kv /
        (qPochhammer q q (N - kv) * ((1 - a⁻¹ * c) * qPochhammer (a⁻¹ * c * q) q (N - kv)) *
          qPochhammer q q kv * qPochhammer (a * c⁻¹ * q) q kv) := by
    dsimp only [P_num]
    rw [div_mul_eq_mul_div (((-a * c⁻¹ * q) ^ kv * _) * _), div_mul_div_comm]
    congr 1
    · calc (qPochhammer (b * q) q (N - kv) * qPochhammer (c * q) q (N - kv + 1)) *
              (((-a * c⁻¹ * q) ^ kv * (∏ i ∈ Finset.range kv, (q ^ i - c)) *
                ((-a * c⁻¹ * q) ^ kv * (∏ i ∈ Finset.range kv, (q ^ i - b)))) *
                (q / (a * c⁻¹ * q)) ^ kv)
          = ((∏ i ∈ Finset.range kv, (q ^ i - c)) * qPochhammer (c * q) q (N - kv + 1) *
              ((∏ i ∈ Finset.range kv, (q ^ i - b)) * qPochhammer (b * q) q (N - kv))) *
            ((-a * c⁻¹ * q) ^ kv * (-a * c⁻¹ * q) ^ kv * (q / (a * c⁻¹ * q)) ^ kv) := by ring
        _ = _ := by rw [hpow_rhs]; ring
    · ring
  calc _ = (P_num / ((q ^ kv.choose 2) ^ 2)) /
          (((-1 : ℝ) ^ kv * (q ^ (kv.choose 2) * q ^ kv)⁻¹ * qPochhammer q q kv *
              qPochhammer q q (N - kv)) *
            ((q ^ (kv.choose 2) * q ^ kv)⁻¹ *
              ((1 - a⁻¹ * c) * (-a⁻¹ * c) ^ kv * qPochhammer (a * c⁻¹ * q) q kv) *
              qPochhammer (a⁻¹ * c * q) q (N - kv))) := by dsimp only [P_num]; ring
    _ = _ := hL.trans hR.symm

private lemma lagrange_term_inr_eq {a b c q : ℝ} (hac : a * c < 0) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (k : Fin (N + 1)) :
    (qBetaPoly (a * c) (a * b) q N).eval (qBetaNodes a c q N (Sum.inr k)) /
        (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inr k),
          (1 - qBetaNodes a c q N (Sum.inr k) / qBetaNodes a c q N j)) =
      (qPochhammer (a * q) q (N - k.val + 1) * qPochhammer (a * b * c⁻¹ * q) q (N - k.val) /
          (qPochhammer q q (N - k.val) * qPochhammer (a * c⁻¹) q (N - k.val + 1))) *
        (((∏ i ∈ Finset.range k.val, (b * q - a⁻¹ * c * q * q ^ i)) *
            (∏ i ∈ Finset.range k.val, (c * q - a⁻¹ * c * q * q ^ i)) /
          (qPochhammer q q k.val * qPochhammer (a⁻¹ * c * q) q k.val)) *
          (q / (a⁻¹ * c * q)) ^ k.val) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hac
  have hca : c * a < 0 := by rwa [mul_comm]
  have hsym := lagrange_term_inl_eq (a := c) (b := a * b * c⁻¹) (c := a) hca hq0 hq1 N k
  have hpoly : qBetaPoly (c * a) (c * (a * b * c⁻¹)) q N = qBetaPoly (a * c) (a * b) q N := by
    rw [mul_comm c a, show c * (a * b * c⁻¹) = a * b by field_simp [hc0]]
  have hden :
      (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inl k),
          (1 - qBetaNodes c a q N (Sum.inl k) / qBetaNodes c a q N j)) =
        ∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inr k),
          (1 - qBetaNodes a c q N (Sum.inr k) / qBetaNodes a c q N j) := by
    refine Finset.prod_nbij Sum.swap
      (fun j hj ↦ by rcases j with j | j <;> simp_all)
      (fun j₁ _ j₂ _ h ↦ by
        rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂ <;> simp_all [Sum.swap])
      (fun j hj ↦ ⟨Sum.swap j, by rcases j with j | j <;> simp_all, by simp⟩)
      (fun j _ ↦ by rcases j with j | j <;> rfl)
  change Polynomial.eval (qBetaNodes a c q N (Sum.inr k)) (qBetaPoly (a * c) (a * b) q N) /
      (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inr k),
        (1 - qBetaNodes a c q N (Sum.inr k) / qBetaNodes a c q N j)) = _
  rw [← hpoly, ← hden]
  change Polynomial.eval (qBetaNodes c a q N (Sum.inl k))
        (qBetaPoly (c * a) (c * (a * b * c⁻¹)) q N) /
      (∏ j ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))).erase (Sum.inl k),
        (1 - qBetaNodes c a q N (Sum.inl k) / qBetaNodes c a q N j)) = _
  rw [hsym]
  have h3 : c * (a * b * c⁻¹) * a⁻¹ * q = b * q := by field_simp [ha0, hc0]
  have h4 : c * a⁻¹ * q = a⁻¹ * c * q := by ring
  have h5 : c⁻¹ * a = a * c⁻¹ := by ring
  rw [h5, h4]
  have h6 : (∏ i ∈ Finset.range k.val, (c * (a * b * c⁻¹) * a⁻¹ * q - a⁻¹ * c * q * q ^ i)) =
      ∏ i ∈ Finset.range k.val, (b * q - a⁻¹ * c * q * q ^ i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [h3]
  rw [h6,
    mul_comm (qPochhammer (a * b * c⁻¹ * q) q (N - k.val)) (qPochhammer (a * q) q (N - k.val + 1)),
    mul_comm (∏ i ∈ Finset.range k.val, (c * q - a⁻¹ * c * q * q ^ i))
      (∏ i ∈ Finset.range k.val, (b * q - a⁻¹ * c * q * q ^ i))]

/-- Summability of the first ${}_2\phi_1(q)$ series in Jackson's three-parameter $q$-beta
two-series identity. -/
theorem summable_jackson_qBeta_two_series_left {a b c q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hc : c < 0) :
    Summable fun n : ℕ ↦
      q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hC : ∀ k : ℕ, qPochhammer (a * c⁻¹ * q) q k ≠ 0 := fun k ↦ by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun i _ h ↦ ?_
    have hneg : a * c⁻¹ * q * q ^ i < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha0 (inv_lt_zero.mpr hc)) hq0)
        (pow_pos hq0 i)
    linarith
  exact (summable_heine_third_poleFree_lhs (a * q) (a * b * c⁻¹ * q) hq hq hC).congr fun n ↦ by
    ring

/-- Summability of the second ${}_2\phi_1(q)$ series in Jackson's three-parameter $q$-beta
two-series identity. -/
theorem summable_jackson_qBeta_two_series_right {a b c q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hc : c < 0) :
    Summable fun n : ℕ ↦
      q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hC : ∀ k : ℕ, qPochhammer (a⁻¹ * c * q) q k ≠ 0 := fun k ↦ by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun i _ h ↦ ?_
    have hneg : a⁻¹ * c * q * q ^ i < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr ha0) hc) hq0)
        (pow_pos hq0 i)
    linarith
  exact (summable_heine_third_poleFree_lhs (b * q) (c * q) hq hq hC).congr fun n ↦ by
    ring

private lemma qPochhammerInf_ne_zero_of_neg_real {u q : ℝ} (hu : u < 0) (hq0 : 0 < q)
    (hq1 : q < 1) : qPochhammerInf u q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero (by rwa [Real.norm_of_nonneg hq0.le]) fun k h ↦ by
    have : u * q ^ k < 0 := mul_neg_of_neg_of_pos hu (pow_pos hq0 k)
    linarith

private lemma qPochhammer_ratio_bound_real {x y q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hy : qPochhammerInf y q ≠ 0) :
    ∃ M > (0 : ℝ), ∀ m : ℕ, ‖qPochhammer x q m / qPochhammer y q m‖ ≤ M := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hlim := (TauCeti.tendsto_qPochhammer hq x).div (TauCeti.tendsto_qPochhammer hq y) hy
  set L := qPochhammerInf x q / qPochhammerInf y q
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds L one_pos))
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun m ↦ ‖qPochhammer x q m / qPochhammer y q m‖
  refine ⟨max M₀ (‖L‖ + 1) + 1, by positivity, fun m ↦ ?_⟩
  by_cases hm : m < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖qPochhammer x q j / qPochhammer y q j‖)
      (Finset.mem_range.mpr hm), le_max_left M₀ (‖L‖ + 1)]
  · have hb := hN m (by omega); rw [dist_eq_norm] at hb
    change ‖qPochhammer x q m / qPochhammer y q m - L‖ < 1 at hb
    have h1 := norm_le_norm_sub_add (qPochhammer x q m / qPochhammer y q m) L
    have h2 : ‖L‖ + 1 ≤ max M₀ (‖L‖ + 1) := le_max_right M₀ (‖L‖ + 1)
    linarith

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero_real {a q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha : qPochhammerInf a q ≠ 0) (n : ℕ) : qPochhammer a q n ≠ 0 :=
  left_ne_zero_of_mul
    (TauCeti.qPochhammerInf_eq_qPochhammer_mul (by rwa [Real.norm_of_nonneg hq0.le]) a n ▸ ha)

/-- **Jackson's three-parameter ${}_2\phi_1(q)$ $q$-beta two-series identity** over `ℝ`:
valid for `0 < q < 1`, `0 < a < q⁻¹`, `0 ≤ b < q⁻¹` (including `b = 0`), and `c < 0`. -/
theorem tsum_jackson_qBeta_two_series {a b c q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (hb0 : 0 ≤ b) (hbq : b < q⁻¹) (hc : c < 0) :
    (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q)) *
      (∑' n : ℕ, q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
        (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n)) +
    (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
        (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q)) *
      (∑' n : ℕ, q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
        (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n)) = 1 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hac : a * c < 0 := mul_neg_of_pos_of_neg ha0 hc
  have hq_ne : q ≠ 0 := hq0.ne'
  have ha0_ne : a ≠ 0 := ha0.ne'
  have hc0_ne : c ≠ 0 := hc.ne
  have haic_neg : a⁻¹ * c < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr ha0) hc
  have haci_neg : a * c⁻¹ < 0 := mul_neg_of_pos_of_neg ha0 (inv_lt_zero.mpr hc)
  have hq_inf : qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have haic_inf : qPochhammerInf (a⁻¹ * c) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_neg_real haic_neg hq0 hq1
  have haci_inf : qPochhammerInf (a * c⁻¹) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_neg_real haci_neg hq0 hq1
  have haicq_inf : qPochhammerInf (a⁻¹ * c * q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_neg_real (mul_neg_of_neg_of_pos haic_neg hq0) hq0 hq1
  have haciq_inf : qPochhammerInf (a * c⁻¹ * q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_neg_real (mul_neg_of_neg_of_pos haci_neg hq0) hq0 hq1
  have haicq_ne : ∀ k : ℕ, qPochhammer (a⁻¹ * c * q) q k ≠ 0 :=
    qPochhammer_ne_zero_of_qPochhammerInf_ne_zero_real hq0 hq1 haicq_inf
  have haciq_ne : ∀ k : ℕ, qPochhammer (a * c⁻¹ * q) q k ≠ 0 :=
    qPochhammer_ne_zero_of_qPochhammerInf_ne_zero_real hq0 hq1 haciq_inf
  have habq2_lt : ‖a * b * q ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha0.le hb0) (sq_nonneg q))]
    have haq1 : a * q < 1 := (mul_lt_mul_of_pos_right haq hq0).trans_eq (inv_mul_cancel₀ hq_ne)
    have hbq1 : b * q < 1 := (mul_lt_mul_of_pos_right hbq hq0).trans_eq (inv_mul_cancel₀ hq_ne)
    calc a * b * q ^ 2 = (a * q) * (b * q) := by ring
      _ < 1 * 1 := mul_lt_mul' haq1.le hbq1 (mul_nonneg hb0 hq0.le) zero_lt_one
      _ = 1 := one_mul 1
  have habq2_1 : ‖(a * q) * (a * b * c⁻¹ * q) * q / (a * c⁻¹ * q)‖ < 1 := by
    rw [show (a * q) * (a * b * c⁻¹ * q) * q / (a * c⁻¹ * q) = a * b * q ^ 2 by
      field_simp [ha0_ne, hc0_ne, hq_ne]]
    exact habq2_lt
  have habq2_2 : ‖(b * q) * (c * q) * q / (a⁻¹ * c * q)‖ < 1 := by
    rw [show (b * q) * (c * q) * q / (a⁻¹ * c * q) = a * b * q ^ 2 by
      field_simp [ha0_ne, hc0_ne, hq_ne]]
    exact habq2_lt
  let f1 : ℕ → ℝ := fun k ↦
    ((∏ i ∈ Finset.range k, (a * q - a * c⁻¹ * q * q ^ i)) *
        (∏ i ∈ Finset.range k, (a * b * c⁻¹ * q - a * c⁻¹ * q * q ^ i)) /
      (qPochhammer q q k * qPochhammer (a * c⁻¹ * q) q k)) * (q / (a * c⁻¹ * q)) ^ k
  let f2 : ℕ → ℝ := fun k ↦
    ((∏ i ∈ Finset.range k, (b * q - a⁻¹ * c * q * q ^ i)) *
        (∏ i ∈ Finset.range k, (c * q - a⁻¹ * c * q * q ^ i)) /
      (qPochhammer q q k * qPochhammer (a⁻¹ * c * q) q k)) * (q / (a⁻¹ * c * q)) ^ k
  have hf1_norm := summable_norm_heine_third_poleFree_rhs (a * q) (a * b * c⁻¹ * q)
    hq habq2_1 (mul_ne_zero (mul_ne_zero ha0_ne (inv_ne_zero hc0_ne)) hq_ne) haciq_ne
  have hf2_norm := summable_norm_heine_third_poleFree_rhs (b * q) (c * q)
    hq habq2_2 (mul_ne_zero (mul_ne_zero (inv_ne_zero ha0_ne) hc0_ne) hq_ne) haicq_ne
  let L1 : ℕ → ℕ → ℝ := fun N k ↦
    if k ≤ N then
      (qPochhammer (b * q) q (N - k) * qPochhammer (c * q) q (N - k + 1) /
        (qPochhammer q q (N - k) * qPochhammer (a⁻¹ * c) q (N - k + 1))) * f1 k
    else 0
  let L2 : ℕ → ℕ → ℝ := fun N k ↦
    if k ≤ N then
      (qPochhammer (a * q) q (N - k + 1) * qPochhammer (a * b * c⁻¹ * q) q (N - k) /
        (qPochhammer q q (N - k) * qPochhammer (a * c⁻¹) q (N - k + 1))) * f2 k
    else 0
  have hsum_N : ∀ N : ℕ, (∑' k : ℕ, L1 N k) + (∑' k : ℕ, L2 N k) = 1 := fun N ↦ by
    have hL1_sum : (∑' k : ℕ, L1 N k) = ∑ k ∈ Finset.range (N + 1), L1 N k :=
      tsum_eq_sum fun k hk ↦ by
        have hnk : ¬ k ≤ N := by simp only [Finset.mem_range, not_lt] at hk; omega
        dsimp only [L1]; simp only [hnk, ↓reduceIte]
    have hL2_sum : (∑' k : ℕ, L2 N k) = ∑ k ∈ Finset.range (N + 1), L2 N k :=
      tsum_eq_sum fun k hk ↦ by
        have hnk : ¬ k ≤ N := by simp only [Finset.mem_range, not_lt] at hk; omega
        dsimp only [L2]; simp only [hnk, ↓reduceIte]
    rw [hL1_sum, hL2_sum, ← Fin.sum_univ_eq_sum_range (L1 N),
      ← Fin.sum_univ_eq_sum_range (L2 N)]
    have hP_deg : (qBetaPoly (a * c) (a * b) q N).degree <
        (Fintype.card (Fin (N + 1) ⊕ Fin (N + 1)) : WithBot ℕ) := by
      have hd1 := degree_prod_one_sub_C_mul_X_le (Finset.range (N + 1))
        (fun m ↦ a * c * q ^ (m + 2))
      have hd2 := degree_prod_one_sub_C_mul_X_le (Finset.range N) (fun m ↦ a * b * q ^ (m + 2))
      rw [Finset.card_range] at hd1 hd2
      have hd : (qBetaPoly (a * c) (a * b) q N).degree ≤
          ((N + 1 : ℕ) : WithBot ℕ) + ((N : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_mul_le _ _).trans (add_le_add hd1 hd2)
      refine hd.trans_lt ?_
      rw [← Nat.cast_add, Fintype.card_sum, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left (Nat.lt_succ_self N) (N + 1))
    have hlag := sum_lagrange_eval_zero (qBetaNodes_injective hac hq0 hq1 N)
      (qBetaNodes_ne_zero hac hq0 N) hP_deg
    have hP0 : (qBetaPoly (a * c) (a * b) q N).eval 0 = 1 := by
      simp [qBetaPoly, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [hP0, Fintype.sum_sum_type] at hlag
    rw [← hlag]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      dsimp only [L1]; simp only [hk_le, ↓reduceIte]
      exact (lagrange_term_inl_eq hac hq0 hq1 N k).symm
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      dsimp only [L2]; simp only [hk_le, ↓reduceIte]
      exact (lagrange_term_inr_eq hac hq0 hq1 N k).symm
  obtain ⟨M1a, hM1a_pos, hM1a⟩ :=
    qPochhammer_ratio_bound_real (x := b * q) (y := q) hq0 hq1 hq_inf
  obtain ⟨M1b, hM1b_pos, hM1b⟩ :=
    qPochhammer_ratio_bound_real (x := c * q) (y := a⁻¹ * c) hq0 hq1 haic_inf
  obtain ⟨M2a, hM2a_pos, hM2a⟩ :=
    qPochhammer_ratio_bound_real (x := a * b * c⁻¹ * q) (y := q) hq0 hq1 hq_inf
  obtain ⟨M2b, hM2b_pos, hM2b⟩ :=
    qPochhammer_ratio_bound_real (x := a * q) (y := a * c⁻¹) hq0 hq1 haci_inf
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, L1 N k) Filter.atTop
      (nhds ((qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
          (qPochhammerInf q q * qPochhammerInf (a⁻¹ * c) q)) * ∑' k : ℕ, f1 k)) := by
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (hf1_norm.mul_left (M1a * M1b))
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
    · have hlim_coeff : Filter.Tendsto
          (fun N : ℕ ↦ qPochhammer (b * q) q (N - k) * qPochhammer (c * q) q (N - k + 1) /
            (qPochhammer q q (N - k) * qPochhammer (a⁻¹ * c) q (N - k + 1)))
          Filter.atTop
          (nhds (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
            (qPochhammerInf q q * qPochhammerInf (a⁻¹ * c) q))) := by
        have hsub : Filter.Tendsto (fun N : ℕ ↦ N - k) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun N hN ↦ by omega⟩
        have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - k + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun N hN ↦ by omega⟩
        exact (((TauCeti.tendsto_qPochhammer hq (b * q)).comp hsub).mul
            ((TauCeti.tendsto_qPochhammer hq (c * q)).comp hsub1)).div
          (((TauCeti.tendsto_qPochhammer hq q).comp hsub).mul
            ((TauCeti.tendsto_qPochhammer hq (a⁻¹ * c)).comp hsub1))
          (mul_ne_zero hq_inf haic_inf)
      have hev : ∀ᶠ N : ℕ in Filter.atTop,
          L1 N k = (qPochhammer (b * q) q (N - k) * qPochhammer (c * q) q (N - k + 1) /
            (qPochhammer q q (N - k) * qPochhammer (a⁻¹ * c) q (N - k + 1))) * f1 k :=
        Filter.eventually_atTop.mpr ⟨k, fun N hN ↦ by dsimp only [L1]; simp only [hN, ↓reduceIte]⟩
      exact (hlim_coeff.mul_const (f1 k)).congr' (hev.mono fun N h ↦ h.symm)
    · dsimp only [L1]; split_ifs
      · rw [show qPochhammer (b * q) q (N - k) * qPochhammer (c * q) q (N - k + 1) /
            (qPochhammer q q (N - k) * qPochhammer (a⁻¹ * c) q (N - k + 1)) =
          (qPochhammer (b * q) q (N - k) / qPochhammer q q (N - k)) *
            (qPochhammer (c * q) q (N - k + 1) / qPochhammer (a⁻¹ * c) q (N - k + 1)) by ring,
          norm_mul, norm_mul]
        have h1 := hM1a (N - k); have h2 := hM1b (N - k + 1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hM1a_pos.le)
          (norm_nonneg (f1 k))
      · rw [norm_zero]; positivity
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, L2 N k) Filter.atTop
      (nhds ((qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
          (qPochhammerInf q q * qPochhammerInf (a * c⁻¹) q)) * ∑' k : ℕ, f2 k)) := by
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (hf2_norm.mul_left (M2a * M2b))
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
    · have hlim_coeff : Filter.Tendsto
          (fun N : ℕ ↦ qPochhammer (a * q) q (N - k + 1) * qPochhammer (a * b * c⁻¹ * q) q (N - k) /
            (qPochhammer q q (N - k) * qPochhammer (a * c⁻¹) q (N - k + 1)))
          Filter.atTop
          (nhds (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
            (qPochhammerInf q q * qPochhammerInf (a * c⁻¹) q))) := by
        have hsub : Filter.Tendsto (fun N : ℕ ↦ N - k) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun N hN ↦ by omega⟩
        have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - k + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun N hN ↦ by omega⟩
        exact (((TauCeti.tendsto_qPochhammer hq (a * q)).comp hsub1).mul
            ((TauCeti.tendsto_qPochhammer hq (a * b * c⁻¹ * q)).comp hsub)).div
          (((TauCeti.tendsto_qPochhammer hq q).comp hsub).mul
            ((TauCeti.tendsto_qPochhammer hq (a * c⁻¹)).comp hsub1))
          (mul_ne_zero hq_inf haci_inf)
      have hev : ∀ᶠ N : ℕ in Filter.atTop,
          L2 N k = (qPochhammer (a * q) q (N - k + 1) * qPochhammer (a * b * c⁻¹ * q) q (N - k) /
            (qPochhammer q q (N - k) * qPochhammer (a * c⁻¹) q (N - k + 1))) * f2 k :=
        Filter.eventually_atTop.mpr ⟨k, fun N hN ↦ by dsimp only [L2]; simp only [hN, ↓reduceIte]⟩
      exact (hlim_coeff.mul_const (f2 k)).congr' (hev.mono fun N h ↦ h.symm)
    · dsimp only [L2]; split_ifs
      · rw [show qPochhammer (a * q) q (N - k + 1) * qPochhammer (a * b * c⁻¹ * q) q (N - k) /
            (qPochhammer q q (N - k) * qPochhammer (a * c⁻¹) q (N - k + 1)) =
          (qPochhammer (a * b * c⁻¹ * q) q (N - k) / qPochhammer q q (N - k)) *
            (qPochhammer (a * q) q (N - k + 1) / qPochhammer (a * c⁻¹) q (N - k + 1)) by ring,
          norm_mul, norm_mul]
        have h1 := hM2a (N - k); have h2 := hM2b (N - k + 1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hM2a_pos.le)
          (norm_nonneg (f2 k))
      · rw [norm_zero]; positivity
  have hlim_one : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, L1 N k + ∑' k : ℕ, L2 N k)
      Filter.atTop (nhds 1) := (tendsto_const_nhds (x := (1 : ℝ))).congr fun N ↦ (hsum_N N).symm
  have hlim := tendsto_nhds_unique hlim_one (hlim1.add hlim2)
  have hheine1 := tsum_heine_third_poleFree (a * q) (a * b * c⁻¹ * q) hq hq habq2_1
    (mul_ne_zero (mul_ne_zero ha0_ne (inv_ne_zero hc0_ne)) hq_ne) haciq_ne
  have hheine2 := tsum_heine_third_poleFree (b * q) (c * q) hq hq habq2_2
    (mul_ne_zero (mul_ne_zero (inv_ne_zero ha0_ne) hc0_ne) hq_ne) haicq_ne
  have harg1 : (a * q) * (a * b * c⁻¹ * q) * q / (a * c⁻¹ * q) = a * b * q ^ 2 := by
    field_simp [ha0_ne, hc0_ne, hq_ne]
  have harg2 : (b * q) * (c * q) * q / (a⁻¹ * c * q) = a * b * q ^ 2 := by
    field_simp [ha0_ne, hc0_ne, hq_ne]
  have habq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq habq2_lt
  have hmul1 : (qPochhammerInf q q / qPochhammerInf (a * b * q ^ 2) q) *
        (∑' n : ℕ, (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n /
          (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n)) * q ^ n) = ∑' k : ℕ, f1 k := by
    rw [hheine1, harg1]; dsimp only [f1]; field_simp [hq_inf, habq2_inf]
  have hmul2 : (qPochhammerInf q q / qPochhammerInf (a * b * q ^ 2) q) *
        (∑' n : ℕ, (qPochhammer (b * q) q n * qPochhammer (c * q) q n /
          (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n)) * q ^ n) = ∑' k : ℕ, f2 k := by
    rw [hheine2, harg2]; dsimp only [f2]; field_simp [hq_inf, habq2_inf]
  have hsum1_eq : (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
        (qPochhammerInf q q * qPochhammerInf (a⁻¹ * c) q)) * ∑' k : ℕ, f1 k =
      (qPochhammerInf (b * q) q * qPochhammerInf (c * q) q /
          (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a⁻¹ * c) q)) *
        ∑' n : ℕ, q ^ n * (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
          (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n) := by
    rw [← hmul1, show (∑' n : ℕ, q ^ n *
          (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n) /
          (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n)) =
        ∑' n : ℕ, (qPochhammer (a * q) q n * qPochhammer (a * b * c⁻¹ * q) q n /
          (qPochhammer q q n * qPochhammer (a * c⁻¹ * q) q n)) * q ^ n from
      tsum_congr fun _ ↦ by ring]
    field_simp [hq_inf, habq2_inf, haic_inf]
  have hsum2_eq : (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
        (qPochhammerInf q q * qPochhammerInf (a * c⁻¹) q)) * ∑' k : ℕ, f2 k =
      (qPochhammerInf (a * q) q * qPochhammerInf (a * b * c⁻¹ * q) q /
          (qPochhammerInf (a * b * q ^ 2) q * qPochhammerInf (a * c⁻¹) q)) *
        ∑' n : ℕ, q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
          (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n) := by
    rw [← hmul2, show (∑' n : ℕ, q ^ n * (qPochhammer (b * q) q n * qPochhammer (c * q) q n) /
          (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n)) =
        ∑' n : ℕ, (qPochhammer (b * q) q n * qPochhammer (c * q) q n /
          (qPochhammer q q n * qPochhammer (a⁻¹ * c * q) q n)) * q ^ n from
      tsum_congr fun _ ↦ by ring]
    field_simp [hq_inf, habq2_inf, haci_inf]
  rw [← hsum1_eq, ← hsum2_eq]; exact hlim.symm

/-- Concrete non-vacuity witness for Jackson's three-parameter ${}_2\phi_1(q)$ $q$-beta
two-series identity on $\mathbb{R}$ at $(a, b, c, q) = (1, 0, -1, 1 / 2)$ (exercising the $b = 0$
boundary case) together with strict positivity of the first weighted term. -/
theorem tsum_jackson_qBeta_two_series_witness :
    (qPochhammerInf (0 : ℝ) (1 / 2) * qPochhammerInf (-1 / 2) (1 / 2) /
        (qPochhammerInf 0 (1 / 2) * qPochhammerInf (-1) (1 / 2))) *
      (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (qPochhammer (1 / 2 : ℝ) (1 / 2) n * qPochhammer 0 (1 / 2) n) /
        (qPochhammer (1 / 2) (1 / 2) n * qPochhammer (-1 / 2) (1 / 2) n)) +
    (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf 0 (1 / 2) /
        (qPochhammerInf 0 (1 / 2) * qPochhammerInf (-1) (1 / 2))) *
      (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (qPochhammer 0 (1 / 2) n * qPochhammer (-1 / 2) (1 / 2) n) /
        (qPochhammer (1 / 2) (1 / 2) n * qPochhammer (-1 / 2) (1 / 2) n)) = 1 ∧
      0 < (qPochhammerInf (0 : ℝ) (1 / 2) * qPochhammerInf (-1 / 2) (1 / 2) /
          (qPochhammerInf 0 (1 / 2) * qPochhammerInf (-1) (1 / 2))) *
        (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (qPochhammer (1 / 2 : ℝ) (1 / 2) n * qPochhammer 0 (1 / 2) n) /
          (qPochhammer (1 / 2) (1 / 2) n * qPochhammer (-1 / 2) (1 / 2) n)) := by
  have h := tsum_jackson_qBeta_two_series (a := (1 : ℝ)) (b := 0) (c := -1) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  norm_num at h ⊢
  refine ⟨h, ?_⟩
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hnum : 0 < qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num : ‖-(1 / 2 : ℝ)‖ < 1)
    have hge := ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (-(1 / 2 : ℝ)))
      (Filter.Eventually.of_forall fun m ↦
        (TauCeti.qPochhammer_pos (a := -(1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (by norm_num) m).le)
    exact lt_of_le_of_ne hge hne.symm
  have hden : 0 < qPochhammerInf (-1 : ℝ) (1 / 2) := by
    have hne := qPochhammerInf_ne_zero_of_neg_real (u := (-1 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hge := ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (-1))
      (Filter.Eventually.of_forall fun m ↦
        (TauCeti.qPochhammer_pos (a := (-1 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (by norm_num) m).le)
    exact lt_of_le_of_ne hge hne.symm
  have hs := summable_jackson_qBeta_two_series_left (a := (1 : ℝ)) (b := 0) (c := -1) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hs
  have hsum_pos : 0 < ∑' n : ℕ, (1 / 2 : ℝ) ^ n / qPochhammer (-(1 / 2 : ℝ)) (1 / 2) n := by
    have hs' : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / qPochhammer (-(1 / 2 : ℝ)) (1 / 2) n :=
      hs.congr fun n ↦ by
        have hne := (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num) n).ne'
        rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
        field_simp [hne]
    have h0 : 0 < (1 / 2 : ℝ) ^ 0 / qPochhammer (-(1 / 2 : ℝ)) (1 / 2) 0 := by norm_num
    have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n / qPochhammer (-(1 / 2 : ℝ)) (1 / 2) n := fun n ↦ by
      have hpos := TauCeti.qPochhammer_pos (a := -(1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n
      positivity
    exact lt_of_lt_of_le h0 (hs'.le_tsum 0 fun n _ ↦ hnn n)
  have htsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * qPochhammer (1 / 2) (1 / 2) n /
        (qPochhammer (1 / 2) (1 / 2) n * qPochhammer (-(1 / 2)) (1 / 2) n)) =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n / qPochhammer (-(1 / 2 : ℝ)) (1 / 2) n :=
    tsum_congr fun n ↦ by
      have hne := (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n).ne'
      field_simp [hne]
  rw [htsum_eq]
  exact mul_pos (div_pos hnum hden) hsum_pos

end GeneralTwoSeries

end QCalculus
