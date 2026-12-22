module

public import PaperLib.Probability.RandomMatrixUniversality.FactorMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fluctuation Averaging for Hermitian Random Matrices

Proves high-moment (`L^{2q}`) fluctuation averaging for deterministic weighted sums of row
fluctuations `Q_i(-(G_{ii})⁻¹)` of independent-entry Hermitian random matrices on
`(BUpIdx N → ℂ, Measure.pi μ)`, following the Erdős–Yau–Yin lone-index telescoping scheme.

## Main declarations

* `ProbabilityTheory.integral_norm_weighted_fluctOp_inv_diag_pow_le`: for deterministic weights
  `w : Fin N → ℂ` with `‖w i‖ ≤ N⁻¹`,
  `∫ ‖∑ i, w i * Q_i(-(G_{ii})⁻¹)‖^(2q) ≤ C_q * M * (B^(4q) + (3 N Z)^(30 q²) √P(Eᶜ))`.
* `ProbabilityTheory.integral_norm_avg_fluctOp_inv_diag_pow_le`: specialization to uniform
  weights `w i = N⁻¹`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Scaled AM-GM and lone-index telescoping induction -/

section LoneIndexTelescoping

private lemma aestronglyMeasurable_finset_prod {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    AEStronglyMeasurable (fun x ↦ ∏ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert a t hat ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert hat
    rw [heq]
    exact h1.mul h2

private lemma list_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℂ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L.get j) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    rw [ih]
    rfl

private lemma integrable_prod_factors {N q : ℕ} (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im)
    (henv : Integrable (fun x ↦ (resEnvelope z x) ^ (16 * q ^ 2 + 4 * q)) (Measure.pi μ))
    (fs : Fin (2 * q) → BResFac N) (hval : ∀ s, (fs s).Valid (2 * q)) :
    Integrable (fun x ↦ ∏ s : Fin (2 * q), (fs s).eval (Measure.pi μ) z x) (Measure.pi μ) ∧
      ∀ s : Fin (2 * q),
        Integrable (fun x ↦ ‖(fs s).eval (Measure.pi μ) z x‖ ^ (2 * q)) (Measure.pi μ) := by
  set ν := Measure.pi μ
  set P : ℕ := 16 * q ^ 2 + 4 * q
  have hspec (s : Fin (2 * q)) := BResFac.eval_bound_and_meas μ hz (m := 2 * q) (P := P)
    (by dsimp only [P]; nlinarith) henv (hval s)
  choose C hC_nn hC_bd using fun s ↦ (hspec s).2
  have hmeas_prod : AEStronglyMeasurable (fun x ↦ ∏ s : Fin (2 * q), (fs s).eval ν z x) ν :=
    aestronglyMeasurable_finset_prod Finset.univ fun s _ ↦ (hspec s).1
  have hpow_le : (2 * q) * (2 * (2 * q) + 1) ≤ P := by dsimp only [P]; nlinarith
  have hint_prod : Integrable (fun x ↦ ∏ s : Fin (2 * q), (fs s).eval ν z x) ν := by
    refine Integrable.mono' (henv.const_mul (∏ s : Fin (2 * q), C s)) hmeas_prod
      (ae_of_all ν fun x ↦ ?_)
    have hE1 : 1 ≤ resEnvelope z x := one_le_resEnvelope hz x
    have h1 : ‖∏ s : Fin (2 * q), (fs s).eval ν z x‖ ≤
        (∏ s : Fin (2 * q), C s) * (resEnvelope z x) ^ ((2 * q) * (2 * (2 * q) + 1)) := by
      rw [norm_prod]
      calc ∏ s : Fin (2 * q), ‖(fs s).eval ν z x‖
          ≤ ∏ s : Fin (2 * q), (C s * (resEnvelope z x) ^ (2 * (2 * q) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ hC_bd s x
        _ = (∏ s : Fin (2 * q), C s) *
              ∏ _s : Fin (2 * q), (resEnvelope z x) ^ (2 * (2 * q) + 1) :=
            Finset.prod_mul_distrib
        _ = (∏ s : Fin (2 * q), C s) * (resEnvelope z x) ^ ((2 * q) * (2 * (2 * q) + 1)) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
              mul_comm (2 * (2 * q) + 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 hpow_le)
      (Finset.prod_nonneg fun s _ ↦ hC_nn s))
  refine ⟨hint_prod, fun s ↦ ?_⟩
  refine Integrable.mono' (henv.const_mul ((C s) ^ (2 * q)))
    ((hspec s).1.norm.pow (2 * q)) (ae_of_all ν fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC_bd s x) (2 * q)
  rw [mul_pow, ← pow_mul, mul_comm (2 * (2 * q) + 1)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_resEnvelope hz x) hpow_le) (pow_nonneg (hC_nn s) _))

/-- Scaled AM-GM bound for the expectation of a `2q`-fold product of valid resolvent factors. -/
private lemma norm_integral_prod_le_of_weights {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M)
    (fs : Fin (2 * q) → BResFac N) (hval : ∀ s, (fs s).Valid (2 * q)) :
    ‖∫ x, ∏ s : Fin (2 * q), (fs s).eval (Measure.pi μ) z x ∂(Measure.pi μ)‖ ≤
      ((100 * q : ℝ) ^ (8 * q ^ 2) * M) *
        (B ^ (∑ s : Fin (2 * q), (fs s).weight) +
          (N : ℝ) ^ (8 * q ^ 2) *
            ((3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
              (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) *
              Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal)) := by
  set ν := Measure.pi μ
  set W : ℕ := ∑ s : Fin (2 * q), (fs s).weight
  set K0 : ℝ := (100 * q : ℝ) ^ (8 * q ^ 2) * M
  set T : ℝ := (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
      (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal
  have hsq_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hB_pos : 0 < B := lt_of_lt_of_le (inv_pos.mpr hsq_pos) hB_lo
  have hB_le1 : B ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 8 * ((2 * q + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      linarith
    nlinarith
  have henv := (integral_resEnvelope_pow_le (P := 16 * q ^ 2 + 4 * q) hN μ hz hM_ge hLp hM).1
  have ⟨hint_prod, hint_each⟩ := integrable_prod_factors hq μ hz henv fs hval
  have h2q_pos : (0 : ℝ) < (2 * q : ℝ) := by positivity
  have hpt (x : BUpIdx N → ℂ) :
      ‖∏ s : Fin (2 * q), (fs s).eval ν z x‖ ≤
        B ^ W * ((2 * q : ℝ)⁻¹ * ∑ s : Fin (2 * q),
          ((B ^ (2 * q * (fs s).weight))⁻¹ * ‖(fs s).eval ν z x‖ ^ (2 * q))) := by
    rw [norm_prod]
    let y (s : Fin (2 * q)) : ℝ := ‖(fs s).eval ν z x‖ / B ^ (fs s).weight
    have hy_nn (s : Fin (2 * q)) : 0 ≤ y s := div_nonneg (norm_nonneg _) (pow_nonneg hB_pos.le _)
    have hprod_eq : ∏ s : Fin (2 * q), ‖(fs s).eval ν z x‖ =
        B ^ W * ∏ s : Fin (2 * q), y s := by
      have hBW : B ^ W = ∏ s : Fin (2 * q), B ^ (fs s).weight := by
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hBW, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      dsimp only [y]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ hB_pos.ne')).symm
    have hsum_w1 : ∑ _ : Fin (2 * q), (2 * q : ℝ)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      exact mul_inv_cancel₀ h2q_pos.ne'
    have hamgm := Real.geom_mean_le_arith_mean_weighted
      (s := (Finset.univ : Finset (Fin (2 * q))))
      (w := fun _ ↦ (2 * q : ℝ)⁻¹) (z := fun s ↦ (y s) ^ (2 * q))
      (fun _ _ ↦ by positivity) hsum_w1 (fun s _ ↦ pow_nonneg (hy_nn s) _)
    have hlhs : ∏ s : Fin (2 * q), ((y s) ^ (2 * q)) ^ ((2 * q : ℝ)⁻¹) =
        ∏ s : Fin (2 * q), y s := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hy_nn s)]
      have hcast : ((2 * q : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ h2q_pos.ne'
      rw [hcast, Real.rpow_one]
    have hrhs : ∑ s : Fin (2 * q), (2 * q : ℝ)⁻¹ * (y s) ^ (2 * q) =
        (2 * q : ℝ)⁻¹ * ∑ s : Fin (2 * q),
          ((B ^ (2 * q * (fs s).weight))⁻¹ * ‖(fs s).eval ν z x‖ ^ (2 * q)) := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [y]
      rw [div_pow, ← pow_mul, mul_comm ((fs s).weight) (2 * q), div_eq_inv_mul]
    rw [hprod_eq]
    rw [hlhs, hrhs] at hamgm
    exact mul_le_mul_of_nonneg_left hamgm (pow_nonneg hB_pos.le _)
  have hint_rhs : Integrable (fun x ↦ B ^ W * ((2 * q : ℝ)⁻¹ * ∑ s : Fin (2 * q),
      ((B ^ (2 * q * (fs s).weight))⁻¹ * ‖(fs s).eval ν z x‖ ^ (2 * q)))) ν :=
    ((integrable_finsetSum _ fun s _ ↦ (hint_each s).const_mul _).const_mul _).const_mul _
  have hsingle (s : Fin (2 * q)) :
      B ^ W * ((B ^ (2 * q * (fs s).weight))⁻¹ *
        ∫ x, ‖(fs s).eval ν z x‖ ^ (2 * q) ∂ν) ≤
      K0 * (B ^ W + (N : ℝ) ^ (8 * q ^ 2) * T) := by
    have hfac := integral_norm_factor_pow_le hN hq le_rfl μ hz hB_lo hB_hi hM_ge hmean hLp hM
      (hval s)
    have hBW_le1 : B ^ W ≤ 1 := pow_le_one₀ hB_pos.le hB_le1
    have hBinv_le_N : B⁻¹ ≤ (N : ℝ) := by
      have h1 : B⁻¹ ≤ Real.sqrt N := (inv_le_comm₀ hB_pos hsq_pos).mpr hB_lo
      have h2 : Real.sqrt N ≤ N := by
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        exact (Real.sqrt_le_sqrt (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)).trans_eq
          (Real.sqrt_sq (Nat.cast_nonneg N))
      exact h1.trans h2
    have hw_le : 2 * q * (fs s).weight ≤ 8 * q ^ 2 := by
      have := BResFac.weight_le_of_valid (by omega : 1 ≤ 2 * q) (hval s)
      nlinarith
    have hBinv_pow : B ^ W * (B ^ (2 * q * (fs s).weight))⁻¹ ≤ (N : ℝ) ^ (8 * q ^ 2) := by
      rw [← inv_pow]
      have h1 : (B⁻¹) ^ (2 * q * (fs s).weight) ≤ (N : ℝ) ^ (8 * q ^ 2) :=
        (pow_le_pow_left₀ (by positivity) hBinv_le_N _).trans
          (pow_le_pow_right₀ (by exact_mod_cast hN) hw_le)
      calc B ^ W * (B⁻¹) ^ (2 * q * (fs s).weight)
          ≤ 1 * (N : ℝ) ^ (8 * q ^ 2) :=
            mul_le_mul hBW_le1 h1 (by positivity) zero_le_one
        _ = (N : ℝ) ^ (8 * q ^ 2) := one_mul _
    calc B ^ W * ((B ^ (2 * q * (fs s).weight))⁻¹ *
            ∫ x, ‖(fs s).eval ν z x‖ ^ (2 * q) ∂ν)
        ≤ B ^ W * ((B ^ (2 * q * (fs s).weight))⁻¹ *
            (K0 * (B ^ (2 * q * (fs s).weight) + T))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
      _ = K0 * (B ^ W * ((B ^ (2 * q * (fs s).weight))⁻¹ * B ^ (2 * q * (fs s).weight)) +
            (B ^ W * (B ^ (2 * q * (fs s).weight))⁻¹) * T) := by ring
      _ = K0 * (B ^ W + (B ^ W * (B ^ (2 * q * (fs s).weight))⁻¹) * T) := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hB_pos.ne'), mul_one]
      _ ≤ K0 * (B ^ W + (N : ℝ) ^ (8 * q ^ 2) * T) := by
          gcongr
  calc ‖∫ x, ∏ s : Fin (2 * q), (fs s).eval ν z x ∂ν‖
      ≤ ∫ x, ‖∏ s : Fin (2 * q), (fs s).eval ν z x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B ^ W * ((2 * q : ℝ)⁻¹ * ∑ s : Fin (2 * q),
          ((B ^ (2 * q * (fs s).weight))⁻¹ * ‖(fs s).eval ν z x‖ ^ (2 * q))) ∂ν :=
        integral_mono hint_prod.norm hint_rhs hpt
    _ = (2 * q : ℝ)⁻¹ * ∑ s : Fin (2 * q),
          B ^ W * ((B ^ (2 * q * (fs s).weight))⁻¹ *
            ∫ x, ‖(fs s).eval ν z x‖ ^ (2 * q) ∂ν) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun s _ ↦ (hint_each s).const_mul _]
        rw [← mul_assoc, mul_comm (B ^ W), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul]
    _ ≤ (2 * q : ℝ)⁻¹ * ∑ _s : Fin (2 * q), K0 * (B ^ W + (N : ℝ) ^ (8 * q ^ 2) * T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hsingle s) (by positivity)
    _ = K0 * (B ^ W + (N : ℝ) ^ (8 * q ^ 2) * T) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, inv_mul_cancel₀ h2q_pos.ne', one_mul]

/-- Lone-index telescoping induction: each lone slot adds at least `+1` to the `B`-weight. -/
private lemma norm_integral_prod_factors_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M) :
    ∀ (L : List (Fin (2 * q))) (m : ℕ) (fs : Fin (2 * q) → BResFac N),
      m + L.length ≤ 2 * q →
      (∀ s, (fs s).Valid m) →
      L.Nodup →
      (∀ r ∈ L, ∀ s : Fin (2 * q), s ≠ r → (fs s).Fresh (fs r).u) →
      ‖∫ x, ∏ s : Fin (2 * q), (fs s).eval (Measure.pi μ) z x ∂(Measure.pi μ)‖ ≤
        (((8 * q + 2 : ℝ) ^ (2 * q)) ^ L.length) *
          ((100 * q : ℝ) ^ (8 * q ^ 2) * M) *
          (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + L.length) +
            (N : ℝ) ^ (8 * q ^ 2) *
              ((3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
                (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) *
                Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal)) := by
  set ν := Measure.pi μ
  set P : ℕ := 16 * q ^ 2 + 4 * q
  set K0 : ℝ := (100 * q : ℝ) ^ (8 * q ^ 2) * M
  set T : ℝ := (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
      (1 + ‖z‖ + z.im⁻¹) ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal
  have henv := (integral_resEnvelope_pow_le (P := P) hN μ hz hM_ge hLp hM).1
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))) hB_lo
  have hB_le1 : B ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 8 * ((2 * q + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      linarith
    nlinarith
  intro L
  induction L with
  | nil =>
    intro m fs hm hval _ _
    simp only [List.length_nil, pow_zero, one_mul, add_zero]
    exact norm_integral_prod_le_of_weights hN hq μ hz hB_lo hB_hi hM_ge hmean hLp hM fs
      fun s ↦ BResFac.valid_mono (hval s) (by omega)
  | cons r rest ih =>
    intro m fs hm hval hnodup hlone
    simp only [List.length_cons] at hm ⊢
    rcases List.nodup_cons.mp hnodup with ⟨hr_not_mem, hrest_nodup⟩
    set k : Fin N := (fs r).u
    have hfresh_k (s : Fin (2 * q)) (hsr : s ≠ r) : (fs s).Fresh k :=
      hlone r (by simp) s hsr
    let opt (s : Fin (2 * q)) : List (BResFac N) :=
      if s = r then [fs r] else (fs s).shift k :: (fs s).remList k
    have hopt_pos (s : Fin (2 * q)) : 0 < (opt s).length := by
      dsimp only [opt]; split_ifs <;> simp
    have hopt_le (s : Fin (2 * q)) : (opt s).length ≤ 8 * q + 2 := by
      dsimp only [opt]
      split_ifs
      · simp only [List.length_singleton]; omega
      · simp only [List.length_cons]
        have := BResFac.remList_length_le k (hval s)
        omega
    let pick (φ : ∀ s : Fin (2 * q), Fin (opt s).length) (s : Fin (2 * q)) : BResFac N :=
      (opt s).get (φ s)
    let φ0 : ∀ s : Fin (2 * q), Fin (opt s).length := fun s ↦ ⟨0, hopt_pos s⟩
    have hpick_valid (φ : ∀ s, Fin (opt s).length) (s : Fin (2 * q)) :
        (pick φ s).Valid (m + 1) := by
      have hmem : pick φ s ∈ opt s := List.get_mem _ _
      dsimp only [opt] at hmem
      split_ifs at hmem with hsr
      · subst hsr
        simp only [List.mem_singleton] at hmem
        rw [hmem]
        exact BResFac.valid_mono (hval s) (Nat.le_succ m)
      · simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · rw [h1]
          exact BResFac.valid_shift (hval s) (hfresh_k s hsr)
        · exact (BResFac.remList_spec (hval s) (hfresh_k s hsr) _ h2).1
    have hpick_u (φ : ∀ s, Fin (opt s).length) (s : Fin (2 * q)) :
        (pick φ s).u = (fs s).u := by
      have hmem : pick φ s ∈ opt s := List.get_mem _ _
      dsimp only [opt] at hmem
      split_ifs at hmem with hsr
      · subst hsr; simp only [List.mem_singleton] at hmem; rw [hmem]
      · simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · rw [h1, BResFac.u_shift]
        · exact BResFac.u_mem_remList h2
    have hpick_w_ge (φ : ∀ s, Fin (opt s).length) (s : Fin (2 * q)) :
        (fs s).weight ≤ (pick φ s).weight := by
      have hmem : pick φ s ∈ opt s := List.get_mem _ _
      dsimp only [opt] at hmem
      split_ifs at hmem with hsr
      · subst hsr; simp only [List.mem_singleton] at hmem; rw [hmem]
      · simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · rw [h1, BResFac.weight_shift]
        · have := (BResFac.remList_spec (hval s) (hfresh_k s hsr) _ h2).2.1
          omega
    -- Pointwise expansion of the product into the sum over choice functions `φ`.
    have hexpand (x : BUpIdx N → ℂ) :
        ∏ s : Fin (2 * q), (fs s).eval ν z x =
          ∑ φ : (∀ s : Fin (2 * q), Fin (opt s).length),
            ∏ s : Fin (2 * q), (pick φ s).eval ν z x := by
      have hfac (s : Fin (2 * q)) :
          (fs s).eval ν z x = ∑ j : Fin (opt s).length, ((opt s).get j).eval ν z x := by
        rw [← list_sum_eq_fin_sum (opt s) (fun t ↦ t.eval ν z x)]
        dsimp only [opt]
        split_ifs with hsr
        · subst hsr; simp
        · simp only [List.map_cons, List.sum_cons]
          exact BResFac.eval_eq_split μ hz (m := m) (P := P)
            (by dsimp only [P]; nlinarith) henv (hval s) (hfresh_k s hsr) x
      simp_rw [hfac, Fintype.prod_sum]
      rfl
    have hint_phi (φ : ∀ s, Fin (opt s).length) :
        Integrable (fun x ↦ ∏ s : Fin (2 * q), (pick φ s).eval ν z x) ν :=
      (integrable_prod_factors hq μ hz henv (pick φ)
        fun s ↦ BResFac.valid_mono (hpick_valid φ s) (by omega)).1
    have hint_eq : ∫ x, ∏ s : Fin (2 * q), (fs s).eval ν z x ∂ν =
        ∑ φ : (∀ s : Fin (2 * q), Fin (opt s).length),
          ∫ x, ∏ s : Fin (2 * q), (pick φ s).eval ν z x ∂ν := by
      simp_rw [hexpand]
      exact integral_finsetSum Finset.univ fun φ _ ↦ hint_phi φ
    -- Vanishing of the all-shift branch `φ0` via `integral_mul_fluctOp_eq_zero`.
    have hzero_phi0 : ∫ x, ∏ s : Fin (2 * q), (pick φ0 s).eval ν z x ∂ν = 0 := by
      have hpick0_r : pick φ0 r = fs r := by
        dsimp only [pick, φ0, opt]; simp
      have hpick0_ne (s : Fin (2 * q)) (hsr : s ≠ r) : pick φ0 s = (fs s).shift k := by
        dsimp only [pick, φ0, opt]; simp [hsr]
      let g (x : BUpIdx N → ℂ) : ℂ :=
        ∏ s ∈ Finset.univ.erase r, ((fs s).shift k).eval ν z x
      have hprod_eq (x : BUpIdx N → ℂ) :
          ∏ s : Fin (2 * q), (pick φ0 s).eval ν z x =
            g x * fluctOp ν k ((fs r).conjRawEval z) x := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm, hpick0_r,
          BResFac.eval_def]
        congr 1
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        rw [hpick0_ne s (Finset.ne_of_mem_erase hs)]
      simp_rw [hprod_eq]
      have hg_indep : IndepOfRow k g := by
        rw [indepOfRow_def]
        intro x y
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        exact (indepOfRow_def k _).mp (BResFac.indepOfRow_shift ν k z (fs s)) x y
      -- Integrability bounds for `g` and `(fs r).conjRawEval z`.
      have hspec_s (s : Fin (2 * q)) (hsr : s ≠ r) :=
        BResFac.eval_bound_and_meas μ hz (m := 2 * q) (P := P)
          (by dsimp only [P]; nlinarith) henv
          (BResFac.valid_mono (BResFac.valid_shift (hval s) (hfresh_k s hsr)) (by omega))
      choose Cs hCs_nn hCs_bd using fun s : {s : Fin (2 * q) // s ≠ r} ↦
          (hspec_s s.val s.property).2
      let Cg : ℝ := ∏ s : {s : Fin (2 * q) // s ≠ r}, Cs s
      have hCg_nn : 0 ≤ Cg := Finset.prod_nonneg fun s _ ↦ hCs_nn s
      have hg_meas : AEStronglyMeasurable g ν :=
        aestronglyMeasurable_finset_prod _ fun s hs ↦
          (hspec_s s (Finset.ne_of_mem_erase hs)).1
      have hg_bd (x : BUpIdx N → ℂ) :
          ‖g x‖ ≤ Cg * (resEnvelope z x) ^ ((2 * q - 1) * (2 * (2 * q) + 1)) := by
        dsimp only [g]
        rw [norm_prod]
        have h1 : ∏ s ∈ Finset.univ.erase r, ‖((fs s).shift k).eval ν z x‖ ≤
            ∏ s ∈ Finset.univ.erase r,
              ((if h : s ≠ r then Cs ⟨s, h⟩ else 0) *
                (resEnvelope z x) ^ (2 * (2 * q) + 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s hs ↦ ?_
          have hsr : s ≠ r := Finset.ne_of_mem_erase hs
          simpa [hsr] using hCs_bd ⟨s, hsr⟩ x
        have hCg_eq :
            ∏ s ∈ Finset.univ.erase r, (if h : s ≠ r then Cs ⟨s, h⟩ else 0) = Cg := by
          dsimp only [Cg]
          refine Finset.prod_bij (fun s hs ↦ ⟨s, Finset.ne_of_mem_erase hs⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
            (fun s hs ↦ by simp [Finset.ne_of_mem_erase hs])
        rw [Finset.prod_mul_distrib, hCg_eq] at h1
        have hcard : (Finset.univ.erase r).card = 2 * q - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        simpa only [Finset.prod_const, hcard, ← pow_mul, mul_comm (2 * (2 * q) + 1)] using h1
      have hvr2q : (fs r).Valid (2 * q) := BResFac.valid_mono (hval r) (by omega)
      have hr_cont : Continuous ((fs r).conjRawEval z) := BResFac.continuous_conjRawEval hz hvr2q
      set Cr : ℝ := (1 + z.im⁻¹) ^ (2 * (2 * q))
      have hCr_nn : 0 ≤ Cr := by positivity
      have hr_bd (x : BUpIdx N → ℂ) :
          ‖(fs r).conjRawEval z x‖ ≤ Cr * (resEnvelope z x) ^ (2 * (2 * q) + 1) :=
        BResFac.norm_conjRawEval_le hz hvr2q x
      have hpow_tot : (2 * q - 1) * (2 * (2 * q) + 1) + (2 * (2 * q) + 1) ≤ P := by
        dsimp only [P]
        have h1 : (2 * q - 1) * (2 * (2 * q) + 1) + (2 * (2 * q) + 1) =
            (2 * q) * (2 * (2 * q) + 1) := by
          have : 2 * q - 1 + 1 = 2 * q := by omega
          calc (2 * q - 1) * (2 * (2 * q) + 1) + (2 * (2 * q) + 1)
              = (2 * q - 1 + 1) * (2 * (2 * q) + 1) := by ring
            _ = (2 * q) * (2 * (2 * q) + 1) := by rw [this]
        rw [h1]; nlinarith
      have hfg_int : Integrable (fun x ↦ g x * (fs r).conjRawEval z x) ν := by
        refine Integrable.mono' (henv.const_mul (Cg * Cr))
          (hg_meas.mul hr_cont.aestronglyMeasurable) (ae_of_all ν fun x ↦ ?_)
        rw [norm_mul]
        calc ‖g x‖ * ‖(fs r).conjRawEval z x‖
            ≤ (Cg * (resEnvelope z x) ^ ((2 * q - 1) * (2 * (2 * q) + 1))) *
                (Cr * (resEnvelope z x) ^ (2 * (2 * q) + 1)) :=
              mul_le_mul (hg_bd x) (hr_bd x) (norm_nonneg _)
                (mul_nonneg hCg_nn (pow_nonneg (by linarith [one_le_resEnvelope hz x]) _))
          _ = (Cg * Cr) * (resEnvelope z x) ^ ((2 * q - 1) * (2 * (2 * q) + 1) +
                (2 * (2 * q) + 1)) := by rw [pow_add]; ring
          _ ≤ (Cg * Cr) * (resEnvelope z x) ^ P :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (one_le_resEnvelope hz x) hpow_tot) (mul_nonneg hCg_nn hCr_nn)
      have hprod_int : Integrable
          (fun p : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
            g p.1 * (fs r).conjRawEval z (mergeRow k p.1 p.2)) (ν.prod ν) := by
        have hmp := measurePreserving_mergeRow μ k
        have hmeas_p : AEStronglyMeasurable
            (fun p : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
              g p.1 * (fs r).conjRawEval z (mergeRow k p.1 p.2)) (ν.prod ν) :=
          (hg_meas.comp_fst).mul
            (hr_cont.aemeasurable.comp_quasiMeasurePreserving
              hmp.quasiMeasurePreserving).aestronglyMeasurable
        set K2 : ℕ := 2 * (2 * q) + 1
        refine Integrable.mono' ((henv.mul_prod henv).const_mul (2 * Cg * Cr * (2 : ℝ) ^ K2))
          hmeas_p (ae_of_all _ fun p ↦ ?_)
        have hE1 : 1 ≤ resEnvelope z p.1 := one_le_resEnvelope hz p.1
        have hE2 : 1 ≤ resEnvelope z p.2 := one_le_resEnvelope hz p.2
        have hmr := (pow_le_pow_left₀ (by linarith [one_le_resEnvelope hz (mergeRow k p.1 p.2)])
          (resEnvelope_mergeRow_le hz k p.1 p.2) K2).trans
          (add2_pow_le (by linarith) (by linarith) K2)
        have hr_m : ‖(fs r).conjRawEval z (mergeRow k p.1 p.2)‖ ≤
            Cr * (2 : ℝ) ^ K2 * ((resEnvelope z p.1) ^ K2 + (resEnvelope z p.2) ^ K2) :=
          (hr_bd (mergeRow k p.1 p.2)).trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmr hCr_nn)
        have h1_le : (resEnvelope z p.1) ^ ((2 * q - 1) * K2) * (resEnvelope z p.1) ^ K2 ≤
            (resEnvelope z p.1) ^ P * (resEnvelope z p.2) ^ P := by
          rw [← pow_add]
          exact (pow_le_pow_right₀ hE1 hpow_tot).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE2))
        have h2_le : (resEnvelope z p.1) ^ ((2 * q - 1) * K2) * (resEnvelope z p.2) ^ K2 ≤
            (resEnvelope z p.1) ^ P * (resEnvelope z p.2) ^ P :=
          mul_le_mul (pow_le_pow_right₀ hE1 (by omega))
            (pow_le_pow_right₀ hE2 (by omega)) (by positivity) (by positivity)
        rw [norm_mul]
        calc ‖g p.1‖ * ‖(fs r).conjRawEval z (mergeRow k p.1 p.2)‖
            ≤ (Cg * (resEnvelope z p.1) ^ ((2 * q - 1) * K2)) *
                (Cr * (2 : ℝ) ^ K2 * ((resEnvelope z p.1) ^ K2 + (resEnvelope z p.2) ^ K2)) :=
              mul_le_mul (hg_bd p.1) hr_m (norm_nonneg _)
                (mul_nonneg hCg_nn (pow_nonneg (by linarith) _))
          _ = Cg * Cr * (2 : ℝ) ^ K2 *
                ((resEnvelope z p.1) ^ ((2 * q - 1) * K2) * (resEnvelope z p.1) ^ K2 +
                  (resEnvelope z p.1) ^ ((2 * q - 1) * K2) * (resEnvelope z p.2) ^ K2) := by ring
          _ ≤ Cg * Cr * (2 : ℝ) ^ K2 *
                ((resEnvelope z p.1) ^ P * (resEnvelope z p.2) ^ P +
                  (resEnvelope z p.1) ^ P * (resEnvelope z p.2) ^ P) :=
              mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le)
                (mul_nonneg (mul_nonneg hCg_nn hCr_nn) (by positivity))
          _ = (2 * Cg * Cr * (2 : ℝ) ^ K2) *
                ((resEnvelope z p.1) ^ P * (resEnvelope z p.2) ^ P) := by ring
      exact integral_mul_fluctOp_eq_zero μ k hg_indep hprod_int hfg_int
    -- Bound every non-trivial branch `φ ≠ φ0` by induction hypothesis `ih`.
    have hbranch (φ : ∀ s, Fin (opt s).length) (hφ : φ ≠ φ0) :
        ‖∫ x, ∏ s : Fin (2 * q), (pick φ s).eval ν z x ∂ν‖ ≤
          (((8 * q + 2 : ℝ) ^ (2 * q)) ^ rest.length) * K0 *
            (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) +
              (N : ℝ) ^ (8 * q ^ 2) * T) := by
      have hexists : ∃ s0 : Fin (2 * q), φ s0 ≠ φ0 s0 := by
        by_contra hall; push Not at hall; exact hφ (funext hall)
      rcases hexists with ⟨s0, hs0_ne⟩
      have hs0_ne_r : s0 ≠ r := by
        intro h; subst h
        have hlen : (opt s0).length = 1 := by simp [opt]
        exact hs0_ne (Fin.ext (by
          have h1 := (φ s0).isLt
          have h2 := (φ0 s0).isLt
          omega))
      have hs0_rem : pick φ s0 ∈ (fs s0).remList k := by
        have h0_lt : 0 < (φ s0).val := by
          by_contra h0; exact hs0_ne (Fin.ext (by dsimp only [φ0]; omega))
        have hlt_opt : (φ s0).val < ((fs s0).shift k :: (fs s0).remList k).length := by
          have := (φ s0).isLt; simpa [opt, hs0_ne_r] using this
        have hget : pick φ s0 = ((fs s0).shift k :: (fs s0).remList k)[(φ s0).val]'hlt_opt := by
          dsimp only [pick, opt]
          simp [hs0_ne_r]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : (φ s0).val ≠ 0) with ⟨t, ht⟩
        have hmem' : ((fs s0).shift k :: (fs s0).remList k)[t + 1]'(by omega) ∈
            (fs s0).remList k := by
          simp only [List.getElem_cons_succ]
          exact List.getElem_mem _
        rw [hget]
        convert hmem'
      have hs0_w : (fs s0).weight + 1 ≤ (pick φ s0).weight :=
        (BResFac.remList_spec (hval s0) (hfresh_k s0 hs0_ne_r) _ hs0_rem).2.1
      have hsum_w : (∑ s : Fin (2 * q), (fs s).weight) + 1 ≤
          ∑ s : Fin (2 * q), (pick φ s).weight := by
        rw [← Finset.add_sum_erase Finset.univ (fun s ↦ (fs s).weight) (Finset.mem_univ s0),
          ← Finset.add_sum_erase Finset.univ (fun s ↦ (pick φ s).weight) (Finset.mem_univ s0)]
        have hrest_le : ∑ s ∈ Finset.univ.erase s0, (fs s).weight ≤
            ∑ s ∈ Finset.univ.erase s0, (pick φ s).weight :=
          Finset.sum_le_sum fun s _ ↦ hpick_w_ge φ s
        omega
      have hlone_rest : ∀ r' ∈ rest, ∀ s : Fin (2 * q), s ≠ r' →
          (pick φ s).Fresh (pick φ r').u := by
        intro r' hr' s hsr'
        rw [hpick_u φ r']
        have hr'_ne_r : r' ≠ r := fun h ↦ hr_not_mem (h ▸ hr')
        have hu_ne_k : (fs r').u ≠ k := BResFac.u_ne_of_fresh (hfresh_k r' hr'_ne_r)
        have hfs_fresh : (fs s).Fresh (fs r').u := hlone r' (by simp [hr']) s hsr'
        have hmem : pick φ s ∈ opt s := List.get_mem _ _
        dsimp only [opt] at hmem
        split_ifs at hmem with hsr
        · subst hsr; simp only [List.mem_singleton] at hmem; rw [hmem]; exact hfs_fresh
        · simp only [List.mem_cons] at hmem
          rcases hmem with h1 | h2
          · rw [h1]; exact BResFac.fresh_shift hu_ne_k hfs_fresh
          · exact (BResFac.remList_spec (hval s) (hfresh_k s hsr) _ h2).2.2
              (fs r').u hu_ne_k hfs_fresh
      have hih := ih (m + 1) (pick φ) (by omega) (hpick_valid φ) hrest_nodup hlone_rest
      refine hih.trans ?_
      have hB_mono : B ^ ((∑ s : Fin (2 * q), (pick φ s).weight) + rest.length) ≤
          B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) :=
        pow_le_pow_of_le_one hB_pos.le hB_le1 (by omega)
      gcongr
    -- Combine branches using triangle inequality and cardinality bound.
    have hcard_phi : (Fintype.card (∀ s : Fin (2 * q), Fin (opt s).length) : ℝ) ≤
        (8 * q + 2 : ℝ) ^ (2 * q) := by
      have hnat :
          Fintype.card (∀ s : Fin (2 * q), Fin (opt s).length) ≤ (8 * q + 2) ^ (2 * q) := by
        rw [Fintype.card_pi]
        calc ∏ s : Fin (2 * q), Fintype.card (Fin (opt s).length)
            = ∏ s : Fin (2 * q), (opt s).length := by simp
          _ ≤ ∏ _s : Fin (2 * q), (8 * q + 2) :=
              Finset.prod_le_prod fun s _ ↦ hopt_le s
          _ = (8 * q + 2) ^ (2 * q) := by simp
      exact_mod_cast hnat
    rw [hint_eq]
    calc ‖∑ φ : (∀ s, Fin (opt s).length),
            ∫ x, ∏ s : Fin (2 * q), (pick φ s).eval ν z x ∂ν‖
        ≤ ∑ φ : (∀ s, Fin (opt s).length),
            ‖∫ x, ∏ s : Fin (2 * q), (pick φ s).eval ν z x ∂ν‖ := norm_sum_le _ _
      _ ≤ ∑ _φ : (∀ s, Fin (opt s).length),
            ((((8 * q + 2 : ℝ) ^ (2 * q)) ^ rest.length) * K0 *
              (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) +
                (N : ℝ) ^ (8 * q ^ 2) * T)) := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          by_cases hφ : φ = φ0
          · rw [hφ, hzero_phi0, norm_zero]; positivity
          · exact hbranch φ hφ
      _ = (Fintype.card (∀ s : Fin (2 * q), Fin (opt s).length) : ℝ) *
            ((((8 * q + 2 : ℝ) ^ (2 * q)) ^ rest.length) * K0 *
              (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) +
                (N : ℝ) ^ (8 * q ^ 2) * T)) := by simp
      _ ≤ ((8 * q + 2 : ℝ) ^ (2 * q)) *
            ((((8 * q + 2 : ℝ) ^ (2 * q)) ^ rest.length) * K0 *
              (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) +
                (N : ℝ) ^ (8 * q ^ 2) * T)) :=
          mul_le_mul_of_nonneg_right hcard_phi (by positivity)
      _ = (((8 * q + 2 : ℝ) ^ (2 * q)) ^ (rest.length + 1)) * K0 *
            (B ^ ((∑ s : Fin (2 * q), (fs s).weight) + (rest.length + 1)) +
              (N : ℝ) ^ (8 * q ^ 2) * T) := by rw [pow_succ']; ring

end LoneIndexTelescoping

/-! ### Partition counting and main fluctuation averaging theorems -/

section PartitionAndMain

private lemma norm_pow_two_mul_eq_prod {q : ℕ} (w : ℂ) :
    ((‖w‖ ^ (2 * q) : ℝ) : ℂ) =
      ∏ s : Fin (2 * q), if s.val < q then w else star w := by
  have hcard1 : (Finset.univ.filter fun s : Fin (2 * q) ↦ s.val < q).card = q := by
    have hbij : (Finset.univ.filter fun s : Fin (2 * q) ↦ s.val < q).card =
        (Finset.univ : Finset (Fin q)).card :=
      Finset.card_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
    simpa using hbij
  have hcard2 : (Finset.univ.filter fun s : Fin (2 * q) ↦ ¬ s.val < q).card = q := by
    have hbij : (Finset.univ.filter fun s : Fin (2 * q) ↦ ¬ s.val < q).card =
        (Finset.univ : Finset (Fin q)).card :=
      Finset.card_bij
        (fun s hs ↦ ⟨s.val - q, by have := s.isLt; have := (Finset.mem_filter.mp hs).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - q = b.val - q := by simpa using congrArg Fin.val h
          omega))
        (fun b _ ↦ ⟨⟨b.val + q, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩)
    simpa using hbij
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin (2 * q) ↦ s.val < q)]
  have hp1 : ∏ s ∈ Finset.univ.filter (fun s : Fin (2 * q) ↦ s.val < q),
      (if s.val < q then w else star w) = w ^ q := by
    calc _ = ∏ _s ∈ Finset.univ.filter (fun s : Fin (2 * q) ↦ s.val < q), w :=
          Finset.prod_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2]
      _ = w ^ q := by rw [Finset.prod_const, hcard1]
  have hp2 : ∏ s ∈ Finset.univ.filter (fun s : Fin (2 * q) ↦ ¬ s.val < q),
      (if s.val < q then w else star w) = (star w) ^ q := by
    calc _ = ∏ _s ∈ Finset.univ.filter (fun s : Fin (2 * q) ↦ ¬ s.val < q), star w :=
          Finset.prod_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2]
      _ = (star w) ^ q := by rw [Finset.prod_const, hcard2]
  rw [hp1, hp2, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow, ← pow_mul]

/-- **Weighted `L^{2q}` fluctuation averaging for inverse diagonal resolvent entries.**

For independent centered upper-triangular entries with `2 * (16 q² + 4 q)` uniform rescaled
moments and any deterministic weights `w : Fin N → ℂ` satisfying `‖w i‖ ≤ N⁻¹`,
the weighted average `∑ i, w i * Q_i(-(G_{ii})⁻¹)` gains a full extra factor of `B` in `L^{2q}`,
yielding `B^{4q}` plus an explicit bad-event error proportional to `√P(Eᶜ)`. -/
theorem integral_norm_weighted_fluctOp_inv_diag_pow_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M)
    (w : Fin N → ℂ) (hw : ∀ i : Fin N, ‖w i‖ ≤ (N : ℝ)⁻¹) :
    ∫ x, ‖∑ i : Fin N, w i * fluctOp (Measure.pi μ) i
        (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      (100 * q : ℝ) ^ (12 * q ^ 2) * M *
        (B ^ (4 * q) +
          (3 * (N : ℝ) * (1 + ‖z‖ + z.im⁻¹)) ^ (30 * q ^ 2) *
            Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal) := by
  set ν := Measure.pi μ
  set Z : ℝ := 1 + ‖z‖ + z.im⁻¹
  set K0 : ℝ := (100 * q : ℝ) ^ (8 * q ^ 2) * M
  set errT : ℝ := (3 * (N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) *
      Z ^ (16 * q ^ 2 + 2 * q) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal
  have hsq_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hB_pos : 0 < B := lt_of_lt_of_le (inv_pos.mpr hsq_pos) hB_lo
  have hB_le1 : B ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 8 * ((2 * q + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      linarith
    nlinarith
  have henv := (integral_resEnvelope_pow_le (P := 16 * q ^ 2 + 4 * q) hN μ hz hM_ge hLp hM).1
  let wc (s : Fin (2 * q)) (i : Fin N) : ℂ := if s.val < q then w i else star (w i)
  let baseTuple (tuple : Fin (2 * q) → Fin N) (s : Fin (2 * q)) : BResFac N :=
    BResFac.base (tuple s) ∅ (decide (¬ s.val < q))
  have hwc_le (s : Fin (2 * q)) (i : Fin N) : ‖wc s i‖ ≤ (N : ℝ)⁻¹ := by
    dsimp only [wc]; split_ifs
    · exact hw i
    · simpa using hw i
  have hbase_eq (i : Fin N) (s : Fin (2 * q)) (x : BUpIdx N → ℂ) :
      (BResFac.base i ∅ (decide (¬ s.val < q))).eval ν z x =
        if s.val < q then
          fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x
        else
          star (fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x) := by
    rw [BResFac.eval_base_eq]
    have hmin : (fun y : BUpIdx N → ℂ ↦ -(bMinRes (hermMatrixOfUpper y) ∅ z i i)⁻¹) =
        fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹ :=
      funext fun y ↦ by rw [bMinRes_empty]
    rw [hmin]
    by_cases hs : s.val < q <;> simp [hs]
  -- Expand the `2q`-th power into a sum over tuples `Fin (2 * q) → Fin N`.
  let S (x : BUpIdx N → ℂ) : ℂ :=
    ∑ i : Fin N, w i * fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x
  have hexpand (x : BUpIdx N → ℂ) :
      ((‖S x‖ ^ (2 * q) : ℝ) : ℂ) =
        ∑ tuple : Fin (2 * q) → Fin N,
          (∏ s : Fin (2 * q), wc s (tuple s)) *
            ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x := by
    rw [norm_pow_two_mul_eq_prod]
    have hfac (s : Fin (2 * q)) :
        (if s.val < q then S x else star (S x)) =
          ∑ i : Fin N, wc s i * (BResFac.base i ∅ (decide (¬ s.val < q))).eval ν z x := by
      dsimp only [S, wc]
      split_ifs with hs
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hbase_eq i s x]; simp [hs]
      · rw [star_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul', hbase_eq i s x]; simp [hs]
    simp_rw [hfac, Fintype.prod_sum, Finset.prod_mul_distrib]
    rfl
  have hint_tup (tuple : Fin (2 * q) → Fin N) :
      Integrable (fun x ↦ (∏ s : Fin (2 * q), wc s (tuple s)) *
        ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x) ν :=
    ((integrable_prod_factors hq μ hz henv (baseTuple tuple) fun s ↦ by
      rw [BResFac.valid_base_iff]; simp).1).const_mul _
  have hint_S_eq :
      ((∫ x, ‖S x‖ ^ (2 * q) ∂ν : ℝ) : ℂ) =
        ∑ tuple : Fin (2 * q) → Fin N,
          (∏ s : Fin (2 * q), wc s (tuple s)) *
            ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun tuple _ ↦ hint_tup tuple]
    refine Finset.sum_congr rfl fun tuple _ ↦ ?_
    exact integral_const_mul _ _
  -- Partition tuples by their equality kernel `κ tuple : Fin (2 * q) → Fin (2 * q) → Bool`.
  let κ (tuple : Fin (2 * q) → Fin N) : Fin (2 * q) → Fin (2 * q) → Bool :=
    fun a b ↦ decide (tuple a = tuple b)
  let isFirst (p : Fin (2 * q) → Fin (2 * q) → Bool) (s : Fin (2 * q)) : Bool :=
    decide (∀ r : Fin (2 * q), r < s → p r s = false)
  let isLone (p : Fin (2 * q) → Fin (2 * q) → Bool) (s : Fin (2 * q)) : Bool :=
    decide (∀ r : Fin (2 * q), r ≠ s → p r s = false)
  let d (p : Fin (2 * q) → Fin (2 * q) → Bool) : ℕ :=
    (Finset.univ.filter fun s : Fin (2 * q) ↦ isFirst p s = true).card
  let ℓ (p : Fin (2 * q) → Fin (2 * q) → Bool) : ℕ :=
    (Finset.univ.filter fun s : Fin (2 * q) ↦ isLone p s = true).card
  -- Fiber bound for each partition `p`.
  have hfiber_bound (p : Fin (2 * q) → Fin (2 * q) → Bool) :
      ∑ tuple ∈ Finset.univ.filter (fun t : Fin (2 * q) → Fin N ↦ κ t = p),
          ‖(∏ s : Fin (2 * q), wc s (tuple s)) *
            ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖ ≤
        (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
          (B ^ (4 * q) + (N : ℝ) ^ (8 * q ^ 2) * errT) := by
    set F := Finset.univ.filter (fun t : Fin (2 * q) → Fin N ↦ κ t = p)
    by_cases hF : F.Nonempty
    · rcases hF with ⟨t0, ht0⟩
      have hp0 : κ t0 = p := (Finset.mem_filter.mp ht0).2
      have hpeq (a b : Fin (2 * q)) : p a b = true ↔ t0 a = t0 b := by
        rw [← hp0]; simp [κ]
      -- `2 * d p ≤ 2 * q + ℓ p` via disjointness of equivalence classes of first elements.
      have h2d_le : 2 * d p ≤ 2 * q + ℓ p := by
        set firsts := Finset.univ.filter fun s : Fin (2 * q) ↦ isFirst p s = true
        let cls (s : Fin (2 * q)) : Finset (Fin (2 * q)) :=
          Finset.univ.filter fun r : Fin (2 * q) ↦ t0 r = t0 s
        have hdisj : Set.PairwiseDisjoint (firsts : Set (Fin (2 * q))) cls := by
          intro a ha b hb hab
          change Disjoint (cls a) (cls b)
          rw [Finset.disjoint_left]
          intro r hra hrb
          have htab : t0 a = t0 b :=
            ((Finset.mem_filter.mp hra).2).symm.trans (Finset.mem_filter.mp hrb).2
          have hpa : ∀ u < a, p u a = false := by
            have := (Finset.mem_filter.mp ha).2
            simpa [isFirst] using this
          have hpb : ∀ u < b, p u b = false := by
            have := (Finset.mem_filter.mp hb).2
            simpa [isFirst] using this
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have := hpb a hlt
            have := (hpeq a b).mpr htab
            simp_all
          · have := hpa b hgt
            have := (hpeq b a).mpr htab.symm
            simp_all
        have hsum_le : ∑ s ∈ firsts, (cls s).card ≤ 2 * q := by
          rw [← Finset.card_biUnion hdisj]
          exact (Finset.card_le_univ _).trans (by simp)
        have hcls_ge (s : Fin (2 * q)) :
            (if isLone p s = true then 1 else 2) ≤ (cls s).card := by
          split_ifs with hl
          · exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
          · have hex : ∃ r : Fin (2 * q), r ≠ s ∧ p r s = true := by
              by_contra hall
              push Not at hall
              apply hl
              simp only [isLone, decide_eq_true_eq]
              intro r hrs
              cases h : p r s
              · rfl
              · exact absurd h (hall r hrs)
            rcases hex with ⟨r, hrs, hprs⟩
            have hsub : ({r, s} : Finset (Fin (2 * q))) ⊆ cls s := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpeq u s).mp hprs⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            calc 2 = ({r, s} : Finset (Fin (2 * q))).card := (Finset.card_pair hrs).symm
              _ ≤ (cls s).card := Finset.card_le_card hsub
        have hlone_sub : (Finset.univ.filter fun s ↦ isLone p s = true) ⊆ firsts := by
          intro s hs
          have hls : ∀ r ≠ s, p r s = false := by
            have := (Finset.mem_filter.mp hs).2
            simpa [isLone] using this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [isFirst, decide_eq_true_eq]
            intro r hrs; exact hls r (ne_of_lt hrs)⟩
        have hsum_if : ∑ s ∈ firsts, (if isLone p s = true then 1 else 2) + ℓ p = 2 * d p := by
          have h1 : ∑ s ∈ firsts, (if isLone p s = true then 1 else 2) +
              ∑ s ∈ firsts, (if isLone p s = true then 1 else 0) =
              ∑ _s ∈ firsts, 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> omega
          have h2 : ∑ s ∈ firsts, (if isLone p s = true then 1 else 0) = ℓ p := by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro hl; exact hlone_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
          rw [h2, Finset.sum_const, smul_eq_mul] at h1
          dsimp only [d, firsts] at h1 ⊢
          omega
        have hge := Finset.sum_le_sum fun s (_ : s ∈ firsts) ↦ hcls_ge s
        omega
      -- Fiber cardinality bound: `F.card ≤ N ^ (d p)`.
      have hF_card : F.card ≤ N ^ (d p) := by
        let firstSub := {s : Fin (2 * q) // isFirst p s = true}
        let restrict (t : {t : Fin (2 * q) → Fin N // t ∈ F}) : firstSub → Fin N :=
          fun s ↦ t.val s.val
        have hinj : Function.Injective restrict := by
          intro t1 t2 h12
          have ht1 : κ t1.val = p := (Finset.mem_filter.mp t1.property).2
          have ht2 : κ t2.val = p := (Finset.mem_filter.mp t2.property).2
          refine Subtype.ext (funext fun a ↦ ?_)
          let S_a := Finset.univ.filter fun r : Fin (2 * q) ↦ p r a = true
          have hSa_ne : S_a.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hpeq a a).mpr rfl⟩⟩
          let s := S_a.min' hSa_ne
          have hs_mem : s ∈ S_a := Finset.min'_mem S_a hSa_ne
          have hpsa : p s a = true := (Finset.mem_filter.mp hs_mem).2
          have hs_first : isFirst p s = true := by
            simp only [isFirst, decide_eq_true_eq]
            intro r hrs
            cases hprs : p r s
            · rfl
            · have hpra : p r a = true :=
                (hpeq r a).mpr (((hpeq r s).mp hprs).trans ((hpeq s a).mp hpsa))
              have hr_mem : r ∈ S_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpra⟩
              exact absurd (Finset.min'_le S_a r hr_mem) (not_le_of_gt hrs)
          have h1eq : t1.val s = t1.val a := by
            have : κ t1.val s a = true := by rw [ht1]; exact hpsa
            simpa [κ] using this
          have h2eq : t2.val s = t2.val a := by
            have : κ t2.val s a = true := by rw [ht2]; exact hpsa
            simpa [κ] using this
          have hs_eq : t1.val s = t2.val s := congrFun h12 ⟨s, hs_first⟩
          rw [← h1eq, ← h2eq, hs_eq]
        have hle := Fintype.card_le_of_injective restrict hinj
        have hdom : Fintype.card {t : Fin (2 * q) → Fin N // t ∈ F} = F.card :=
          Fintype.card_coe F
        have hcod : Fintype.card (firstSub → Fin N) = N ^ (d p) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          congr 1
          dsimp only [firstSub, d]
          exact Fintype.card_subtype _
        omega
      -- Per-tuple bound using `norm_integral_prod_factors_le` on the lone-slot list `L`.
      let L : List (Fin (2 * q)) := (List.finRange (2 * q)).filter fun s ↦ isLone p s
      have hL_nodup : L.Nodup := (List.nodup_finRange (2 * q)).filter _
      have hL_len : L.length = ℓ p := by
        have hto : L.toFinset = Finset.univ.filter fun s : Fin (2 * q) ↦ isLone p s = true := by
          ext s
          simp [L]
        rw [← List.toFinset_card_of_nodup hL_nodup, hto]
      have hL_le : ℓ p ≤ 2 * q := by
        exact (Finset.card_le_univ _).trans (by simp)
      have hd_le : d p ≤ 2 * q := by
        exact (Finset.card_le_univ _).trans (by simp)
      have hper_tuple (tuple : Fin (2 * q) → Fin N) (ht : tuple ∈ F) :
          ‖(∏ s : Fin (2 * q), wc s (tuple s)) *
            ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖ ≤
          ((N : ℝ) ^ (2 * q))⁻¹ *
            ((8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
              (B ^ (2 * q + ℓ p) + (N : ℝ) ^ (8 * q ^ 2) * errT)) := by
        have hkt : κ tuple = p := (Finset.mem_filter.mp ht).2
        have hw_prod : ‖∏ s : Fin (2 * q), wc s (tuple s)‖ ≤ ((N : ℝ) ^ (2 * q))⁻¹ := by
          rw [norm_prod, ← inv_pow]
          calc ∏ s : Fin (2 * q), ‖wc s (tuple s)‖
              ≤ ∏ _s : Fin (2 * q), (N : ℝ)⁻¹ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ hwc_le s (tuple s)
            _ = ((N : ℝ)⁻¹) ^ (2 * q) := by simp
        have hlone_t : ∀ r ∈ L, ∀ s : Fin (2 * q), s ≠ r →
            (baseTuple tuple s).Fresh (baseTuple tuple r).u := by
          intro r hr s hsr
          have hlr : isLone p r = true := (List.mem_filter.mp hr).2
          have hpsr : p s r = false := by
            have : ∀ u ≠ r, p u r = false := by simpa [isLone] using hlr
            exact this s hsr
          have hne : tuple s ≠ tuple r := by
            intro heq
            have : p s r = true := by rw [← hkt]; simp [κ, heq]
            simp_all
          dsimp only [baseTuple]
          rw [BResFac.u_base, BResFac.fresh_base_iff]
          exact ⟨Finset.notMem_empty _, hne⟩
        have hint_bd := norm_integral_prod_factors_le hN hq μ hz hB_lo hB_hi hM_ge hmean hLp hM
          L 0 (baseTuple tuple) (by omega)
          (fun s ↦ by rw [BResFac.valid_base_iff]; simp) hL_nodup hlone_t
        have hsum_w : ∑ s : Fin (2 * q), (baseTuple tuple s).weight = 2 * q := by
          simp [baseTuple]
        rw [hsum_w, hL_len] at hint_bd
        have hbr_le :
            (((8 * q + 2 : ℝ) ^ (2 * q)) ^ (ℓ p)) ≤ (8 * q + 2 : ℝ) ^ (4 * q ^ 2) := by
          rw [← pow_mul]
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 * q + 2) (by nlinarith)
        rw [norm_mul]
        exact mul_le_mul hw_prod
          (hint_bd.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbr_le (by positivity)) (by positivity)))
          (norm_nonneg _) (by positivity)
      -- Combine fiber size `N ^ (d p)` with `N ^ (2q)` denominator and `2 * d p ≤ 2 * q + ℓ p`.
      have hcomb_good :
          (N : ℝ) ^ (d p) / (N : ℝ) ^ (2 * q) * B ^ (2 * q + ℓ p) ≤ B ^ (4 * q) := by
        have hinvN_le_B : (N : ℝ)⁻¹ ≤ B ^ 2 := by
          have := pow_le_pow_left₀ (inv_nonneg.mpr hsq_pos.le) hB_lo 2
          rwa [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at this
        have hfrac : (N : ℝ) ^ (d p) / (N : ℝ) ^ (2 * q) = ((N : ℝ)⁻¹) ^ (2 * q - d p) := by
          rw [inv_pow]
          conv_lhs => rw [show 2 * q = d p + (2 * q - d p) by omega, pow_add,
            div_mul_eq_div_div, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))),
            one_div]
        rw [hfrac]
        calc ((N : ℝ)⁻¹) ^ (2 * q - d p) * B ^ (2 * q + ℓ p)
            ≤ (B ^ 2) ^ (2 * q - d p) * B ^ (2 * q + ℓ p) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hinvN_le_B _) (by positivity)
          _ = B ^ (2 * (2 * q - d p) + (2 * q + ℓ p)) := by rw [← pow_mul, ← pow_add]
          _ ≤ B ^ (4 * q) := pow_le_pow_of_le_one hB_pos.le hB_le1 (by omega)
      have hcomb_bad : (N : ℝ) ^ (d p) / (N : ℝ) ^ (2 * q) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by exact_mod_cast hN) hd_le
      calc ∑ tuple ∈ F,
              ‖(∏ s : Fin (2 * q), wc s (tuple s)) *
                ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖
          ≤ ∑ _tuple ∈ F,
              (((N : ℝ) ^ (2 * q))⁻¹ *
                ((8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
                  (B ^ (2 * q + ℓ p) + (N : ℝ) ^ (8 * q ^ 2) * errT))) :=
            Finset.sum_le_sum fun t ht ↦ hper_tuple t ht
        _ = (F.card : ℝ) * (((N : ℝ) ^ (2 * q))⁻¹ *
              ((8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
                (B ^ (2 * q + ℓ p) + (N : ℝ) ^ (8 * q ^ 2) * errT))) := by simp
        _ ≤ (N : ℝ) ^ (d p) * (((N : ℝ) ^ (2 * q))⁻¹ *
              ((8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
                (B ^ (2 * q + ℓ p) + (N : ℝ) ^ (8 * q ^ 2) * errT))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (by positivity)
        _ = (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
              ((N : ℝ) ^ (d p) / (N : ℝ) ^ (2 * q) * B ^ (2 * q + ℓ p) +
                (N : ℝ) ^ (d p) / (N : ℝ) ^ (2 * q) * ((N : ℝ) ^ (8 * q ^ 2) * errT)) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
              (B ^ (4 * q) + 1 * ((N : ℝ) ^ (8 * q ^ 2) * errT)) := by
            gcongr
        _ = (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
              (B ^ (4 * q) + (N : ℝ) ^ (8 * q ^ 2) * errT) := by rw [one_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      positivity
  -- Sum over all partitions `p : Fin (2 * q) → Fin (2 * q) → Bool` and simplify constants.
  have hreal_le : ∫ x, ‖S x‖ ^ (2 * q) ∂ν ≤
      (2 : ℝ) ^ (4 * q ^ 2) * (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
        (B ^ (4 * q) + (N : ℝ) ^ (8 * q ^ 2) * errT) := by
    have hnn : 0 ≤ ∫ x, ‖S x‖ ^ (2 * q) ∂ν := integral_nonneg fun _ ↦ by positivity
    calc ∫ x, ‖S x‖ ^ (2 * q) ∂ν
        = ‖((∫ x, ‖S x‖ ^ (2 * q) ∂ν : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ tuple : Fin (2 * q) → Fin N,
            (∏ s : Fin (2 * q), wc s (tuple s)) *
              ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖ := by rw [hint_S_eq]
      _ ≤ ∑ tuple : Fin (2 * q) → Fin N,
            ‖(∏ s : Fin (2 * q), wc s (tuple s)) *
              ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖ := norm_sum_le _ _
      _ = ∑ p : Fin (2 * q) → Fin (2 * q) → Bool,
            ∑ tuple ∈ Finset.univ.filter (fun t : Fin (2 * q) → Fin N ↦ κ t = p),
              ‖(∏ s : Fin (2 * q), wc s (tuple s)) *
                ∫ x, ∏ s : Fin (2 * q), (baseTuple tuple s).eval ν z x ∂ν‖ :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ ≤ ∑ _p : Fin (2 * q) → Fin (2 * q) → Bool,
            ((8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
              (B ^ (4 * q) + (N : ℝ) ^ (8 * q ^ 2) * errT)) :=
          Finset.sum_le_sum fun p _ ↦ hfiber_bound p
      _ = (2 : ℝ) ^ (4 * q ^ 2) * (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 *
            (B ^ (4 * q) + (N : ℝ) ^ (8 * q ^ 2) * errT) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_mul, show 2 * q * (2 * q) = 4 * q ^ 2 by ring]
          ring
  -- Final clean constant simplification.
  have hconst_le : (2 : ℝ) ^ (4 * q ^ 2) * (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0 ≤
      (100 * q : ℝ) ^ (12 * q ^ 2) * M := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (2 : ℝ) ^ (4 * q ^ 2) * (8 * q + 2 : ℝ) ^ (4 * q ^ 2) =
        (16 * q + 4 : ℝ) ^ (4 * q ^ 2) := by rw [← mul_pow]; congr 1; ring
    have h2 : (16 * q + 4 : ℝ) ^ (4 * q ^ 2) ≤ (100 * q : ℝ) ^ (4 * q ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (4 * q ^ 2)
    calc (2 : ℝ) ^ (4 * q ^ 2) * (8 * q + 2 : ℝ) ^ (4 * q ^ 2) * K0
        = ((16 * q + 4 : ℝ) ^ (4 * q ^ 2) * (100 * q : ℝ) ^ (8 * q ^ 2)) * M := by
          rw [h1]; dsimp only [K0]; ring
      _ ≤ ((100 * q : ℝ) ^ (4 * q ^ 2) * (100 * q : ℝ) ^ (8 * q ^ 2)) * M := by gcongr
      _ = (100 * q : ℝ) ^ (12 * q ^ 2) * M := by
          rw [← pow_add]; congr 2; ring
  have hT_le : (N : ℝ) ^ (8 * q ^ 2) * errT ≤
      (3 * (N : ℝ) * Z) ^ (30 * q ^ 2) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal := by
    have hZ1 : 1 ≤ Z := by linarith [norm_nonneg z, inv_nonneg.mpr hz.le]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (3 : ℝ) ^ (8 * q ^ 2 + 2 * q + 1) ≤ (3 : ℝ) ^ (30 * q ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hNpow : (N : ℝ) ^ (8 * q ^ 2) * ((N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1) ≤
        (N : ℝ) ^ (30 * q ^ 2) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by nlinarith)
    have hZpow : Z ^ (16 * q ^ 2 + 2 * q) ≤ Z ^ (30 * q ^ 2) :=
      pow_le_pow_right₀ hZ1 (by nlinarith)
    have hprod : (3 : ℝ) ^ (8 * q ^ 2 + 2 * q + 1) *
        ((N : ℝ) ^ (8 * q ^ 2) * ((N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1)) *
        Z ^ (16 * q ^ 2 + 2 * q) ≤ (3 * (N : ℝ) * Z) ^ (30 * q ^ 2) := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul (mul_le_mul h3 hNpow (by positivity) (by positivity)) hZpow
        (by positivity) (by positivity)
    have hrew : (N : ℝ) ^ (8 * q ^ 2) * errT =
        ((3 : ℝ) ^ (8 * q ^ 2 + 2 * q + 1) *
          ((N : ℝ) ^ (8 * q ^ 2) * ((N : ℝ) ^ 2) ^ (8 * q ^ 2 + 2 * q + 1)) *
          Z ^ (16 * q ^ 2 + 2 * q)) * Real.sqrt (ν (fluctGoodEvent z B)ᶜ).toReal := by
      dsimp only [errT]; rw [mul_pow]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)
  refine hreal_le.trans ?_
  exact mul_le_mul hconst_le (add_le_add le_rfl hT_le) (by positivity) (by positivity)

/-- **Uniform-average `L^{2q}` fluctuation averaging for inverse diagonal resolvent entries.** -/
theorem integral_norm_avg_fluctOp_inv_diag_pow_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB_lo : (Real.sqrt N)⁻¹ ≤ B)
    (hB_hi : 8 * ((2 * q + 1 : ℕ) : ℝ) * B ≤ 1) {M : ℝ} (hM_ge : 1 ≤ M)
    (hmean : ∀ p : BUpIdx N, ∫ w, w ∂(μ p) = 0)
    (hLp : ∀ p : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q ^ 2 + 4 * q) : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q ^ 2 + 4 * q)) ∂(μ p) ≤ M) :
    ∫ x, ‖((N : ℂ)⁻¹) * ∑ i : Fin N, fluctOp (Measure.pi μ) i
        (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q) ∂(Measure.pi μ) ≤
      (100 * q : ℝ) ^ (12 * q ^ 2) * M *
        (B ^ (4 * q) +
          (3 * (N : ℝ) * (1 + ‖z‖ + z.im⁻¹)) ^ (30 * q ^ 2) *
            Real.sqrt ((Measure.pi μ) (fluctGoodEvent z B)ᶜ).toReal) := by
  have h := integral_norm_weighted_fluctOp_inv_diag_pow_le hN hq μ hz hB_lo hB_hi hM_ge hmean hLp
    hM (fun _ ↦ (N : ℂ)⁻¹) (fun _ ↦ by simp)
  simpa only [← Finset.mul_sum] using h

end PartitionAndMain

end ProbabilityTheory
