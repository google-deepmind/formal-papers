module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicMoments
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Isotropic Partial-Expectation Bounds

Integrability of `isoMainTerm` on `isoGoodSet` and the conditional `partialExp (upperTouchSet i)`
odd-degree power-counting bound `norm_partialExp_indicator_isoMainTerm_le`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

variable {N : ℕ}

/-- Pointwise bound on `isoMainTerm` on `isoGoodSet` by a power of `1 + ∑ x, ‖u (isoUPair i x)‖`,
yielding integrability against any bounded measurable function on `Measure.pi`. -/
theorem integrable_mul_indicator_isoMainTerm {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) {K : ℝ} {z : ℂ} {v : Fin N → ℂ} {Φ : ℝ}
    {M a b : ℕ} (i : Fin N)
    (hmom : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M + 2) * (a + b + 1) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m)
    {g : (IsoUIdx N → ℂ) → ℂ} {B_g : ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ u, ‖g u‖ ≤ B_g) :
    Integrable (fun u ↦ g u * Set.indicator (isoGoodSet H P z v Φ i)
      (fun u' ↦ isoMainTerm H P (upperMatrix u') z v M a b i) u)
      (Measure.pi (wignerEntryMeasures H P)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  let q_deg : ℕ := (2 * M + 2) * (a + b + 1)
  have hq_pos : 1 ≤ q_deg := by dsimp only [q_deg]; nlinarith
  let Urow : (IsoUIdx N → ℂ) → ℝ := fun u ↦ 1 + ∑ x : Fin N, ‖u (isoUPair i x)‖
  have hUrow_ge1 (u : IsoUIdx N → ℂ) : 1 ≤ Urow u :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hentry_le (u : IsoUIdx N → ℂ) (x : Fin N) :
      ‖upperMatrix u i x‖ ≤ ‖u (isoUPair i x)‖ := by
    rcases lt_trichotomy i x with hlt | rfl | hgt
    · rw [upperMatrix_apply_of_lt _ hlt, iso_upperPair_of_le hlt.le]
    · rw [upperMatrix_apply_self, iso_upperPair_of_le le_rfl, Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    · rw [upperMatrix_apply_of_gt _ hgt, iso_upperPair_of_lt hgt, norm_star]
  have hentry_col_le (u : IsoUIdx N → ℂ) (x : Fin N) :
      ‖upperMatrix u x i‖ ≤ ‖u (isoUPair i x)‖ := by
    have hher := (isHermitian_upperMatrix u).apply x i
    rw [← hher, norm_star]; exact hentry_le u x
  have hsum_le (u : IsoUIdx N → ℂ) : ∑ x : Fin N, ‖u (isoUPair i x)‖ ≤ Urow u := by
    dsimp only [Urow]; linarith
  -- Pointwise polynomial bound on `isoGoodSet`
  let V2 : ℝ := ∑ c : Fin N, ‖v c‖ ^ 2
  let C_rem : ℝ := 3 * c₂ + 4
  let C_S : ℝ := (M : ℝ) * 2 * (2 * C_rem) ^ M
  let C_T : ℝ := 25 + 9 * V2
  let C_all : ℝ := max B_g 0 * C_S ^ (a + b + 1) * 5 * C_T ^ (a + b)
  have hC_rem_ge1 : 1 ≤ C_rem := by dsimp only [C_rem]; linarith
  have hV2_nn : 0 ≤ V2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC_T_nn : 0 ≤ C_T := by dsimp only [C_T]; linarith
  have hC_S_nn : 0 ≤ C_S := by positivity
  have hpt (u : IsoUIdx N → ℂ) :
      ‖g u * Set.indicator (isoGoodSet H P z v Φ i)
        (fun u' ↦ isoMainTerm H P (upperMatrix u') z v M a b i) u‖ ≤
      C_all * (Urow u) ^ q_deg := by
    by_cases hu : u ∈ isoGoodSet H P z v Φ i
    · rw [Set.indicator_of_mem hu, norm_mul]
      rcases hu with ⟨hV5, _, hG3, _, hD_lo⟩
      have hU1 : 1 ≤ Urow u := hUrow_ge1 u
      have hU_nn : 0 ≤ Urow u := by linarith
      have hLin : ‖isoLin (upperMatrix u) z v i‖ ≤ 5 * Urow u := by
        calc ‖isoLin (upperMatrix u) z v i‖
            ≤ ∑ x : Fin N, ‖upperMatrix u i x * isoVec (upperMatrix u) z v i x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ x : Fin N, ‖u (isoUPair i x)‖ * 5 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hentry_le u x) (hV5 x).1 (norm_nonneg _) (norm_nonneg _)
          _ = 5 * ∑ x : Fin N, ‖u (isoUPair i x)‖ := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ 5 * Urow u := mul_le_mul_of_nonneg_left (hsum_le u) (by norm_num)
      have hRowLin : ‖isoRowLin (upperMatrix u) z v i‖ ≤ 5 * Urow u := by
        calc ‖isoRowLin (upperMatrix u) z v i‖
            ≤ ∑ x : Fin N, ‖isoRowVec (upperMatrix u) z v i x * upperMatrix u x i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ x : Fin N, 5 * ‖u (isoUPair i x)‖ := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hV5 x).2 (hentry_col_le u x) (norm_nonneg _) (by norm_num)
          _ = 5 * ∑ x : Fin N, ‖u (isoUPair i x)‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ 5 * Urow u := mul_le_mul_of_nonneg_left (hsum_le u) (by norm_num)
      have hT : ‖isoT (upperMatrix u) z v i‖ ≤ C_T * (Urow u) ^ 2 := by
        rw [isoT_def]
        have hdiag_bd : ‖∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
            (∑ b' : Fin N, minorResolvent (upperMatrix u) (insert i ∅) z c b' *
              upperMatrix u b' i) *
            (∑ a' : Fin N, upperMatrix u i a' *
              minorResolvent (upperMatrix u) (insert i ∅) z a' c)‖ ≤
            9 * V2 * (Urow u) ^ 2 := by
          calc _ ≤ ∑ c : Fin N, ‖((‖v c‖ ^ 2 : ℝ) : ℂ) *
                (∑ b' : Fin N, minorResolvent (upperMatrix u) (insert i ∅) z c b' *
                  upperMatrix u b' i) *
                (∑ a' : Fin N, upperMatrix u i a' *
                  minorResolvent (upperMatrix u) (insert i ∅) z a' c)‖ := norm_sum_le _ _
            _ ≤ ∑ c : Fin N, ‖v c‖ ^ 2 * (3 * Urow u) * (3 * Urow u) := by
                refine Finset.sum_le_sum fun c _ ↦ ?_
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
                have h1 : ‖∑ b' : Fin N, minorResolvent (upperMatrix u) (insert i ∅) z c b' *
                    upperMatrix u b' i‖ ≤ 3 * Urow u := by
                  calc _ ≤ ∑ b' : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b' *
                        upperMatrix u b' i‖ := norm_sum_le _ _
                    _ ≤ ∑ b' : Fin N, 3 * ‖u (isoUPair i b')‖ := Finset.sum_le_sum fun b' _ ↦ by
                        rw [norm_mul]
                        exact mul_le_mul (hG3 c b') (hentry_col_le u b') (norm_nonneg _)
                          (by norm_num)
                    _ = 3 * ∑ b' : Fin N, ‖u (isoUPair i b')‖ := (Finset.mul_sum _ _ _).symm
                    _ ≤ 3 * Urow u := mul_le_mul_of_nonneg_left (hsum_le u) (by norm_num)
                have h2 : ‖∑ a' : Fin N, upperMatrix u i a' *
                    minorResolvent (upperMatrix u) (insert i ∅) z a' c‖ ≤ 3 * Urow u := by
                  calc _ ≤ ∑ a' : Fin N, ‖upperMatrix u i a' *
                        minorResolvent (upperMatrix u) (insert i ∅) z a' c‖ := norm_sum_le _ _
                    _ ≤ ∑ a' : Fin N, ‖u (isoUPair i a')‖ * 3 := Finset.sum_le_sum fun a' _ ↦ by
                        rw [norm_mul]
                        exact mul_le_mul (hentry_le u a') (hG3 a' c) (norm_nonneg _)
                          (norm_nonneg _)
                    _ = 3 * ∑ a' : Fin N, ‖u (isoUPair i a')‖ := by
                        rw [← Finset.sum_mul, mul_comm]
                    _ ≤ 3 * Urow u := mul_le_mul_of_nonneg_left (hsum_le u) (by norm_num)
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2
                  (norm_nonneg _) (by positivity)
            _ = 9 * V2 * (Urow u) ^ 2 := by
                simp_rw [show ∀ c : Fin N, ‖v c‖ ^ 2 * (3 * Urow u) * (3 * Urow u) =
                  ‖v c‖ ^ 2 * (9 * (Urow u) ^ 2) by intro _; ring, ← Finset.sum_mul]
                dsimp only [V2]; ring
        calc _ ≤ ‖isoRowLin (upperMatrix u) z v i * isoLin (upperMatrix u) z v i‖ +
              ‖∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
                (∑ b' : Fin N, minorResolvent (upperMatrix u) (insert i ∅) z c b' *
                  upperMatrix u b' i) *
                (∑ a' : Fin N, upperMatrix u i a' *
                  minorResolvent (upperMatrix u) (insert i ∅) z a' c)‖ := norm_sub_le _ _
          _ ≤ (5 * Urow u) * (5 * Urow u) + 9 * V2 * (Urow u) ^ 2 := by
              rw [norm_mul]
              exact add_le_add (mul_le_mul hRowLin hLin (norm_nonneg _) (by positivity)) hdiag_bd
          _ = C_T * (Urow u) ^ 2 := by dsimp only [C_T]; ring
      have hR : ‖isoSchurRem H P (upperMatrix u) z i‖ ≤ C_rem * (Urow u) ^ 2 := by
        rw [isoSchurRem_def, isoQuadRow_def]
        have hAii : ‖upperMatrix u i i‖ ≤ Urow u :=
          (hentry_le u i).trans ((Finset.single_le_sum (fun x _ ↦ norm_nonneg (u (isoUPair i x)))
            (Finset.mem_univ i)).trans (hsum_le u))
        have hQ : ‖-(∑ a' : Fin N, ∑ b' : Fin N,
            minorResolvent (upperMatrix u) (insert i ∅) z a' b' *
              (upperMatrix u i a' * upperMatrix u b' i -
                if a' = b' then (wignerEntryVar H P i a' : ℂ) else 0))‖ ≤
            (3 * c₂ + 3) * (Urow u) ^ 2 := by
          rw [norm_neg]
          calc _ ≤ ∑ a' : Fin N, ∑ b' : Fin N,
                ‖minorResolvent (upperMatrix u) (insert i ∅) z a' b' *
                  (upperMatrix u i a' * upperMatrix u b' i -
                    if a' = b' then (wignerEntryVar H P i a' : ℂ) else 0)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
            _ ≤ ∑ a' : Fin N, ∑ b' : Fin N,
                  3 * (‖u (isoUPair i a')‖ * ‖u (isoUPair i b')‖ +
                    if a' = b' then wignerEntryVar H P i a' else 0) := by
                refine Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ ?_
                rw [norm_mul]
                refine mul_le_mul (hG3 a' b') ?_ (norm_nonneg _) (by norm_num)
                refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul]
                  exact mul_le_mul (hentry_le u a') (hentry_col_le u b') (norm_nonneg _)
                    (norm_nonneg _)
                · split_ifs
                  · rw [Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i a')]
                  · simp
            _ = 3 * (∑ a' : Fin N, ‖u (isoUPair i a')‖) ^ 2 +
                  3 * ∑ a' : Fin N, wignerEntryVar H P i a' := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                  Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
            _ ≤ 3 * (Urow u) ^ 2 + 3 * c₂ := by
                have hvar : ∑ a' : Fin N, wignerEntryVar H P i a' ≤ c₂ := by
                  calc ∑ a' : Fin N, wignerEntryVar H P i a'
                      ≤ ∑ _a' : Fin N, (c₂ / N) := Finset.sum_le_sum fun a' _ ↦ by
                        rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i a'
                    _ = c₂ := by
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                          mul_div_cancel₀ _ hN_pos.ne']
                have hsq : (∑ a' : Fin N, ‖u (isoUPair i a')‖) ^ 2 ≤ (Urow u) ^ 2 :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hsum_le u) 2
                nlinarith
            _ ≤ (3 * c₂ + 3) * (Urow u) ^ 2 := by
                have hU2 : 1 ≤ (Urow u) ^ 2 := by nlinarith
                nlinarith
        calc ‖upperMatrix u i i + _‖ ≤ ‖upperMatrix u i i‖ + ‖_‖ := norm_add_le _ _
          _ ≤ Urow u + (3 * c₂ + 3) * (Urow u) ^ 2 := add_le_add hAii hQ
          _ ≤ C_rem * (Urow u) ^ 2 := by dsimp only [C_rem]; nlinarith
      have hDinv : ‖(isoDiagDenom H P (upperMatrix u) z i)⁻¹‖ ≤ 2 := by
        rw [norm_inv, inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      have hS : ‖isoDiagApprox H P (upperMatrix u) z M i‖ ≤ C_S * (Urow u) ^ (2 * M) := by
        rw [isoDiagApprox_def]
        calc _ ≤ ∑ m ∈ Finset.range M,
              ‖(isoDiagDenom H P (upperMatrix u) z i)⁻¹ *
                (-(isoDiagDenom H P (upperMatrix u) z i)⁻¹ *
                  isoSchurRem H P (upperMatrix u) z i) ^ m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range M, 2 * (2 * C_rem) ^ M * (Urow u) ^ (2 * M) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hmM : m ≤ M := (Finset.mem_range.mp hm).le
              rw [norm_mul, norm_pow, norm_mul, norm_neg]
              have hbase : ‖(isoDiagDenom H P (upperMatrix u) z i)⁻¹‖ *
                  ‖isoSchurRem H P (upperMatrix u) z i‖ ≤ 2 * C_rem * (Urow u) ^ 2 := by
                calc _ ≤ 2 * (C_rem * (Urow u) ^ 2) :=
                      mul_le_mul hDinv hR (norm_nonneg _) zero_le_two
                  _ = 2 * C_rem * (Urow u) ^ 2 := by ring
              have hpow : (‖(isoDiagDenom H P (upperMatrix u) z i)⁻¹‖ *
                  ‖isoSchurRem H P (upperMatrix u) z i‖) ^ m ≤
                  (2 * C_rem) ^ M * (Urow u) ^ (2 * M) := by
                calc _ ≤ (2 * C_rem * (Urow u) ^ 2) ^ m :=
                      pow_le_pow_left₀ (by positivity) hbase m
                  _ = (2 * C_rem) ^ m * (Urow u) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
                  _ ≤ (2 * C_rem) ^ M * (Urow u) ^ (2 * M) :=
                      mul_le_mul (pow_le_pow_right₀ (by linarith) hmM)
                        (pow_le_pow_right₀ hU1 (by omega)) (by positivity) (by positivity)
              calc _ ≤ 2 * ((2 * C_rem) ^ M * (Urow u) ^ (2 * M)) :=
                    mul_le_mul hDinv hpow (by positivity) zero_le_two
                _ = 2 * (2 * C_rem) ^ M * (Urow u) ^ (2 * M) := by ring
          _ = C_S * (Urow u) ^ (2 * M) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [C_S]; ring
      have hM_term : ‖isoMainTerm H P (upperMatrix u) z v M a b i‖ ≤
          (C_S ^ (a + b + 1) * 5 * C_T ^ (a + b)) * (Urow u) ^ q_deg := by
        rw [isoMainTerm_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
          norm_pow, norm_star, norm_star]
        have h1 : ‖isoDiagApprox H P (upperMatrix u) z M i‖ ^ (a + 1) *
            ‖isoDiagApprox H P (upperMatrix u) z M i‖ ^ b ≤
            (C_S * (Urow u) ^ (2 * M)) ^ (a + b + 1) := by
          rw [← pow_add, show a + 1 + b = a + b + 1 by omega]
          exact pow_le_pow_left₀ (norm_nonneg _) hS _
        have h2 : ‖isoT (upperMatrix u) z v i‖ ^ a * ‖isoT (upperMatrix u) z v i‖ ^ b ≤
            (C_T * (Urow u) ^ 2) ^ (a + b) := by
          rw [← pow_add]; exact pow_le_pow_left₀ (norm_nonneg _) hT _
        have hexp : 2 * M * (a + b + 1) + 1 + 2 * (a + b) ≤ q_deg := by
          dsimp only [q_deg]; nlinarith
        calc _ = (‖isoDiagApprox H P (upperMatrix u) z M i‖ ^ (a + 1) *
                ‖isoDiagApprox H P (upperMatrix u) z M i‖ ^ b) *
                ‖isoLin (upperMatrix u) z v i‖ *
                (‖isoT (upperMatrix u) z v i‖ ^ a * ‖isoT (upperMatrix u) z v i‖ ^ b) := by ring
          _ ≤ (C_S * (Urow u) ^ (2 * M)) ^ (a + b + 1) * (5 * Urow u) *
                (C_T * (Urow u) ^ 2) ^ (a + b) :=
              mul_le_mul (mul_le_mul h1 hLin (norm_nonneg _) (by positivity)) h2
                (by positivity) (by positivity)
          _ = (C_S ^ (a + b + 1) * 5 * C_T ^ (a + b)) *
                (Urow u) ^ (2 * M * (a + b + 1) + 1 + 2 * (a + b)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_one]; ring
          _ ≤ (C_S ^ (a + b + 1) * 5 * C_T ^ (a + b)) * (Urow u) ^ q_deg :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 hexp) (by positivity)
      calc ‖g u‖ * ‖isoMainTerm H P (upperMatrix u) z v M a b i‖
          ≤ max B_g 0 * ((C_S ^ (a + b + 1) * 5 * C_T ^ (a + b)) * (Urow u) ^ q_deg) :=
            mul_le_mul ((hg_bd u).trans (le_max_left _ _)) hM_term (norm_nonneg _)
              (le_max_right _ _)
        _ = C_all * (Urow u) ^ q_deg := by dsimp only [C_all]; ring
    · rw [Set.indicator_of_notMem hu, mul_zero, norm_zero]
      have hU_nn : 0 ≤ Urow u := by linarith [hUrow_ge1 u]
      have : 0 ≤ C_all := by dsimp only [C_all]; positivity
      positivity
  -- Bound `(Urow u)^q_deg` by `(N + 1)^q_deg * (1 + ∑ x, ‖u (isoUPair i x)‖^q_deg)`
  have hUrow_int : Integrable (fun u : IsoUIdx N → ℂ ↦ (Urow u) ^ q_deg)
      (Measure.pi (wignerEntryMeasures H P)) := by
    have hcoord_int (x : Fin N) :
        Integrable (fun u : IsoUIdx N → ℂ ↦ ‖u (isoUPair i x)‖ ^ q_deg)
          (Measure.pi (wignerEntryMeasures H P)) := by
      have hmp := measurePreserving_eval (wignerEntryMeasures H P) (isoUPair i x)
      have hmeas_entry : Measurable fun ω ↦
          H ω (isoUPair i x).val.1 (isoUPair i x).val.2 := hWd.2.2.2.2.1 _ _
      have hint_H :
          Integrable (fun ω ↦ ‖H ω (isoUPair i x).val.1 (isoUPair i x).val.2‖ ^ q_deg) P := by
        have h1 := (hmom (isoUPair i x).val.1 (isoUPair i x).val.2 q_deg hq_pos le_rfl).1
        have hscale : (fun ω ↦ ‖H ω (isoUPair i x).val.1 (isoUPair i x).val.2‖ ^ q_deg) =
            fun ω ↦ (Real.sqrt N)⁻¹ ^ q_deg *
              ‖(Real.sqrt N : ℂ) * H ω (isoUPair i x).val.1 (isoUPair i x).val.2‖ ^ q_deg := by
          funext ω
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne', one_pow,
            one_mul]
        rw [hscale]; exact h1.const_mul _
      have hint_nu : Integrable (fun c : ℂ ↦ ‖c‖ ^ q_deg)
          (wignerEntryMeasures H P (isoUPair i x)) :=
        (integrable_map_measure (continuous_norm.pow q_deg).aestronglyMeasurable
          hmeas_entry.aemeasurable).mpr hint_H
      exact hmp.integrable_comp_of_integrable hint_nu
    have hdom_int : Integrable (fun u : IsoUIdx N → ℂ ↦
        ((N : ℝ) + 1) ^ q_deg * (1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg))
        (Measure.pi (wignerEntryMeasures H P)) :=
      ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun x _ ↦
        hcoord_int x)).const_mul _
    refine hdom_int.mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (measurable_const.add (Finset.measurable_sum _ fun x _ ↦
        (measurable_pi_apply (isoUPair i x)).norm)).pow_const q_deg |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_nonneg (by linarith [hUrow_ge1 u]) _)]
      have hconv := (convexOn_pow q_deg).map_sum_le
        (t := Finset.univ (α := Option (Fin N)))
        (w := fun _ : Option (Fin N) ↦ ((N : ℝ) + 1)⁻¹)
        (p := fun o : Option (Fin N) ↦
          match o with | none => (1 : ℝ) | some x => ‖u (isoUPair i x)‖)
        (fun _ _ ↦ by positivity)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ (by positivity))
        (fun o _ ↦ by cases o <;> simp [norm_nonneg])
      have hsum1 : ∑ o : Option (Fin N), ((N : ℝ) + 1)⁻¹ *
          (match o with | none => (1 : ℝ) | some x => ‖u (isoUPair i x)‖) =
          Urow u / ((N : ℝ) + 1) := by
        rw [Fintype.sum_option, ← Finset.mul_sum, ← mul_add, div_eq_inv_mul]
      have hsum2 : ∑ o : Option (Fin N), ((N : ℝ) + 1)⁻¹ *
          (match o with | none => (1 : ℝ) | some x => ‖u (isoUPair i x)‖) ^ q_deg =
          ((N : ℝ) + 1)⁻¹ * (1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg) := by
        rw [Fintype.sum_option, one_pow, ← Finset.mul_sum, ← mul_add]
      simp only [smul_eq_mul, hsum1, hsum2, div_pow] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) q_deg)
      rw [mul_div_cancel₀ _ (pow_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) q_deg).ne'] at hmul
      calc (Urow u) ^ q_deg
          ≤ ((N : ℝ) + 1) ^ q_deg *
              (((N : ℝ) + 1)⁻¹ * (1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg)) := hmul
        _ ≤ ((N : ℝ) + 1) ^ q_deg * (1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have hnn : 0 ≤ 1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg :=
              add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
            calc _ ≤ 1 * (1 + ∑ x : Fin N, ‖u (isoUPair i x)‖ ^ q_deg) :=
                  mul_le_mul_of_nonneg_right hinv1 hnn
              _ = _ := one_mul _
  refine (hUrow_int.const_mul C_all).mono' ?_ (.of_forall hpt)
  exact (hg_meas.mul ((measurable_isoMainTerm_upperMatrix H P z v M a b i).indicator
    (measurableSet_isoGoodSet H P z v Φ i))).aestronglyMeasurable

/-- Explicit constant in the conditional `partialExp` bound for `isoMainTerm`. -/
def isoMainTermConst (M k : ℕ) (K c₂ : ℝ) : ℝ :=
  let r_max : ℕ := M * (k + 1)
  let n_max : ℕ := 2 * r_max + (2 * k + 1)
  (M : ℝ) ^ (k + 1) * 2 ^ ((2 * M + 2) * (k + 1)) * (K + 3 * c₂ + 1) ^ r_max *
    (n_max : ℝ) ^ n_max * 3 ^ r_max * 5 ^ (2 * k + 1) * K ^ n_max

theorem isoMainTermConst_nonneg (M k : ℕ) {K c₂ : ℝ} (hK : 0 ≤ K) (hc2 : 0 ≤ c₂) :
    0 ≤ isoMainTermConst M k K c₂ := by
  unfold isoMainTermConst
  dsimp only
  positivity


/-- **Conditional isotropic `partialExp` bound**: for every `u ∈ isoGoodSet H P z v Φ i`,
averaging `isoMainTerm` over the `i`-th row/column `upperTouchSet i` yields the odd-degree
gain `(√N)⁻¹ * Φ^(a + b + 1)`. -/
theorem norm_partialExp_isoMainTerm_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) {K : ℝ} (hK : 1 ≤ K)
    {z : ℂ} {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {Φ : ℝ} (hΦ_lo : (Real.sqrt N)⁻¹ ≤ Φ) (hΦ_hi : Φ ≤ 1)
    {M a b : ℕ} (i : Fin N)
    (hmom : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M + 2) * (a + b + 1) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m)
    {u : IsoUIdx N → ℂ} (hu : u ∈ isoGoodSet H P z v Φ i) :
    ‖partialExp (wignerEntryMeasures H P) (upperTouchSet i)
      (fun u' ↦ isoMainTerm H P (upperMatrix u') z v M a b i) u‖ ≤
      isoMainTermConst M (a + b) K c₂ * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hΦ_nn : 0 ≤ Φ := le_trans (by positivity) hΦ_lo
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  by_cases hM : M = 0
  · subst hM
    simp only [partialExp_def, isoMainTerm_def, isoDiagApprox_def, Finset.range_zero,
      Finset.sum_empty, zero_pow (Nat.succ_ne_zero a), zero_mul, integral_zero, norm_zero]
    have hC := isoMainTermConst_nonneg 0 (a + b) (by linarith : (0 : ℝ) ≤ K) hc2_nn
    exact mul_nonneg (mul_nonneg hC (by positivity)) (pow_nonneg hΦ_nn _)
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM
  let k : ℕ := a + b
  let r_max : ℕ := M * (k + 1)
  let n_max : ℕ := 2 * r_max + (2 * k + 1)
  let q_deg : ℕ := (2 * M + 2) * (k + 1)
  rcases hu with ⟨hV5, hVl2, hG3, hGl2, hD_lo⟩
  -- Set up the `upperTouchSet i` product space `μS`
  let S := {p : IsoUIdx N // p ∈ upperTouchSet i}
  let νS : S → Measure ℂ := fun p ↦ wignerEntryMeasures H P p.val
  let μS : Measure (S → ℂ) := Measure.pi νS
  have hDinv : ‖(isoDiagDenom H P (upperMatrix u) z i)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) zero_lt_two]; linarith
  -- Frozen deterministic quantities independent of `upperTouchSet i`
  let D₀ : ℂ := isoDiagDenom H P (upperMatrix u) z i
  let G₀ : Fin N → Fin N → ℂ := fun x y ↦ minorResolvent (upperMatrix u) (insert i ∅) z x y
  let V₀ : Fin N → ℂ := fun x ↦ isoVec (upperMatrix u) z v i x
  let RV₀ : Fin N → ℂ := fun x ↦ isoRowVec (upperMatrix u) z v i x
  let C₀ : ℂ := ∑ x : Fin N, (wignerEntryVar H P i x : ℂ) * G₀ x x
  have hC0_bd : ‖C₀‖ ≤ 3 * c₂ := by
    calc ‖C₀‖ ≤ ∑ x : Fin N, ‖(wignerEntryVar H P i x : ℂ) * G₀ x x‖ := norm_sum_le _ _
      _ ≤ ∑ x : Fin N, wignerEntryVar H P i x * 3 := Finset.sum_le_sum fun x _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i x)]
          exact mul_le_mul_of_nonneg_left (hG3 x x) (wignerEntryVar_nonneg H P i x)
      _ ≤ ∑ _x : Fin N, (c₂ / N) * 3 := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (by rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i x)
            (by norm_num)
      _ = 3 * c₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  -- Coordinates `q x : S` and row random variables `X x w` and diagonal `Aii w`
  let q : Fin N → S := fun x ↦ ⟨isoUPair i x, upperPair_mem_upperTouchSet_left i x⟩
  have hq_inj : Function.Injective q := by
    intro x y hxy
    have hp : isoUPair i x = isoUPair i y := congr_arg Subtype.val hxy
    by_cases hx : i ≤ x <;> by_cases hy : i ≤ y
    · rw [iso_upperPair_of_le hx, iso_upperPair_of_le hy] at hp
      exact congr_arg (fun p : IsoUIdx N ↦ p.val.2) hp
    · have hlt : y < i := not_le.mp hy
      rw [iso_upperPair_of_le hx, iso_upperPair_of_lt hlt] at hp
      have h1 : i = y := congr_arg (fun p : IsoUIdx N ↦ p.val.1) hp
      exact absurd h1 hlt.ne'
    · have hlt : x < i := not_le.mp hx
      rw [iso_upperPair_of_lt hlt, iso_upperPair_of_le hy] at hp
      have h1 : x = i := congr_arg (fun p : IsoUIdx N ↦ p.val.1) hp
      exact absurd h1 hlt.ne
    · have hltx : x < i := not_le.mp hx
      have hlty : y < i := not_le.mp hy
      rw [iso_upperPair_of_lt hltx, iso_upperPair_of_lt hlty] at hp
      exact congr_arg (fun p : IsoUIdx N ↦ p.val.1) hp
  let p₀ : S := q i
  let phiX : Fin N → ℂ → ℂ := fun x c ↦ if i < x then c else if x < i then star c else 0
  have hphiX_meas (x : Fin N) : Measurable (phiX x) := by
    dsimp only [phiX]; split_ifs
    · exact measurable_id
    · exact Complex.continuous_conj.measurable
    · exact measurable_const
  let X : Fin N → (S → ℂ) → ℂ := fun x w ↦ phiX x (w (q x))
  let Aii : (S → ℂ) → ℂ := fun w ↦ ((w p₀).re : ℂ)
  have hA_rep_self (w : S → ℂ) :
      upperMatrix (replaceSet (upperTouchSet i) u w) i i = Aii w := by
    rw [upperMatrix_apply_self]
    have hp : (⟨(i, i), le_rfl⟩ : IsoUIdx N) = p₀.val := by
      dsimp only [p₀, q]; exact (iso_upperPair_of_le le_rfl).symm
    have hmem : (⟨(i, i), le_rfl⟩ : IsoUIdx N) ∈ upperTouchSet i := hp ▸ p₀.property
    rw [replaceSet_of_mem _ _ _ hmem]
    have hsub : (⟨⟨(i, i), le_rfl⟩, hmem⟩ : S) = p₀ := Subtype.ext hp
    simp only [Aii, hsub]
  have hA_rep_off (w : S → ℂ) (x : Fin N) (hxi : x ≠ i) :
      upperMatrix (replaceSet (upperTouchSet i) u w) i x = X x w := by
    dsimp only [X, phiX]
    rcases lt_or_gt_of_ne (Ne.symm hxi) with hlt | hgt
    · rw [upperMatrix_apply_of_lt _ hlt, ite_eq_left hlt]
      have hp : (⟨(i, x), hlt.le⟩ : IsoUIdx N) = (q x).val := (iso_upperPair_of_le hlt.le).symm
      rw [replaceSet_of_mem _ _ _ (hp ▸ (q x).property)]
      congr 1; exact Subtype.ext hp
    · rw [upperMatrix_apply_of_gt _ hgt, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
      have hp : (⟨(x, i), hgt.le⟩ : IsoUIdx N) = (q x).val := (iso_upperPair_of_lt hgt).symm
      rw [replaceSet_of_mem _ _ _ (hp ▸ (q x).property)]
      congr 2; exact Subtype.ext hp
  have hX_self (w : S → ℂ) : X i w = 0 := by simp [X, phiX]
  -- Independence, measurability, zero mean, and moments for `X` and `Aii` under `μS`
  have hpi : iIndepFun (fun p (w : S → ℂ) ↦ w p) μS :=
    iIndepFun_pi (μ := νS) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hX_indep : iIndepFun X μS := (hpi.precomp hq_inj).comp phiX hphiX_meas
  have hX_meas (x : Fin N) : Measurable (X x) := (hphiX_meas x).comp (measurable_pi_apply (q x))
  have hAii_meas : Measurable Aii :=
    (Complex.continuous_ofReal.comp Complex.continuous_re).measurable.comp (measurable_pi_apply p₀)
  have hX_mean (x : Fin N) : ∫ w, X x w ∂μS = 0 := by
    dsimp only [X, phiX]
    split_ifs with hlt hgt
    · have hmp := measurePreserving_eval νS (q x)
      have h1 := integral_map (μ := μS) (φ := Function.eval (q x)) (f := fun c : ℂ ↦ c)
        (measurable_pi_apply _).aemeasurable aestronglyMeasurable_id
      rw [hmp.map_eq] at h1
      change ∫ w, Function.eval (q x) w ∂μS = 0
      rw [← h1]
      exact integral_wignerEntryMeasures_id_eq_zero hW (q x).val
    · have hmp := measurePreserving_eval νS (q x)
      have h1 := integral_map (μ := μS) (φ := Function.eval (q x))
        (f := fun c : ℂ ↦ starRingEnd ℂ c)
        (measurable_pi_apply _).aemeasurable Complex.continuous_conj.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      change ∫ w, starRingEnd ℂ (Function.eval (q x) w) ∂μS = 0
      rw [← h1, integral_conj, integral_wignerEntryMeasures_id_eq_zero hW (q x).val, map_zero]
    · exact integral_zero _ _
  have hcoord_mom (p : S) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ q_deg) :
      Integrable (fun w : S → ℂ ↦ ‖w p‖ ^ m) μS ∧
        ∫ w : S → ℂ, ‖w p‖ ^ m ∂μS ≤ (K / Real.sqrt N) ^ m := by
    have hmp := measurePreserving_eval νS p
    have hmeas_entry : Measurable fun ω ↦ H ω p.val.val.1 p.val.val.2 := hWd.2.2.2.2.1 _ _
    have hH := hmom p.val.val.1 p.val.val.2 m hm1 hm2
    have hscale (ω : Ω) : ‖H ω p.val.val.1 p.val.val.2‖ ^ m =
        (Real.sqrt N)⁻¹ ^ m * ‖(Real.sqrt N : ℂ) * H ω p.val.val.1 p.val.val.2‖ ^ m := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsqrtN_pos.ne', one_pow, one_mul]
    have hint_H : Integrable (fun ω ↦ ‖H ω p.val.val.1 p.val.val.2‖ ^ m) P := by
      simp_rw [hscale]; exact hH.1.const_mul _
    have hint_nu : Integrable (fun c : ℂ ↦ ‖c‖ ^ m) (νS p) :=
      (integrable_map_measure (continuous_norm.pow m).aestronglyMeasurable
        hmeas_entry.aemeasurable).mpr hint_H
    refine ⟨hmp.integrable_comp_of_integrable hint_nu, ?_⟩
    have h1 := integral_map (μ := μS) (φ := Function.eval p) (f := fun c : ℂ ↦ ‖c‖ ^ m)
      (measurable_pi_apply _).aemeasurable (continuous_norm.pow m).aestronglyMeasurable
    rw [hmp.map_eq] at h1
    have h2 := integral_map (μ := P) (φ := fun ω ↦ H ω p.val.val.1 p.val.val.2)
      (f := fun c : ℂ ↦ ‖c‖ ^ m) hmeas_entry.aemeasurable
      (continuous_norm.pow m).aestronglyMeasurable
    change ∫ w : S → ℂ, ‖Function.eval p w‖ ^ m ∂μS ≤ _
    rw [← h1]
    change ∫ c : ℂ, ‖c‖ ^ m ∂P.map (fun ω ↦ H ω p.val.val.1 p.val.val.2) ≤ _
    rw [h2]
    simp_rw [hscale]
    rw [integral_const_mul, div_eq_mul_inv, mul_pow, mul_comm (K ^ m)]
    exact mul_le_mul_of_nonneg_left hH.2 (by positivity)
  have hX_mom (x : Fin N) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ q_deg) :
      Integrable (fun w ↦ ‖X x w‖ ^ m) μS ∧ ∫ w, ‖X x w‖ ^ m ∂μS ≤ (K / Real.sqrt N) ^ m := by
    by_cases hxi : x = i
    · subst hxi
      simp_rw [hX_self, norm_zero, zero_pow (by omega : m ≠ 0)]
      exact ⟨integrable_zero _ _ _, by simp only [integral_zero]; positivity⟩
    · have hnorm (w : S → ℂ) : ‖X x w‖ = ‖w (q x)‖ := by
        dsimp only [X, phiX]
        rcases lt_or_gt_of_ne (Ne.symm hxi) with hlt | hgt
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, norm_star]
      simp_rw [hnorm]
      exact hcoord_mom (q x) m hm1 hm2
  have hAii_mom (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ q_deg) :
      Integrable (fun w ↦ ‖Aii w‖ ^ m) μS ∧ ∫ w, ‖Aii w‖ ^ m ∂μS ≤ K ^ m := by
    have hcm := hcoord_mom p₀ m hm1 hm2
    have hpt (w : S → ℂ) : ‖Aii w‖ ^ m ≤ ‖w p₀‖ ^ m := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
      dsimp only [Aii]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    have hint : Integrable (fun w ↦ ‖Aii w‖ ^ m) μS :=
      hcm.1.mono' (hAii_meas.norm.pow_const m).aestronglyMeasurable
        (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt w)
    refine ⟨hint, (integral_mono hint hcm.1 hpt).trans (hcm.2.trans ?_)⟩
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h1 : (1 : ℝ) ≤ Real.sqrt N := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      simpa using Real.sqrt_le_sqrt this
    exact div_le_self (by linarith) h1
  -- Rewrite `isoMainTerm` on `replaceSet (upperTouchSet i) u w` using `Aii`, `C₀`, `Qraw`, `X`
  let Qraw : (S → ℂ) → ℂ := fun w ↦
    -(∑ x : Fin N, ∑ y : Fin N, G₀ x y * X x w * star (X y w))
  let wt : Option (Fin N) → ℂ := fun o ↦ match o with
    | none => 1
    | some c => -((‖v c‖ ^ 2 : ℝ) : ℂ)
  let U1 : Option (Fin N) → Fin N → ℂ := fun o x ↦ match o with
    | none => RV₀ x
    | some c => G₀ c x
  let U2 : Option (Fin N) → Fin N → ℂ := fun o y ↦ match o with
    | none => V₀ y
    | some c => G₀ y c
  have hU1_inf (o : Option (Fin N)) (x : Fin N) : ‖U1 o x‖ ≤ 5 := by
    cases o with
    | none => exact (hV5 x).2
    | some c => exact (hG3 c x).trans (by norm_num)
  have hU2_inf (o : Option (Fin N)) (y : Fin N) : ‖U2 o y‖ ≤ 5 := by
    cases o with
    | none => exact (hV5 y).1
    | some c => exact (hG3 y c).trans (by norm_num)
  have hU1_l2 (o : Option (Fin N)) : ∑ x : Fin N, ‖U1 o x‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
    cases o with
    | none => exact hVl2.2
    | some c => exact (hGl2 c).1
  have hU2_l2 (o : Option (Fin N)) : ∑ y : Fin N, ‖U2 o y‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
    cases o with
    | none => exact hVl2.1
    | some c => exact (hGl2 c).2
  have hwt_sum : ∑ o : Option (Fin N), ‖wt o‖ = 2 := by
    rw [Fintype.sum_option]
    simp only [wt, norm_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hv]
    norm_num
  have hSchur_eq (w : S → ℂ) :
      isoSchurRem H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z i =
        (Aii w + C₀) + Qraw w := by
    rw [isoSchurRem_def, hA_rep_self w, isoQuadRow_def]
    have hG_eq (x y : Fin N) :
        minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u w)) (insert i ∅) z x y =
          G₀ x y := indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z x y u w
    simp_rw [hG_eq, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ x : Fin N, ∑ y : Fin N,
        G₀ x y * (upperMatrix (replaceSet (upperTouchSet i) u w) i x *
          upperMatrix (replaceSet (upperTouchSet i) u w) y i) =
        ∑ x : Fin N, ∑ y : Fin N, G₀ x y * X x w * star (X y w) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxi : x = i
      · subst hxi
        have h0 : G₀ x y = 0 :=
          minorResolvent_apply_of_mem_left _ (insert x ∅) z (Finset.mem_insert_self x ∅) y
        rw [h0, zero_mul, zero_mul, zero_mul]
      · by_cases hyi : y = i
        · subst hyi
          have h0 : G₀ x y = 0 :=
            minorResolvent_apply_of_mem_right _ (insert y ∅) z x (Finset.mem_insert_self y ∅)
          rw [h0, zero_mul, zero_mul, zero_mul]
        · have hher := (isHermitian_upperMatrix (replaceSet (upperTouchSet i) u w)).apply y i
          rw [← hher, hA_rep_off w x hxi, hA_rep_off w y hyi]; ring
    have h2 : ∑ x : Fin N, ∑ y : Fin N,
        G₀ x y * (if x = y then (wignerEntryVar H P i x : ℂ) else 0) = C₀ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [mul_ite, mul_comm]
    rw [h1, h2]; dsimp only [Qraw]; ring
  have hLin_eq (w : S → ℂ) :
      isoLin (upperMatrix (replaceSet (upperTouchSet i) u w)) z v i =
        ∑ x : Fin N, V₀ x * X x w := by
    rw [isoLin_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hV_eq : isoVec (upperMatrix (replaceSet (upperTouchSet i) u w)) z v i x = V₀ x :=
      indepOf_isoVec z v i x u w
    rw [hV_eq]
    by_cases hxi : x = i
    · subst hxi; simp [V₀]
    · rw [hA_rep_off w x hxi]; ring
  have hT_eq (w : S → ℂ) :
      isoT (upperMatrix (replaceSet (upperTouchSet i) u w)) z v i =
        ∑ o : Option (Fin N), wt o *
          (∑ x : Fin N, U1 o x * star (X x w)) * (∑ y : Fin N, U2 o y * X y w) := by
    rw [isoT_def, Fintype.sum_option]
    have hRowLin_eq : isoRowLin (upperMatrix (replaceSet (upperTouchSet i) u w)) z v i =
        ∑ x : Fin N, RV₀ x * star (X x w) := by
      rw [isoRowLin_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hRV_eq : isoRowVec (upperMatrix (replaceSet (upperTouchSet i) u w)) z v i x = RV₀ x :=
        indepOf_isoRowVec z v i x u w
      rw [hRV_eq]
      by_cases hxi : x = i
      · subst hxi; simp [RV₀]
      · have hher := (isHermitian_upperMatrix (replaceSet (upperTouchSet i) u w)).apply x i
        rw [← hher, hA_rep_off w x hxi]
    rw [hRowLin_eq, hLin_eq w, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    dsimp only [wt, U1, U2]
    rw [one_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcol : ∑ b' : Fin N,
        minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u w)) (insert i ∅) z c b' *
          upperMatrix (replaceSet (upperTouchSet i) u w) b' i =
        ∑ x : Fin N, G₀ c x * star (X x w) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hG_eq :
          minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u w)) (insert i ∅) z c x =
            G₀ c x := indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z c x u w
      rw [hG_eq]
      by_cases hxi : x = i
      · subst hxi
        have h0 : G₀ c x = 0 :=
          minorResolvent_apply_of_mem_right _ (insert x ∅) z c (Finset.mem_insert_self x ∅)
        rw [h0, zero_mul, zero_mul]
      · have hher := (isHermitian_upperMatrix (replaceSet (upperTouchSet i) u w)).apply x i
        rw [← hher, hA_rep_off w x hxi]
    have hrow : ∑ a' : Fin N, upperMatrix (replaceSet (upperTouchSet i) u w) i a' *
        minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u w)) (insert i ∅) z a' c =
        ∑ y : Fin N, G₀ y c * X y w := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hG_eq :
          minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u w)) (insert i ∅) z y c =
            G₀ y c := indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z y c u w
      rw [hG_eq]
      by_cases hyi : y = i
      · subst hyi
        have h0 : G₀ y c = 0 :=
          minorResolvent_apply_of_mem_left _ (insert y ∅) z (Finset.mem_insert_self y ∅) c
        rw [h0, mul_zero, zero_mul]
      · rw [hA_rep_off w y hyi]; ring
    rw [hcol, hrow]; ring
  -- Key single-term bound: for any `e₁ e₂ j₁ j₂` and `g : Fin k → Option (Fin N)`,
  -- decoupling `F_diag` from `F_off` via independence of `p₀` from `univ.erase p₀`
  have hsingle (e₁ e₂ j₁ j₂ : ℕ) (he : e₁ + e₂ + (j₁ + j₂) ≤ r_max)
      (g : Fin k → Option (Fin N)) :
      let F_diag : (S → ℂ) → ℂ := fun w ↦ (Aii w + C₀) ^ e₁ * star (Aii w + C₀) ^ e₂
      let F_off : (S → ℂ) → ℂ := fun w ↦
        Qraw w ^ j₁ * star (Qraw w) ^ j₂ *
          (∑ x : Fin N, V₀ x * X x w) *
          ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
            ((∑ x : Fin N, U1 (g l) x * star (X x w)) * (∑ y : Fin N, U2 (g l) y * X y w))
      Integrable (fun w ↦ F_diag w * F_off w) μS ∧
        ‖∫ w, F_diag w * F_off w ∂μS‖ ≤
          (K + 3 * c₂ + 1) ^ r_max *
            ((n_max : ℝ) ^ n_max * 3 ^ r_max * 5 ^ (2 * k + 1) * K ^ n_max) *
            (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
    intro F_diag F_off
    -- Rewrite `F_off` in canonical `(∏ quad) * (∏ lin)` form
    let r : ℕ := j₁ + j₂
    have hr_le : r ≤ r_max := by dsimp only [r]; omega
    have hn_le : 2 * r + (2 * k + 1) ≤ q_deg := by
      dsimp only [q_deg, r_max] at hr_le ⊢; nlinarith
    let Bmat : Fin r → Fin N → Fin N → ℂ := fun s x y ↦
      if s.val < j₁ then -G₀ x y else -star (G₀ y x)
    let Wvec : Fin (2 * k + 1) → Fin N → ℂ := fun j x ↦
      if h0 : j.val = 0 then V₀ x
      else
        let l : Fin k := ⟨(j.val - 1) / 2, by omega⟩
        if (j.val - 1) % 2 = 0 then isoMaybeConj (decide (a ≤ l.val)) (U1 (g l) x)
        else isoMaybeConj (decide (a ≤ l.val)) (U2 (g l) x)
    let sgnL : Fin (2 * k + 1) → Bool := fun j ↦
      if h0 : j.val = 0 then false
      else
        let l : Fin k := ⟨(j.val - 1) / 2, by omega⟩
        if (j.val - 1) % 2 = 0 then !(decide (a ≤ l.val))
        else decide (a ≤ l.val)
    have hF_off_eq (w : S → ℂ) :
        F_off w =
          (∏ s : Fin r, ∑ x : Fin N, ∑ y : Fin N, Bmat s x y * (X x w * star (X y w))) *
          (∏ j : Fin (2 * k + 1), ∑ x : Fin N, Wvec j x * isoMaybeConj (sgnL j) (X x w)) := by
      have hQ1 : Qraw w = ∑ x : Fin N, ∑ y : Fin N, (-G₀ x y) * (X x w * star (X y w)) := by
        dsimp only [Qraw]; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hQ2 : star (Qraw w) =
          ∑ x : Fin N, ∑ y : Fin N, (-star (G₀ y x)) * (X x w * star (X y w)) := by
        dsimp only [Qraw]
        rw [star_neg, star_sum, ← Finset.sum_neg_distrib]
        simp_rw [star_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [star_mul, star_mul, star_star]; ring
      have hprod_Q :
          ∏ s : Fin r, ∑ x : Fin N, ∑ y : Fin N, Bmat s x y * (X x w * star (X y w)) =
          Qraw w ^ j₁ * star (Qraw w) ^ j₂ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin r ↦ s.val < j₁)]
        congr 1
        · have hcard : (Finset.univ.filter fun s : Fin r ↦ s.val < j₁).card = j₁ := by
            calc _ = (Finset.univ : Finset (Fin j₁)).card :=
                  Finset.card_bij (fun s hs ↦ (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin j₁))
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                    (fun m _ ↦ ⟨⟨m.val, by omega⟩, by simp [m.isLt], Fin.ext rfl⟩)
              _ = j₁ := by simp
          calc _ = ∏ _s ∈ Finset.univ.filter (fun s : Fin r ↦ s.val < j₁), Qraw w :=
                Finset.prod_congr rfl fun s hs ↦ by
                  have hlt : s.val < j₁ := (Finset.mem_filter.mp hs).2
                  rw [hQ1]; exact Finset.sum_congr rfl fun x _ ↦
                    Finset.sum_congr rfl fun y _ ↦ by simp [Bmat, hlt]
            _ = Qraw w ^ j₁ := by rw [Finset.prod_const, hcard]
        · have hcard : (Finset.univ.filter fun s : Fin r ↦ ¬ s.val < j₁).card = j₂ := by
            calc _ = (Finset.univ : Finset (Fin j₂)).card :=
                  Finset.card_bij
                    (fun s hs ↦ (⟨s.val - j₁, by
                      have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin j₂))
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun s₁ hs₁ s₂ hs₂ h ↦ by
                      have h1 := (Finset.mem_filter.mp hs₁).2
                      have h2 := (Finset.mem_filter.mp hs₂).2
                      have hv := Fin.mk.inj h
                      exact Fin.ext (by omega))
                    (fun m _ ↦ ⟨⟨j₁ + m.val, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
              _ = j₂ := by simp
          calc _ = ∏ _s ∈ Finset.univ.filter (fun s : Fin r ↦ ¬ s.val < j₁), star (Qraw w) :=
                Finset.prod_congr rfl fun s hs ↦ by
                  have hge : ¬ s.val < j₁ := (Finset.mem_filter.mp hs).2
                  rw [hQ2]; exact Finset.sum_congr rfl fun x _ ↦
                    Finset.sum_congr rfl fun y _ ↦ by simp [Bmat, hge]
            _ = star (Qraw w) ^ j₂ := by rw [Finset.prod_const, hcard]
      have hprod_L :
          ∏ j : Fin (2 * k + 1), ∑ x : Fin N, Wvec j x * isoMaybeConj (sgnL j) (X x w) =
          (∑ x : Fin N, V₀ x * X x w) *
            ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
              ((∑ x : Fin N, U1 (g l) x * star (X x w)) *
               (∑ y : Fin N, U2 (g l) y * X y w)) := by
        rw [Fin.prod_univ_succ]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : Fin (2 * k) ↦ j.val % 2 = 0)]
        have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ j.val % 2 = 0),
            ∑ x : Fin N, Wvec j.succ x * isoMaybeConj (sgnL j.succ) (X x w) =
            ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
              (∑ x : Fin N, U1 (g l) x * star (X x w)) := by
          refine Finset.prod_bij (fun (j : Fin (2 * k)) _ ↦ (⟨j.val / 2, by omega⟩ : Fin k))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a₁ ha₁ a₂ ha₂ h ↦ by
              have h1 := (Finset.mem_filter.mp ha₁).2
              have h2 := (Finset.mem_filter.mp ha₂).2
              have hv := Fin.mk.inj h
              exact Fin.ext (by omega))
            (fun l _ ↦ ⟨⟨2 * l.val, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
            fun j hj ↦ by
              have hev : j.val % 2 = 0 := (Finset.mem_filter.mp hj).2
              cases hdec : decide (a ≤ j.val / 2)
              · simp only [Wvec, sgnL, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel, hev, ↓reduceIte, hdec, Bool.not_false,
                  isoMaybeConj_false, isoMaybeConj_true]
              · simp only [Wvec, sgnL, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel, hev, ↓reduceIte, hdec, Bool.not_true,
                  isoMaybeConj_false, isoMaybeConj_true, star_sum, star_mul, star_star]
                exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ ¬ j.val % 2 = 0),
            ∑ x : Fin N, Wvec j.succ x * isoMaybeConj (sgnL j.succ) (X x w) =
            ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (∑ y : Fin N, U2 (g l) y * X y w) := by
          refine Finset.prod_bij (fun (j : Fin (2 * k)) _ ↦ (⟨j.val / 2, by omega⟩ : Fin k))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a₁ ha₁ a₂ ha₂ h ↦ by
              have h1 := (Finset.mem_filter.mp ha₁).2
              have h2 := (Finset.mem_filter.mp ha₂).2
              have hv := Fin.mk.inj h
              exact Fin.ext (by omega))
            (fun l _ ↦ ⟨⟨2 * l.val + 1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
            fun j hj ↦ by
              have hodd : ¬ j.val % 2 = 0 := (Finset.mem_filter.mp hj).2
              cases hdec : decide (a ≤ j.val / 2)
              · simp only [Wvec, sgnL, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel, hodd, ↓reduceIte, hdec, isoMaybeConj_false]
              · simp only [Wvec, sgnL, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel, hodd, ↓reduceIte, hdec, isoMaybeConj_true,
                  star_sum, star_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hp1, hp2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        cases decide (a ≤ l.val)
        · simp only [isoMaybeConj_false]
        · simp only [isoMaybeConj_true, star_mul]; rw [mul_comm]
      rw [hprod_Q, hprod_L]; dsimp only [F_off]; ring
    -- Integrability and norm bound for `F_diag`
    have hF_diag_meas : Measurable F_diag :=
      ((hAii_meas.add measurable_const).pow_const e₁).mul
        ((Complex.continuous_conj.measurable.comp (hAii_meas.add measurable_const)).pow_const e₂)
    have hF_diag_int_bd : Integrable F_diag μS ∧
        ‖∫ w, F_diag w ∂μS‖ ≤ (K + 3 * c₂) ^ (e₁ + e₂) := by
      have hnorm (w : S → ℂ) : ‖F_diag w‖ ≤
          ∑ m ∈ Finset.range (e₁ + e₂ + 1),
            (Nat.choose (e₁ + e₂) m : ℝ) * ‖Aii w‖ ^ m * (3 * c₂) ^ (e₁ + e₂ - m) := by
        rw [show ‖F_diag w‖ = ‖Aii w + C₀‖ ^ (e₁ + e₂) by
          dsimp only [F_diag]
          rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add]]
        calc ‖Aii w + C₀‖ ^ (e₁ + e₂)
            ≤ (‖Aii w‖ + 3 * c₂) ^ (e₁ + e₂) :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
                (add_le_add le_rfl hC0_bd)) _
          _ = ∑ m ∈ Finset.range (e₁ + e₂ + 1),
                ‖Aii w‖ ^ m * (3 * c₂) ^ (e₁ + e₂ - m) * (Nat.choose (e₁ + e₂) m : ℝ) :=
              add_pow _ _ _
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm_int (m : ℕ) (hm : m ∈ Finset.range (e₁ + e₂ + 1)) :
          Integrable (fun w ↦ (Nat.choose (e₁ + e₂) m : ℝ) * ‖Aii w‖ ^ m *
            (3 * c₂) ^ (e₁ + e₂ - m)) μS := by
        have hme : m ≤ e₁ + e₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [pow_zero, mul_one]; exact integrable_const _
        · have hm_q : m ≤ q_deg := by dsimp only [q_deg, r_max] at he ⊢; nlinarith
          exact ((hAii_mom m hmpos hm_q).1.const_mul _).mul_const _
      have hdom : Integrable (fun w ↦ ∑ m ∈ Finset.range (e₁ + e₂ + 1),
          (Nat.choose (e₁ + e₂) m : ℝ) * ‖Aii w‖ ^ m * (3 * c₂) ^ (e₁ + e₂ - m)) μS :=
        integrable_finsetSum _ hterm_int
      have hint : Integrable F_diag μS :=
        hdom.mono' hF_diag_meas.aestronglyMeasurable (.of_forall hnorm)
      refine ⟨hint, (norm_integral_le_integral_norm _).trans
        ((integral_mono hint.norm hdom hnorm).trans ?_)⟩
      rw [integral_finsetSum _ hterm_int]
      calc ∑ m ∈ Finset.range (e₁ + e₂ + 1),
            ∫ w, (Nat.choose (e₁ + e₂) m : ℝ) * ‖Aii w‖ ^ m * (3 * c₂) ^ (e₁ + e₂ - m) ∂μS
          ≤ ∑ m ∈ Finset.range (e₁ + e₂ + 1),
              K ^ m * (3 * c₂) ^ (e₁ + e₂ - m) * (Nat.choose (e₁ + e₂) m : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hme : m ≤ e₁ + e₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [integral_mul_const, integral_const_mul]
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]; linarith
            · have hm_q : m ≤ q_deg := by dsimp only [q_deg, r_max] at he ⊢; nlinarith
              have hle := (hAii_mom m hmpos hm_q).2
              have hmul := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Nat.choose (e₁ + e₂) m)))
                (pow_nonneg (by positivity : 0 ≤ 3 * c₂) (e₁ + e₂ - m))
              linarith
        _ = (K + 3 * c₂) ^ (e₁ + e₂) := (add_pow K (3 * c₂) (e₁ + e₂)).symm
    -- Integrability and odd-degree power-counting bound for `F_off`
    have hX_int_all (x : Fin N) (m : ℕ) (hm : m ≤ 2 * r + (2 * k + 1)) :
        Integrable (fun w ↦ ‖X x w‖ ^ m) μS := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp only [pow_zero]; exact integrable_const _
      · exact (hX_mom x m hmpos (hm.trans hn_le)).1
    have hF_off_int : Integrable F_off μS := by
      change Integrable (fun w ↦ F_off w) μS
      simp_rw [hF_off_eq]
      exact integrable_quad_prod_mul_lin_prod r k hX_indep hX_meas hX_int_all Bmat Wvec sgnL
    have hF_off_bd : ‖∫ w, F_off w ∂μS‖ ≤
        ((n_max : ℝ) ^ n_max * 3 ^ r_max * 5 ^ (2 * k + 1) * K ^ n_max) *
          (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
      simp_rw [hF_off_eq]
      have hpc := norm_integral_quad_prod_mul_lin_prod_le hN r k hX_indep hX_meas hX_mean
        (by linarith) (C_B := 3) (C_w := 5) (by norm_num) (by norm_num) hΦ_lo hΦ_hi
        hX_int_all (fun x m hm2 hm_hi ↦ (hX_mom x m (by omega) (hm_hi.trans hn_le)).2)
        Bmat (fun s x y ↦ by
          dsimp only [Bmat]
          split_ifs
          · rw [norm_neg]; exact hG3 x y
          · rw [norm_neg, norm_star]; exact hG3 y x)
        Wvec sgnL
        (fun j x ↦ by
          dsimp only [Wvec]
          split_ifs
          · exact (hV5 x).1
          · rw [norm_isoMaybeConj]; exact hU1_inf _ x
          · rw [norm_isoMaybeConj]; exact hU2_inf _ x)
        (fun j ↦ by
          dsimp only [Wvec]
          split_ifs
          · exact hVl2.1
          · simp_rw [norm_isoMaybeConj]; exact hU1_l2 _
          · simp_rw [norm_isoMaybeConj]; exact hU2_l2 _)
      refine hpc.trans ?_
      have hn_le_nmax : 2 * r + (2 * k + 1) ≤ n_max := by dsimp only [n_max]; omega
      have h1 :
          ((2 * r + (2 * k + 1) : ℝ) ^ (2 * r + (2 * k + 1))) ≤ (n_max : ℝ) ^ n_max := by
        have hbase : (2 * r + (2 * k + 1) : ℝ) ≤ (n_max : ℝ) := by exact_mod_cast hn_le_nmax
        have hge1 : (1 : ℝ) ≤ (n_max : ℝ) := by
          have : 1 ≤ n_max := by dsimp only [n_max]; omega
          exact_mod_cast this
        calc ((2 * r + (2 * k + 1) : ℝ) ^ (2 * r + (2 * k + 1)))
            ≤ (n_max : ℝ) ^ (2 * r + (2 * k + 1)) := pow_le_pow_left₀ (by positivity) hbase _
          _ ≤ (n_max : ℝ) ^ n_max := pow_le_pow_right₀ hge1 hn_le_nmax
      have h2 : (3 : ℝ) ^ r ≤ 3 ^ r_max := pow_le_pow_right₀ (by norm_num) hr_le
      have h3 : K ^ (2 * r + (2 * k + 1)) ≤ K ^ n_max := pow_le_pow_right₀ hK hn_le_nmax
      have hprod_le :
          ((2 * r + (2 * k + 1) : ℝ) ^ (2 * r + (2 * k + 1))) * (3 : ℝ) ^ r *
            (5 : ℝ) ^ (2 * k + 1) * K ^ (2 * r + (2 * k + 1)) ≤
          (n_max : ℝ) ^ n_max * (3 : ℝ) ^ r_max * (5 : ℝ) ^ (2 * k + 1) * K ^ n_max := by
        gcongr
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le (by positivity))
        (by positivity)
    -- Decouple `F_diag` and `F_off` via independence of `{p₀}` and `Finset.univ.erase p₀`
    have hind : IndepFun F_diag F_off μS := by
      let S' : Finset S := Finset.univ.erase p₀
      have hind_sets := hpi.indepFun_finset {p₀} S' (by simp [S'])
        (fun _ ↦ measurable_pi_apply _)
      let φ₁ : (({p₀} : Finset S) → ℂ) → ℂ := fun y ↦
        (((y ⟨p₀, Finset.mem_singleton_self p₀⟩).re : ℂ) + C₀) ^ e₁ *
        star (((y ⟨p₀, Finset.mem_singleton_self p₀⟩).re : ℂ) + C₀) ^ e₂
      let Xer : Fin N → (S' → ℂ) → ℂ := fun x y ↦
        if h : x = i then 0
        else phiX x
          (y ⟨q x, Finset.mem_erase.mpr ⟨fun hq ↦ h (hq_inj hq), Finset.mem_univ _⟩⟩)
      let φ₂ : (S' → ℂ) → ℂ := fun y ↦
        (∏ s : Fin r, ∑ x : Fin N, ∑ y' : Fin N, Bmat s x y' * (Xer x y * star (Xer y' y))) *
        (∏ j : Fin (2 * k + 1), ∑ x : Fin N, Wvec j x * isoMaybeConj (sgnL j) (Xer x y))
      have hφ₁_meas : Measurable φ₁ := by
        have h0 : Measurable fun y : ({p₀} : Finset S) → ℂ ↦
            (((y ⟨p₀, Finset.mem_singleton_self p₀⟩).re : ℂ) + C₀) :=
          ((Complex.continuous_ofReal.comp Complex.continuous_re).measurable.comp
            (measurable_pi_apply _)).add measurable_const
        exact (h0.pow_const e₁).mul ((Complex.continuous_conj.measurable.comp h0).pow_const e₂)
      have hXer_meas (x : Fin N) : Measurable (Xer x) := by
        dsimp only [Xer]; split_ifs
        · exact measurable_const
        · exact (hphiX_meas x).comp (measurable_pi_apply _)
      have hφ₂_meas : Measurable φ₂ := by
        refine (Finset.measurable_prod _ fun s _ ↦ Finset.measurable_sum _ fun x _ ↦
          Finset.measurable_sum _ fun y' _ ↦ ?_).mul
          (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_sum _ fun x _ ↦ ?_)
        · exact measurable_const.mul ((hXer_meas x).mul
            (Complex.continuous_conj.measurable.comp (hXer_meas y')))
        · exact measurable_const.mul ((measurable_isoMaybeConj (sgnL j)).comp (hXer_meas x))
      have hcomp1 : F_diag = φ₁ ∘ (fun w (p : ({p₀} : Finset S)) ↦ w p.val) := rfl
      have hcomp2 : F_off = φ₂ ∘ (fun w (p : S') ↦ w p.val) := by
        funext w
        rw [hF_off_eq w]
        dsimp only [Function.comp_apply, φ₂]
        have hXer_eq (x : Fin N) : Xer x (fun p ↦ w p.val) = X x w := by
          dsimp only [Xer]
          split_ifs with hxi
          · subst hxi; exact (hX_self w).symm
          · rfl
        simp_rw [hXer_eq]
      rw [hcomp1, hcomp2]
      exact hind_sets.comp hφ₁_meas hφ₂_meas
    refine ⟨hind.integrable_mul hF_diag_int_bd.1 hF_off_int, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hF_diag_int_bd.1.aestronglyMeasurable
      hF_off_int.aestronglyMeasurable, norm_mul]
    have hdiag_mono : (K + 3 * c₂) ^ (e₁ + e₂) ≤ (K + 3 * c₂ + 1) ^ r_max :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc ‖∫ w, F_diag w ∂μS‖ * ‖∫ w, F_off w ∂μS‖
        ≤ (K + 3 * c₂ + 1) ^ r_max *
            (((n_max : ℝ) ^ n_max * 3 ^ r_max * 5 ^ (2 * k + 1) * K ^ n_max) *
              (Real.sqrt N)⁻¹ * Φ ^ (k + 1)) :=
          mul_le_mul (hF_diag_int_bd.2.trans hdiag_mono) hF_off_bd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Expand `isoMainTerm` as a finite linear combination of the decoupled terms `hsingle`
  let sgnS : Fin (k + 1) → Bool := fun t ↦ decide (a + 1 ≤ t.val)
  have hexpand_main (w : S → ℂ) :
      isoMainTerm H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z v M a b i =
        ∑ f : Fin (k + 1) → Fin M,
          (∏ t : Fin (k + 1), isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ (f t).val)) *
          ∑ j₁ ∈ Finset.range ((∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) + 1),
          ∑ j₂ ∈ Finset.range ((∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) + 1),
            ((Nat.choose (∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) j₁ : ℝ) : ℂ) *
            ((Nat.choose (∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) j₂ : ℝ) : ℂ) *
          ∑ g : Fin k → Option (Fin N),
            (∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (wt (g l))) *
            (((Aii w + C₀) ^
                ((∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) - j₁) *
              star (Aii w + C₀) ^
                ((∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) - j₂)) *
             (Qraw w ^ j₁ * star (Qraw w) ^ j₂ *
               (∑ x : Fin N, V₀ x * X x w) *
               ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
                 ((∑ x : Fin N, U1 (g l) x * star (X x w)) *
                  (∑ y : Fin N, U2 (g l) y * X y w)))) := by
    rw [isoMainTerm_def, hLin_eq w, hT_eq w]
    have hD_eq : isoDiagDenom H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z i = D₀ :=
      indepOf_isoDiagDenom H P z i u w
    have hS_eq : isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i =
        ∑ m : Fin M, D₀⁻¹ * (-D₀⁻¹) ^ m.val * ((Aii w + C₀) + Qraw w) ^ m.val := by
      rw [isoDiagApprox_def, hD_eq, hSchur_eq w, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
    have hS_prod :
        isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i ^ (a + 1) *
          star (isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i) ^ b =
        ∑ f : Fin (k + 1) → Fin M,
          (∏ t : Fin (k + 1), isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ (f t).val)) *
            (((Aii w + C₀) + Qraw w) ^
                (∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) *
             star ((Aii w + C₀) + Qraw w) ^
                (∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0)) := by
      have hsplit_pow :
          isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i ^ (a + 1) *
            star (isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i) ^ b =
          ∏ t : Fin (k + 1), isoMaybeConj (sgnS t)
            (∑ m : Fin M, D₀⁻¹ * (-D₀⁻¹) ^ m.val * ((Aii w + C₀) + Qraw w) ^ m.val) := by
        rw [← hS_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun t : Fin (k + 1) ↦ t.val < a + 1)]
        have hc1 : (Finset.univ.filter fun t : Fin (k + 1) ↦ t.val < a + 1).card = a + 1 := by
          calc _ = (Finset.univ : Finset (Fin (a + 1))).card :=
                Finset.card_bij (fun t ht ↦ (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (a + 1)))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun m _ ↦ ⟨⟨m.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
            _ = a + 1 := by simp
        have hc2 : (Finset.univ.filter fun t : Fin (k + 1) ↦ ¬ t.val < a + 1).card = b := by
          calc _ = (Finset.univ : Finset (Fin b)).card :=
                Finset.card_bij
                  (fun t ht ↦ (⟨t.val - (a + 1), by
                    have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin b))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun t₁ ht₁ t₂ ht₂ h ↦ by
                    have h1 := (Finset.mem_filter.mp ht₁).2
                    have h2 := (Finset.mem_filter.mp ht₂).2
                    have hv := Fin.mk.inj h
                    exact Fin.ext (by omega))
                  (fun m _ ↦ ⟨⟨a + 1 + m.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩)
            _ = b := by simp
        congr 1
        · calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ t.val < a + 1),
                isoDiagApprox H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i := by
                rw [Finset.prod_const, hc1]
            _ = _ := Finset.prod_congr rfl fun t ht ↦ by
                have hlt : t.val < a + 1 := (Finset.mem_filter.mp ht).2
                have hdec : sgnS t = false := by simp [sgnS]; omega
                rw [hdec]; rfl
        · calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ ¬ t.val < a + 1),
                star (isoDiagApprox H P
                  (upperMatrix (replaceSet (upperTouchSet i) u w)) z M i) := by
                rw [Finset.prod_const, hc2]
            _ = _ := Finset.prod_congr rfl fun t ht ↦ by
                have hge : a + 1 ≤ t.val := not_lt.mp (Finset.mem_filter.mp ht).2
                have hdec : sgnS t = true := by simp [sgnS]; omega
                rw [hdec]; rfl
      rw [hsplit_pow]
      have hpush (t : Fin (k + 1)) :
          isoMaybeConj (sgnS t)
            (∑ m : Fin M, D₀⁻¹ * (-D₀⁻¹) ^ m.val * ((Aii w + C₀) + Qraw w) ^ m.val) =
          ∑ m : Fin M, isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ m.val) *
            isoMaybeConj (sgnS t) (((Aii w + C₀) + Qraw w) ^ m.val) := by
        cases sgnS t
        · simp only [isoMaybeConj_false]
        · simp only [isoMaybeConj_true, star_sum, star_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp_rw [hpush]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun t : Fin (k + 1) ↦ t.val < a + 1)]
      congr 1
      · have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ t.val < a + 1),
            isoMaybeConj (sgnS t) (((Aii w + C₀) + Qraw w) ^ (f t).val) =
            ∏ t : Fin (k + 1), ((Aii w + C₀) + Qraw w) ^
              (if t.val < a + 1 then (f t).val else 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun t : Fin (k + 1) ↦ t.val < a + 1)]
          have htriv : ∏ t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ ¬ t.val < a + 1),
              ((Aii w + C₀) + Qraw w) ^ (if t.val < a + 1 then (f t).val else 0) = 1 :=
            Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
          rw [htriv, mul_one]
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have hlt : t.val < a + 1 := (Finset.mem_filter.mp ht).2
          have hdec : sgnS t = false := by simp [sgnS]; omega
          rw [hdec, ite_eq_left hlt]; rfl
        rw [h1, Finset.prod_pow_eq_pow_sum]
      · have h2 : ∏ t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ ¬ t.val < a + 1),
            isoMaybeConj (sgnS t) (((Aii w + C₀) + Qraw w) ^ (f t).val) =
            ∏ t : Fin (k + 1), star ((Aii w + C₀) + Qraw w) ^
              (if a + 1 ≤ t.val then (f t).val else 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun t : Fin (k + 1) ↦ a + 1 ≤ t.val)]
          have htriv : ∏ t ∈ Finset.univ.filter (fun t : Fin (k + 1) ↦ ¬ a + 1 ≤ t.val),
              star ((Aii w + C₀) + Qraw w) ^ (if a + 1 ≤ t.val then (f t).val else 0) = 1 :=
            Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
          rw [htriv, mul_one]
          refine Finset.prod_congr (by ext t; simp) fun t ht ↦ ?_
          have hge : a + 1 ≤ t.val := (Finset.mem_filter.mp ht).2
          have hdec : sgnS t = true := by simp [sgnS]; omega
          simp only [hdec, ite_eq_left hge, isoMaybeConj_true, star_pow]
        rw [h2, Finset.prod_pow_eq_pow_sum]
    have hT_prod :
        (∑ o : Option (Fin N), wt o * (∑ x : Fin N, U1 o x * star (X x w)) *
            (∑ y : Fin N, U2 o y * X y w)) ^ a *
        star (∑ o : Option (Fin N), wt o * (∑ x : Fin N, U1 o x * star (X x w)) *
            (∑ y : Fin N, U2 o y * X y w)) ^ b =
        ∑ g : Fin k → Option (Fin N),
          (∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (wt (g l))) *
          ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
            ((∑ x : Fin N, U1 (g l) x * star (X x w)) *
             (∑ y : Fin N, U2 (g l) y * X y w)) := by
      set Tval : ℂ := ∑ o : Option (Fin N), wt o *
        (∑ x : Fin N, U1 o x * star (X x w)) * (∑ y : Fin N, U2 o y * X y w)
      have hsplit_T : Tval ^ a * star Tval ^ b =
          ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) Tval := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin k ↦ l.val < a)]
        have hc1 : (Finset.univ.filter fun l : Fin k ↦ l.val < a).card = a := by
          calc _ = (Finset.univ : Finset (Fin a)).card :=
                Finset.card_bij (fun l hl ↦ (⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin a))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun m _ ↦ ⟨⟨m.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
            _ = a := by simp
        have hc2 : (Finset.univ.filter fun l : Fin k ↦ ¬ l.val < a).card = b := by
          calc _ = (Finset.univ : Finset (Fin b)).card :=
                Finset.card_bij
                  (fun l hl ↦ (⟨l.val - a, by have := (Finset.mem_filter.mp hl).2; omega⟩ : Fin b))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun l₁ hl₁ l₂ hl₂ h ↦ by
                    have h1 := (Finset.mem_filter.mp hl₁).2
                    have h2 := (Finset.mem_filter.mp hl₂).2
                    have hv := Fin.mk.inj h
                    exact Fin.ext (by omega))
                  (fun m _ ↦ ⟨⟨a + m.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩)
            _ = b := by simp
        congr 1
        · calc Tval ^ a = ∏ _l ∈ Finset.univ.filter (fun l : Fin k ↦ l.val < a), Tval := by
                rw [Finset.prod_const, hc1]
            _ = _ := Finset.prod_congr rfl fun l hl ↦ by
                have hlt : l.val < a := (Finset.mem_filter.mp hl).2
                have hdec : decide (a ≤ l.val) = false := by simp; omega
                rw [hdec]; rfl
        · calc star Tval ^ b =
                ∏ _l ∈ Finset.univ.filter (fun l : Fin k ↦ ¬ l.val < a), star Tval := by
                rw [Finset.prod_const, hc2]
            _ = _ := Finset.prod_congr rfl fun l hl ↦ by
                have hge : a ≤ l.val := not_lt.mp (Finset.mem_filter.mp hl).2
                have hdec : decide (a ≤ l.val) = true := by simp; omega
                rw [hdec]; rfl
      rw [hsplit_T]
      have hpush (l : Fin k) : isoMaybeConj (decide (a ≤ l.val)) Tval =
          ∑ o : Option (Fin N), isoMaybeConj (decide (a ≤ l.val)) (wt o) *
            isoMaybeConj (decide (a ≤ l.val))
              ((∑ x : Fin N, U1 o x * star (X x w)) * (∑ y : Fin N, U2 o y * X y w)) := by
        dsimp only [Tval]
        cases decide (a ≤ l.val)
        · simp only [isoMaybeConj_false, mul_assoc]
        · simp only [isoMaybeConj_true, star_sum, star_mul]
          exact Finset.sum_congr rfl fun o _ ↦ by ring
      simp_rw [hpush]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun g _ ↦ Finset.prod_mul_distrib
    rw [hS_prod]
    calc _ = (∑ f : Fin (k + 1) → Fin M,
              (∏ t : Fin (k + 1), isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ (f t).val)) *
                (((Aii w + C₀) + Qraw w) ^
                    (∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) *
                 star ((Aii w + C₀) + Qraw w) ^
                    (∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0))) *
            ((∑ x : Fin N, V₀ x * X x w) *
              ((∑ o : Option (Fin N), wt o * (∑ x : Fin N, U1 o x * star (X x w)) *
                  (∑ y : Fin N, U2 o y * X y w)) ^ a *
               star (∑ o : Option (Fin N), wt o * (∑ x : Fin N, U1 o x * star (X x w)) *
                  (∑ y : Fin N, U2 o y * X y w)) ^ b)) := by ring
      _ = _ := by
          rw [hT_prod, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          set d₁ : ℕ := ∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0
          set d₂ : ℕ := ∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0
          have hb1 : ((Aii w + C₀) + Qraw w) ^ d₁ =
              ∑ j₁ ∈ Finset.range (d₁ + 1),
                ((Nat.choose d₁ j₁ : ℝ) : ℂ) * (Aii w + C₀) ^ (d₁ - j₁) * Qraw w ^ j₁ := by
            rw [add_comm, add_pow]
            exact Finset.sum_congr rfl fun j₁ _ ↦ by push_cast; ring
          have hb2 : star ((Aii w + C₀) + Qraw w) ^ d₂ =
              ∑ j₂ ∈ Finset.range (d₂ + 1),
                ((Nat.choose d₂ j₂ : ℝ) : ℂ) * star (Aii w + C₀) ^ (d₂ - j₂) *
                  star (Qraw w) ^ j₂ := by
            rw [star_add, add_comm, add_pow]
            exact Finset.sum_congr rfl fun j₂ _ ↦ by push_cast; ring
          rw [mul_assoc]
          congr 1
          rw [hb1, hb2, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ ↦ by ring
  -- Integrate the expansion term-by-term and sum the triangle-inequality bounds
  change ‖∫ w, isoMainTerm H P (upperMatrix (replaceSet (upperTouchSet i) u w)) z v M a b i ∂μS‖ ≤ _
  simp_rw [hexpand_main]
  have hd_sum_le (f : Fin (k + 1) → Fin M) :
      (∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) +
      (∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) ≤ r_max := by
    rw [← Finset.sum_add_distrib]
    calc ∑ t : Fin (k + 1),
          ((if t.val < a + 1 then (f t).val else 0) + (if a + 1 ≤ t.val then (f t).val else 0))
        = ∑ t : Fin (k + 1), (f t).val := Finset.sum_congr rfl fun t _ ↦ by
            by_cases hlt : t.val < a + 1
            · simp [hlt, not_le.mpr hlt]
            · simp [hlt, not_lt.mp hlt]
      _ ≤ ∑ _t : Fin (k + 1), M := Finset.sum_le_sum fun t _ ↦ (f t).isLt.le
      _ = r_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  let B_pc : ℝ := (K + 3 * c₂ + 1) ^ r_max *
    ((n_max : ℝ) ^ n_max * 3 ^ r_max * 5 ^ (2 * k + 1) * K ^ n_max) *
    (Real.sqrt N)⁻¹ * Φ ^ (k + 1)
  have hB_pc_nn : 0 ≤ B_pc := by dsimp only [B_pc]; positivity
  have hint_g (f : Fin (k + 1) → Fin M) (j₁ j₂ : ℕ)
      (hj₁ : j₁ ∈ Finset.range ((∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) + 1))
      (hj₂ : j₂ ∈ Finset.range ((∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) + 1))
      (g : Fin k → Option (Fin N)) :
      Integrable (fun w ↦
        (∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (wt (g l))) *
        (((Aii w + C₀) ^ ((∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) - j₁) *
          star (Aii w + C₀) ^ ((∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) - j₂)) *
         (Qraw w ^ j₁ * star (Qraw w) ^ j₂ *
           (∑ x : Fin N, V₀ x * X x w) *
           ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
             ((∑ x : Fin N, U1 (g l) x * star (X x w)) *
              (∑ y : Fin N, U2 (g l) y * X y w))))) μS := by
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have he : ((∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0) - j₁) +
        ((∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0) - j₂) + (j₁ + j₂) ≤ r_max := by
      have := hd_sum_le f; omega
    exact (hsingle _ _ j₁ j₂ he g).1.const_mul _
  rw [integral_finsetSum Finset.univ fun f _ ↦
    (integrable_finsetSum _ fun j₁ hj₁ ↦ integrable_finsetSum _ fun j₂ hj₂ ↦
      (integrable_finsetSum Finset.univ fun g _ ↦
        hint_g f j₁ j₂ hj₁ hj₂ g).const_mul _).const_mul _]
  calc ‖∑ f : Fin (k + 1) → Fin M, ∫ w, _ ∂μS‖
      ≤ ∑ f : Fin (k + 1) → Fin M, ‖∫ w, _ ∂μS‖ := norm_sum_le _ _
    _ ≤ ∑ _f : Fin (k + 1) → Fin M,
          2 ^ ((2 * M + 2) * (k + 1)) * B_pc := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        set d₁ : ℕ := ∑ t : Fin (k + 1), if t.val < a + 1 then (f t).val else 0
        set d₂ : ℕ := ∑ t : Fin (k + 1), if a + 1 ≤ t.val then (f t).val else 0
        have hd_le : d₁ + d₂ ≤ r_max := hd_sum_le f
        rw [integral_const_mul, norm_mul]
        have hcD : ‖∏ t : Fin (k + 1), isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ (f t).val)‖ ≤
            2 ^ ((M + 1) * (k + 1)) := by
          rw [norm_prod]
          calc ∏ t : Fin (k + 1), ‖isoMaybeConj (sgnS t) (D₀⁻¹ * (-D₀⁻¹) ^ (f t).val)‖
              ≤ ∏ _t : Fin (k + 1), (2 : ℝ) ^ (M + 1) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_
                rw [norm_isoMaybeConj, norm_mul, norm_pow, norm_neg]
                calc ‖D₀⁻¹‖ * ‖D₀⁻¹‖ ^ (f t).val
                    = ‖D₀⁻¹‖ ^ ((f t).val + 1) := by rw [pow_succ']
                  _ ≤ 2 ^ ((f t).val + 1) := pow_le_pow_left₀ (norm_nonneg _) hDinv _
                  _ ≤ 2 ^ (M + 1) := pow_le_pow_right₀ one_le_two (by have := (f t).isLt; omega)
            _ = 2 ^ ((M + 1) * (k + 1)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        rw [integral_finsetSum _ fun j₁ hj₁ ↦ integrable_finsetSum _ fun j₂ hj₂ ↦
          (integrable_finsetSum Finset.univ fun g _ ↦ hint_g f j₁ j₂ hj₁ hj₂ g).const_mul _]
        have hinner_bd : ‖∑ j₁ ∈ Finset.range (d₁ + 1), ∫ w,
            ∑ j₂ ∈ Finset.range (d₂ + 1),
              ((Nat.choose d₁ j₁ : ℝ) : ℂ) * ((Nat.choose d₂ j₂ : ℝ) : ℂ) *
                ∑ g : Fin k → Option (Fin N),
                  (∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (wt (g l))) *
                    (((Aii w + C₀) ^ (d₁ - j₁) * star (Aii w + C₀) ^ (d₂ - j₂)) *
                      (Qraw w ^ j₁ * star (Qraw w) ^ j₂ *
                        (∑ x : Fin N, V₀ x * X x w) *
                        ∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val))
                          ((∑ x : Fin N, U1 (g l) x * star (X x w)) *
                            (∑ y : Fin N, U2 (g l) y * X y w)))) ∂μS‖ ≤
            2 ^ (r_max + (k + 1)) * B_pc := by
          calc _ ≤ ∑ j₁ ∈ Finset.range (d₁ + 1), ‖∫ w, _ ∂μS‖ := norm_sum_le _ _
            _ ≤ ∑ j₁ ∈ Finset.range (d₁ + 1), ∑ j₂ ∈ Finset.range (d₂ + 1),
                  (Nat.choose d₁ j₁ : ℝ) * (Nat.choose d₂ j₂ : ℝ) * (2 ^ k * B_pc) := by
                refine Finset.sum_le_sum fun j₁ hj₁ ↦ ?_
                rw [integral_finsetSum _ fun j₂ hj₂ ↦
                  (integrable_finsetSum Finset.univ fun g _ ↦ hint_g f j₁ j₂ hj₁ hj₂ g).const_mul _]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₂ hj₂ ↦ ?_)
                rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [integral_finsetSum Finset.univ fun g _ ↦ hint_g f j₁ j₂ hj₁ hj₂ g]
                have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
                have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
                have he : (d₁ - j₁) + (d₂ - j₂) + (j₁ + j₂) ≤ r_max := by omega
                calc _ ≤ ∑ g : Fin k → Option (Fin N),
                      ‖∫ w, (∏ l : Fin k, isoMaybeConj (decide (a ≤ l.val)) (wt (g l))) * _ ∂μS‖ :=
                      norm_sum_le _ _
                  _ ≤ ∑ g : Fin k → Option (Fin N), (∏ l : Fin k, ‖wt (g l)‖) * B_pc := by
                      refine Finset.sum_le_sum fun g _ ↦ ?_
                      rw [integral_const_mul, norm_mul, norm_prod]
                      simp_rw [norm_isoMaybeConj]
                      exact mul_le_mul_of_nonneg_left (hsingle (d₁ - j₁) (d₂ - j₂) j₁ j₂ he g).2
                        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  _ = (∑ g : Fin k → Option (Fin N), ∏ l : Fin k, ‖wt (g l)‖) * B_pc :=
                      (Finset.sum_mul _ _ _).symm
                  _ = 2 ^ k * B_pc := by
                      rw [← Fintype.prod_sum (fun (_ : Fin k) o ↦ ‖wt o‖),
                        Finset.prod_congr rfl (fun _ _ ↦ hwt_sum),
                        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (∑ j₁ ∈ Finset.range (d₁ + 1), (Nat.choose d₁ j₁ : ℝ)) *
                (∑ j₂ ∈ Finset.range (d₂ + 1), (Nat.choose d₂ j₂ : ℝ)) * (2 ^ k * B_pc) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
            _ = (2 : ℝ) ^ (d₁ + d₂ + k) * B_pc := by
                have hc1 : ∑ j₁ ∈ Finset.range (d₁ + 1), (Nat.choose d₁ j₁ : ℝ) = (2 : ℝ) ^ d₁ := by
                  exact_mod_cast Nat.sum_range_choose d₁
                have hc2 : ∑ j₂ ∈ Finset.range (d₂ + 1), (Nat.choose d₂ j₂ : ℝ) = (2 : ℝ) ^ d₂ := by
                  exact_mod_cast Nat.sum_range_choose d₂
                rw [hc1, hc2, pow_add, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (r_max + (k + 1)) * B_pc :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hB_pc_nn
        calc _ ≤ 2 ^ ((M + 1) * (k + 1)) * (2 ^ (r_max + (k + 1)) * B_pc) :=
              mul_le_mul hcD hinner_bd (norm_nonneg _) (by positivity)
          _ = 2 ^ ((2 * M + 2) * (k + 1)) * B_pc := by
              rw [← mul_assoc, ← pow_add]
              congr 2; dsimp only [r_max]; ring
    _ = isoMainTermConst M (a + b) K c₂ * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        dsimp only [B_pc, isoMainTermConst, k, r_max, n_max]; ring

/-- Indicator-wrapped conditional isotropic `partialExp` bound, valid unconditionally for every
`u : IsoUIdx N → ℂ`. -/
theorem norm_partialExp_indicator_isoMainTerm_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) {K : ℝ} (hK : 1 ≤ K)
    {z : ℂ} {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {Φ : ℝ} (hΦ_lo : (Real.sqrt N)⁻¹ ≤ Φ) (hΦ_hi : Φ ≤ 1)
    {M a b : ℕ} (i : Fin N)
    (hmom : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M + 2) * (a + b + 1) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m)
    (u : IsoUIdx N → ℂ) :
    ‖partialExp (wignerEntryMeasures H P) (upperTouchSet i)
      (fun u' ↦ Set.indicator (isoGoodSet H P z v Φ i)
        (fun u'' ↦ isoMainTerm H P (upperMatrix u'') z v M a b i) u') u‖ ≤
      isoMainTermConst M (a + b) K c₂ * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) := by
  have hΦ_nn : 0 ≤ Φ := le_trans (by positivity) hΦ_lo
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  by_cases hu : u ∈ isoGoodSet H P z v Φ i
  · have heq : partialExp (wignerEntryMeasures H P) (upperTouchSet i)
        (fun u' ↦ Set.indicator (isoGoodSet H P z v Φ i)
          (fun u'' ↦ isoMainTerm H P (upperMatrix u'') z v M a b i) u') u =
        partialExp (wignerEntryMeasures H P) (upperTouchSet i)
          (fun u' ↦ isoMainTerm H P (upperMatrix u') z v M a b i) u := by
      rw [partialExp_def, partialExp_def]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [Set.indicator_of_mem ((replaceSet_mem_isoGoodSet_iff H P z v Φ i u w).mpr hu)]
    rw [heq]
    exact norm_partialExp_isoMainTerm_le hW hN hK hv hΦ_lo hΦ_hi i hmom hu
  · have hzero : partialExp (wignerEntryMeasures H P) (upperTouchSet i)
        (fun u' ↦ Set.indicator (isoGoodSet H P z v Φ i)
          (fun u'' ↦ isoMainTerm H P (upperMatrix u'') z v M a b i) u') u = 0 := by
      rw [partialExp_def]
      have hfn : (fun w : {p // p ∈ upperTouchSet i} → ℂ ↦
          Set.indicator (isoGoodSet H P z v Φ i)
            (fun u'' ↦ isoMainTerm H P (upperMatrix u'') z v M a b i)
            (replaceSet (upperTouchSet i) u w)) = fun _ ↦ 0 := by
        funext w
        exact Set.indicator_of_notMem (mt (replaceSet_mem_isoGoodSet_iff H P z v Φ i u w).mp hu) _
      rw [hfn, integral_zero]
    rw [hzero, norm_zero]
    have hC := isoMainTermConst_nonneg M (a + b) (by linarith : (0 : ℝ) ≤ K) hc2_nn
    exact mul_nonneg (mul_nonneg hC (by positivity)) (pow_nonneg hΦ_nn _)


end ProbabilityTheory
