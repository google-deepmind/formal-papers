module
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.RankOne
public import TauCeti.Analysis.Matrix.Resolvent.Stability
public import TauCeti.Probability.Moments.Bernstein.Basic
public import TauCeti.Probability.Moments.Bernstein.Freedman
public import TauCeti.Probability.Moments.Bernstein.Maximal
public import TauCeti.Probability.Moments.Bernstein.Moment
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
/-! # Quadratic-Form Concentration, Resolvent Algebra, and Variance-Matrix Stability
Under standard Lean axioms, layer-cake tail-to-moment transfers, Bernstein linear/diagonal and
predictable-Freedman
off-diagonal quadratic-form bounds, Hermitian resolvent/Schur identities, Dobrushin edge-valid
variance-matrix stability, and a coarse `ℓ²` operator-norm tail bound. -/
public section
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal
namespace ProbabilityTheory
/-! ### Layer-cake transfers from exponential tails to even moments -/
section TailToMoment
private def expTailTerm (c θ t : ℝ) : ℝ := if 0 < c then Real.exp (-(t / c) ^ θ) else 0
private lemma expTailTerm_nonneg (c θ t : ℝ) : 0 ≤ expTailTerm c θ t := by
  dsimp only [expTailTerm]; split_ifs <;> positivity
private lemma expTailTerm_eq_on_Ioi {c θ : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    expTailTerm c θ t = Real.exp (-c ^ (-θ) * t ^ θ) := by
  simp only [expTailTerm, hc, ↓reduceIte]; congr 1
  rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt ht) (inv_nonneg.mpr hc.le),
    Real.inv_rpow hc.le, Real.rpow_neg hc.le]; ring
private lemma integrableOn_expTailTerm {m : ℕ} (hm : 1 ≤ m) {c θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ ↦ (m : ℝ) * t ^ ((m : ℝ) - 1) * expTailTerm c θ t) (Ioi 0) volume := by
  by_cases hcpos : 0 < c
  · have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ) - 1) (p := θ) (b := c ^ (-θ))
      (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith) hθ (Real.rpow_pos_of_pos hcpos _)
    exact IntegrableOn.congr_fun (h0.const_mul (m : ℝ))
      (fun t ht ↦ by rw [expTailTerm_eq_on_Ioi hcpos ht, mul_assoc]) measurableSet_Ioi
  · exact (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun
      (fun t _ ↦ by simp [expTailTerm, hcpos]) measurableSet_Ioi
private lemma integral_expTailTerm {m : ℕ} (hm : 1 ≤ m) {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) :
    ∫ t in Ioi (0 : ℝ), (m : ℝ) * t ^ ((m : ℝ) - 1) * expTailTerm c θ t =
      c ^ m * Real.Gamma ((m : ℝ) / θ + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hcpos : 0 < c
  · rw [setIntegral_congr_fun measurableSet_Ioi
        (fun t ht ↦ by rw [expTailTerm_eq_on_Ioi hcpos ht, mul_assoc]),
      integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hθ (by linarith : (-1 : ℝ) < m - 1)
        (Real.rpow_pos_of_pos hcpos (-θ)), sub_add_cancel,
      show (c ^ (-θ)) ^ (-(m : ℝ) / θ) = c ^ m by
        rw [← Real.rpow_mul hcpos.le,
          show (-θ) * (-(m : ℝ) / θ) = (m : ℝ) by field_simp [hθ.ne'], Real.rpow_natCast],
      Real.Gamma_add_one (div_pos hm_pos hθ).ne']; ring
  · simp [expTailTerm, le_antisymm (not_lt.mp hcpos) hc, zero_pow (Nat.pos_iff_ne_zero.mp hm)]
private lemma integral_norm_pow_le_of_finset_expTail {Ω E ι : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖) P) {p : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (s : Finset ι) (c θ : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (hθ : ∀ i ∈ s, 0 < θ i)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < ‖Z ω‖} ≤ C * ∑ i ∈ s, expTailTerm (c i) (θ i) t) :
    ∫ ω, ‖Z ω‖ ^ p ∂P ≤ C * ∑ i ∈ s, c i ^ p * Real.Gamma ((p : ℝ) / θ i + 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let g : ℝ → ℝ := fun t ↦ C * ∑ i ∈ s, expTailTerm (c i) (θ i) t
  have hg_nn (t : ℝ) : 0 ≤ g t :=
    mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ expTailTerm_nonneg _ _ _)
  have hrew : EqOn (fun t : ℝ ↦ (p : ℝ) * t ^ ((p : ℝ) - 1) * g t)
      (fun t : ℝ ↦ C * ∑ i ∈ s, (p : ℝ) * t ^ ((p : ℝ) - 1) * expTailTerm (c i) (θ i) t)
      (Ioi 0) := fun t _ ↦ by
    dsimp only [g]
    rw [← mul_assoc, mul_comm ((p : ℝ) * t ^ ((p : ℝ) - 1)) C, mul_assoc, Finset.mul_sum]
  have hg_int : IntegrableOn (fun t : ℝ ↦ (p : ℝ) * t ^ ((p : ℝ) - 1) * g t) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((integrable_finsetSum s fun i hi ↦ integrableOn_expTailTerm hp (hθ i hi)).const_mul C)
      (fun t ht ↦ (hrew ht).symm) measurableSet_Ioi
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω ↦ ‖Z ω‖)
    (g := fun t ↦ (p : ℝ) * t ^ ((p : ℝ) - 1)) (ae_of_all P fun _ ↦ norm_nonneg _) hZ
    (fun _ _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (p : ℝ))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _))
  simp_rw [show ∀ ω : Ω, ∫ t in (0 : ℝ)..‖Z ω‖, (p : ℝ) * t ^ ((p : ℝ) - 1) = ‖Z ω‖ ^ p from
    fun _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hp_pos.ne', sub_zero, Real.rpow_natCast]; field_simp [hp_pos.ne']] at hlayer
  have hle_lint : ∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ p) ∂P ≤
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (p : ℝ) * t ^ ((p : ℝ) - 1) * g t) := by
    rw [hlayer, ofReal_integral_eq_lintegral_ofReal hg_int ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)) (hg_nn t))]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have h1 : P {a | t < ‖Z a‖} ≤ ENNReal.ofReal (g t) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal (htail t ht)
    rw [ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)), mul_comm]; gcongr
  refine ((by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ pow_nonneg (norm_nonneg _) p)
      (hZ.pow_const p).aestronglyMeasurable]
    simpa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)) (hg_nn t))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint) :
      ∫ ω, ‖Z ω‖ ^ p ∂P ≤ ∫ t in Ioi (0 : ℝ), (p : ℝ) * t ^ ((p : ℝ) - 1) * g t).trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
    integral_finsetSum s fun i hi ↦ integrableOn_expTailTerm hp (hθ i hi)]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ integral_expTailTerm hp (hc i hi) (hθ i hi)
/-- **Bernstein tail to even-moment bound.** If `P.real {ω | t ≤ ‖Z ω‖} ≤ C * exp (-t² / (α + β t))`
for all `t > 0` with `0 ≤ C, α, β` and `0 < α ∨ 0 < β`, then for every `q ≥ 1`,
`∫ ω, ‖Z ω‖ ^ (2 * q) ∂P ≤ C * ((2 * α) ^ q * q! + (2 * β) ^ (2 * q) * (2 * q)!)`. -/
theorem integral_norm_pow_two_mul_le_of_bernstein_tail {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖) P) {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpos : 0 < α ∨ 0 < β)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t ≤ ‖Z ω‖} ≤ C * Real.exp (-t ^ 2 / (α + β * t)))
    {q : ℕ} (hq : 1 ≤ q) :
    ∫ ω, ‖Z ω‖ ^ (2 * q) ∂P ≤
      C * ((2 * α) ^ q * (q.factorial : ℝ) +
        (2 * β) ^ (2 * q) * ((2 * q).factorial : ℝ)) := by
  let c : Fin 2 → ℝ := ![Real.sqrt (2 * α), 2 * β]; let θ : Fin 2 → ℝ := ![2, 1]
  have hmain := integral_norm_pow_le_of_finset_expTail hZ (by omega : 1 ≤ 2 * q) hC Finset.univ c θ
    (fun i _ ↦ by
      fin_cases i
      · exact Real.sqrt_nonneg _
      · change 0 ≤ 2 * β; positivity)
    (fun i _ ↦ by fin_cases i <;> norm_num [θ])
    (fun t ht ↦ by
      refine ((measureReal_mono (show {ω | t < ‖Z ω‖} ⊆ {ω | t ≤ ‖Z ω‖} from
        fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω)))).trans (htail t ht)).trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      rw [Fin.sum_univ_two]; simp only [c, θ, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hD : 0 < α + β * t := by rcases hpos with h | h <;> nlinarith [mul_nonneg hβ ht.le]
      rcases le_total (β * t) α with hcmp | hcmp
      · have hαp : 0 < α := by linarith [mul_nonneg hβ ht.le]
        have hle : Real.exp (-t ^ 2 / (α + β * t)) ≤
            Real.exp (-(t / Real.sqrt (2 * α)) ^ (2 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Real.rpow_two, div_pow, Real.sq_sqrt (by linarith), neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) hD (by linarith))
        refine hle.trans ?_; rw [show Real.exp (-(t / Real.sqrt (2 * α)) ^ (2 : ℝ)) =
          expTailTerm (Real.sqrt (2 * α)) 2 t by simp [expTailTerm, hαp]]
        exact le_add_of_nonneg_right (expTailTerm_nonneg _ _ _)
      · have hβp : 0 < β := by
          by_contra hnb; have hβ0 : β = 0 := le_antisymm (not_lt.mp hnb) hβ
          have hα0 : α = 0 := le_antisymm (by simpa [hβ0] using hcmp) hα
          rcases hpos with h | h <;> linarith
        have hle : Real.exp (-t ^ 2 / (α + β * t)) ≤ Real.exp (-(t / (2 * β)) ^ (1 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_; rw [Real.rpow_one, neg_div]
          exact neg_le_neg ((div_le_div_iff₀ (by linarith) hD).mpr (by nlinarith [ht]))
        refine hle.trans ?_; rw [show Real.exp (-(t / (2 * β)) ^ (1 : ℝ)) = expTailTerm (2 * β) 1 t
          by simp [expTailTerm, hβp]]; exact le_add_of_nonneg_left (expTailTerm_nonneg _ _ _))
  refine hmain.trans_eq ?_; rw [Fin.sum_univ_two]
  simp only [c, θ, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, pow_mul,
    Real.sq_sqrt (by linarith : 0 ≤ 2 * α),
    show (((2 * q : ℕ) : ℝ) / 2 + 1) = (q : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
/-- **Polynomial-exponent tail to even-moment bound.** If
`P.real {ω | a₁ * r + a₂ * r ^ (3/2) + a₃ * r ^ 2 < ‖Z ω‖} ≤ K * exp (-r)` for all `r > 0`
with `0 ≤ K, a₁, a₂, a₃` and `0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃`, then for every `q ≥ 1`,
`∫ ω, ‖Z ω‖ ^ (2 * q) ∂P ≤ K * ((3 a₁)^(2q) (2q)! + (3 a₂)^(2q) (3q)! + (3 a₃)^(2q) (4q)!)`. -/
theorem integral_norm_pow_two_mul_le_of_poly_exp_tail {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖) P) {K a₁ a₂ a₃ : ℝ} (hK : 0 ≤ K) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hpos : 0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃)
    (htail : ∀ r : ℝ, 0 < r →
      P.real {ω | a₁ * r + a₂ * r ^ ((3 : ℝ) / 2) + a₃ * r ^ 2 < ‖Z ω‖} ≤ K * Real.exp (-r))
    {q : ℕ} (hq : 1 ≤ q) :
    ∫ ω, ‖Z ω‖ ^ (2 * q) ∂P ≤
      K * ((3 * a₁) ^ (2 * q) * ((2 * q).factorial : ℝ) +
        (3 * a₂) ^ (2 * q) * ((3 * q).factorial : ℝ) +
        (3 * a₃) ^ (2 * q) * ((4 * q).factorial : ℝ)) := by
  let a : Fin 3 → ℝ := ![a₁, a₂, a₃]; let c : Fin 3 → ℝ := fun i ↦ 3 * a i
  let θ : Fin 3 → ℝ := ![1, (2 : ℝ) / 3, (1 : ℝ) / 2]
  have ha_nn (i : Fin 3) : 0 ≤ a i := by fin_cases i <;> assumption
  have hθ_pos (i : Fin 3) : 0 < θ i := by fin_cases i <;> norm_num [θ]
  have hmain := integral_norm_pow_le_of_finset_expTail hZ (by omega : 1 ≤ 2 * q) hK Finset.univ c θ
    (fun i _ ↦ mul_nonneg (by norm_num) (ha_nn i)) (fun i _ ↦ hθ_pos i)
    (fun t ht ↦ by
      let S : Finset (Fin 3) := Finset.univ.filter fun i ↦ 0 < c i
      have hS : S.Nonempty := by
        rcases hpos with h | h | h
        · exact ⟨0, by simp [S, c, a, h]⟩
        · exact ⟨1, by simp [S, c, a, h]⟩
        · exact ⟨2, by simp [S, c, a, h]⟩
      obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image S (fun i ↦ (t / c i) ^ θ i) hS
      have hci₀ : 0 < c i₀ := (Finset.mem_filter.mp hi₀S).2; set r : ℝ := (t / c i₀) ^ θ i₀
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos ht hci₀) _
      have hterm (i : Fin 3) : a i * r ^ (θ i)⁻¹ ≤ t / 3 := by
        rcases (ha_nn i).eq_or_lt with h0 | hip; · simp [← h0]; linarith
        · have hci : 0 < c i := by dsimp only [c]; linarith
          refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le
            (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
            (inv_nonneg.mpr (hθ_pos i).le)) hip.le).trans_eq ?_
          rw [← Real.rpow_mul (div_nonneg ht.le hci.le), mul_inv_cancel₀ (hθ_pos i).ne',
            Real.rpow_one]; dsimp only [c]; field_simp [hip.ne']
      have h1 : a₁ * r ≤ t / 3 := by simpa [a, θ] using hterm 0
      have h2 : a₂ * r ^ ((3 : ℝ) / 2) ≤ t / 3 := by
        simpa [a, θ, show ((2 : ℝ) / 3)⁻¹ = (3 : ℝ) / 2 by norm_num] using hterm 1
      have h3 : a₃ * r ^ 2 ≤ t / 3 := by
        simpa [a, θ, show ((1 : ℝ) / 2)⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two] using hterm 2
      exact ((measureReal_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith).trans
        (htail r hr_pos)).trans (mul_le_mul_of_nonneg_left (by
          rw [show Real.exp (-r) = expTailTerm (c i₀) (θ i₀) t by simp [expTailTerm, hci₀, r]]
          exact Finset.single_le_sum (fun i _ ↦ expTailTerm_nonneg _ _ _) (Finset.mem_univ i₀)) hK))
  refine hmain.trans_eq ?_; rw [Fin.sum_univ_three]
  simp only [c, a, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, div_one,
    show (((2 * q : ℕ) : ℝ) / ((2 : ℝ) / 3) + 1) = ((3 * q : ℕ) : ℝ) + 1 by push_cast; ring,
    show (((2 * q : ℕ) : ℝ) / ((1 : ℝ) / 2) + 1) = ((4 * q : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
end TailToMoment
/-! ### Linear form and diagonal quadratic form concentration -/
section LinearAndDiagForms
private lemma exp_neg_sq_div_mono {t d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    Real.exp (-t ^ 2 / d₁) ≤ Real.exp (-t ^ 2 / d₂) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) hd₁ hle)
private lemma measureReal_abs_ge_eq_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : ∀ᵐ ω ∂P, f ω = 0) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |f ω|} = 0 := by
  rw [measureReal_eq_zero_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hf)
  simp only [mem_ofPred_eq] at hω ⊢; intro h0; rw [h0, abs_zero] at hω; linarith
private lemma measureReal_abs_gt_eq_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : ∀ᵐ ω ∂P, f ω = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |f ω|} = 0 := by
  rw [measureReal_eq_zero_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hf)
  simp only [mem_ofPred_eq] at hω ⊢; intro h0; rw [h0, abs_zero] at hω; linarith
private lemma measureReal_abs_linearForm_ge_le_aux {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {B v A_inf V_ub : ℝ} (hB : 0 ≤ B) (hA_inf : 0 ≤ A_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (a : ι → ℝ) (ha : ∀ k, |a k| ≤ A_inf) (hV_ub : v * ∑ k : ι, a k ^ 2 ≤ V_ub)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ k : ι, a k * X k ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V_ub + B * A_inf * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun k ω ↦ a k * X k ω
  have hY_indep : iIndepFun Y P := h_indep.comp (fun k x ↦ a k * x) fun k ↦ measurable_const_mul _
  have hY_meas : ∀ k ∈ (Finset.univ : Finset ι), AEMeasurable (Y k) P :=
    fun k _ ↦ (hmeas k).const_mul (a k)
  have hY_bound : ∀ k ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂P, |Y k ω| ≤ A_inf * B := fun k _ ↦
    (hbound k).mono fun ω hω ↦ by
      dsimp only [Y]; rw [abs_mul]; exact mul_le_mul (ha k) hω (abs_nonneg _) hA_inf
  have hbern := hY_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := A_inf * B)
    hY_meas (fun k _ ↦ by dsimp only [Y]; rw [integral_const_mul, hmean k, mul_zero]) hY_bound ht
  set VY : ℝ := ∑ k : ι, ∫ ω, Y k ω ^ 2 ∂P
  have hVY_nn : 0 ≤ VY := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hVY_le : VY ≤ V_ub := by
    refine ((Finset.sum_congr rfl fun k _ ↦ show ∫ ω, Y k ω ^ 2 ∂P = a k ^ 2 * ∫ ω, X k ω ^ 2 ∂P
      by dsimp only [Y]; simp_rw [mul_pow]; exact integral_const_mul _ _).trans_le ?_).trans hV_ub
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm v]; exact mul_le_mul_of_nonneg_left (hvar k) (sq_nonneg _)
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (measureReal_mono (subset_univ _)).trans (by simp [probReal_univ])
  rcases hVY_nn.eq_or_lt with hVY0 | hVY_pos
  · have hzero : ∀ᵐ ω ∂P, ∑ k : ι, Y k ω = 0 :=
      ((TauCeti.sum_integral_sq_eq_zero_iff (s := Finset.univ) fun k hk ↦
        (MemLp.of_bound (hY_meas k hk).aestronglyMeasurable (A_inf * B)
          (by simpa [Real.norm_eq_abs] using hY_bound k hk)).integrable_sq).mp hVY0.symm).mono
        fun ω hω ↦ Finset.sum_eq_zero fun k hk ↦ hω k hk
    rw [measureReal_abs_ge_eq_zero_of_ae_zero hzero ht_pos]; positivity
  refine hbern.trans (mul_le_mul_of_nonneg_left
    (exp_neg_sq_div_mono (by positivity) (by linarith [show A_inf * B * t = B * A_inf * t by ring]))
    zero_le_two)
/-- **Bernstein tail inequality for real linear forms** in bounded independent centered real random
variables `X_k` (`|X_k| ≤ B`, `∫ X_k² ≤ v`). -/
theorem measureReal_abs_linearForm_ge_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {B v A_inf : ℝ} (hB : 0 ≤ B) (hA_inf : 0 ≤ A_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (a : ι → ℝ) (ha : ∀ k, |a k| ≤ A_inf) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ k : ι, a k * X k ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v * (∑ k : ι, a k ^ 2) + B * A_inf * t / 3))) :=
  measureReal_abs_linearForm_ge_le_aux h_indep hmeas hmean hB hA_inf hbound hvar a ha le_rfl ht
private lemma complex_norm_ge_subset_re_im {Ω : Type*} {f : Ω → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    {ω | t ≤ ‖f ω‖} ⊆ {ω | t / Real.sqrt 2 ≤ |(f ω).re|} ∪ {ω | t / Real.sqrt 2 ≤ |(f ω).im|} := by
  intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra hnot; push Not at hnot
  have hns : ‖f ω‖ ^ 2 = (f ω).re ^ 2 + (f ω).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linarith [pow_le_pow_left₀ ht hω 2,
    (sq_abs (f ω).re).symm ▸ pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero,
    (sq_abs (f ω).im).symm ▸ pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero,
    show 2 * (t / Real.sqrt 2) ^ 2 = t ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two]; ring]
private lemma complex_norm_gt_subset_re_im {Ω : Type*} {f : Ω → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    {ω | t < ‖f ω‖} ⊆ {ω | t / Real.sqrt 2 < |(f ω).re|} ∪ {ω | t / Real.sqrt 2 < |(f ω).im|} := by
  intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra hnot; push Not at hnot
  have hns : ‖f ω‖ ^ 2 = (f ω).re ^ 2 + (f ω).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linarith [pow_lt_pow_left₀ hω ht two_ne_zero,
    (sq_abs (f ω).re).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hnot.1 2,
    (sq_abs (f ω).im).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hnot.2 2,
    show 2 * (t / Real.sqrt 2) ^ 2 = t ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two]; ring]
/-- **Bernstein tail inequality for complex linear forms** `∑ k, a k * (X k ω : ℂ)` in bounded
independent centered real random variables (`|X_k| ≤ B`, `∫ X_k² ≤ v`). -/
theorem measureReal_norm_linearForm_ge_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {B v A_inf : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (hA_inf : 0 ≤ A_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (a : ι → ℂ) (ha : ∀ k, ‖a k‖ ≤ A_inf) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ k : ι, a k * (X k ω : ℂ)‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * v * (∑ k : ι, ‖a k‖ ^ 2) + B * A_inf * t)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let t' : ℝ := t / Real.sqrt 2; have ht' : 0 ≤ t' := div_nonneg ht (Real.sqrt_nonneg 2)
  have hpart (φ : ℂ → ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) :
      P.real {ω | t' ≤ |∑ k : ι, φ (a k) * X k ω|} ≤
        2 * Real.exp (-t' ^ 2 / (2 * (v * (∑ k : ι, ‖a k‖ ^ 2) + B * A_inf * t' / 3))) :=
    measureReal_abs_linearForm_ge_le_aux h_indep hmeas hmean hB hA_inf hbound hvar (fun k ↦ φ (a k))
      (fun k ↦ (hφ _).trans (ha k)) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2) hv) ht'
  have hsub := complex_norm_ge_subset_re_im (f := fun ω ↦ ∑ k : ι, a k * (X k ω : ℂ)) ht
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hsub
  have hexp_le :
      Real.exp (-t' ^ 2 / (2 * (v * (∑ k : ι, ‖a k‖ ^ 2) + B * A_inf * t' / 3))) ≤
        Real.exp (-t ^ 2 / (4 * v * (∑ k : ι, ‖a k‖ ^ 2) + B * A_inf * t)) := by
    rcases ht.eq_or_lt with rfl | ht_pos; · simp [t']
    set D₁ : ℝ := 2 * (v * (∑ k : ι, ‖a k‖ ^ 2) + B * A_inf * t' / 3)
    rw [show -t' ^ 2 / D₁ = -t ^ 2 / (2 * D₁) by
      dsimp only [t']; rw [div_pow, Real.sq_sqrt zero_le_two, neg_div, neg_div, div_div, mul_comm]]
    rcases (show 0 ≤ D₁ by positivity).eq_or_lt with hD1_zero | hD1_pos
    · have ht'_pos : 0 < t' := div_pos ht_pos (Real.sqrt_pos.mpr zero_lt_two)
      have hv_nn : 0 ≤ v * ∑ k : ι, ‖a k‖ ^ 2 :=
        mul_nonneg hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hba_nn : 0 ≤ B * A_inf * t' / 3 := by positivity
      have hD1_eq : 2 * (v * ∑ k : ι, ‖a k‖ ^ 2 + B * A_inf * t' / 3) = 0 := hD1_zero.symm
      have hBA0 : B * A_inf = 0 :=
        (mul_eq_zero.mp (by linarith : B * A_inf * t' = 0)).resolve_right ht'_pos.ne'
      simp [← hD1_zero, show 4 * v * ∑ k : ι, ‖a k‖ ^ 2 = 0 by linarith, hBA0]
    · refine exp_neg_sq_div_mono (by linarith) ?_
      have hterm : 4 * (B * A_inf * t' / 3) ≤ B * A_inf * t := by
        rw [show 4 * (B * A_inf * t' / 3) = (4 / (3 * Real.sqrt 2)) * (B * A_inf * t) by
          dsimp only [t']; field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
          (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]))
      linarith [show 2 * D₁ = 4 * v * (∑ k : ι, ‖a k‖ ^ 2) + 4 * (B * A_inf * t' / 3) by
        dsimp only [D₁]; ring]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [hpart Complex.re Complex.abs_re_le_norm, hpart Complex.im Complex.abs_im_le_norm,
      mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 4)])
/-- **Even-moment (`L^{2q}`) bound for complex linear forms** in bounded independent centered real
random variables. -/
theorem integral_norm_linearForm_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {B v A_inf : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (hA_inf : 0 ≤ A_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (a : ι → ℂ) (ha : ∀ k, ‖a k‖ ≤ A_inf) {q : ℕ} (hq : 1 ≤ q) :
    ∫ ω, ‖∑ k : ι, a k * (X k ω : ℂ)‖ ^ (2 * q) ∂P ≤
      4 * ((8 * v * (∑ k : ι, ‖a k‖ ^ 2)) ^ q * (q.factorial : ℝ) +
        (2 * B * A_inf) ^ (2 * q) * ((2 * q).factorial : ℝ)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hZ_meas : AEMeasurable (fun ω ↦ ‖∑ k : ι, a k * (X k ω : ℂ)‖) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (hmeas k)).const_mul (a k)).norm
  by_cases hpos : 0 < 4 * v * (∑ k : ι, ‖a k‖ ^ 2) ∨ 0 < B * A_inf
  · simpa only [show 2 * (4 * v * ∑ k : ι, ‖a k‖ ^ 2) = 8 * v * ∑ k : ι, ‖a k‖ ^ 2 by ring,
      show 2 * (B * A_inf) = 2 * B * A_inf by ring] using
      integral_norm_pow_two_mul_le_of_bernstein_tail hZ_meas (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hB hA_inf) hpos
        (fun t ht ↦ measureReal_norm_linearForm_ge_le h_indep hmeas hmean hB hv hA_inf hbound hvar
          a ha ht.le) hq
  · push Not at hpos; have hBA0 : B * A_inf = 0 := le_antisymm hpos.2 (mul_nonneg hB hA_inf)
    have hz : ∀ᵐ ω ∂P, ‖∑ k : ι, a k * (X k ω : ℂ)‖ ^ (2 * q) = 0 :=
      (Filter.eventually_all.2 hbound).mono fun ω hω ↦ by
        rw [Finset.sum_eq_zero fun k _ ↦ norm_eq_zero.mp (le_antisymm (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (ha k) (hω k) (abs_nonneg _) hA_inf).trans_eq (by linarith))
          (norm_nonneg _)), norm_zero, zero_pow (by omega)]
    rw [integral_congr_ae hz, integral_zero]; positivity
private lemma integrable_sq_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {B : ℝ} (hm : AEMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ B) : Integrable (fun ω ↦ f ω ^ 2) P :=
  Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B ^ 2) <|
    hb.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
private lemma abs_sq_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (hm : AEMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ B) : ∀ᵐ ω ∂P, |f ω ^ 2 - ∫ ω', f ω' ^ 2 ∂P| ≤ B ^ 2 := by
  have hmean_le : ∫ ω', f ω' ^ 2 ∂P ≤ B ^ 2 := by
    simpa [probReal_univ] using integral_mono_ae (integrable_sq_of_ae_abs_le hm hb)
      (integrable_const (B ^ 2)) (hb.mono fun ω hω ↦ show f ω ^ 2 ≤ B ^ 2 by
        rw [← sq_abs (f ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hmean_nn : 0 ≤ ∫ ω', f ω' ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact hb.mono fun ω hω ↦ by
    have hsq : f ω ^ 2 ≤ B ^ 2 := by rw [← sq_abs (f ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    rw [abs_le]; exact ⟨by linarith [sq_nonneg (f ω)], by linarith⟩
private lemma integral_sq_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B v : ℝ} (hm : AEMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ B) (hvar : ∫ ω, f ω ^ 2 ∂P ≤ v) :
    ∫ ω, (f ω ^ 2 - ∫ ω', f ω' ^ 2 ∂P) ^ 2 ∂P ≤ B ^ 2 * v := by
  have hsq_int := integrable_sq_of_ae_abs_le hm hb
  have h4_int : Integrable (fun ω ↦ f ω ^ 4) P :=
    Integrable.of_bound (hm.pow_const 4).aestronglyMeasurable (B ^ 4) <|
      hb.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show f ω ^ 4 = |f ω| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 4
  set c : ℝ := ∫ ω', f ω' ^ 2 ∂P
  have hexp : ∫ ω, (f ω ^ 2 - c) ^ 2 ∂P = (∫ ω, f ω ^ 4 ∂P) - c ^ 2 := by
    have hsub_int : Integrable (fun ω ↦ f ω ^ 4 - 2 * c * f ω ^ 2) P :=
      h4_int.sub (hsq_int.const_mul (2 * c))
    rw [show (fun ω ↦ (f ω ^ 2 - c) ^ 2) = fun ω ↦ (f ω ^ 4 - 2 * c * f ω ^ 2) + c ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hsub_int (integrable_const _), integral_sub h4_int (hsq_int.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, f ω ^ 4 ∂P) - 2 * c * c + c ^ 2 = _; ring
  have h4_le : ∫ ω, f ω ^ 4 ∂P ≤ B ^ 2 * ∫ ω, f ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae h4_int (hsq_int.const_mul (B ^ 2)) (hb.mono fun ω hω ↦ ?_)
    nlinarith [sq_nonneg (f ω), (sq_abs (f ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hω 2]
  linarith [sq_nonneg c, mul_le_mul_of_nonneg_left hvar (sq_nonneg B)]
private lemma integral_sq_sub_mean_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (hm : AEMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ B) : ∫ ω, (f ω ^ 2 - ∫ ω', f ω' ^ 2 ∂P) ∂P = 0 := by
  rw [integral_sub (integrable_sq_of_ae_abs_le hm hb) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]
/-- **Bernstein tail for centered diagonal quadratic forms** (`|X_k| ≤ B`, `∫ X_k² ≤ v`). -/
theorem measureReal_norm_diagQuadForm_sub_mean_ge_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P)
    {B v D_inf : ℝ} (hv : 0 ≤ v) (hD_inf : 0 ≤ D_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (d : ι → ℂ) (hd : ∀ k, ‖d k‖ ≤ D_inf) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ k : ι, d k * (((X k ω ^ 2 - ∫ ω', X k ω' ^ 2 ∂P : ℝ) : ℂ))‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (B ^ 2 * v) * (∑ k : ι, ‖d k‖ ^ 2) + B ^ 2 * D_inf * t)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact measureReal_norm_linearForm_ge_le
    (h_indep.comp (fun k x ↦ x ^ 2 - ∫ ω', X k ω' ^ 2 ∂P)
      fun _ ↦ (measurable_id.pow_const 2).sub_const _)
    (fun k ↦ ((hmeas k).pow_const 2).sub_const _)
    (fun k ↦ integral_sq_sub_mean_eq_zero (hmeas k) (hbound k))
    (sq_nonneg B) (mul_nonneg (sq_nonneg B) hv) hD_inf
    (fun k ↦ abs_sq_sub_integral_le (hmeas k) (hbound k))
    (fun k ↦ integral_sq_sub_mean_sq_le (hmeas k) (hbound k) (hvar k)) d hd ht
/-- **Even-moment (`L^{2q}`) bound for centered diagonal quadratic forms.** -/
theorem integral_norm_diagQuadForm_sub_mean_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ k, AEMeasurable (X k) P)
    {B v D_inf : ℝ} (hv : 0 ≤ v) (hD_inf : 0 ≤ D_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (d : ι → ℂ) (hd : ∀ k, ‖d k‖ ≤ D_inf) {q : ℕ} (hq : 1 ≤ q) :
    ∫ ω, ‖∑ k : ι, d k * (((X k ω ^ 2 - ∫ ω', X k ω' ^ 2 ∂P : ℝ) : ℂ))‖ ^ (2 * q) ∂P ≤
      4 * ((8 * (B ^ 2 * v) * (∑ k : ι, ‖d k‖ ^ 2)) ^ q * (q.factorial : ℝ) +
        (2 * B ^ 2 * D_inf) ^ (2 * q) * ((2 * q).factorial : ℝ)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact integral_norm_linearForm_pow_two_mul_le
    (h_indep.comp (fun k x ↦ x ^ 2 - ∫ ω', X k ω' ^ 2 ∂P)
      fun _ ↦ (measurable_id.pow_const 2).sub_const _)
    (fun k ↦ ((hmeas k).pow_const 2).sub_const _)
    (fun k ↦ integral_sq_sub_mean_eq_zero (hmeas k) (hbound k))
    (sq_nonneg B) (mul_nonneg (sq_nonneg B) hv) hD_inf
    (fun k ↦ abs_sq_sub_integral_le (hmeas k) (hbound k))
    (fun k ↦ integral_sq_sub_mean_sq_le (hmeas k) (hbound k) (hvar k)) d hd hq
end LinearAndDiagForms
/-! ### Predictable Freedman inequality and off-diagonal quadratic form concentration -/
section FreedmanAndOffDiag
private lemma integrable_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ} (hm : AEMeasurable f P)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hm.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hb)
private lemma integral_exp_mul_sum_predictable_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    {W_fun : ∀ k : Fin n, ({l : Fin n // l < k} → ℝ) → ℝ} (hW_meas : ∀ k, Measurable (W_fun k))
    {L : Fin n → ℝ} {L_max : ℝ} (hL_le : ∀ k, L k ≤ L_max) (hL_max : 0 ≤ L_max)
    (hW_bound : ∀ k (u : {l : Fin n // l < k} → ℝ), |W_fun k u| ≤ L k)
    {t : ℝ} (ht : 0 ≤ t) (htb : t * (B * L_max) < 3) :
    ∀ m : ℕ, m ≤ n →
      ∫ ω, Real.exp (t * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < m),
          X k ω * W_fun k (fun l ↦ X l.val ω)) ∂P ≤
        Real.exp ((v * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < m), L k ^ 2) *
          t ^ 2 / (2 * (1 - t * (B * L_max) / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    let k₀ : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
    let sm : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < m)
    let sm1 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < m + 1)
    have hk₀_not_mem : k₀ ∉ sm := by simp [sm, k₀]
    have hsm1_eq : sm1 = insert k₀ sm := by
      ext k; simp only [sm1, sm, k₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    let W : Fin n → Ω → ℝ := fun k ω ↦ W_fun k (fun l ↦ X l.val ω)
    let Sm : Ω → ℝ := fun ω ↦ ∑ k ∈ sm, X k ω * W k ω
    let κ : ℝ := t ^ 2 / (2 * (1 - t * (B * L_max) / 3))
    have hden_pos : 0 < 1 - t * (B * L_max) / 3 := by linarith
    have hκ_nn : 0 ≤ κ := by positivity
    let res : ∀ k : Fin n, k.val ≤ m → (sm → ℝ) → ({l : Fin n // l < k} → ℝ) :=
      fun k hk u l ↦ u ⟨l.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le l.property
          hk⟩⟩
    have hres_meas (k : Fin n) (hk : k.val ≤ m) : Measurable (res k hk) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let S_fun : (sm → ℝ) → ℝ := fun u ↦
      ∑ k ∈ sm.attach, u k * W_fun k.val (res k.val (le_of_lt
          (Finset.mem_filter.mp k.property).2) u)
    have hS_fun_meas : Measurable S_fun := Finset.measurable_sum _ fun k _ ↦
      (measurable_pi_apply k).mul
        ((hW_meas k.val).comp (hres_meas k.val (le_of_lt (Finset.mem_filter.mp k.property).2)))
    have hS_eq (ω : Ω) : Sm ω = S_fun (fun i : sm ↦ X i.val ω) :=
      (Finset.sum_attach sm (fun k ↦ X k ω * W_fun k (fun l ↦ X l.val ω))).symm
    have hSm_meas : AEMeasurable Sm P := (show Sm = S_fun ∘ (fun ω (i : sm) ↦ X i.val ω) from
      funext hS_eq) ▸ hS_fun_meas.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hmeas i.val)
    have hW0_meas : AEMeasurable (W k₀) P := ((hW_meas k₀).comp (hres_meas k₀ le_rfl))
      |>.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hmeas i.val)
    set MS : ℝ := ∑ k ∈ sm, B * L k
    have hL0_nn : 0 ≤ L k₀ := (abs_nonneg _).trans (hW_bound k₀ fun _ ↦ 0)
    have hWsq (ω : Ω) : W k₀ ω ^ 2 ≤ L k₀ ^ 2 :=
      (sq_abs (W k₀ ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hW_bound k₀ _) 2
    have hSm_bound : ∀ᵐ ω ∂P, |Sm ω| ≤ MS := (Filter.eventually_all.2 hbound).mono fun ω hω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hω k) (hW_bound k _) (abs_nonneg _) hB)
    have hExp_bound : ∀ᵐ ω ∂P, |Real.exp (t * Sm ω)| ≤ Real.exp (t * MS) :=
      hSm_bound.mono fun ω hω ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht
    have hExp_meas : AEMeasurable (fun ω ↦ Real.exp (t * Sm ω)) P :=
      Real.continuous_exp.measurable.comp_aemeasurable (hSm_meas.const_mul t)
    have hExpSm_int : Integrable (fun ω ↦ Real.exp (t * Sm ω)) P :=
      integrable_of_ae_abs_le hExp_meas hExp_bound
    have hExpStep_int : Integrable (fun ω ↦ Real.exp (t * (Sm ω + X k₀ ω * W k₀ ω))) P :=
      integrable_of_ae_abs_le (C := Real.exp (t * (MS + B * L k₀)))
        (Real.continuous_exp.measurable.comp_aemeasurable
          ((hSm_meas.add ((hmeas k₀).mul hW0_meas)).const_mul t)) <|
        hSm_bound.mp ((hbound k₀).mono fun ω hXω hSω ↦ by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans hSω)
            ((le_abs_self _).trans ((abs_mul _ _).trans_le
              (mul_le_mul hXω (hW_bound k₀ _) (abs_nonneg _) hB)))) ht)
    let f₁ : Ω → ℝ := fun ω ↦ Real.exp (t * Sm ω) * (t * W k₀ ω)
    let f₂ : Ω → ℝ := fun ω ↦ Real.exp (t * Sm ω) * (κ * W k₀ ω ^ 2)
    have hf₁_meas : AEMeasurable f₁ P := hExp_meas.mul (hW0_meas.const_mul t)
    have hf₂_meas : AEMeasurable f₂ P := hExp_meas.mul ((hW0_meas.pow_const 2).const_mul κ)
    have hf₂_bound : ∀ᵐ ω ∂P, |f₂ ω| ≤ Real.exp (t * MS) * (κ * L k₀ ^ 2) :=
      hExp_bound.mono fun ω hEω ↦ by
        rw [abs_of_pos (Real.exp_pos _)] at hEω; dsimp only [f₂]
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hκ_nn (sq_nonneg _)))]
        exact mul_le_mul hEω (mul_le_mul_of_nonneg_left (hWsq ω) hκ_nn)
          (mul_nonneg hκ_nn (sq_nonneg _)) (Real.exp_pos _).le
    have hf₁X_int : Integrable (fun ω ↦ f₁ ω * X k₀ ω) P :=
      integrable_of_ae_abs_le (C := Real.exp (t * MS) * (t * L k₀) * B) (hf₁_meas.mul (hmeas k₀)) <|
        hExp_bound.mp ((hbound k₀).mono fun ω hXω hEω ↦ by
          rw [abs_of_pos (Real.exp_pos _)] at hEω; dsimp only [f₁]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht]
          exact mul_le_mul (mul_le_mul hEω (mul_le_mul_of_nonneg_left (hW_bound k₀ _) ht)
            (mul_nonneg ht (abs_nonneg _)) (Real.exp_pos _).le) hXω (abs_nonneg _) (by positivity))
    have hf₂X2_int : Integrable (fun ω ↦ f₂ ω * X k₀ ω ^ 2) P :=
      integrable_of_ae_abs_le (C := Real.exp (t * MS) * (κ * L k₀ ^ 2) * B ^ 2)
        (hf₂_meas.mul ((hmeas k₀).pow_const 2)) <| hf₂_bound.mp ((hbound k₀).mono fun ω hXω h2ω ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (X k₀ ω))]
          exact mul_le_mul h2ω ((sq_abs (X k₀ ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hXω 2)
            (sq_nonneg _) (by positivity))
    have hpt : ∀ᵐ ω ∂P, Real.exp (t * (Sm ω + X k₀ ω * W k₀ ω)) ≤
        Real.exp (t * Sm ω) + f₁ ω * X k₀ ω + f₂ ω * X k₀ ω ^ 2 :=
      (hbound k₀).mono fun ω hXω ↦ by
        rw [mul_add, Real.exp_add]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_add_add_sq_div_of_le
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul hXω ((hW_bound k₀ _).trans (hL_le k₀)) (abs_nonneg _) hB))) ht)
          (by positivity) htb) (Real.exp_pos _).le).trans_eq (by dsimp only [f₁, f₂, κ]; ring)
    have hind_pair : IndepFun (fun ω ↦ (Sm ω, W k₀ ω)) (X k₀) P := by
      simpa only [Function.comp_def, ← hS_eq] using (h_indep.indepFun_finset₀ sm {k₀}
        (Finset.disjoint_singleton_right.mpr hk₀_not_mem) hmeas).comp
        (hS_fun_meas.prodMk ((hW_meas k₀).comp (hres_meas k₀ le_rfl)))
        (measurable_pi_apply (⟨k₀, by simp⟩ : ({k₀} : Finset (Fin n))))
    have hint_f₁ : ∫ ω, f₁ ω * X k₀ ω ∂P = 0 := by
      rw [(show IndepFun f₁ (X k₀) P from hind_pair.comp ((Real.continuous_exp.measurable.comp
        (measurable_fst.const_mul t)).mul (measurable_snd.const_mul t)) measurable_id)
        |>.integral_fun_mul_eq_mul_integral hf₁_meas.aestronglyMeasurable
          (hmeas k₀).aestronglyMeasurable, hmean k₀, mul_zero]
    have hint_f₂_le : ∫ ω, f₂ ω ∂P ≤ (κ * L k₀ ^ 2) * ∫ ω, Real.exp (t * Sm ω) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_of_ae_abs_le hf₂_meas hf₂_bound)
        (hExpSm_int.const_mul (κ * L k₀ ^ 2)) fun ω ↦ by
          dsimp only [f₂]; rw [mul_comm (κ * L k₀ ^ 2)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWsq ω) hκ_nn)
            (Real.exp_pos _).le
    have hint_f₂X2_le : ∫ ω, f₂ ω * X k₀ ω ^ 2 ∂P ≤
        (κ * v * L k₀ ^ 2) * ∫ ω, Real.exp (t * Sm ω) ∂P := by
      rw [(show IndepFun f₂ (fun ω ↦ X k₀ ω ^ 2) P from hind_pair.comp
        ((Real.continuous_exp.measurable.comp (measurable_fst.const_mul t)).mul
          ((measurable_snd.pow_const 2).const_mul κ)) (measurable_id.pow_const 2))
        |>.integral_fun_mul_eq_mul_integral hf₂_meas.aestronglyMeasurable
          ((hmeas k₀).pow_const 2).aestronglyMeasurable]
      exact (mul_le_mul hint_f₂_le (hvar k₀) (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (mul_nonneg hκ_nn (sq_nonneg _))
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le))).trans_eq (by ring)
    have h12_int : Integrable (fun ω ↦ Real.exp (t * Sm ω) + f₁ ω * X k₀ ω) P :=
      hExpSm_int.add hf₁X_int
    calc ∫ ω, Real.exp (t * ∑ k ∈ sm1, X k ω * W k ω) ∂P
        = ∫ ω, Real.exp (t * (Sm ω + X k₀ ω * W k₀ ω)) ∂P := integral_congr_ae (ae_of_all P
          fun ω ↦ by dsimp only; rw [hsm1_eq, Finset.sum_insert hk₀_not_mem, add_comm])
      _ ≤ ∫ ω, (Real.exp (t * Sm ω) + f₁ ω * X k₀ ω + f₂ ω * X k₀ ω ^ 2) ∂P :=
          integral_mono_ae hExpStep_int (h12_int.add hf₂X2_int) hpt
      _ = (∫ ω, Real.exp (t * Sm ω) ∂P) + 0 + ∫ ω, f₂ ω * X k₀ ω ^ 2 ∂P := by
          rw [integral_add h12_int hf₂X2_int, integral_add hExpSm_int hf₁X_int, hint_f₁]
      _ ≤ Real.exp (κ * v * L k₀ ^ 2) * ∫ ω, Real.exp (t * Sm ω) ∂P :=
          (by linarith : _ ≤ (1 + κ * v * L k₀ ^ 2) * ∫ ω, Real.exp (t * Sm ω) ∂P).trans
            (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (κ * v * L k₀ ^ 2)])
              (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
      _ ≤ Real.exp (κ * v * L k₀ ^ 2) *
            Real.exp ((v * ∑ k ∈ sm, L k ^ 2) * t ^ 2 / (2 * (1 - t * (B * L_max) / 3))) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (Real.exp_pos _).le
      _ = Real.exp ((v * ∑ k ∈ sm1, L k ^ 2) * t ^ 2 / (2 * (1 - t * (B * L_max) / 3))) := by
          rw [← Real.exp_add, hsm1_eq, Finset.sum_insert hk₀_not_mem]; congr 1; dsimp only [κ]; ring
private lemma measureReal_sum_mul_predictable_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    {W_fun : ∀ k : Fin n, ({l : Fin n // l < k} → ℝ) → ℝ} (hW_meas : ∀ k, Measurable (W_fun k))
    {L : Fin n → ℝ} {L_max : ℝ} (hL_le : ∀ k, L k ≤ L_max) (hL_max : 0 ≤ L_max)
    (hW_bound : ∀ k (u : {l : Fin n // l < k} → ℝ), |W_fun k u| ≤ L k)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ ∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)} ≤
      Real.exp (-u ^ 2 / (2 * (v * (∑ k : Fin n, L k ^ 2) + B * L_max * u / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)
  set V : ℝ := v * ∑ k : Fin n, L k ^ 2
  have hV_nn : 0 ≤ V := mul_nonneg hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases hu.eq_or_lt with rfl | hu_pos
  · exact (measureReal_mono (subset_univ _)).trans (by simp [probReal_univ])
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · have hS0 : ∀ᵐ ω ∂P, S ω = 0 := by
      rcases mul_eq_zero.mp hV0.symm with hv0 | hLsum0
      · exact (Filter.eventually_all.2 fun k ↦ ((integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_sq_of_ae_abs_le (hmeas k) (hbound k))).1
          (le_antisymm ((hvar k).trans_eq hv0) (integral_nonneg fun _ ↦ sq_nonneg _))).mono
          fun _ hω ↦ by simpa using hω).mono fun ω hω ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hω k]
      · exact ae_of_all P fun ω ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hL0 : L k = 0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
            fun _ _ ↦ sq_nonneg _).1 hLsum0 k (Finset.mem_univ k))
          simp [abs_nonpos_iff.mp ((hW_bound k _).trans_eq hL0)]
    have hle := measureReal_mono (μ := P) (show {ω | u ≤ S ω} ⊆ {ω | u ≤ |S ω|} from
      fun _ hω ↦ mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hω).trans (le_abs_self _)))
    rw [measureReal_abs_ge_eq_zero_of_ae_zero hS0 hu_pos] at hle; exact hle.trans (by positivity)
  set b : ℝ := B * L_max; have hD : 0 < V + b * u / 3 := by positivity
  set t : ℝ := u / (V + b * u / 3); have ht : 0 ≤ t := by positivity
  have htb : t * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]; nlinarith [mul_nonneg hB hL_max]
  have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    (hmeas k).mul ((hW_meas k).comp_aemeasurable (AEMeasurable.of_eval fun l ↦ hmeas l.val))
  have hS_le : ∀ᵐ ω ∂P, S ω ≤ ∑ k : Fin n, B * L k := (Filter.eventually_all.2 hbound).mono
    fun ω hω ↦ (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hω k) (hW_bound k _) (abs_nonneg _) hB))
  have hmgf := integral_exp_mul_sum_predictable_le h_indep hmeas hmean hB hbound hvar hW_meas
    hL_le hL_max hW_bound ht htb n le_rfl
  rw [show Finset.univ.filter (fun k : Fin n ↦ k.val < n) = Finset.univ by ext k; simp] at hmgf
  refine ((measure_ge_le_exp_mul_mgf u ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)).trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add]; congr 1
  rw [show 1 - t * b / 3 = V / (V + b * u / 3) from eq_div_of_mul_eq hD.ne' (by
    dsimp only [t]; rw [sub_mul, one_mul, show u / (V + b * u / 3) * b / 3 * (V + b * u / 3) =
      u / (V + b * u / 3) * (V + b * u / 3) * (b / 3) by ring, div_mul_cancel₀ _ hD.ne']; ring)]
  dsimp only [t]; field_simp [hD.ne', hV_pos.ne']; ring
/-- **Freedman's exponential inequality for predictable bounded multipliers** of independent
centered bounded real random variables `X_k` (`|X_k| ≤ B`, `∫ X_k² ≤ v`). -/
theorem measureReal_abs_sum_mul_predictable_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    {W_fun : ∀ k : Fin n, ({l : Fin n // l < k} → ℝ) → ℝ} (hW_meas : ∀ k, Measurable (W_fun k))
    {L : Fin n → ℝ} {L_max : ℝ} (hL_le : ∀ k, L k ≤ L_max) (hL_max : 0 ≤ L_max)
    (hW_bound : ∀ k (u : {l : Fin n // l < k} → ℝ), |W_fun k u| ≤ L k)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (v * (∑ k : Fin n, L k ^ 2) + B * L_max * u / 3))) := by
  have hup := measureReal_sum_mul_predictable_ge_le h_indep hmeas hmean hB hv hbound hvar hW_meas
    hL_le hL_max hW_bound hu
  have hlo := measureReal_sum_mul_predictable_ge_le h_indep hmeas hmean hB hv hbound hvar
    (W_fun := fun k f ↦ -W_fun k f) (fun k ↦ (hW_meas k).neg)
    hL_le hL_max (fun k f ↦ by simpa only [abs_neg] using hW_bound k f) hu
  have hset : {ω | u ≤ -(∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω))} =
      {ω | u ≤ ∑ k : Fin n, X k ω * -W_fun k (fun l ↦ X l.val ω)} := by
    ext ω; simp [mul_neg, Finset.sum_neg_distrib]
  exact (TauCeti.measureReal_le_abs_le_add).trans
    (by rw [hset]; exact (add_le_add hup hlo).trans_eq (by ring))
private lemma erase_eq_filter_lt_union_gt {n : ℕ} (k : Fin n) :
    Finset.univ.erase k = Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·) := by
  ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
    Finset.mem_filter]; exact ne_iff_lt_or_gt (a := l) (b := k)
private lemma realOffDiag_eq_sum_lower_tri {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l * x k * x l =
      ∑ k : Fin n, x k * ∑ l ∈ Finset.univ.filter (· < k), (A k l + A l k) * x l := by
  have hupper : ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (k < ·), A k l * x k * x l =
      ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), A l k * x k * x l := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [show ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l * x k * x l =
      (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), A k l * x k * x l) +
        ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (k < ·), A k l * x k * x l by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [erase_eq_filter_lt_union_gt k,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)],
    hupper, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_lower_tri_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), (A k l + A l k) ^ 2 ≤
      2 * ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l ^ 2 := by
  have h1 : ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), (A k l + A l k) ^ 2 ≤
      ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), (2 * A k l ^ 2 + 2 * A l k ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by nlinarith [sq_nonneg (A k l - A l k)]
  refine h1.trans_eq ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (· < k), A l k ^ 2 =
      ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (k < ·), A k l ^ 2 by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm],
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [erase_eq_filter_lt_union_gt k,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
private lemma bernstein_level_exp_le {V M c r : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M) (hc : 0 < c)
    (hc2 : c ≤ 2) (hr : 0 < r) (hpos : 0 < V ∨ 0 < M) :
    Real.exp (-(Real.sqrt (4 * V * r) + 2 * M * r) ^ 2 /
        (2 * (V + c * M * (Real.sqrt (4 * V * r) + 2 * M * r) / 3))) ≤ Real.exp (-r) := by
  set a : ℝ := Real.sqrt (4 * V * r); set b : ℝ := 2 * M * r
  have ha : 0 ≤ a := Real.sqrt_nonneg _; have hb : 0 ≤ b := by positivity
  have hD : 0 < 2 * (V + c * M * (a + b) / 3) := by
    rcases hpos with hVp | hMp
    · positivity
    · have : 0 < c * M * (a + b) / 3 := by positivity
      linarith
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD, show r * (2 * (V + c * M * (a + b) / 3)) =
    (1 / 2) * a ^ 2 + (c / 3) * b * (a + b) by
      rw [Real.sq_sqrt (by positivity)]; dsimp only [b]; ring]
  have hc3 := mul_le_of_le_one_left (mul_nonneg hb (add_nonneg ha hb)) (by linarith : c / 3 ≤ 1)
  nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]
/-- **Freedman exponential tail inequality for real off-diagonal quadratic forms**
`∑ k, ∑ l ≠ k, A k l * X k ω * X l ω` in bounded independent centered real random variables. -/
theorem measureReal_abs_realOffDiagQuadForm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v R_max A_inf : ℝ}
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hR_max : 0 ≤ R_max) (hA_inf : 0 ≤ A_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k : Fin n, ∑ l ∈ Finset.univ.erase k, (A k l ^ 2 + A l k ^ 2) ≤ R_max)
    (hA : ∀ k l : Fin n, k ≠ l → |A k l| ≤ A_inf) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | 8 * r * v * Real.sqrt (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l ^ 2) +
        (Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * A_inf +
          4 * Real.sqrt 2 * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2) +
        4 * r ^ 2 * B ^ 2 * A_inf <
        |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l * X k ω * X l ω|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-r) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set F2 : ℝ := ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set T : ℝ := 8 * r * v * Real.sqrt F2 +
    (Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * A_inf +
      4 * Real.sqrt 2 * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2) +
    4 * r ^ 2 * B ^ 2 * A_inf
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact (measureReal_mono (subset_univ _)).trans
      (by simp [probReal_univ]; linarith [Nat.cast_nonneg (α := ℝ) n])
  let R : Fin n → ℝ := fun k ↦ ∑ l ∈ Finset.univ.filter (· < k), (A k l + A l k) ^ 2
  have hR_nn (k : Fin n) : 0 ≤ R k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR_le (k : Fin n) : R k ≤ 2 * R_max :=
    ((Finset.sum_le_sum fun l _ ↦ by nlinarith [sq_nonneg (A k l - A l k)]).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl).2.ne, Finset.mem_univ _⟩)
        fun _ _ _ ↦ by positivity).trans_eq (Finset.mul_sum ..).symm)).trans
      (mul_le_mul_of_nonneg_left (hR k) zero_le_two)
  let L : Fin n → ℝ := fun k ↦ Real.sqrt (4 * v * R k * r) + 2 * B * A_inf * r
  let L_max : ℝ := Real.sqrt (8 * v * R_max * r) + 2 * B * A_inf * r
  have hL_nn (k : Fin n) : 0 ≤ L k := add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hL_max_nn : 0 ≤ L_max := add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hL_le (k : Fin n) : L k ≤ L_max :=
    add_le_add (Real.sqrt_le_sqrt (by nlinarith [hR_le k, mul_nonneg hv hr_pos.le])) le_rfl
  let Z : Fin n → Ω → ℝ := fun k ω ↦ ∑ l ∈ Finset.univ.filter (· < k), (A k l + A l k) * X l ω
  let W_fun : ∀ k : Fin n, ({l : Fin n // l < k} → ℝ) → ℝ := fun k f ↦
    max (-L k) (min (L k) (∑ l : {l : Fin n // l < k}, (A k l.val + A l.val k) * f l))
  have hW_meas (k : Fin n) : Measurable (W_fun k) := measurable_const.max (measurable_const.min
    (Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).const_mul _))
  have hW_bound (k : Fin n) (f : {l : Fin n // l < k} → ℝ) : |W_fun k f| ≤ L k :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hL_nn k]) (min_le_left _ _)⟩
  have hZ_tail (k : Fin n) : P.real {ω | L k < |Z k ω|} ≤ 2 * Real.exp (-r) := by
    have hcoeff_le (l : Fin n) : |if l < k then A k l + A l k else 0| ≤ 2 * A_inf := by
      split_ifs with hlk
      · exact (abs_add_le _ _).trans (by linarith [hA k l hlk.ne', hA l k hlk.ne])
      · simp; linarith
    have hZ_rew (ω : Ω) : Z k ω = ∑ l : Fin n, (if l < k then A k l + A l k else 0) * X l ω := by
      dsimp only [Z]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hsq_sum : ∑ l : Fin n, (if l < k then A k l + A l k else 0) ^ 2 = R k := by
      dsimp only [R]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    by_cases hpos_k : 0 < v * R k ∨ 0 < B * A_inf
    · have hbern := measureReal_abs_linearForm_ge_le h_indep hmeas hmean hB (by linarith)
        hbound hvar (fun l ↦ if l < k then A k l + A l k else 0) hcoeff_le (hL_nn k)
      simp_rw [← hZ_rew, hsq_sum] at hbern
      refine ((measureReal_mono (show {ω | L k < |Z k ω|} ⊆ {ω | L k ≤ |Z k ω|} from
        fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω)))).trans hbern).trans
        (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      simpa only [show B * (2 * A_inf) * L k = 2 * (B * A_inf) * L k by ring,
        show 4 * (v * R k) * r = 4 * v * R k * r by ring,
        show 2 * (B * A_inf) * r = 2 * B * A_inf * r by ring] using
        bernstein_level_exp_le (mul_nonneg hv (hR_nn k)) (mul_nonneg hB hA_inf) zero_lt_two
          le_rfl hr_pos hpos_k
    · push Not at hpos_k; have hBA0 : B * A_inf = 0 := le_antisymm hpos_k.2 (mul_nonneg hB hA_inf)
      have hZ0 : ∀ᵐ ω ∂P, Z k ω = 0 := (Filter.eventually_all.2 hbound).mono fun ω hω ↦ by
        rw [hZ_rew ω]; refine Finset.sum_eq_zero fun l _ ↦ abs_nonpos_iff.mp ?_
        rw [abs_mul]
        exact (mul_le_mul (hcoeff_le l) (hω l) (abs_nonneg _) (by linarith)).trans_eq (by linarith)
      rw [measureReal_abs_gt_eq_zero_of_ae_zero hZ0 (hL_nn k)]; positivity
  set V_tot : ℝ := v * ∑ k : Fin n, L k ^ 2
  have hV_tot_nn : 0 ≤ V_tot := mul_nonneg hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV_tot_le : V_tot ≤ 16 * v ^ 2 * F2 * r + 8 * (n : ℝ) * v * B ^ 2 * A_inf ^ 2 * r ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (c := 16 * v * F2 * r + 8 * (n : ℝ) * B ^ 2 * A_inf ^ 2 *
      r ^ 2) ?_ hv).trans_eq (by ring)
    calc ∑ k : Fin n, L k ^ 2
        ≤ ∑ k : Fin n, (8 * v * R k * r + 8 * B ^ 2 * A_inf ^ 2 * r ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            dsimp only [L]; nlinarith [Real.sq_sqrt (show 0 ≤ 4 * v * R k * r by positivity),
              sq_nonneg (Real.sqrt (4 * v * R k * r) - 2 * B * A_inf * r)]
      _ = 8 * v * r * (∑ k : Fin n, R k) + (n : ℝ) * (8 * B ^ 2 * A_inf ^ 2 * r ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 8 * v * r * (2 * F2) + (n : ℝ) * (8 * B ^ 2 * A_inf ^ 2 * r ^ 2) := by
          gcongr; exact sum_lower_tri_sq_le A
      _ = 16 * v * F2 * r + 8 * (n : ℝ) * B ^ 2 * A_inf ^ 2 * r ^ 2 := by ring
  set u_f : ℝ := Real.sqrt (4 * V_tot * r) + 2 * (B * L_max) * r
  have hu_f_nn : 0 ≤ u_f := add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hu_f_le_T : u_f ≤ T := by
    have hr32 : r * Real.sqrt r = r ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr_pos.le (by norm_num)]; norm_num
    have h1 : Real.sqrt (4 * V_tot * r) ≤ 8 * r * v * Real.sqrt F2 +
        Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * A_inf * r ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hr3sq : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
          show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hsq : (8 * r * v * Real.sqrt F2) ^ 2 +
          (Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * A_inf * r ^ ((3 : ℝ) / 2)) ^ 2 =
          4 * (16 * v ^ 2 * F2 * r + 8 * (n : ℝ) * v * B ^ 2 * A_inf ^ 2 * r ^ 2) * r := by
        calc _ = 64 * r ^ 2 * v ^ 2 * Real.sqrt F2 ^ 2 + Real.sqrt 32 ^ 2 *
              Real.sqrt ((n : ℝ) * v) ^ 2 * B ^ 2 * A_inf ^ 2 * (r ^ ((3 : ℝ) / 2)) ^ 2 := by ring
          _ = 64 * r ^ 2 * v ^ 2 * F2 + 32 * ((n : ℝ) * v) * B ^ 2 * A_inf ^ 2 * r ^ 3 := by
              rw [Real.sq_sqrt hF2_nn, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt (by positivity), hr3sq]
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_tot_le (by norm_num : (0 : ℝ) ≤ 4)) hr_pos.le,
        show 0 ≤ (8 * r * v * Real.sqrt F2) *
          (Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * A_inf * r ^ ((3 : ℝ) / 2)) by positivity]
    have h2 : 2 * (B * L_max) * r =
        4 * Real.sqrt 2 * B * Real.sqrt (v * R_max) * r ^ ((3 : ℝ) / 2) +
          4 * r ^ 2 * B ^ 2 * A_inf := by
      dsimp only [L_max]
      rw [show Real.sqrt (8 * v * R_max * r) =
          2 * Real.sqrt 2 * Real.sqrt (v * R_max) * Real.sqrt r by
        rw [show 8 * v * R_max * r = (2 ^ 2 * 2) * (v * R_max) * r by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two], ← hr32]; ring
    dsimp only [u_f, T]; linarith
  have hFreedman : P.real {ω | u_f < |∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)|} ≤
      2 * Real.exp (-r) := by
    by_cases hpos_f : 0 < V_tot ∨ 0 < B * L_max
    · refine ((measureReal_mono (show
        {ω | u_f < |∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)|} ⊆
        {ω | u_f ≤ |∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)|} from
        fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω)))).trans
        (measureReal_abs_sum_mul_predictable_ge_le h_indep hmeas hmean hB hv hbound hvar
          hW_meas hL_le hL_max_nn hW_bound hu_f_nn)).trans
        (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      simpa only [one_mul] using bernstein_level_exp_le hV_tot_nn (mul_nonneg hB hL_max_nn)
        zero_lt_one one_le_two hr_pos hpos_f
    · push Not at hpos_f
      have hBL0 : B * L_max = 0 := le_antisymm hpos_f.2 (mul_nonneg hB hL_max_nn)
      have hS0 : ∀ᵐ ω ∂P, ∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω) = 0 :=
        (Filter.eventually_all.2 hbound).mono fun ω hω ↦ Finset.sum_eq_zero fun k _ ↦
          abs_nonpos_iff.mp (by rw [abs_mul]; exact (mul_le_mul (hω k)
            ((hW_bound k _).trans (hL_le k)) (abs_nonneg _) hB).trans_eq hBL0)
      rw [measureReal_abs_gt_eq_zero_of_ae_zero hS0 hu_f_nn]; positivity
  have hsub : {ω | T < |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, A k l * X k ω * X l ω|} ⊆
      {ω | u_f < |∑ k : Fin n, X k ω * W_fun k (fun l ↦ X l.val ω)|} ∪
        ⋃ k : Fin n, {ω | L k < |Z k ω|} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union, mem_iUnion] at hω ⊢
    by_cases hgood : ∀ k : Fin n, |Z k ω| ≤ L k
    · left; rw [realOffDiag_eq_sum_lower_tri A (fun k ↦ X k ω)] at hω
      refine lt_of_le_of_lt hu_f_le_T (hω.trans_eq (congrArg abs (Finset.sum_congr rfl fun k _ ↦
        congrArg _ ?_)))
      have hZ_sub : ∑ l : {l : Fin n // l < k}, (A k l.val + A l.val k) * X l.val ω = Z k ω :=
        Finset.sum_bij (fun l _ ↦ l.val)
            (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun l hl ↦ ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      dsimp only [W_fun]
      rw [hZ_sub, min_eq_right (abs_le.mp (hgood k)).2, max_eq_right (abs_le.mp (hgood k)).1]
    · right; push Not at hgood; exact hgood
  have hunion : P.real (⋃ k : Fin n, {ω | L k < |Z k ω|}) ≤
      ∑ k : Fin n, P.real {ω | L k < |Z k ω|} := by
    simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_iUnion_fintype_le P _)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hFreedman (hunion.trans (Finset.sum_le_sum fun k _ ↦ hZ_tail k))).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
private lemma sum_erase_equiv {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [AddCommMonoid M] (e : ι ≃ κ) (f : ι → M) (k : κ) :
    ∑ l ∈ Finset.univ.erase k, f (e.symm l) = ∑ j ∈ Finset.univ.erase (e.symm k), f j :=
  Finset.sum_bij (fun l _ ↦ e.symm l)
    (fun l hl ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (e.symm.injective h),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun j hj ↦ ⟨e j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
      (by simpa using congrArg e.symm h), Finset.mem_univ _⟩, by simp⟩) (fun _ _ ↦ rfl)
/-- **Freedman exponential tail inequality for complex off-diagonal quadratic forms**
`offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ))` in bounded independent centered real random variables
(`|X_k| ≤ B`, `∫ X_k² ≤ v`), indexed by any finite type `ι`. -/
theorem measureReal_norm_offDiagQuadForm_gt_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v R_max M_inf : ℝ}
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hR_max : 0 ≤ R_max) (hM_inf : 0 ≤ M_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (M : Matrix ι ι ℂ)
    (hR : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) ≤ R_max)
    (hM : ∀ i j : ι, i ≠ j → ‖M i j‖ ≤ M_inf) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | 12 * r * v *
        Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2) +
        8 * r ^ ((3 : ℝ) / 2) * B *
          (Real.sqrt ((Fintype.card ι : ℝ) * v) * M_inf + Real.sqrt (v * R_max)) +
        6 * r ^ 2 * B ^ 2 * M_inf <
        ‖offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω‖} ≤
      4 * ((Fintype.card ι : ℝ) + 1) * Real.exp (-r) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι; let n : ℕ := Fintype.card ι
  let X' : Fin n → Ω → ℝ := fun k ω ↦ X (e.symm k) ω
  let M' : Matrix (Fin n) (Fin n) ℂ := fun k l ↦ M (e.symm k) (e.symm l)
  have hQ_eq (ω : Ω) : offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω =
      ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, M' k l * (X' k ω : ℂ) * (X' l ω : ℂ) := by
    rw [offDiagQuadForm_def]; refine (Fintype.sum_equiv e.symm _ _ fun k ↦ ?_).symm
    simpa only [M', X', Complex.star_def, Complex.conj_ofReal, mul_comm, mul_left_comm] using
      sum_erase_equiv e (fun j ↦ M (e.symm k) j * (X (e.symm k) ω : ℂ) * (X j ω : ℂ)) k
  have hF2_eq : ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, ‖M' k l‖ ^ 2 =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2 :=
    Fintype.sum_equiv e.symm _ _ fun k ↦ sum_erase_equiv e (fun j ↦ ‖M (e.symm k) j‖ ^ 2) k
  set F2 : ℝ := ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2
  set T_cx : ℝ := 12 * r * v * Real.sqrt F2 +
    8 * r ^ ((3 : ℝ) / 2) * B * (Real.sqrt ((n : ℝ) * v) * M_inf + Real.sqrt (v * R_max)) +
    6 * r ^ 2 * B ^ 2 * M_inf
  have hpart (φ : ℂ → ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) :
      P.real {ω | T_cx / Real.sqrt 2 <
          |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) * X' k ω * X' l ω|} ≤
        2 * ((n : ℝ) + 1) * Real.exp (-r) := by
    have hsq (k l : Fin n) : φ (M' k l) ^ 2 ≤ ‖M' k l‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2
    have hF_le : ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) ^ 2 ≤ F2 := by
      rw [← hF2_eq]; exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hsq k l
    have hT_le : Real.sqrt 2 * (8 * r * v * Real.sqrt (∑ k : Fin n,
          ∑ l ∈ Finset.univ.erase k, φ (M' k l) ^ 2) +
        (Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * M_inf +
          4 * Real.sqrt 2 * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2) +
        4 * r ^ 2 * B ^ 2 * M_inf) ≤ T_cx := by
      have h4s2 : Real.sqrt 2 * 4 ≤ 6 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hs2_32 : Real.sqrt 2 * Real.sqrt 32 = 8 := by
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 32 = 8 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hs2_s2 : Real.sqrt 2 * (4 * Real.sqrt 2) = 8 := by
        rw [show Real.sqrt 2 * (4 * Real.sqrt 2) = 4 * Real.sqrt 2 ^ 2 by ring,
          Real.sq_sqrt zero_le_two]; norm_num
      have h1 : Real.sqrt 2 * (8 * r * v * Real.sqrt
          (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) ^ 2)) ≤ 12 * r * v * Real.sqrt F2 :=
        ((by ring : Real.sqrt 2 * (8 * r * v * Real.sqrt
            (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) ^ 2)) =
          (Real.sqrt 2 * 8) * (r * v * Real.sqrt
            (∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) ^ 2))).trans_le
          (mul_le_mul (show Real.sqrt 2 * 8 ≤ 12 by linarith)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF_le) (mul_nonneg hr hv))
            (by positivity) (by norm_num))).trans_eq (by ring)
      have h2 : Real.sqrt 2 * ((Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * M_inf +
            4 * Real.sqrt 2 * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2)) =
          8 * r ^ ((3 : ℝ) / 2) * B *
            (Real.sqrt ((n : ℝ) * v) * M_inf + Real.sqrt (v * R_max)) := by
        rw [show Real.sqrt 2 * ((Real.sqrt 32 * Real.sqrt ((n : ℝ) * v) * B * M_inf +
            4 * Real.sqrt 2 * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2)) =
          ((Real.sqrt 2 * Real.sqrt 32) * Real.sqrt ((n : ℝ) * v) * B * M_inf +
            (Real.sqrt 2 * (4 * Real.sqrt 2)) * B * Real.sqrt (v * R_max)) * r ^ ((3 : ℝ) / 2) by
          ring, hs2_32, hs2_s2]; ring
      rw [mul_add, mul_add]; dsimp only [T_cx]
      nlinarith [show 0 ≤ r ^ 2 * B ^ 2 * M_inf by positivity]
    refine (measureReal_mono (show {ω | T_cx / Real.sqrt 2 <
        |∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, φ (M' k l) * X' k ω * X' l ω|} ⊆ _ from
      fun _ hω ↦ mem_ofPred_eq.mpr (lt_of_le_of_lt
        ((le_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mpr hT_le) (mem_ofPred_eq.mp hω)))).trans
      (measureReal_abs_realOffDiagQuadForm_gt_le (h_indep.precomp e.symm.injective)
        (fun k ↦ hmeas (e.symm k)) (fun k ↦ hmean (e.symm k)) hB hv hR_max hM_inf
        (fun k ↦ hbound (e.symm k)) (fun k ↦ hvar (e.symm k)) (fun k l ↦ φ (M' k l))
        (fun k ↦ (Finset.sum_le_sum fun l _ ↦ add_le_add (hsq k l) (hsq l k)).trans (by
          rw [sum_erase_equiv e (fun j ↦ ‖M (e.symm k) j‖ ^ 2 + ‖M j (e.symm k)‖ ^ 2) k]
          exact hR (e.symm k)))
        (fun k l hkl ↦ (hφ _).trans (hM _ _ fun h ↦ hkl (e.symm.injective h))) hr)
  have hsub := complex_norm_gt_subset_re_im
    (f := offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ))) (show 0 ≤ T_cx by positivity)
  have hre (ω : Ω) : (offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω).re =
      ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, (M' k l).re * X' k ω * X' l ω := by
    rw [hQ_eq ω]; simp [Complex.re_sum]
  have him (ω : Ω) : (offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω).im =
      ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, (M' k l).im * X' k ω * X' l ω := by
    rw [hQ_eq ω]; simp [Complex.im_sum]
  simp_rw [hre, him] at hsub
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hpart Complex.re Complex.abs_re_le_norm)
      (hpart Complex.im Complex.abs_im_le_norm)).trans_eq (by dsimp only [n]; ring))
/-- **Even-moment (`L^{2q}`) bound for complex off-diagonal quadratic forms** in bounded independent
centered real random variables. -/
theorem tw_int_norm_offDiagQF_sq_le₁ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) {B v R_max M_inf : ℝ}
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hR_max : 0 ≤ R_max) (hM_inf : 0 ≤ M_inf)
    (hbound : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) (hvar : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v)
    (M : Matrix ι ι ℂ)
    (hR : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, (‖M i j‖ ^ 2 + ‖M j i‖ ^ 2) ≤ R_max)
    (hM : ∀ i j : ι, i ≠ j → ‖M i j‖ ≤ M_inf) {q : ℕ} (hq : 1 ≤ q) :
    ∫ ω, ‖offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω‖ ^ (2 * q) ∂P ≤
      4 * ((Fintype.card ι : ℝ) + 1) *
        ((36 * v * Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2)) ^ (2 * q) *
            ((2 * q).factorial : ℝ) +
          (24 * B * (Real.sqrt ((Fintype.card ι : ℝ) * v) * M_inf +
            Real.sqrt (v * R_max))) ^ (2 * q) * ((3 * q).factorial : ℝ) +
          (18 * B ^ 2 * M_inf) ^ (2 * q) * ((4 * q).factorial : ℝ)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set F2 : ℝ := ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2
  set a₁ : ℝ := 12 * v * Real.sqrt F2; set a₃ : ℝ := 6 * B ^ 2 * M_inf
  set a₂ : ℝ := 8 * B * (Real.sqrt ((Fintype.card ι : ℝ) * v) * M_inf + Real.sqrt (v * R_max))
  have hQ_meas : AEMeasurable (fun ω ↦ ‖offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω‖) P := by
    rw [show offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) = fun ω ↦ ∑ i : ι,
      ∑ j ∈ Finset.univ.erase i, star (X i ω : ℂ) * M i j * (X j ω : ℂ) from
      funext fun ω ↦ offDiagQuadForm_def _ _ ω]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum (Finset.univ.erase i) fun j _ ↦
        ((Complex.continuous_conj.measurable.comp_aemeasurable
          (Complex.continuous_ofReal.measurable.comp_aemeasurable (hmeas i))).mul_const (M i j)).mul
          (Complex.continuous_ofReal.measurable.comp_aemeasurable (hmeas j))).norm
  by_cases hpos : 0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃
  · have htail (r : ℝ) (hr : 0 < r) :
        P.real {ω | a₁ * r + a₂ * r ^ ((3 : ℝ) / 2) + a₃ * r ^ 2 <
            ‖offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω‖} ≤
          4 * ((Fintype.card ι : ℝ) + 1) * Real.exp (-r) := by
      rw [show a₁ * r + a₂ * r ^ ((3 : ℝ) / 2) + a₃ * r ^ 2 =
        12 * r * v * Real.sqrt F2 + 8 * r ^ ((3 : ℝ) / 2) * B *
          (Real.sqrt ((Fintype.card ι : ℝ) * v) * M_inf + Real.sqrt (v * R_max)) +
        6 * r ^ 2 * B ^ 2 * M_inf by dsimp only [a₁, a₂, a₃]; ring]
      exact measureReal_norm_offDiagQuadForm_gt_le h_indep hmeas hmean hB hv hR_max hM_inf
        hbound hvar M hR hM hr.le
    simpa only [show 3 * a₁ = 36 * v * Real.sqrt F2 by dsimp only [a₁]; ring,
      show 3 * a₂ = 24 * B * (Real.sqrt ((Fintype.card ι : ℝ) * v) * M_inf +
        Real.sqrt (v * R_max)) by dsimp only [a₂]; ring,
      show 3 * a₃ = 18 * B ^ 2 * M_inf by dsimp only [a₃]; ring] using
      integral_norm_pow_two_mul_le_of_poly_exp_tail hQ_meas (by positivity) (by positivity)
        (by positivity) (by positivity) hpos htail hq
  · push Not at hpos
    have ha3_0 : B ^ 2 * M_inf = 0 := by nlinarith [hpos.2.2, show 0 ≤ a₃ by positivity]
    have hzero : ∀ᵐ ω ∂P, ‖offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω‖ ^ (2 * q) = 0 := by
      filter_upwards [Filter.eventually_all.2 hbound] with ω hω
      rw [show offDiagQuadForm M (fun k ω ↦ (X k ω : ℂ)) ω = 0 by
        rw [offDiagQuadForm_def]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
          norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul (mul_le_mul (hω i) (hM i j (Finset.mem_erase.mp hj).1.symm)
          (norm_nonneg _) hB) (hω j) (abs_nonneg _) (by positivity)).trans_eq (by linarith),
        norm_zero, zero_pow (by omega)]
    rw [integral_congr_ae hzero, integral_zero]; positivity
end FreedmanAndOffDiag
end ProbabilityTheory
/-! ### Deterministic Hermitian resolvent identities and bounds -/
section ResolventAlgebra
open scoped Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace IsHermitian
variable {A : Matrix n n ℂ}
/-- **Transpose symmetry of the resolvent** for real symmetric Hermitian matrices. -/
theorem transpose_inv_sub_smul_one_of_im_eq_zero (hA : A.IsHermitian)
    (hreal : ∀ i j : n, (A i j).im = 0) (z : ℂ) : (A - z • 1)⁻¹ᵀ = (A - z • 1)⁻¹ := by
  have hAT : Aᵀ = A := Matrix.ext fun i j ↦ by
    simpa only [Matrix.transpose_apply, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (hreal j i)] using hA.apply i j
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hAT]
/-- Entrywise symmetry `(A - z • 1)⁻¹ i j = (A - z • 1)⁻¹ j i` for real symmetric matrices. -/
theorem inv_sub_smul_one_apply_symm_of_im_eq_zero (hA : A.IsHermitian)
    (hreal : ∀ i j : n, (A i j).im = 0) (z : ℂ) (i j : n) :
    (A - z • 1)⁻¹ i j = (A - z • 1)⁻¹ j i := by
  simpa only [Matrix.transpose_apply] using
    congrFun (congrFun (hA.transpose_inv_sub_smul_one_of_im_eq_zero hreal z) j) i
/-- Every diagonal entry of a Hermitian resolvent is nonzero off the real axis (`z.im ≠ 0`). -/
theorem inv_sub_smul_one_apply_self_ne_zero (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    (A - z • 1)⁻¹ i i ≠ 0 := by
  intro h0; have him := hA.im_neg_inv_inv_sub_smul_one_apply_self hz i
  rw [h0] at him; norm_num at him
  have hnn : 0 ≤ ∑ j : {a // a ≠ i},
      ‖(((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
          fun a : {a // a ≠ i} ↦ A a i) j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases him with h | h; · exact hz h
  · linarith
/-- **Column Ward identity:** `∑ i, ‖G_{ij}‖² = Im (G_{jj}) / Im z`. -/
theorem sum_norm_inv_sub_smul_one_apply_col_sq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (j : n) : ∑ i : n, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = ((A - z • 1)⁻¹ j j).im / z.im := by
  have h := hA.im_star_dotProduct_inv_sub_smul_one_mulVec hz (Pi.single j (1 : ℂ))
  simp [Matrix.mulVec_single] at h; exact eq_div_of_mul_eq hz (by linarith)
/-- **Frobenius Ward identity:** `∑ i j, ‖G_{ij}‖² = Im (tr G) / Im z`. -/
theorem sum_sum_norm_inv_sub_smul_one_apply_sq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ∑ i : n, ∑ j : n, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = (A - z • 1)⁻¹.trace.im / z.im := by
  have hrow (i : n) : ∑ j : n, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
    simpa using hA.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hz) i
  simp_rw [hrow, ← Finset.sum_div, Matrix.trace, Matrix.diag_apply, Complex.im_sum]
/-- **Entrywise resolvent bound:** `‖(A - z • 1)⁻¹ i j‖ ≤ |z.im|⁻¹`. -/
theorem norm_inv_sub_smul_one_apply_le (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i j : n) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ |z.im|⁻¹ :=
  (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    (by simpa using hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz))
/-- **Entrywise spectral-parameter Lipschitz bound:**
`‖G(z)_{ij} - G(w)_{ij}‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹`. -/
theorem norm_inv_sub_smul_one_apply_sub_le_parameter (hA : A.IsHermitian) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (i j : n) :
    ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ := by
  simpa only [Matrix.sub_apply] using (Matrix.norm_apply_le_l2_opNorm ((A - z • 1)⁻¹ -
    (A - w • 1)⁻¹) i j).trans (by
    simpa using hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
      (z := z) (w := w) (by simpa using hz) (by simpa using hw))
/-- **Leave-one-out off-diagonal row expansion:** `G_{ik} = -G_{ii} * (a_iᴴ G^{(i)})_k`. -/
theorem inv_sub_smul_one_apply_row_eq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (k : {a // a ≠ i}) :
    (A - z • 1)⁻¹ i k.val = -(A - z • 1)⁻¹ i i *
      (star (fun a : {a // a ≠ i} ↦ A a.val i) ᵥ*
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) k := by
  let Ai : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix (↑) (↑)
  have hu := (isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hui := (isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : {a // a ≠ i} → n)).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul : (fun m : {a // a ≠ i} ↦ (A - z • 1)⁻¹ i m.val) ᵥ* (Ai - z • 1) =
      -((A - z • 1)⁻¹ i i) • star (fun a : {a // a ≠ i} ↦ A a.val i) := by
    ext m
    have h0 : ((A - z • 1)⁻¹ * (A - z • 1)) i m.val = 0 := by
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_apply_ne m.property.symm]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show ∑ x ∈ Finset.univ.erase i, (A - z • 1)⁻¹ i x * (A - z • 1) x m.val =
          ((fun a : {a // a ≠ i} ↦ (A - z • 1)⁻¹ i a.val) ᵥ* (Ai - z • 1)) m from
        Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun a _ ↦ ⟨a.val, Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ by simp [Ai, Matrix.one_apply, Subtype.ext_iff]),
      show (A - z • 1) i m.val = star (A m.val i) by
        simp [Matrix.one_apply_ne m.property.symm, ← hA.apply i m.val]] at h0
    simpa only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, neg_mul] using
      eq_neg_of_add_eq_zero_right h0
  have hres := congrFun (congrArg (· ᵥ* (Ai - z • 1)⁻¹) hmul) k
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hui, Matrix.vecMul_one,
    Matrix.smul_vecMul] at hres; simpa [Ai] using hres
/-- **Leave-one-out off-diagonal column expansion:** `G_{ji} = -G_{ii} * (G^{(i)} a_i)_j`. -/
theorem inv_sub_smul_one_apply_col_eq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j : {a // a ≠ i}) :
    (A - z • 1)⁻¹ j.val i = -(A - z • 1)⁻¹ i i *
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun a : {a // a ≠ i} ↦ A a.val i) j := by
  have hconjA (a b : n) : conj ((A - conj z • 1)⁻¹ a b) = (A - z • 1)⁻¹ b a := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg conj (congrFun (congrFun (hA.conjTranspose_inv_sub_smul_one z) a) b).symm
  have hconjM (a b : {x // x ≠ i}) :
      conj (((A.submatrix (↑) (↑) : Matrix {x // x ≠ i} {x // x ≠ i} ℂ) - conj z • 1)⁻¹ a b) =
        ((A.submatrix (↑) (↑) : Matrix {x // x ≠ i} {x // x ≠ i} ℂ) - z • 1)⁻¹ b a := by
    simpa [Matrix.conjTranspose_apply] using congrArg conj (congrFun (congrFun
      ((hA.submatrix ((↑) : {x // x ≠ i} → n)).conjTranspose_inv_sub_smul_one z) a) b).symm
  have hrow := congrArg conj
    (hA.inv_sub_smul_one_apply_row_eq (z := conj z) (by simpa using hz) i j)
  rw [hconjA i j.val, map_mul, map_neg, hconjA i i] at hrow
  refine hrow.trans (congrArg _ ?_)
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.star_apply,
    Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, hconjM a j]
/-- **Exact Schur minor-difference identity:** `G_{jk} - G^{(i)}_{jk} = G_{ji} G_{ik} / G_{ii}`. -/
theorem inv_sub_smul_one_sub_minor_apply_eq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j k : {a // a ≠ i}) :
    (A - z • 1)⁻¹ j.val k.val -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j k =
      (A - z • 1)⁻¹ j.val i * (A - z • 1)⁻¹ i k.val / (A - z • 1)⁻¹ i i := by
  have hne := hA.inv_sub_smul_one_apply_self_ne_zero hz i
  rw [hA.inv_sub_smul_one_apply_minor hz i j k, add_sub_cancel_left,
    hA.inv_sub_smul_one_apply_col_eq hz i j, hA.inv_sub_smul_one_apply_row_eq hz i k]
  field_simp [hne]
/-- **Hermitian perturbation identity:** `((A + V) - z • 1)⁻¹ - (A - z • 1)⁻¹ = -(G * V * G')`. -/
theorem inv_add_sub_smul_one_sub (hA : A.IsHermitian) {V : Matrix n n ℂ} (hV : V.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ((A + V) - z • 1)⁻¹ - (A - z • 1)⁻¹ = -((A - z • 1)⁻¹ * V * ((A + V) - z • 1)⁻¹) := by
  have h := hA.inv_sub_smul_one_sub_inv_sub_smul_one (hA.add hV) (z := z) (w := z)
    (by simpa using hz) (by simpa using hz)
  simp only [add_sub_cancel_left, sub_self, zero_smul, add_zero] at h; rw [← neg_sub, h]
/-- **Arbitrary-order Born/Neumann resolvent expansion:** `G' = ∑_{k < m} (-G V)^k G + (-G V)^m G'`.
-/
theorem inv_add_sub_smul_one_expansion (hA : A.IsHermitian) {V : Matrix n n ℂ} (hV : V.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) :
    ((A + V) - z • 1)⁻¹ =
      (∑ k ∈ Finset.range m, (-((A - z • 1)⁻¹ * V)) ^ k * (A - z • 1)⁻¹) +
        (-((A - z • 1)⁻¹ * V)) ^ m * ((A + V) - z • 1)⁻¹ := by
  set G := (A - z • 1)⁻¹; set G' := ((A + V) - z • 1)⁻¹
  have hstep : G' = G + (-(G * V)) * G' := by
    have h := hA.inv_add_sub_smul_one_sub hV hz; change G' - G = -(G * V * G') at h
    rw [sub_eq_iff_eq_add] at h; simpa only [Matrix.neg_mul, add_comm] using h
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_assoc, pow_succ, Matrix.mul_assoc,
      ← Matrix.mul_add, ← hstep]; exact ih
end IsHermitian
end Matrix
end ResolventAlgebra
/-! ### Variance-matrix Dobrushin contraction, edge stability, and coarse operator-norm tail -/
section VarianceMatrixAndCoarseOpNorm
open scoped Matrix.Norms.L2Operator
namespace ProbabilityTheory
/-- **Dobrushin `ℓ^∞` contraction on `1^⊥`:** for `S` with diagonal `≥ 0`, off-diagonal `≥ c_lo`,
row sums `≤ R_hi`, and mean-zero `u` (`‖u j‖ ≤ M`), `‖(S u)_i‖ ≤ (R_hi - (N - 2) c_lo) M`. -/
theorem norm_sum_varianceMatrix_mul_le_of_sum_eq_zero {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {c_lo R_hi M : ℝ} (hc_lo : 0 ≤ c_lo) (hM : 0 ≤ M)
    (hdiag : ∀ i : Fin N, 0 ≤ S i i) (hoff : ∀ i j : Fin N, i ≠ j → c_lo ≤ S i j)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, S i j ≤ R_hi)
    (u : Fin N → ℂ) (hsum : ∑ j : Fin N, u j = 0) (hu : ∀ j : Fin N, ‖u j‖ ≤ M) (i : Fin N) :
    ‖∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ (R_hi - ((N : ℝ) - 2) * c_lo) * M := by
  have hshift : ∑ j : Fin N, (S i j : ℂ) * u j = ∑ j : Fin N, ((S i j - c_lo : ℝ) : ℂ) * u j := by
    simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
      sub_zero]
  have habs_sum : ∑ j : Fin N, |S i j - c_lo| ≤ R_hi - ((N : ℝ) - 2) * c_lo := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, |S i j - c_lo| =
        (∑ j : Fin N, S i j) - S i i - ((N : ℝ) - 1) * c_lo := by
      rw [Finset.sum_congr rfl fun j hj ↦
          abs_of_nonneg (sub_nonneg.mpr (hoff i j (Finset.mem_erase.mp hj).1.symm)),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos i), Nat.cast_one]
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i)]
    linarith [hrow i, show |S i i - c_lo| ≤ S i i + c_lo from
      abs_le.mpr ⟨by linarith [hdiag i], by linarith [hc_lo]⟩]
  exact (by rw [hshift] : ‖_‖ = ‖∑ j : Fin N, ((S i j - c_lo : ℝ) : ℂ) * u j‖).trans_le <|
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])).trans
      (((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)).trans_eq
        (Finset.sum_mul ..).symm).trans (mul_le_mul_of_nonneg_right habs_sum hM))
/-- **Invertibility of `1 - w • S` on `1^⊥` up to `‖w‖ ≤ 1`.** -/
theorem stability_sub_smul_varianceMatrix_of_sum_eq_zero {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {c_lo R_hi E : ℝ} (hc_lo : 0 ≤ c_lo) (hE : 0 ≤ E)
    (hdiag : ∀ i : Fin N, 0 ≤ S i i) (hoff : ∀ i j : Fin N, i ≠ j → c_lo ≤ S i j)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, S i j ≤ R_hi) {w : ℂ}
    (u : Fin N → ℂ) (hsum : ∑ j : Fin N, u j = 0)
    (hres : ∀ i : Fin N, ‖u i - w * ∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ E) (i : Fin N) :
    (1 - ‖w‖ * (R_hi - ((N : ℝ) - 2) * c_lo)) * ‖u i‖ ≤ E := by
  by_cases hN : N = 0; · subst hN; exact Fin.elim0 i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖u j‖)
    ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
  have hstep := norm_sum_varianceMatrix_mul_le_of_sum_eq_zero S hc_lo (norm_nonneg _) hdiag hoff
    hrow u hsum (fun j ↦ hi₀ j (Finset.mem_univ j)) i₀
  have htri : ‖u i₀‖ ≤ ‖u i₀ - w * ∑ j : Fin N, (S i₀ j : ℂ) * u j‖ +
      ‖w‖ * ‖∑ j : Fin N, (S i₀ j : ℂ) * u j‖ :=
    (congrArg norm (by ring : u i₀ = (u i₀ - w * ∑ j : Fin N, (S i₀ j : ℂ) * u j) +
      w * ∑ j : Fin N, (S i₀ j : ℂ) * u j)).trans_le ((norm_add_le _ _).trans_eq (by rw [norm_mul]))
  have hmax : (1 - ‖w‖ * (R_hi - ((N : ℝ) - 2) * c_lo)) * ‖u i₀‖ ≤ E := by
    have := mul_le_mul_of_nonneg_left hstep (norm_nonneg w); linarith [hres i₀]
  rcases le_or_gt 0 (1 - ‖w‖ * (R_hi - ((N : ℝ) - 2) * c_lo)) with hpos | hneg
  · exact (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) hpos).trans hmax
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg _)).trans hE
/-- **Averaged self-consistent mean equation for symmetric approximate-stochastic matrices.** -/
theorem norm_one_sub_mul_mean_sub_mean_residual_le {N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_symm : ∀ i j : Fin N, S i j = S j i)
    {δ M : ℝ} (hδ : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ δ)
    (w : ℂ) (v : Fin N → ℂ) (hv : ∀ j : Fin N, ‖v j‖ ≤ M) :
    ‖(1 - w) * ((N : ℂ)⁻¹ * ∑ j : Fin N, v j) -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (v i - w * ∑ j : Fin N, (S i j : ℂ) * v j)‖ ≤
      ‖w‖ * δ * M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hid : (1 - w) * ((N : ℂ)⁻¹ * ∑ j : Fin N, v j) -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (v i - w * ∑ j : Fin N, (S i j : ℂ) * v j) =
      w * (N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, S j i - 1 : ℝ) : ℂ) * v j) := by
    have hswap : ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * v j =
        ∑ j : Fin N, ((∑ i : Fin N, S j i : ℝ) : ℂ) * v j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, Complex.ofReal_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_symm i j]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hswap, Complex.ofReal_sub,
      Complex.ofReal_one, sub_mul, one_mul, Finset.sum_sub_distrib]; ring
  rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (show _ ≤ ∑ _j : Fin N, (δ * M) from
    Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hδ j) (hv j) (norm_nonneg _) ((abs_nonneg _).trans (hδ j))))
    (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne'])
/-- **Uniform edge-valid stability on `1^⊥`** for symmetric approximate variance matrices `S`. -/
theorem stability_sub_smul_varianceMatrix_perp {N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_symm : ∀ i j : Fin N, S i j = S j i)
    {c_lo δ E : ℝ} (hc_lo : 0 ≤ c_lo) (hδ_nn : 0 ≤ δ) (hE : 0 ≤ E)
    (hdiag : ∀ i : Fin N, 0 ≤ S i i) (hoff : ∀ i j : Fin N, i ≠ j → c_lo ≤ S i j)
    (hδ : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ δ) (w : ℂ) (v : Fin N → ℂ)
    (hres : ∀ i : Fin N,
      ‖(v i - w * ∑ j : Fin N, (S i j : ℂ) * v j) -
        (N : ℂ)⁻¹ * ∑ k : Fin N, (v k - w * ∑ j : Fin N, (S k j : ℂ) * v j)‖ ≤ E)
    (i : Fin N) :
    (1 - ‖w‖ * ((1 + δ) - ((N : ℝ) - 2) * c_lo + δ)) *
        ‖v i - (N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ ≤
      E + 2 * ‖w‖ * δ * ‖(N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ := by
  set vbar : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, v j; let u : Fin N → ℂ := fun j ↦ v j - vbar
  have husum : ∑ j : Fin N, u j = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, vbar, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hN.ne'),
      one_mul, sub_self]
  have hrow (k : Fin N) : ∑ j : Fin N, S k j ≤ 1 + δ := by linarith [(abs_le.mp (hδ k)).2]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖u j‖)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set M_perp : ℝ := ‖u i₀‖; set r : Fin N → ℂ := fun k ↦ v k - w * ∑ j : Fin N, (S k j : ℂ) * v j
  set rbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, r k
  have hmean_err : ‖(1 - w) * vbar - rbar‖ ≤ ‖w‖ * δ * (‖vbar‖ + M_perp) :=
    norm_one_sub_mul_mean_sub_mean_residual_le hN S hS_symm hδ w v fun j ↦
      (congrArg norm (by dsimp only [u]; ring : v j = vbar + u j)).trans_le
        ((norm_add_le _ _).trans (add_le_add le_rfl (hi₀ j (Finset.mem_univ j))))
  have hres_u (k : Fin N) : ‖u k - w * ∑ j : Fin N, (S k j : ℂ) * u j‖ ≤
      E + ‖w‖ * δ * (‖vbar‖ + M_perp) + ‖w‖ * δ * ‖vbar‖ := by
    rw [show u k - w * ∑ j : Fin N, (S k j : ℂ) * u j =
        (r k - rbar) - ((1 - w) * vbar - rbar) +
          w * (((∑ j : Fin N, S k j - 1 : ℝ) : ℂ) * vbar) by
      have hsplit : ∑ j : Fin N, (S k j : ℂ) * v j =
          (∑ j : Fin N, (S k j : ℂ) * u j) + ((∑ j : Fin N, S k j : ℝ) : ℂ) * vbar := by
        simp_rw [u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sum]; ring
      dsimp only [r, u]; rw [hsplit, Complex.ofReal_sub, Complex.ofReal_one]; ring]
    have h3 : ‖w * (((∑ j : Fin N, S k j - 1 : ℝ) : ℂ) * vbar)‖ ≤ ‖w‖ * δ * ‖vbar‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ k) (norm_nonneg w))
        (norm_nonneg vbar)
    have h12 := (norm_add_le ((r k - rbar) - ((1 - w) * vbar - rbar)) _).trans
      (add_le_add (norm_sub_le (r k - rbar) ((1 - w) * vbar - rbar)) h3)
    linarith [hres k, hmean_err]
  have hstab := stability_sub_smul_varianceMatrix_of_sum_eq_zero S hc_lo (by positivity) hdiag hoff
    hrow u husum hres_u i₀
  have hmax : (1 - ‖w‖ * ((1 + δ) - ((N : ℝ) - 2) * c_lo + δ)) * M_perp ≤
      E + 2 * ‖w‖ * δ * ‖vbar‖ := by dsimp only [M_perp] at *; linarith
  rcases le_or_gt 0 (1 - ‖w‖ * ((1 + δ) - ((N : ℝ) - 2) * c_lo + δ)) with hpos | hneg
  · exact (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) hpos).trans hmax
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg _)).trans (by positivity)
/-- **Specialization of edge-valid `1^⊥` stability to any `IsAsymptoticWignerMatrix`.** -/
theorem varianceMatrix_stability_of_isAsymptoticWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hH : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {E : ℝ} (hE : 0 ≤ E)
    (w : ℂ) (v : Fin N → ℂ)
    (hres : ∀ i : Fin N,
      ‖(v i - w * ∑ j : Fin N, ((∫ ω, ‖H ω i j‖ ^ 2 ∂P : ℝ) : ℂ) * v j) -
        (N : ℂ)⁻¹ * ∑ k : Fin N,
          (v k - w * ∑ j : Fin N, ((∫ ω, ‖H ω k j‖ ^ 2 ∂P : ℝ) : ℂ) * v j)‖ ≤ E)
    (i : Fin N) :
    (1 - ‖w‖ * ((1 + c₃ / N) - ((N : ℝ) - 2) * (c₁ / N) + c₃ / N)) *
        ‖v i - (N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ ≤
      E + 2 * ‖w‖ * (c₃ / N) * ‖(N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ := by
  obtain ⟨hc₁, _, hc₃, hherm, _, _, _, _, hrow, hoff, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hH
  refine stability_sub_smul_varianceMatrix_perp hN (fun i j ↦ ∫ ω, ‖H ω i j‖ ^ 2 ∂P)
    (fun i j ↦ integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only; rw [← (hherm ω).apply j i, Complex.star_def, Complex.norm_conj]))
    (div_nonneg hc₁.le (Nat.cast_nonneg N)) (div_nonneg hc₃ (Nat.cast_nonneg N)) hE
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hoff hrow w v hres i
private lemma sum_symm_eq_upper_tri {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j : Fin N, f j i = f i j) :
    ∑ i : Fin N, ∑ j : Fin N, f i j =
      ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        (if p.val.1 = p.val.2 then (1 : ℝ) else 2) * f p.val.1 p.val.2 := by
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin N × Fin N ↦ q.1 ≤ q.2)]
  have h1 : ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≤ q.2), f q.1 q.2 =
      ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, f p.val.1 p.val.2 :=
    Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p _ ↦ ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩, rfl⟩)
          (fun _ _ ↦ rfl)
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ ¬q.1 ≤ q.2), f q.1 q.2 =
      ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        (if p.val.1 = p.val.2 then (0 : ℝ) else 1) * f p.val.1 p.val.2 := by
    rw [show ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          (if p.val.1 = p.val.2 then (0 : ℝ) else 1) * f p.val.1 p.val.2 =
        ∑ p ∈ Finset.univ.filter (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1 ≠ p.val.2),
          f p.val.1 p.val.2 by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all]
    refine Finset.sum_bij (fun q hq ↦
        ⟨(q.2, q.1), le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2)⟩)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (not_le.mp (Finset.mem_filter.mp hq).2).ne⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg (Prod.snd ∘ Subtype.val) h)
        (congrArg (Prod.fst ∘ Subtype.val) h))
      (fun p hp ↦ ⟨(p.val.2, p.val.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_le.mpr (lt_of_le_of_ne p.property (Finset.mem_filter.mp hp).2)⟩, rfl⟩)
      (fun q _ ↦ (hsym q.1 q.2).symm)
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- **Coarse exponential `ℓ²` operator-norm tail bound for bounded Hermitian random matrices.** -/
theorem measureReal_l2_opNorm_sq_ge_le_of_bounded_hermitian {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, AEMeasurable (fun ω ↦ H ω i j) P)
    (h_indep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun ω ↦ H ω p.val.1 p.val.2) P)
    {B v : ℝ} (hbound : ∀ i j : Fin N, ∀ᵐ ω ∂P, ‖H ω i j‖ ≤ B)
    (hvar : ∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (N : ℝ) ^ 2 * v + t ≤ ‖H ω‖ ^ 2} ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * (N : ℝ) ^ 2 * B ^ 2 * v + 2 * B ^ 2 * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let w : U → ℝ := fun p ↦ if p.val.1 = p.val.2 then 1 else 2
  have hw_nn (p : U) : 0 ≤ w p := by dsimp only [w]; split_ifs <;> norm_num
  have hw_le (p : U) : w p ≤ 2 := by dsimp only [w]; split_ifs <;> norm_num
  have hsum_w : ∑ p : U, w p = (N : ℝ) ^ 2 := by
    simpa [w, sq] using (sum_symm_eq_upper_tri (N := N) (fun _ _ ↦ (1 : ℝ)) fun _ _ ↦ rfl).symm
  let X : U → Ω → ℝ := fun p ω ↦ ‖H ω p.val.1 p.val.2‖ ^ 2 - ∫ ω', ‖H ω' p.val.1 p.val.2‖ ^ 2 ∂P
  have hX_indep : iIndepFun X P := h_indep.comp
    (fun p z ↦ ‖z‖ ^ 2 - ∫ ω', ‖H ω' p.val.1 p.val.2‖ ^ 2 ∂P)
    fun _ ↦ (continuous_norm.measurable.pow_const 2).sub_const _
  have hnb (p : U) : ∀ᵐ ω ∂P, |‖H ω p.val.1 p.val.2‖| ≤ B :=
    (hbound p.val.1 p.val.2).mono fun _ h ↦ by rwa [abs_of_nonneg (norm_nonneg _)]
  have hX_mean (p : U) : ∫ ω, X p ω ∂P = 0 :=
    integral_sq_sub_mean_eq_zero (hmeas p.val.1 p.val.2).norm (hnb p)
  have hmean_tot : ∑ p : U, w p * ∫ ω', ‖H ω' p.val.1 p.val.2‖ ^ 2 ∂P ≤ (N : ℝ) ^ 2 * v :=
    (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hvar p.val.1 p.val.2)
        (hw_nn p)).trans_eq
      (by rw [← Finset.sum_mul, hsum_w])
  have hsub : {ω | (N : ℝ) ^ 2 * v + t ≤ ‖H ω‖ ^ 2} ⊆ {ω | t ≤ |∑ p : U, w p * X p ω|} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    have hfro : ‖H ω‖ ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖H ω i j‖ ^ 2 :=
      Matrix.l2_opNorm_sq_le_sum_sum_norm_sq (H ω)
    have hup : ∑ i : Fin N, ∑ j : Fin N, ‖H ω i j‖ ^ 2 = ∑ p : U, w p * ‖H ω p.val.1 p.val.2‖ ^ 2 :=
      sum_symm_eq_upper_tri (fun i j ↦ ‖H ω i j‖ ^ 2) fun i j ↦ by
        rw [← (hherm ω).apply i j, Complex.star_def, Complex.norm_conj]
    have hsum_eq : ∑ p : U, w p * ‖H ω p.val.1 p.val.2‖ ^ 2 =
        (∑ p : U, w p * X p ω) + ∑ p : U, w p * ∫ ω', ‖H ω' p.val.1 p.val.2‖ ^ 2 ∂P := by
      simp only [X, mul_sub, Finset.sum_sub_distrib]; ring
    linarith [le_abs_self (∑ p : U, w p * X p ω)]
  have hV_ub : (B ^ 2 * v) * ∑ p : U, w p ^ 2 ≤ 2 * (N : ℝ) ^ 2 * B ^ 2 * v := by
    by_cases hN0 : N = 0; · subst hN0; simp [U]
    · let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
      have hv_nn : 0 ≤ v := (integral_nonneg fun ω ↦ sq_nonneg ‖H ω i0 i0‖).trans (hvar i0 i0)
      exact (mul_le_mul_of_nonneg_left (show ∑ p : U, w p ^ 2 ≤ 2 * (N : ℝ) ^ 2 by
        rw [← hsum_w, Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ ↦ by nlinarith [hw_nn p, hw_le p]) (by positivity)).trans_eq
        (by ring)
  simpa only [show B ^ 2 * 2 * t = 2 * B ^ 2 * t by ring] using
    (measureReal_mono hsub).trans (measureReal_abs_linearForm_ge_le_aux hX_indep
      (fun p ↦ ((hmeas p.val.1 p.val.2).norm.pow_const 2).sub_const _) hX_mean
          (sq_nonneg B) zero_le_two
      (fun p ↦ abs_sq_sub_integral_le (hmeas p.val.1 p.val.2).norm (hnb p))
      (fun p ↦ integral_sq_sub_mean_sq_le (hmeas p.val.1 p.val.2).norm (hnb p)
          (hvar p.val.1 p.val.2))
      w (fun p ↦ by rw [abs_of_nonneg (hw_nn p)]; exact hw_le p) hV_ub ht)
end ProbabilityTheory
end VarianceMatrixAndCoarseOpNorm
end
