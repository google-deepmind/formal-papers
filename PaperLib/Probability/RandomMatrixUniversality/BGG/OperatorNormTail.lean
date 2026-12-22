module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalLawBootstrap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sub-Gaussian Even Moments and Coarse Operator-Norm Packing Bound

This module establishes:

1. **Sub-Gaussian even moments**: elementary moment bounds
   `∫ X^{2m} ≤ 2 (2 m e K)^m` and polynomial integrability `∫ |X|^d < ∞` from `HasSubgaussianMGF`.
2. **Coarse operator-norm bound**: an explicit `1 / 4`-net of cardinality `≤ 9^N` on the unit ball
   of `EuclideanSpace ℝ (Fin N)` via Haar volume packing, yielding
   `P(∃ k, |λ_k(symMatrixOfUpper x)| ≥ 8 √(N K)) ≤ 2 exp(-N)`.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Sub-Gaussian even moments and polynomial integrability -/

section SubgaussianMoments

/-- Even-order moment bound from `HasSubgaussianMGF`: for `1 ≤ m` and `0 < K`,
`∫ ω, X ω ^ (2 * m) ∂P ≤ 2 * (2 * m * exp 1 * K) ^ m`. -/
theorem integral_pow_two_mul_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) (hK : 0 < (K : ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    ∫ ω, X ω ^ (2 * m) ∂P ≤ 2 * (2 * (m : ℝ) * Real.exp 1 * (K : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set s : ℝ := Real.sqrt (2 * (m : ℝ) / (K : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * (m : ℝ) / (K : ℝ) := Real.sq_sqrt (by positivity)
  have hs_pow : s ^ (2 * m) = (2 * (m : ℝ) / (K : ℝ)) ^ m := by rw [pow_mul, hs_sq]
  have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpoint (ω : Ω) :
      X ω ^ (2 * m) ≤ (((2 * m).factorial : ℝ) / s ^ (2 * m)) *
        (Real.exp (s * X ω) + Real.exp ((-s) * X ω)) := by
    have h1 : (s * |X ω|) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp (s * |X ω|) :=
      Real.pow_div_factorial_le_exp (s * |X ω|) (by positivity) (2 * m)
    have h2 : Real.exp (s * |X ω|) ≤ Real.exp (s * X ω) + Real.exp ((-s) * X ω) := by
      rcases le_total 0 (X ω) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-s) * X ω)]
      · rw [abs_of_nonpos h0, show s * -X ω = (-s) * X ω by ring]
        linarith [Real.exp_pos (s * X ω)]
    have h3 : (s * |X ω|) ^ (2 * m) = s ^ (2 * m) * X ω ^ (2 * m) := by
      rw [mul_pow, Even.pow_abs (even_two_mul m)]
    have h4 : s ^ (2 * m) * X ω ^ (2 * m) ≤ ((2 * m).factorial : ℝ) *
        (Real.exp (s * X ω) + Real.exp ((-s) * X ω)) := by
      have := h1.trans h2
      rw [h3, div_le_iff₀ hfac_pos] at this
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs_pos _)]
    linarith
  have hint_pos : Integrable (fun ω ↦ Real.exp (s * X ω)) P := hX.integrable_exp_mul s
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-s) * X ω)) P := hX.integrable_exp_mul (-s)
  have hint_sum : Integrable (fun ω ↦ (((2 * m).factorial : ℝ) / s ^ (2 * m)) *
      (Real.exp (s * X ω) + Real.exp ((-s) * X ω))) P :=
    (hint_pos.add hint_neg).const_mul _
  have hmeas_X : AEMeasurable X P := hX.aemeasurable
  have hint_pow : Integrable (fun ω ↦ X ω ^ (2 * m)) P := by
    refine hint_sum.mono' (hmeas_X.pow_const (2 * m)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul m) _)]
    exact hpoint ω
  have hint_le : ∫ ω, X ω ^ (2 * m) ∂P ≤
      (((2 * m).factorial : ℝ) / s ^ (2 * m)) *
        ((∫ ω, Real.exp (s * X ω) ∂P) + (∫ ω, Real.exp ((-s) * X ω) ∂P)) := by
    rw [← integral_add hint_pos hint_neg, ← integral_const_mul]
    exact integral_mono hint_pow hint_sum hpoint
  have hmgf_pos : ∫ ω, Real.exp (s * X ω) ∂P ≤ Real.exp ((K : ℝ) * s ^ 2 / 2) := by
    simpa [mgf] using hX.mgf_le s
  have hmgf_neg : ∫ ω, Real.exp ((-s) * X ω) ∂P ≤ Real.exp ((K : ℝ) * s ^ 2 / 2) := by
    have h := hX.mgf_le (-s)
    simpa [mgf, neg_sq] using h
  have hexp_eq : Real.exp ((K : ℝ) * s ^ 2 / 2) = Real.exp 1 ^ m := by
    rw [hs_sq, show (K : ℝ) * (2 * (m : ℝ) / (K : ℝ)) / 2 = (m : ℝ) by field_simp [hK.ne'],
      ← Real.exp_natCast_mul, mul_one]
  have hfac_le : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    have hnat : (2 * m).factorial ≤ (2 * m) ^ (2 * m) := Nat.factorial_le_pow (2 * m)
    exact_mod_cast hnat
  calc ∫ ω, X ω ^ (2 * m) ∂P
      ≤ (((2 * m).factorial : ℝ) / s ^ (2 * m)) *
          (2 * Real.exp ((K : ℝ) * s ^ 2 / 2)) := by
        refine hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 2 * (((2 * m).factorial : ℝ) / (2 * (m : ℝ) / (K : ℝ)) ^ m) * Real.exp 1 ^ m := by
        rw [hs_pow, hexp_eq]; ring
    _ ≤ 2 * ((2 * (m : ℝ)) ^ (2 * m) / (2 * (m : ℝ) / (K : ℝ)) ^ m) * Real.exp 1 ^ m := by
        gcongr
    _ = 2 * (2 * (m : ℝ) * Real.exp 1 * (K : ℝ)) ^ m := by
        have hpos : (2 * (m : ℝ)) ^ m ≠ 0 := pow_ne_zero m (by positivity)
        have h1 : (2 * (m : ℝ)) ^ (2 * m) / (2 * (m : ℝ) / (K : ℝ)) ^ m =
            (2 * (m : ℝ) * (K : ℝ)) ^ m := by
          rw [div_pow, div_div_eq_mul_div, show 2 * m = m + m by omega, pow_add,
            mul_assoc, mul_div_cancel_left₀ _ hpos, mul_pow]
          ring
        rw [h1, mul_assoc, ← mul_pow]
        congr 2; ring

/-- Every sub-Gaussian random variable has finite `d`-th absolute moment for all `d : ℕ`. -/
theorem integrable_abs_pow_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) (d : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ d) P := by
  have hint_pos : Integrable (fun ω ↦ Real.exp (1 * X ω)) P := hX.integrable_exp_mul 1
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-1) * X ω)) P := hX.integrable_exp_mul (-1)
  have hint_dom : Integrable (fun ω ↦ (d.factorial : ℝ) *
      (Real.exp (1 * X ω) + Real.exp ((-1) * X ω))) P :=
    (hint_pos.add hint_neg).const_mul _
  refine hint_dom.mono'
    ((continuous_abs.measurable.comp_aemeasurable hX.aemeasurable).pow_const d).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  have h1 : |X ω| ^ d / (d.factorial : ℝ) ≤ Real.exp |X ω| :=
    Real.pow_div_factorial_le_exp |X ω| (abs_nonneg _) d
  have h2 : Real.exp |X ω| ≤ Real.exp (1 * X ω) + Real.exp ((-1) * X ω) := by
    rcases le_total 0 (X ω) with h0 | h0
    · rw [abs_of_nonneg h0, one_mul]; linarith [Real.exp_pos ((-1) * X ω)]
    · rw [abs_of_nonpos h0, neg_one_mul]; linarith [Real.exp_pos (1 * X ω)]
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h3 := (div_le_iff₀ hfac).mp (h1.trans h2)
  linarith

end SubgaussianMoments

/-! ### 2. `1 / 4`-net packing and coarse sub-Gaussian operator-norm bound -/

section OperatorNormBound

/-- Explicit `1 / 4`-net on the closed unit ball of `EuclideanSpace ℝ (Fin N)` of size `≤ 9 ^ N`,
constructed by volume packing of disjoint `1 / 8`-balls inside `Metric.ball 0 (9 / 8)`. -/
theorem exists_quarter_net_closedBall {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin N)),
      S.card ≤ 9 ^ N ∧
      (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ 1 → ∃ s ∈ S, ‖v - s‖ ≤ 1 / 4 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), ?_⟩
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin N) ↦ w ⟨0, hN⟩) h
    simp at h0
  let IsSep (S : Finset (EuclideanSpace ℝ (Fin N))) : Prop :=
    (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (1 / 4 : ℝ) < ‖a - b‖
  have hcard_le (S : Finset (EuclideanSpace ℝ (Fin N))) (hS : IsSep S) : S.card ≤ 9 ^ N := by
    have hsub : (⋃ s ∈ S, Metric.ball s (1 / 8 : ℝ)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N))
        (9 / 8 : ℝ) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hxs
      have h1 : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - s) s
      linarith [hS.1 s hs]
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin N)))
        (fun s ↦ Metric.ball s (1 / 8 : ℝ)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rw [Metric.mem_ball, dist_eq_norm] at hxa hxb
      have h1 : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
        have hrew : a - b = (x - b) - (x - a) := by abel
        rw [hrew]; linarith [norm_sub_le (x - b) (x - a)]
      linarith [hS.2 a ha b hb hab]
    have hmeas_sum : (volume (⋃ s ∈ S, Metric.ball s (1 / 8 : ℝ))) =
        ∑ s ∈ S, volume (Metric.ball s (1 / 8 : ℝ)) :=
      measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet
    have hvol_le : ∑ s ∈ S, volume (Metric.ball s (1 / 8 : ℝ)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (9 / 8 : ℝ)) := by
      rw [← hmeas_sum]; exact measure_mono hsub
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
      simp [finrank_euclideanSpace]
    have hball_eq (s : EuclideanSpace ℝ (Fin N)) :
        volume (Metric.ball s (1 / 8 : ℝ)) =
          ENNReal.ofReal ((1 / 8 : ℝ) ^ N) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      rw [Measure.addHaar_ball volume s (by norm_num), hrank]
    have hbig_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (9 / 8 : ℝ)) =
        ENNReal.ofReal ((9 / 8 : ℝ) ^ N) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      rw [Measure.addHaar_ball volume 0 (by norm_num), hrank]
    have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (μ := volume)).ne
    simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    rw [hbig_eq] at hvol_le
    have hcancel := (ENNReal.mul_le_mul_iff_left hpos htop).mp hvol_le
    have hreal : (S.card : ℝ) * (1 / 8 : ℝ) ^ N ≤ (9 / 8 : ℝ) ^ N := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hpow : (S.card : ℝ) ≤ (9 : ℝ) ^ N := by
      have hpos8 : (0 : ℝ) < (1 / 8 : ℝ) ^ N := by positivity
      have h9 : (9 / 8 : ℝ) ^ N = (9 : ℝ) ^ N * (1 / 8 : ℝ) ^ N := by
        rw [← mul_pow]; congr 1; ring
      rw [h9] at hreal
      exact le_of_mul_le_mul_right hreal hpos8
    exact_mod_cast hpow
  classical
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset (EuclideanSpace ℝ (Fin N)), S.card = k ∧ IsSep S
  have hP0 : P 0 := ⟨∅, rfl, by simp [IsSep]⟩
  let k_max : ℕ := Nat.findGreatest P (9 ^ N)
  have hk_le : k_max ≤ 9 ^ N := Nat.findGreatest_le (9 ^ N)
  have hPk : P k_max := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  obtain ⟨S, hScard, hSsep⟩ := hPk
  refine ⟨S, hScard.symm ▸ hk_le, hSsep.1, fun v hv ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  have hv_not : v ∉ S := fun hvS ↦ by
    have := hfar v hvS
    simp at this
    linarith
  let S' : Finset (EuclideanSpace ℝ (Fin N)) := insert v S
  have hS'_sep : IsSep S' := by
    refine ⟨fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact hv
      · exact hSsep.1 s hsS
    · rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact absurd rfl hab
      · exact hfar b hbS
      · rw [norm_sub_rev]; exact hfar a haS
      · exact hSsep.2 a haS b hbS hab
  have hS'_card : S'.card = k_max + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, hScard]
  have hle9 : k_max + 1 ≤ 9 ^ N := hS'_card ▸ hcard_le S' hS'_sep
  have hP' : P (k_max + 1) := ⟨S', hS'_card, hS'_sep⟩
  have hgt : k_max + 1 ≤ k_max := Nat.le_findGreatest hle9 hP'
  omega

/-- Real quadratic form `yᵀ (Re A) y = ∑ i j, y i * (A i j).re * y j`. -/
def realSymQuad {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, y i * (A i j).re * y j

/-- Definitional expansion of `ProbabilityTheory.realSymQuad`. -/
theorem realSymQuad_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (y : EuclideanSpace ℝ (Fin N)) :
    realSymQuad A y = ∑ i : Fin N, ∑ j : Fin N, y i * (A i j).re * y j := rfl

/-- `realSymQuad A 0 = 0`. -/
@[simp] theorem realSymQuad_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    realSymQuad A 0 = 0 := by
  simp [realSymQuad_def]

private lemma norm_mulVec_ofReal_le_max_eigenvalue {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (M : ℝ) (hM : ∀ j : Fin N, |hA.eigenvalues j| ≤ M)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ‖(A *ᵥ fun k ↦ (y k : ℂ)) i‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun k : Fin N ↦ (y k : ℂ))
  let b := hA.eigenvectorBasis
  have hv_norm : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
    simp [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Complex.norm_real]
  have hAv_eq : WithLp.toLp 2 (A *ᵥ fun k ↦ (y k : ℂ)) =
      ∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr v j) • b j := by
    have hv_sum : v = ∑ j : Fin N, b.repr v j • b j := (b.sum_repr v).symm
    have hmul_b (j : Fin N) :
        A *ᵥ ⇑(b j) = ((hA.eigenvalues j : ℂ)) • ⇑(b j) := by
      ext k
      simpa [b, Pi.smul_apply, Complex.real_smul] using
        congr_fun (hA.mulVec_eigenvectorBasis j) k
    ext i
    have hmul : (A *ᵥ ⇑v) i =
        (∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr v j) • ⇑(b j)) i := by
      have hlin : A *ᵥ ⇑v = ∑ j : Fin N, b.repr v j • (A *ᵥ ⇑(b j)) := by
        conv_lhs => rw [hv_sum]
        have hcoe : ⇑(∑ j : Fin N, b.repr v j • b j) =
            ∑ j : Fin N, b.repr v j • ⇑(b j) := by
          ext k; simp
        rw [hcoe, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Matrix.mulVec_smul A (b.repr v j) ⇑(b j)
      rw [hlin]
      simp_rw [hmul_b, smul_smul, mul_comm]
    simpa [v] using hmul
  have hAv_norm : ∑ i : Fin N, ‖(A *ᵥ fun k ↦ (y k : ℂ)) i‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ fun k ↦ (y k : ℂ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  let w : EuclideanSpace ℂ (Fin N) :=
    ∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr v j) • b j
  have hw_norm : ‖w‖ ^ 2 = ∑ j : Fin N, ‖(hA.eigenvalues j : ℂ) * b.repr v j‖ ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : b.repr w j = (hA.eigenvalues j : ℂ) * b.repr v j := by
      simp [w, map_sum, map_smul, b.repr_self, Pi.single_apply]
    rw [hcoeff]
  rw [hAv_norm, hAv_eq, hw_norm]
  have hrepr_sq : ∑ j : Fin N, ‖b.repr v j‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map v]
  calc ∑ j : Fin N, ‖(hA.eigenvalues j : ℂ) * b.repr v j‖ ^ 2
      = ∑ j : Fin N, |hA.eigenvalues j| ^ 2 * ‖b.repr v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    _ ≤ ∑ j : Fin N, M ^ 2 * ‖b.repr v j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (abs_nonneg _) (hM j) 2
    _ = M ^ 2 * ∑ j : Fin N, ‖b.repr v j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M ^ 2 * ‖y‖ ^ 2 := by rw [hrepr_sq, hv_norm]

/-- Deterministic `1 / 4`-net control of the spectral radius of a real symmetric matrix. -/
theorem abs_eigenvalue_le_two_mul_net {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hR : ∀ a b, (A a b).im = 0)
    {S : Finset (EuclideanSpace ℝ (Fin N))} (hS_ball : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hS_net : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ 1 → ∃ s ∈ S, ‖v - s‖ ≤ 1 / 4)
    {t : ℝ} (hS_le : ∀ s ∈ S, |realSymQuad A s| ≤ t) :
    ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 2 * t := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne fun j ↦ |hA.eigenvalues j|
  have hM_ge (j : Fin N) : |hA.eigenvalues j| ≤ M :=
    Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ j)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_ge ⟨0, hN⟩)
  obtain ⟨j0, _, hj0_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |hA.eigenvalues j|)
  have hA_sym (a b : Fin N) : (A a b).re = (A b a).re := by
    have h1 := congr_fun (congr_fun hA a) b
    simpa [Matrix.conjTranspose_apply] using congr_arg Complex.re h1.symm
  have hquad_lip (u s : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
      |realSymQuad A u - realSymQuad A s| ≤ 2 * M * ‖u - s‖ := by
    have hdiff : realSymQuad A u - realSymQuad A s =
        ∑ i : Fin N, (u i - s i) * ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re := by
      simp only [realSymQuad_def, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
      have hcross : ∑ i : Fin N, ∑ j : Fin N, u i * (A i j).re * s j =
          ∑ i : Fin N, ∑ j : Fin N, s i * (A i j).re * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hA_sym j i]; ring
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (u i - s i) * ((A i j).re * (u j + s j)) =
          (∑ i : Fin N, ∑ j : Fin N, u i * (A i j).re * u j) -
          (∑ i : Fin N, ∑ j : Fin N, s i * (A i j).re * s j) +
          ((∑ i : Fin N, ∑ j : Fin N, u i * (A i j).re * s j) -
            (∑ i : Fin N, ∑ j : Fin N, s i * (A i j).re * u j)) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcross, sub_self, add_zero] at h1
      rw [← h1]
    rw [hdiff]
    have hcs : |∑ i : Fin N, (u i - s i) * ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re| ≤
        Real.sqrt (∑ i : Fin N, (u i - s i) ^ 2) *
          Real.sqrt (∑ i : Fin N, ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re ^ 2) := by
      calc |∑ i : Fin N, (u i - s i) * ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re|
          ≤ ∑ i : Fin N, |(u i - s i) * ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |u i - s i| * |((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re| := by
            simp_rw [abs_mul]
        _ ≤ Real.sqrt (∑ i : Fin N, |u i - s i| ^ 2) *
              Real.sqrt (∑ i : Fin N, |((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = Real.sqrt (∑ i : Fin N, (u i - s i) ^ 2) *
              Real.sqrt (∑ i : Fin N, ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re ^ 2) := by
            simp_rw [sq_abs]
    have hsq1 : Real.sqrt (∑ i : Fin N, (u i - s i) ^ 2) = ‖u - s‖ := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsq2 : Real.sqrt (∑ i : Fin N, ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re ^ 2) ≤
        M * ‖u + s‖ := by
      have hre_le : ∑ i : Fin N, ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re ^ 2 ≤
          ∑ i : Fin N, ‖(A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hop := norm_mulVec_ofReal_le_max_eigenvalue hA M hM_ge (u + s)
      have h2 := hre_le.trans hop
      calc Real.sqrt (∑ i : Fin N, ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re ^ 2)
          ≤ Real.sqrt (M ^ 2 * ‖u + s‖ ^ 2) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt ((M * ‖u + s‖) ^ 2) := by rw [mul_pow]
        _ = M * ‖u + s‖ := Real.sqrt_sq (mul_nonneg hM_nn (norm_nonneg _))
    have hus : ‖u + s‖ ≤ 2 := (norm_add_le u s).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsq2 (norm_nonneg (u - s))
    calc |∑ i : Fin N, (u i - s i) * ((A *ᵥ fun k ↦ ((u k + s k : ℝ) : ℂ)) i).re|
        ≤ ‖u - s‖ * (M * ‖u + s‖) := hcs.trans (by rw [hsq1]; exact hmul)
      _ ≤ ‖u - s‖ * (M * 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hus hM_nn) (norm_nonneg _)
      _ = 2 * M * ‖u - s‖ := by ring
  have hball_bound (y : EuclideanSpace ℝ (Fin N)) (hy : ‖y‖ ≤ 1) :
      |realSymQuad A y| ≤ t + M / 2 := by
    obtain ⟨s, hsS, hdist⟩ := hS_net y hy
    have h1 := hquad_lip y s hy (hS_ball s hsS)
    have h2 : |realSymQuad A y| - |realSymQuad A s| ≤ |realSymQuad A y - realSymQuad A s| :=
      abs_sub_abs_le_abs_sub _ _
    have h3 : 2 * M * ‖y - s‖ ≤ M / 2 := by
      calc 2 * M * ‖y - s‖ ≤ 2 * M * (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hdist (by linarith)
        _ = M / 2 := by ring
    linarith [hS_le s hsS]
  have hscale_bound (y : EuclideanSpace ℝ (Fin N)) :
      |realSymQuad A y| ≤ ‖y‖ ^ 2 * (t + M / 2) := by
    by_cases hy0 : ‖y‖ = 0
    · have hyz : y = 0 := norm_eq_zero.mp hy0
      subst hyz; simp [realSymQuad_def]
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      let y' : EuclideanSpace ℝ (Fin N) := (‖y‖⁻¹) • y
      have hy'_norm : ‖y'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hypos.le),
          inv_mul_cancel₀ hypos.ne']
      have hhom : realSymQuad A y = ‖y‖ ^ 2 * realSymQuad A y' := by
        simp only [realSymQuad_def, y', PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hypos.ne']
      rw [hhom, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
      exact mul_le_mul_of_nonneg_left (hball_bound y' hy'_norm) (sq_nonneg _)
  let v0 : EuclideanSpace ℂ (Fin N) := hA.eigenvectorBasis j0
  let u0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (v0 i).re)
  let w0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (v0 i).im)
  have huw_norm : ‖u0‖ ^ 2 + ‖w0‖ ^ 2 = 1 := by
    have hv0_norm : ‖v0‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.orthonormal.1 j0, one_pow]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    rw [EuclideanSpace.norm_sq_eq] at hv0_norm
    rw [← hv0_norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hns : (v0 i).re ^ 2 + (v0 i).im ^ 2 = ‖v0 i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simpa [u0, w0, Real.norm_eq_abs, sq_abs] using hns
  have hlam_eq : hA.eigenvalues j0 = realSymQuad A u0 + realSymQuad A w0 := by
    have hmul_v0 (i : Fin N) : (A *ᵥ ⇑v0) i = (hA.eigenvalues j0 : ℂ) * v0 i := by
      simpa [v0, Pi.smul_apply, Complex.real_smul] using
        congr_fun (hA.mulVec_eigenvectorBasis j0) i
    have hinner : (∑ i : Fin N, star (v0 i) * (A *ᵥ ⇑v0) i).re = hA.eigenvalues j0 := by
      simp_rw [hmul_v0]
      have h1 : ∑ i : Fin N, star (v0 i) * ((hA.eigenvalues j0 : ℂ) * v0 i) =
          (hA.eigenvalues j0 : ℂ) * ∑ i : Fin N, ((‖v0 i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show star (v0 i) * ((hA.eigenvalues j0 : ℂ) * v0 i) =
          (hA.eigenvalues j0 : ℂ) * (star (v0 i) * v0 i) by ring]
        congr 1
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hv0_sq : ∑ i : Fin N, ‖v0 i‖ ^ 2 = 1 := by
        have := hA.eigenvectorBasis.orthonormal.1 j0
        rw [← EuclideanSpace.norm_sq_eq, this, one_pow]
      rw [h1, ← Complex.ofReal_sum, hv0_sq, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    rw [← hinner]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, realSymQuad_def, u0, w0]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hR i j]; ring
  have hM_le : M ≤ t + M / 2 := by
    calc M = |hA.eigenvalues j0| := hj0_eq
      _ = |realSymQuad A u0 + realSymQuad A w0| := by rw [hlam_eq]
      _ ≤ |realSymQuad A u0| + |realSymQuad A w0| := abs_add_le _ _
      _ ≤ ‖u0‖ ^ 2 * (t + M / 2) + ‖w0‖ ^ 2 * (t + M / 2) :=
          add_le_add (hscale_bound u0) (hscale_bound w0)
      _ = (‖u0‖ ^ 2 + ‖w0‖ ^ 2) * (t + M / 2) := by ring
      _ = t + M / 2 := by rw [huw_norm, one_mul]
  intro k
  let j : Fin N := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k
  have hkj : hA.eigenvalues₀ k = hA.eigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, j]
  rw [hkj]
  linarith [hM_ge j]

/-- **Coarse sub-Gaussian operator-norm bound**: for independent `K`-sub-Gaussian upper-triangular
entries, `P(∃ k, |λ_k(symMatrixOfUpper x)| ≥ 8 √(N K)) ≤ 2 exp(-N)`. -/
theorem measureReal_exists_abs_eigenvalue_ge_le {N : ℕ} (hN : 1 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hν : ∀ e, HasSubgaussianMGF id K (ν e)) :
    (Measure.pi ν).real
        {x | ∃ k : Fin (Fintype.card (Fin N)),
          8 * Real.sqrt ((N : ℝ) * (K : ℝ)) ≤
            |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|} ≤
      2 * Real.exp (-(N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨S, hScard, hS_ball, hS_net⟩ := exists_quarter_net_closedBall hN
  set t : ℝ := 4 * Real.sqrt ((N : ℝ) * (K : ℝ))
  have ht_nn : 0 ≤ t := by positivity
  let E_s (s : EuclideanSpace ℝ (Fin N)) :
      Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    {x | t ≤ |realSymQuad (symMatrixOfUpper x) s|}
  have hsub : {x | ∃ k : Fin (Fintype.card (Fin N)),
        8 * Real.sqrt ((N : ℝ) * (K : ℝ)) ≤
          |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|} ⊆ ⋃ s ∈ S, E_s s := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rcases hx with ⟨k, hk⟩
    by_contra hnot
    simp only [Set.mem_iUnion, E_s, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, _⟩ := hS_net 0 (by simp)
      exact ⟨s, hs⟩
    let t' : ℝ := S.sup' hS_ne fun s ↦ |realSymQuad (symMatrixOfUpper x) s|
    obtain ⟨s0, hs0, hs0_eq⟩ := Finset.exists_mem_eq_sup' hS_ne
      (fun s ↦ |realSymQuad (symMatrixOfUpper x) s|)
    have ht'_lt : t' < t := by
      dsimp only [t']; rw [hs0_eq]; exact hnot s0 hs0
    have hR : ∀ a b, (symMatrixOfUpper x a b).im = 0 := fun a b ↦ by
      simp [symMatrixOfUpper_apply_eq_upperIdx]
    have hbound := abs_eigenvalue_le_two_mul_net hN (isHermitian_symMatrixOfUpper x) hR
      hS_ball hS_net (t := t')
      (fun s hs ↦ Finset.le_sup' (fun s ↦ |realSymQuad (symMatrixOfUpper x) s|) hs) k
    have h8 : 8 * Real.sqrt ((N : ℝ) * (K : ℝ)) = 2 * t := by dsimp only [t]; ring
    linarith
  have hindep : iIndepFun (fun (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2})
      (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) ↦ x e) (Measure.pi ν) :=
    iIndepFun_pi fun e ↦ measurable_id.aemeasurable
  have hsingle (s : EuclideanSpace ℝ (Fin N)) (hs : s ∈ S) :
      (Measure.pi ν).real (E_s s) ≤ 2 * Real.exp (-(4 * (N : ℝ))) := by
    let c : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ := fun e ↦
      if e.val.1 = e.val.2 then s e.val.1 ^ 2 else 2 * s e.val.1 * s e.val.2
    have hquad_eq (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
        realSymQuad (symMatrixOfUpper x) s = ∑ e, c e * x e := by
      rw [realSymQuad_def]
      have hsym_re (i j : Fin N) : (symMatrixOfUpper x i j).re = x (upperIdx i j) := by
        simp [symMatrixOfUpper_apply_eq_upperIdx]
      simp_rw [hsym_re]
      have hsplit : ∑ i : Fin N, ∑ j : Fin N, s i * x (upperIdx i j) * s j =
          (∑ i : Fin N, s i ^ 2 * x (upperIdx i i)) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if j < i then s i * x (upperIdx i j) * s j else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag_i : s i ^ 2 * x (upperIdx i i) =
            ∑ j : Fin N, if i = j then s i * x (upperIdx i j) * s j else 0 := by
          simp [sq]; ring
        rw [hdiag_i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, ne_of_lt hij, not_lt.mpr hij.le]
        · simp
        · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]
      have hgt_eq : (∑ i : Fin N, ∑ j : Fin N, if j < i then s i * x (upperIdx i j) * s j else 0) =
          (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [upperIdx_comm j i]; ring
        · rfl
      rw [hsplit, hgt_eq]
      have hcomb : (∑ i : Fin N, s i ^ 2 * x (upperIdx i i)) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) =
          ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
            (if p.1 = p.2 then s p.1 ^ 2 else 2 * s p.1 * s p.2) * x (upperIdx p.1 p.2)
          else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag_i : s i ^ 2 * x (upperIdx i i) =
            ∑ j : Fin N, if i = j then s i ^ 2 * x (upperIdx i j) else 0 := by simp
        rw [hdiag_i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hij.le, ne_of_lt hij]; ring
        · simp
        · simp [not_le.mpr hji, ne_of_gt hji, not_lt.mpr hji.le]
      rw [hcomb, ← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ e.val)
        (fun p : Fin N × Fin N ↦
          if hp : p.1 ≤ p.2 then ⟨p, hp⟩ else ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro e _; simp [e.property]
      · intro _ _; exact Finset.mem_univ _
      · intro e _; simp [e.property]
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro e _
        have hup : upperIdx e.val.1 e.val.2 = e := by
          ext <;> simp [upperIdx_def, e.property]
        simp [c, hup]
    have hcsq_le : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, c e ^ 2 ≤ 2 := by
      have hsub_sum : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, c e ^ 2 ≤
          2 * (∑ i : Fin N, s i ^ 2) ^ 2 := by
        have hprod_sq : (∑ i : Fin N, s i ^ 2) ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, s i ^ 2 * s j ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        have hlhs : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, c e ^ 2 =
            ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
              (if p.1 = p.2 then s p.1 ^ 4 else 4 * s p.1 ^ 2 * s p.2 ^ 2)
            else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij' (fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ e.val)
            (fun p : Fin N × Fin N ↦
              if hp : p.1 ≤ p.2 then ⟨p, hp⟩ else ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro e _; simp [e.property]
          · intro _ _; exact Finset.mem_univ _
          · intro e _; simp [e.property]
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp [hp]
          · intro e _
            dsimp only [c]; split_ifs <;> ring
        have hgt_sq : (∑ i : Fin N, ∑ j : Fin N, if j < i then 2 * s i ^ 2 * s j ^ 2 else 0) =
            (∑ i : Fin N, ∑ j : Fin N, if i < j then 2 * s i ^ 2 * s j ^ 2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        have hrhs : 2 * (∑ i : Fin N, s i ^ 2) ^ 2 =
            ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
              (if p.1 = p.2 then 2 * s p.1 ^ 4 else 4 * s p.1 ^ 2 * s p.2 ^ 2)
            else 0 := by
          rw [hprod_sq, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          have h3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (s i ^ 2 * s j ^ 2)) =
              (∑ i : Fin N, ∑ j : Fin N, if i = j then 2 * s i ^ 4 else 0) +
              (∑ i : Fin N, ∑ j : Fin N, if i < j then 2 * s i ^ 2 * s j ^ 2 else 0) +
              (∑ i : Fin N, ∑ j : Fin N, if j < i then 2 * s i ^ 2 * s j ^ 2 else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rcases lt_trichotomy i j with hij | rfl | hji
            · simp [hij, ne_of_lt hij, not_lt.mpr hij.le]; ring
            · simp; ring
            · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]; ring
          rw [h3, hgt_sq, Fintype.sum_prod_type]
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij, hij.le, ne_of_lt hij]; ring
          · simp
          · simp [not_le.mpr hji, ne_of_gt hji, not_lt.mpr hji.le]
        rw [hlhs, hrhs]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs
        · nlinarith [sq_nonneg (s p.1 ^ 2)]
        · exact le_rfl
        · exact le_rfl
      have hs_sq : ∑ i : Fin N, s i ^ 2 ≤ 1 := by
        have h1 : ‖s‖ ^ 2 ≤ 1 := by nlinarith [hS_ball s hs, norm_nonneg s]
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1
      have hs_sq_nn : 0 ≤ ∑ i : Fin N, s i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hsubg : HasSubgaussianMGF (fun x ↦ ∑ e, c e * x e) (2 * K) (Measure.pi ν) := by
      let d : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ≥0 := fun e ↦ ⟨c e ^ 2, sq_nonneg _⟩
      have hterm (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
          HasSubgaussianMGF (fun x ↦ c e * x e) (d e * K) (Measure.pi ν) :=
        (hasSubgaussianMGF_eval_pi ν e (hν e)).const_mul (c e)
      have hindep_c : iIndepFun (fun e x ↦ c e * x e) (Measure.pi ν) :=
        hindep.comp (fun e r ↦ c e * r) (fun e ↦ measurable_const.mul measurable_id)
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_c
        (s := Finset.univ) (fun e _ ↦ hterm e)
      refine ⟨hsum.integrable_exp_mul, fun u ↦ (hsum.mgf_le u).trans (Real.exp_le_exp.mpr ?_)⟩
      have hle : ((∑ e, d e * K : ℝ≥0) : ℝ) ≤ ((2 * K : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_ofNat]
        have hrew : ∑ e, ((d e * K : ℝ≥0) : ℝ) = (∑ e, c e ^ 2) * (K : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [NNReal.coe_mul]; rfl
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hcsq_le K.coe_nonneg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg u)) zero_le_two
    have htail_pos := hsubg.measure_ge_le ht_nn
    have htail_neg := hsubg.neg.measure_ge_le ht_nn
    have hE_eq : E_s s = {x | t ≤ ∑ e, c e * x e} ∪ {x | t ≤ -(∑ e, c e * x e)} := by
      ext x; simp only [E_s, hquad_eq, Set.mem_ofPred_eq, Set.mem_union, le_abs]
    rw [hE_eq]
    have h1 := measureReal_union_le (μ := Measure.pi ν)
      {x | t ≤ ∑ e, c e * x e} {x | t ≤ -(∑ e, c e * x e)}
    have hexp_eq : -t ^ 2 / (2 * ((2 * K : ℝ≥0) : ℝ)) = -(4 * (N : ℝ)) := by
      have ht_sq : t ^ 2 = 16 * ((N : ℝ) * (K : ℝ)) := by
        dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [neg_div, ht_sq]; push_cast; field_simp [hK.ne']; ring
    rw [hexp_eq] at htail_pos htail_neg
    have hp2 : (Measure.pi ν).real {x | t ≤ -(∑ e, c e * x e)} ≤ Real.exp (-(4 * (N : ℝ))) :=
      htail_neg
    linarith
  have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
    have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg zero_le_one 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hcube : (9 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
    calc (9 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := hcube
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have hpow9 : (9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ))) ≤ Real.exp (-(N : ℝ)) := by
    calc (9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ)))
        ≤ (Real.exp 3) ^ N * Real.exp (-(4 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h9_le N) (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) * 3) * Real.exp (-(4 * (N : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (-(N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  calc (Measure.pi ν).real {x | ∃ k : Fin (Fintype.card (Fin N)),
          8 * Real.sqrt ((N : ℝ) * (K : ℝ)) ≤
            |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|}
      ≤ (Measure.pi ν).real (⋃ s ∈ S, E_s s) :=
        measureReal_mono (μ := Measure.pi ν) hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ S, (Measure.pi ν).real (E_s s) := measureReal_biUnion_finset_le S E_s
    _ ≤ ∑ _s ∈ S, (2 * Real.exp (-(4 * (N : ℝ)))) := Finset.sum_le_sum fun s hs ↦ hsingle s hs
    _ = (S.card : ℝ) * (2 * Real.exp (-(4 * (N : ℝ)))) := by simp
    _ ≤ (9 : ℝ) ^ N * (2 * Real.exp (-(4 * (N : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hScard
    _ = 2 * ((9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ)))) := by ring
    _ ≤ 2 * Real.exp (-(N : ℝ)) := mul_le_mul_of_nonneg_left hpow9 zero_le_two

end OperatorNormBound

end

end ProbabilityTheory
