module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Adaptive Martingale Strong Laws on Hilbert and Compact Parameter Spaces

This module develops pathwise-bounded adaptive regression martingale strong laws on finite measure
spaces:

1. **Pathwise bounded conditional second moments**
   (`ProbabilityTheory.ae_bddAbove_range_condExp_sq_iff`,
   `ProbabilityTheory.ae_iSup_ofReal_condExp_sq_lt_top_iff`): equivalences between almost-sure
   existence of a pathwise bound `∀ k, P[(e (k + 1)) ^ 2 | ℱ k] ω ≤ C`, `BddAbove` of the range of
   conditional second moments, and finiteness of the `ℝ≥0∞`-valued supremum.
2. **Predictable-multiplier Hilbert-space martingale strong law**
   (`ProbabilityTheory.ae_tendsto_inv_smul_sum_range_smul_zero`,
   `ProbabilityTheory.ae_tendsto_inv_smul_sum_Icc_smul_zero`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_mul_zero`): if `(e_i)` is a scalar $L^2$
   martingale difference sequence with almost surely bounded conditional second moments and `(Z_i)`
   is a predictable Hilbert-space process with almost surely bounded paths, then
   `n⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • Z i ω → 0` almost everywhere.
3. **Cesàro first absolute moment bound without fourth-moment assumptions**
   (`ProbabilityTheory.ae_exists_eventually_inv_mul_sum_range_abs_le`,
   `ProbabilityTheory.ae_exists_eventually_inv_mul_sum_Icc_abs_le`,
   `ProbabilityTheory.ae_isBoundedUnder_inv_mul_sum_Icc_abs`,
   `ProbabilityTheory.ae_limsup_inv_mul_sum_Icc_abs_lt_top`): under square-integrability and
   almost surely bounded conditional second moments alone (without assuming `e_i ∈ L^4`), the
   Cesàro averages `n⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω|` remain eventually bounded almost
   everywhere.
4. **Uniform martingale strong law over compact parameter spaces**
   (`ProbabilityTheory.ae_uniform_tendsto_inv_mul_sum_Icc_zero`,
   `ProbabilityTheory.ae_tendsto_sSup_inv_mul_sum_Icc_zero`): for compact topological spaces `X`
   and `Θ`, a continuous kernel `h : X → Θ → ℝ`, and a predictable `X`-valued process `(X_i)`,
   the averages `n⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_i ω) θ * e_i ω` converge to `0` uniformly in
   `θ ∈ Θ` almost everywhere.
5. **Non-vacuity and sharpness witnesses** on `ℝ` equipped with
   `TauCeti.Probability.rademacherMeasure`.

## Main declarations

* `ProbabilityTheory.ae_bddAbove_range_condExp_sq_iff`,
  `ProbabilityTheory.ae_iSup_ofReal_condExp_sq_lt_top_iff`: characterizations of almost surely
  bounded conditional second moments.
* `ProbabilityTheory.ae_tendsto_inv_smul_sum_range_smul_zero`,
  `ProbabilityTheory.ae_tendsto_inv_smul_sum_Icc_smul_zero`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_mul_zero`: predictable-multiplier martingale strong
  laws in complete real inner product spaces and `ℝ`.
* `ProbabilityTheory.ae_exists_eventually_inv_mul_sum_range_abs_le`,
  `ProbabilityTheory.ae_exists_eventually_inv_mul_sum_Icc_abs_le`,
  `ProbabilityTheory.ae_isBoundedUnder_inv_mul_sum_Icc_abs`,
  `ProbabilityTheory.ae_limsup_inv_mul_sum_Icc_abs_lt_top`: almost-sure Cesàro first absolute
  moment bounds.
* `ProbabilityTheory.ae_uniform_tendsto_inv_mul_sum_Icc_zero`,
  `ProbabilityTheory.ae_tendsto_sSup_inv_mul_sum_Icc_zero`: uniform adaptive martingale strong
  laws over compact parameter spaces.
* `ProbabilityTheory.exists_adaptiveStrongLaw_witness`,
  `ProbabilityTheory.exists_unbounded_condExp_sq_cesaro_diverge_witness`: `[Nontrivial]`
  non-vacuity and hypothesis-sharpness witnesses.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

section Helpers

private lemma sum_Icc_one_eq_sum_range_succ_add {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma tendsto_inv_smul_zero_of_tendsto_inv_succ_smul_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E}
    (h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u n) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hprod : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) • (((n : ℝ) + 1)⁻¹ • u n))
      atTop (𝓝 ((1 : ℝ) • (0 : E))) := hratio.smul h
  rw [smul_zero] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [smul_smul]
  congr 1
  field_simp [hn0, hn1]

private lemma summable_one_div_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ ?_
  push_cast
  rfl

private lemma condExp_sub_condExp_sq_le_finite {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    P[fun ω ↦ (Y ω - P[Y | m] ω) ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ Y ω ^ 2 | m] := by
  let mY : Ω → ℝ := P[Y | m]
  have hmY2 : MemLp mY 2 P := hY.condExp one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hmY_sq : Integrable (fun ω ↦ mY ω ^ 2) P := hmY2.integrable_sq
  have hprod : Integrable (fun ω ↦ mY ω * Y ω) P := hmY2.integrable_mul hY
  have hpull : P[fun ω ↦ mY ω * Y ω | m] =ᵐ[P] fun ω ↦ mY ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      (hY.integrable one_le_two)).trans (.of_forall fun ω ↦ by simp [mY, sq])
  have hself : P[fun ω ↦ mY ω ^ 2 | m] = fun ω ↦ mY ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hmY_sq
  have hsub_eq : (fun ω ↦ (Y ω - mY ω) ^ 2) =
      ((fun ω ↦ Y ω ^ 2) - (2 : ℝ) • fun ω ↦ mY ω * Y ω) + fun ω ↦ mY ω ^ 2 := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsub_eq]
  filter_upwards [condExp_add (hY2.sub (hprod.smul (2 : ℝ))) hmY_sq m,
    condExp_sub hY2 (hprod.smul (2 : ℝ)) m,
    condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ mY ω * Y ω) m, hpull] with ω ha hs hsm hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm hp
  rw [ha, hs, hsm, hp, hself]
  nlinarith [sq_nonneg (mY ω)]

private lemma exists_finset_uniform_cover_compact {X Θ : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Θ] [CompactSpace Θ]
    {h : X → Θ → ℝ} (hh : Continuous (Function.uncurry h)) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Θ, ∀ θ : Θ, ∃ θ₀ ∈ F, ∀ x : X, |h x θ - h x θ₀| < η := by
  have hloc : ∀ θ₀ : Θ, ∃ W : Set Θ, IsOpen W ∧ θ₀ ∈ W ∧
      ∀ θ ∈ W, ∀ x : X, |h x θ - h x θ₀| < η := by
    intro θ₀
    have hx_nbhd : ∀ x : X, ∃ U : Set X, ∃ V : Set Θ,
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ θ₀ ∈ V ∧
          ∀ x' ∈ U, ∀ θ' ∈ V, |h x' θ' - h x θ₀| < η / 2 := by
      intro x
      have hopen : IsOpen ((Function.uncurry h) ⁻¹' Metric.ball (h x θ₀) (η / 2)) :=
        Metric.isOpen_ball.preimage hh
      have hmem : (x, θ₀) ∈ (Function.uncurry h) ⁻¹' Metric.ball (h x θ₀) (η / 2) := by
        simp [Metric.mem_ball, half_pos hη]
      obtain ⟨U, V, hU, hV, hxU, hθV, hsub⟩ := isOpen_prod_iff.mp hopen x θ₀ hmem
      exact ⟨U, V, hU, hV, hxU, hθV, fun x' hx' θ' hθ' ↦ by
        have hball := hsub (Set.mk_mem_prod hx' hθ')
        simpa [Metric.mem_ball, Real.dist_eq, Function.uncurry] using hball⟩
    choose U V hU hV hxU hθV hbound using hx_nbhd
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, hxU x⟩
    refine ⟨⋂ x ∈ S, V x, isOpen_biInter_finset fun x _ ↦ hV x,
      Set.mem_iInter₂.mpr fun x _ ↦ hθV x, fun θ hθ x' ↦ ?_⟩
    obtain ⟨x, hxS, hx'U⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x'))
    have hθVx : θ ∈ V x := Set.mem_iInter₂.mp hθ x hxS
    have h1 := hbound x x' hx'U θ hθVx
    have h2 := hbound x x' hx'U θ₀ (hθV x)
    calc
      |h x' θ - h x' θ₀| = |(h x' θ - h x θ₀) - (h x' θ₀ - h x θ₀)| := by ring_nf
      _ ≤ |h x' θ - h x θ₀| + |h x' θ₀ - h x θ₀| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  choose W hW_open hW_mem hW_bound using hloc
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W hW_open fun θ _ ↦
    Set.mem_iUnion.mpr ⟨θ, hW_mem θ⟩
  refine ⟨F, fun θ ↦ ?_⟩
  obtain ⟨θ₀, hθ₀F, hθW⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ θ))
  exact ⟨θ₀, hθ₀F, hW_bound θ₀ θ hθW⟩

end Helpers

/-! ### Pathwise Bounded Conditional Second Moments -/

section CondExpSqBounded

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pathwise boundedness of conditional second moments `∃ C, ∀ k, P[e_{k+1}^2 | ℱ k] ω ≤ C` is
equivalent almost everywhere to `BddAbove` of the range `Set.range (fun k ↦ P[e_{k+1}^2 | ℱ k] ω)`.
-/
theorem ae_bddAbove_range_condExp_sq_iff {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ} :
    (∀ᵐ ω ∂P, BddAbove (Set.range fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)) ↔
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C := by
  refine ⟨fun h ↦ h.mono fun ω ⟨C, hC⟩ ↦ ⟨C, fun k ↦ hC ⟨k, rfl⟩⟩,
    fun h ↦ h.mono fun ω ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩⟩

/-- Pathwise boundedness of conditional second moments is equivalent almost everywhere to
finiteness of the `ℝ≥0∞`-valued supremum `⨆ k, ENNReal.ofReal (P[e_{k+1}^2 | ℱ k] ω) < ⊤`. -/
theorem ae_iSup_ofReal_condExp_sq_lt_top_iff {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ} :
    (∀ᵐ ω ∂P, (⨆ k : ℕ, ENNReal.ofReal (P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)) < ⊤) ↔
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C := by
  constructor
  · intro h
    refine h.mono fun ω hω ↦ ⟨(⨆ k : ℕ,
        ENNReal.ofReal (P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)).toReal, fun k ↦ ?_⟩
    have hle : ENNReal.ofReal (P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) ≤
        ⨆ j : ℕ, ENNReal.ofReal (P[fun ω' ↦ (e (j + 1) ω') ^ 2 | ℱ j] ω) :=
      le_iSup (fun j ↦ ENNReal.ofReal (P[fun ω' ↦ (e (j + 1) ω') ^ 2 | ℱ j] ω)) k
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hle
  · intro h
    refine h.mono fun ω ⟨C, hC⟩ ↦ ?_
    refine lt_of_le_of_lt (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hC k)) ENNReal.ofReal_lt_top

end CondExpSqBounded

/-! ### Predictable-Multiplier Hilbert-Space Martingale Strong Law -/

section PredictableMultiplierSLLN

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Predictable-multiplier Hilbert-space martingale strong law (`0`-indexed `Finset.range`
form)**: on a finite measure space, if `e : ℕ → Ω → ℝ` is a square-integrable martingale difference
sequence with almost surely bounded conditional second moments and `Z : ℕ → Ω → E` is strongly
adapted with almost surely bounded paths in a complete real inner product space `E`, then
`n⁻¹ • ∑ k ∈ Finset.range n, e k ω • Z k ω → 0` almost everywhere. -/
theorem ae_tendsto_inv_smul_sum_range_smul_zero {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he : IsMartingaleDifference e ℱ P) (he_L2 : ∀ k : ℕ, MemLp (e k) 2 P)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ C)
    {Z : ℕ → Ω → E} (hZ : StronglyAdapted ℱ Z)
    (hZ_bdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ k : ℕ, ‖Z k ω‖ ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, e k ω • Z k ω)
      atTop (𝓝 0) := by
  let ZTrunc : ℕ → ℕ → Ω → E := fun K k ω ↦ {ω' | ‖Z k ω'‖ ≤ (K : ℝ)}.indicator (Z k) ω
  let dK : ℕ → ℕ → Ω → E := fun K k ω ↦ e k ω • ZTrunc K k ω
  have hZT_meas : ∀ K k, StronglyMeasurable[ℱ k] (ZTrunc K k) := fun K k ↦
    (hZ k).indicator ((hZ k).norm.measurableSet_le stronglyMeasurable_const)
  have hZT_le : ∀ K k ω, ‖ZTrunc K k ω‖ ≤ (K : ℝ) := fun K k ω ↦ by
    dsimp only [ZTrunc]
    rw [Set.indicator_apply]
    split_ifs with h
    · exact h
    · rw [norm_zero]
      exact Nat.cast_nonneg K
  have hdK_L2 : ∀ K k, MemLp (dK K k) 2 P := fun K k ↦ by
    have haesm : AEStronglyMeasurable (dK K k) P :=
      (he_L2 k).aestronglyMeasurable.smul ((hZT_meas K k).mono (ℱ.le k)).aestronglyMeasurable
    refine (he_L2 k).of_le_mul (c := (K : ℝ)) haesm (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hZT_le K k ω) (abs_nonneg _)
  have hdK_md : ∀ K, IsMartingaleDifference (dK K) ℱ P := fun K ↦
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (he.stronglyMeasurable_succ k).smul
          ((hZT_meas K k).mono (ℱ.mono (Nat.le_succ k))),
        fun k ↦ (hdK_L2 K k).integrable one_le_two, fun k ↦ by
          let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
          have hpull : P[fun ω ↦ B (ZTrunc K k ω) (e k ω) | ℱ k] =ᵐ[P]
              fun ω ↦ B (ZTrunc K k ω) (P[e k | ℱ k] ω) :=
            condExp_stronglyMeasurable_bilin_of_bound B (ℱ.le k) (hZT_meas K k) (he.integrable k)
              (K : ℝ) (ae_of_all _ fun ω ↦ hZT_le K k ω)
          filter_upwards [hpull, he.condExp_ae_eq_zero k] with ω hp hz
          change P[dK K k | ℱ k] ω = 0
          have hEq : (fun ω' ↦ B (ZTrunc K k ω') (e k ω')) = dK K k := rfl
          rw [← hEq, hp]
          simp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, hz,
            Pi.zero_apply, zero_smul]⟩
  have hdK_var : ∀ K k, P[fun ω' ↦ ‖dK K k ω'‖ ^ 2 | ℱ k] =ᵐ[P]
      fun ω' ↦ ‖ZTrunc K k ω'‖ ^ 2 * P[fun ω'' ↦ (e k ω'') ^ 2 | ℱ k] ω' := fun K k ↦ by
    have hsq_eq : (fun ω' ↦ ‖dK K k ω'‖ ^ 2) = fun ω' ↦ ‖ZTrunc K k ω'‖ ^ 2 * (e k ω') ^ 2 := by
      ext ω'
      dsimp only [dK]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [hsq_eq]
    have hprod_int : Integrable (fun ω' ↦ ‖ZTrunc K k ω'‖ ^ 2 * (e k ω') ^ 2) P := by
      rw [← hsq_eq]
      exact (hdK_L2 K k).integrable_norm_pow (by norm_num)
    exact condExp_mul_of_stronglyMeasurable_left ((hZT_meas K k).norm.pow 2) hprod_int
      (he_L2 k).integrable_sq
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb_pos : ∀ k, 0 < b k := fun _ ↦ by dsimp only [b]; positivity
  have hb_mono : Monotone b := fun _ _ hij ↦ by
    dsimp only [b]
    exact_mod_cast Nat.add_le_add_right hij 1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hK_slln : ∀ K : ℕ, ∀ᵐ ω ∂P,
      Summable (fun k ↦ (1 / b k ^ 2) * P[fun ω' ↦ ‖dK K k ω'‖ ^ 2 | ℱ k] ω) →
        Tendsto (fun n ↦ (b n)⁻¹ • martingaleSum (dK K) n ω) atTop (𝓝 0) :=
    fun K ↦ (hdK_md K).ae_tendsto_inv_smul_martingaleSum_zero_on_event (hdK_L2 K) hb_pos hb_mono
      hb_top
  filter_upwards [he_bdd, hZ_bdd, ae_all_iff.mpr hK_slln,
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun k ↦ hdK_var K k,
    ae_all_iff.mpr fun k ↦ condExp_nonneg (μ := P) (m := ℱ k)
      (ae_of_all _ fun ω' ↦ sq_nonneg (e k ω'))] with ω ⟨C, hC⟩ ⟨M, hM⟩ hslln hvar hnn
  obtain ⟨K, hK⟩ := exists_nat_ge (max M 0)
  have hM_le : M ≤ (K : ℝ) := (le_max_left M 0).trans hK
  have hsum_ω : Summable (fun k ↦ (1 / b k ^ 2) * P[fun ω' ↦ ‖dK K k ω'‖ ^ 2 | ℱ k] ω) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (summable_one_div_succ_sq.mul_right ((K : ℝ) ^ 2 * max C 0))
    · rw [hvar K k]
      exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hnn k))
    · rw [hvar K k]
      have h1 : ‖ZTrunc K k ω‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg K)]
                         exact hZT_le K k ω)
      have h2 : P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ max C 0 := (hC k).trans (le_max_left C 0)
      have h3 : ‖ZTrunc K k ω‖ ^ 2 * P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ (K : ℝ) ^ 2 * max C 0 :=
        mul_le_mul h1 h2 (hnn k) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsucc := hslln K hsum_ω
  have hEq : ∀ n, martingaleSum (dK K) n ω = ∑ k ∈ Finset.range n, e k ω • Z k ω := fun n ↦ by
    rw [martingaleSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [dK, ZTrunc]
    rw [Set.indicator_of_mem (show ‖Z k ω‖ ≤ (K : ℝ) from (hM k).trans hM_le)]
  exact tendsto_inv_smul_zero_of_tendsto_inv_succ_smul_zero
    (hsucc.congr fun n ↦ by dsimp only [b]; rw [hEq n])

/-- **Predictable-multiplier Hilbert-space martingale strong law (`1`-indexed `Finset.Icc 1 n`
form)**: if `(e_i)_{i ≥ 1}` is a scalar $L^2$ martingale difference sequence with almost surely
bounded conditional second moments and `(Z_i)_{i ≥ 1}` is predictable (`Z_{k+1}` strongly
`ℱ k`-measurable) with almost surely bounded paths in a complete real inner product space `E`,
then `n⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • Z i ω → 0` almost everywhere. -/
theorem ae_tendsto_inv_smul_sum_Icc_smul_zero {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C)
    {Z : ℕ → Ω → E} (hZ_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (Z (k + 1)))
    (hZ_bdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ k : ℕ, ‖Z (k + 1) ω‖ ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • Z i ω)
      atTop (𝓝 0) := by
  have he_md : IsMartingaleDifference (fun k ↦ e (k + 1)) ℱ P :=
    isMartingaleDifference_iff.mpr ⟨he_meas, fun k ↦ (he_L2 k).integrable one_le_two, he_cond⟩
  filter_upwards [ae_tendsto_inv_smul_sum_range_smul_zero he_md he_L2 he_bdd hZ_meas hZ_bdd]
    with ω hω
  exact hω.congr fun n ↦ by rw [sum_Icc_one_eq_sum_range_succ_add (fun i ↦ e i ω • Z i ω) n]

/-- **Real-valued predictable-multiplier martingale strong law (`1`-indexed `Finset.Icc 1 n`
form)**: specialization of `ProbabilityTheory.ae_tendsto_inv_smul_sum_Icc_smul_zero` to `E = ℝ`
written with real multiplication `n⁻¹ * ∑ i ∈ Finset.Icc 1 n, Z i ω * e i ω`. -/
theorem ae_tendsto_inv_mul_sum_Icc_mul_zero {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (Z (k + 1)))
    (hZ_bdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ k : ℕ, |Z (k + 1) ω| ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Z i ω * e i ω)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_inv_smul_sum_Icc_smul_zero he_meas he_L2 he_cond he_bdd hZ_meas
    (by simpa only [Real.norm_eq_abs] using hZ_bdd)] with ω hω
  exact hω.congr fun n ↦ by
    simp only [smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (e i ω) (Z i ω)

end PredictableMultiplierSLLN

/-! ### Cesàro First Absolute Moment Bound Without Fourth Moments -/

section FirstAbsoluteMomentBound

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- **Cesàro first absolute moment bound (`0`-indexed `Finset.range` form)**: on a finite measure
space, if `e : ℕ → Ω → ℝ` is adapted (`e k` strongly `ℱ (k + 1)`-measurable), square-integrable,
and has almost surely bounded conditional second moments (without assuming fourth moments or zero
conditional mean), then `n⁻¹ * ∑ k ∈ Finset.range n, |e k ω|` is eventually bounded almost
everywhere. -/
theorem ae_exists_eventually_inv_mul_sum_range_abs_le {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e k))
    (he_L2 : ∀ k : ℕ, MemLp (e k) 2 P)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |e k ω| ≤ B := by
  let v : ℕ → Ω → ℝ := fun k ω ↦ max (P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω) 0
  have hv_meas : ∀ k, StronglyMeasurable[ℱ k] (v k) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ k
    exact (@stronglyMeasurable_condExp Ω ℝ (ℱ k) m₀ P _ _ _).sup stronglyMeasurable_const
  have hv_nn : ∀ k ω, 0 ≤ v k ω := fun _ _ ↦ le_max_right _ _
  have hv_ae : ∀ k, v k =ᵐ[P] P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] := fun k ↦
    (condExp_nonneg (m := ℱ k) (ae_of_all _ fun ω' ↦ sq_nonneg (e k ω'))).mono
      fun _ hω ↦ max_eq_left hω
  let A : ℕ → ℕ → Set Ω := fun K k ↦ {ω | v k ω ≤ (K : ℝ)}
  have hA_meas : ∀ K k, MeasurableSet[ℱ k] (A K k) :=
    fun K k ↦ (hv_meas k).measurableSet_le stronglyMeasurable_const
  let ind : ℕ → ℕ → Ω → ℝ := fun K k ω ↦ (A K k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hind_meas : ∀ K k, StronglyMeasurable[ℱ k] (ind K k) :=
    fun K k ↦ stronglyMeasurable_const.indicator (hA_meas K k)
  have hind_nn : ∀ K k ω, 0 ≤ ind K k ω := fun K k ω ↦
    Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  have hind_le_one : ∀ K k ω, ind K k ω ≤ 1 := fun K k ω ↦ by
    dsimp only [ind]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hind_sq : ∀ K k ω, ind K k ω ^ 2 = ind K k ω := fun K k ω ↦ by
    dsimp only [ind]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hind_mul_v_le : ∀ K k ω, ind K k ω * v k ω ≤ (K : ℝ) := fun K k ω ↦ by
    dsimp only [ind]
    rw [Set.indicator_apply]
    split_ifs with h
    · simpa only [one_mul] using Set.mem_ofPred.mp h
    · rw [zero_mul]
      exact Nat.cast_nonneg K
  let u : ℕ → Ω → ℝ := fun k ω ↦ {ω' | |e k ω'| ≤ (k : ℝ) + 1}.indicator (fun ω' ↦ |e k ω'|) ω
  let r : ℕ → Ω → ℝ := fun k ω ↦ {ω' | (k : ℝ) + 1 < |e k ω'|}.indicator (fun ω' ↦ |e k ω'|) ω
  have hsplit : ∀ k ω, |e k ω| = u k ω + r k ω := fun k ω ↦ by
    dsimp only [u, r]
    by_cases h : |e k ω| ≤ (k : ℝ) + 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (not_lt.mpr h), add_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (not_le.mp h), zero_add]
  have hu_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (u k) := fun k ↦
    (he_meas k).norm.indicator ((he_meas k).norm.measurableSet_le stronglyMeasurable_const)
  have hr_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (r k) := fun k ↦
    (he_meas k).norm.indicator (stronglyMeasurable_const.measurableSet_lt (he_meas k).norm)
  have hu_nn : ∀ k ω, 0 ≤ u k ω := fun k ω ↦ Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _
  have hu_le_abs : ∀ k ω, u k ω ≤ |e k ω| := fun k ω ↦ by
    dsimp only [u]
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hr_nn : ∀ k ω, 0 ≤ r k ω := fun k ω ↦ Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _
  have hr_div_le : ∀ k ω, r k ω / ((k : ℝ) + 1) ≤ (e k ω) ^ 2 / ((k : ℝ) + 1) ^ 2 := fun k ω ↦ by
    dsimp only [r]
    rw [Set.indicator_apply]
    split_ifs with h
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hk1 (sq_pos_of_pos hk1)]
      have hsq : |e k ω| * ((k : ℝ) + 1) ≤ |e k ω| * |e k ω| :=
        mul_le_mul_of_nonneg_left (Set.mem_ofPred.mp h).le (abs_nonneg _)
      have hsq' : |e k ω| * ((k : ℝ) + 1) ^ 2 ≤ |e k ω| ^ 2 * ((k : ℝ) + 1) := by
        nlinarith [sq_abs (e k ω)]
      simpa only [sq_abs] using hsq'
    · rw [zero_div]
      positivity
  have hu_L2 : ∀ k, MemLp (u k) 2 P := fun k ↦
    (he_L2 k).mono ((hu_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn k ω), Real.norm_eq_abs]
      exact hu_le_abs k ω)
  have hu_int : ∀ k, Integrable (u k) P := fun k ↦ (hu_L2 k).integrable one_le_two
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb_pos : 0 < b 0 := by dsimp only [b]; positivity
  have hb_mono : Monotone b := fun _ _ hij ↦ by
    dsimp only [b]
    exact_mod_cast Nat.add_le_add_right hij 1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  -- Piece 1: localized tail average tends to 0 a.s. for each K
  have htail_zero : ∀ K : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, ind K k ω * r k ω)
        atTop (𝓝 0) := fun K ↦ by
    let ξ : ℕ → Ω → ℝ := fun k ω ↦ (ind K k ω * r k ω) / b k
    have hξ_nn : ∀ k, 0 ≤ᵐ[P] ξ k := fun k ↦ ae_of_all _ fun ω ↦
      div_nonneg (mul_nonneg (hind_nn K k ω) (hr_nn k ω)) (by dsimp only [b]; positivity)
    have hind_e2_int : ∀ k, Integrable (fun ω ↦ ind K k ω * (e k ω) ^ 2) P := fun k ↦
      Integrable.mono' (he_L2 k).integrable_sq
        (((hind_meas K k).mono (ℱ.le k)).aestronglyMeasurable.mul
          (((he_meas k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind_nn K k ω) (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (hind_le_one K k ω))
    have hξ_int : ∀ k, Integrable (ξ k) P := fun k ↦ by
      have hsm : StronglyMeasurable (ξ k) := by
        have hEq : ξ k = fun ω ↦ (b k)⁻¹ * (ind K k ω * r k ω) := by
          ext ω
          dsimp only [ξ]
          ring
        rw [hEq]
        exact (((hind_meas K k).mono (ℱ.le k)).mul ((hr_meas k).mono (ℱ.le (k + 1)))).const_mul _
      refine Integrable.mono' ((hind_e2_int k).div_const (b k ^ 2)) hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [ξ]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (mul_nonneg (hind_nn K k ω) (hr_nn k ω)) (by dsimp only [b]; positivity))]
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hr_div_le k ω) (hind_nn K k ω)
    have hsum_int : Summable (fun k ↦ ∫ ω, ξ k ω ∂P) := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg_of_ae (hξ_nn k)) (fun k ↦ ?_)
        (summable_one_div_succ_sq.mul_right ((K : ℝ) * P.real Set.univ))
      have h1 : ∫ ω, ξ k ω ∂P ≤ (1 / ((k : ℝ) + 1) ^ 2) * ∫ ω, ind K k ω * (e k ω) ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_mono (hξ_int k) ((hind_e2_int k).const_mul _) fun ω ↦ ?_
        dsimp only [ξ, b]
        rw [mul_div_assoc, one_div_mul_eq_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hr_div_le k ω) (hind_nn K k ω)
      have h2 : ∫ ω, ind K k ω * (e k ω) ^ 2 ∂P =
          ∫ ω, ind K k ω * v k ω ∂P := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hind_meas K k) (hind_e2_int k)
          (he_L2 k).integrable_sq
        change ∫ ω, (ind K k * fun ω' ↦ (e k ω') ^ 2) ω ∂P = ∫ ω, ind K k ω * v k ω ∂P
        rw [← integral_condExp (ℱ.le k), integral_congr_ae hpull]
        refine integral_congr_ae ((hv_ae k).mono fun ω hω ↦ ?_)
        simp only [Pi.mul_apply, hω]
      have h3 : ∫ ω, ind K k ω * v k ω ∂P ≤ (K : ℝ) * P.real Set.univ := by
        have hint_v : Integrable (fun ω ↦ ind K k ω * v k ω) P :=
          Integrable.mono' (integrable_const (K : ℝ))
            (((hind_meas K k).mono (ℱ.le k)).aestronglyMeasurable.mul
              ((hv_meas k).mono (ℱ.le k)).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind_nn K k ω) (hv_nn k ω))]
              exact hind_mul_v_le K k ω)
        exact (integral_mono hint_v (integrable_const (K : ℝ)) (hind_mul_v_le K k)).trans_eq
          (by rw [integral_const, smul_eq_mul, mul_comm])
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity))
    exact ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_div hb_pos hb_mono hb_top
      (ae_summable_of_summable_integral hξ_int hξ_nn hsum_int)
  -- Piece 2: localized centered truncated martingale difference average tends to 0 a.s.
  let dK : ℕ → ℕ → Ω → ℝ := fun K k ω ↦ ind K k ω * (u k ω - P[u k | ℱ k] ω)
  have hd_zero : ∀ K : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, dK K k ω) atTop (𝓝 0) := by
    intro K
    have hdK_L2 : ∀ k, MemLp (dK K k) 2 P := fun k ↦ by
      have hsub_L2 : MemLp (fun ω ↦ u k ω - P[u k | ℱ k] ω) 2 P :=
        (hu_L2 k).sub ((hu_L2 k).condExp one_le_two)
      refine hsub_L2.mono (((hind_meas K k).mono (ℱ.le k)).aestronglyMeasurable.mul
          hsub_L2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind_nn K k ω)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hind_le_one K k ω)
    have hdK_md : IsMartingaleDifference (dK K) ℱ P :=
      isMartingaleDifference_iff.mpr
        ⟨fun k ↦ ((hind_meas K k).mono (ℱ.mono (Nat.le_succ k))).mul
            ((hu_meas k).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))),
          fun k ↦ (hdK_L2 k).integrable one_le_two, fun k ↦ by
            have hsub_int : Integrable (fun ω ↦ u k ω - P[u k | ℱ k] ω) P :=
              (hu_int k).sub integrable_condExp
            have hpull := condExp_mul_of_stronglyMeasurable_left (hind_meas K k)
              ((hdK_L2 k).integrable one_le_two) hsub_int
            have hsub0 : P[u k - P[u k | ℱ k] | ℱ k] =ᵐ[P] 0 := by
              filter_upwards [condExp_sub (hu_int k) (integrable_condExp (m := ℱ k)) (ℱ k),
                condExp_condExp_of_le (μ := P) (f := u k) le_rfl (ℱ.le k)] with ω hsub hcc
              simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
              rw [hsub, hcc, sub_self]
            filter_upwards [hpull, hsub0] with ω hp h0
            change P[ind K k * (u k - P[u k | ℱ k]) | ℱ k] ω = 0
            have hp' : P[ind K k * (u k - P[u k | ℱ k]) | ℱ k] ω =
                ind K k ω * P[u k - P[u k | ℱ k] | ℱ k] ω := hp
            have h0' : P[u k - P[u k | ℱ k] | ℱ k] ω = 0 := h0
            rw [hp', h0', mul_zero]⟩
    have hdK_bdd : ∃ C : ℝ, ∀ k, ∫ ω, ‖dK K k ω‖ ^ 2 ∂P ≤ C := by
      refine ⟨(K : ℝ) * P.real Set.univ, fun k ↦ ?_⟩
      have hsub_L2 : MemLp (fun ω ↦ u k ω - P[u k | ℱ k] ω) 2 P :=
        (hu_L2 k).sub ((hu_L2 k).condExp one_le_two)
      have hsq_eq : (fun ω ↦ ‖dK K k ω‖ ^ 2) =
          fun ω ↦ ind K k ω * (u k ω - P[u k | ℱ k] ω) ^ 2 := by
        ext ω
        dsimp only [dK]
        rw [Real.norm_eq_abs, sq_abs, mul_pow, hind_sq K k ω]
      have hprod_int : Integrable (fun ω ↦ ind K k ω * (u k ω - P[u k | ℱ k] ω) ^ 2) P := by
        rw [← hsq_eq]
        exact (hdK_L2 k).integrable_norm_pow (by norm_num)
      have hpull := condExp_mul_of_stronglyMeasurable_left (hind_meas K k) hprod_int
        hsub_L2.integrable_sq
      have hu2_le : P[fun ω ↦ (u k ω) ^ 2 | ℱ k] ≤ᵐ[P] P[fun ω ↦ (e k ω) ^ 2 | ℱ k] :=
        condExp_mono (hu_L2 k).integrable_sq (he_L2 k).integrable_sq (ae_of_all _ fun ω ↦ by
          have h1 : (u k ω) ^ 2 ≤ |e k ω| ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (hu_nn k ω), abs_abs]; exact hu_le_abs k ω)
          simpa only [sq_abs] using h1)
      have hle_ae : (fun ω ↦ ind K k ω * P[fun ω' ↦ (u k ω' - P[u k | ℱ k] ω') ^ 2 | ℱ k] ω)
          ≤ᵐ[P] fun _ ↦ (K : ℝ) := by
        filter_upwards [condExp_sub_condExp_sq_le_finite (ℱ.le k) (hu_L2 k), hu2_le, hv_ae k]
          with ω h1 h2 hvω
        calc
          ind K k ω * P[fun ω' ↦ (u k ω' - P[u k | ℱ k] ω') ^ 2 | ℱ k] ω
              ≤ ind K k ω * P[fun ω' ↦ (u k ω') ^ 2 | ℱ k] ω :=
            mul_le_mul_of_nonneg_left h1 (hind_nn K k ω)
          _ ≤ ind K k ω * P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω :=
            mul_le_mul_of_nonneg_left h2 (hind_nn K k ω)
          _ = ind K k ω * v k ω := by rw [hvω]
          _ ≤ (K : ℝ) := hind_mul_v_le K k ω
      rw [hsq_eq]
      change ∫ ω, (ind K k * fun ω' ↦ (u k ω' - P[u k | ℱ k] ω') ^ 2) ω ∂P ≤
        (K : ℝ) * P.real Set.univ
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hpull]
      exact (integral_mono_ae (integrable_condExp.congr hpull) (integrable_const (K : ℝ))
        hle_ae).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
    filter_upwards [hdK_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hdK_L2 hdK_bdd] with ω hω
    simpa only [smul_eq_mul, martingaleSum_def] using hω
  -- Piece 3: conditional expectation of truncated |e_k| is bounded by (1 + v_k) / 2 a.e.
  have hdrift_ae : ∀ k, P[u k | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + v k ω) / 2 := fun k ↦ by
    have hpt : ∀ ω, u k ω ≤ (1 + (e k ω) ^ 2) / 2 := fun ω ↦ by
      have h1 : |e k ω| ≤ (1 + (e k ω) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|e k ω| - 1), sq_abs (e k ω)]
      exact (hu_le_abs k ω).trans h1
    have hrhs_int : Integrable (fun ω ↦ (1 + (e k ω) ^ 2) / 2) P :=
      ((integrable_const (1 : ℝ)).add (he_L2 k).integrable_sq).div_const 2
    have hmono := condExp_mono (m := ℱ k) (hu_int k) hrhs_int (ae_of_all _ hpt)
    have hdiv_eq : (fun ω ↦ (1 + (e k ω) ^ 2) / 2) =
        (2 : ℝ)⁻¹ • ((fun _ ↦ (1 : ℝ)) + fun ω ↦ (e k ω) ^ 2) := by
      ext ω
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    filter_upwards [hmono,
      condExp_smul (μ := P) (2 : ℝ)⁻¹ ((fun _ ↦ (1 : ℝ)) + fun ω ↦ (e k ω) ^ 2) (ℱ k),
      condExp_add (integrable_const (1 : ℝ)) (he_L2 k).integrable_sq (ℱ k),
      hv_ae k] with ω hm hsm hadd hvω
    rw [hdiv_eq] at hm
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsm hadd
    rw [hsm, hadd, condExp_const (ℱ.le k) (1 : ℝ), ← hvω] at hm
    linarith
  -- Combine all three pieces
  filter_upwards [he_bdd, ae_all_iff.mpr hv_ae, ae_all_iff.mpr htail_zero,
    ae_all_iff.mpr hd_zero, ae_all_iff.mpr hdrift_ae] with ω ⟨C, hC⟩ hvω htail hd hdrift
  obtain ⟨K, hK⟩ := exists_nat_ge (max C 0)
  have hv_le_K : ∀ k, v k ω ≤ (K : ℝ) := fun k ↦ by
    rw [hvω k]
    exact (hC k).trans ((le_max_left C 0).trans hK)
  have hind_one : ∀ k, ind K k ω = 1 := fun k ↦ Set.indicator_of_mem (hv_le_K k) _
  refine ⟨(K : ℝ) + 3, by positivity, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, ind K k ω * r k ω < 1 / 2 :=
    (htail K).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, dK K k ω < 1 / 2 :=
    (hd K).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn_pos
  have hsum_decomp : ∑ k ∈ Finset.range n, |e k ω| =
      (∑ k ∈ Finset.range n, ind K k ω * r k ω) +
        (∑ k ∈ Finset.range n, dK K k ω) +
        (∑ k ∈ Finset.range n, ind K k ω * P[u k | ℱ k] ω) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [dK]
    rw [hind_one k, hsplit k ω]
    ring
  have hdrift_sum : ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, ind K k ω * P[u k | ℱ k] ω ≤
      (1 + (K : ℝ)) / 2 := by
    have hterm : ∀ k ∈ Finset.range n, ind K k ω * P[u k | ℱ k] ω ≤ (1 + (K : ℝ)) / 2 :=
      fun k _ ↦ by
        rw [hind_one k, one_mul]
        exact (hdrift k).trans (by linarith [hv_le_K k])
    have hsum_le : ∑ k ∈ Finset.range n, ind K k ω * P[u k | ℱ k] ω ≤
        (n : ℝ) * ((1 + (K : ℝ)) / 2) := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum hterm
    calc
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, ind K k ω * P[u k | ℱ k] ω
          ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * ((1 + (K : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * ((1 + (K : ℝ)) / 2) := by ring
      _ ≤ 1 * ((1 + (K : ℝ)) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
      _ = (1 + (K : ℝ)) / 2 := one_mul _
  have hsucc_bound : ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, |e k ω| ≤ (1 + (K : ℝ)) / 2 + 1 := by
    rw [hsum_decomp, mul_add, mul_add]
    linarith
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos']
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, |e k ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |e k ω|
        = (((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, |e k ω|) := by
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn_pos'.ne', hn1_ne]
    _ ≤ 2 * ((1 + (K : ℝ)) / 2 + 1) :=
      mul_le_mul hratio_le hsucc_bound (mul_nonneg (by positivity) hsum_nn) (by norm_num)
    _ = (K : ℝ) + 3 := by ring

/-- **Cesàro first absolute moment bound (`1`-indexed `Finset.Icc 1 n` form)**: on a finite measure
space, if `(e_i)_{i ≥ 1}` is adapted (`e (k + 1)` strongly `ℱ (k + 1)`-measurable),
square-integrable, and has almost surely bounded conditional second moments, then
`n⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω|` is eventually bounded almost everywhere. -/
theorem ae_exists_eventually_inv_mul_sum_Icc_abs_le {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω| ≤ B := by
  filter_upwards [ae_exists_eventually_inv_mul_sum_range_abs_le he_meas he_L2 he_bdd]
    with ω ⟨B, hB, hev⟩
  refine ⟨B, hB, hev.mono fun n hn ↦ ?_⟩
  rwa [sum_Icc_one_eq_sum_range_succ_add (fun i ↦ |e i ω|) n]

/-- **Filter-boundedness form of the Cesàro first absolute moment bound**: under the hypotheses of
`ProbabilityTheory.ae_exists_eventually_inv_mul_sum_Icc_abs_le`, the Cesàro averages
`n ↦ n⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω|` satisfy `Filter.IsBoundedUnder (· ≤ ·) atTop` almost
everywhere. -/
theorem ae_isBoundedUnder_inv_mul_sum_Icc_abs {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω|) :=
  (ae_exists_eventually_inv_mul_sum_Icc_abs_le he_meas he_L2 he_bdd).mono
    fun _ ⟨B, _, hB⟩ ↦ ⟨B, hB⟩

/-- **Extended-real `limsup < ⊤` form of the Cesàro first absolute moment bound**: under the
hypotheses of `ProbabilityTheory.ae_exists_eventually_inv_mul_sum_Icc_abs_le`,
`Filter.limsup (fun n ↦ ((n⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω| : ℝ) : EReal)) atTop < ⊤` almost
everywhere. -/
theorem ae_limsup_inv_mul_sum_Icc_abs_lt_top {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω| : ℝ) : EReal)) atTop < ⊤ := by
  filter_upwards [ae_exists_eventually_inv_mul_sum_Icc_abs_le he_meas he_L2 he_bdd]
    with ω ⟨B, _, hev⟩
  have hle : Filter.limsup
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω| : ℝ) : EReal)) atTop ≤ (B : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
  exact lt_of_le_of_lt hle (EReal.coe_lt_top B)

end FirstAbsoluteMomentBound

/-! ### Uniform Martingale Strong Law Over Compact Parameter Spaces -/

section UniformCompactSLLN

variable {Ω X Θ : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Θ] [CompactSpace Θ]

/-- **Uniform martingale strong law over compact parameter spaces**: let `X` and `Θ` be compact
topological spaces (with open sets measurable on `X`), `h : X → Θ → ℝ` jointly continuous on
`X × Θ`, `X_seq : ℕ → Ω → X` predictable (`X_seq (k + 1)` `ℱ k`-measurable), and `(e_i)_{i ≥ 1}`
a scalar $L^2$ martingale difference sequence with almost surely bounded conditional second
moments. Then `n⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω → 0` uniformly in `θ : Θ`
almost everywhere. -/
theorem ae_uniform_tendsto_inv_mul_sum_Icc_zero {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C)
    {X_seq : ℕ → Ω → X} (hX_meas : ∀ k : ℕ, Measurable[ℱ k] (X_seq (k + 1)))
    {h : X → Θ → ℝ} (hh : Continuous (Function.uncurry h)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω| < ε := by
  have hcover : ∀ m : ℕ, ∃ F : Finset Θ, ∀ θ : Θ, ∃ θ₀ ∈ F,
      ∀ x : X, |h x θ - h x θ₀| < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_finset_uniform_cover_compact hh (by positivity)
  choose F hF using hcover
  have hpt_slln : ∀ m : ℕ, ∀ θ₀ : Θ,
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω)
        atTop (𝓝 0) := fun _ θ₀ ↦ by
    have hcont_x : Continuous (fun x : X ↦ h x θ₀) :=
      hh.comp (continuous_id.prodMk continuous_const)
    have hZ_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ h (X_seq (k + 1) ω) θ₀) :=
      fun k ↦ (hcont_x.measurable.comp (hX_meas k)).stronglyMeasurable
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_x.continuousOn
    have hZ_bdd : ∀ᵐ ω ∂P, ∃ M' : ℝ, ∀ k : ℕ, |h (X_seq (k + 1) ω) θ₀| ≤ M' :=
      ae_of_all _ fun ω ↦ ⟨M, fun k ↦ by
        simpa only [Real.norm_eq_abs] using hM (X_seq (k + 1) ω) (Set.mem_univ _)⟩
    exact ae_tendsto_inv_mul_sum_Icc_mul_zero he_meas he_L2 he_cond he_bdd hZ_meas hZ_bdd
  have hall_grid : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ θ₀ ∈ F m,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω)
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro m
    have hfin : ∀ᵐ ω ∂P, ∀ θ₀ : F m,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀.val * e i ω)
          atTop (𝓝 0) := ae_all_iff.mpr fun θ₀ ↦ hpt_slln m θ₀.val
    exact hfin.mono fun ω hω θ₀ hθ₀ ↦ hω ⟨θ₀, hθ₀⟩
  filter_upwards [hall_grid, ae_exists_eventually_inv_mul_sum_Icc_abs_le he_meas he_L2 he_bdd]
    with ω hgrid ⟨B, hB_nn, hB_ev⟩ ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (B + 1)) by positivity)
  have hgrid_m : ∀ᶠ n : ℕ in atTop, ∀ θ₀ ∈ F m,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω| < ε / 2 := by
    refine Filter.eventually_all_finset (F m) |>.mpr fun θ₀ hθ₀ ↦ ?_
    have hlim := hgrid m θ₀ hθ₀
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn
  filter_upwards [hgrid_m, hB_ev] with n hn_grid hn_B θ
  obtain ⟨θ₀, hθ₀F, hθ₀_approx⟩ := hF m θ
  have hdecomp : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω) +
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrem : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum_le : |∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω| ≤
        (1 / ((m : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 n, |e i ω| := by
      calc
        |∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω|
            ≤ ∑ i ∈ Finset.Icc 1 n, |(h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 n, (1 / ((m : ℝ) + 1)) * |e i ω| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hθ₀_approx (X_seq i ω)).le (abs_nonneg _)
        _ = (1 / ((m : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 n, |e i ω| := (Finset.mul_sum _ _ _).symm
    have hB_lt : (1 / ((m : ℝ) + 1)) * B < ε / 2 := by
      have h1 : (1 / ((m : ℝ) + 1)) * (B + 1) < ε / 2 := by
        have hpos : 0 < B + 1 := by linarith
        have hlt := mul_lt_mul_of_pos_right hm hpos
        have hrhs : ε / (2 * (B + 1)) * (B + 1) = ε / 2 := by field_simp [hpos.ne']
        rwa [hrhs] at hlt
      nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    calc
      (n : ℝ)⁻¹ * |∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω|
          ≤ (n : ℝ)⁻¹ * ((1 / ((m : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 n, |e i ω|) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (1 / ((m : ℝ) + 1)) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω|) := by ring
      _ ≤ (1 / ((m : ℝ) + 1)) * B :=
        mul_le_mul_of_nonneg_left hn_B (by positivity)
      _ < ε / 2 := hB_lt
  rw [hdecomp]
  calc
    |((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω) +
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω)|
        ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ₀ * e i ω| +
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (X_seq i ω) θ - h (X_seq i ω) θ₀) * e i ω| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn_grid θ₀ hθ₀F) hrem
    _ = ε := add_halves ε

/-- **Supremum form of the uniform martingale strong law over compact parameter spaces**: when
`Θ` is nonempty and compact, under the hypotheses of
`ProbabilityTheory.ae_uniform_tendsto_inv_mul_sum_Icc_zero`,
`sSup (Set.range fun θ : Θ ↦ |n⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|) → 0`
almost everywhere. -/
theorem ae_tendsto_sSup_inv_mul_sum_Icc_zero [Nonempty Θ] {ℱ : Filtration ℕ m₀} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C)
    {X_seq : ℕ → Ω → X} (hX_meas : ∀ k : ℕ, Measurable[ℱ k] (X_seq (k + 1)))
    {h : X → Θ → ℝ} (hh : Continuous (Function.uncurry h)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Θ ↦
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|)) atTop (𝓝 0) := by
  filter_upwards [ae_uniform_tendsto_inv_mul_sum_Icc_zero he_meas he_L2 he_cond he_bdd hX_meas hh]
    with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hω (ε / 2) (half_pos hε)] with n hn
  have hne : (Set.range fun θ : Θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|).Nonempty :=
    Set.range_nonempty _
  have hbdd : BddAbove (Set.range fun θ : Θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|) :=
    ⟨ε / 2, by rintro _ ⟨θ, rfl⟩; exact (hn θ).le⟩
  have hnn : 0 ≤ sSup (Set.range fun θ : Θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|) := by
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (csSup_le hne (by rintro _ ⟨θ, rfl⟩; exact (hn θ).le)).trans_lt (half_lt_self hε)

end UniformCompactSLLN

/-! ### `[Nontrivial]` Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Active non-vacuity witness**: on the nontrivial probability space `(ℝ, rademacherMeasure)`
with compact design and parameter spaces `X = Θ = Set.Icc (0 : ℝ) 1`, there exist a filtration
`ℱ`, a non-zero square-integrable martingale difference sequence `e` with bounded conditional
second moments, a predictable `X`-valued sequence `X_seq`, and a non-constant jointly continuous
kernel `h : X → Θ → ℝ` satisfying every hypothesis of the adaptive strong laws and achieving
uniform supremum convergence to `0` almost everywhere. -/
theorem exists_adaptiveStrongLaw_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
        (e : ℕ → ℝ → ℝ) (X_seq : ℕ → ℝ → Set.Icc (0 : ℝ) 1)
        (h : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ),
        IsProbabilityMeasure P ∧
        (∃ ω₁ ω₂ : ℝ, e 1 ω₁ ≠ e 1 ω₂) ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1))) ∧
        (∀ k : ℕ, MemLp (e (k + 1)) 2 P) ∧
        (∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C) ∧
        (∀ k : ℕ, Measurable[ℱ k] (X_seq (k + 1))) ∧
        Continuous (Function.uncurry h) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sSup (Set.range fun θ : Set.Icc (0 : ℝ) 1 ↦
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (X_seq i ω) θ * e i ω|)) atTop (𝓝 0)) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    { seq := fun n ↦ if n = 0 then ⊥ else inferInstance
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by split_ifs; exacts [bot_le, le_rfl] }
  let e : ℕ → ℝ → ℝ := fun i ω ↦ if i = 1 then ω else 0
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let X_seq : ℕ → ℝ → Set.Icc (0 : ℝ) 1 := fun _ _ ↦ x₁
  let h : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun x θ ↦ x.val * θ.val
  have he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)) := fun k ↦ by
    have hℱ : ℱ (k + 1) = (inferInstance : MeasurableSpace ℝ) := by simp [ℱ]
    rw [hℱ]; dsimp only [e]; split_ifs; exacts [stronglyMeasurable_id, stronglyMeasurable_const]
  have he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P := fun k ↦ by
    dsimp only [e]; split_ifs
    · exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        (TauCeti.Probability.integrable_rademacherMeasure _)
    · exact memLp_const 0
  have he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    cases k with
    | zero =>
      have hℱ0 : ℱ 0 = ⊥ := rfl
      have he1 : e 1 = id := by ext ω; simp [e]
      rw [hℱ0, he1, condExp_bot]
      have h0 : ∫ x, x ∂P = 0 := TauCeti.Probability.integral_id_rademacherMeasure
      simp only [id_eq, h0]; rfl
    | succ k =>
      have he0 : e (k + 2) = 0 := by ext ω; simp [e]
      rw [he0, condExp_zero]
  have he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C := by
    have h0 : P[fun ω' ↦ (e 1 ω') ^ 2 | ℱ 0] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have hℱ0 : ℱ 0 = ⊥ := rfl
      rw [hℱ0, condExp_bot]
      have hae : (fun ω' : ℝ ↦ (e 1 ω') ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (Measure.map_id (μ := P))] with x hx
        rcases hx with rfl | rfl <;> norm_num [e]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    filter_upwards [h0] with ω hω0
    refine ⟨1, fun k ↦ ?_⟩
    cases k with
    | zero => exact hω0.le
    | succ k =>
      have hsq0 : (fun ω' ↦ (e (k + 2) ω') ^ 2) = 0 := by ext ω'; simp [e]
      rw [hsq0, condExp_zero]; exact zero_le_one
  have hX_meas : ∀ k : ℕ, Measurable[ℱ k] (X_seq (k + 1)) := fun _ ↦ measurable_const
  have hh_cont : Continuous (Function.uncurry h) :=
    (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  exact ⟨inferInstance, P, ℱ, e, X_seq, h, inferInstance, ⟨1, -1, by norm_num [e]⟩,
    he_meas, he_L2, he_cond, he_bdd, hX_meas, hh_cont,
    ae_tendsto_sSup_inv_mul_sum_Icc_zero he_meas he_L2 he_cond he_bdd hX_meas hh_cont⟩

/-- **Hypothesis-sharpness witness**: dropping almost-sure boundedness of conditional second
moments breaks the Cesàro first absolute moment bound `ae_exists_eventually_inv_mul_sum_Icc_abs_le`
even for deterministic-magnitude adapted $L^2$ sequences (`e_i(ω) = i · ω` under the Rademacher
measure satisfies `n⁻¹ * ∑_{i=1}^n |e_i(ω)| = (n + 1) / 2 → +∞` almost everywhere). -/
theorem exists_unbounded_condExp_sq_cesaro_diverge_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
        (e : ℕ → ℝ → ℝ),
        IsProbabilityMeasure P ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1))) ∧
        (∀ k : ℕ, MemLp (e (k + 1)) 2 P) ∧
        (∀ᵐ ω ∂P, ∀ B : ℝ, ¬ ∀ᶠ n : ℕ in atTop,
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |e i ω| ≤ B) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let e : ℕ → ℝ → ℝ := fun i ω ↦ (i : ℝ) * ω
  refine ⟨inferInstance, P, ℱ, e, inferInstance,
    fun k ↦ stronglyMeasurable_const.mul stronglyMeasurable_id,
    fun k ↦ (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _), ?_⟩
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.map_id (μ := P))] with ω hω B hB
  have habs : |ω| = 1 := by rcases hω with rfl | rfl <;> norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * B) 0)
  let n : ℕ := max (max N M) 1
  have hn_ge_N : N ≤ n := (le_max_left N M).trans (le_max_left _ 1)
  have hn_ge_M : M ≤ n := (le_max_right N M).trans (le_max_left _ 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))
  have hsum : ∑ i ∈ Finset.Icc 1 n, |e i ω| = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have h1 : ∑ i ∈ Finset.Icc 1 n, |e i ω| = ∑ k ∈ Finset.range n, ((k : ℝ) + 1) := by
      rw [sum_Icc_one_eq_sum_range_succ_add (fun i ↦ |e i ω|) n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [e]; rw [abs_mul, habs, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl
    rw [h1]
    have hnat : 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hreal : (2 : ℝ) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  have hbound := hN n hn_ge_N
  rw [hsum, show (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) / 2) = ((n : ℝ) + 1) / 2 by
    field_simp [hn_pos.ne']] at hbound
  linarith [(le_max_left (2 * B) 0).trans_lt (hM.trans_le (Nat.cast_le.mpr hn_ge_M))]

end Witnesses

end ProbabilityTheory
