module

public import PaperLib.Optimization.Performative.SaddlePoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Primal–Dual Performative Contraction Dynamics and Stochastic Convergence

Develops projected primal–dual gradient contraction in performative saddle-point optimization,
building on `PaperLib.Optimization.Performative.SaddlePoint`:

- **Arbitrary-stepsize projected contraction**: `norm_hilbertProjection_sub_smul_le_of_stepsize`,
  the performative contraction factor `performativeContractionFactor`, the strict-contraction
  stepsize threshold `performativeContractionFactor_lt_one`, and deterministic/misspecified step
  bounds (`norm_hilbertProjection_sub_smul_vector_le`, `norm_projectedPerformativeStep_sub_le`).
- **Perturbed geometric recurrences and stochastic convergence**: explicit bounds, `BddAbove`, and
  `Filter.limsup` convergence for perturbed contraction sequences
  (`perturbedContraction_le_of_recurrence`, `bddAbove_range_of_perturbedContraction`,
  `limsup_le_of_perturbedContraction`), bridged to stochastic iterates via regular conditional
  distributions `ProbabilityTheory.condDistrib` (`integral_norm_succ_sub_le_of_condDistrib`,
  `limsup_integral_norm_le_of_condDistrib`).
- **Non-vacuity and sharpness witnesses**: concrete quadratic-bilinear Dirac performative saddle
  games on `WithLp 2 (ℝ × ℝ)` witnessing strict contraction (`ε > 0`, `ε * L < μ`, `ϱ < 1`) and
  boundary failure at `ε * L = μ`.

## Main declarations

- `Performative.norm_hilbertProjection_sub_smul_le_of_stepsize`,
  `Performative.performativeContractionFactor`, `Performative.performativeContractionFactor_def`,
  `Performative.performativeContractionFactor_nonneg`,
  `Performative.performativeContractionFactor_lt_one`,
  `Performative.norm_hilbertProjection_sub_smul_vector_le`,
  `Performative.norm_projectedPerformativeStep_sub_le`.
- `Performative.perturbedContraction_le_of_recurrence`,
  `Performative.bddAbove_range_of_perturbedContraction`,
  `Performative.limsup_le_of_perturbedContraction`,
  `Performative.integral_norm_succ_sub_le_of_condDistrib`,
  `Performative.limsup_integral_norm_le_of_condDistrib`.
- `Performative.exists_performativeSaddle_contraction_witness`,
  `Performative.exists_performativeSaddle_nonunique_threshold_witness`.

## References

* Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems*,
  arXiv:2403.03847 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Performative

/-! ### Arbitrary-stepsize projected contraction and performative contraction factor -/

section ContractionAndStepsize

/-- **Arbitrary-stepsize projected contraction**: if `G` is `α`-strongly monotone and
`L`-Lipschitz (`0 ≤ L`) on a nonempty complete convex set `K`, `0 ≤ η`, and
`0 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2`, then `x ↦ hilbertProjection K (x - η • G x)` has
Lipschitz factor `Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2)` on `K`. -/
theorem norm_hilbertProjection_sub_smul_le_of_stepsize {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {G : E → E} {α L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hrho : 0 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv (x - η • G x) -
        GameTheory.hilbertProjection K hne hcomp hconv (y - η • G y)‖ ≤
      Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2) * ‖x - y‖ := by
  set d := ‖GameTheory.hilbertProjection K hne hcomp hconv (x - η • G x) -
      GameTheory.hilbertProjection K hne hcomp hconv (y - η • G y)‖
  have hd_le : d ≤ ‖(x - y) - η • (G x - G y)‖ := by
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
      (x - η • G x) (y - η • G y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    rwa [show (x - η • G x) - (y - η • G y) = (x - y) - η • (G x - G y) by rw [smul_sub]; abel]
      at h1
  have hG_sq : ‖G x - G y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    have h0 := norm_nonneg (G x - G y); have h1 := hlip x hx y hy
    have hL0 : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _); nlinarith
  have hd_sq : d ^ 2 ≤ (1 - 2 * η * α + η ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
    have h1 : d ^ 2 ≤ ‖(x - y) - η • (G x - G y)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    have hexp : ‖(x - y) - η • (G x - G y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * (η * ⟪G x - G y, x - y⟫_ℝ) + η ^ 2 * ‖G x - G y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y), norm_smul,
        Real.norm_of_nonneg hη, mul_pow]
    have hstr := hstrong x hx y hy; nlinarith [sq_nonneg η]
  have hsq : d ^ 2 ≤ (Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrho]; exact hd_sq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Performative primal–dual contraction factor
`Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * L`. -/
@[expose] noncomputable def performativeContractionFactor (μ L ε η : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * L

/-- Definitional unfolding of `performativeContractionFactor`. -/
theorem performativeContractionFactor_def (μ L ε η : ℝ) :
    performativeContractionFactor μ L ε η =
      Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * L := rfl

/-- Nonnegativity of `performativeContractionFactor` whenever `0 ≤ ε`, `0 ≤ L`, and `0 ≤ η`. -/
theorem performativeContractionFactor_nonneg {μ L ε η : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hη : 0 ≤ η) : 0 ≤ performativeContractionFactor μ L ε η :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hη hε) hL)

/-- **Stepsize regime ensuring strict performative contraction**: whenever `0 < μ ≤ L`, `0 ≤ ε`,
`ε * L < μ`, and `0 < η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2))`, the radical
`1 - 2 * η * μ + η ^ 2 * L ^ 2` is nonnegative, `0 < 1 - ε ^ 2`, and
`0 ≤ performativeContractionFactor μ L ε η < 1`. -/
theorem performativeContractionFactor_lt_one {μ L ε η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hε : 0 ≤ ε) (hcontract : ε * L < μ)
    (hη_pos : 0 < η) (hη_lt : η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2))) :
    0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2 ∧ 0 < 1 - ε ^ 2 ∧
      0 ≤ performativeContractionFactor μ L ε η ∧ performativeContractionFactor μ L ε η < 1 := by
  have hL_pos : 0 < L := hμ.trans_le hμL
  have hε_lt : ε < 1 := (mul_lt_iff_lt_one_left hL_pos).mp (hcontract.trans_le hμL)
  have h1ε_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hdisc : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2 := by
    have hLμ : 0 ≤ L ^ 2 - μ ^ 2 := by nlinarith
    rw [show 1 - 2 * η * μ + η ^ 2 * L ^ 2 = (1 - η * μ) ^ 2 + η ^ 2 * (L ^ 2 - μ ^ 2) by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hLμ)
  have hmul_lt : η * (L ^ 2 * (1 - ε ^ 2)) < 2 * (μ - ε * L) :=
    (lt_div_iff₀ (mul_pos (sq_pos_of_pos hL_pos) h1ε_pos)).mp hη_lt
  have h1_sub_pos : 0 < 1 - η * ε * L := by
    have h1 : (L * (1 - ε)) * (η * L * (1 + ε)) < (L * (1 - ε)) * 2 := by linarith
    have hηL : η * L * (1 + ε) < 2 :=
      lt_of_mul_lt_mul_left h1 (mul_pos hL_pos (sub_pos.mpr hε_lt)).le
    have hprod : 0 < (1 + ε) * (1 - η * ε * L) := by
      calc 0 < 1 - ε := sub_pos.mpr hε_lt
        _ = 1 + ε - 2 * ε := by ring
        _ ≤ 1 + ε - ε * (η * L * (1 + ε)) := by
            have := mul_le_mul_of_nonneg_left hηL.le hε; linarith
        _ = (1 + ε) * (1 - η * ε * L) := by ring
    exact pos_of_mul_pos_right hprod (by linarith)
  have hsq_lt : 1 - 2 * η * μ + η ^ 2 * L ^ 2 < (1 - η * ε * L) ^ 2 := by
    have hpos : 0 < η * (2 * (μ - ε * L) - η * (L ^ 2 * (1 - ε ^ 2))) :=
      mul_pos hη_pos (sub_pos.mpr hmul_lt)
    linarith [show (1 - η * ε * L) ^ 2 - (1 - 2 * η * μ + η ^ 2 * L ^ 2) =
      η * (2 * (μ - ε * L) - η * (L ^ 2 * (1 - ε ^ 2))) by ring]
  refine ⟨hdisc, h1ε_pos, performativeContractionFactor_nonneg hL_pos.le hε hη_pos.le, ?_⟩
  rw [performativeContractionFactor_def]
  linarith [(Real.sqrt_lt' h1_sub_pos).mpr hsq_lt]

section PerformativeStep

variable {E₁ E₂ Z : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace Z] [PseudoMetricSpace Z]

/-- One-step projected contraction bound with an arbitrary gradient vector `v` against the exact
performative gradient `∫ z, ψ p z ∂(D p.fst)`. -/
theorem norm_hilbertProjection_sub_smul_vector_le {X : Set E₁} {Y : Set E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsComplete X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {D : E₁ → Measure Z} {ε μ L Lz η : ℝ}
    {ψ : WithLp 2 (E₁ × E₂) → Z → WithLp 2 (E₁ × E₂)} {pBar p v : WithLp 2 (E₁ × E₂)}
    (hL : 0 ≤ L) (hLz : 0 ≤ Lz) (hη : 0 ≤ η) (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2)
    (hD : IsEpsilonSensitive D ε)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (fun q ↦ ∫ z, ψ q z ∂(D pBar.fst)))
    (hLip_p : ∀ q₁ ∈ Optimization.prodSetLp X Y, ∀ q₂ ∈ Optimization.prodSetLp X Y,
      ‖(∫ z, ψ q₁ z ∂(D pBar.fst)) - (∫ z, ψ q₂ z ∂(D pBar.fst))‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_z : ∀ z₁ z₂ : Z, ‖ψ p z₁ - ψ p z₂‖ ≤ Lz * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint_Dp : Integrable (ψ p) (D p.fst)) (hint_DpBar : Integrable (ψ p) (D pBar.fst))
    (hpBar_vi : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun q ↦ ∫ z, ψ q z ∂(D pBar.fst)) pBar) (hp : p ∈ Optimization.prodSetLp X Y) :
    ‖GameTheory.hilbertProjection (Optimization.prodSetLp X Y)
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp hY_comp)
        (Optimization.convex_prodSetLp hX_conv hY_conv) (p - η • v) - pBar‖ ≤
      (Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * Lz) * ‖p - pBar‖ +
        η * ‖v - ∫ z, ψ p z ∂(D p.fst)‖ := by
  let K := Optimization.prodSetLp X Y
  let proj := GameTheory.hilbertProjection K (Optimization.nonempty_prodSetLp hX_ne hY_ne)
    (Optimization.isComplete_prodSetLp hX_comp hY_comp)
    (Optimization.convex_prodSetLp hX_conv hY_conv)
  let G_star : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) := fun q ↦ ∫ z, ψ q z ∂(D pBar.fst)
  have hpBar_fix : proj (pBar - η • G_star pBar) = pBar := by
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simpa only [zero_smul, sub_zero] using GameTheory.hilbertProjection_eq_self _ _ _ hpBar_vi.mem
    · exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp hY_comp)
        (Optimization.convex_prodSetLp hX_conv hY_conv) hη_pos).mp hpBar_vi
  have h1 : ‖proj (p - η • v) - proj (p - η • G_star p)‖ ≤
      η * ‖v - ∫ z, ψ p z ∂(D p.fst)‖ + η * (Lz * ε * ‖p - pBar‖) := by
    have hlip_proj := (GameTheory.lipschitzWith_one_hilbertProjection K
      (Optimization.nonempty_prodSetLp hX_ne hY_ne)
      (Optimization.isComplete_prodSetLp hX_comp hY_comp)
      (Optimization.convex_prodSetLp hX_conv hY_conv)).dist_le_mul (p - η • v) (p - η • G_star p)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip_proj
    have hkr :=
      norm_integral_sub_integral_le_of_isEpsilonSensitive hD hLz hLip_z hd hint_Dp hint_DpBar
    have hdist : dist p.fst pBar.fst ≤ ‖p - pBar‖ := by
      simpa only [dist_eq_norm] using WithLp.dist_fst_le p pBar
    have hshift : ‖∫ z, ψ p z ∂(D p.fst) - G_star p‖ ≤ Lz * ε * ‖p - pBar‖ :=
      hkr.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hLz hD.nonneg))
    have htri : ‖v - G_star p‖ ≤ ‖v - ∫ z, ψ p z ∂(D p.fst)‖ + Lz * ε * ‖p - pBar‖ := by
      have hle := norm_add_le (v - ∫ z, ψ p z ∂(D p.fst)) (∫ z, ψ p z ∂(D p.fst) - G_star p)
      rw [show (v - ∫ z, ψ p z ∂(D p.fst)) + (∫ z, ψ p z ∂(D p.fst) - G_star p) = v - G_star p by
        abel] at hle; linarith
    have hdiff : ‖(p - η • v) - (p - η • G_star p)‖ = η * ‖v - G_star p‖ := by
      rw [show (p - η • v) - (p - η • G_star p) = -η • (v - G_star p) by
          rw [neg_smul, smul_sub]; abel,
        norm_smul, norm_neg, Real.norm_of_nonneg hη]
    nlinarith
  have h2 : ‖proj (p - η • G_star p) - pBar‖ ≤
      Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) * ‖p - pBar‖ := by
    nth_rw 1 [← hpBar_fix]
    exact norm_hilbertProjection_sub_smul_le_of_stepsize
      (Optimization.nonempty_prodSetLp hX_ne hY_ne)
      (Optimization.isComplete_prodSetLp hX_comp hY_comp)
      (Optimization.convex_prodSetLp hX_conv hY_conv) hL hη hrho hstrong
      hLip_p hp hpBar_vi.mem
  have htri2 := norm_add_le (proj (p - η • v) - proj (p - η • G_star p))
    (proj (p - η • G_star p) - pBar)
  rw [show (proj (p - η • v) - proj (p - η • G_star p)) + (proj (p - η • G_star p) - pBar) =
      proj (p - η • v) - pBar by abel] at htri2
  linarith [show η * (Lz * ε * ‖p - pBar‖) = (η * ε * Lz) * ‖p - pBar‖ by ring]

/-- **One-step deterministic/misspecified projected performative contraction**: if `ν` satisfies
`TauCeti.wassersteinEDist 1 ν (D p.fst) ≤ ENNReal.ofReal B` (`0 ≤ B`), then
`‖proj (p - η • ∫ z, ψ p z ∂ν) - pBar‖ ≤
(Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * Lz) * ‖p - pBar‖ + η * Lz * B`. -/
theorem norm_projectedPerformativeStep_sub_le {X : Set E₁} {Y : Set E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsComplete X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {D : E₁ → Measure Z} {ν : Measure Z} {ε μ L Lz η B : ℝ}
    {ψ : WithLp 2 (E₁ × E₂) → Z → WithLp 2 (E₁ × E₂)} {pBar p : WithLp 2 (E₁ × E₂)}
    (hL : 0 ≤ L) (hLz : 0 ≤ Lz) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2) (hD : IsEpsilonSensitive D ε)
    (hW : TauCeti.wassersteinEDist 1 ν (D p.fst) ≤ ENNReal.ofReal B)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (fun q ↦ ∫ z, ψ q z ∂(D pBar.fst)))
    (hLip_p : ∀ q₁ ∈ Optimization.prodSetLp X Y, ∀ q₂ ∈ Optimization.prodSetLp X Y,
      ‖(∫ z, ψ q₁ z ∂(D pBar.fst)) - (∫ z, ψ q₂ z ∂(D pBar.fst))‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_z : ∀ z₁ z₂ : Z, ‖ψ p z₁ - ψ p z₂‖ ≤ Lz * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint_ν : Integrable (ψ p) ν) (hint_Dp : Integrable (ψ p) (D p.fst))
    (hint_DpBar : Integrable (ψ p) (D pBar.fst))
    (hpBar_vi : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun q ↦ ∫ z, ψ q z ∂(D pBar.fst)) pBar) (hp : p ∈ Optimization.prodSetLp X Y) :
    ‖GameTheory.hilbertProjection (Optimization.prodSetLp X Y)
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp hY_comp)
        (Optimization.convex_prodSetLp hX_conv hY_conv)
        (p - η • ∫ z, ψ p z ∂ν) - pBar‖ ≤
      (Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * Lz) * ‖p - pBar‖ + η * Lz * B := by
  have hvec := norm_hilbertProjection_sub_smul_vector_le hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
    hL hLz hη hrho hD hstrong hLip_p hLip_z hd hint_Dp hint_DpBar hpBar_vi hp (v := ∫ z, ψ p z ∂ν)
  have hms :=
    norm_integral_sub_integral_le_of_wassersteinEDist_le hLz hB hLip_z hint_ν hint_Dp hd hW
  have hηms : η * ‖∫ z, ψ p z ∂ν - ∫ z, ψ p z ∂(D p.fst)‖ ≤ η * Lz * B := by nlinarith
  linarith

end PerformativeStep

end ContractionAndStepsize

/-! ### Perturbed geometric recurrences and stochastic disintegration bridge -/

section PerturbedRecurrencesAndStochastic

/-- Explicit geometric upper bound for any sequence satisfying `u (k + 1) ≤ ϱ * u k + c` with
`0 ≤ ϱ < 1` and `0 ≤ c`. -/
theorem perturbedContraction_le_of_recurrence {ϱ c : ℝ} {u : ℕ → ℝ}
    (hϱ₀ : 0 ≤ ϱ) (hϱ₁ : ϱ < 1) (hc : 0 ≤ c) (hu : ∀ k : ℕ, u (k + 1) ≤ ϱ * u k + c) :
    ∀ k : ℕ, u k ≤ ϱ ^ k * u 0 + c / (1 - ϱ) := by
  have hsum : ∀ k : ℕ, u k ≤ ϱ ^ k * u 0 + c * ∑ i ∈ Finset.range k, ϱ ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc u (k + 1) ≤ ϱ * u k + c := hu k
        _ ≤ ϱ * (ϱ ^ k * u 0 + c * ∑ i ∈ Finset.range k, ϱ ^ i) + c := by gcongr
        _ = ϱ ^ (k + 1) * u 0 + c * (ϱ * ∑ i ∈ Finset.range k, ϱ ^ i + 1) := by ring
        _ = ϱ ^ (k + 1) * u 0 + c * ∑ i ∈ Finset.range (k + 1), ϱ ^ i := by
          rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ']
  intro k
  have h1ϱ : 0 < 1 - ϱ := sub_pos.mpr hϱ₁
  have hgeom : ∑ i ∈ Finset.range k, ϱ ^ i ≤ 1 / (1 - ϱ) := by
    rw [le_div_iff₀' h1ϱ, mul_comm, geom_sum_mul_neg ϱ k]
    linarith [pow_nonneg hϱ₀ k]
  calc u k ≤ ϱ ^ k * u 0 + c * ∑ i ∈ Finset.range k, ϱ ^ i := hsum k
    _ ≤ ϱ ^ k * u 0 + c * (1 / (1 - ϱ)) := by gcongr
    _ = ϱ ^ k * u 0 + c / (1 - ϱ) := by ring

/-- Boundedness above of `Set.range u` for a nonnegative perturbed contraction sequence. -/
theorem bddAbove_range_of_perturbedContraction {ϱ c : ℝ} {u : ℕ → ℝ}
    (hϱ₀ : 0 ≤ ϱ) (hϱ₁ : ϱ < 1) (hc : 0 ≤ c) (hu₀ : 0 ≤ u 0)
    (hu : ∀ k : ℕ, u (k + 1) ≤ ϱ * u k + c) : BddAbove (Set.range u) := by
  refine ⟨u 0 + c / (1 - ϱ), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle := perturbedContraction_le_of_recurrence hϱ₀ hϱ₁ hc hu k
  have hpow : ϱ ^ k ≤ 1 := pow_le_one₀ hϱ₀ hϱ₁.le
  nlinarith

/-- **Asymptotic `limsup` bound for perturbed contractions**: if `0 ≤ ϱ < 1`, `0 ≤ c`,
`∀ k, 0 ≤ u k`, and `∀ k, u (k + 1) ≤ ϱ * u k + c`, then `BddAbove (Set.range u)` and
`Filter.limsup u Filter.atTop ≤ c / (1 - ϱ)`. -/
theorem limsup_le_of_perturbedContraction {ϱ c : ℝ} {u : ℕ → ℝ}
    (hϱ₀ : 0 ≤ ϱ) (hϱ₁ : ϱ < 1) (hc : 0 ≤ c) (hu_nn : ∀ k : ℕ, 0 ≤ u k)
    (hu : ∀ k : ℕ, u (k + 1) ≤ ϱ * u k + c) :
    BddAbove (Set.range u) ∧ Filter.limsup u Filter.atTop ≤ c / (1 - ϱ) := by
  have hbdd := bddAbove_range_of_perturbedContraction hϱ₀ hϱ₁ hc (hu_nn 0) hu
  refine ⟨hbdd, ?_⟩
  let v : ℕ → ℝ := fun k ↦ ϱ ^ k * u 0 + c / (1 - ϱ)
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ ϱ ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hϱ₀ hϱ₁
  have hv_lim : Filter.Tendsto v Filter.atTop (𝓝 (c / (1 - ϱ))) := by
    simpa only [v, zero_mul, zero_add] using (hpow_lim.mul_const (u 0)).add_const (c / (1 - ϱ))
  have hle : u ≤ᶠ[Filter.atTop] v :=
    Filter.Eventually.of_forall (perturbedContraction_le_of_recurrence hϱ₀ hϱ₁ hc hu)
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨0, fun b hb ↦ let ⟨k, hk⟩ := eventually_atTop.mp hb; (hu_nn k).trans (hk k le_rfl)⟩
  exact (Filter.limsup_le_limsup hle hu_cobdd hv_lim.isBoundedUnder_le).trans_eq hv_lim.limsup_eq

section StochasticDisintegration

variable {E₁ E₂ Z Ω : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace E₂]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [PseudoMetricSpace Z]
  [MeasurableSpace Ω]

/-- **Stochastic disintegration one-step convergence bound**: on a probability space `(Ω, mΩ, P)`
where the regular conditional distribution `ProbabilityTheory.condDistrib (z k) (p k) P (p k ω)`
equals `D (p k ω).fst` almost surely and the conditional `L¹` oracle deviation against
`∫ z', ψ q z' ∂(D q.fst)` is bounded by `σ_tot`, the expected distance to `pBar` satisfies
`∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤ ϱ * ∫ ω, ‖p k ω - pBar‖ ∂P + η * σ_tot`. -/
theorem integral_norm_succ_sub_le_of_condDistrib
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Set E₁} {Y : Set E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsComplete X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {D : E₁ → Measure Z} {ε μ L Lz η σ_tot : ℝ}
    {ψ gStoch : WithLp 2 (E₁ × E₂) → Z → WithLp 2 (E₁ × E₂)}
    {pBar : WithLp 2 (E₁ × E₂)} {p : ℕ → Ω → WithLp 2 (E₁ × E₂)} {z : ℕ → Ω → Z} {k : ℕ}
    (hL : 0 ≤ L) (hLz : 0 ≤ Lz) (hη : 0 ≤ η) (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2)
    (hD : IsEpsilonSensitive D ε)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (fun q ↦ ∫ z', ψ q z' ∂(D pBar.fst)))
    (hLip_p : ∀ q₁ ∈ Optimization.prodSetLp X Y, ∀ q₂ ∈ Optimization.prodSetLp X Y,
      ‖(∫ z', ψ q₁ z' ∂(D pBar.fst)) - (∫ z', ψ q₂ z' ∂(D pBar.fst))‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_z : ∀ q ∈ Optimization.prodSetLp X Y, ∀ z₁ z₂ : Z, ‖ψ q z₁ - ψ q z₂‖ ≤ Lz * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint_Dp : ∀ q ∈ Optimization.prodSetLp X Y, Integrable (ψ q) (D q.fst))
    (hint_DpBar : ∀ q ∈ Optimization.prodSetLp X Y, Integrable (ψ q) (D pBar.fst))
    (hpBar_vi : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun q ↦ ∫ z', ψ q z' ∂(D pBar.fst)) pBar)
    (hp_mem : ∀ᵐ ω ∂P, p k ω ∈ Optimization.prodSetLp X Y)
    (hstep : ∀ᵐ ω ∂P, p (k + 1) ω =
      GameTheory.hilbertProjection (Optimization.prodSetLp X Y)
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp hY_comp)
        (Optimization.convex_prodSetLp hX_conv hY_conv)
        (p k ω - η • gStoch (p k ω) (z k ω)))
    (hp_meas : Measurable (p k)) (hz_meas : AEMeasurable (z k) P)
    (hcond : ∀ᵐ ω ∂P, ProbabilityTheory.condDistrib (z k) (p k) P (p k ω) = D (p k ω).fst)
    (hnoise_meas : AEStronglyMeasurable (fun qz : WithLp 2 (E₁ × E₂) × Z ↦
        ‖gStoch qz.1 qz.2 - ∫ z', ψ qz.1 z' ∂(D qz.1.fst)‖) (P.map fun ω ↦ (p k ω, z k ω)))
    (hnoise_int : Integrable
      (fun ω ↦ ‖gStoch (p k ω) (z k ω) - ∫ z', ψ (p k ω) z' ∂(D (p k ω).fst)‖) P)
    (hp_int_next : Integrable (fun ω ↦ ‖p (k + 1) ω - pBar‖) P)
    (hp_int_curr : Integrable (fun ω ↦ ‖p k ω - pBar‖) P)
    (hdev : ∀ q ∈ Optimization.prodSetLp X Y,
      ∫ z', ‖gStoch q z' - ∫ z'', ψ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤ σ_tot) :
    ∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤
      (Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * Lz) *
        ∫ ω, ‖p k ω - pBar‖ ∂P + η * σ_tot := by
  let ϱ := Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) + η * ε * Lz
  let err : Ω → ℝ := fun ω ↦ ‖gStoch (p k ω) (z k ω) - ∫ z', ψ (p k ω) z' ∂(D (p k ω).fst)‖
  have hae_bound : ∀ᵐ ω ∂P, ‖p (k + 1) ω - pBar‖ ≤ ϱ * ‖p k ω - pBar‖ + η * err ω := by
    filter_upwards [hp_mem, hstep] with ω hω_mem hω_step
    rw [hω_step]
    exact norm_hilbertProjection_sub_smul_vector_le hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
      hL hLz hη hrho hD hstrong hLip_p (hLip_z (p k ω) hω_mem) hd
      (hint_Dp (p k ω) hω_mem) (hint_DpBar (p k ω) hω_mem) hpBar_vi hω_mem
  have hint_rhs : Integrable (fun ω ↦ ϱ * ‖p k ω - pBar‖ + η * err ω) P :=
    (hp_int_curr.const_mul ϱ).add (hnoise_int.const_mul η)
  have hmono := integral_mono_ae hp_int_next hint_rhs hae_bound
  rw [integral_add (hp_int_curr.const_mul ϱ) (hnoise_int.const_mul η),
    integral_const_mul, integral_const_mul] at hmono
  let f : WithLp 2 (E₁ × E₂) × Z → ℝ := fun qz ↦
    ‖gStoch qz.1 qz.2 - ∫ z', ψ qz.1 z' ∂(D qz.1.fst)‖
  have hdisint := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib₀
    hp_meas hz_meas hnoise_meas hnoise_int
  have hce_le : P[err | MeasurableSpace.comap (p k) inferInstance] ≤ᵐ[P] fun _ ↦ σ_tot := by
    filter_upwards [hdisint, hcond, hp_mem] with ω hω_ce hω_cd hω_mem
    change P[fun a ↦ f (p k a, z k a) | MeasurableSpace.comap (p k) inferInstance] ω ≤ σ_tot
    rw [hω_ce, hω_cd]
    exact hdev (p k ω) hω_mem
  have herr_le : ∫ ω, err ω ∂P ≤ σ_tot := by
    rw [← integral_condExp hp_meas.comap_le]
    calc ∫ ω, (P[err | MeasurableSpace.comap (p k) inferInstance]) ω ∂P
        ≤ ∫ _ω, σ_tot ∂P := integral_mono_ae integrable_condExp (integrable_const σ_tot) hce_le
      _ = σ_tot := by rw [integral_const, probReal_univ, one_smul]
  have hηerr : η * ∫ ω, err ω ∂P ≤ η * σ_tot := mul_le_mul_of_nonneg_left herr_le hη
  linarith

/-- **Asymptotic stochastic convergence bound** combining `integral_norm_succ_sub_le_of_condDistrib`
and `limsup_le_of_perturbedContraction`. -/
theorem limsup_integral_norm_le_of_condDistrib
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Set E₁} {Y : Set E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsComplete X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsComplete Y) (hY_conv : Convex ℝ Y)
    {D : E₁ → Measure Z} {ε μ L η σ_tot : ℝ}
    {ψ gStoch : WithLp 2 (E₁ × E₂) → Z → WithLp 2 (E₁ × E₂)}
    {pBar : WithLp 2 (E₁ × E₂)} {p : ℕ → Ω → WithLp 2 (E₁ × E₂)} {z : ℕ → Ω → Z}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ_tot) (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2)
    (hϱ_lt : performativeContractionFactor μ L ε η < 1) (hD : IsEpsilonSensitive D ε)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (fun q ↦ ∫ z', ψ q z' ∂(D pBar.fst)))
    (hLip_p : ∀ q₁ ∈ Optimization.prodSetLp X Y, ∀ q₂ ∈ Optimization.prodSetLp X Y,
      ‖(∫ z', ψ q₁ z' ∂(D pBar.fst)) - (∫ z', ψ q₂ z' ∂(D pBar.fst))‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_z : ∀ q ∈ Optimization.prodSetLp X Y, ∀ z₁ z₂ : Z, ‖ψ q z₁ - ψ q z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint_Dp : ∀ q ∈ Optimization.prodSetLp X Y, Integrable (ψ q) (D q.fst))
    (hint_DpBar : ∀ q ∈ Optimization.prodSetLp X Y, Integrable (ψ q) (D pBar.fst))
    (hpBar_vi : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun q ↦ ∫ z', ψ q z' ∂(D pBar.fst)) pBar)
    (hp_mem : ∀ k : ℕ, ∀ᵐ ω ∂P, p k ω ∈ Optimization.prodSetLp X Y)
    (hstep : ∀ k : ℕ, ∀ᵐ ω ∂P, p (k + 1) ω =
      GameTheory.hilbertProjection (Optimization.prodSetLp X Y)
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp hY_comp)
        (Optimization.convex_prodSetLp hX_conv hY_conv)
        (p k ω - η • gStoch (p k ω) (z k ω)))
    (hp_meas : ∀ k : ℕ, Measurable (p k)) (hz_meas : ∀ k : ℕ, AEMeasurable (z k) P)
    (hcond : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ProbabilityTheory.condDistrib (z k) (p k) P (p k ω) = D (p k ω).fst)
    (hnoise_meas : ∀ k : ℕ, AEStronglyMeasurable (fun qz : WithLp 2 (E₁ × E₂) × Z ↦
        ‖gStoch qz.1 qz.2 - ∫ z', ψ qz.1 z' ∂(D qz.1.fst)‖) (P.map fun ω ↦ (p k ω, z k ω)))
    (hnoise_int : ∀ k : ℕ, Integrable
      (fun ω ↦ ‖gStoch (p k ω) (z k ω) - ∫ z', ψ (p k ω) z' ∂(D (p k ω).fst)‖) P)
    (hp_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖p k ω - pBar‖) P)
    (hdev : ∀ q ∈ Optimization.prodSetLp X Y,
      ∫ z', ‖gStoch q z' - ∫ z'', ψ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤ σ_tot) :
    (∀ k : ℕ, ∫ ω, ‖p k ω - pBar‖ ∂P ≤ performativeContractionFactor μ L ε η ^ k *
        ∫ ω, ‖p 0 ω - pBar‖ ∂P + (η * σ_tot) / (1 - performativeContractionFactor μ L ε η)) ∧
      Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≤
        (η * σ_tot) / (1 - performativeContractionFactor μ L ε η) := by
  have hϱ₀ := performativeContractionFactor_nonneg (μ := μ) hL hD.nonneg hη
  have hrec : ∀ k : ℕ, ∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤
      performativeContractionFactor μ L ε η * ∫ ω, ‖p k ω - pBar‖ ∂P + η * σ_tot := fun k ↦
    integral_norm_succ_sub_le_of_condDistrib hX_ne hX_comp hX_conv hY_ne hY_comp hY_conv
      hL hL hη hrho hD hstrong hLip_p hLip_z hd hint_Dp hint_DpBar hpBar_vi
      (hp_mem k) (hstep k) (hp_meas k) (hz_meas k) (hcond k) (hnoise_meas k)
      (hnoise_int k) (hp_int (k + 1)) (hp_int k) hdev
  exact ⟨perturbedContraction_le_of_recurrence hϱ₀ hϱ_lt (mul_nonneg hη hσ) hrec,
    (limsup_le_of_perturbedContraction hϱ₀ hϱ_lt (mul_nonneg hη hσ)
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hrec).2⟩

end StochasticDisintegration

end PerturbedRecurrencesAndStochastic

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_real_quad (a b c x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (innerSL ℝ (2 * a * x + b)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : 0 < |a| + 1))] with
    h hh
  have hh_lt : |h| < ε / (|a| + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hid : a * (x + h) ^ 2 + b * (x + h) + c - (a * x ^ 2 + b * x + c) -
      innerSL ℝ (2 * a * x + b) h = a * h ^ 2 := by
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  have ha : |a| * |h| ≤ ε := by
    have h1 : (|a| + 1) * |h| < ε := (lt_div_iff₀' (by positivity : 0 < |a| + 1)).mp hh_lt
    nlinarith [abs_nonneg h]
  calc |a| * |h| ^ 2 = (|a| * |h|) * |h| := by ring
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right ha (abs_nonneg h)

/-- **Positive non-vacuity witness** on `WithLp 2 (ℝ × ℝ)` with `ε = 1 / 2 > 0`, `μ = 2`,
`L = 3`, `ε * L < μ`, and stepsize `η = 1 / 10`: the shifted Dirac performative saddle game
admits the unique nonzero equilibrium `(-1 / 3, -1 / 6)` and a strict performative contraction
factor `performativeContractionFactor 2 3 (1 / 2) (1 / 10) < 1`. -/
theorem exists_performativeSaddle_contraction_witness :
    let X : Set ℝ := Set.Icc (-2) 2
    let Y : Set ℝ := Set.Icc (-2) 2
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac ((1 / 2 : ℝ) * x + 1)
    let Φ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ x ^ 2 - y ^ 2 + x * y + z * x
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * 3 < 2 ∧ IsEpsilonSensitive D (1 / 2) ∧
      performativeContractionFactor 2 3 (1 / 2) (1 / 10) < 1 ∧
      IsPerformativeSaddleEquilibrium X Y D Φ (-1 / 3) (-1 / 6) ∧
      ∃! p : WithLp 2 (ℝ × ℝ), IsPerformativeSaddleEquilibrium X Y D Φ p.fst p.snd := by
  intro X Y D Φ
  let gx : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ 2 * x + y + z
  let gy : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ -2 * y + x
  have hD : IsEpsilonSensitive D (1 / 2) := isEpsilonSensitive_dirac_iff.mpr
    ⟨by norm_num, fun x x' ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show ((1 / 2 : ℝ) * x + 1) - ((1 / 2 : ℝ) * x' + 1) = (1 / 2 : ℝ) * (x - x') by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]⟩
  have hcf := performativeContractionFactor_lt_one (μ := 2) (L := 3) (ε := 1 / 2) (η := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΦ_sc : ∀ z : ℝ, ∀ y ∈ Y, StrongConvexOn X 2 (fun x ↦ Φ x y z) := fun z y _ ↦
    ⟨convex_Icc _ _, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, Φ]
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; nlinarith [sq_nonneg (x₁ - x₂)]⟩
  have hΦ_scv : ∀ z : ℝ, ∀ x ∈ X, StrongConcaveOn Y 2 (fun y ↦ Φ x y z) := fun z x _ ↦ by
    have hsc : StrongConvexOn Y 2 (fun y ↦ -Φ x y z) :=
      ⟨convex_Icc _ _, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, Φ]
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq; nlinarith [sq_nonneg (y₁ - y₂)]⟩
    have hneg : StrongConcaveOn Y 2 (-fun y ↦ -Φ x y z) := UniformConvexOn.neg hsc
    rwa [← (funext fun y ↦ neg_neg _ : (-fun y ↦ -Φ x y z) = fun y ↦ Φ x y z)]
  have hderiv_x : ∀ x₀ x y : ℝ, HasFDerivAt (fun x' ↦ ∫ z, Φ x' y z ∂(D x₀))
      (innerSL ℝ (∫ z, gx x y z ∂(D x₀))) x := fun x₀ x y ↦ by
    rw [show (fun x' ↦ ∫ z, Φ x' y z ∂(D x₀)) =
        fun x' ↦ 1 * x' ^ 2 + (y + ((1 / 2 : ℝ) * x₀ + 1)) * x' + (-y ^ 2) by
          ext x'; simp only [D, Φ, integral_dirac]; ring,
      show (∫ z, gx x y z ∂(D x₀)) = 2 * 1 * x + (y + ((1 / 2 : ℝ) * x₀ + 1)) by
        simp only [D, gx, integral_dirac]; ring]
    exact hasFDerivAt_real_quad 1 (y + ((1 / 2 : ℝ) * x₀ + 1)) (-y ^ 2) x
  have hderiv_y : ∀ x₀ x y : ℝ, HasFDerivAt (fun y' ↦ ∫ z, Φ x y' z ∂(D x₀))
      (innerSL ℝ (∫ z, gy x y z ∂(D x₀))) y := fun x₀ x y ↦ by
    rw [show (fun y' ↦ ∫ z, Φ x y' z ∂(D x₀)) =
        fun y' ↦ (-1) * y' ^ 2 + x * y' + (x ^ 2 + ((1 / 2 : ℝ) * x₀ + 1) * x) by
          ext y'; simp only [D, Φ, integral_dirac]; ring,
      show (∫ z, gy x y z ∂(D x₀)) = 2 * (-1) * y + x by
        simp only [D, gy, integral_dirac]; ring]
    exact hasFDerivAt_real_quad (-1) x (x ^ 2 + ((1 / 2 : ℝ) * x₀ + 1) * x) y
  have hLip_p : ∀ z : ℝ, ∀ p₁ ∈ Optimization.prodSetLp X Y, ∀ p₂ ∈ Optimization.prodSetLp X Y,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₁ -
        Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₂‖ ≤
        3 * ‖p₁ - p₂‖ :=
    fun z p₁ _ p₂ _ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [Optimization.norm_saddleGradOp_sub_sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, gx, gy, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (p₁.fst - p₂.fst), sq_nonneg (p₁.snd - p₂.snd)]
  have hLip_z : ∀ p ∈ Optimization.prodSetLp X Y, ∀ z₁ z₂ : ℝ,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z₁) (fun x y ↦ gy x y z₁) p -
        Optimization.saddleGradOp (fun x y ↦ gx x y z₂) (fun x y ↦ gy x y z₂) p‖ ≤
        3 * dist z₁ z₂ :=
    fun p _ z₁ z₂ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [Optimization.norm_saddleGradOp_sub_sq, Real.dist_eq, mul_pow, sq_abs]
      simp only [gx, gy, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z₁ - z₂)]
  have huniq := existsUnique_isPerformativeSaddleEquilibrium_of_stronglyMonotone
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc _ _) ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc _ _)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 3) hD hΦ_sc hΦ_scv
    (fun _ _ _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
    (fun _ _ _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
    (fun _ _ _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
    (fun x₀ _ x _ y _ ↦ hderiv_x x₀ x y) (fun x₀ _ x _ y _ ↦ hderiv_y x₀ x y)
    hLip_p hLip_z measurable_edist (by norm_num)
  have heqm : IsPerformativeSaddleEquilibrium X Y D Φ (-1 / 3) (-1 / 6) :=
    (isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone (D := D)
      (xBar := -1 / 3) (yBar := -1 / 6)
      ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc _ _) ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc _ _)
      (by norm_num : (0 : ℝ) < 2) hΦ_sc hΦ_scv (fun _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
      (fun _ _ _ _ ↦ integrable_dirac eNorm_lt_top) (fun _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
      (fun x _ y _ ↦ hderiv_x _ x y) (fun x _ y _ ↦ hderiv_y _ x y) hLip_p).mpr <| by
        rw [GameTheory.isVariationalInequalitySol_iff, Optimization.mem_prodSetLp_iff]
        refine ⟨⟨by norm_num [X], by norm_num [Y]⟩, fun q _ ↦ ?_⟩
        have hzero : (∫ z, Optimization.saddleGradOp
            (fun x y ↦ gx x y z) (fun x y ↦ gy x y z)
            (WithLp.toLp 2 (-1 / 3, -1 / 6)) ∂(D (-1 / 3))) = 0 := by
          rw [integral_saddleGradOp_eq
            (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, gx, gy, integral_dirac]
          apply WithLp.ofLp_injective 2; ext <;> norm_num
        rw [hzero, inner_zero_left]
  exact ⟨by norm_num, by norm_num, hD, hcf.2.2.2, heqm, huniq⟩

/-- **Boundary sharpness witness at `ε * L = μ`**: on `[-1, 1] × [-1, 1]` with `μ = 1`, `L = 1`,
`ε = 1` (`ε * L = μ`), `(0, 0)` and `(1, 0)` are distinct performative saddle-point equilibria and
`1 ≤ performativeContractionFactor 1 1 1 η` for every `η ≥ 0`, proving that `ε * L < μ` cannot be
weakened to `ε * L ≤ μ`. -/
theorem exists_performativeSaddle_nonunique_threshold_witness :
    let X : Set ℝ := Set.Icc (-1) 1
    let Y : Set ℝ := Set.Icc (-1) 1
    let D : ℝ → Measure ℝ := Measure.dirac
    let Φ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2 - z * x
    IsEpsilonSensitive D 1 ∧ IsPerformativeSaddleEquilibrium X Y D Φ 0 0 ∧
      IsPerformativeSaddleEquilibrium X Y D Φ 1 0 ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ performativeContractionFactor 1 1 1 η) := by
  intro X Y D Φ
  have heqm : ∀ xBar ∈ X, IsPerformativeSaddleEquilibrium X Y D Φ xBar 0 := fun xBar hxBar ↦ by
    rw [isPerformativeSaddleEquilibrium_iff]
    refine ⟨hxBar, by norm_num [Y], fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · have hsup : ∀ x' : ℝ,
          sSup ((fun y ↦ ∫ z, Φ x' y z ∂(D xBar)) '' Y) = (1 / 2 : ℝ) * x' ^ 2 - xBar * x' := by
        intro x'
        rw [show (fun y ↦ ∫ z, Φ x' y z ∂(D xBar)) =
            fun y ↦ (1 / 2 : ℝ) * x' ^ 2 - (1 / 2 : ℝ) * y ^ 2 - xBar * x' by ext y; simp [D, Φ]]
        refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num [Y]⟩) ?_)
          (le_csSup ⟨(1 / 2 : ℝ) * x' ^ 2 - xBar * x', ?_⟩ ⟨0, by norm_num [Y], by ring⟩)
        · rintro _ ⟨y, _, rfl⟩; nlinarith [sq_nonneg y]
        · rintro _ ⟨y, _, rfl⟩; nlinarith [sq_nonneg y]
      change sSup ((fun y ↦ ∫ z, Φ xBar y z ∂(D xBar)) '' Y) ≤
        sSup ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y)
      rw [hsup xBar, hsup x]; nlinarith [sq_nonneg (x - xBar)]
    · have hinf : ∀ y' : ℝ, sInf ((fun x ↦ ∫ z, Φ x y' z ∂(D xBar)) '' X) =
            -(1 / 2 : ℝ) * xBar ^ 2 - (1 / 2 : ℝ) * y' ^ 2 := by
        intro y'
        rw [show (fun x ↦ ∫ z, Φ x y' z ∂(D xBar)) =
            fun x ↦ (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y' ^ 2 - xBar * x by ext x; simp [D, Φ]]
        refine le_antisymm (csInf_le ⟨-(1 / 2 : ℝ) * xBar ^ 2 - (1 / 2 : ℝ) * y' ^ 2, ?_⟩
            ⟨xBar, hxBar, by ring⟩) (le_csInf (Set.Nonempty.image _ ⟨0, by norm_num [X]⟩) ?_)
        · rintro _ ⟨x, _, rfl⟩; nlinarith [sq_nonneg (x - xBar)]
        · rintro _ ⟨x, _, rfl⟩; nlinarith [sq_nonneg (x - xBar)]
      change sInf ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X) ≤
        sInf ((fun x ↦ ∫ z, Φ x 0 z ∂(D xBar)) '' X)
      rw [hinf y, hinf 0]; nlinarith [sq_nonneg y]
  refine ⟨isEpsilonSensitive_dirac_iff.mpr ⟨zero_le_one, fun _ _ ↦ by rw [one_mul]⟩,
    heqm 0 (by norm_num [X]), heqm 1 (by norm_num [X]), fun η _ ↦ ?_⟩
  rw [performativeContractionFactor_def,
    show 1 - 2 * η * 1 + η ^ 2 * 1 ^ 2 = (1 - η) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, mul_one, mul_one]
  linarith [le_abs_self (1 - η)]

end Witnesses

end Performative
