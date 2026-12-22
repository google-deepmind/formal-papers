module

public import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov

import PaperLib.Analysis.Spectral.TransferCocycle.Convexity

/-!
# Strip-Conjugacy Invariance and Subcriticality of Almost Reducible Analytic Cocycles

This module defines $1$-periodic and $2$-periodic ($\mathrm{PSL}(2, \mathbb{C})$-lifted)
holomorphic strip conjugacies (`IsStripConjugacy`, `conjugateCocycle`) and almost reducibility
(`IsAlmostReducibleOn`, `IsAlmostReducible`), proves exact invariance of analyticity, uniform
hyperbolicity, the complexified Lyapunov exponent, and Avila's acceleration under strip
conjugacies, and establishes the hyperbolicity criterion and subcriticality theorem for almost
reducible analytic $\mathrm{SL}(2, \mathbb{C})$ cocycles:

- Exact invariance under `IsStripConjugacy`: `conjugateCocycle α B A` is analytic and
  $1$-periodic on $S_\eta$, preserves `IsUniformlyHyperbolic`, and leaves both
  `complexifiedLyapunov` and `acceleration` invariant on $(-\eta, \eta)$.
- Spectral-radius dichotomy for `IsAlmostReducibleOn δ₀ η α A A_star`: uniform hyperbolicity holds
  if and only if `1 < sl2SpectralRadius A_star` (equivalently $\mathrm{tr}(A_*) \notin [-2, 2]$).
- Subcriticality of non-uniformly-hyperbolic almost reducible cocycles:
  `sl2SpectralRadius A_star = 1`, `complexifiedLyapunov α A ε = 0` and `acceleration α A ε = 0` on
  $(-\eta, \eta)$, and `IsSubcritical δ₀ α A` whenever `HasRealSlice A` holds.
- Concrete nontrivial positive and negative separation witnesses (`constHyperbolicCocycle`,
  `constIdentityCocycle`, `not_isStripConjugacy_shear`).

## Main declarations

- `TransferCocycle.IsStripConjugacy`, `TransferCocycle.conjugateCocycle`,
  `TransferCocycle.IsAlmostReducibleOn`, `TransferCocycle.IsAlmostReducible`: holomorphic strip
  conjugacies, conjugated cocycles, and almost reducibility.
- `TransferCocycle.IsAnalyticCocycle.conjugateCocycle`,
  `TransferCocycle.IsStripConjugacy.isUniformlyHyperbolic_conjugateCocycle_iff`,
  `TransferCocycle.IsAnalyticCocycle.complexifiedLyapunov_conjugateCocycle`,
  `TransferCocycle.IsAnalyticCocycle.acceleration_conjugateCocycle`: invariance under holomorphic
  strip conjugacies.
- `TransferCocycle.IsAlmostReducibleOn.isUniformlyHyperbolic_iff_one_lt_sl2SpectralRadius`,
  `TransferCocycle.IsAlmostReducibleOn.isUniformlyHyperbolic_iff_trace`: spectral-radius and trace
  characterization of uniform hyperbolicity for almost reducible analytic cocycles.
- `TransferCocycle.IsAlmostReducibleOn.sl2SpectralRadius_eq_one_of_not_isUniformlyHyperbolic`,
  `TransferCocycle.IsAlmostReducibleOn.complexifiedLyapunov_eq_zero`,
  `TransferCocycle.IsAlmostReducibleOn.acceleration_eq_zero`,
  `TransferCocycle.IsAlmostReducibleOn.isSubcritical`,
  `TransferCocycle.IsAlmostReducible.isSubcritical`: vanishing complexified Lyapunov exponent and
  subcriticality of non-uniformly-hyperbolic almost reducible cocycles.
- `TransferCocycle.hyperbolicDiagSL2`, `TransferCocycle.constHyperbolicCocycle`,
  `TransferCocycle.constIdentityCocycle`,
  `TransferCocycle.not_isUniformlyHyperbolic_constIdentityCocycle`,
  `TransferCocycle.not_isAlmostReducibleOn_constHyperbolic_one`,
  `TransferCocycle.not_isStripConjugacy_shear`: concrete nontrivial positive and negative
  separation witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace TransferCocycle

/-! ### Holomorphic Strip Conjugacies and Almost Reducibility -/

section Definitions

/-- Holomorphic strip conjugacy $B : S_\eta \to \mathrm{SL}(2, \mathbb{C})$ ($\eta > 0$) satisfying
$B(z + 1) = \sigma B(z)$ on $S_\eta$ for a constant sign $\sigma \in \{+1, -1\}$. -/
def IsStripConjugacy (η : ℝ) (B : ℂ → SL2ℂ) : Prop :=
  0 < η ∧ DifferentiableOn ℂ (fun z ↦ (B z : Mat2ℂ)) (horizontalStrip η) ∧
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ horizontalStrip η, (B (z + 1) : Mat2ℂ) = σ • (B z : Mat2ℂ)

/-- Definitional equality for `IsStripConjugacy`. -/
lemma isStripConjugacy_def (η : ℝ) (B : ℂ → SL2ℂ) :
    IsStripConjugacy η B =
      (0 < η ∧ DifferentiableOn ℂ (fun z ↦ (B z : Mat2ℂ)) (horizontalStrip η) ∧
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          ∀ z ∈ horizontalStrip η, (B (z + 1) : Mat2ℂ) = σ • (B z : Mat2ℂ)) := rfl

/-- Unfolded characterization of `IsStripConjugacy η B`. -/
@[simp, grind =]
lemma isStripConjugacy_iff {η : ℝ} {B : ℂ → SL2ℂ} :
    IsStripConjugacy η B ↔
      0 < η ∧ DifferentiableOn ℂ (fun z ↦ (B z : Mat2ℂ)) (horizontalStrip η) ∧
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          ∀ z ∈ horizontalStrip η, (B (z + 1) : Mat2ℂ) = σ • (B z : Mat2ℂ) := Iff.rfl

/-- Conjugated cocycle $\widetilde{A}(z) = B(z + \alpha)^{-1} A(z) B(z)$. -/
def conjugateCocycle (α : ℝ) (B A : ℂ → SL2ℂ) (z : ℂ) : SL2ℂ :=
  (B (z + (α : ℂ)))⁻¹ * A z * B z

/-- Definitional equality for `conjugateCocycle`. -/
lemma conjugateCocycle_def (α : ℝ) (B A : ℂ → SL2ℂ) :
    conjugateCocycle α B A = fun z : ℂ ↦ (B (z + (α : ℂ)))⁻¹ * A z * B z := rfl

/-- Pointwise evaluation of the conjugated cocycle `conjugateCocycle α B A z`. -/
@[simp, grind =]
lemma conjugateCocycle_apply (α : ℝ) (B A : ℂ → SL2ℂ) (z : ℂ) :
    conjugateCocycle α B A z = (B (z + (α : ℂ)))⁻¹ * A z * B z := rfl

/-- Almost reducibility of $(\alpha, A)$ on $S_\eta$ ($0 < \eta < \delta_0$) to
$A_* \in \mathrm{SL}(2, \mathbb{C})$. -/
def IsAlmostReducibleOn (δ₀ η α : ℝ) (A : ℂ → SL2ℂ) (A_star : SL2ℂ) : Prop :=
  0 < η ∧ η < δ₀ ∧ ∃ B : ℕ → ℂ → SL2ℂ, (∀ k, IsStripConjugacy η (B k)) ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ horizontalStrip η,
      ‖(conjugateCocycle α (B k) A z : Mat2ℂ) - (A_star : Mat2ℂ)‖ < ε

/-- Definitional equality for `IsAlmostReducibleOn`. -/
lemma isAlmostReducibleOn_def (δ₀ η α : ℝ) (A : ℂ → SL2ℂ) (A_star : SL2ℂ) :
    IsAlmostReducibleOn δ₀ η α A A_star =
      (0 < η ∧ η < δ₀ ∧ ∃ B : ℕ → ℂ → SL2ℂ, (∀ k, IsStripConjugacy η (B k)) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ horizontalStrip η,
          ‖(conjugateCocycle α (B k) A z : Mat2ℂ) - (A_star : Mat2ℂ)‖ < ε) := rfl

/-- Unfolded characterization of `IsAlmostReducibleOn δ₀ η α A A_star`. -/
@[simp, grind =]
lemma isAlmostReducibleOn_iff {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ} :
    IsAlmostReducibleOn δ₀ η α A A_star ↔
      0 < η ∧ η < δ₀ ∧ ∃ B : ℕ → ℂ → SL2ℂ, (∀ k, IsStripConjugacy η (B k)) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ horizontalStrip η,
          ‖(conjugateCocycle α (B k) A z : Mat2ℂ) - (A_star : Mat2ℂ)‖ < ε := Iff.rfl

/-- Existential almost reducibility of $(\alpha, A)$ on some substrip $S_\eta$
($0 < \eta < \delta_0$). -/
def IsAlmostReducible (δ₀ α : ℝ) (A : ℂ → SL2ℂ) : Prop :=
  ∃ η : ℝ, ∃ A_star : SL2ℂ, IsAlmostReducibleOn δ₀ η α A A_star

/-- Definitional equality for `IsAlmostReducible`. -/
lemma isAlmostReducible_def (δ₀ α : ℝ) (A : ℂ → SL2ℂ) :
    IsAlmostReducible δ₀ α A =
      (∃ η : ℝ, ∃ A_star : SL2ℂ, IsAlmostReducibleOn δ₀ η α A A_star) := rfl

/-- Unfolded characterization of `IsAlmostReducible δ₀ α A`. -/
@[simp, grind =]
lemma isAlmostReducible_iff {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    IsAlmostReducible δ₀ α A ↔
      ∃ η : ℝ, ∃ A_star : SL2ℂ, IsAlmostReducibleOn δ₀ η α A A_star := Iff.rfl

/-- Comparison bound for quasiperiodic Lyapunov exponents: if
$\|A_{1,n}(\alpha, x)\| \le C \|A_{2,n}(\alpha, x)\|$ ($C > 0$) for all $x \in \mathbb{R}$ and
$n \in \mathbb{N}$, then $L(\alpha, A_1) \le L(\alpha, A_2)$. -/
theorem qpLyapunov_le_of_norm_mul_le {α : ℝ} {A₁ A₂ : ℝ → SL2ℂ}
    (hA₁ : Continuous A₁) (hper₁ : Function.Periodic A₁ 1)
    (hA₂ : Continuous A₂) (hper₂ : Function.Periodic A₂ 1)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (x : ℝ) (n : ℕ),
      ‖(qpIterate α A₁ (n : ℤ) x : Mat2ℂ)‖ ≤ C * ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) :
    qpLyapunov α A₁ ≤ qpLyapunov α A₂ := by
  have ht₁ := tendsto_qpLyapunov α hA₁ hper₁
  have ht₂ := tendsto_qpLyapunov α hA₂ hper₂
  have herr : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs := ht₂.add herr
  rw [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto ht₁ hrhs ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hint1 : IntervalIntegrable
      (fun x ↦ Real.log ‖(qpIterate α A₁ (n : ℤ) x : Mat2ℂ)‖) volume 0 1 :=
    (continuous_log_norm_qpIterate α hA₁ n).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x ↦ Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) volume 0 1 :=
    (continuous_log_norm_qpIterate α hA₂ n).intervalIntegrable 0 1
  have hle_int : (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₁ (n : ℤ) x : Mat2ℂ)‖) ≤
      (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) + Real.log C := by
    calc (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₁ (n : ℤ) x : Mat2ℂ)‖)
        ≤ ∫ x in (0 : ℝ)..1,
            (Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖ + Real.log C) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint1
            (hint2.add intervalIntegrable_const) fun x _ ↦ ?_
          have h1 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (qpIterate α A₁ (n : ℤ) x)
          have h2 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (qpIterate α A₂ (n : ℤ) x)
          have hlog := Real.log_le_log (by linarith) (hbound x n)
          rw [Real.log_mul hC.ne' (by linarith)] at hlog; linarith
      _ = (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) + Real.log C := by
          have hc : IntervalIntegrable (fun _ : ℝ ↦ Real.log C) volume 0 1 :=
            intervalIntegrable_const
          have hconst : (∫ _ in (0 : ℝ)..1, Real.log C) = Real.log C := by simp
          exact (intervalIntegral.integral_add hint2 hc).trans (congrArg (_ + ·) hconst)
  calc (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₁ (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ)
      ≤ ((∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) + Real.log C) /
          (n : ℝ) := div_le_div_of_nonneg_right hle_int hn_pos.le
    _ = (∫ x in (0 : ℝ)..1, Real.log ‖(qpIterate α A₂ (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ) +
          Real.log C / (n : ℝ) := add_div _ _ _

end Definitions

/-! ### Exact Invariance under Holomorphic Strip Conjugacies -/

section StripConjugacyInvariance

private lemma complexIterate_conjugateCocycle (α : ℝ) (B A : ℂ → SL2ℂ) (n : ℕ) (z : ℂ) :
    complexIterate α (conjugateCocycle α B A) n z =
      (B (z + (n : ℂ) * (α : ℂ)))⁻¹ * complexIterate α A n z * B z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [complexIterate_succ, complexIterate_succ, ih, conjugateCocycle_apply,
      show z + (n : ℂ) * (α : ℂ) + (α : ℂ) = z + ((n + 1 : ℕ) : ℂ) * (α : ℂ) by push_cast; ring]
    group

private lemma exists_slice_conjugacy_bound {η : ℝ} {B : ℂ → SL2ℂ} (hB : IsStripConjugacy η B)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ,
      ‖(B ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)‖ ≤ K ∧
        ‖(((B ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹ : SL2ℂ) : Mat2ℂ)‖ ≤ K := by
  obtain ⟨_, hB_diff, σ, hσ, hB_per⟩ := isStripConjugacy_iff.mp hB
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  let b : ℝ → Mat2ℂ := fun x ↦ (B ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)
  have hb_cont : Continuous b :=
    hB_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
      (slice_mem_horizontalStrip hε)
  have hb_per2 : Function.Periodic b 2 := fun x ↦ by
    dsimp [b]
    have hz0 := slice_mem_horizontalStrip hε x
    have hz1 : ((x : ℂ) + (ε : ℂ) * Complex.I) + 1 ∈ horizontalStrip η := by
      simpa using add_ofReal_mem_horizontalStrip hz0 1
    rw [show (((x + 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) =
        (((x : ℂ) + (ε : ℂ) * Complex.I) + 1) + 1 by push_cast; ring,
      hB_per _ hz1, hB_per _ hz0, smul_smul, hσ_sq, one_smul]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 2)).exists_bound_of_continuousOn
    hb_cont.continuousOn
  refine ⟨max 1 M₀, le_max_left 1 M₀, fun x ↦ ?_⟩
  have hnorm_le : ‖b x‖ ≤ max 1 M₀ := by
    set k : ℤ := ⌊x / 2⌋
    set y : ℝ := x - (k : ℝ) * 2
    have hy_Icc : y ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le (x / 2), show y = x - (k : ℝ) * 2 from rfl],
        by linarith [Int.lt_floor_add_one (x / 2), show y = x - (k : ℝ) * 2 from rfl]⟩
    have hby : b y = b x := by
      have hper := hb_per2.int_mul (-k) x
      rwa [show x + ((-k : ℤ) : ℝ) * 2 = y by dsimp [y]; push_cast; ring] at hper
    rw [← hby]; exact (hM₀ y hy_Icc).trans (le_max_right 1 M₀)
  exact ⟨hnorm_le, by rwa [Matrix.SpecialLinearGroup.l2_opNorm_coe_inv]⟩

/-- Holomorphic strip conjugation preserves analytic $1$-periodic cocycles. -/
theorem IsAnalyticCocycle.conjugateCocycle {δ₀ η : ℝ} (α : ℝ) {A B : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (hη : η ≤ δ₀) (hB : IsStripConjugacy η B) :
    IsAnalyticCocycle η (TransferCocycle.conjugateCocycle α B A) := by
  obtain ⟨hη_pos, hB_diff, σ, hσ, hB_per⟩ := isStripConjugacy_iff.mp hB
  have hA' := isAnalyticCocycle_iff.mp hA
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  refine isAnalyticCocycle_iff.mpr ⟨hη_pos, ?_, fun z hz ↦ ?_⟩
  · have hB_shift : DifferentiableOn ℂ (fun z ↦ (B (z + (α : ℂ)) : Mat2ℂ)) (horizontalStrip η) :=
      hB_diff.comp (differentiableOn_id.add (differentiableOn_const _)) fun z hz ↦
        add_ofReal_mem_horizontalStrip hz α
    have hB_inv : DifferentiableOn ℂ (fun z ↦ (((B (z + (α : ℂ)))⁻¹ : SL2ℂ) : Mat2ℂ))
        (horizontalStrip η) :=
      differentiableOn_matrix_adjugate hB_shift
    simpa only [conjugateCocycle_apply, Matrix.SpecialLinearGroup.coe_mul] using
      differentiableOn_matrix_mul
        (differentiableOn_matrix_mul hB_inv (hA'.2.1.mono (horizontalStrip_mono hη))) hB_diff
  · have hz_δ : z ∈ horizontalStrip δ₀ := horizontalStrip_mono hη hz
    have hz_α : z + (α : ℂ) ∈ horizontalStrip η := add_ofReal_mem_horizontalStrip hz α
    have hB1 := hB_per z hz
    have hBα := hB_per (z + (α : ℂ)) hz_α
    have hA1 : (A (z + 1) : Mat2ℂ) = (A z : Mat2ℂ) := congrArg Subtype.val (hA'.2.2 z hz_δ)
    have hadj : Matrix.adjugate (σ • (B (z + (α : ℂ)) : Mat2ℂ)) =
        σ • Matrix.adjugate (B (z + (α : ℂ)) : Mat2ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    refine Subtype.ext ?_
    rw [conjugateCocycle_apply, conjugateCocycle_apply, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_inv, show z + 1 + (α : ℂ) = (z + (α : ℂ)) + 1 by ring,
      hBα, hadj, hA1, hB1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hσ_sq, one_smul]

private lemma conjugateCocycle_slice_norm_bounds {η : ℝ} (α : ℝ) {A B : ℂ → SL2ℂ}
    (hB : IsStripConjugacy η B) {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : ℝ) (n : ℕ),
      ‖(qpIterate α (complexifiedSlice (conjugateCocycle α B A) ε) (n : ℤ) x : Mat2ℂ)‖ ≤
        K ^ 2 * ‖(qpIterate α (complexifiedSlice A ε) (n : ℤ) x : Mat2ℂ)‖ ∧
      ‖(qpIterate α (complexifiedSlice A ε) (n : ℤ) x : Mat2ℂ)‖ ≤
        K ^ 2 *
          ‖(qpIterate α (complexifiedSlice (conjugateCocycle α B A) ε) (n : ℤ) x : Mat2ℂ)‖ := by
  obtain ⟨K, hK1, hKb⟩ := exists_slice_conjugacy_bound hB hε
  refine ⟨K, hK1, fun x n ↦ ?_⟩
  simp only [qpIterate_complexifiedSlice_natCast]
  set z : ℂ := (x : ℂ) + (ε : ℂ) * Complex.I
  have htel := complexIterate_conjugateCocycle α B A n z
  have hbn := hKb (x + (n : ℝ) * α)
  rw [← show z + (n : ℂ) * (α : ℂ) = ((x + (n : ℝ) * α : ℝ) : ℂ) + (ε : ℂ) * Complex.I by
    dsimp [z]; push_cast; ring] at hbn
  have hb0 := hKb x
  have htri : ∀ P Q R : Mat2ℂ, ‖P‖ ≤ K → ‖R‖ ≤ K → ‖P * Q * R‖ ≤ K ^ 2 * ‖Q‖ :=
    fun P Q R hP hR ↦
      calc ‖P * Q * R‖ ≤ ‖P * Q‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖P‖ * ‖Q‖) * ‖R‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (K * ‖Q‖) * K := by gcongr
        _ = K ^ 2 * ‖Q‖ := by ring
  refine ⟨?_, ?_⟩
  · rw [htel, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact htri _ _ _ hbn.2 hb0.1
  · have hinv : complexIterate α A n z =
        B (z + (n : ℂ) * (α : ℂ)) * complexIterate α (conjugateCocycle α B A) n z * (B z)⁻¹ := by
      rw [htel]; group
    rw [hinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact htri _ _ _ hbn.1 hb0.2

/-- Uniform hyperbolicity along the real slice is invariant under holomorphic strip conjugacies. -/
theorem IsStripConjugacy.isUniformlyHyperbolic_conjugateCocycle_iff {η : ℝ} (α : ℝ)
    (A : ℂ → SL2ℂ) {B : ℂ → SL2ℂ} (hB : IsStripConjugacy η B) :
    IsUniformlyHyperbolic α (complexifiedSlice (conjugateCocycle α B A) 0) ↔
      IsUniformlyHyperbolic α (complexifiedSlice A 0) := by
  have hη_pos : 0 < η := (isStripConjugacy_iff.mp hB).1
  obtain ⟨K, hK1, hbounds⟩ :=
    conjugateCocycle_slice_norm_bounds (A := A) α hB ⟨by linarith, hη_pos⟩
  have hK2 : 0 < K ^ 2 := by positivity
  rw [isUniformlyHyperbolic_iff, isUniformlyHyperbolic_iff]
  refine ⟨fun ⟨C, hC, γ, hγ, hg⟩ ↦ ⟨C / K ^ 2, div_pos hC hK2, γ, hγ, fun x n hn ↦ ?_⟩,
    fun ⟨C, hC, γ, hγ, hg⟩ ↦ ⟨C / K ^ 2, div_pos hC hK2, γ, hγ, fun x n hn ↦ ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀' hK2]; exact (hg x n hn).trans (hbounds x n).1
  · rw [div_mul_eq_mul_div, div_le_iff₀' hK2]; exact (hg x n hn).trans (hbounds x n).2

/-- Exact invariance $L(\alpha, \widetilde{A}_\varepsilon) = L(\alpha, A_\varepsilon)$ of the
complexified Lyapunov exponent for all $\varepsilon \in (-\eta, \eta)$ under a holomorphic strip
conjugacy $B$ on $S_\eta$. -/
theorem IsAnalyticCocycle.complexifiedLyapunov_conjugateCocycle {δ₀ η : ℝ} (α : ℝ)
    {A B : ℂ → SL2ℂ} (hA : IsAnalyticCocycle δ₀ A) (hη : η ≤ δ₀) (hB : IsStripConjugacy η B)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    complexifiedLyapunov α (TransferCocycle.conjugateCocycle α B A) ε =
      complexifiedLyapunov α A ε := by
  have hAtilde := hA.conjugateCocycle α hη hB
  have hε_δ : ε ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hη], by linarith [hε.2, hη]⟩
  obtain ⟨K, hK1, hbounds⟩ := conjugateCocycle_slice_norm_bounds (A := A) α hB hε
  have hK2 : 0 < K ^ 2 := by positivity
  rw [complexifiedLyapunov_apply, complexifiedLyapunov_apply]
  exact le_antisymm
    (qpLyapunov_le_of_norm_mul_le (hAtilde.continuous_complexifiedSlice hε)
      (hAtilde.periodic_complexifiedSlice hε) (hA.continuous_complexifiedSlice hε_δ)
      (hA.periodic_complexifiedSlice hε_δ) hK2 fun x n ↦ (hbounds x n).1)
    (qpLyapunov_le_of_norm_mul_le (hA.continuous_complexifiedSlice hε_δ)
      (hA.periodic_complexifiedSlice hε_δ) (hAtilde.continuous_complexifiedSlice hε)
      (hAtilde.periodic_complexifiedSlice hε) hK2 fun x n ↦ (hbounds x n).2)

/-- Exact invariance $\omega(\alpha, \widetilde{A}_\varepsilon) = \omega(\alpha, A_\varepsilon)$ of
Avila's acceleration for all $\varepsilon \in (-\eta, \eta)$ under a holomorphic strip conjugacy
$B$ on $S_\eta$. -/
theorem IsAnalyticCocycle.acceleration_conjugateCocycle {δ₀ η : ℝ} (α : ℝ)
    {A B : ℂ → SL2ℂ} (hA : IsAnalyticCocycle δ₀ A) (hη : η ≤ δ₀) (hB : IsStripConjugacy η B)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    acceleration α (TransferCocycle.conjugateCocycle α B A) ε = acceleration α A ε := by
  have hAtilde := hA.conjugateCocycle α hη hB
  have hε_δ : ε ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hη], by linarith [hε.2, hη]⟩
  refine tendsto_nhds_unique ((hAtilde.tendsto_acceleration α hε).congr' ?_)
    (hA.tendsto_acceleration α hε_δ)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hε.2)] with h hh
  have hεh : ε + h ∈ Set.Ioo (-η) η := ⟨by linarith [hε.1, hh.1], by linarith [hh.2]⟩
  rw [hA.complexifiedLyapunov_conjugateCocycle α hη hB hε,
    hA.complexifiedLyapunov_conjugateCocycle α hη hB hεh]

end StripConjugacyInvariance

/-! ### Hyperbolicity Criterion and Subcriticality of Almost Reducible Analytic Cocycles -/

section AlmostReducibility

private lemma cayley_hamilton_sl2 (M : SL2ℂ) :
    (M : Mat2ℂ) ^ 2 - (M : Mat2ℂ).trace • (M : Mat2ℂ) + 1 = 0 := by
  have hdet : (M : Mat2ℂ).det = 1 := M.property
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma exists_inv_conj_diag_of_eigs {M : Mat2ℂ} {μ₁ μ₂ : ℂ}
    (htr : M.trace = μ₁ + μ₂) (hdet : M.det = μ₁ * μ₂) (hne : μ₁ ≠ μ₂) :
    ∃ P Q : Mat2ℂ, P * Q = 1 ∧ Q * P = 1 ∧ Q * M * P = Matrix.diagonal ![μ₁, μ₂] := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  by_cases hb : M 0 1 ≠ 0
  · let P : Mat2ℂ := Matrix.of ![![M 0 1, M 0 1], ![μ₁ - M 0 0, μ₂ - M 0 0]]
    let d : ℂ := M 0 1 * (μ₂ - μ₁)
    have hd : d ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
    let Q : Mat2ℂ := d⁻¹ • Matrix.adjugate P
    have hPdet : P.det = d := by rw [Matrix.det_fin_two]; dsimp [P, d]; ring
    have hPQ : P * Q = 1 := by
      dsimp [Q]; rw [Matrix.mul_smul, Matrix.mul_adjugate, hPdet, smul_smul, inv_mul_cancel₀ hd,
        one_smul]
    have hQP : Q * P = 1 := by
      dsimp [Q]; rw [Matrix.smul_mul, Matrix.adjugate_mul, hPdet, smul_smul, inv_mul_cancel₀ hd,
        one_smul]
    refine ⟨P, Q, hPQ, hQP, ?_⟩
    have hMP : M * P = P * Matrix.diagonal ![μ₁, μ₂] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination μ₁ * htr - hdet
      · linear_combination μ₂ * htr - hdet
    rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · push Not at hb
    by_cases hc : M 1 0 ≠ 0
    · let P : Mat2ℂ := Matrix.of ![![μ₁ - M 1 1, μ₂ - M 1 1], ![M 1 0, M 1 0]]
      let d : ℂ := M 1 0 * (μ₁ - μ₂)
      have hd : d ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hne)
      let Q : Mat2ℂ := d⁻¹ • Matrix.adjugate P
      have hPdet : P.det = d := by rw [Matrix.det_fin_two]; dsimp [P, d]; ring
      have hPQ : P * Q = 1 := by
        dsimp [Q]; rw [Matrix.mul_smul, Matrix.mul_adjugate, hPdet, smul_smul, inv_mul_cancel₀ hd,
          one_smul]
      have hQP : Q * P = 1 := by
        dsimp [Q]; rw [Matrix.smul_mul, Matrix.adjugate_mul, hPdet, smul_smul, inv_mul_cancel₀ hd,
          one_smul]
      refine ⟨P, Q, hPQ, hQP, ?_⟩
      have hMP : M * P = P * Matrix.diagonal ![μ₁, μ₂] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [P, hb, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination μ₁ * htr - hdet - M 1 0 * hb
        · linear_combination μ₂ * htr - hdet - M 1 0 * hb
        · ring
        · ring
      rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    · push Not at hc
      have hquad : (M 0 0 - μ₁) * (M 0 0 - μ₂) = 0 := by
        linear_combination (M 0 0) * htr - hdet - M 1 0 * hb
      rcases mul_eq_zero.mp hquad with h1 | h2
      · have ha : M 0 0 = μ₁ := sub_eq_zero.mp h1
        have hd : M 1 1 = μ₂ := by linear_combination htr - ha
        refine ⟨1, 1, mul_one 1, mul_one 1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      · have ha : M 0 0 = μ₂ := sub_eq_zero.mp h2
        have hd : M 1 1 = μ₁ := by linear_combination htr - ha
        let S : Mat2ℂ := Matrix.of ![![0, 1], ![1, 0]]
        have hSS : S * S = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        have hMS : M * S = S * Matrix.diagonal ![μ₁, μ₂] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [S, ha, hb, hc, hd, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨S, S, hSS, hSS, ?_⟩
        rw [Matrix.mul_assoc, hMS, ← Matrix.mul_assoc, hSS, Matrix.one_mul]

private lemma sl2_pow_norm_bound_of_spectralRadius_eq_one {M : SL2ℂ}
    (hρ : sl2SpectralRadius M = 1) (N : ℕ) :
    ‖((M : Mat2ℂ) ^ N)‖ ≤ (N : ℝ) * (‖(M : Mat2ℂ)‖ + 1) + 1 := by
  obtain ⟨μ₁, μ₂, hsum, hprod, hmax_eq⟩ := exists_sl2_eigenvalues M
  have hmax : max ‖μ₁‖ ‖μ₂‖ = 1 := hmax_eq.symm.trans hρ
  have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hn1 : ‖μ₁‖ = 1 := by
    nlinarith [(le_max_left ‖μ₁‖ ‖μ₂‖).trans_eq hmax,
      (le_max_right ‖μ₁‖ ‖μ₂‖).trans_eq hmax, norm_nonneg μ₁]
  have hn2 : ‖μ₂‖ = 1 := by nlinarith [hn1]
  have hcomm : ((M : Mat2ℂ) - μ₂ • 1) * ((M : Mat2ℂ) - μ₁ • 1) = 0 := by
    calc ((M : Mat2ℂ) - μ₂ • 1) * ((M : Mat2ℂ) - μ₁ • 1)
        = (M : Mat2ℂ) ^ 2 - (μ₁ + μ₂) • (M : Mat2ℂ) + (μ₂ * μ₁) • (1 : Mat2ℂ) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            smul_smul, ← sq, add_smul]
          abel
      _ = (M : Mat2ℂ) ^ 2 - (M : Mat2ℂ).trace • (M : Mat2ℂ) + 1 := by
          rw [mul_comm μ₂ μ₁, hprod, hsum, one_smul]
      _ = 0 := cayley_hamilton_sl2 M
  have hm_rel : ((M : Mat2ℂ) - μ₂ • 1) * (M : Mat2ℂ) = μ₁ • ((M : Mat2ℂ) - μ₂ • 1) :=
    sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hcomm)
  let cSeq : ℕ → ℂ := fun k ↦ Nat.rec (0 : ℂ) (fun m cm ↦ μ₁ * cm + μ₂ ^ m) k
  have hc0 : cSeq 0 = 0 := rfl
  have hcs : ∀ k : ℕ, cSeq (k + 1) = μ₁ * cSeq k + μ₂ ^ k := fun _ ↦ rfl
  have hpow_id : ∀ k : ℕ,
      (M : Mat2ℂ) ^ k = cSeq k • ((M : Mat2ℂ) - μ₂ • 1) + (μ₂ ^ k) • (1 : Mat2ℂ) := by
    intro k
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, hm_rel, smul_smul,
        Matrix.smul_mul, Matrix.one_mul]
      have hsplit : (μ₂ ^ k) • (M : Mat2ℂ) =
          (μ₂ ^ k) • ((M : Mat2ℂ) - μ₂ • 1) + (μ₂ ^ (k + 1)) • (1 : Mat2ℂ) := by
        rw [smul_sub, smul_smul, ← pow_succ, sub_add_cancel]
      rw [hsplit, ← add_assoc, ← add_smul, mul_comm (cSeq k) μ₁, ← hcs]
  have hc_norm : ∀ k : ℕ, ‖cSeq k‖ ≤ k := by
    intro k
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      rw [hcs]
      calc ‖μ₁ * cSeq k + μ₂ ^ k‖ ≤ ‖μ₁ * cSeq k‖ + ‖μ₂ ^ k‖ := norm_add_le _ _
        _ = ‖cSeq k‖ + 1 := by rw [norm_mul, hn1, one_mul, norm_pow, hn2, one_pow]
        _ ≤ (k : ℝ) + 1 := by linarith
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hone_le : ‖(1 : Mat2ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hdiff_le : ‖(M : Mat2ℂ) - μ₂ • (1 : Mat2ℂ)‖ ≤ ‖(M : Mat2ℂ)‖ + 1 := by
    calc ‖(M : Mat2ℂ) - μ₂ • (1 : Mat2ℂ)‖ ≤ ‖(M : Mat2ℂ)‖ + ‖μ₂ • (1 : Mat2ℂ)‖ := norm_sub_le _ _
      _ = ‖(M : Mat2ℂ)‖ + ‖(1 : Mat2ℂ)‖ := by rw [norm_smul, hn2, one_mul]
      _ ≤ ‖(M : Mat2ℂ)‖ + 1 := by linarith
  rw [hpow_id N]
  calc ‖cSeq N • ((M : Mat2ℂ) - μ₂ • 1) + (μ₂ ^ N) • (1 : Mat2ℂ)‖
      ≤ ‖cSeq N • ((M : Mat2ℂ) - μ₂ • 1)‖ + ‖(μ₂ ^ N) • (1 : Mat2ℂ)‖ := norm_add_le _ _
    _ = ‖cSeq N‖ * ‖(M : Mat2ℂ) - μ₂ • 1‖ + ‖(1 : Mat2ℂ)‖ := by
        rw [norm_smul, norm_smul, norm_pow, hn2, one_pow, one_mul]
    _ ≤ (N : ℝ) * (‖(M : Mat2ℂ)‖ + 1) + 1 := by
        gcongr
        · exact hc_norm N

private lemma complexIterate_approx_pow {η : ℝ} (α : ℝ) {C_tilde : ℂ → SL2ℂ} {A_star : SL2ℂ}
    {η_err : ℝ} (hη_pos : 0 ≤ η_err) (hη_le1 : η_err ≤ 1)
    (hclose : ∀ z ∈ horizontalStrip η, ‖(C_tilde z : Mat2ℂ) - (A_star : Mat2ℂ)‖ ≤ η_err) :
    ∀ (m : ℕ) (z : ℂ), z ∈ horizontalStrip η →
      ‖(complexIterate α C_tilde m z : Mat2ℂ)‖ ≤ (‖(A_star : Mat2ℂ)‖ + 1) ^ m ∧
      ‖(complexIterate α C_tilde m z : Mat2ℂ) - (A_star : Mat2ℂ) ^ m‖ ≤
        (m : ℝ) * (‖(A_star : Mat2ℂ)‖ + 1) ^ m * η_err := by
  set R : ℝ := ‖(A_star : Mat2ℂ)‖ + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg (A_star : Mat2ℂ)]
  have hC_norm : ∀ w ∈ horizontalStrip η, ‖(C_tilde w : Mat2ℂ)‖ ≤ R := fun w hw ↦ by
    have h := norm_sub_norm_le (C_tilde w : Mat2ℂ) (A_star : Mat2ℂ)
    dsimp [R]; linarith [hclose w hw]
  intro m
  induction m with
  | zero =>
    intro z _
    simp
  | succ m ih =>
    intro z hz
    obtain ⟨hm_norm, hm_err⟩ := ih z hz
    have hz_shift : z + (m : ℂ) * (α : ℂ) ∈ horizontalStrip η := by
      simpa [mem_horizontalStrip] using hz
    refine ⟨?_, ?_⟩
    · rw [complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul, pow_succ']
      calc ‖(C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) * (complexIterate α C_tilde m z : Mat2ℂ)‖
          ≤ ‖(C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ)‖ *
              ‖(complexIterate α C_tilde m z : Mat2ℂ)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ R * R ^ m := by gcongr; exact hC_norm _ hz_shift
    · rw [complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul, pow_succ']
      have hdecomp :
          (C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) * (complexIterate α C_tilde m z : Mat2ℂ) -
            (A_star : Mat2ℂ) * (A_star : Mat2ℂ) ^ m =
          ((C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) - (A_star : Mat2ℂ)) *
            (complexIterate α C_tilde m z : Mat2ℂ) +
          (A_star : Mat2ℂ) *
            ((complexIterate α C_tilde m z : Mat2ℂ) - (A_star : Mat2ℂ) ^ m) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hdecomp]
      have hA_le_R : ‖(A_star : Mat2ℂ)‖ ≤ R := by dsimp [R]; linarith
      have hRm_le : R ^ m ≤ R ^ (m + 1) := by
        rw [pow_succ']; exact le_mul_of_one_le_left (by positivity) hR1
      calc ‖((C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) - (A_star : Mat2ℂ)) *
              (complexIterate α C_tilde m z : Mat2ℂ) +
            (A_star : Mat2ℂ) *
              ((complexIterate α C_tilde m z : Mat2ℂ) - (A_star : Mat2ℂ) ^ m)‖
          ≤ ‖((C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) - (A_star : Mat2ℂ)) *
              (complexIterate α C_tilde m z : Mat2ℂ)‖ +
            ‖(A_star : Mat2ℂ) *
              ((complexIterate α C_tilde m z : Mat2ℂ) - (A_star : Mat2ℂ) ^ m)‖ := norm_add_le _ _
        _ ≤ ‖(C_tilde (z + (m : ℂ) * (α : ℂ)) : Mat2ℂ) - (A_star : Mat2ℂ)‖ *
              ‖(complexIterate α C_tilde m z : Mat2ℂ)‖ +
            ‖(A_star : Mat2ℂ)‖ *
              ‖(complexIterate α C_tilde m z : Mat2ℂ) - (A_star : Mat2ℂ) ^ m‖ := by
          gcongr <;> exact Matrix.l2_opNorm_mul _ _
        _ ≤ η_err * R ^ m + R * ((m : ℝ) * R ^ m * η_err) := by
          gcongr
          · exact hclose _ hz_shift
        _ ≤ η_err * R ^ (m + 1) + (m : ℝ) * R ^ (m + 1) * η_err := by
          have h1 : η_err * R ^ m ≤ η_err * R ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hRm_le hη_pos
          have h2 : R * ((m : ℝ) * R ^ m * η_err) = (m : ℝ) * R ^ (m + 1) * η_err := by
            rw [pow_succ']; ring
          linarith
        _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * η_err := by push_cast; ring

private lemma exists_nat_log_linear_div_lt {C₁ δ₁ : ℝ} (hC₁ : 0 ≤ C₁) (hδ₁ : 0 < δ₁) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.log ((N : ℝ) * C₁ + 2) / (N : ℝ) < δ₁ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((2 * (C₁ + 2)) / δ₁ ^ 2))
  have hN1_real : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN_gt
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_real.le
  have hN_pos : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, (div_lt_iff₀ hN_pos).mpr ?_⟩
  have hsq_exp : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 < Real.exp y := fun y hy ↦ by
    have hsum := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    have hfac : ((1 * 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac] at hsum
    linarith
  have hbound_N : 2 * (C₁ + 2) < δ₁ ^ 2 * (N : ℝ) := by
    rw [mul_comm (δ₁ ^ 2)]
    exact (div_lt_iff₀ (sq_pos_of_pos hδ₁)).mp ((le_max_right _ _).trans_lt hN_gt)
  have hlin_lt : (N : ℝ) * C₁ + 2 < (δ₁ * (N : ℝ)) ^ 2 / 2 := by
    have h1 : (N : ℝ) * C₁ + 2 ≤ (C₁ + 2) * (N : ℝ) := by nlinarith
    have h2 : (C₁ + 2) * (N : ℝ) < δ₁ ^ 2 * (N : ℝ) ^ 2 / 2 := by nlinarith
    calc (N : ℝ) * C₁ + 2 ≤ (C₁ + 2) * (N : ℝ) := h1
      _ < δ₁ ^ 2 * (N : ℝ) ^ 2 / 2 := h2
      _ = (δ₁ * (N : ℝ)) ^ 2 / 2 := by ring
  have hexp_lt : (N : ℝ) * C₁ + 2 < Real.exp (δ₁ * (N : ℝ)) :=
    hlin_lt.trans (hsq_exp (δ₁ * (N : ℝ)) (by positivity))
  have hpos_arg : 0 < (N : ℝ) * C₁ + 2 := by positivity
  exact (Real.log_lt_iff_lt_exp hpos_arg).mpr hexp_lt

private lemma complexifiedLyapunov_eq_zero_of_spectralRadius_eq_one {δ₀ η α : ℝ} {A : ℂ → SL2ℂ}
    {A_star : SL2ℂ} (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hρ : sl2SpectralRadius A_star = 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    complexifiedLyapunov α A ε = 0 := by
  obtain ⟨hη_pos, hη_lt, B, hB_conj, hB_lim⟩ := isAlmostReducibleOn_iff.mp har
  refine le_antisymm (le_of_forall_pos_lt_add fun δ₁ hδ₁ ↦ ?_)
    (by rw [complexifiedLyapunov_apply]; exact qpLyapunov_nonneg α _)
  rw [zero_add]
  set C₁ : ℝ := ‖(A_star : Mat2ℂ)‖ + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [norm_nonneg (A_star : Mat2ℂ)]
  obtain ⟨N, hN1, hN_log⟩ := exists_nat_log_linear_div_lt hC₁_pos.le hδ₁
  set η_err : ℝ := min 1 (1 / (((N : ℝ) + 1) * C₁ ^ N))
  have hη_err_pos : 0 < η_err := lt_min zero_lt_one (by positivity)
  obtain ⟨k₀, hk₀⟩ := (hB_lim η_err hη_err_pos).exists
  have hinv := hA.complexifiedLyapunov_conjugateCocycle α hη_lt.le (hB_conj k₀) hε
  rw [← hinv, complexifiedLyapunov_apply]
  have hle_div : qpLyapunov α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) ≤
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(qpIterate α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) (N : ℤ) x :
          Mat2ℂ)‖) / (N : ℝ) := by
    rw [qpLyapunov_def]
    refine csInf_le ⟨0, ?_⟩ ⟨N, Set.mem_Ici.mpr hN1, rfl⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg n)
  have hAtilde := hA.conjugateCocycle α hη_lt.le (hB_conj k₀)
  have hcont_iter : Continuous (fun x : ℝ ↦
      Real.log ‖(qpIterate α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) (N : ℤ) x :
        Mat2ℂ)‖) := by
    have hmat_all : ∀ m : ℕ, Continuous (fun x : ℝ ↦
        (qpIterate α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) (m : ℤ) x : Mat2ℂ)) := by
      have hslice := hAtilde.continuous_complexifiedSlice hε
      intro m
      induction m with
      | zero => exact continuous_const
      | succ m ih =>
        simp only [qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
        exact ((continuous_subtypeVal.comp hslice).comp (continuous_id.add continuous_const)).mul
          ih
    have hmat := hmat_all N
    exact Continuous.log (continuous_norm.comp hmat) fun x ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  have hpt_bound : ∀ x : ℝ,
      Real.log ‖(qpIterate α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) (N : ℤ) x :
        Mat2ℂ)‖ ≤ Real.log ((N : ℝ) * C₁ + 2) := fun x ↦ by
    rw [qpIterate_complexifiedSlice_natCast]
    have hz := slice_mem_horizontalStrip hε x
    have happ := (complexIterate_approx_pow α hη_err_pos.le (min_le_left _ _)
      (fun z hz' ↦ (hk₀ z hz').le) N _ hz).2
    have herr_le1 : (N : ℝ) * C₁ ^ N * η_err ≤ 1 := by
      have hle : η_err ≤ 1 / (((N : ℝ) + 1) * C₁ ^ N) := min_le_right _ _
      calc (N : ℝ) * C₁ ^ N * η_err
          ≤ (N : ℝ) * C₁ ^ N * (1 / (((N : ℝ) + 1) * C₁ ^ N)) := by gcongr
        _ = (N : ℝ) / ((N : ℝ) + 1) := by field_simp
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hpow := sl2_pow_norm_bound_of_spectralRadius_eq_one hρ N
    have hnorm_le : ‖(complexIterate α (conjugateCocycle α (B k₀) A) N
        ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)‖ ≤ (N : ℝ) * C₁ + 2 := by
      have htri := norm_sub_norm_le
        (complexIterate α (conjugateCocycle α (B k₀) A) N ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)
        ((A_star : Mat2ℂ) ^ N)
      dsimp [C₁] at hpow herr_le1 ⊢
      linarith
    exact Real.log_le_log
      (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) hnorm_le
  have hint_le : (∫ x in (0 : ℝ)..1,
      Real.log ‖(qpIterate α (complexifiedSlice (conjugateCocycle α (B k₀) A) ε) (N : ℤ) x :
        Mat2ℂ)‖) ≤ Real.log ((N : ℝ) * C₁ + 2) := by
    have hc : (∫ x in (0 : ℝ)..1, Function.const ℝ (Real.log ((N : ℝ) * C₁ + 2)) x) =
        Real.log ((N : ℝ) * C₁ + 2) := by simp
    rw [← hc]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont_iter.intervalIntegrable 0 1)
      intervalIntegrable_const fun x _ ↦ hpt_bound x
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  exact (hle_div.trans (div_le_div_of_nonneg_right hint_le hN_pos.le)).trans_lt hN_log

private lemma isUniformlyHyperbolic_of_one_lt_sl2SpectralRadius {δ₀ η α : ℝ} {A : ℂ → SL2ℂ}
    {A_star : SL2ℂ} (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hρ : 1 < sl2SpectralRadius A_star) :
    IsUniformlyHyperbolic α (complexifiedSlice A 0) := by
  obtain ⟨hη_pos, _, B, hB_conj, hB_lim⟩ := isAlmostReducibleOn_iff.mp har
  obtain ⟨μ₁, μ₂, hsum, hprod, hmax_eq⟩ := exists_sl2_eigenvalues A_star
  have hex_dom : ∃ e₁ e₂ : ℂ,
      (A_star : Mat2ℂ).trace = e₁ + e₂ ∧ (A_star : Mat2ℂ).det = e₁ * e₂ ∧
        1 < ‖e₁‖ ∧ ‖e₂‖ < 1 := by
    rw [hmax_eq] at hρ
    have hdet1 : (A_star : Mat2ℂ).det = 1 := A_star.property
    have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    rcases lt_max_iff.mp hρ with h1 | h2
    · refine ⟨μ₁, μ₂, hsum.symm, hdet1.trans hprod.symm, h1, ?_⟩
      nlinarith [norm_nonneg μ₂]
    · refine ⟨μ₂, μ₁, by rw [add_comm]; exact hsum.symm,
        by rw [mul_comm]; exact hdet1.trans hprod.symm, h2, ?_⟩
      nlinarith [norm_nonneg μ₁]
  obtain ⟨e₁, e₂, htr, hdet, he₁_gt, he₂_lt⟩ := hex_dom
  have hne : e₁ ≠ e₂ := fun heq ↦ by rw [heq] at he₁_gt; linarith
  obtain ⟨P, Q, hPQ, hQP, hdiag⟩ := exists_inv_conj_diag_of_eigs htr hdet hne
  have hPQ_norm : 1 ≤ ‖P‖ * ‖Q‖ := by
    have hone : ‖(1 : Mat2ℂ)‖ = 1 := by rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
    calc (1 : ℝ) = ‖P * Q‖ := by rw [hPQ, hone]
      _ ≤ ‖P‖ * ‖Q‖ := Matrix.l2_opNorm_mul P Q
  have hP_pos : 0 < ‖P‖ := by nlinarith [norm_nonneg P, norm_nonneg Q]
  have hQ_pos : 0 < ‖Q‖ := by nlinarith [norm_nonneg P, norm_nonneg Q]
  set r₁ : ℝ := ‖e₁‖
  set r₂ : ℝ := ‖e₂‖
  set s : ℝ := (r₁ + 1) / 2
  have hs_gt1 : 1 < s := by dsimp [s]; linarith
  have hs_lt_r₁ : s < r₁ := by dsimp [s]; linarith
  have hr₂_lt_s : r₂ < s := he₂_lt.trans hs_gt1
  set δ : ℝ := min ((r₁ - s) / 4) ((s - r₂) / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have h2δ_1 : 2 * δ ≤ r₁ - s := by linarith [min_le_left ((r₁ - s) / 4) ((s - r₂) / 4)]
  have h2δ_2 : 2 * δ ≤ s - r₂ := by linarith [min_le_right ((r₁ - s) / 4) ((s - r₂) / 4)]
  set ε_k : ℝ := δ / (‖P‖ * ‖Q‖)
  have hε_k_pos : 0 < ε_k := div_pos hδ_pos (mul_pos hP_pos hQ_pos)
  obtain ⟨k, hk⟩ := (hB_lim ε_k hε_k_pos).exists
  rw [← (hB_conj k).isUniformlyHyperbolic_conjugateCocycle_iff α A, isUniformlyHyperbolic_iff]
  refine ⟨(‖P‖ * ‖Q‖)⁻¹, inv_pos.mpr (mul_pos hP_pos hQ_pos),
    Real.log s, Real.log_pos hs_gt1, fun x n _ ↦ ?_⟩
  let Ck : ℝ → SL2ℂ := complexifiedSlice (conjugateCocycle α (B k) A) 0
  let D : Mat2ℂ := Matrix.diagonal ![e₁, e₂]
  have hEk_norm : ∀ y : ℝ, ‖Q * (Ck y : Mat2ℂ) * P - D‖ ≤ δ := fun y ↦ by
    have hy_mem : (y : ℂ) ∈ horizontalStrip η := by simp [hη_pos]
    have hdiff : Q * (Ck y : Mat2ℂ) * P - D =
        Q * ((conjugateCocycle α (B k) A y : Mat2ℂ) - (A_star : Mat2ℂ)) * P := by
      have hCk : Ck y = conjugateCocycle α (B k) A y := complexifiedSlice_zero_apply _ y
      have hD_eq : D = Q * (A_star : Mat2ℂ) * P := hdiag.symm
      rw [hCk, hD_eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    calc ‖Q * ((conjugateCocycle α (B k) A y : Mat2ℂ) - (A_star : Mat2ℂ)) * P‖
        ≤ ‖Q * ((conjugateCocycle α (B k) A y : Mat2ℂ) - (A_star : Mat2ℂ))‖ * ‖P‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖(conjugateCocycle α (B k) A y : Mat2ℂ) - (A_star : Mat2ℂ)‖) * ‖P‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ε_k) * ‖P‖ := by gcongr; exact (hk y hy_mem).le
      _ = δ := by dsimp [ε_k]; field_simp [hP_pos.ne', hQ_pos.ne']
  have hcone_step : ∀ (y : ℝ) (w : Fin 2 → ℂ), ‖w 1‖ ≤ ‖w 0‖ →
      let w' := (Q * (Ck y : Mat2ℂ) * P).mulVec w
      s * ‖w 0‖ ≤ ‖w' 0‖ ∧ ‖w' 1‖ ≤ ‖w' 0‖ := by
    intro y w hw w'
    let E : Mat2ℂ := Q * (Ck y : Mat2ℂ) * P - D
    have hE_le : ‖E‖ ≤ δ := hEk_norm y
    have hw'_eq : w' = D.mulVec w + E.mulVec w := by
      dsimp [w', E]; rw [← Matrix.add_mulVec, add_sub_cancel]
    have hEw : ∀ i : Fin 2, ‖E.mulVec w i‖ ≤ 2 * δ * ‖w 0‖ := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have he0 : ‖E i 0‖ ≤ δ := (Matrix.norm_apply_le_l2_opNorm E i 0).trans hE_le
      have he1 : ‖E i 1‖ ≤ δ := (Matrix.norm_apply_le_l2_opNorm E i 1).trans hE_le
      calc ‖E i 0 * w 0 + E i 1 * w 1‖ ≤ ‖E i 0 * w 0‖ + ‖E i 1 * w 1‖ := norm_add_le _ _
        _ = ‖E i 0‖ * ‖w 0‖ + ‖E i 1‖ * ‖w 1‖ := by rw [norm_mul, norm_mul]
        _ ≤ δ * ‖w 0‖ + δ * ‖w 0‖ := by gcongr
        _ = 2 * δ * ‖w 0‖ := by ring
    have hw'0 : w' 0 = e₁ * w 0 + E.mulVec w 0 := by
      rw [hw'_eq, Pi.add_apply, Matrix.mulVec_diagonal]; rfl
    have hw'1 : w' 1 = e₂ * w 1 + E.mulVec w 1 := by
      rw [hw'_eq, Pi.add_apply, Matrix.mulVec_diagonal]; rfl
    have hlow0 : s * ‖w 0‖ ≤ ‖w' 0‖ := by
      have htri := norm_add_le (w' 0) (- E.mulVec w 0)
      have hcancel : w' 0 + - E.mulVec w 0 = e₁ * w 0 := by rw [hw'0]; ring
      rw [hcancel, norm_mul, norm_neg] at htri
      have he0 := hEw 0
      dsimp [r₁] at h2δ_1
      nlinarith [norm_nonneg (w 0)]
    have hhi1 : ‖w' 1‖ ≤ s * ‖w 0‖ := by
      rw [hw'1]
      calc ‖e₂ * w 1 + E.mulVec w 1‖ ≤ ‖e₂ * w 1‖ + ‖E.mulVec w 1‖ := norm_add_le _ _
        _ = r₂ * ‖w 1‖ + ‖E.mulVec w 1‖ := by rw [norm_mul]
        _ ≤ r₂ * ‖w 0‖ + 2 * δ * ‖w 0‖ := by gcongr; exact hEw 1
        _ ≤ s * ‖w 0‖ := by nlinarith [norm_nonneg (w 0), h2δ_2]
    exact ⟨hlow0, hhi1.trans hlow0⟩
  let v : ℕ → Fin 2 → ℂ := fun m ↦
    (Q * (qpIterate α Ck (m : ℤ) x : Mat2ℂ) * P).mulVec ![1, 0]
  have hv_def : ∀ m : ℕ, v m = (Q * (qpIterate α Ck (m : ℤ) x : Mat2ℂ) * P).mulVec ![1, 0] :=
    fun _ ↦ rfl
  have hv_ind : ∀ m : ℕ, s ^ m ≤ ‖v m 0‖ ∧ ‖v m 1‖ ≤ ‖v m 0‖ := by
    intro m
    induction m with
    | zero =>
      have hv0 : v 0 = ![1, 0] := by
        rw [hv_def 0, Nat.cast_zero, qpIterate_zero, Matrix.SpecialLinearGroup.coe_one,
          Matrix.mul_one, hQP, Matrix.one_mulVec]
      rw [hv0]; simp
    | succ m ih =>
      have hv_succ : v (m + 1) = (Q * (Ck (x + (m : ℝ) * α) : Mat2ℂ) * P).mulVec (v m) := by
        rw [hv_def (m + 1), hv_def m, qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mulVec_mulVec]
        refine congrArg (fun M : Mat2ℂ ↦ M.mulVec ![1, 0]) ?_
        calc Q * ((Ck (x + (m : ℝ) * α) : Mat2ℂ) * (qpIterate α Ck (m : ℤ) x : Mat2ℂ)) * P
            = Q * (Ck (x + (m : ℝ) * α) : Mat2ℂ) * (P * Q) *
                (qpIterate α Ck (m : ℤ) x : Mat2ℂ) * P := by
              rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * (Ck (x + (m : ℝ) * α) : Mat2ℂ) * P *
                (Q * (qpIterate α Ck (m : ℤ) x : Mat2ℂ) * P) := by
              simp only [Matrix.mul_assoc]
      obtain ⟨hstep_lo, hstep_cone⟩ := hcone_step (x + (m : ℝ) * α) (v m) ih.2
      rw [hv_succ]
      refine ⟨?_, hstep_cone⟩
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 (by positivity)).trans hstep_lo
  have hvn := (hv_ind n).1
  have hv_entry : v n 0 = (Q * (qpIterate α Ck (n : ℤ) x : Mat2ℂ) * P) 0 0 := by
    dsimp [v]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv_entry] at hvn
  have hprod_le : s ^ n ≤ ‖P‖ * ‖Q‖ * ‖(qpIterate α Ck (n : ℤ) x : Mat2ℂ)‖ := by
    calc s ^ n ≤ ‖(Q * (qpIterate α Ck (n : ℤ) x : Mat2ℂ) * P) 0 0‖ := hvn
      _ ≤ ‖Q * (qpIterate α Ck (n : ℤ) x : Mat2ℂ) * P‖ := Matrix.norm_apply_le_l2_opNorm _ 0 0
      _ ≤ ‖Q * (qpIterate α Ck (n : ℤ) x : Mat2ℂ)‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖(qpIterate α Ck (n : ℤ) x : Mat2ℂ)‖) * ‖P‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖P‖ * ‖Q‖ * ‖(qpIterate α Ck (n : ℤ) x : Mat2ℂ)‖ := by ring
  have hexp_eq : Real.exp (Real.log s * (n : ℝ)) = s ^ n := by
    rw [← Real.rpow_def_of_pos (by linarith : 0 < s), Real.rpow_natCast]
  rw [hexp_eq, inv_mul_le_iff₀ (mul_pos hP_pos hQ_pos)]
  exact hprod_le

/-- Hyperbolicity criterion for almost reducible analytic cocycles: $(\alpha, A)$ is uniformly
hyperbolic if and only if $\rho(A_*) > 1$. -/
theorem IsAlmostReducibleOn.isUniformlyHyperbolic_iff_one_lt_sl2SpectralRadius
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star) :
    IsUniformlyHyperbolic α (complexifiedSlice A 0) ↔ 1 < sl2SpectralRadius A_star := by
  refine ⟨fun huh ↦ ?_, isUniformlyHyperbolic_of_one_lt_sl2SpectralRadius har⟩
  rcases (one_le_sl2SpectralRadius A_star).eq_or_lt with hρ_eq | hρ_gt
  · exfalso
    have hδ₀_pos : 0 < δ₀ := (isAnalyticCocycle_iff.mp hA).1
    have hη_pos : 0 < η := (isAlmostReducibleOn_iff.mp har).1
    have h0_η : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨by linarith, hη_pos⟩
    have h0_δ : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀_pos⟩
    have hL0 := complexifiedLyapunov_eq_zero_of_spectralRadius_eq_one hA har hρ_eq.symm h0_η
    rw [complexifiedLyapunov_apply] at hL0
    have hpos := huh.qpLyapunov_pos
      (hA.continuous_complexifiedSlice h0_δ) (hA.periodic_complexifiedSlice h0_δ)
    linarith
  · exact hρ_gt

/-- Trace characterization of uniform hyperbolicity for almost reducible analytic cocycles:
$(\alpha, A)$ is uniformly hyperbolic if and only if $\mathrm{tr}(A_*) \notin [-2, 2]$. -/
theorem IsAlmostReducibleOn.isUniformlyHyperbolic_iff_trace
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star) :
    IsUniformlyHyperbolic α (complexifiedSlice A 0) ↔
      ¬ ((A_star : Mat2ℂ).trace.im = 0 ∧ (A_star : Mat2ℂ).trace.re ∈ Set.Icc (-2) 2) :=
  (har.isUniformlyHyperbolic_iff_one_lt_sl2SpectralRadius hA).trans
    (one_lt_sl2SpectralRadius_iff A_star)

/-- Every non-uniformly-hyperbolic almost reducible analytic cocycle has target spectral radius
$\rho(A_*) = 1$. -/
theorem IsAlmostReducibleOn.sl2SpectralRadius_eq_one_of_not_isUniformlyHyperbolic
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0)) :
    sl2SpectralRadius A_star = 1 := by
  have hnot_gt : ¬ (1 < sl2SpectralRadius A_star) :=
    mt (har.isUniformlyHyperbolic_iff_one_lt_sl2SpectralRadius hA).mpr hnh
  exact le_antisymm (not_lt.mp hnot_gt) (one_le_sl2SpectralRadius A_star)

/-- Vanishing of the complexified Lyapunov exponent $L(\alpha, A_\varepsilon) = 0$ on
$(-\eta, \eta)$ for any non-uniformly-hyperbolic cocycle almost reducible on $S_\eta$. -/
theorem IsAlmostReducibleOn.complexifiedLyapunov_eq_zero
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    complexifiedLyapunov α A ε = 0 :=
  complexifiedLyapunov_eq_zero_of_spectralRadius_eq_one hA har
    (har.sl2SpectralRadius_eq_one_of_not_isUniformlyHyperbolic hA hnh) hε

/-- Vanishing of Avila's acceleration $\omega(\alpha, A_\varepsilon) = 0$ on $(-\eta, \eta)$ for
any non-uniformly-hyperbolic cocycle almost reducible on $S_\eta$. -/
theorem IsAlmostReducibleOn.acceleration_eq_zero
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-η) η) :
    acceleration α A ε = 0 := by
  have hη_lt : η < δ₀ := (isAlmostReducibleOn_iff.mp har).2.1
  have hε_δ : ε ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hη_lt], by linarith [hε.2, hη_lt]⟩
  have ht := hA.tendsto_acceleration α hε_δ
  have hev : (fun h : ℝ ↦
      (complexifiedLyapunov α A (ε + h) - complexifiedLyapunov α A ε) /
        (2 * Real.pi * h)) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hε.2)] with h hh
    have hεh : ε + h ∈ Set.Ioo (-η) η := ⟨by linarith [hε.1, hh.1], by linarith [hh.2]⟩
    rw [har.complexifiedLyapunov_eq_zero hA hnh hε,
      har.complexifiedLyapunov_eq_zero hA hnh hεh, sub_self, zero_div]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

/-- Subcriticality of almost reducible real-slice analytic cocycles: if $(\alpha, A)$ is almost
reducible on $S_\eta$, satisfies `HasRealSlice A`, and is not uniformly hyperbolic, then
`IsSubcritical δ₀ α A` holds. -/
theorem IsAlmostReducibleOn.isSubcritical
    {δ₀ η α : ℝ} {A : ℂ → SL2ℂ} {A_star : SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducibleOn δ₀ η α A A_star)
    (hreal : HasRealSlice A) (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0)) :
    IsSubcritical δ₀ α A := by
  obtain ⟨hη_pos, hη_lt, _⟩ := isAlmostReducibleOn_iff.mp har
  exact isSubcritical_iff.mpr
    ⟨hA, hreal, hnh, η, ⟨hη_pos, hη_lt⟩, fun ε hε ↦ har.complexifiedLyapunov_eq_zero hA hnh hε⟩

/-- Existential form of subcriticality for almost reducible real-slice analytic cocycles. -/
theorem IsAlmostReducible.isSubcritical {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (har : IsAlmostReducible δ₀ α A)
    (hreal : HasRealSlice A) (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0)) :
    IsSubcritical δ₀ α A := by
  obtain ⟨η, A_star, har_on⟩ := isAlmostReducible_iff.mp har
  exact har_on.isSubcritical hA hreal hnh

/-! ### Concrete Nontrivial Separation Witnesses -/

/-- Hyperbolic diagonal matrix $\mathrm{diag}(2, 1/2) \in \mathrm{SL}(2, \mathbb{C})$. -/
noncomputable def hyperbolicDiagSL2 : SL2ℂ :=
  ⟨Matrix.of ![![2, 0], ![0, (2 : ℂ)⁻¹]], by rw [Matrix.det_fin_two]; norm_num⟩

/-- Definitional equality for `hyperbolicDiagSL2`. -/
lemma hyperbolicDiagSL2_def : hyperbolicDiagSL2 =
    ⟨Matrix.of ![![2, 0], ![0, (2 : ℂ)⁻¹]], by rw [Matrix.det_fin_two]; norm_num⟩ := rfl

/-- Underlying $2 \times 2$ complex matrix of `hyperbolicDiagSL2`. -/
@[simp] lemma coe_hyperbolicDiagSL2 :
    (hyperbolicDiagSL2 : Mat2ℂ) = Matrix.of ![![2, 0], ![0, (2 : ℂ)⁻¹]] := rfl

/-- Constant analytic hyperbolic cocycle $z \mapsto \mathrm{diag}(2, 1/2)$. -/
noncomputable def constHyperbolicCocycle : ℂ → SL2ℂ := fun _ ↦ hyperbolicDiagSL2

/-- Definitional equality for `constHyperbolicCocycle`. -/
lemma constHyperbolicCocycle_def : constHyperbolicCocycle = fun _ : ℂ ↦ hyperbolicDiagSL2 := rfl

/-- Pointwise evaluation `constHyperbolicCocycle z = hyperbolicDiagSL2`. -/
@[simp, grind =] lemma constHyperbolicCocycle_apply (z : ℂ) :
    constHyperbolicCocycle z = hyperbolicDiagSL2 := rfl

/-- Constant analytic identity cocycle $z \mapsto I_2$. -/
def constIdentityCocycle : ℂ → SL2ℂ := fun _ ↦ 1

/-- Definitional equality for `constIdentityCocycle`. -/
lemma constIdentityCocycle_def : constIdentityCocycle = fun _ : ℂ ↦ (1 : SL2ℂ) := rfl

/-- Pointwise evaluation `constIdentityCocycle z = 1`. -/
@[simp, grind =] lemma constIdentityCocycle_apply (z : ℂ) : constIdentityCocycle z = 1 := rfl

/-- `constHyperbolicCocycle` is an analytic cocycle with real slice on every strip
$\delta_0 > 0$. -/
theorem isAnalyticCocycle_constHyperbolicCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    IsAnalyticCocycle δ₀ constHyperbolicCocycle ∧ HasRealSlice constHyperbolicCocycle := by
  refine ⟨isAnalyticCocycle_iff.mpr ⟨hδ₀, differentiableOn_const _, fun _ _ ↦ rfl⟩,
    hasRealSlice_iff.mpr fun _ i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp

/-- `constHyperbolicCocycle` is uniformly hyperbolic for every frequency $\alpha \in \mathbb{R}$. -/
theorem isUniformlyHyperbolic_constHyperbolicCocycle (α : ℝ) :
    IsUniformlyHyperbolic α (complexifiedSlice constHyperbolicCocycle 0) := by
  refine isUniformlyHyperbolic_iff.mpr
    ⟨1, zero_lt_one, Real.log 2, Real.log_pos one_lt_two, fun x n _ ↦ ?_⟩
  have hiter : ∀ k : ℕ, (qpIterate α (complexifiedSlice constHyperbolicCocycle 0) (k : ℤ) x :
      Mat2ℂ) 0 0 = (2 : ℂ) ^ k := by
    intro k; induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, ih x]; simp [pow_succ']
  have hentry := Matrix.norm_apply_le_l2_opNorm
    (qpIterate α (complexifiedSlice constHyperbolicCocycle 0) (n : ℤ) x : Mat2ℂ) 0 0
  rw [hiter n] at hentry
  have hnorm_ge : (2 : ℝ) ^ n ≤
      ‖(qpIterate α (complexifiedSlice constHyperbolicCocycle 0) (n : ℤ) x : Mat2ℂ)‖ := by
    simpa using hentry
  linarith [show 1 * Real.exp (Real.log 2 * (n : ℝ)) = (2 : ℝ) ^ n by
    rw [one_mul, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]]

/-- `constIdentityCocycle` is an analytic cocycle on $S_{\delta_0}$ ($\delta_0 > 0$) that is not
uniformly hyperbolic and lies in Avila's subcritical regime. -/
theorem isSubcritical_constIdentityCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    IsSubcritical δ₀ α constIdentityCocycle := by
  have hana : IsAnalyticCocycle δ₀ constIdentityCocycle :=
    isAnalyticCocycle_iff.mpr ⟨hδ₀, differentiableOn_const _, fun _ _ ↦ rfl⟩
  have hreal : HasRealSlice constIdentityCocycle := hasRealSlice_iff.mpr fun _ i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hL0 : ∀ ε : ℝ, complexifiedLyapunov α constIdentityCocycle ε = 0 := fun ε ↦ by
    have hone : ‖(1 : Mat2ℂ)‖ = 1 := by rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
    refine le_antisymm ?_ (by rw [complexifiedLyapunov_apply]; exact qpLyapunov_nonneg α _)
    rw [complexifiedLyapunov_apply, qpLyapunov_def]
    refine csInf_le ⟨0, ?_⟩ ⟨1, Set.mem_Ici.mpr le_rfl, by simp [hone]⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg n)
  have hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice constIdentityCocycle 0) := fun huh ↦ by
    have hcont : Continuous (complexifiedSlice constIdentityCocycle 0) := continuous_const
    have hper : Function.Periodic (complexifiedSlice constIdentityCocycle 0) 1 := fun _ ↦ by simp
    have hz0 := hL0 0; rw [complexifiedLyapunov_apply] at hz0
    linarith [huh.qpLyapunov_pos hcont hper]
  exact isSubcritical_iff.mpr
    ⟨hana, hreal, hnh, δ₀ / 2, ⟨half_pos hδ₀, half_lt_self hδ₀⟩, fun ε _ ↦ hL0 ε⟩

/-- Negative witness: `constIdentityCocycle` is not uniformly hyperbolic for any frequency
$\alpha \in \mathbb{R}$. -/
theorem not_isUniformlyHyperbolic_constIdentityCocycle (α : ℝ) :
    ¬ IsUniformlyHyperbolic α (complexifiedSlice constIdentityCocycle 0) :=
  (isSubcritical_iff.mp (isSubcritical_constIdentityCocycle zero_lt_one α)).2.2.1

/-- Negative witness: `constHyperbolicCocycle` is not almost reducible to $I_2$ on any strip
$S_\eta \subset S_{\delta_0}$. -/
theorem not_isAlmostReducibleOn_constHyperbolic_one (δ₀ η α : ℝ) :
    ¬ IsAlmostReducibleOn δ₀ η α constHyperbolicCocycle 1 := fun har ↦ by
  have hδ₀ : 0 < δ₀ := har.1.trans har.2.1
  have hA := (isAnalyticCocycle_constHyperbolicCocycle hδ₀).1
  have hrad := (har.isUniformlyHyperbolic_iff_one_lt_sl2SpectralRadius hA).mp
    (isUniformlyHyperbolic_constHyperbolicCocycle α)
  have hone : sl2SpectralRadius (1 : SL2ℂ) = 1 :=
    (sl2SpectralRadius_eq_one_iff 1).mpr (by simp)
  linarith

/-- Constant identity map is a holomorphic strip conjugacy on every strip $\eta > 0$. -/
theorem isStripConjugacy_constIdentity {η : ℝ} (hη : 0 < η) :
    IsStripConjugacy η constIdentityCocycle :=
  isStripConjugacy_iff.mpr ⟨hη, differentiableOn_const _, 1, Or.inl rfl, fun _ _ ↦ by simp⟩

/-- Every constant cocycle is almost reducible to itself via identity conjugacies. -/
theorem isAlmostReducibleOn_const {δ₀ η : ℝ} (hη : 0 < η) (hηδ : η < δ₀) (α : ℝ) (M : SL2ℂ) :
    IsAlmostReducibleOn δ₀ η α (fun _ ↦ M) M := by
  refine isAlmostReducibleOn_iff.mpr
    ⟨hη, hηδ, fun _ ↦ constIdentityCocycle, fun _ ↦ isStripConjugacy_constIdentity hη,
      fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ ?_⟩
  simpa [conjugateCocycle_apply] using hε

/-- Non-periodic shear $z \mapsto \begin{psmallmatrix} 1 & z \\ 0 & 1 \end{psmallmatrix}$ is not a
strip conjugacy on $S_\eta$ ($\eta > 0$). -/
theorem not_isStripConjugacy_shear {η : ℝ} (hη : 0 < η) :
    ¬ IsStripConjugacy η
      (fun z : ℂ ↦ (⟨Matrix.of ![![1, z], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩ :
        SL2ℂ)) := by
  intro h
  obtain ⟨_, _, _, _, hper⟩ := isStripConjugacy_iff.mp h
  have hval := hper 0 (by simp [hη])
  have h00 := congrArg (fun M : Mat2ℂ ↦ M 0 0) hval
  have h01 := congrArg (fun M : Mat2ℂ ↦ M 0 1) hval
  simp only [zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
    mul_one, Matrix.cons_val_one, mul_zero] at h00 h01
  exact one_ne_zero h01

end AlmostReducibility

end TransferCocycle
