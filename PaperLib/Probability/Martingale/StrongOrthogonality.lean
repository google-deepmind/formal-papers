module

public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.Martingale.Transform.Isometry
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Holder

/-!
# Square-Integrable Martingales, Covariation Brackets, and Strong Orthogonality

General $L^2$ theory of martingales on preordered filtrations, continuous-time $[t_0, T]$ Doob $L^2$
maximal inequality, general covariation brackets, strongly orthogonal martingales, mutually strongly
orthogonal families, and finite-probability-space non-vacuity/non-tautology witnesses.

## Main declarations

* `MeasureTheory.IsL2Martingale`, `MeasureTheory.IsCenteredL2Martingale`,
  `MeasureTheory.martingaleL2Inner`, `MeasureTheory.martingaleL2NormSq`,
  `MeasureTheory.Martingale.integral_norm_sq_mono`,
  `MeasureTheory.Martingale.sSup_integral_norm_sq_Icc`.
* `MeasureTheory.Martingale.memLp_sSup_abs_Icc_of_le`,
  `MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_of_le`.
* `MeasureTheory.IsCovariationBracket`,
  `ProbabilityTheory.isCovariationBracket_of_isPredictableQuadVar`.
* `MeasureTheory.IsStronglyOrthogonalMartingales`,
  `MeasureTheory.IsL2Martingale.tfae_isStronglyOrthogonalMartingales`,
  `MeasureTheory.isStronglyOrthogonalMartingales_iff_isCovariationBracket_zero`,
  `MeasureTheory.IsStronglyOrthogonalMartingales.martingaleL2Inner_eq_zero`,
  `MeasureTheory.IsStronglyOrthogonalMartingales.martingaleL2NormSq_add_eq`.
* `MeasureTheory.IsPairwiseStronglyOrthogonal`,
  `MeasureTheory.IsPairwiseStronglyOrthogonal.martingaleL2NormSq_finset_sum_eq`,
  `MeasureTheory.AreMutuallyStronglyOrthogonal`.
* `MeasureTheory.exists_isCenteredL2Martingale_bool`,
  `MeasureTheory.exists_isL2Martingale_not_isCenteredL2Martingale_bool`,
  `MeasureTheory.exists_adapted_memLp_not_isL2Martingale_bool`,
  `MeasureTheory.exists_stronglyOrthogonalMartingales_finTwo`,
  `MeasureTheory.exists_not_isStronglyOrthogonalMartingales_self_finTwo`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Square-integrable and centered $L^2$ martingales -/

section L2Martingales

variable {Ω I E : Type*} {mΩ : MeasurableSpace Ω} [Preorder I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I} {M N : I → Ω → E}

/-- A process `M : I → Ω → E` is a square-integrable `(ℱ, P)`-martingale if it is an
`(ℱ, P)`-martingale and every marginal `M t` belongs to `L²(P; E)`. -/
def IsL2Martingale (ℱ : Filtration I mΩ) (P : Measure Ω) (M : I → Ω → E) : Prop :=
  Martingale M ℱ P ∧ ∀ t, MemLp (M t) 2 P

@[simp, grind =]
theorem isL2Martingale_iff :
    IsL2Martingale ℱ P M ↔ Martingale M ℱ P ∧ ∀ t, MemLp (M t) 2 P := Iff.rfl

/-- The zero process is a square-integrable martingale. -/
theorem isL2Martingale_zero (ℱ : Filtration I mΩ) (P : Measure Ω) :
    IsL2Martingale ℱ P (0 : I → Ω → E) := ⟨martingale_zero E ℱ P, fun _ ↦ MemLp.zero⟩

/-- On a finite measure space, every constant process is a square-integrable martingale. -/
theorem isL2Martingale_const (ℱ : Filtration I mΩ) (P : Measure Ω) [IsFiniteMeasure P] (x : E) :
    IsL2Martingale ℱ P (fun _ _ ↦ x) := ⟨martingale_const ℱ P x, fun _ ↦ memLp_const x⟩

section CompleteSpace

variable [CompleteSpace E]

/-- Sum of two square-integrable martingales. -/
theorem IsL2Martingale.add (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N) :
    IsL2Martingale ℱ P (M + N) := ⟨hM.1.add hN.1, fun t ↦ (hM.2 t).add (hN.2 t)⟩

/-- Negation of a square-integrable martingale. -/
theorem IsL2Martingale.neg (hM : IsL2Martingale ℱ P M) : IsL2Martingale ℱ P (-M) :=
  ⟨hM.1.neg, fun t ↦ (hM.2 t).neg⟩

/-- Difference of two square-integrable martingales. -/
theorem IsL2Martingale.sub (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N) :
    IsL2Martingale ℱ P (M - N) := ⟨hM.1.sub hN.1, fun t ↦ (hM.2 t).sub (hN.2 t)⟩

/-- Scalar multiple of a square-integrable martingale. -/
theorem IsL2Martingale.smul (c : ℝ) (hM : IsL2Martingale ℱ P M) :
    IsL2Martingale ℱ P (c • M) := ⟨hM.1.smul c, fun t ↦ (hM.2 t).const_smul c⟩

/-- Transfer `IsL2Martingale` across `P`-almost-everywhere equal strongly adapted processes. -/
theorem IsL2Martingale.congr (hM : IsL2Martingale ℱ P M) (hN_sa : StronglyAdapted ℱ N)
    (h_eq : ∀ t, M t =ᵐ[P] N t) : IsL2Martingale ℱ P N :=
  ⟨hM.1.congr hN_sa h_eq, fun t ↦ (hM.2 t).ae_eq (h_eq t)⟩

/-- Total expectation invariance for a square-integrable martingale on a σ-finite filtration. -/
theorem IsL2Martingale.integral_eq [SigmaFiniteFiltration P ℱ] (hM : IsL2Martingale ℱ P M)
    {s t : I} (hst : s ≤ t) : ∫ ω, M s ω ∂P = ∫ ω, M t ω ∂P := by
  simpa only [Measure.restrict_univ] using hM.1.setIntegral_eq hst MeasurableSet.univ

end CompleteSpace

/-- A process `M : I → Ω → E` is a centered square-integrable `(ℱ, P)`-martingale starting at `t₀`
if it is an `IsL2Martingale` and `M t₀ =ᵐ[P] 0`. -/
def IsCenteredL2Martingale (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M : I → Ω → E) : Prop :=
  IsL2Martingale ℱ P M ∧ M t₀ =ᵐ[P] 0

@[simp, grind =]
theorem isCenteredL2Martingale_iff :
    IsCenteredL2Martingale ℱ P t₀ M ↔ IsL2Martingale ℱ P M ∧ M t₀ =ᵐ[P] 0 := Iff.rfl

/-- The zero process is a centered square-integrable martingale. -/
theorem isCenteredL2Martingale_zero (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) :
    IsCenteredL2Martingale ℱ P t₀ (0 : I → Ω → E) :=
  ⟨isL2Martingale_zero ℱ P, EventuallyEq.rfl⟩

section CenteredComplete

variable [CompleteSpace E]

/-- Sum of two centered square-integrable martingales at `t₀`. -/
theorem IsCenteredL2Martingale.add (hM : IsCenteredL2Martingale ℱ P t₀ M)
    (hN : IsCenteredL2Martingale ℱ P t₀ N) : IsCenteredL2Martingale ℱ P t₀ (M + N) :=
  ⟨hM.1.add hN.1, by filter_upwards [hM.2, hN.2] with ω hm hn; simp [hm, hn]⟩

/-- Negation of a centered square-integrable martingale at `t₀`. -/
theorem IsCenteredL2Martingale.neg (hM : IsCenteredL2Martingale ℱ P t₀ M) :
    IsCenteredL2Martingale ℱ P t₀ (-M) :=
  ⟨hM.1.neg, hM.2.mono fun _ hω ↦ by simp [hω]⟩

/-- Difference of two centered square-integrable martingales at `t₀`. -/
theorem IsCenteredL2Martingale.sub (hM : IsCenteredL2Martingale ℱ P t₀ M)
    (hN : IsCenteredL2Martingale ℱ P t₀ N) : IsCenteredL2Martingale ℱ P t₀ (M - N) :=
  ⟨hM.1.sub hN.1, by filter_upwards [hM.2, hN.2] with ω hm hn; simp [hm, hn]⟩

/-- Scalar multiple of a centered square-integrable martingale at `t₀`. -/
theorem IsCenteredL2Martingale.smul (c : ℝ) (hM : IsCenteredL2Martingale ℱ P t₀ M) :
    IsCenteredL2Martingale ℱ P t₀ (c • M) :=
  ⟨hM.1.smul c, hM.2.mono fun _ hω ↦ by simp [hω]⟩

/-- Transfer `IsCenteredL2Martingale` across `P`-almost-everywhere equal adapted processes. -/
theorem IsCenteredL2Martingale.congr (hM : IsCenteredL2Martingale ℱ P t₀ M)
    (hN_sa : StronglyAdapted ℱ N) (h_eq : ∀ t, M t =ᵐ[P] N t) :
    IsCenteredL2Martingale ℱ P t₀ N :=
  ⟨hM.1.congr hN_sa h_eq, (h_eq t₀).symm.trans hM.2⟩

/-- A centered `L²` martingale has zero expectation at every time `t ≥ t₀`. -/
theorem IsCenteredL2Martingale.integral_eq_zero [SigmaFiniteFiltration P ℱ]
    (hM : IsCenteredL2Martingale ℱ P t₀ M) {t : I} (ht : t₀ ≤ t) : ∫ ω, M t ω ∂P = 0 := by
  rw [← hM.1.integral_eq ht, integral_congr_ae hM.2]; simp

end CenteredComplete

end L2Martingales

/-! ### $L^2$ inner product, squared norm, and second-moment monotonicity -/

section L2InnerAndNormSq

variable {Ω I E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]

private lemma integrable_inner_of_memLp_two [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

/-- The $L^2(P)$ inner product $\int_\Omega \langle M_T(\omega), N_T(\omega) \rangle \, dP(\omega)$
at horizon `T` for Hilbert-space processes `M, N : I → Ω → E`. -/
def martingaleL2Inner [InnerProductSpace ℝ E] (P : Measure Ω) (T : I) (M N : I → Ω → E) : ℝ :=
  ∫ ω, inner ℝ (M T ω) (N T ω) ∂P

/-- Definitional equation for `MeasureTheory.martingaleL2Inner`. -/
theorem martingaleL2Inner_def [InnerProductSpace ℝ E] (P : Measure Ω) (T : I) :
    martingaleL2Inner P T = fun M N : I → Ω → E ↦ ∫ ω, inner ℝ (M T ω) (N T ω) ∂P := rfl

@[simp, grind =] theorem martingaleL2Inner_apply [InnerProductSpace ℝ E] (P : Measure Ω) (T : I)
    (M N : I → Ω → E) : martingaleL2Inner P T M N = ∫ ω, inner ℝ (M T ω) (N T ω) ∂P := rfl

/-- The squared $L^2(P)$ norm $\int_\Omega \|M_T(\omega)\|^2 \, dP(\omega)$ at horizon `T`. -/
def martingaleL2NormSq (P : Measure Ω) (T : I) (M : I → Ω → E) : ℝ := ∫ ω, ‖M T ω‖ ^ 2 ∂P

/-- Definitional equation for `MeasureTheory.martingaleL2NormSq`. -/
theorem martingaleL2NormSq_def (P : Measure Ω) (T : I) :
    martingaleL2NormSq P T = fun M : I → Ω → E ↦ ∫ ω, ‖M T ω‖ ^ 2 ∂P := rfl

@[simp, grind =] theorem martingaleL2NormSq_apply (P : Measure Ω) (T : I) (M : I → Ω → E) :
    martingaleL2NormSq P T M = ∫ ω, ‖M T ω‖ ^ 2 ∂P := rfl

section InnerProduct

variable [InnerProductSpace ℝ E] {T : I} {M M₁ M₂ N N₁ N₂ : I → Ω → E}

/-- Self-inner product recovers the squared $L^2$ norm. -/
theorem martingaleL2Inner_self (P : Measure Ω) (T : I) (M : I → Ω → E) :
    martingaleL2Inner P T M M = martingaleL2NormSq P T M := by
  simp only [martingaleL2Inner_apply, martingaleL2NormSq_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of `martingaleL2Inner`. -/
theorem martingaleL2Inner_comm (P : Measure Ω) (T : I) (M N : I → Ω → E) :
    martingaleL2Inner P T M N = martingaleL2Inner P T N M := by
  simp only [martingaleL2Inner_apply]; congr 1 with ω; exact real_inner_comm (N T ω) (M T ω)

/-- Left additivity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_add_left (hM₁ : MemLp (M₁ T) 2 P) (hM₂ : MemLp (M₂ T) 2 P)
    (hN : MemLp (N T) 2 P) :
    martingaleL2Inner P T (M₁ + M₂) N =
      martingaleL2Inner P T M₁ N + martingaleL2Inner P T M₂ N := by
  simp only [martingaleL2Inner_apply, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_inner_of_memLp_two hM₁ hN) (integrable_inner_of_memLp_two hM₂ hN)

/-- Right additivity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_add_right (hM : MemLp (M T) 2 P) (hN₁ : MemLp (N₁ T) 2 P)
    (hN₂ : MemLp (N₂ T) 2 P) :
    martingaleL2Inner P T M (N₁ + N₂) =
      martingaleL2Inner P T M N₁ + martingaleL2Inner P T M N₂ := by
  rw [martingaleL2Inner_comm, martingaleL2Inner_add_left hN₁ hN₂ hM, martingaleL2Inner_comm,
    martingaleL2Inner_comm P T N₂ M]

/-- Left subtraction linearity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_sub_left (hM₁ : MemLp (M₁ T) 2 P) (hM₂ : MemLp (M₂ T) 2 P)
    (hN : MemLp (N T) 2 P) :
    martingaleL2Inner P T (M₁ - M₂) N =
      martingaleL2Inner P T M₁ N - martingaleL2Inner P T M₂ N := by
  simp only [martingaleL2Inner_apply, Pi.sub_apply, inner_sub_left]
  exact integral_sub (integrable_inner_of_memLp_two hM₁ hN) (integrable_inner_of_memLp_two hM₂ hN)

/-- Right subtraction linearity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_sub_right (hM : MemLp (M T) 2 P) (hN₁ : MemLp (N₁ T) 2 P)
    (hN₂ : MemLp (N₂ T) 2 P) :
    martingaleL2Inner P T M (N₁ - N₂) =
      martingaleL2Inner P T M N₁ - martingaleL2Inner P T M N₂ := by
  rw [martingaleL2Inner_comm, martingaleL2Inner_sub_left hN₁ hN₂ hM, martingaleL2Inner_comm,
    martingaleL2Inner_comm P T N₂ M]

/-- Left scalar linearity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_smul_left (c : ℝ) (P : Measure Ω) (T : I) (M N : I → Ω → E) :
    martingaleL2Inner P T (c • M) N = c * martingaleL2Inner P T M N := by
  simp only [martingaleL2Inner_apply, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- Right scalar linearity of `martingaleL2Inner`. -/
theorem martingaleL2Inner_smul_right (c : ℝ) (P : Measure Ω) (T : I) (M N : I → Ω → E) :
    martingaleL2Inner P T M (c • N) = c * martingaleL2Inner P T M N := by
  simp only [martingaleL2Inner_apply, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

/-- Polarization expansion for `martingaleL2NormSq P T (M + N)`. -/
theorem martingaleL2NormSq_add (hM : MemLp (M T) 2 P) (hN : MemLp (N T) 2 P) :
    martingaleL2NormSq P T (M + N) =
      martingaleL2NormSq P T M + 2 * martingaleL2Inner P T M N + martingaleL2NormSq P T N := by
  rw [← martingaleL2Inner_self, martingaleL2Inner_add_left hM hN (hM.add hN),
    martingaleL2Inner_add_right hM hM hN, martingaleL2Inner_add_right hN hM hN,
    martingaleL2Inner_self, martingaleL2Inner_self, martingaleL2Inner_comm P T N M]; ring

/-- Polarization expansion for `martingaleL2NormSq P T (M - N)`. -/
theorem martingaleL2NormSq_sub (hM : MemLp (M T) 2 P) (hN : MemLp (N T) 2 P) :
    martingaleL2NormSq P T (M - N) =
      martingaleL2NormSq P T M - 2 * martingaleL2Inner P T M N + martingaleL2NormSq P T N := by
  rw [← martingaleL2Inner_self, martingaleL2Inner_sub_left hM hN (hM.sub hN),
    martingaleL2Inner_sub_right hM hM hN, martingaleL2Inner_sub_right hN hM hN,
    martingaleL2Inner_self, martingaleL2Inner_self, martingaleL2Inner_comm P T N M]; ring

end InnerProduct

/-- Nonnegativity of `martingaleL2NormSq`. -/
theorem martingaleL2NormSq_nonneg (P : Measure Ω) (T : I) (M : I → Ω → E) :
    0 ≤ martingaleL2NormSq P T M := integral_nonneg fun _ ↦ sq_nonneg _

/-- The squared $L^2$ norm of the zero process is zero. -/
theorem martingaleL2NormSq_zero (P : Measure Ω) (T : I) :
    martingaleL2NormSq P T (0 : I → Ω → E) = 0 := by simp [martingaleL2NormSq_apply]

/-- Quadratic scaling of `martingaleL2NormSq` under real scalar multiplication. -/
theorem martingaleL2NormSq_smul [NormedSpace ℝ E] (c : ℝ) (P : Measure Ω) (T : I)
    (M : I → Ω → E) : martingaleL2NormSq P T (c • M) = c ^ 2 * martingaleL2NormSq P T M := by
  simp only [martingaleL2NormSq_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, integral_const_mul]

/-- For an `L²(P)` random variable `M T`, `martingaleL2NormSq P T M = 0` iff `M T =ᵐ[P] 0`. -/
theorem martingaleL2NormSq_eq_zero_iff {T : I} {M : I → Ω → E} (hM : MemLp (M T) 2 P) :
    martingaleL2NormSq P T M = 0 ↔ M T =ᵐ[P] 0 := by
  rw [martingaleL2NormSq_apply,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hM.integrable_norm_pow two_ne_zero)]
  exact ⟨fun h ↦ h.mono fun ω hω ↦ by simpa using hω, fun h ↦ h.mono fun ω hω ↦ by simp [hω]⟩

/-- For two `IsL2Martingale`s agreeing in `L²(P)` at horizon `T`, `M t =ᵐ[P] N t` for `t ≤ T`. -/
theorem IsL2Martingale.ae_eq_of_normSq_sub_eq_zero [Preorder I] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration I mΩ} {T : I} {M N : I → Ω → E}
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N)
    (h0 : martingaleL2NormSq P T (M - N) = 0) {t : I} (ht : t ≤ T) : M t =ᵐ[P] N t := by
  have hT : M T =ᵐ[P] N T :=
    ((martingaleL2NormSq_eq_zero_iff ((hM.2 T).sub (hN.2 T))).mp h0).mono
      fun _ hω ↦ sub_eq_zero.mp hω
  exact (hM.1.condExp_ae_eq ht).symm.trans ((condExp_congr_ae hT).trans (hN.1.condExp_ae_eq ht))

section SecondMomentMono

variable [Preorder I] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration I mΩ} {M : I → Ω → E}

/-- Second-moment monotonicity for a Banach-valued martingale: if `s ≤ t` and `M t ∈ L²(P; E)`,
then `∫ ω, ‖M s ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M t ω‖ ^ 2 ∂P`. -/
theorem Martingale.integral_norm_sq_mono (hM : Martingale M ℱ P) {s t : I} (hst : s ≤ t)
    (ht : MemLp (M t) 2 P) : ∫ ω, ‖M s ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M t ω‖ ^ 2 ∂P := by
  have hcongr : ∫ ω, ‖M s ω‖ ^ 2 ∂P = ∫ ω, ‖P[M t | ℱ s] ω‖ ^ (2 : ℝ) ∂P :=
    integral_congr_ae <| (hM.condExp_ae_eq hst).mono fun _ hω ↦ by
      dsimp only; rw [hω, Real.rpow_two]
  have hr : ∫ ω, ‖M t ω‖ ^ 2 ∂P = ∫ ω, ‖M t ω‖ ^ (2 : ℝ) ∂P := by simp_rw [Real.rpow_two]
  rw [hcongr, hr]
  exact integral_norm_condExp_rpow_le (m := ℱ s) (μ := P) (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa only [Real.rpow_two] using ht.integrable_norm_pow two_ne_zero)

/-- On any interval `[t₀, T]` with `t₀ ≤ T`, the supremum of second moments of a martingale equals
its terminal second moment `martingaleL2NormSq P T M`. -/
theorem Martingale.sSup_integral_norm_sq_Icc (hM : Martingale M ℱ P) {t₀ T : I}
    (ht₀ : t₀ ≤ T) (hMT : MemLp (M T) 2 P) :
    sSup ((fun t ↦ ∫ ω, ‖M t ω‖ ^ 2 ∂P) '' Set.Icc t₀ T) = martingaleL2NormSq P T M := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨∫ ω, ‖M T ω‖ ^ 2 ∂P, T, ⟨ht₀, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; exact hM.integral_norm_sq_mono ht.2 hMT
  · refine le_csSup ⟨martingaleL2NormSq P T M, ?_⟩ ⟨T, ⟨ht₀, le_rfl⟩, rfl⟩
    rintro _ ⟨t, ht, rfl⟩; exact hM.integral_norm_sq_mono ht.2 hMT

end SecondMomentMono

end L2InnerAndNormSq

/-! ### Continuous-time $[t_0, T]$ Doob $L^2$ maximal inequality on `ℝ≥0` -/

section ContinuousDoobMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ}

private def shiftedFiltration (ℱ : Filtration ℝ≥0 mΩ) (t₀ T : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq s := ℱ (min (t₀ + s) T)
  mono' _ _ hij := ℱ.mono (min_le_min (add_le_add_right hij t₀) le_rfl)
  le' s := ℱ.le (min (t₀ + s) T)

private lemma martingale_shiftedClamped (hM : Martingale M ℱ P) (t₀ T : ℝ≥0) :
    Martingale (fun s ω ↦ M (min (t₀ + s) T) ω) (shiftedFiltration ℱ t₀ T) P :=
  ⟨fun s ↦ hM.stronglyAdapted (min (t₀ + s) T),
    fun hij ↦ hM.condExp_ae_eq (min_le_min (add_le_add_right hij t₀) le_rfl)⟩

private lemma image_abs_shiftedClamped_eq {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T) (f : ℝ≥0 → ℝ) :
    (fun s ↦ |f (min (t₀ + s) T)|) '' Set.Icc 0 (T - t₀) = (fun t ↦ |f t|) '' Set.Icc t₀ T := by
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩
    have hle : t₀ + s ≤ T := (add_le_add_right hs.2 t₀).trans_eq (add_tsub_cancel_of_le ht₀)
    exact ⟨t₀ + s, ⟨le_self_add, hle⟩, by dsimp only; rw [min_eq_left hle]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - t₀, ⟨zero_le, tsub_le_tsub_right ht.2 t₀⟩, ?_⟩
    dsimp only; rw [add_tsub_cancel_of_le ht.1, min_eq_left ht.2]

/-- **Continuous-time `[t₀, T]` Doob `L²` maximal integrability**: for an a.s.-continuous
`ℝ≥0`-indexed real martingale `M` with `M T ∈ L²(P)` and `t₀ ≤ T`, the running maximum
`sSup ((fun t ↦ |M t ω|) '' Set.Icc t₀ T)` belongs to `L²(P)`. -/
theorem Martingale.memLp_sSup_abs_Icc_of_le [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T)
    (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc t₀ T)) 2 P := by
  have hc' : ∀ᵐ ω ∂P, Continuous (fun s ↦ M (min (t₀ + s) T) ω) :=
    hc.mono fun _ hω ↦ hω.comp ((continuous_const.add continuous_id').min continuous_const)
  have hMT' : MemLp (M (min (t₀ + (T - t₀)) T)) 2 P := by
    simpa only [add_tsub_cancel_of_le ht₀, min_self] using hMT
  simpa only [show ∀ ω, (fun s ↦ |M (min (t₀ + s) T) ω|) '' Set.Icc 0 (T - t₀) =
    (fun t ↦ |M t ω|) '' Set.Icc t₀ T from fun ω ↦ image_abs_shiftedClamped_eq ht₀ (M · ω)]
    using (martingale_shiftedClamped hM t₀ T).memLp_sSup_abs_Icc hc' (T - t₀) hMT'

/-- **Continuous-time `[t₀, T]` Doob `L²` maximal inequality**: for an a.s.-continuous
`ℝ≥0`-indexed real martingale `M` with `M T ∈ L²(P)` and `t₀ ≤ T`,
`∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc t₀ T)) ^ 2 ∂P ≤ 4 * martingaleL2NormSq P T M`. -/
theorem Martingale.integral_sq_sSup_abs_Icc_of_le [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T)
    (hMT : MemLp (M T) 2 P) :
    ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc t₀ T)) ^ 2 ∂P ≤ 4 * martingaleL2NormSq P T M := by
  have hc' : ∀ᵐ ω ∂P, Continuous (fun s ↦ M (min (t₀ + s) T) ω) :=
    hc.mono fun _ hω ↦ hω.comp ((continuous_const.add continuous_id').min continuous_const)
  have hMT' : MemLp (M (min (t₀ + (T - t₀)) T)) 2 P := by
    simpa only [add_tsub_cancel_of_le ht₀, min_self] using hMT
  simpa only [show ∀ ω, (fun s ↦ |M (min (t₀ + s) T) ω|) '' Set.Icc 0 (T - t₀) =
      (fun t ↦ |M t ω|) '' Set.Icc t₀ T from fun ω ↦ image_abs_shiftedClamped_eq ht₀ (M · ω),
    add_tsub_cancel_of_le ht₀, min_self, martingaleL2NormSq_apply, Real.norm_eq_abs, sq_abs]
    using (martingale_shiftedClamped hM t₀ T).integral_sq_sSup_abs_Icc_le hc' (T - t₀) hMT'

end ContinuousDoobMaximal

/-! ### General covariation brackets -/

section CovariationBracket

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} [Preorder I]
  {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I} {M M₁ M₂ N N₁ N₂ A A₁ A₂ : I → Ω → ℝ}

/-- `IsCovariationBracket ℱ P t₀ M N A` holds when `A` is a strongly adapted, `L¹(P)`-integrable
process vanishing `P`-almost surely at `t₀`, both `M t` and `N t` belong to `L²(P)` for every `t`,
and `t ↦ ω ↦ M t ω * N t ω - A t ω` is an `(ℱ, P)`-martingale. -/
def IsCovariationBracket (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M N A : I → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ A ∧ (∀ t, Integrable (A t) P) ∧ (A t₀ =ᵐ[P] 0) ∧
    (∀ t, MemLp (M t) 2 P) ∧ (∀ t, MemLp (N t) 2 P) ∧
    Martingale (fun t ω ↦ M t ω * N t ω - A t ω) ℱ P

@[simp, grind =]
theorem isCovariationBracket_iff :
    IsCovariationBracket ℱ P t₀ M N A ↔
      StronglyAdapted ℱ A ∧ (∀ t, Integrable (A t) P) ∧ (A t₀ =ᵐ[P] 0) ∧
        (∀ t, MemLp (M t) 2 P) ∧ (∀ t, MemLp (N t) 2 P) ∧
        Martingale (fun t ω ↦ M t ω * N t ω - A t ω) ℱ P := Iff.rfl

/-- Symmetry of `IsCovariationBracket` in the two processes `M` and `N`. -/
theorem IsCovariationBracket.symm (h : IsCovariationBracket ℱ P t₀ M N A) :
    IsCovariationBracket ℱ P t₀ N M A :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, by simpa only [mul_comm] using h.2.2.2.2.2⟩

/-- The zero process has zero covariation bracket with any `L²(P)` process on the right. -/
theorem isCovariationBracket_zero_right (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (hM : ∀ t, MemLp (M t) 2 P) : IsCovariationBracket ℱ P t₀ M 0 0 :=
  ⟨stronglyAdapted_zero ℝ ℱ, fun _ ↦ integrable_zero _ _ _, EventuallyEq.rfl, hM,
    fun _ ↦ MemLp.zero, by
    simpa only [show (0 : I → Ω → ℝ) = fun _ _ ↦ 0 from rfl, mul_zero, sub_zero] using
      martingale_zero ℝ ℱ P⟩

/-- The zero process has zero covariation bracket with any `L²(P)` process on the left. -/
theorem isCovariationBracket_zero_left (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (hN : ∀ t, MemLp (N t) 2 P) : IsCovariationBracket ℱ P t₀ 0 N 0 :=
  (isCovariationBracket_zero_right ℱ P t₀ hN).symm

/-- Scaling the left process by `c : ℝ` scales the covariation bracket by `c`. -/
theorem IsCovariationBracket.const_mul_left (h : IsCovariationBracket ℱ P t₀ M N A) (c : ℝ) :
    IsCovariationBracket ℱ P t₀ (fun t ω ↦ c * M t ω) N (fun t ω ↦ c * A t ω) := by
  refine ⟨fun t ↦ (h.1 t).const_mul c, fun t ↦ (h.2.1 t).const_mul c,
    h.2.2.1.mono fun ω hω ↦ by simp [hω], fun t ↦ (h.2.2.2.1 t).const_mul c, h.2.2.2.2.1, ?_⟩
  have hsmul : (fun t ω ↦ c * M t ω * N t ω - c * A t ω) =
      c • fun t ω ↦ M t ω * N t ω - A t ω := by ext t ω; simp [smul_eq_mul]; ring
  rw [hsmul]; exact h.2.2.2.2.2.smul c

/-- Scaling the right process by `c : ℝ` scales the covariation bracket by `c`. -/
theorem IsCovariationBracket.const_mul_right (h : IsCovariationBracket ℱ P t₀ M N A) (c : ℝ) :
    IsCovariationBracket ℱ P t₀ M (fun t ω ↦ c * N t ω) (fun t ω ↦ c * A t ω) :=
  (h.symm.const_mul_left c).symm

/-- Left additivity of `IsCovariationBracket`. -/
theorem IsCovariationBracket.add_left (h₁ : IsCovariationBracket ℱ P t₀ M₁ N A₁)
    (h₂ : IsCovariationBracket ℱ P t₀ M₂ N A₂) :
    IsCovariationBracket ℱ P t₀ (M₁ + M₂) N (A₁ + A₂) := by
  refine ⟨h₁.1.add h₂.1, fun t ↦ (h₁.2.1 t).add (h₂.2.1 t),
    by filter_upwards [h₁.2.2.1, h₂.2.2.1] with ω hω₁ hω₂; simp [hω₁, hω₂],
    fun t ↦ (h₁.2.2.2.1 t).add (h₂.2.2.2.1 t), h₁.2.2.2.2.1, ?_⟩
  have hadd : (fun t ω ↦ (M₁ + M₂) t ω * N t ω - (A₁ + A₂) t ω) =
      (fun t ω ↦ M₁ t ω * N t ω - A₁ t ω) + fun t ω ↦ M₂ t ω * N t ω - A₂ t ω := by
    ext t ω; simp [add_mul]; ring
  rw [hadd]; exact h₁.2.2.2.2.2.add h₂.2.2.2.2.2

/-- Transfer `IsCovariationBracket` across `P`-almost-everywhere equal processes at each time. -/
theorem IsCovariationBracket.congr (h : IsCovariationBracket ℱ P t₀ M₁ N₁ A₁)
    (hA₂_sa : StronglyAdapted ℱ A₂) (hM : ∀ t, M₁ t =ᵐ[P] M₂ t)
    (hN : ∀ t, N₁ t =ᵐ[P] N₂ t) (hA : ∀ t, A₁ t =ᵐ[P] A₂ t)
    (hMN₂_sa : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ M₂ t ω * N₂ t ω)) :
    IsCovariationBracket ℱ P t₀ M₂ N₂ A₂ := by
  refine ⟨hA₂_sa, fun t ↦ (h.2.1 t).congr (hA t), (hA t₀).symm.trans h.2.2.1,
    fun t ↦ (h.2.2.2.1 t).ae_eq (hM t), fun t ↦ (h.2.2.2.2.1 t).ae_eq (hN t),
    h.2.2.2.2.2.congr (fun t ↦ (hMN₂_sa t).sub (hA₂_sa t)) fun t ↦ ?_⟩
  filter_upwards [hM t, hN t, hA t] with ω hm hn ha; rw [hm, hn, ha]

end CovariationBracket

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- Any `ProbabilityTheory.IsPredictableQuadVar` for a process `M` whose marginals lie in `L²(P)`
yields a self-covariation bracket `IsCovariationBracket ℱ P 0 M M A`. -/
theorem isCovariationBracket_of_isPredictableQuadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsPredictableQuadVar ℱ P M A) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P) :
    IsCovariationBracket ℱ P 0 M M A :=
  ⟨h.stronglyAdapted, h.integrable, h.zero_ae_eq, hL2, hL2, by
    simpa only [sq] using h.martingale_sq_sub⟩

end ProbabilityTheory

namespace MeasureTheory

/-! ### Strong orthogonality of square-integrable martingales -/

section StrongOrthogonality

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} [Preorder I]
  {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I} {M M₁ M₂ N N₁ N₂ : I → Ω → ℝ}

/-- Two square-integrable `(ℱ, P)`-martingales `M` and `N` are strongly orthogonal starting at
`t₀` if `t ↦ ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω` is an `(ℱ, P)`-martingale. -/
def IsStronglyOrthogonalMartingales (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M N : I → Ω → ℝ) : Prop :=
  IsL2Martingale ℱ P M ∧ IsL2Martingale ℱ P N ∧
    Martingale (fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) ℱ P

@[simp, grind =]
theorem isStronglyOrthogonalMartingales_iff :
    IsStronglyOrthogonalMartingales ℱ P t₀ M N ↔
      IsL2Martingale ℱ P M ∧ IsL2Martingale ℱ P N ∧
        Martingale (fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) ℱ P := Iff.rfl

/-- Symmetry of strong orthogonality. -/
theorem IsStronglyOrthogonalMartingales.symm (h : IsStronglyOrthogonalMartingales ℱ P t₀ M N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ N M :=
  ⟨h.2.1, h.1, by simpa only [mul_comm] using h.2.2⟩

/-- Every square-integrable martingale is strongly orthogonal to `0`. -/
theorem isStronglyOrthogonalMartingales_zero_right (t₀ : I) (hM : IsL2Martingale ℱ P M) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M 0 :=
  ⟨hM, isL2Martingale_zero ℱ P, by
    simpa only [show (0 : I → Ω → ℝ) = fun _ _ ↦ 0 from rfl, mul_zero, sub_zero] using
      martingale_zero ℝ ℱ P⟩

/-- `0` is strongly orthogonal to every square-integrable martingale. -/
theorem isStronglyOrthogonalMartingales_zero_left (t₀ : I) (hN : IsL2Martingale ℱ P N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ 0 N :=
  (isStronglyOrthogonalMartingales_zero_right t₀ hN).symm

/-- Left additivity of strong orthogonality. -/
theorem IsStronglyOrthogonalMartingales.add_left
    (h₁ : IsStronglyOrthogonalMartingales ℱ P t₀ M₁ N)
    (h₂ : IsStronglyOrthogonalMartingales ℱ P t₀ M₂ N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (M₁ + M₂) N := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1, ?_⟩
  have hadd : (fun t ω ↦ (M₁ + M₂) t ω * N t ω - (M₁ + M₂) t₀ ω * N t₀ ω) =
      (fun t ω ↦ M₁ t ω * N t ω - M₁ t₀ ω * N t₀ ω) +
        fun t ω ↦ M₂ t ω * N t ω - M₂ t₀ ω * N t₀ ω := by ext t ω; simp only [Pi.add_apply]; ring
  rw [hadd]; exact h₁.2.2.add h₂.2.2

/-- Right additivity of strong orthogonality. -/
theorem IsStronglyOrthogonalMartingales.add_right
    (h₁ : IsStronglyOrthogonalMartingales ℱ P t₀ M N₁)
    (h₂ : IsStronglyOrthogonalMartingales ℱ P t₀ M N₂) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M (N₁ + N₂) := (h₁.symm.add_left h₂.symm).symm

/-- Left scalar scaling of strong orthogonality. -/
theorem IsStronglyOrthogonalMartingales.smul_left (c : ℝ)
    (h : IsStronglyOrthogonalMartingales ℱ P t₀ M N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (c • M) N := by
  refine ⟨h.1.smul c, h.2.1, ?_⟩
  have hsmul : (fun t ω ↦ (c • M) t ω * N t ω - (c • M) t₀ ω * N t₀ ω) =
      c • fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω := by
    ext t ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul]; exact h.2.2.smul c

/-- Right scalar scaling of strong orthogonality. -/
theorem IsStronglyOrthogonalMartingales.smul_right (c : ℝ)
    (h : IsStronglyOrthogonalMartingales ℱ P t₀ M N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M (c • N) := (h.symm.smul_left c).symm

/-- Finite sums preserve strong orthogonality in the left argument. -/
theorem IsStronglyOrthogonalMartingales.finset_sum_left {κ : Type*} (s : Finset κ)
    {M : κ → I → Ω → ℝ} (hN : IsL2Martingale ℱ P N)
    (hM : ∀ i ∈ s, IsStronglyOrthogonalMartingales ℱ P t₀ (M i) N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (∑ i ∈ s, M i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isStronglyOrthogonalMartingales_zero_left t₀ hN
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add_left
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- Finite sums preserve strong orthogonality in the right argument. -/
theorem IsStronglyOrthogonalMartingales.finset_sum_right {κ : Type*} (s : Finset κ)
    {N : κ → I → Ω → ℝ} (hM : IsL2Martingale ℱ P M)
    (hN : ∀ i ∈ s, IsStronglyOrthogonalMartingales ℱ P t₀ M (N i)) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M (∑ i ∈ s, N i) :=
  (IsStronglyOrthogonalMartingales.finset_sum_left s hM fun i hi ↦ (hN i hi).symm).symm

section TFAEAndPythagoras

variable [SigmaFiniteFiltration P ℱ]

private lemma condExp_mul_increment_zero_of_martingale {s t : I} {U : Ω → ℝ} {V : I → Ω → ℝ}
    (hU_sm : StronglyMeasurable[ℱ s] U) (hU_L2 : MemLp U 2 P)
    (hV : IsL2Martingale ℱ P V) (hst : s ≤ t) :
    P[fun ω ↦ U ω * (V t ω - V s ω) | ℱ s] =ᵐ[P] 0 := by
  have hpull : P[fun ω ↦ U ω * (V t ω - V s ω) | ℱ s] =ᵐ[P]
      fun ω ↦ U ω * P[V t - V s | ℱ s] ω :=
    condExp_mul_of_stronglyMeasurable_left hU_sm (hU_L2.integrable_mul ((hV.2 t).sub (hV.2 s)))
      ((hV.1.integrable t).sub (hV.1.integrable s))
  have hinc0 : P[V t - V s | ℱ s] =ᵐ[P] 0 := by
    refine (condExp_sub (hV.1.integrable t) (hV.1.integrable s) (ℱ s)).trans ?_
    have hce := condExp_of_stronglyMeasurable (ℱ.le s) (hV.1.stronglyMeasurable s)
      (hV.1.integrable s)
    filter_upwards [hV.1.condExp_ae_eq hst] with ω h1
    simp only [Pi.sub_apply, Pi.zero_apply, h1, hce, sub_self]
  filter_upwards [hpull, hinc0] with ω hp hz
  simp only [Pi.zero_apply] at hz ⊢; rw [hp, hz, mul_zero]

/-- **Four-way characterization of strong orthogonality** for two square-integrable martingales `M`
and `N` on a σ-finite filtration with initial bound `∀ t, t₀ ≤ t`. -/
theorem IsL2Martingale.tfae_isStronglyOrthogonalMartingales
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N) (ht₀ : ∀ t, t₀ ≤ t) :
    List.TFAE
      [IsStronglyOrthogonalMartingales ℱ P t₀ M N,
       Martingale (fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) ℱ P,
       ∀ s t, s ≤ t → P[fun ω ↦ (M t ω - M s ω) * (N t ω - N s ω) | ℱ s] =ᵐ[P] 0,
       ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
         ∫ ω in A, (M t ω - M s ω) * (N t ω - N s ω) ∂P = 0] := by
  have hint_inc (s t : I) : Integrable (fun ω ↦ (M t ω - M s ω) * (N t ω - N s ω)) P :=
    ((hM.2 t).sub (hM.2 s)).integrable_mul ((hN.2 t).sub (hN.2 s))
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h.2.2, fun h ↦ ⟨hM, hN, h⟩⟩
  tfae_have 2 → 3 := fun hMN s t hst ↦ by
    let Z : I → Ω → ℝ := fun u ω ↦ M u ω * N u ω - M t₀ ω * N t₀ ω
    have hpt : (fun ω ↦ (M t ω - M s ω) * (N t ω - N s ω)) =
        (((Z t - Z s) - fun ω ↦ M s ω * (N t ω - N s ω)) -
          fun ω ↦ N s ω * (M t ω - M s ω)) := by ext ω; simp only [Z, Pi.sub_apply]; ring
    have hZ_int : Integrable (Z t - Z s) P := (hMN.integrable t).sub (hMN.integrable s)
    have h1_int : Integrable (fun ω ↦ M s ω * (N t ω - N s ω)) P :=
      (hM.2 s).integrable_mul ((hN.2 t).sub (hN.2 s))
    have h2_int : Integrable (fun ω ↦ N s ω * (M t ω - M s ω)) P :=
      (hN.2 s).integrable_mul ((hM.2 t).sub (hM.2 s))
    have hZ0 : P[Z t - Z s | ℱ s] =ᵐ[P] 0 := by
      refine (condExp_sub (hMN.integrable t) (hMN.integrable s) (ℱ s)).trans ?_
      have hce := condExp_of_stronglyMeasurable (ℱ.le s) (hMN.stronglyMeasurable s)
        (hMN.integrable s)
      filter_upwards [hMN.condExp_ae_eq hst] with ω h1
      simp only [Pi.sub_apply, Pi.zero_apply, h1, hce, sub_self]
    have h1 := condExp_mul_increment_zero_of_martingale (hM.1.stronglyMeasurable s) (hM.2 s) hN hst
    have h2 := condExp_mul_increment_zero_of_martingale (hN.1.stronglyMeasurable s) (hN.2 s) hM hst
    rw [hpt]
    refine (condExp_sub (hZ_int.sub h1_int) h2_int (ℱ s)).trans ?_
    refine ((condExp_sub hZ_int h1_int (ℱ s)).sub EventuallyEq.rfl).trans ?_
    filter_upwards [hZ0, h1, h2] with ω hz h1ω h2ω
    simp only [Pi.sub_apply, Pi.zero_apply] at hz h1ω h2ω ⊢; rw [hz, h1ω, h2ω, sub_zero, sub_zero]
  tfae_have 3 → 4 := fun h3 s t hst A hA ↦ by
    rw [← setIntegral_condExp (ℱ.le s) (hint_inc s t) hA,
      setIntegral_congr_ae (ℱ.le s A hA) ((h3 s t hst).mono fun _ hω _ ↦ hω)]
    simp
  tfae_have 4 → 3 := fun h4 s t hst ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint_inc s t)
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero).symm
    simpa only [Pi.zero_apply, integral_zero] using (h4 s t hst A hA).symm
  tfae_have 3 → 2 := fun h3 ↦ by
    have h0_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ M t₀ ω * N t₀ ω) := fun t ↦
      ((hM.1.stronglyMeasurable t₀).mono (ℱ.mono (ht₀ t))).mul
        ((hN.1.stronglyMeasurable t₀).mono (ℱ.mono (ht₀ t)))
    refine ⟨fun t ↦ ((hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t)).sub (h0_sm t),
      fun {s t} hst ↦ ?_⟩
    have hpt : (fun ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) =
        (((fun ω ↦ M s ω * N s ω - M t₀ ω * N t₀ ω) +
          fun ω ↦ (M t ω - M s ω) * (N t ω - N s ω)) +
          fun ω ↦ M s ω * (N t ω - N s ω)) + fun ω ↦ N s ω * (M t ω - M s ω) := by
      ext ω; simp only [Pi.add_apply]; ring
    have hbase_int : Integrable (fun ω ↦ M s ω * N s ω - M t₀ ω * N t₀ ω) P :=
      ((hM.2 s).integrable_mul (hN.2 s)).sub ((hM.2 t₀).integrable_mul (hN.2 t₀))
    have h1_int : Integrable (fun ω ↦ M s ω * (N t ω - N s ω)) P :=
      (hM.2 s).integrable_mul ((hN.2 t).sub (hN.2 s))
    have h2_int : Integrable (fun ω ↦ N s ω * (M t ω - M s ω)) P :=
      (hN.2 s).integrable_mul ((hM.2 t).sub (hM.2 s))
    have hbase_ce : P[fun ω ↦ M s ω * N s ω - M t₀ ω * N t₀ ω | ℱ s] =
        fun ω ↦ M s ω * N s ω - M t₀ ω * N t₀ ω :=
      condExp_of_stronglyMeasurable (ℱ.le s)
        (((hM.1.stronglyMeasurable s).mul (hN.1.stronglyMeasurable s)).sub (h0_sm s)) hbase_int
    have h1_ce := condExp_mul_increment_zero_of_martingale
      (hM.1.stronglyMeasurable s) (hM.2 s) hN hst
    have h2_ce := condExp_mul_increment_zero_of_martingale
      (hN.1.stronglyMeasurable s) (hN.2 s) hM hst
    rw [hpt]
    refine (condExp_add ((hbase_int.add (hint_inc s t)).add h1_int) h2_int (ℱ s)).trans ?_
    refine (((condExp_add (hbase_int.add (hint_inc s t)) h1_int (ℱ s)).trans
      ((condExp_add hbase_int (hint_inc s t) (ℱ s)).add EventuallyEq.rfl)).add
        EventuallyEq.rfl).trans ?_
    filter_upwards [h3 s t hst, h1_ce, h2_ce] with ω h3ω h1ω h2ω
    simp only [Pi.add_apply, Pi.zero_apply] at h3ω h1ω h2ω ⊢
    rw [hbase_ce, h3ω, h1ω, h2ω, add_zero, add_zero, add_zero]
  tfae_finish

/-- If `M` and `N` are strongly orthogonal and `M t₀ * N t₀ =ᵐ[P] 0`, then `M T` and `N T` are
orthogonal in `L²(P)` for every `T ≥ t₀`. -/
theorem IsStronglyOrthogonalMartingales.martingaleL2Inner_eq_zero
    (h : IsStronglyOrthogonalMartingales ℱ P t₀ M N)
    (h0 : (fun ω ↦ M t₀ ω * N t₀ ω) =ᵐ[P] 0) {T : I} (ht₀ : t₀ ≤ T) :
    martingaleL2Inner P T M N = 0 := by
  have heq : ∫ ω, (M T ω * N T ω - M t₀ ω * N t₀ ω) ∂P = 0 := by
    have hset : ∫ ω, (M T ω * N T ω - M t₀ ω * N t₀ ω) ∂P =
        ∫ ω, (M t₀ ω * N t₀ ω - M t₀ ω * N t₀ ω) ∂P := by
      simpa only [Measure.restrict_univ] using (h.2.2.setIntegral_eq ht₀ MeasurableSet.univ).symm
    simpa only [sub_self, integral_zero] using hset
  have hsub : ∫ ω, (M T ω * N T ω - M t₀ ω * N t₀ ω) ∂P =
      ∫ ω, M T ω * N T ω ∂P - ∫ ω, M t₀ ω * N t₀ ω ∂P :=
    integral_sub ((h.1.2 T).integrable_mul (h.2.1.2 T)) ((h.1.2 t₀).integrable_mul (h.2.1.2 t₀))
  rw [hsub, integral_congr_ae h0] at heq
  simp only [Pi.zero_apply, integral_zero, sub_zero] at heq
  simpa only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using heq

/-- **Pythagorean identity** for strongly orthogonal `L²` martingales when `M t₀ * N t₀ =ᵐ[P] 0`
and `t₀ ≤ T`. -/
theorem IsStronglyOrthogonalMartingales.martingaleL2NormSq_add_eq
    (h : IsStronglyOrthogonalMartingales ℱ P t₀ M N)
    (h0 : (fun ω ↦ M t₀ ω * N t₀ ω) =ᵐ[P] 0) {T : I} (ht₀ : t₀ ≤ T) :
    martingaleL2NormSq P T (M + N) = martingaleL2NormSq P T M + martingaleL2NormSq P T N := by
  rw [martingaleL2NormSq_add (h.1.2 T) (h.2.1.2 T), h.martingaleL2Inner_eq_zero h0 ht₀, mul_zero,
    add_zero]

end TFAEAndPythagoras

/-- Equivalence between strong orthogonality and having zero covariation bracket when `∀ t, t₀ ≤ t`
and at least one of `M, N` vanishes `P`-almost surely at `t₀`. -/
theorem isStronglyOrthogonalMartingales_iff_isCovariationBracket_zero
    (ht₀ : ∀ t, t₀ ≤ t) (hinit : M t₀ =ᵐ[P] 0 ∨ N t₀ =ᵐ[P] 0) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M N ↔
      IsL2Martingale ℱ P M ∧ IsL2Martingale ℱ P N ∧ IsCovariationBracket ℱ P t₀ M N 0 := by
  have hprod0 : (fun ω ↦ M t₀ ω * N t₀ ω) =ᵐ[P] 0 := by
    rcases hinit with hm | hn
    · exact hm.mono fun ω hω ↦ by simp [hω]
    · exact hn.mono fun ω hω ↦ by simp [hω]
  constructor
  · rintro ⟨hM, hN, hMN⟩
    have hsa : StronglyAdapted ℱ (fun t ω ↦ M t ω * N t ω - (0 : I → Ω → ℝ) t ω) := fun t ↦
      ((hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t)).sub stronglyMeasurable_const
    refine ⟨hM, hN, stronglyAdapted_zero ℝ ℱ, fun _ ↦ integrable_zero _ _ _, EventuallyEq.rfl,
      hM.2, hN.2, hMN.congr hsa fun t ↦ ?_⟩
    filter_upwards [hprod0] with ω hω; simp [hω]
  · rintro ⟨hM, hN, hcov⟩
    have h_sa : StronglyAdapted ℱ (fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) := fun t ↦
      ((hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t)).sub
        (((hM.1.stronglyMeasurable t₀).mono (ℱ.mono (ht₀ t))).mul
          ((hN.1.stronglyMeasurable t₀).mono (ℱ.mono (ht₀ t))))
    refine ⟨hM, hN, hcov.2.2.2.2.2.congr h_sa fun t ↦ ?_⟩
    filter_upwards [hprod0] with ω hω; simp [hω]

end StrongOrthogonality

/-! ### Pairwise and mutually strongly orthogonal families -/

section MutuallyStronglyOrthogonal

variable {Ω I κ κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω} [Preorder I]
  {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I}

/-- A family `M : κ → I → Ω → ℝ` is pairwise strongly orthogonal if `M i` and `M j` are strongly
orthogonal for all distinct indices `i ≠ j`. -/
def IsPairwiseStronglyOrthogonal (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M : κ → I → Ω → ℝ) : Prop :=
  Pairwise fun i j ↦ IsStronglyOrthogonalMartingales ℱ P t₀ (M i) (M j)

@[simp, grind =]
theorem isPairwiseStronglyOrthogonal_iff {M : κ → I → Ω → ℝ} :
    IsPairwiseStronglyOrthogonal ℱ P t₀ M ↔
      Pairwise fun i j ↦ IsStronglyOrthogonalMartingales ℱ P t₀ (M i) (M j) := Iff.rfl

/-- **Finite-sum Pythagorean theorem** for a pairwise strongly orthogonal family `M` vanishing at
`t₀` on `s`: `martingaleL2NormSq P T (∑ i ∈ s, M i) = ∑ i ∈ s, martingaleL2NormSq P T (M i)`. -/
theorem IsPairwiseStronglyOrthogonal.martingaleL2NormSq_finset_sum_eq
    [SigmaFiniteFiltration P ℱ] {M : κ → I → Ω → ℝ}
    (hM : IsPairwiseStronglyOrthogonal ℱ P t₀ M) {s : Finset κ}
    (h0 : ∀ i ∈ s, M i t₀ =ᵐ[P] 0) {T : I} (ht₀ : t₀ ≤ T) :
    martingaleL2NormSq P T (∑ i ∈ s, M i) = ∑ i ∈ s, martingaleL2NormSq P T (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact martingaleL2NormSq_zero P T
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have ha_L2 : IsL2Martingale ℱ P (M a) := (@hM a b fun h_eq ↦ ha (h_eq ▸ hb)).1
      have hs_orth : IsStronglyOrthogonalMartingales ℱ P t₀ (M a) (∑ i ∈ s, M i) :=
        IsStronglyOrthogonalMartingales.finset_sum_right s ha_L2
          fun i hi ↦ @hM a i fun h_eq ↦ ha (h_eq ▸ hi)
      have hprod0 : (fun ω ↦ M a t₀ ω * (∑ i ∈ s, M i) t₀ ω) =ᵐ[P] 0 :=
        (h0 a (Finset.mem_insert_self a s)).mono fun ω hω ↦ by simp [hω]
      rw [hs_orth.martingaleL2NormSq_add_eq hprod0 ht₀,
        ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))]

/-- Two indexed families `M : κ₁ → I → Ω → ℝ` and `N : κ₂ → I → Ω → ℝ` are mutually strongly
orthogonal if every `M i` is strongly orthogonal to every `N j`. -/
def AreMutuallyStronglyOrthogonal (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M : κ₁ → I → Ω → ℝ) (N : κ₂ → I → Ω → ℝ) : Prop :=
  ∀ i j, IsStronglyOrthogonalMartingales ℱ P t₀ (M i) (N j)

@[simp, grind =]
theorem areMutuallyStronglyOrthogonal_iff {M : κ₁ → I → Ω → ℝ} {N : κ₂ → I → Ω → ℝ} :
    AreMutuallyStronglyOrthogonal ℱ P t₀ M N ↔
      ∀ i j, IsStronglyOrthogonalMartingales ℱ P t₀ (M i) (N j) := Iff.rfl

/-- Finite sums of mutually strongly orthogonal families remain strongly orthogonal. -/
theorem AreMutuallyStronglyOrthogonal.finset_sum {M : κ₁ → I → Ω → ℝ} {N : κ₂ → I → Ω → ℝ}
    (h : AreMutuallyStronglyOrthogonal ℱ P t₀ M N) {s : Finset κ₁} {u : Finset κ₂}
    (hM : ∀ i ∈ s, IsL2Martingale ℱ P (M i)) (hN : ∀ j ∈ u, IsL2Martingale ℱ P (N j)) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (∑ i ∈ s, M i) (∑ j ∈ u, N j) := by
  have hMsum : IsL2Martingale ℱ P (∑ i ∈ s, M i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using isL2Martingale_zero ℱ P
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hM a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
  exact IsStronglyOrthogonalMartingales.finset_sum_right u hMsum fun j hj ↦
    IsStronglyOrthogonalMartingales.finset_sum_left s (hN j hj) fun i _ ↦ h i j

end MutuallyStronglyOrthogonal

/-! ### Non-vacuity and non-tautology witnesses on `[Nontrivial]` probability spaces -/

section Witnesses

private noncomputable abbrev fairCoinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable abbrev twoCoinMeasure : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ fairCoinProb

private def twoCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' _ _ hij := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs; exacts [bot_le, le_rfl]

private def twoCoinWalk (i : Fin 2) (n : ℕ) (ω : Fin 2 → Bool) : ℝ :=
  if n = 0 then 0 else if ω i then 1 else -1

private lemma stronglyAdapted_twoCoinWalk (i : Fin 2) :
    StronglyAdapted twoCoinFiltration (twoCoinWalk i) := fun n ↦ by
  cases n with
  | zero => change StronglyMeasurable[⊥] (fun _ ↦ (0 : ℝ)); exact stronglyMeasurable_const
  | succ n =>
    change StronglyMeasurable (fun ω : Fin 2 → Bool ↦ if ω i then (1 : ℝ) else -1)
    exact Measurable.stronglyMeasurable <|
      Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i))
        measurable_const measurable_const

private lemma memLp_twoCoinWalk (i : Fin 2) (n : ℕ) :
    MemLp (twoCoinWalk i n) 2 twoCoinMeasure :=
  MemLp.of_bound
    ((stronglyAdapted_twoCoinWalk i n).mono (twoCoinFiltration.le n)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by dsimp only [twoCoinWalk]; split_ifs <;> norm_num)

private lemma integral_twoCoinMeasure (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoCoinMeasure = (1 / 4 : ℝ) *
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  have hcomp : ∫ ω, f ω ∂twoCoinMeasure =
      ∫ p : Bool × Bool, f (MeasurableEquiv.finTwoArrow.symm p)
        ∂(fairCoinProb.prod fairCoinProb) :=
    ((measurePreserving_finTwoArrow fairCoinProb).symm.integral_comp' f).symm
  rw [hcomp, integral_prod _ Integrable.of_finite]
  simp only [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]
  have hpair (a b : Bool) : MeasurableEquiv.finTwoArrow.symm (a, b) = ![a, b] := by
    ext j; fin_cases j <;> rfl
  simp only [hpair]; norm_num; ring

private lemma martingale_twoCoinFiltration_of_eq_one {X : ℕ → (Fin 2 → Bool) → ℝ}
    (hadp : StronglyAdapted twoCoinFiltration X) (hconst : ∀ n, X (n + 1) = X 1)
    (hint : ∫ ω, X 1 ω ∂twoCoinMeasure = ∫ ω, X 0 ω ∂twoCoinMeasure) :
    Martingale X twoCoinFiltration twoCoinMeasure := by
  rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
  intro s t hst A hA
  cases s with
  | zero =>
    change MeasurableSet[⊥] A at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · cases t with | zero => rfl | succ t => simp only [Measure.restrict_univ, hconst t, hint]
  | succ s => cases t with | zero => omega | succ t => rw [hconst s, hconst t]

private lemma martingale_twoCoinWalk (i : Fin 2) :
    Martingale (twoCoinWalk i) twoCoinFiltration twoCoinMeasure :=
  martingale_twoCoinFiltration_of_eq_one (stronglyAdapted_twoCoinWalk i) (fun _ ↦ rfl) <| by
    rw [integral_twoCoinMeasure, integral_twoCoinMeasure]; fin_cases i <;> simp [twoCoinWalk]

private lemma memLp_fairCoinWalk (n : ℕ) : MemLp (fairCoinWalk n) 2 fairCoinProb :=
  MemLp.of_bound
    ((martingale_fairCoinWalk.stronglyMeasurable n).mono
      (fairCoinFiltration.le n)).aestronglyMeasurable
    1 (.of_forall fun b ↦ by cases n <;> cases b <;> simp)

/-- Non-vacuity witness on `Bool`: there exist a probability measure `μ`, a filtration `ℱ`, and a
non-constant centered `L²` martingale `M : ℕ → Bool → ℝ` with strictly positive `L²` norm. -/
theorem exists_isCenteredL2Martingale_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ), Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      IsCenteredL2Martingale ℱ μ 0 M ∧ M 1 true ≠ M 1 false ∧ 0 < martingaleL2NormSq μ 1 M := by
  refine ⟨fairCoinProb, fairCoinFiltration, fairCoinWalk, inferInstance, inferInstance,
    ⟨⟨martingale_fairCoinWalk, memLp_fairCoinWalk⟩, .of_forall fun b ↦ by simp⟩,
    by simp; norm_num, ?_⟩
  simp only [martingaleL2NormSq_apply, fairCoinWalk_succ, Real.norm_eq_abs, sq_abs,
    ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]; norm_num

/-- Non-tautology witness on `Bool`: an `IsL2Martingale` need not be centered. -/
theorem exists_isL2Martingale_not_isCenteredL2Martingale_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ), Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      IsL2Martingale ℱ μ M ∧ ¬ IsCenteredL2Martingale ℱ μ 0 M ∧ M 1 true ≠ M 1 false := by
  let M : ℕ → Bool → ℝ := fun n b ↦ fairCoinWalk n b + 1
  have h1 : IsL2Martingale fairCoinFiltration fairCoinProb fairCoinWalk :=
    ⟨martingale_fairCoinWalk, memLp_fairCoinWalk⟩
  refine ⟨fairCoinProb, fairCoinFiltration, M, inferInstance, inferInstance,
    h1.add (isL2Martingale_const fairCoinFiltration fairCoinProb 1), ?_, by simp [M]⟩
  intro hcent
  have h0 : ∫ b, M 0 b ∂fairCoinProb = 0 := by rw [integral_congr_ae hcent.2]; simp
  have h1' : ∫ b, M 0 b ∂fairCoinProb = 1 := by
    simp only [M, fairCoinWalk_zero, zero_add, ProbabilityTheory.integral_bernoulliMeasure,
      smul_eq_mul]; norm_num
  linarith

/-- Non-tautology witness on `Bool`: an adapted process with `L²` marginals need not be an
`IsL2Martingale`. -/
theorem exists_adapted_memLp_not_isL2Martingale_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ), Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ M ∧ (∀ n, MemLp (M n) 2 μ) ∧ ¬ IsL2Martingale ℱ μ M := by
  let M : ℕ → Bool → ℝ := fun n _ ↦ (n : ℝ)
  refine ⟨fairCoinProb, fairCoinFiltration, M, inferInstance, inferInstance,
    fun _ ↦ stronglyMeasurable_const, fun n ↦ memLp_const (n : ℝ), fun hL2 ↦ ?_⟩
  have heq := hL2.integral_eq (Nat.zero_le 1); simp [M] at heq

private lemma isCenteredL2Martingale_twoCoinWalk (i : Fin 2) :
    IsCenteredL2Martingale twoCoinFiltration twoCoinMeasure 0 (twoCoinWalk i) :=
  ⟨⟨martingale_twoCoinWalk i, memLp_twoCoinWalk i⟩, .of_forall fun _ ↦ rfl⟩

/-- Non-vacuity witness on `(Fin 2 → Bool)`: there exist two non-constant centered `L²` martingales
`M₁, M₂` that are strongly orthogonal, have positive `L²` norm, and satisfy the Pythagorean
identity `martingaleL2NormSq μ 1 (M₁ + M₂) = martingaleL2NormSq μ 1 M₁ + martingaleL2NormSq μ 1 M₂`.
-/
theorem exists_stronglyOrthogonalMartingales_finTwo :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (M₁ M₂ : ℕ → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure μ ∧
      IsCenteredL2Martingale ℱ μ 0 M₁ ∧ IsCenteredL2Martingale ℱ μ 0 M₂ ∧
      M₁ 1 ![true, false] ≠ M₁ 1 ![false, false] ∧ M₂ 1 ![false, true] ≠ M₂ 1 ![false, false] ∧
      IsStronglyOrthogonalMartingales ℱ μ 0 M₁ M₂ ∧
      0 < martingaleL2NormSq μ 1 M₁ ∧ 0 < martingaleL2NormSq μ 1 M₂ ∧
      martingaleL2NormSq μ 1 (M₁ + M₂) =
        martingaleL2NormSq μ 1 M₁ + martingaleL2NormSq μ 1 M₂ := by
  have hadp_prod : StronglyAdapted twoCoinFiltration
      (fun t ω ↦ twoCoinWalk 0 t ω * twoCoinWalk 1 t ω -
        twoCoinWalk 0 0 ω * twoCoinWalk 1 0 ω) := fun t ↦ by
    cases t with
    | zero =>
      simp only [twoCoinWalk, ↓reduceIte, mul_zero, sub_self]; exact stronglyMeasurable_const
    | succ t =>
      exact ((stronglyAdapted_twoCoinWalk 0 (t + 1)).mul
        (stronglyAdapted_twoCoinWalk 1 (t + 1))).sub
          (((stronglyAdapted_twoCoinWalk 0 0).mono (twoCoinFiltration.mono (Nat.zero_le _))).mul
            ((stronglyAdapted_twoCoinWalk 1 0).mono (twoCoinFiltration.mono (Nat.zero_le _))))
  have horth : IsStronglyOrthogonalMartingales twoCoinFiltration twoCoinMeasure 0
      (twoCoinWalk 0) (twoCoinWalk 1) :=
    ⟨(isCenteredL2Martingale_twoCoinWalk 0).1, (isCenteredL2Martingale_twoCoinWalk 1).1,
      martingale_twoCoinFiltration_of_eq_one hadp_prod (fun _ ↦ rfl) <| by
        rw [integral_twoCoinMeasure, integral_twoCoinMeasure]; simp [twoCoinWalk]⟩
  refine ⟨twoCoinMeasure, twoCoinFiltration, twoCoinWalk 0, twoCoinWalk 1, inferInstance,
    inferInstance, isCenteredL2Martingale_twoCoinWalk 0, isCenteredL2Martingale_twoCoinWalk 1,
    by simp [twoCoinWalk]; norm_num, by simp [twoCoinWalk]; norm_num, horth, ?_, ?_,
    horth.martingaleL2NormSq_add_eq (.of_forall fun _ ↦ by simp [twoCoinWalk]) (Nat.zero_le 1)⟩
  · rw [martingaleL2NormSq_apply, integral_twoCoinMeasure]; simp [twoCoinWalk]; norm_num
  · rw [martingaleL2NormSq_apply, integral_twoCoinMeasure]; simp [twoCoinWalk]; norm_num

/-- Non-tautology witness on `(Fin 2 → Bool)`: a non-constant centered `L²` martingale `M₁` fails
to be strongly orthogonal to itself and fails to have `0` as its covariation bracket with itself.
-/
theorem exists_not_isStronglyOrthogonalMartingales_self_finTwo :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (M : ℕ → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure μ ∧
      IsCenteredL2Martingale ℱ μ 0 M ∧ M 1 ![true, false] ≠ M 1 ![false, false] ∧
      ¬ IsStronglyOrthogonalMartingales ℱ μ 0 M M ∧ ¬ IsCovariationBracket ℱ μ 0 M M 0 := by
  refine ⟨twoCoinMeasure, twoCoinFiltration, twoCoinWalk 0, inferInstance, inferInstance,
    isCenteredL2Martingale_twoCoinWalk 0, by simp [twoCoinWalk]; norm_num, ?_, ?_⟩
  · intro horth
    have hinner := horth.martingaleL2Inner_eq_zero (.of_forall fun _ ↦ by simp [twoCoinWalk])
      (Nat.zero_le 1)
    rw [martingaleL2Inner_self, martingaleL2NormSq_apply, integral_twoCoinMeasure] at hinner
    simp [twoCoinWalk] at hinner; norm_num at hinner
  · intro hcov
    have heq := hcov.2.2.2.2.2.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, Pi.zero_apply, sub_zero] at heq
    rw [integral_twoCoinMeasure, integral_twoCoinMeasure] at heq
    simp [twoCoinWalk] at heq; norm_num at heq

end Witnesses

end MeasureTheory
