module

public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
public import PaperLib.Probability.VariationalSPDE.MonotoneCoercive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Cylindrical Stochastic Integrals and Variational SPDE Solutions

This module formalizes the stochastic-integral specifications, Krylov–Rozovskii / Liu–Röckner
coercive-monotone admissibility predicate, and variational solution predicate for stochastic
partial differential equations on a Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$,
directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in `ProbabilityTheory`:

1. **Cylindrical Hilbert–Schmidt Wiener and scalar inner integrals
   (`ProbabilityTheory.IsCylindricalHSWienerIntegral`,
   `ProbabilityTheory.IsCylindricalInnerIntegral`)**: $L^2$-limit characterization of the
   $H$-valued cylindrical stochastic integral $\int_0^t \Phi_s\,\mathrm{d}W_s$ via
   `ProbabilityTheory.hsStepApprox` and `ProbabilityTheory.cylindricalElemIntegral`, together with
   the truncated $L^1(P; C([0, T]))$ characterization of the scalar Itô martingale
   $\int_0^t \langle X_s, \Phi_s\,\mathrm{d}W_s \rangle_H$, zero-integrand realizations, and
   almost-sure vanishing.
2. **Coercive-monotone variational SPDE admissibility and solutions
   (`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE`,
   `ProbabilityTheory.IsVariationalSPDESolution`)**: full Krylov–Rozovskii / Liu–Röckner
   hypotheses (normal cylindrical Brownian motion, reflexive dense Gelfand triple, progressive
   coefficients, integrable forcing, hemicontinuity, joint monotonicity, joint $p$-coercivity,
   polynomial dual growth), weak evolution equation, pathwise Itô energy identity, and
   almost-sure initial-condition agreement (`IsVariationalSPDESolution.ae_eval_zero_eq`).
3. **Witnesses (under standard Lean axioms)**: general affine-drift + additive-noise admissibility
   (`isCoerciveMonotoneVariationalSPDE_affine`), stationary Hilbert-space solutions
   (`isVariationalSPDESolution_const_of_hilbert`), nontrivial positive witnesses on
   `EuclideanSpace ℝ (Fin 2)` with a weighted diagonal embedding, and negative sharpness witnesses.

## Main declarations

* `ProbabilityTheory.IsCylindricalHSWienerIntegral`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.congr_integrand`,
  `ProbabilityTheory.isCylindricalHSWienerIntegral_zero`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.ae_eq_zero_of_zero`
* `ProbabilityTheory.IsCylindricalInnerIntegral`,
  `ProbabilityTheory.IsCylindricalInnerIntegral.congr_integrand`,
  `ProbabilityTheory.isCylindricalInnerIntegral_zero`
* `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE`,
  `ProbabilityTheory.IsVariationalSPDESolution`,
  `ProbabilityTheory.IsVariationalSPDESolution.ae_eval_zero_eq`
* `ProbabilityTheory.surjective_inclusionInDoubleDual_hilbert`,
  `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_affine`,
  `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_restoring_of_hilbert`,
  `ProbabilityTheory.isVariationalSPDESolution_const_of_hilbert`,
  `ProbabilityTheory.exists_isCoerciveMonotoneVariationalSPDE_nontrivial`,
  `ProbabilityTheory.not_isCoerciveMonotoneVariationalSPDE_of_coercivityConst_nonpos`,
  `ProbabilityTheory.exists_isVariationalSPDESolution_nontrivial`,
  `ProbabilityTheory.not_isVariationalSPDESolution_zero_of_ne_zero`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Cylindrical Hilbert–Schmidt Wiener and scalar inner integrals -/

section CylindricalWienerAndInner

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Specification of the **cylindrical Hilbert–Schmidt Wiener integral**
$I_t = \int_0^t \Phi_s\,\mathrm{d}W_s$ on $[0, T]$ relative to `(ℱ, P, β, e)`: strongly progressive
Hilbert–Schmidt integrand $\Phi \in L^2([0, T] \times \Omega; L_2(U, H))$, continuous $L^2$
sup-moment process $I$ with $I_0 = 0$, zero mean, Itô isometry, and $L^2$ approximation by
elementary cylindrical integrals `ProbabilityTheory.cylindricalElemIntegral`. -/
def IsCylindricalHSWienerIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (Φ : ℝ≥0 → Ω → (U →L[ℝ] H)) (I : ℝ≥0 → Ω → H) : Prop :=
  IsStronglyProgressiveOn ℱ T Φ ∧
    (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T)) ∧
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
    HasContinuousSupMoment ℱ P T 2 I ∧
    (∀ ω, I 0 ω = 0) ∧
    (∀ t ≤ T, ∫ ω, I t ω ∂P = 0) ∧
    (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) ∧
    (∀ t ≤ T, ∀ (n : ℕ → ℕ) (F : ℕ → Finset κ) (τ : ℕ → ℕ → ℝ≥0)
      (Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)),
      (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) →
      (∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k))) →
      (∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P) →
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω -
          hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) →
      Tendsto (fun m ↦ ∫ ω,
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
          I t ω‖ ^ 2 ∂P)
        atTop (𝓝 0))

/-- Definitional equality unfolding `ProbabilityTheory.IsCylindricalHSWienerIntegral`. -/
theorem isCylindricalHSWienerIntegral_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (Φ : ℝ≥0 → Ω → (U →L[ℝ] H)) (I : ℝ≥0 → Ω → H) :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ I =
      (IsStronglyProgressiveOn ℱ T Φ ∧ (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
        HasContinuousSupMoment ℱ P T 2 I ∧ (∀ ω, I 0 ω = 0) ∧ (∀ t ≤ T, ∫ ω, I t ω ∂P = 0) ∧
        (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
          ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) ∧
        (∀ t ≤ T, ∀ (n : ℕ → ℕ) (F : ℕ → Finset κ) (τ : ℕ → ℕ → ℝ≥0)
          (Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)),
          (∀ m, MonotoneOn (τ m) (Iic (n m))) →
          (∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k))) →
          (∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P) →
          Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
            (Φ s.toNNReal ω -
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
            atTop (𝓝 0) →
          Tendsto (fun m ↦ ∫ ω,
            ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
              I t ω‖ ^ 2 ∂P) atTop (𝓝 0))) := rfl

/-- Characterization of `ProbabilityTheory.IsCylindricalHSWienerIntegral` by its defining
integrability, regularity, moment, Itô isometry, and elementary-approximation conditions. -/
@[simp, grind =]
theorem isCylindricalHSWienerIntegral_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H} :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ I ↔
      IsStronglyProgressiveOn ℱ T Φ ∧ (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
        HasContinuousSupMoment ℱ P T 2 I ∧ (∀ ω, I 0 ω = 0) ∧ (∀ t ≤ T, ∫ ω, I t ω ∂P = 0) ∧
        (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
          ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) ∧
        (∀ t ≤ T, ∀ (n : ℕ → ℕ) (F : ℕ → Finset κ) (τ : ℕ → ℕ → ℝ≥0)
          (Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)),
          (∀ m, MonotoneOn (τ m) (Iic (n m))) →
          (∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k))) →
          (∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P) →
          Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
            (Φ s.toNNReal ω -
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
            atTop (𝓝 0) →
          Tendsto (fun m ↦ ∫ ω,
            ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
              I t ω‖ ^ 2 ∂P) atTop (𝓝 0)) := Iff.rfl

section WienerProjections

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
  {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}

/-- The integrand `Φ` of a cylindrical Wiener integral is strongly progressive on `[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.isStronglyProgressiveOn
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) : IsStronglyProgressiveOn ℱ T Φ := h.1

/-- The integrand `Φ t ω` of a cylindrical Wiener integral is Hilbert–Schmidt for all `t ≤ T`
and `ω : Ω`. -/
theorem IsCylindricalHSWienerIntegral.isHilbertSchmidt
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    (Φ t ω).IsHilbertSchmidt := h.2.1 t ht ω

/-- For `P`-almost every `ω`, the squared Hilbert–Schmidt norm of `Φ · ω` is integrable on
`[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.ae_integrableOn_hilbertSchmidtNorm_sq
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) :=
  h.2.2.1

/-- The time-integrated squared Hilbert–Schmidt norm of `Φ` on `[0, T]` is `P`-integrable. -/
theorem IsCylindricalHSWienerIntegral.integrable_integral_hilbertSchmidtNorm_sq
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
  h.2.2.2.1

/-- A cylindrical Wiener integral `I` has continuous `L^2` sup-moment on `[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.hasContinuousSupMoment
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) : HasContinuousSupMoment ℱ P T 2 I :=
  h.2.2.2.2.1

/-- A cylindrical Wiener integral `I` vanishes everywhere at time `0`. -/
theorem IsCylindricalHSWienerIntegral.eval_zero
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) (ω : Ω) : I 0 ω = 0 := h.2.2.2.2.2.1 ω

/-- A cylindrical Wiener integral `I t` has mean `0` for every `t ≤ T`. -/
theorem IsCylindricalHSWienerIntegral.integral_eq_zero
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, I t ω ∂P = 0 := h.2.2.2.2.2.2.1 t ht

/-- **Itô isometry** for a cylindrical Wiener integral `I`: for every `t ≤ T`,
`∫ ω, ‖I t ω‖ ^ 2 ∂P = ∫ ω, (∫ s in [0, t], ‖Φ s ω‖_HS ^ 2) ∂P`. -/
theorem IsCylindricalHSWienerIntegral.integral_norm_sq_eq
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖I t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
  h.2.2.2.2.2.2.2.1 t ht

/-- Elementary cylindrical stochastic integrals converge in `L^2(P; H)` to `I t` (`t ≤ T`) whenever
their Hilbert–Schmidt step approximants `hsStepApprox` converge to `Φ` in
`L^2([0, t] × Ω; L_2(U, H))`. -/
theorem IsCylindricalHSWienerIntegral.tendsto_elemIntegral
    (h : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) {t : ℝ≥0} (ht : t ≤ T)
    {n : ℕ → ℕ} {F : ℕ → Finset κ} {τ : ℕ → ℕ → ℝ≥0} {Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)}
    (hτ : ∀ m, MonotoneOn (τ m) (Iic (n m)))
    (hΨm : ∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k)))
    (hΨ₂ : ∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P)
    (hlim : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω,
      ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω - I t ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := h.2.2.2.2.2.2.2.2 t ht n F τ Ψ hτ hΨm hΨ₂ hlim

/-- Congruence of `ProbabilityTheory.IsCylindricalHSWienerIntegral` under agreement of integrands
on `[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.congr_integrand {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I) (hΦ : ∀ t ≤ T, ∀ ω, Φ₁ t ω = Φ₂ t ω) :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I := by
  have hset (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (∫ s in Icc (0 : ℝ) t, (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        ∫ s in Icc (0 : ℝ) t, (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [hΦ s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω]
  refine ⟨fun t ht ↦ (funext fun q : Iic t × Ω ↦ hΦ q.1 (q.1.property.trans ht) q.2) ▸
      hI.isStronglyProgressiveOn t ht,
    fun t ht ω ↦ hΦ t ht ω ▸ hI.isHilbertSchmidt ht ω,
    hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hi ↦ hi.congr_fun (fun s hs ↦ by
      dsimp only; rw [hΦ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]) measurableSet_Icc,
    hI.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall (hset T le_rfl)),
    hI.hasContinuousSupMoment, hI.eval_zero, fun _ ht ↦ hI.integral_eq_zero ht,
    fun t ht ↦ by simp_rw [← hset t ht]; exact hI.integral_norm_sq_eq ht,
    fun t ht n F τ Ψ hτ hΨm hΨ₂ hlim ↦ hI.tendsto_elemIntegral ht hτ hΨm hΨ₂
      (hlim.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [hΦ s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω]))⟩

end WienerProjections

/-- The zero process is the cylindrical Wiener integral of the zero integrand under any
cylindrical filtered pre-Brownian family `β`. -/
theorem isCylindricalHSWienerIntegral_zero [CompleteSpace H] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (e : HilbertBasis κ ℝ U) (T : ℝ≥0) :
    IsCylindricalHSWienerIntegral ℱ P β e T (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) (0 : ℝ≥0 → Ω → H) := by
  refine ⟨isStronglyProgressiveOn_const ℱ T 0,
    fun _ _ _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero,
    Eventually.of_forall fun _ ↦ by simp, by simp, hasContinuousSupMoment_zero ℱ P T 2,
    fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun t _ n F τ Ψ hτ hΨm hΨ₂ hlim ↦
      hlim.congr fun m ↦ ?_⟩
  have hneg (A : U →L[ℝ] H) : (0 - A).hilbertSchmidtNorm = A.hilbertSchmidtNorm := by
    rw [zero_sub, ← neg_one_smul ℝ A, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
  simp only [Pi.zero_apply, hneg, sub_zero]
  simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e (F m) (hτ m) (Ψ m) t]
  let τ' : ℕ → ℝ≥0 := fun i ↦ min (τ m i) t
  let Ψ' : ℕ → Ω → (U →L[ℝ] H) := fun i ω ↦ if τ m i ≤ t then Ψ m i ω else 0
  have hτ' : MonotoneOn τ' (Iic (n m)) := fun i hi j hj hij ↦ min_le_min_right t (hτ m hi hj hij)
  have hτ'_gt {i : ℕ} (hi : i < n m) (hle : ¬ τ m i ≤ t) : τ' i = t ∧ τ' (i + 1) = t := by
    have hgt : t ≤ τ m i := le_of_not_ge hle
    exact ⟨min_eq_right hgt, min_eq_right (hgt.trans (hτ m (mem_Iic.mpr hi.le)
      (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)))⟩
  have hΨ'm (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
      StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ' i ω (e k)) := by
    by_cases hle : τ m i ≤ t
    · rw [show τ' i = τ m i from min_eq_left hle]; simpa [Ψ', hle] using hΨm m i hi k hk
    · simp only [Ψ', hle, ↓reduceIte, zero_apply]; exact stronglyMeasurable_zero
  have hΨ'₂ (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) : MemLp (fun ω ↦ Ψ' i ω (e k)) 2 P := by
    by_cases hle : τ m i ≤ t
    · simpa [Ψ', hle] using hΨ₂ m i hi k hk
    · simp [Ψ', hle]
  have helem_eq (ω : Ω) : cylindricalElemIntegral e β τ' (Ψ m) (F m) (n m) ω =
      cylindricalElemIntegral e β τ' Ψ' (F m) (n m) ω := by
    simp only [cylindricalElemIntegral_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : τ m i ≤ t
    · simp [Ψ', hle]
    · obtain ⟨h0, h1⟩ := hτ'_gt (Finset.mem_range.mp hi) hle; simp [h0, h1]
  have hint_sum : ∫ ω, (∑ i ∈ Finset.range (n m),
      ((τ' (i + 1) : ℝ) - (τ' i : ℝ)) * ∑ k ∈ F m, ‖Ψ m i ω (e k)‖ ^ 2) ∂P =
      ∑ i ∈ Finset.range (n m),
        ((τ' (i + 1) : ℝ) - (τ' i : ℝ)) * ∫ ω, (∑ k ∈ F m, ‖Ψ' i ω (e k)‖ ^ 2) ∂P := by
    rw [integral_finsetSum (Finset.range (n m)) fun i hi ↦
      (integrable_finsetSum (F m) fun k hk ↦
        (hΨ₂ m i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [integral_const_mul]
    by_cases hle : τ m i ≤ t
    · simp [Ψ', hle]
    · obtain ⟨h0, h1⟩ := hτ'_gt (Finset.mem_range.mp hi) hle; simp [h0, h1]
  have hiso := hβ.integral_norm_sq_cylindricalElemIntegral e hτ' hΨ'm hΨ'₂
  dsimp only [τ'] at hint_sum hiso helem_eq; simp only [NNReal.coe_min] at hint_sum hiso
  rw [hint_sum, ← hiso]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [helem_eq ω])

/-- Any cylindrical Wiener integral of the zero integrand vanishes `P`-a.e. at every `t ≤ T`. -/
theorem IsCylindricalHSWienerIntegral.ae_eq_zero_of_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T 0 I) {t : ℝ≥0} (ht : t ≤ T) :
    I t =ᵐ[P] 0 := by
  have hiso : ∫ ω, ‖I t ω‖ ^ 2 ∂P = 0 := by simpa using hI.integral_norm_sq_eq ht
  have hint : Integrable (fun ω ↦ ‖I t ω‖ ^ 2) P :=
    (hI.hasContinuousSupMoment.memLp_eval ht).norm.integrable_sq
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint).mp hiso] with ω (hω : ‖I t ω‖ ^ 2 = 0)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Specification of the **cylindrical scalar inner stochastic integral**
$M_t = \int_0^t \langle X_s, \Phi_s\,\mathrm{d}W_s \rangle_H$ on $[0, T]$, characterized by
truncating $X$ with `ProbabilityTheory.clampBall` and passing to the $L^1(P; C([0, T]))$ limit of
the resulting real-valued cylindrical Wiener integrals. -/
def IsCylindricalInnerIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → H) (Φ : ℝ≥0 → Ω → (U →L[ℝ] H)) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  HasContinuousSupMoment ℱ P T 2 X ∧ IsStronglyProgressiveOn ℱ T Φ ∧
    (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
    HasContinuousSupMoment ℱ P T 1 M ∧ (∀ ω, M 0 ω = 0) ∧ (∀ t ≤ T, ∫ ω, M t ω ∂P = 0) ∧
    ∃ Mn : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)) (Mn n)) ∧
      Tendsto (fun n ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P) atTop (𝓝 0)

/-- Definitional equality unfolding `ProbabilityTheory.IsCylindricalInnerIntegral`. -/
theorem isCylindricalInnerIntegral_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → H) (Φ : ℝ≥0 → Ω → (U →L[ℝ] H)) (M : ℝ≥0 → Ω → ℝ) :
    IsCylindricalInnerIntegral ℱ P β e T X Φ M =
      (HasContinuousSupMoment ℱ P T 2 X ∧ IsStronglyProgressiveOn ℱ T Φ ∧
        (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
        HasContinuousSupMoment ℱ P T 1 M ∧ (∀ ω, M 0 ω = 0) ∧ (∀ t ≤ T, ∫ ω, M t ω ∂P = 0) ∧
        ∃ Mn : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T
            (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)) (Mn n)) ∧
          Tendsto (fun n ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P)
            atTop (𝓝 0)) := rfl

/-- Characterization of `ProbabilityTheory.IsCylindricalInnerIntegral` by its defining state,
diffusion, regularity, zero-mean, and truncated Wiener-approximation conditions. -/
@[simp, grind =]
theorem isCylindricalInnerIntegral_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M : ℝ≥0 → Ω → ℝ} :
    IsCylindricalInnerIntegral ℱ P β e T X Φ M ↔
      HasContinuousSupMoment ℱ P T 2 X ∧ IsStronglyProgressiveOn ℱ T Φ ∧
        (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
        HasContinuousSupMoment ℱ P T 1 M ∧ (∀ ω, M 0 ω = 0) ∧ (∀ t ≤ T, ∫ ω, M t ω ∂P = 0) ∧
        ∃ Mn : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T
            (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)) (Mn n)) ∧
          Tendsto (fun n ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Iic T) ∂P)
            atTop (𝓝 0) := Iff.rfl

section InnerProjections

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
  {T : ℝ≥0} {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M : ℝ≥0 → Ω → ℝ}

/-- The state process `X` in a cylindrical scalar inner integral has continuous `L^2` sup-moment
on `[0, T]`. -/
theorem IsCylindricalInnerIntegral.hasContinuousSupMoment_state
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) : HasContinuousSupMoment ℱ P T 2 X := h.1

/-- The diffusion integrand `Φ` in a cylindrical scalar inner integral is strongly progressive on
`[0, T]`. -/
theorem IsCylindricalInnerIntegral.isStronglyProgressiveOn_diffusion
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) : IsStronglyProgressiveOn ℱ T Φ := h.2.1

/-- The diffusion integrand `Φ t ω` in a cylindrical scalar inner integral is Hilbert–Schmidt for
all `t ≤ T` and `ω : Ω`. -/
theorem IsCylindricalInnerIntegral.isHilbertSchmidt_diffusion
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    (Φ t ω).IsHilbertSchmidt := h.2.2.1 t ht ω

/-- For `P`-almost every `ω`, the squared Hilbert–Schmidt norm of `Φ · ω` is integrable on
`[0, T]`. -/
theorem IsCylindricalInnerIntegral.ae_integrableOn_hilbertSchmidtNorm_sq
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) :=
  h.2.2.2.1

/-- The time-integrated squared Hilbert–Schmidt norm of `Φ` on `[0, T]` is `P`-integrable. -/
theorem IsCylindricalInnerIntegral.integrable_integral_hilbertSchmidtNorm_sq
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) :
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
  h.2.2.2.2.1

/-- A cylindrical scalar inner integral `M` has continuous `L^1` sup-moment on `[0, T]`. -/
theorem IsCylindricalInnerIntegral.hasContinuousSupMoment
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) : HasContinuousSupMoment ℱ P T 1 M :=
  h.2.2.2.2.2.1

/-- A cylindrical scalar inner integral `M` vanishes everywhere at time `0`. -/
theorem IsCylindricalInnerIntegral.eval_zero
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) (ω : Ω) : M 0 ω = 0 := h.2.2.2.2.2.2.1 ω

/-- A cylindrical scalar inner integral `M t` has mean `0` for every `t ≤ T`. -/
theorem IsCylindricalInnerIntegral.integral_eq_zero
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, M t ω ∂P = 0 := h.2.2.2.2.2.2.2.1 t ht

/-- Existence of truncated scalar cylindrical Wiener integrals `Mn n` converging to `M` in
`L^1(P; C([0, T]))`. -/
theorem IsCylindricalInnerIntegral.exists_approx
    (h : IsCylindricalInnerIntegral ℱ P β e T X Φ M) :
    ∃ Mn : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)) (Mn n)) ∧
      Tendsto (fun n ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ∂P)
        atTop (𝓝 0) := h.2.2.2.2.2.2.2.2

/-- Congruence of `ProbabilityTheory.IsCylindricalInnerIntegral` under agreement of diffusion
integrands on `[0, T]`. -/
theorem IsCylindricalInnerIntegral.congr_integrand {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hM : IsCylindricalInnerIntegral ℱ P β e T X Φ₁ M) (hΦ : ∀ t ≤ T, ∀ ω, Φ₁ t ω = Φ₂ t ω) :
    IsCylindricalInnerIntegral ℱ P β e T X Φ₂ M := by
  rcases hM.exists_approx with ⟨Mn, hMn, hlim⟩
  exact ⟨hM.hasContinuousSupMoment_state,
    fun t ht ↦ (funext fun q : Set.Iic t × Ω ↦ hΦ q.1 (q.1.property.trans ht) q.2) ▸
      hM.isStronglyProgressiveOn_diffusion t ht,
    fun t ht ω ↦ hΦ t ht ω ▸ hM.isHilbertSchmidt_diffusion ht ω,
    hM.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hi ↦ hi.congr_fun (fun s hs ↦ by
      dsimp only; rw [hΦ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]) measurableSet_Icc,
    hM.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hΦ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]),
    hM.hasContinuousSupMoment, hM.eval_zero, fun _ ht ↦ hM.integral_eq_zero ht,
    Mn, fun n ↦ (hMn n).congr_integrand fun t ht ω ↦ by rw [hΦ t ht ω], hlim⟩

end InnerProjections

/-- The zero process is the cylindrical scalar inner integral for zero diffusion `Φ = 0`. -/
theorem isCylindricalInnerIntegral_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {X : ℝ≥0 → Ω → H}
    (hX : HasContinuousSupMoment ℱ P T 2 X) :
    IsCylindricalInnerIntegral ℱ P β e T X (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨hX, isStronglyProgressiveOn_const ℱ T 0,
    fun _ _ _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero,
    Eventually.of_forall fun _ ↦ by simp, by simp, hasContinuousSupMoment_zero ℱ P T 1,
    fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ ↦ 0, fun n ↦ ?_, ?_⟩
  · rw [show (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp
      ((0 : ℝ≥0 → Ω → (U →L[ℝ] H)) s ω)) = 0 by ext s ω u; simp]
    exact isCylindricalHSWienerIntegral_zero (H := ℝ) hβ e T
  · simp [Set.Nonempty.image_const (Set.nonempty_Iic (a := T))]

end CylindricalWienerAndInner

/-! ### Coercive-monotone variational SPDE hypotheses and solutions -/

section VariationalSPDE

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Krylov–Rozovskii / Liu–Röckner coercive-monotone variational SPDE admissibility** on a
Gelfand triple `ι : V →L[ℝ] H` driven by `(ℱ, P, β)` on `[0, T]`: normal cylindrical Brownian
motion, injective dense embedding with reflexive `V`, parameter signs, progressive measurability of
`(A, B, f)` with `L^1([0, T] × Ω)` nonnegative forcing `f`, and pointwise hemicontinuity,
joint variational monotonicity (`IsVariationalMonotone`), joint variational `p`-coercivity
(`IsVariationalCoercive`), and polynomial dual growth. -/
def IsCoerciveMonotoneVariationalSPDE (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ι : V →L[ℝ] H)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ) : Prop :=
  IsNormalCylindricalBrownian ℱ β P ∧ Function.Injective ι ∧ DenseRange ι ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) ∧
    1 < p ∧ 0 < θ ∧ 0 ≤ K ∧ 0 ≤ Cgrow ∧
    (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
      ∀ w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (u t ω) w)) ∧
    (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
      IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (u t ω))) ∧
    IsStronglyProgressiveOn ℱ T f ∧ (∀ t ≤ T, ∀ ω, 0 ≤ f t ω) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T)) ∧
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P ∧
    (∀ t ≤ T, ∀ ω, IsHemicontinuous (A t ω)) ∧
    (∀ t ≤ T, ∀ ω, IsVariationalMonotone ι (A t ω) (B t ω) K) ∧
    (∀ t ≤ T, ∀ ω, IsVariationalCoercive ι (A t ω) (B t ω) p θ K (f t ω)) ∧
    (∀ t ≤ T, ∀ ω, ∀ v : V, ‖A t ω v‖ ^ (p / (p - 1)) ≤ f t ω + Cgrow * ‖v‖ ^ p)

/-- Definitional equality unfolding `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE`. -/
theorem isCoerciveMonotoneVariationalSPDE_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ι : V →L[ℝ] H)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f =
      (IsNormalCylindricalBrownian ℱ β P ∧ Function.Injective ι ∧ DenseRange ι ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) ∧
        1 < p ∧ 0 < θ ∧ 0 ≤ K ∧ 0 ≤ Cgrow ∧
        (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
          ∀ w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (u t ω) w)) ∧
        (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
          IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (u t ω))) ∧
        IsStronglyProgressiveOn ℱ T f ∧ (∀ t ≤ T, ∀ ω, 0 ≤ f t ω) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P ∧
        (∀ t ≤ T, ∀ ω, IsHemicontinuous (A t ω)) ∧
        (∀ t ≤ T, ∀ ω, IsVariationalMonotone ι (A t ω) (B t ω) K) ∧
        (∀ t ≤ T, ∀ ω, IsVariationalCoercive ι (A t ω) (B t ω) p θ K (f t ω)) ∧
        (∀ t ≤ T, ∀ ω, ∀ v : V, ‖A t ω v‖ ^ (p / (p - 1)) ≤ f t ω + Cgrow * ‖v‖ ^ p)) := rfl

/-- Characterization of `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` by its defining
Brownian-noise, Gelfand-triple, parameter, progressivity, integrability, and operator
hypotheses. -/
@[simp, grind =]
theorem isCoerciveMonotoneVariationalSPDE_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ} :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f ↔
      IsNormalCylindricalBrownian ℱ β P ∧ Function.Injective ι ∧ DenseRange ι ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) ∧
        1 < p ∧ 0 < θ ∧ 0 ≤ K ∧ 0 ≤ Cgrow ∧
        (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
          ∀ w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (u t ω) w)) ∧
        (∀ u : ℝ≥0 → Ω → V, IsStronglyProgressiveOn ℱ T u →
          IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (u t ω))) ∧
        IsStronglyProgressiveOn ℱ T f ∧ (∀ t ≤ T, ∀ ω, 0 ≤ f t ω) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P ∧
        (∀ t ≤ T, ∀ ω, IsHemicontinuous (A t ω)) ∧
        (∀ t ≤ T, ∀ ω, IsVariationalMonotone ι (A t ω) (B t ω) K) ∧
        (∀ t ≤ T, ∀ ω, IsVariationalCoercive ι (A t ω) (B t ω) p θ K (f t ω)) ∧
        (∀ t ≤ T, ∀ ω, ∀ v : V, ‖A t ω v‖ ^ (p / (p - 1)) ≤ f t ω + Cgrow * ‖v‖ ^ p) := Iff.rfl

section AdmissibilityProjections

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
  {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}

/-- The driving noise `β` of a coercive-monotone variational SPDE is a normal cylindrical Brownian
motion. -/
theorem IsCoerciveMonotoneVariationalSPDE.isNormalCylindricalBrownian
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    IsNormalCylindricalBrownian ℱ β P := h.1

/-- The Gelfand embedding `ι : V →L[ℝ] H` of a coercive-monotone variational SPDE is injective. -/
theorem IsCoerciveMonotoneVariationalSPDE.injective_embed
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    Function.Injective ι := h.2.1

/-- The Gelfand embedding `ι : V →L[ℝ] H` of a coercive-monotone variational SPDE has dense
range. -/
theorem IsCoerciveMonotoneVariationalSPDE.denseRange_embed
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    DenseRange ι := h.2.2.1

/-- The state space `V` of a coercive-monotone variational SPDE is reflexive. -/
theorem IsCoerciveMonotoneVariationalSPDE.surjective_inclusionInDoubleDual
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) := h.2.2.2.1

/-- The coercivity exponent `p` of a coercive-monotone variational SPDE satisfies `1 < p`. -/
theorem IsCoerciveMonotoneVariationalSPDE.one_lt_exp
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) : 1 < p := h.2.2.2.2.1

/-- The coercivity constant `θ` of a coercive-monotone variational SPDE is strictly positive. -/
theorem IsCoerciveMonotoneVariationalSPDE.coercivityConst_pos
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) : 0 < θ := h.2.2.2.2.2.1

/-- The monotonicity shift constant `K` of a coercive-monotone variational SPDE is nonnegative. -/
theorem IsCoerciveMonotoneVariationalSPDE.monotonicityConst_nonneg
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    0 ≤ K := h.2.2.2.2.2.2.1

/-- The dual growth constant `Cgrow` of a coercive-monotone variational SPDE is nonnegative. -/
theorem IsCoerciveMonotoneVariationalSPDE.growthConst_nonneg
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    0 ≤ Cgrow := h.2.2.2.2.2.2.2.1

/-- Composing the drift `A` with a strongly progressive `V`-valued process `u` and testing against
`w : V` preserves strong progressivity on `[0, T]`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isStronglyProgressiveOn_drift_comp
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {u : ℝ≥0 → Ω → V} (hu : IsStronglyProgressiveOn ℱ T u) (w : V) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (u t ω) w) := h.2.2.2.2.2.2.2.2.1 u hu w

/-- Composing the diffusion `B` with a strongly progressive `V`-valued process `u` preserves strong
progressivity on `[0, T]`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isStronglyProgressiveOn_diffusion_comp
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {u : ℝ≥0 → Ω → V} (hu : IsStronglyProgressiveOn ℱ T u) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (u t ω)) := h.2.2.2.2.2.2.2.2.2.1 u hu

/-- The forcing process `f` of a coercive-monotone variational SPDE is strongly progressive on
`[0, T]`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isStronglyProgressiveOn_forcing
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    IsStronglyProgressiveOn ℱ T f := h.2.2.2.2.2.2.2.2.2.2.1

/-- The forcing process `f t ω` of a coercive-monotone variational SPDE is nonnegative for all
`t ≤ T` and `ω : Ω`. -/
theorem IsCoerciveMonotoneVariationalSPDE.forcing_nonneg
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : 0 ≤ f t ω := h.2.2.2.2.2.2.2.2.2.2.2.1 t ht ω

/-- For `P`-almost every `ω`, the forcing trajectory `s ↦ f s.toNNReal ω` is integrable on
`[0, T]`. -/
theorem IsCoerciveMonotoneVariationalSPDE.ae_integrableOn_forcing
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The time-integrated forcing `ω ↦ ∫ s in [0, T], f s.toNNReal ω` is `P`-integrable. -/
theorem IsCoerciveMonotoneVariationalSPDE.integrable_integral_forcing
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The drift operator `A t ω` is hemicontinuous for all `t ≤ T` and `ω : Ω`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isHemicontinuous
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : IsHemicontinuous (A t ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht ω

/-- The operator pair `(A t ω, B t ω)` satisfies `IsVariationalMonotone` with shift `K` for all
`t ≤ T` and `ω : Ω`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isVariationalMonotone
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : IsVariationalMonotone ι (A t ω) (B t ω) K :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht ω

/-- The operator pair `(A t ω, B t ω)` satisfies `IsVariationalCoercive` with parameters
`(p, θ, K, f t ω)` for all `t ≤ T` and `ω : Ω`. -/
theorem IsCoerciveMonotoneVariationalSPDE.isVariationalCoercive
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : IsVariationalCoercive ι (A t ω) (B t ω) p θ K (f t ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht ω

/-- Polynomial dual growth bound `‖A t ω v‖ ^ (p / (p - 1)) ≤ f t ω + Cgrow * ‖v‖ ^ p` for all
`t ≤ T`, `ω : Ω`, and `v : V`. -/
theorem IsCoerciveMonotoneVariationalSPDE.growth_bound
    (h : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) (v : V) :
    ‖A t ω v‖ ^ (p / (p - 1)) ≤ f t ω + Cgrow * ‖v‖ ^ p :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht ω v

end AdmissibilityProjections

/-- Predicate asserting that `(u, X)` is a **variational SPDE solution** on `[0, T]` with initial
datum `X₀ : Ω → H` in the Gelfand triple `ι : V →L[ℝ] H`: `u` is strongly progressive with
joint `L^p([0, T] × Ω; V)` norm, `X` has continuous `L^2` sup-moment matching `ι ∘ u`
`(dt|_{[0, T]} ⊗ P)`-a.e., the drift pairings are pathwise integrable, and there exist a
cylindrical Hilbert–Schmidt Wiener integral `I` and scalar inner integral `M` satisfying the weak
evolution equation and the pathwise Itô squared-norm energy identity on `[0, T]`. -/
def IsVariationalSPDESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0) (ι : V →L[ℝ] H)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (p : ℝ)
    (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H) : Prop :=
  IsStronglyProgressiveOn ℱ T u ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Set.Icc 0 T)) ∧
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P ∧
    HasContinuousSupMoment ℱ P T 2 X ∧
    (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
      X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
    (∀ v : V, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) v) (Set.Icc 0 T)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
      (Set.Icc 0 T)) ∧
    ∃ (I : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
      IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I ∧
      IsCylindricalInnerIntegral ℱ P β e T X (fun s ω ↦ B s ω (u s ω)) M ∧
      (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
        ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v) + ⟪I t ω, ι v⟫_ℝ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
          2 * M t ω +
          ∫ s in Set.Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2)

/-- Definitional equality unfolding `ProbabilityTheory.IsVariationalSPDESolution`. -/
theorem isVariationalSPDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0) (ι : V →L[ℝ] H)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (p : ℝ)
    (X₀ : Ω → H) (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H) :
    IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X =
      (IsStronglyProgressiveOn ℱ T u ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Set.Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P ∧
        HasContinuousSupMoment ℱ P T 2 X ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
          X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
        (∀ v : V, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) v) (Icc 0 T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
          (Icc 0 T)) ∧
        ∃ (I : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
          IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I ∧
          IsCylindricalInnerIntegral ℱ P β e T X (fun s ω ↦ B s ω (u s ω)) M ∧
          (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
              (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v) + ⟪I t ω, ι v⟫_ℝ) ∧
          (∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
              2 * (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
              2 * M t ω +
              ∫ s in Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsVariationalSPDESolution` by its defining regularity,
Gelfand compatibility, drift integrability, weak evolution equation, and pathwise Itô energy
identity. -/
@[simp, grind =]
theorem isVariationalSPDESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p : ℝ}
    {X₀ : Ω → H} {u : ℝ≥0 → Ω → V} {X : ℝ≥0 → Ω → H} :
    IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X ↔
      IsStronglyProgressiveOn ℱ T u ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc 0 T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P ∧
        HasContinuousSupMoment ℱ P T 2 X ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
          X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
        (∀ v : V, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) v) (Icc 0 T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
          (Icc 0 T)) ∧
        ∃ (I : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
          IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I ∧
          IsCylindricalInnerIntegral ℱ P β e T X (fun s ω ↦ B s ω (u s ω)) M ∧
          (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T, ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
              (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v) + ⟪I t ω, ι v⟫_ℝ) ∧
          (∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
              2 * (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
              2 * M t ω +
              ∫ s in Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2) :=
  Iff.rfl

section SolutionProjections

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
  {T : ℝ≥0} {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
  {p : ℝ} {X₀ : Ω → H} {u : ℝ≥0 → Ω → V} {X : ℝ≥0 → Ω → H}

/-- The `V`-valued component `u` of a variational SPDE solution is strongly progressive on
`[0, T]`. -/
theorem IsVariationalSPDESolution.isStronglyProgressiveOn_u
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    IsStronglyProgressiveOn ℱ T u := h.1

/-- For `P`-almost every `ω`, the `p`-th power norm `s ↦ ‖u s.toNNReal ω‖ ^ p` is integrable on
`[0, T]`. -/
theorem IsVariationalSPDESolution.ae_integrableOn_norm_rpow
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Set.Icc 0 T) := h.2.1

/-- The time-integrated `p`-th power norm `ω ↦ ∫ s in [0, T], ‖u s.toNNReal ω‖ ^ p` is
`P`-integrable. -/
theorem IsVariationalSPDESolution.integrable_integral_norm_rpow
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P := h.2.2.1

/-- The `H`-valued component `X` of a variational SPDE solution has continuous `L^2` sup-moment
on `[0, T]`. -/
theorem IsVariationalSPDESolution.hasContinuousSupMoment_X
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    HasContinuousSupMoment ℱ P T 2 X := h.2.2.2.1

/-- The `H`-valued process `X` agrees with `ι ∘ u` `(dt|_{[0, T]} ⊗ P)`-almost everywhere. -/
theorem IsVariationalSPDESolution.ae_eq_embed
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
      X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2) := h.2.2.2.2.1

/-- For every test vector `v : V` and `P`-almost every `ω`, the drift pairing
`s ↦ A s.toNNReal ω (u s.toNNReal ω) v` is integrable on `[0, T]`. -/
theorem IsVariationalSPDESolution.ae_integrableOn_drift_apply
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) (v : V) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) v) (Set.Icc 0 T) :=
  h.2.2.2.2.2.1 v

/-- For `P`-almost every `ω`, the self-paired drift
`s ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)` is integrable on `[0, T]`. -/
theorem IsVariationalSPDESolution.ae_integrableOn_drift_self
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
      (Set.Icc 0 T) := h.2.2.2.2.2.2.1

/-- Existence of a cylindrical Wiener integral `I` and scalar inner integral `M` for `B(·, u)`
satisfying the weak evolution equation and pathwise Itô squared-norm energy identity on
`[0, T]`. -/
theorem IsVariationalSPDESolution.exists_wiener_and_energy
    (h : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    ∃ (I : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
      IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I ∧
      IsCylindricalInnerIntegral ℱ P β e T X (fun s ω ↦ B s ω (u s ω)) M ∧
      (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
        ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v) + ⟪I t ω, ι v⟫_ℝ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
          2 * M t ω +
          ∫ s in Set.Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2) :=
  h.2.2.2.2.2.2.2

/-- Almost-sure initial-condition agreement `X 0 ω = X₀ ω` for any variational SPDE solution when
`V` is separable and `ι : V →L[ℝ] H` has dense range. -/
theorem IsVariationalSPDESolution.ae_eval_zero_eq [TopologicalSpace.SeparableSpace V]
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) (hι_dense : DenseRange ι) :
    ∀ᵐ ω ∂P, X 0 ω = X₀ ω := by
  rcases hsol.exists_wiener_and_energy with ⟨I, _, hI, _, hweak, _⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense V
  have hall : ∀ᵐ ω ∂P, ∀ v ∈ D₀, ⟪X 0 ω - X₀ ω, ι v⟫_ℝ = 0 := by
    rw [ae_ball_iff hD₀_cnt]
    intro v _
    filter_upwards [hweak v] with ω hω
    have h0 := hω 0 (zero_le (a := T))
    have hint0 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0), A s.toNNReal ω (u s.toNNReal ω) v) = 0 := by
      simp [Icc_self]
    rw [hint0, hI.eval_zero ω, inner_zero_left, add_zero, add_zero] at h0
    rw [inner_sub_left, sub_eq_zero]; exact h0
  filter_upwards [hall] with ω hω
  refine sub_eq_zero.mp (hι_dense.eq_zero_of_inner_left ℝ fun v ↦ ?_)
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp (hD₀_dense v)
  have hlim : Tendsto (fun n ↦ ⟪X 0 ω - X₀ ω, ι (vn n)⟫_ℝ) atTop (𝓝 ⟪X 0 ω - X₀ ω, ι v⟫_ℝ) :=
    (((innerSL ℝ (X 0 ω - X₀ ω)).continuous.comp ι.continuous).tendsto v).comp hvn_lim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hω (vn n) (hvn_mem n)).symm)

end SolutionProjections

/-! ### Reflexivity helper, affine admissibility, and (under standard Lean axioms) nontrivial
witnesses -/

/-- Every complete real Hilbert space is reflexive: the canonical evaluation map into its
double dual is surjective. -/
theorem surjective_inclusionInDoubleDual_hilbert {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W) := fun Ψ ↦ by
  let Φ := InnerProductSpace.toDual ℝ W
  refine ⟨Φ.symm (Ψ.comp Φ.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  ext f; rw [NormedSpace.dual_def]; conv_lhs => rw [(Φ.apply_symm_apply f).symm]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, Φ.apply_symm_apply]; simp [Φ]

/-- **Affine-drift plus additive-noise Krylov–Rozovskii admissibility.** If `L : V →L[ℝ] V*`
satisfies `L v v ≤ -θ_L * ‖v‖ ^ 2 + μ_L * ‖ι v‖ ^ 2` with `θ_L > 0` and `μ_L ≥ 0`, `F` is a
strongly progressive `H`-valued forcing process in `L^2([0, T] × Ω)`, and `Φ` is a strongly
progressive Hilbert–Schmidt diffusion with strongly progressive `L^2([0, T] × Ω)` squared
Hilbert–Schmidt norm, then `(L v + ι.gelfandDual (F t ω), Φ)` satisfies
`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` at `p = 2`. -/
theorem isCoerciveMonotoneVariationalSPDE_affine {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι)
    (hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {L : V →L[ℝ] StrongDual ℝ V} {θ_L μ_L : ℝ} (hθ : 0 < θ_L) (hμ : 0 ≤ μ_L)
    (hL : ∀ v : V, L v v ≤ -θ_L * ‖v‖ ^ 2 + μ_L * ‖ι v‖ ^ 2)
    {F : ℝ≥0 → Ω → H} (hF_prog : IsStronglyProgressiveOn ℱ T F)
    (hF_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖F s.toNNReal ω‖ ^ 2) (Set.Icc 0 T))
    (hF_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖F s.toNNReal ω‖ ^ 2) P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_norm_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ (Φ t ω).hilbertSchmidtNorm ^ 2))
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T ι
      (fun t ω v ↦ L v + ι.gelfandDual (F t ω)) (fun t ω _ ↦ Φ t ω)
      2 (2 * θ_L) (2 * μ_L + 1) (2 * ‖L‖ ^ 2)
      (fun t ω ↦ (1 + 2 * ‖ι‖ ^ 2) * ‖F t ω‖ ^ 2 + (Φ t ω).hilbertSchmidtNorm ^ 2) := by
  refine ⟨hβ, hι_inj, hι_dense, hV_refl, one_lt_two, mul_pos zero_lt_two hθ, by linarith,
    by positivity, ?_, fun _ _ ↦ hΦ_prog,
    (hF_prog.norm.comp_continuous (continuous_const.mul (continuous_pow 2))).add hΦ_norm_prog,
    fun _ _ _ ↦ by positivity, ?_, ?_,
    fun t _ ω ↦ (isHemicontinuous_continuousLinearMap L).add
      (isHemicontinuous_const (ι.gelfandDual (F t ω))), ?_, ?_, ?_⟩
  · intro u hu w
    have h1 : IsStronglyProgressiveOn ℱ T (fun t ω ↦ L (u t ω) w) :=
      hu.comp_continuous ((ContinuousLinearMap.apply ℝ ℝ w).comp L).continuous
    have h2 : IsStronglyProgressiveOn ℱ T (fun t ω ↦ (ι.gelfandDual (F t ω)) w) := by
      simp_rw [ContinuousLinearMap.gelfandDual_apply]
      exact hF_prog.inner (isStronglyProgressiveOn_const ℱ T (ι w))
    simpa only [add_apply] using h1.add h2
  · filter_upwards [hF_ae, hΦ_ae] with ω hiF hiΦ
    exact (hiF.const_mul (1 + 2 * ‖ι‖ ^ 2)).add hiΦ
  · exact ((hF_int.const_mul (1 + 2 * ‖ι‖ ^ 2)).add hΦ_int).congr (by
      filter_upwards [hF_ae, hΦ_ae] with ω hiF hiΦ
      rw [Pi.add_apply, integral_add (hiF.const_mul _) hiΦ, integral_const_mul])
  · intro t ht ω
    refine ⟨fun _ ↦ hΦ_hs t ht ω, fun u v ↦ ?_⟩
    have hdiff : ((L u + ι.gelfandDual (F t ω)) - (L v + ι.gelfandDual (F t ω))) (u - v) =
        L (u - v) (u - v) := by simp [map_sub]
    rw [hdiff, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero,
      add_zero]
    nlinarith [hL (u - v), mul_nonneg hθ.le (sq_nonneg ‖u - v‖), sq_nonneg ‖ι (u - v)‖]
  · intro t ht ω
    refine ⟨one_lt_two, mul_pos zero_lt_two hθ, fun _ ↦ hΦ_hs t ht ω, fun v ↦ ?_⟩
    rw [Real.rpow_two, add_apply, ContinuousLinearMap.gelfandDual_apply]
    have hcs : ⟪F t ω, ι v⟫_ℝ ≤ ‖F t ω‖ * ‖ι v‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    nlinarith [hL v, sq_nonneg (‖F t ω‖ - ‖ι v‖),
      show 0 ≤ 2 * ‖ι‖ ^ 2 * ‖F t ω‖ ^ 2 by positivity]
  · intro t _ ω v
    rw [show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
    have hsum_le : ‖L v + ι.gelfandDual (F t ω)‖ ≤ ‖L‖ * ‖v‖ + ‖ι‖ * ‖F t ω‖ :=
      (norm_add_le _ _).trans (add_le_add (L.le_opNorm v)
        (by simpa [ContinuousLinearMap.norm_gelfandDual] using ι.gelfandDual.le_opNorm (F t ω)))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    nlinarith [sq_nonneg (‖L‖ * ‖v‖ - ‖ι‖ * ‖F t ω‖), sq_nonneg ‖F t ω‖,
      sq_nonneg (Φ t ω).hilbertSchmidtNorm]

/-- **Restoring-drift admissibility on any complete real Hilbert space `W`**: for any injective
dense embedding `ι : W →L[ℝ] H`, `θ_L > 0`, and `ℱ 0`-strongly measurable `v₀ ∈ L^2(P; W)`, the
zero-noise restoring drift `v ↦ -θ_L • innerSL ℝ (v - v₀ ω)` satisfies
`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` with `p = 2`, `θ = θ_L`, `K = 0`,
`Cgrow = 2 * θ_L ^ 2`, and `f _ ω = (θ_L + 2 * θ_L ^ 2) * ‖v₀ ω‖ ^ 2`. -/
theorem isCoerciveMonotoneVariationalSPDE_restoring_of_hilbert {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) (ι : W →L[ℝ] H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    {θ_L : ℝ} (hθ : 0 < θ_L) {v₀ : Ω → W} (hv₀_sm : StronglyMeasurable[ℱ 0] v₀)
    (hv₀_lp : MemLp v₀ 2 P) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T ι
      (fun _ ω v ↦ -θ_L • innerSL ℝ (v - v₀ ω)) (0 : ℝ≥0 → Ω → W → (U →L[ℝ] H))
      2 θ_L 0 (2 * θ_L ^ 2) (fun _ ω ↦ (θ_L + 2 * θ_L ^ 2) * ‖v₀ ω‖ ^ 2) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hv₀_prog : IsStronglyProgressiveOn ℱ T (fun _ ω ↦ v₀ ω) := fun t _ ↦
    (hv₀_sm.mono (ℱ.mono (zero_le (a := t)))).comp_measurable
      (@measurable_snd _ _ Subtype.instMeasurableSpace (ℱ t))
  have hv₀_sq_int : Integrable (fun ω ↦ ‖v₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hv₀_lp.aestronglyMeasurable).mp hv₀_lp
  refine ⟨hβ, hι_inj, hι_dense, surjective_inclusionInDoubleDual_hilbert, one_lt_two, hθ, le_rfl,
    by positivity, ?_, fun _ _ ↦ isStronglyProgressiveOn_const ℱ T 0,
    hv₀_prog.norm.comp_continuous (continuous_const.mul (continuous_pow 2)),
    fun _ _ _ ↦ by positivity,
    Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne), ?_,
    fun _ _ ω ↦ isHemicontinuous_of_continuous (by fun_prop), ?_, ?_, ?_⟩
  · intro u hu w
    have hcomp : (fun t ω ↦ (-θ_L • innerSL ℝ (u t ω - v₀ ω)) w) =
        fun t ω ↦ (-θ_L) * ⟪u t ω - v₀ ω, w⟫_ℝ := by
      ext t ω; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hcomp]
    exact ((hu.sub hv₀_prog).inner (isStronglyProgressiveOn_const ℱ T w)).comp_continuous
      (continuous_const.mul continuous_id)
  · have heq : (fun ω ↦ ∫ _ in Set.Icc (0 : ℝ) T, (θ_L + 2 * θ_L ^ 2) * ‖v₀ ω‖ ^ 2) =
        fun ω ↦ ((T : ℝ) * (θ_L + 2 * θ_L ^ 2)) * ‖v₀ ω‖ ^ 2 := by
      ext ω; rw [setIntegral_const, Real.volume_real_Icc_of_le T.coe_nonneg, sub_zero, smul_eq_mul]
      ring
    rw [heq]; exact hv₀_sq_int.const_mul _
  · intro _ _ ω
    refine ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, fun u v ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
      zero_pow two_ne_zero, add_zero, zero_mul, sub_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    have hsub : -θ_L * ⟪u - v₀ ω, u - v⟫_ℝ - -θ_L * ⟪v - v₀ ω, u - v⟫_ℝ = -θ_L * ‖u - v‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
    rw [hsub]; nlinarith [sq_nonneg ‖u - v‖]
  · intro _ _ ω
    refine ⟨one_lt_two, hθ, fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, fun v ↦ ?_⟩
    simp only [Pi.zero_apply, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero,
      add_zero, zero_mul, smul_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, smul_eq_mul, Real.rpow_two]
    have hcs : ⟪v₀ ω, v⟫_ℝ ≤ ‖v₀ ω‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖v‖ - ‖v₀ ω‖), show 0 ≤ 2 * θ_L ^ 2 * ‖v₀ ω‖ ^ 2 by positivity]
  · intro _ _ ω v
    rw [show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two,
      norm_smul, norm_neg, Real.norm_of_nonneg hθ.le, innerSL_apply_norm, mul_pow]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v (v₀ ω)) 2
    nlinarith [sq_nonneg (‖v‖ - ‖v₀ ω‖), sq_nonneg θ_L,
      mul_nonneg hθ.le (sq_nonneg ‖v₀ ω‖)]

/-- Stationary constant-state variational solution on a Hilbert space `W`: for any
`ℱ 0`-strongly measurable `v₀ ∈ L^2(P; W)`, `(fun _ ↦ v₀, fun _ ↦ ι ∘ v₀)` solves the zero-noise
variational SPDE with restoring drift `v ↦ -θ_L • innerSL ℝ (v - v₀ ω)` at `p = 2`. -/
theorem isVariationalSPDESolution_const_of_hilbert [CompleteSpace H] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    (T : ℝ≥0) (ι : W →L[ℝ] H) (θ_L : ℝ) {v₀ : Ω → W} (hv₀_sm : StronglyMeasurable[ℱ 0] v₀)
    (hv₀_lp : MemLp v₀ 2 P) :
    IsVariationalSPDESolution ℱ P β e T ι
      (fun _ ω v ↦ -θ_L • innerSL ℝ (v - v₀ ω)) 0 2
      (fun ω ↦ ι (v₀ ω)) (fun _ ω ↦ v₀ ω) (fun _ ω ↦ ι (v₀ ω)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hu_prog : IsStronglyProgressiveOn ℱ T (fun _ ω ↦ v₀ ω) := fun t _ ↦
    (hv₀_sm.mono (ℱ.mono (zero_le (a := t)))).comp_measurable
      (@measurable_snd _ _ Subtype.instMeasurableSpace (ℱ t))
  have hv₀_sq_int : Integrable (fun ω ↦ ‖v₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hv₀_lp.aestronglyMeasurable).mp hv₀_lp
  have hu_int_P : Integrable (fun ω ↦ ∫ _ in Set.Icc (0 : ℝ) T, ‖v₀ ω‖ ^ (2 : ℝ)) P := by
    rw [show (fun ω ↦ ∫ _ in Set.Icc (0 : ℝ) T, ‖v₀ ω‖ ^ (2 : ℝ)) =
        fun ω ↦ (T : ℝ) * ‖v₀ ω‖ ^ 2 by
      ext ω; rw [Real.rpow_two, setIntegral_const, Real.volume_real_Icc_of_le T.coe_nonneg,
        sub_zero, smul_eq_mul]]
    exact hv₀_sq_int.const_mul (T : ℝ)
  have hX_sup : HasContinuousSupMoment ℱ P T 2 (fun _ ω ↦ ι (v₀ ω)) :=
    ⟨fun t _ ↦ ι.continuous.comp_stronglyMeasurable (hv₀_sm.mono (ℱ.mono (zero_le (a := t)))),
      fun _ ↦ continuousOn_const, by
      simp only [Set.Nonempty.image_const (Set.nonempty_Iic (a := T)), csSup_singleton]
      exact (hv₀_lp.norm.const_mul ‖ι‖).mono'
        (ι.continuous.comp_stronglyMeasurable (hv₀_sm.mono (ℱ.le 0))).norm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ι.le_opNorm _)⟩
  exact ⟨hu_prog, Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
    hu_int_P, hX_sup, Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp,
    0, 0, isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e T,
    isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e hX_sup,
    fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp, Eventually.of_forall fun _ _ _ ↦ by simp⟩

/-- Negative non-tautology witness: any parameter tuple with `θ ≤ 0` fails
`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE`. -/
theorem not_isCoerciveMonotoneVariationalSPDE_of_coercivityConst_nonpos
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ} (hθ : θ ≤ 0) :
    ¬ IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f :=
  fun h ↦ hθ.not_gt h.coercivityConst_pos

/-- Negative non-tautology witness: on a probability space with separable `V` and an injective
dense embedding `ι : V →L[ℝ] H`, the zero process `(0, 0)` is not a variational solution for any
nonzero initial datum `X₀ = const (ι v₀)`. -/
theorem not_isVariationalSPDESolution_zero_of_ne_zero {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace.SeparableSpace V] {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p : ℝ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    ¬ IsVariationalSPDESolution ℱ P β e T ι A B p (fun _ ↦ ι v₀) 0 0 := by
  intro hsol
  obtain ⟨_, hω⟩ := (hsol.ae_eval_zero_eq hι_dense).exists
  exact hv₀ (hι_inj (by simpa using hω.symm))

end VariationalSPDE

private noncomputable def weightedDiagFinTwo :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else (1 / 2 : ℝ) * x 1
      map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma weightedDiagFinTwo_bijective : Function.Bijective weightedDiagFinTwo := by
  refine ⟨fun x y h ↦ ?_,
    fun y ↦ ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y 0 else 2 * y 1, ?_⟩⟩
  · ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) h
    fin_cases i <;> simpa [weightedDiagFinTwo] using hi
  · ext i; fin_cases i <;> simp [weightedDiagFinTwo]

/-- **Positive non-vacuity witness for `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE`** on
`EuclideanSpace ℝ (Fin 2)` with the weighted diagonal embedding `ι(x₀, x₁) = (x₀, x₁ / 2)` and
horizon `T = 1`. -/
theorem exists_isCoerciveMonotoneVariationalSPDE_nontrivial.{u} (κ : Type u)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → (U →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ),
      @IsCoerciveMonotoneVariationalSPDE Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β 1 ι A B p θ K Cgrow f := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, weightedDiagFinTwo, _, _, _, _, _, _, _,
    isCoerciveMonotoneVariationalSPDE_restoring_of_hilbert hβ 1 weightedDiagFinTwo
      weightedDiagFinTwo_bijective.injective weightedDiagFinTwo_bijective.surjective.denseRange
      zero_lt_one (v₀ := (0 : Ω → EuclideanSpace ℝ (Fin 2))) stronglyMeasurable_zero MemLp.zero⟩

/-- **Positive non-vacuity witness for `ProbabilityTheory.IsVariationalSPDESolution`** on
`EuclideanSpace ℝ (Fin 2)` with the weighted diagonal embedding, `T = 1`, admissible
coercive-monotone data, and nonzero `u 0` and `X 0`. -/
theorem exists_isVariationalSPDESolution_nontrivial.{u} {κ : Type u}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (e : HilbertBasis κ ℝ U) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → (U →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (u X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      @IsCoerciveMonotoneVariationalSPDE Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β 1 ι A B p θ K Cgrow f ∧
      ¬ (u 0 =ᵐ[P] 0) ∧ ¬ (X 0 =ᵐ[P] 0) ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p X₀ u X := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀, h0] using (show ‖e₀‖ = 1 by simp [e₀])
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, weightedDiagFinTwo, _, _, _, _, _, _, _, _, _, _,
    isCoerciveMonotoneVariationalSPDE_restoring_of_hilbert hβ 1 weightedDiagFinTwo
      weightedDiagFinTwo_bijective.injective weightedDiagFinTwo_bijective.surjective.denseRange
      zero_lt_one (v₀ := fun _ ↦ e₀) stronglyMeasurable_const (memLp_const e₀),
    fun hae ↦ he₀_ne hae.exists.choose_spec,
    fun hae ↦ he₀_ne (weightedDiagFinTwo_bijective.injective
      (by simpa using hae.exists.choose_spec)),
    isVariationalSPDESolution_const_of_hilbert hβ e 1 weightedDiagFinTwo 1
      (v₀ := fun _ ↦ e₀) stronglyMeasurable_const (memLp_const e₀)⟩

end ProbabilityTheory
