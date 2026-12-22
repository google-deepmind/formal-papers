module

public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

/-!
# Finite-Order Spectral Poles, Nilpotent Riesz Parts, and Laurent Residue Calculus

Extending `PaperLib.Analysis.Spectral.RieszProjection.SimplePole`, this module develops the
canonical nilpotent Riesz operator `A.pointRieszNilpotent s₀` and finite-order pole predicate
`A.IsFiniteSpectralPole s₀ m` at an isolated spectral point `s₀` of a closed linear operator
`A : E →ₗ.[ℂ] E` on a complex Banach space `E`.

At a pole of order at most `m ≥ 1` (`N ^ m = 0` where `N = (A - s₀ I) P_{s₀}`), the powers
`N ^ k * P_{s₀}` (`k : ℕ`) are given by Dunford–Riesz contour integrals of `(s - s₀) ^ k`,
satisfy `A (N ^ k P_{s₀} x) = s₀ • N ^ k P_{s₀} x + N ^ (k + 1) P_{s₀} x`, and yield the finite
principal-part Laurent decomposition
`A.resolvent z = ∑ k ∈ Finset.range m, ((z - s₀) ^ (k + 1))⁻¹ • (N ^ k * P_{s₀}) + H z`
with `H` analytic on an isolating ball `Metric.ball s₀ r`. Consequently, `A.resolvent` is
meromorphic at `s₀`, Dunford–Riesz contour integrals evaluate via higher-order Cauchy residues
`∑ k < m, (k ! : ℂ)⁻¹ • (iteratedDeriv k φ s₀ • (N ^ k * P_{s₀}))`, and the Dunford–Riesz
exponential integral yields `exp (s₀ * t) • ∑ k < m, (t ^ k / k !) • (N ^ k * P_{s₀})`.

## Main declarations

* `LinearPMap.pointRieszNilpotent`, `LinearPMap.pointRieszNilpotent_def`,
  `LinearPMap.pointRieszNilpotent_eq_rieszIntegral`: canonical cycle-independent nilpotent Riesz
  operator at an isolated spectral point.
* `LinearPMap.pointRieszNilpotent_mul_pointRieszProjection`,
  `LinearPMap.pointRieszProjection_mul_pointRieszNilpotent`,
  `LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection`,
  `LinearPMap.pointRieszNilpotent_pow_eq_rieszIntegral`: multiplicative and Dunford–Riesz power
  identities for `N ^ k * P_{s₀}`.
* `LinearPMap.pointRieszNilpotent_mem_domain`,
  `LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain`,
  `LinearPMap.apply_pointRieszProjection_eq_smul_add_nilpotent`,
  `LinearPMap.apply_pointRieszNilpotent_pow_mul_pointRieszProjection`: generalized-eigenspace
  recurrence `A (N ^ k P_{s₀} x) = s₀ • N ^ k P_{s₀} x + N ^ (k + 1) P_{s₀} x`.
* `LinearPMap.IsFiniteSpectralPole`, `LinearPMap.isFiniteSpectralPole_iff`,
  `LinearPMap.isFiniteSpectralPole_one_iff_isSimpleSpectralPole`: finite-order spectral pole
  predicate coinciding with `IsSimpleSpectralPole` at `m = 1`.
* `LinearPMap.exists_analyticOnNhd_resolvent_eq_finitePole`,
  `LinearPMap.meromorphicAt_resolvent_of_isFiniteSpectralPole`,
  `LinearPMap.meromorphicOn_resolvent_of_forall_isFiniteSpectralPole`: principal-part Laurent
  decomposition and meromorphicity of the resolvent.
* `LinearPMap.rieszIntegral_eq_sum_iteratedDeriv_pointRieszNilpotent`,
  `LinearPMap.rieszIntegral_exp_eq_finitePole`: finite-pole residue evaluation and exponential
  Jordan–Riesz block formula.
* `LinearPMap.pointRieszNilpotent_jordanTwoOp_zero`,
  `LinearPMap.isFiniteSpectralPole_jordanTwoOp_zero`,
  `LinearPMap.not_isFiniteSpectralPole_jordanTwoOp_zero_one`: order-2 witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Mickaël D. Chekroun, Valerio Lucarini, *Ruelle--Pollicott Theory for Metastable Systems: A
  Unified Framework for Tipping Transitions*, arXiv:2609.02614 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval Real

namespace LinearPMap

section FinitePole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **canonical point Riesz nilpotent operator** `(A - s₀ I) P_{s₀}` at an isolated spectral
point `s₀`, defined via the Dunford–Riesz contour integral of `s ↦ s - s₀` on an isolating circle
and proved cycle-independent in `LinearPMap.pointRieszNilpotent_eq_rieszIntegral`. Outside
isolated spectral points it defaults to `0`. -/
def pointRieszNilpotent (A : E →ₗ.[ℂ] E) (s₀ : ℂ) : E →L[ℂ] E := by
  classical
  exact if h : A.IsIsolatedSpectralPoint s₀ then
    A.rieszIntegral (fun s ↦ s - s₀)
      (circleCycle s₀ ((isIsolatedSpectralPoint_iff.mp h).choose / 2))
  else 0

/-- Unfolding lemma for `LinearPMap.pointRieszNilpotent`. -/
theorem pointRieszNilpotent_def (A : E →ₗ.[ℂ] E) (s₀ : ℂ) :
    A.pointRieszNilpotent s₀ =
      @dite _ (A.IsIsolatedSpectralPoint s₀) (Classical.propDecidable _)
        (fun h ↦ A.rieszIntegral (fun s ↦ s - s₀)
          (circleCycle s₀ ((isIsolatedSpectralPoint_iff.mp h).choose / 2)))
        (fun _ ↦ 0) := by
  rw [pointRieszNilpotent]

/-- An isolated spectral point `s₀` is a **finite-order spectral pole** of order at most `m ≥ 1`
if `A.pointRieszNilpotent s₀ ^ m = 0`. -/
structure IsFiniteSpectralPole (A : E →ₗ.[ℂ] E) (s₀ : ℂ) (m : ℕ) : Prop where
  /-- The pole order bound `m` is at least `1`. -/
  one_le_order : 1 ≤ m
  /-- `s₀` is an isolated point of `A.spectrum`. -/
  isIsolated : A.IsIsolatedSpectralPoint s₀
  /-- The nilpotent part vanishes at power `m`. -/
  nilpotent_pow : A.pointRieszNilpotent s₀ ^ m = 0

/-- Unfolding lemma for `LinearPMap.IsFiniteSpectralPole`. -/
theorem isFiniteSpectralPole_iff {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {m : ℕ} :
    A.IsFiniteSpectralPole s₀ m ↔
      1 ≤ m ∧ A.IsIsolatedSpectralPoint s₀ ∧ A.pointRieszNilpotent s₀ ^ m = 0 :=
  ⟨fun h ↦ ⟨h.one_le_order, h.isIsolated, h.nilpotent_pow⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

variable [CompleteSpace E]

/-- **Cycle independence of `pointRieszNilpotent`.** For any spectral cycle `C` isolating `{s₀}`,
`A.pointRieszNilpotent s₀ = A.rieszIntegral (fun s ↦ s - s₀) C`. -/
theorem pointRieszNilpotent_eq_rieszIntegral {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {C : Cycle}
    (hiso : A.IsIsolatedSpectralPoint s₀) (hC : A.IsSpectralCycle {s₀} C) :
    A.pointRieszNilpotent s₀ = A.rieszIntegral (fun s ↦ s - s₀) C := by
  classical
  rw [pointRieszNilpotent_def, dite_eq_left hiso]
  obtain ⟨hr, hball⟩ := (isIsolatedSpectralPoint_iff.mp hiso).choose_spec
  exact rieszIntegral_eq_of_isSpectralCycle_entire (differentiable_id.sub (differentiable_const s₀))
    (isSpectralCycle_circleCycle hball (half_pos hr) (half_lt_self hr)) hC

/-- Right-absorbing property `N * P_{s₀} = N`. -/
theorem pointRieszNilpotent_mul_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) :
    A.pointRieszNilpotent s₀ * A.pointRieszProjection s₀ = A.pointRieszNilpotent s₀ := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszNilpotent_eq_rieszIntegral hiso hC, pointRieszProjection_eq_rieszProjection hiso hC,
    rieszProjection_def]
  have hmul := rieszIntegral_mul_rieszIntegral isOpen_univ
    (φ := fun s ↦ s - s₀) (ψ := fun _ ↦ (1 : ℂ))
    (differentiable_id.sub (differentiable_const s₀)).differentiableOn
    (differentiableOn_const 1) hC (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ _)
  simpa only [mul_one] using hmul

/-- Left-absorbing property `P_{s₀} * N = N`. -/
theorem pointRieszProjection_mul_pointRieszNilpotent {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) :
    A.pointRieszProjection s₀ * A.pointRieszNilpotent s₀ = A.pointRieszNilpotent s₀ := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszNilpotent_eq_rieszIntegral hiso hC, pointRieszProjection_eq_rieszProjection hiso hC,
    rieszProjection_def]
  have hmul := rieszIntegral_mul_rieszIntegral isOpen_univ
    (φ := fun _ ↦ (1 : ℂ)) (ψ := fun s ↦ s - s₀)
    (differentiableOn_const 1)
    (differentiable_id.sub (differentiable_const s₀)).differentiableOn
    hC (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _)
  simpa only [one_mul] using hmul

/-- For every `k : ℕ`, `N ^ k * P_{s₀}` equals the Dunford–Riesz contour integral of
`s ↦ (s - s₀) ^ k`. -/
theorem pointRieszNilpotent_pow_mul_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {C : Cycle}
    (hiso : A.IsIsolatedSpectralPoint s₀) (hC : A.IsSpectralCycle {s₀} C) (k : ℕ) :
    A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀ =
      A.rieszIntegral (fun s ↦ (s - s₀) ^ k) C := by
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul, rieszProjection_def] using
      pointRieszProjection_eq_rieszProjection hiso hC
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, pointRieszNilpotent_eq_rieszIntegral hiso hC]
    have hmul := rieszIntegral_mul_rieszIntegral isOpen_univ
      (φ := fun s ↦ s - s₀) (ψ := fun s ↦ (s - s₀) ^ k)
      (differentiable_id.sub (differentiable_const s₀)).differentiableOn
      ((differentiable_id.sub (differentiable_const s₀)).pow k).differentiableOn
      hC (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _)
    rw [hmul]
    refine rieszIntegral_congr fun s _ ↦ ?_
    rw [pow_succ']

/-- For `k ≥ 1`, `N ^ k` equals the Dunford–Riesz contour integral of `s ↦ (s - s₀) ^ k`. -/
theorem pointRieszNilpotent_pow_eq_rieszIntegral {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {C : Cycle}
    (hiso : A.IsIsolatedSpectralPoint s₀) (hC : A.IsSpectralCycle {s₀} C) {k : ℕ}
    (hk : 1 ≤ k) :
    A.pointRieszNilpotent s₀ ^ k = A.rieszIntegral (fun s ↦ (s - s₀) ^ k) C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, pow_one]
  calc A.pointRieszNilpotent s₀ ^ m * A.pointRieszNilpotent s₀
      = A.pointRieszNilpotent s₀ ^ m * (A.pointRieszNilpotent s₀ * A.pointRieszProjection s₀) := by
          rw [pointRieszNilpotent_mul_pointRieszProjection hiso]
    _ = A.pointRieszNilpotent s₀ ^ (m + 1) * A.pointRieszProjection s₀ := by
          rw [← mul_assoc, ← pow_succ]
    _ = A.rieszIntegral (fun s ↦ (s - s₀) ^ (m + 1)) C :=
          pointRieszNilpotent_pow_mul_pointRieszProjection hiso hC (m + 1)

/-- The nilpotent operator `A.pointRieszNilpotent s₀` maps into `A.domain`. -/
theorem pointRieszNilpotent_mem_domain {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) (x : E) :
    A.pointRieszNilpotent s₀ x ∈ A.domain := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszNilpotent_eq_rieszIntegral hiso hC]
  exact rieszIntegral_mem_domain hC.isIn_resolventSet
    (continuous_id.sub continuous_const).continuousOn x

/-- For every `k : ℕ`, `N ^ k * P_{s₀}` maps into `A.domain`. -/
theorem pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) (k : ℕ) (x : E) :
    (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) x ∈ A.domain := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszNilpotent_pow_mul_pointRieszProjection hiso hC k]
  exact rieszIntegral_mem_domain hC.isIn_resolventSet
    ((continuous_id.sub continuous_const).pow k).continuousOn x

/-- Decomposition of `A` on the range of `P_{s₀}`:
`A (P_{s₀} x) = s₀ • P_{s₀} x + N_{s₀} x`. -/
theorem apply_pointRieszProjection_eq_smul_add_nilpotent {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) (x : E) :
    A ⟨A.pointRieszProjection s₀ x, pointRieszProjection_mem_domain hiso x⟩ =
      s₀ • A.pointRieszProjection s₀ x + A.pointRieszNilpotent s₀ x := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP : A.pointRieszProjection s₀ = A.rieszProjection C :=
    pointRieszProjection_eq_rieszProjection hiso hC
  have hN : A.pointRieszNilpotent s₀ = A.rieszIntegral (fun s ↦ s - s₀) C :=
    pointRieszNilpotent_eq_rieszIntegral hiso hC
  have hsub : A ⟨A.rieszProjection C x, rieszProjection_mem_domain hC.isIn_resolventSet x⟩ -
      s₀ • A.rieszProjection C x = A.rieszIntegral (fun s ↦ s - s₀) C x := by
    rw [apply_rieszProjection hC.isIn_resolventSet x, rieszProjection_def]
    have hsmul : s₀ • A.rieszIntegral (fun _ ↦ 1) C x = A.rieszIntegral (fun _ ↦ s₀) C x := by
      have h := rieszIntegral_const_smul A s₀ (fun _ ↦ (1 : ℂ)) C
      have h1 : (fun s : ℂ ↦ s₀ * (1 : ℂ)) = fun _ ↦ s₀ := funext fun _ ↦ mul_one s₀
      rw [h1] at h
      exact (DFunLike.congr_fun h x).symm
    rw [hsmul, ← _root_.sub_apply, ← rieszIntegral_sub hC.isIn_resolventSet continuousOn_id
      continuousOn_const]
    rfl
  have hdom : (⟨A.pointRieszProjection s₀ x, pointRieszProjection_mem_domain hiso x⟩ : A.domain) =
      ⟨A.rieszProjection C x, rieszProjection_mem_domain hC.isIn_resolventSet x⟩ :=
    Subtype.ext (DFunLike.congr_fun hP x)
  rw [hdom, hN, ← hsub, hP]
  abel

/-- Generalized-eigenspace recurrence on every nilpotent power level `k : ℕ`:
`A ((N ^ k * P_{s₀}) x) = s₀ • (N ^ k * P_{s₀}) x + (N ^ (k + 1) * P_{s₀}) x`. -/
theorem apply_pointRieszNilpotent_pow_mul_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) (k : ℕ) (x : E) :
    A ⟨(A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) x,
        pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hiso k x⟩ =
      s₀ • (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) x +
        (A.pointRieszNilpotent s₀ ^ (k + 1) * A.pointRieszProjection s₀) x := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hcont_k : ContinuousOn (fun s : ℂ ↦ (s - s₀) ^ k) (Cycle.trace C) :=
    ((continuous_id.sub continuous_const).pow k).continuousOn
  have hcont_k1 : ContinuousOn (fun s : ℂ ↦ (s - s₀) ^ (k + 1)) (Cycle.trace C) :=
    ((continuous_id.sub continuous_const).pow (k + 1)).continuousOn
  have hdiff_k : DifferentiableOn ℂ (fun s : ℂ ↦ (s - s₀) ^ k) univ :=
    ((differentiable_id.sub (differentiable_const s₀)).pow k).differentiableOn
  have h0 : Cycle.integral (fun s : ℂ ↦ (s - s₀) ^ k) C = 0 :=
    Cycle.homologyCauchyTheorem isOpen_univ (Cycle.isIn_iff.mpr (subset_univ _)) hdiff_k
      (Cycle.isNullHomologous_univ _)
  have hk_eq := pointRieszNilpotent_pow_mul_pointRieszProjection hiso hC k
  have hk1_eq := pointRieszNilpotent_pow_mul_pointRieszProjection hiso hC (k + 1)
  have hdom : (⟨(A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) x,
      pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hiso k x⟩ : A.domain) =
      ⟨A.rieszIntegral (fun s ↦ (s - s₀) ^ k) C x,
        rieszIntegral_mem_domain hC.isIn_resolventSet hcont_k x⟩ :=
    Subtype.ext (DFunLike.congr_fun hk_eq x)
  rw [hdom, apply_rieszIntegral hC.isIn_resolventSet hcont_k x, h0, mul_zero, zero_smul, sub_zero,
    hk_eq, hk1_eq]
  have hsmul : s₀ • A.rieszIntegral (fun s ↦ (s - s₀) ^ k) C x =
      A.rieszIntegral (fun s ↦ s₀ * (s - s₀) ^ k) C x := by
    have h := rieszIntegral_const_smul A s₀ (fun s : ℂ ↦ (s - s₀) ^ k) C
    exact (DFunLike.congr_fun h x).symm
  rw [hsmul, ← _root_.add_apply,
    ← rieszIntegral_add (φ := fun s ↦ s₀ * (s - s₀) ^ k) (ψ := fun s ↦ (s - s₀) ^ (k + 1))
      hC.isIn_resolventSet (continuousOn_const.mul hcont_k) hcont_k1]
  refine DFunLike.congr_fun (rieszIntegral_congr fun s _ ↦ ?_) x
  rw [pow_succ']
  ring

/-- Equivalence between `IsFiniteSpectralPole A s₀ 1` and `IsSimpleSpectralPole A s₀`. -/
theorem isFiniteSpectralPole_one_iff_isSimpleSpectralPole {A : E →ₗ.[ℂ] E} {s₀ : ℂ} :
    A.IsFiniteSpectralPole s₀ 1 ↔ A.IsSimpleSpectralPole s₀ := by
  constructor
  · rintro ⟨_, hiso, hN⟩
    rw [pow_one] at hN
    refine ⟨hiso, fun x ↦ ?_⟩
    have h := apply_pointRieszProjection_eq_smul_add_nilpotent hiso x
    rw [hN, _root_.zero_apply, add_zero] at h
    rw [← h]
    exact A.mem_graph ⟨A.pointRieszProjection s₀ x, pointRieszProjection_mem_domain hiso x⟩
  · intro hsp
    refine ⟨le_rfl, hsp.isIsolated, ?_⟩
    rw [pow_one]
    ext x
    have h := apply_pointRieszProjection_eq_smul_add_nilpotent hsp.isIsolated x
    rw [hsp.apply_pointRieszProjection x] at h
    have hN0 : A.pointRieszNilpotent s₀ x = 0 := by
      have h' := congrArg (fun v : E ↦ v - s₀ • A.pointRieszProjection s₀ x) h
      simpa using h'.symm
    simpa using hN0

/-- **Finite-Pole Resolvent Laurent Theorem.** If `s₀` is a finite-order spectral pole of `A` of
order at most `m` isolated in `Metric.ball s₀ r`, then there exists an operator-valued function
`H : ℂ → E →L[ℂ] E` analytic on `Metric.ball s₀ r` such that for every
`z ∈ Metric.ball s₀ r \ {s₀}`,
`A.resolvent z = ∑ k ∈ Finset.range m, ((z - s₀) ^ (k + 1))⁻¹ • (N ^ k * P_{s₀}) + H z`. -/
theorem exists_analyticOnNhd_resolvent_eq_finitePole {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {m : ℕ}
    {r : ℝ} (hfp : A.IsFiniteSpectralPole s₀ m) (hr : 0 < r)
    (hiso : Metric.ball s₀ r ∩ A.spectrum = {s₀}) :
    ∃ H : ℂ → E →L[ℂ] E, AnalyticOnNhd ℂ H (Metric.ball s₀ r) ∧
      ∀ z ∈ Metric.ball s₀ r \ {s₀},
        A.resolvent z =
          (∑ k ∈ Finset.range m,
            ((z - s₀) ^ (k + 1))⁻¹ •
              (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀)) + H z := by
  let C := circleCycle s₀ (r / 2)
  have hC : A.IsSpectralCycle {s₀} C :=
    isSpectralCycle_circleCycle hiso (half_pos hr) (half_lt_self hr)
  have hP_eq : A.pointRieszProjection s₀ = A.rieszProjection C :=
    pointRieszProjection_eq_rieszProjection hfp.isIsolated hC
  let P := A.rieszProjection C
  let Q_N : E →L[ℂ] LinearMap.ker P.toLinearMap :=
    (1 - P).codRestrict (LinearMap.ker P.toLinearMap) fun x ↦ by
      change P (x - P x) = 0
      rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  let Φ : (LinearMap.ker P.toLinearMap →L[ℂ] LinearMap.ker P.toLinearMap) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E (LinearMap.ker P.toLinearMap) E
      (LinearMap.ker P.toLinearMap).subtypeL).comp
      ((ContinuousLinearMap.compL ℂ E (LinearMap.ker P.toLinearMap)
        (LinearMap.ker P.toLinearMap)).flip Q_N)
  let H : ℂ → E →L[ℂ] E := fun z ↦ Φ ((spectralPartOnKer hC.isIn_resolventSet).resolvent z)
  have hball_sub :
      Metric.ball s₀ r ⊆ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
    intro z hz
    by_contra hnot
    have hzspec : z ∈ (spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (mem_spectrum_iff _ _).mpr hnot
    rw [spectrum_spectralPartOnKer hC] at hzspec
    exact hzspec.2 (hiso ▸ ⟨hz, hzspec.1⟩)
  refine ⟨H, fun z hz ↦ (Φ.analyticAt _).comp
    ((spectralPartOnKer hC.isIn_resolventSet).analyticOnNhd_resolvent z (hball_sub hz)),
    fun z hz ↦ ?_⟩
  have hzR : z ∈ A.continuousResolventSet := by
    by_contra hnot
    have hzA : z ∈ A.spectrum := (mem_spectrum_iff A z).mpr hnot
    exact hz.2 (hiso ▸ ⟨hz.1, hzA⟩)
  have hzs : z - s₀ ≠ 0 := sub_ne_zero.mpr hz.2
  ext x
  let term : ℕ → E := fun k ↦ (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) x
  let u : E := ∑ k ∈ Finset.range m, ((z - s₀) ^ (k + 1))⁻¹ • term k
  have hu_dom : u ∈ A.domain :=
    A.domain.sum_mem fun k _ ↦
      A.domain.smul_mem _
        (pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hfp.isIsolated k x)
  have hAu : A ⟨u, hu_dom⟩ =
      ∑ k ∈ Finset.range m, ((z - s₀) ^ (k + 1))⁻¹ • (s₀ • term k + term (k + 1)) := by
    let g : ℕ → A.domain := fun k ↦
      ((z - s₀) ^ (k + 1))⁻¹ •
        ⟨term k, pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hfp.isIsolated k x⟩
    have hsum : (⟨u, hu_dom⟩ : A.domain) = ∑ k ∈ Finset.range m, g k := by
      apply Subtype.ext
      simp [u, g]
    rw [hsum]
    change A.toFun (∑ k ∈ Finset.range m, g k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A (((z - s₀) ^ (k + 1))⁻¹ • ⟨term k, _⟩) = _
    rw [LinearPMap.map_smul,
      apply_pointRieszNilpotent_pow_mul_pointRieszProjection hfp.isIsolated k x]
  have hzm : z • u - A ⟨u, hu_dom⟩ = A.pointRieszProjection s₀ x := by
    rw [hAu]
    have hzu : z • u = ∑ k ∈ Finset.range m, ((z - s₀) ^ (k + 1))⁻¹ • (z • term k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]
    rw [hzu, ← Finset.sum_sub_distrib]
    have hstep : ∑ k ∈ Finset.range m,
        (((z - s₀) ^ (k + 1))⁻¹ • (z • term k) -
          ((z - s₀) ^ (k + 1))⁻¹ • (s₀ • term k + term (k + 1))) =
        ∑ k ∈ Finset.range m,
          (((z - s₀) ^ k)⁻¹ • term k - ((z - s₀) ^ (k + 1))⁻¹ • term (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ((z - s₀) ^ (k + 1))⁻¹ • (z • term k) -
          ((z - s₀) ^ (k + 1))⁻¹ • (s₀ • term k + term (k + 1)) =
          ((z - s₀) ^ (k + 1))⁻¹ • ((z - s₀) • term k) -
            ((z - s₀) ^ (k + 1))⁻¹ • term (k + 1) := by
        rw [sub_smul, smul_sub, smul_add]
        abel
      rw [h1, smul_smul, pow_succ', mul_inv, mul_comm ((z - s₀)⁻¹), mul_assoc,
        inv_mul_cancel₀ hzs, mul_one]
    rw [hstep, Finset.sum_range_sub' (fun k ↦ ((z - s₀) ^ k)⁻¹ • term k) m]
    have htm : term m = 0 := by
      change (A.pointRieszNilpotent s₀ ^ m) (A.pointRieszProjection s₀ x) = 0
      rw [hfp.nilpotent_pow, _root_.zero_apply]
    rw [htm, smul_zero, sub_zero, pow_zero, inv_one, one_smul]
    dsimp [term]
    rw [pow_zero, one_mul]
  have hres_P : A.resolvent z (A.pointRieszProjection s₀ x) = u := by
    have h := resolvent_smul_sub_apply hzR ⟨u, hu_dom⟩
    simpa only [hzm] using h
  have hx_split : x = A.pointRieszProjection s₀ x + (Q_N x : E) := by
    rw [hP_eq]
    change x = P x + (x - P x)
    abel
  have hres_Q : A.resolvent z (Q_N x : E) = H z x := by
    change A.resolvent z (Q_N x : E) =
      ((spectralPartOnKer hC.isIn_resolventSet).resolvent z (Q_N x) : E)
    exact (coe_resolvent_spectralPartOnKer_apply hC.isIn_resolventSet hzR (Q_N x)).symm
  calc A.resolvent z x
      = A.resolvent z (A.pointRieszProjection s₀ x + (Q_N x : E)) := by rw [← hx_split]
    _ = A.resolvent z (A.pointRieszProjection s₀ x) + A.resolvent z (Q_N x : E) :=
        (A.resolvent z).map_add _ _
    _ = u + H z x := by rw [hres_P, hres_Q]
    _ = (∑ k ∈ Finset.range m,
          ((z - s₀) ^ (k + 1))⁻¹ •
            (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀)) x + H z x := by
        simp [u, term]

/-- The resolvent `A.resolvent` is meromorphic at every finite-order spectral pole `s₀`. -/
theorem meromorphicAt_resolvent_of_isFiniteSpectralPole {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {m : ℕ}
    (hfp : A.IsFiniteSpectralPole s₀ m) :
    MeromorphicAt A.resolvent s₀ := by
  obtain ⟨r, hr, hiso⟩ := isIsolatedSpectralPoint_iff.mp hfp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ := exists_analyticOnNhd_resolvent_eq_finitePole hfp hr hiso
  have hnhds : Metric.ball s₀ r \ {s₀} ∈ 𝓝[≠] s₀ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hr) {s₀}
  have hev : A.resolvent =ᶠ[𝓝[≠] s₀]
      fun z ↦ (∑ k ∈ Finset.range m,
        ((z - s₀) ^ (k + 1))⁻¹ •
          (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀)) + H z :=
    Filter.eventually_of_mem hnhds hdecomp
  have hpolar : MeromorphicAt
      (fun z ↦ ∑ k ∈ Finset.range m,
        ((z - s₀) ^ (k + 1))⁻¹ •
          (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀)) s₀ := by
    refine MeromorphicAt.fun_sum fun k _ ↦ ?_
    exact (((MeromorphicAt.id s₀).sub (.const s₀ s₀)).pow (k + 1)).inv.smul (.const _ s₀)
  exact (hpolar.add (hH s₀ (Metric.mem_ball_self hr)).meromorphicAt).congr hev.symm

/-- If every spectral point of `A` in `U` is a finite-order spectral pole, then `A.resolvent` is
meromorphic on `U`. -/
theorem meromorphicOn_resolvent_of_forall_isFiniteSpectralPole {A : E →ₗ.[ℂ] E} {U : Set ℂ}
    (hfin : ∀ s ∈ U ∩ A.spectrum, ∃ m : ℕ, A.IsFiniteSpectralPole s m) :
    MeromorphicOn A.resolvent U := by
  intro z hzU
  by_cases hzA : z ∈ A.spectrum
  · obtain ⟨m, hm⟩ := hfin z ⟨hzU, hzA⟩
    exact meromorphicAt_resolvent_of_isFiniteSpectralPole hm
  · exact (A.analyticOnNhd_resolvent z
      (not_not.mp ((mem_spectrum_iff A z).not.mp hzA))).meromorphicAt

private lemma continuousOn_sum_finset {ι F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → ℂ → F} {U : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma cycleIntegral_sum_finset {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) {f : ι → ℂ → F} {C : Cycle} (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Cycle.integral (fun _ ↦ (0 : F)) C = 0
    have h0 := Cycle.integral_smul (0 : ℂ) (fun _ : ℂ ↦ (0 : F)) C
    simpa only [zero_smul] using h0
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_cont := continuousOn_sum_finset s hs'
    simp only [Finset.sum_insert ha]
    rw [Cycle.integral_add ha' hsum_cont, ih hs']

/-- **Finite-pole Cauchy residue evaluation.** If `s₀` is a finite-order spectral pole of order at
most `m`, `φ` is holomorphic on an open neighborhood `U` of `s₀`, and `C` is a spectral cycle for
`{s₀}` lying in `U` and null-homologous in `U`, then
`A.rieszIntegral φ C = ∑ k ∈ Finset.range m, (k ! : ℂ)⁻¹ • (iteratedDeriv k φ s₀ • (N ^ k * P))`.
-/
theorem rieszIntegral_eq_sum_iteratedDeriv_pointRieszNilpotent {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    {m : ℕ} {U : Set ℂ} {φ : ℂ → ℂ} {C : Cycle} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) (hC : A.IsSpectralCycle {s₀} C) (hCU : C.IsIn U)
    (hnull : C.IsNullHomologous U) (hfp : A.IsFiniteSpectralPole s₀ m) :
    A.rieszIntegral φ C =
      ∑ k ∈ Finset.range m,
        (Nat.factorial k : ℂ)⁻¹ •
          (iteratedDeriv k φ s₀ •
            (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀)) := by
  obtain ⟨r, hr, hiso⟩ := isIsolatedSpectralPoint_iff.mp hfp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ := exists_analyticOnNhd_resolvent_eq_finitePole hfp hr hiso
  have hs₀U : s₀ ∈ U := by
    by_contra hnot
    have h0 := Cycle.isNullHomologous_iff.mp hnull s₀ hnot
    rw [hC.windingNumber_eq_one s₀ (mem_singleton s₀)] at h0
    exact one_ne_zero h0
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) s₀ ⟨hs₀U, Metric.mem_ball_self hr⟩
  set ρ := δ / 2
  have hρ0 : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  have hclosed_sub : Metric.closedBall s₀ ρ ⊆ U ∩ Metric.ball s₀ r :=
    (Metric.closedBall_subset_ball hρδ).trans hball_sub
  have hρr : ρ < r := by
    have hmem : s₀ + (ρ : ℂ) ∈ Metric.ball s₀ r := by
      refine (hclosed_sub ?_).2
      simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hρ0]
    simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hρ0] using hmem
  let Γ := circleCycle s₀ ρ
  have hΓ_sc : A.IsSpectralCycle {s₀} Γ := isSpectralCycle_circleCycle hiso hρ0 hρr
  have hΓ_in : Γ.IsIn (U ∩ Metric.ball s₀ r) := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hρ0]
    exact Metric.sphere_subset_closedBall.trans hclosed_sub
  have hΓ_null : Γ.IsNullHomologous (U ∩ Metric.ball s₀ r) := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz
    have hzball : z ∉ Metric.closedBall s₀ ρ := fun h ↦ hz (hclosed_sub h)
    rw [Metric.mem_closedBall, not_le] at hzball
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hzball
  rw [rieszIntegral_eq_of_isSpectralCycle hU hφ hC hΓ_sc hCU
    (Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_left))
    hnull (hΓ_null.mono inter_subset_left), rieszIntegral_def]
  have htr_sub : Cycle.trace Γ ⊆ Metric.ball s₀ r \ {s₀} := by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0]
    intro z hz
    refine ⟨(hclosed_sub (Metric.sphere_subset_closedBall hz)).2, ?_⟩
    intro heq
    rw [mem_singleton_iff.mp heq, Metric.mem_sphere, dist_self] at hz
    linarith
  let B : ℕ → E →L[ℂ] E := fun k ↦ A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀
  have hcongr : Cycle.integral (fun s ↦ φ s • A.resolvent s) Γ =
      Cycle.integral (fun s ↦
        (∑ k ∈ Finset.range m, ((s - s₀) ^ (k + 1))⁻¹ • (φ s • B k)) + φ s • H s) Γ := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [hdecomp s (htr_sub hs), smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm (φ s), ← smul_smul]
  have hφ_cont : ContinuousOn φ (Cycle.trace Γ) :=
    hφ.continuousOn.mono ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_left)
  have hH_cont : ContinuousOn H (Cycle.trace Γ) :=
    hH.continuousOn.mono ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_right)
  have hterm_cont : ∀ k ∈ Finset.range m,
      ContinuousOn (fun s ↦ ((s - s₀) ^ (k + 1))⁻¹ • (φ s • B k)) (Cycle.trace Γ) :=
    fun k _ ↦ (((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀ fun s hs ↦
      pow_ne_zero _ (sub_ne_zero.mpr (htr_sub hs).2)).smul (hφ_cont.smul continuousOn_const)
  have hc1 : ContinuousOn
      (fun s ↦ ∑ k ∈ Finset.range m, ((s - s₀) ^ (k + 1))⁻¹ • (φ s • B k)) (Cycle.trace Γ) :=
    continuousOn_sum_finset _ hterm_cont
  have hc2 : ContinuousOn (fun s ↦ φ s • H s) (Cycle.trace Γ) := hφ_cont.smul hH_cont
  have hcauchy_H : Cycle.integral (fun s ↦ φ s • H s) Γ = 0 :=
    Cycle.homologyCauchyTheorem (hU.inter Metric.isOpen_ball) hΓ_in
      ((hφ.mono inter_subset_left).smul (hH.differentiableOn.mono inter_subset_right)) hΓ_null
  have hs₀_off : s₀ ∉ Cycle.trace Γ := fun h ↦ (htr_sub h).2 rfl
  have hint_term : ∀ k ∈ Finset.range m,
      Cycle.integral (fun s ↦ ((s - s₀) ^ (k + 1))⁻¹ • (φ s • B k)) Γ =
        (2 * (Real.pi : ℂ) * Complex.I / (Nat.factorial k : ℂ)) •
          (iteratedDeriv k φ s₀ • B k) := by
    intro k _
    have hcif := Cycle.cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous
      (f := fun s ↦ φ s • B k) (hU.inter Metric.isOpen_ball)
      ((hφ.mono inter_subset_left).smul (differentiableOn_const _)) hΓ_in hΓ_null hs₀_off k
    rw [hΓ_sc.windingNumber_eq_one s₀ (mem_singleton s₀), mul_one] at hcif
    have hderiv : iteratedDeriv k (fun s ↦ φ s • B k) s₀ = iteratedDeriv k φ s₀ • B k :=
      iteratedDeriv_smul_const ((hφ.contDiffOn (n := k) hU).contDiffAt (hU.mem_nhds hs₀U)) (B k)
    rwa [hderiv] at hcif
  rw [hcongr, Cycle.integral_add hc1 hc2, hcauchy_H, add_zero,
    cycleIntegral_sum_finset _ hterm_cont, Finset.sum_congr rfl hint_term]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul,
    ← smul_smul]

private lemma iteratedDeriv_exp_mul (t : ℂ) (n : ℕ) (s₀ : ℂ) :
    iteratedDeriv n (fun s ↦ Complex.exp (s * t)) s₀ = t ^ n * Complex.exp (s₀ * t) := by
  induction n generalizing s₀ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv_fun : deriv (fun s ↦ Complex.exp (s * t)) = fun s ↦ t * Complex.exp (s * t) := by
      ext s
      have hd : HasDerivAt (fun x ↦ x * t) t s := by
        simpa using (hasDerivAt_id s).mul_const t
      simpa [mul_comm] using (hd.cexp).deriv
    have heq : iteratedDeriv n (deriv (fun s ↦ Complex.exp (s * t))) s₀ =
        t * iteratedDeriv n (fun s ↦ Complex.exp (s * t)) s₀ := by
      rw [hderiv_fun, iteratedDeriv_const_mul_field t (fun s ↦ Complex.exp (s * t))]
    rw [heq, ih s₀, pow_succ', mul_assoc]

/-- **Exponential Jordan–Riesz block formula.** For a finite-order spectral pole `s₀` of order at
most `m` isolated by `C` and any complex time `t : ℂ`,
`A.rieszIntegral (fun s ↦ Complex.exp (s * t)) C =
  Complex.exp (s₀ * t) • ∑ k ∈ Finset.range m, (t ^ k / (k ! : ℂ)) • (N ^ k * P)`. -/
theorem rieszIntegral_exp_eq_finitePole {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {m : ℕ} {C : Cycle}
    (hC : A.IsSpectralCycle {s₀} C) (hfp : A.IsFiniteSpectralPole s₀ m) (t : ℂ) :
    A.rieszIntegral (fun s ↦ Complex.exp (s * t)) C =
      Complex.exp (s₀ * t) •
        ∑ k ∈ Finset.range m,
          (t ^ k / (Nat.factorial k : ℂ)) •
            (A.pointRieszNilpotent s₀ ^ k * A.pointRieszProjection s₀) := by
  have hdiff : Differentiable ℂ (fun s ↦ Complex.exp (s * t)) :=
    (differentiable_id.mul_const t).cexp
  rw [rieszIntegral_eq_sum_iteratedDeriv_pointRieszNilpotent isOpen_univ hdiff.differentiableOn hC
    (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _) hfp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_exp_mul, smul_smul, smul_smul]
  congr 1
  ring

end FinitePole

section Witnesses

/-- Explicit nilpotent operator for `jordanTwoOp` at `0`: `N = jordanTwoOp`. -/
theorem pointRieszNilpotent_jordanTwoOp_zero :
    (jordanTwoOp.toLinearMap.toPMap ⊤).pointRieszNilpotent 0 = jordanTwoOp := by
  set A := jordanTwoOp.toLinearMap.toPMap ⊤
  have hiso_ball : Metric.ball (0 : ℂ) 1 ∩ A.spectrum = {0} := by
    rw [spectrum_jordanTwoOp]
    ext z
    simp [Metric.mem_ball]
  have hiso : A.IsIsolatedSpectralPoint 0 :=
    isIsolatedSpectralPoint_iff.mpr ⟨1, zero_lt_one, hiso_ball⟩
  have hC : A.IsSpectralCycle {0} (circleCycle 0 (1 / 2)) :=
    isSpectralCycle_circleCycle hiso_ball (by norm_num) (by norm_num)
  rw [pointRieszNilpotent_eq_rieszIntegral hiso hC, rieszIntegral_def]
  have htr : ∀ s ∈ Cycle.trace (circleCycle 0 (1 / 2)), s ≠ 0 := by
    intro s hs h0
    subst h0
    rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_self] at hs
    norm_num at hs
  let idOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  have hcongr : Cycle.integral (fun s ↦ (s - 0) • A.resolvent s) (circleCycle 0 (1 / 2)) =
      Cycle.integral (fun s ↦ (1 : ℂ) • idOp + s⁻¹ • jordanTwoOp) (circleCycle 0 (1 / 2)) := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs0 := htr s hs
    rw [sub_zero, resolvent_jordanTwoOp hs0, smul_add, smul_smul, mul_inv_cancel₀ hs0, smul_smul]
    congr 2
    field_simp [hs0]
  have hc1 : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ) • idOp) (Cycle.trace (circleCycle 0 (1 / 2))) :=
    continuousOn_const
  have hinv : ContinuousOn (fun s : ℂ ↦ s⁻¹) (Cycle.trace (circleCycle 0 (1 / 2))) :=
    continuousOn_id.inv₀ htr
  have hc2 : ContinuousOn (fun s ↦ s⁻¹ • jordanTwoOp) (Cycle.trace (circleCycle 0 (1 / 2))) :=
    hinv.smul continuousOn_const
  have hI0 : Cycle.integral (fun _ : ℂ ↦ (1 : ℂ)) (circleCycle 0 (1 / 2)) = 0 :=
    Cycle.homologyCauchyTheorem isOpen_univ (Cycle.isIn_iff.mpr (subset_univ _))
      (differentiableOn_const 1) (Cycle.isNullHomologous_univ _)
  have hI1 : Cycle.integral (fun s : ℂ ↦ s⁻¹) (circleCycle 0 (1 / 2)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    rw [Cycle.integral_circleCycle]
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
    hI0, hI1, zero_smul, zero_add, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Positive order-2 witness.** Zero is a finite-order spectral pole of order at most `2` of
`jordanTwoOp`. -/
theorem isFiniteSpectralPole_jordanTwoOp_zero :
    (jordanTwoOp.toLinearMap.toPMap ⊤).IsFiniteSpectralPole 0 2 := by
  refine ⟨by norm_num, not_isSimpleSpectralPole_jordanTwoOp_zero.1, ?_⟩
  rw [pointRieszNilpotent_jordanTwoOp_zero]
  ext x i
  fin_cases i <;> simp [sq]

/-- **Sharpness witness.** Zero is not a finite-order spectral pole of order `1` of
`jordanTwoOp`. -/
theorem not_isFiniteSpectralPole_jordanTwoOp_zero_one :
    ¬ (jordanTwoOp.toLinearMap.toPMap ⊤).IsFiniteSpectralPole 0 1 := by
  rw [isFiniteSpectralPole_one_iff_isSimpleSpectralPole]
  exact not_isSimpleSpectralPole_jordanTwoOp_zero.2

end Witnesses

end LinearPMap

end
