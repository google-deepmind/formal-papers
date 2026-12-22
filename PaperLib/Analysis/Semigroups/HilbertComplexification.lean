module

public import PaperLib.Analysis.Semigroups.GearhartPruss
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Hilbert $L^2$ Complexification of Strongly Continuous Semigroups and Lower-Bound Stability

This module develops the Hilbert $L^2$ complexification of strongly continuous semigroups and
contraction semigroups on a real inner product space `X`, acting on
`WithLp 2 (TauCeti.Complexification X)`. Unlike the Taylor-norm complexification
`StronglyContinuousSemigroup.complexify`, the `L²` complexification equips `X_ℂ` with a complex
inner product space (and Hilbert space when `X` is complete), making the complex
Gearhart–Prüss–Huang theorem directly applicable to real Hilbert-space contraction semigroups.

In addition, for any complex-linear contraction semigroup on a complex Hilbert space `H` whose
complex generator `A` satisfies the uniform imaginary-axis a priori lower bound
`c ‖x‖ ≤ ‖(i ω) x - A x‖` (`c > 0`, `ω ∈ ℝ`, `x ∈ dom(A)`), a Neumann perturbation from `σ + i ω`
(`σ = c / 4`) places the entire imaginary axis `i ℝ` in the resolvent set `ρ(A)` with
`‖R(i ω, A)‖ ≤ 1 / c`, yielding uniform exponential stability via Gearhart–Prüss–Huang. Combining
both results produces a purely real-Hilbert-space criterion for uniform exponential stability of a
contraction semigroup via its `L²`-complexified generator.

## Main declarations

* `StronglyContinuousSemigroup.complexifyL2`, `ContractionSemigroup.complexifyL2`: the Hilbert
  `L²` complexifications of strongly continuous and contraction semigroups on
  `WithLp 2 (TauCeti.Complexification X)`, with `complexifyL2_def`, `complexifyL2_apply`,
  `complexifyL2_apply_re`, `complexifyL2_apply_im`, `complexifyL2_toLp_ofReal`,
  `norm_complexifyL2_apply`, `complexifyL2_realOperator`, `norm_complexifyL2_realOperator`,
  `isComplexLinear_complexifyL2`, `complexLinearOperator_complexifyL2`,
  `hasGrowthBound_complexifyL2_iff`, `HasGrowthBound.complexifyL2`, and
  `isUniformlyExponentiallyStable_complexifyL2_iff`.
* `StronglyContinuousSemigroup.mem_complexifyL2_domain_iff`,
  `StronglyContinuousSemigroup.complexifyL2_generator_apply`,
  `StronglyContinuousSemigroup.complexifyL2_generator`,
  `StronglyContinuousSemigroup.complexGenerator_complexifyL2`,
  `StronglyContinuousSemigroup.mem_complexifyL2_complexGenerator_graph_iff`: generator domain,
  action, and graph identifications for `S.complexifyL2`.
* `ContractionSemigroup.mem_resolventSet_imag_of_lowerBound`,
  `ContractionSemigroup.norm_resolvent_imag_le_of_lowerBound`,
  `ContractionSemigroup.isUniformlyExponentiallyStable_of_lowerBound_imag`,
  `ContractionSemigroup.isUniformlyExponentiallyStable_of_complexifyL2_lowerBound_imag`:
  imaginary-axis resolvent extension and Gearhart–Prüss stability from an a priori lower bound.
* Nontrivial witnesses on `ℝ`: `dampedIdContraction_complexifyL2_lowerBound`,
  `dampedIdContraction_isUniformlyExponentiallyStable`,
  `toLp_ofReal_one_mem_ker_idContraction_complexifyL2`,
  `not_idContraction_complexifyL2_lowerBound`, and
  `not_idContraction_isUniformlyExponentiallyStable`.

## References

* Jun Zhou, *Exponential Stability of the Linear Semigroup and the Global Attractor for a
  Coupled Suspension Bridge System with Past History*, arXiv:2610.11027 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter TauCeti WithLp
open scoped NNReal Topology InnerProductSpace

namespace TauCeti.Semigroups

/-! ### Section 1: Hilbert $L^2$ complexification of semigroups -/

section ComplexifyL2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- The Hilbert `L²` complexification of a strongly continuous semigroup on a real inner product
space `X`, acting on `WithLp 2 (TauCeti.Complexification X)` at time `t` by
`(S t).complexifyL2.restrictScalars ℝ`. -/
def complexifyL2 (S : StronglyContinuousSemigroup X) :
    StronglyContinuousSemigroup (WithLp 2 (TauCeti.Complexification X)) where
  toFun t := (S t).complexifyL2.restrictScalars ℝ
  map_zero' := by
    rw [S.map_zero, ContinuousLinearMap.complexifyL2_id]
    apply ContinuousLinearMap.ext
    intro z
    rfl
  map_add' s t := by
    rw [S.map_add, ContinuousLinearMap.complexifyL2_comp]
    apply ContinuousLinearMap.ext
    intro z
    rfl
  continuousAt_zero' z := by
    let e := (WithLp.complexificationEquivProd X).toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toHomeomorph
    have h := (S.continuousAt_zero z.ofLp.re).prodMk (S.continuousAt_zero z.ofLp.im)
    have hc := e.symm.continuous.continuousAt.tendsto.comp h
    have heq : ∀ t : ℝ≥0, e.symm (S t z.ofLp.re, S t z.ofLp.im) =
        (S t).complexifyL2.restrictScalars ℝ z := by
      intro t
      apply WithLp.ofLp_injective 2
      apply TauCeti.Complexification.ext <;>
        simp [e, ContinuousLinearMap.ofLp_complexifyL2_apply,
          WithLp.complexificationEquivProd_symm_apply]
    rw [ContinuousAt, ← heq 0]
    exact hc.congr heq

/-- Definitional unfolding of `StronglyContinuousSemigroup.complexifyL2`. -/
theorem complexifyL2_def (S : StronglyContinuousSemigroup X) :
    ⇑S.complexifyL2 = fun t ↦ (S t).complexifyL2.restrictScalars ℝ := (rfl)

/-- Operator evaluation of `StronglyContinuousSemigroup.complexifyL2` at time `t`. -/
theorem complexifyL2_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    S.complexifyL2 t = (S t).complexifyL2.restrictScalars ℝ := (rfl)

/-- The real part of the `L²`-complexified orbit is the original orbit of the real part. -/
@[simp]
theorem complexifyL2_apply_re (S : StronglyContinuousSemigroup X) (t : ℝ≥0)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (S.complexifyL2 t z).ofLp.re = S t z.ofLp.re := by
  rw [S.complexifyL2_apply t, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]

/-- The imaginary part of the `L²`-complexified orbit is the original orbit of the imaginary
part. -/
@[simp]
theorem complexifyL2_apply_im (S : StronglyContinuousSemigroup X) (t : ℝ≥0)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (S.complexifyL2 t z).ofLp.im = S t z.ofLp.im := by
  rw [S.complexifyL2_apply t, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]

/-- The `L²`-complexified semigroup extends the original semigroup along the real embedding. -/
@[simp]
theorem complexifyL2_toLp_ofReal (S : StronglyContinuousSemigroup X) (t : ℝ≥0) (x : X) :
    S.complexifyL2 t (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (S t x)) := by
  rw [S.complexifyL2_apply t, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.complexifyL2_toLp_ofReal]

/-- The operator norm at each time is preserved by Hilbert `L²` complexification. -/
@[simp]
theorem norm_complexifyL2_apply (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    ‖S.complexifyL2 t‖ = ‖S t‖ := by
  rw [S.complexifyL2_apply t, ContinuousLinearMap.norm_restrictScalars,
    ContinuousLinearMap.norm_complexifyL2]

/-- Hilbert `L²` complexification commutes with the real-time operator shim. -/
@[simp]
theorem complexifyL2_realOperator (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.complexifyL2.realOperator t = (S.realOperator t).complexifyL2.restrictScalars ℝ := by
  rw [S.complexifyL2.realOperator_def, S.realOperator_def, S.complexifyL2_apply]

/-- The real-time operator norm is unchanged by Hilbert `L²` complexification. -/
theorem norm_complexifyL2_realOperator (S : StronglyContinuousSemigroup X) (t : ℝ) :
    ‖S.complexifyL2.realOperator t‖ = ‖S.realOperator t‖ := by
  rw [S.complexifyL2_realOperator, ContinuousLinearMap.norm_restrictScalars,
    ContinuousLinearMap.norm_complexifyL2]

/-- The Hilbert `L²`-complexified semigroup is complex linear. -/
theorem isComplexLinear_complexifyL2 (S : StronglyContinuousSemigroup X) :
    S.complexifyL2.IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z x
  rw [S.complexifyL2_apply t, ContinuousLinearMap.coe_restrictScalars',
    (S t).complexifyL2.map_smul]

/-- Bundling an operator of `S.complexifyL2` as complex linear recovers `(S t).complexifyL2`. -/
@[simp]
theorem complexLinearOperator_complexifyL2 (S : StronglyContinuousSemigroup X) (t : ℝ≥0) :
    S.complexifyL2.complexLinearOperator S.isComplexLinear_complexifyL2 t = (S t).complexifyL2 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [S.complexifyL2.complexLinearOperator_apply, S.complexifyL2_apply t,
    ContinuousLinearMap.coe_restrictScalars']

/-- Hilbert `L²` complexification preserves exponential growth bounds with identical constants. -/
theorem hasGrowthBound_complexifyL2_iff (S : StronglyContinuousSemigroup X) (ω M : ℝ) :
    S.complexifyL2.HasGrowthBound ω M ↔ S.HasGrowthBound ω M := by
  constructor
  · intro h
    refine hasGrowthBound_of_bound h.one_le fun t ht ↦ ?_
    simpa only [S.norm_complexifyL2_realOperator] using h.bound t ht
  · intro h
    refine hasGrowthBound_of_bound h.one_le fun t ht ↦ ?_
    simpa only [S.norm_complexifyL2_realOperator] using h.bound t ht

/-- Every exponential growth bound of `S` transfers to `S.complexifyL2`. -/
theorem HasGrowthBound.complexifyL2 {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (h : S.HasGrowthBound ω M) : S.complexifyL2.HasGrowthBound ω M :=
  (S.hasGrowthBound_complexifyL2_iff ω M).2 h

/-- Hilbert `L²` complexification preserves and reflects uniform exponential stability. -/
theorem isUniformlyExponentiallyStable_complexifyL2_iff (S : StronglyContinuousSemigroup X) :
    S.complexifyL2.IsUniformlyExponentiallyStable ↔ S.IsUniformlyExponentiallyStable := by
  simp only [isUniformlyExponentiallyStable_iff, hasGrowthBound_complexifyL2_iff]

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- The Hilbert `L²` complexification of a contraction semigroup on a real inner product space. -/
def complexifyL2 (S : ContractionSemigroup X) :
    ContractionSemigroup (WithLp 2 (TauCeti.Complexification X)) where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.complexifyL2
  contracting t :=
    (StronglyContinuousSemigroup.norm_complexifyL2_apply
      S.toStronglyContinuousSemigroup t).trans_le (S.contracting t)

/-- The underlying `C₀`-semigroup of `S.complexifyL2` is
`S.toStronglyContinuousSemigroup.complexifyL2`. -/
@[simp]
theorem complexifyL2_toStronglyContinuousSemigroup (S : ContractionSemigroup X) :
    S.complexifyL2.toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.complexifyL2 := (rfl)

/-- The real part of a `L²`-complexified contraction-semigroup orbit is the original orbit of the
real part. -/
@[simp]
theorem complexifyL2_apply_re (S : ContractionSemigroup X) (t : ℝ≥0)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (S.complexifyL2 t z).ofLp.re = S t z.ofLp.re :=
  StronglyContinuousSemigroup.complexifyL2_apply_re S.toStronglyContinuousSemigroup t z

/-- The imaginary part of a `L²`-complexified contraction-semigroup orbit is the original orbit of
the imaginary part. -/
@[simp]
theorem complexifyL2_apply_im (S : ContractionSemigroup X) (t : ℝ≥0)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    (S.complexifyL2 t z).ofLp.im = S t z.ofLp.im :=
  StronglyContinuousSemigroup.complexifyL2_apply_im S.toStronglyContinuousSemigroup t z

/-- The `L²`-complexified contraction semigroup extends the original one along the real
embedding. -/
@[simp]
theorem complexifyL2_toLp_ofReal (S : ContractionSemigroup X) (t : ℝ≥0) (x : X) :
    S.complexifyL2 t (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (S t x)) :=
  StronglyContinuousSemigroup.complexifyL2_toLp_ofReal S.toStronglyContinuousSemigroup t x

/-- The `C₀`-semigroup underlying `S.complexifyL2` is complex linear. -/
theorem isComplexLinear_complexifyL2 (S : ContractionSemigroup X) :
    S.complexifyL2.toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_complexifyL2 S.toStronglyContinuousSemigroup

/-- Hilbert `L²` complexification preserves the operator norm of a contraction semigroup at every
time. -/
@[simp]
theorem norm_complexifyL2_apply (S : ContractionSemigroup X) (t : ℝ≥0) :
    ‖S.complexifyL2 t‖ = ‖S t‖ :=
  StronglyContinuousSemigroup.norm_complexifyL2_apply S.toStronglyContinuousSemigroup t

end ContractionSemigroup

/-! ### Section 2: Generator and graph identification for `complexifyL2` -/

namespace StronglyContinuousSemigroup

private theorem tendsto_complexifyL2_genQuot_iff (S : StronglyContinuousSemigroup X)
    (z w : WithLp 2 (TauCeti.Complexification X)) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (S.complexifyL2.realOperator t z - z))
        (𝓝[>] (0 : ℝ)) (𝓝 w) ↔
      Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t z.ofLp.re - z.ofLp.re))
          (𝓝[>] (0 : ℝ)) (𝓝 w.ofLp.re) ∧
      Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t z.ofLp.im - z.ofLp.im))
          (𝓝[>] (0 : ℝ)) (𝓝 w.ofLp.im) := by
  let e := (WithLp.complexificationEquivProd X).toHomeomorph.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toHomeomorph
  rw [e.isEmbedding.tendsto_nhds_iff, Prod.tendsto_iff]
  simp only [e, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    LinearIsometryEquiv.coe_toHomeomorph, Function.comp_apply,
    WithLp.complexificationEquivProd_apply, WithLp.prodContinuousLinearEquiv_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sub, complexifyL2_realOperator,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.ofLp_complexifyL2_apply,
    TauCeti.Complexification.real_smul_re, TauCeti.Complexification.real_smul_im,
    TauCeti.Complexification.sub_re, TauCeti.Complexification.sub_im,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]

/-- Membership in the generator domain of `S.complexifyL2` is coordinatewise membership in
`S.domain`. -/
@[simp]
theorem mem_complexifyL2_domain_iff (S : StronglyContinuousSemigroup X)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    z ∈ S.complexifyL2.domain ↔ z.ofLp.re ∈ S.domain ∧ z.ofLp.im ∈ S.domain := by
  rw [S.complexifyL2.mem_domain_iff_tendsto]
  constructor
  · rintro ⟨w, hw⟩
    have hparts := (S.tendsto_complexifyL2_genQuot_iff z w).mp hw
    exact ⟨(S.mem_domain_iff_tendsto z.ofLp.re).mpr ⟨w.ofLp.re, hparts.1⟩,
      (S.mem_domain_iff_tendsto z.ofLp.im).mpr ⟨w.ofLp.im, hparts.2⟩⟩
  · rintro ⟨hre, him⟩
    refine ⟨WithLp.toLp 2 ⟨S.generator ⟨z.ofLp.re, by simpa using hre⟩,
      S.generator ⟨z.ofLp.im, by simpa using him⟩⟩, ?_⟩
    exact (S.tendsto_complexifyL2_genQuot_iff z _).mpr
      ⟨S.generator_tendsto ⟨z.ofLp.re, hre⟩, S.generator_tendsto ⟨z.ofLp.im, him⟩⟩

/-- The generator of `S.complexifyL2` acts coordinatewise on its domain. -/
theorem complexifyL2_generator_apply (S : StronglyContinuousSemigroup X)
    {z : WithLp 2 (TauCeti.Complexification X)} (hz : z ∈ S.complexifyL2.domain) :
    S.complexifyL2.generator ⟨z, by rw [S.complexifyL2.generator_domain]; exact hz⟩ =
      WithLp.toLp 2 ⟨S.generator ⟨z.ofLp.re, by
          rw [S.generator_domain]
          exact ((S.mem_complexifyL2_domain_iff z).mp hz).1⟩,
        S.generator ⟨z.ofLp.im, by
          rw [S.generator_domain]
          exact ((S.mem_complexifyL2_domain_iff z).mp hz).2⟩⟩ := by
  have hparts := (S.mem_complexifyL2_domain_iff z).mp hz
  have htendsto := (S.tendsto_complexifyL2_genQuot_iff z _).mp
    (S.complexifyL2.generator_tendsto ⟨z, hz⟩)
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · exact tendsto_nhds_unique htendsto.1 (S.generator_tendsto ⟨z.ofLp.re, hparts.1⟩)
  · exact tendsto_nhds_unique htendsto.2 (S.generator_tendsto ⟨z.ofLp.im, hparts.2⟩)

/-- The real generator of `S.complexifyL2` equals the real scalar restriction of
`S.generator.complexifyL2`. -/
@[simp]
theorem complexifyL2_generator (S : StronglyContinuousSemigroup X) :
    S.complexifyL2.generator = S.generator.complexifyL2.restrictScalars ℝ := by
  refine LinearPMap.ext ?_ ?_
  · ext z
    rw [S.complexifyL2.generator_domain, S.mem_complexifyL2_domain_iff,
      LinearPMap.mem_restrictScalars_domain ℝ, LinearPMap.mem_complexifyL2_domain,
      S.generator_domain]
  · intro z hz hz'
    have hz_dom : z ∈ S.complexifyL2.domain := by
      rwa [← S.complexifyL2.generator_domain]
    have hval : S.complexifyL2.generator ⟨z, hz⟩ =
        WithLp.toLp 2 ⟨S.generator ⟨z.ofLp.re, by
            rw [S.generator_domain]
            exact ((S.mem_complexifyL2_domain_iff z).mp hz_dom).1⟩,
          S.generator ⟨z.ofLp.im, by
            rw [S.generator_domain]
            exact ((S.mem_complexifyL2_domain_iff z).mp hz_dom).2⟩⟩ :=
      S.complexifyL2_generator_apply hz_dom
    rw [hval, LinearPMap.restrictScalars_apply]
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · simp only [LinearPMap.complexifyL2_apply_re]
    · simp only [LinearPMap.complexifyL2_apply_im]

/-- The complex generator of `S.complexifyL2` equals the Hilbert `L²` complexification of
`S.generator`. -/
@[simp]
theorem complexGenerator_complexifyL2 (S : StronglyContinuousSemigroup X) :
    S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2 = S.generator.complexifyL2 :=
  S.complexifyL2.complexGenerator_eq_of_generator_eq_restrictScalars
    S.isComplexLinear_complexifyL2 S.complexifyL2_generator

/-- Membership in the graph of the complex generator of `S.complexifyL2` is coordinatewise
membership in the graph of `S.generator`. -/
theorem mem_complexifyL2_complexGenerator_graph_iff (S : StronglyContinuousSemigroup X)
    (z w : WithLp 2 (TauCeti.Complexification X)) :
    (z, w) ∈ (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).graph ↔
      (z.ofLp.re, w.ofLp.re) ∈ S.generator.graph ∧
        (z.ofLp.im, w.ofLp.im) ∈ S.generator.graph := by
  rw [S.complexGenerator_complexifyL2, LinearPMap.mem_graph_complexifyL2_iff]

end StronglyContinuousSemigroup

end ComplexifyL2

/-! ### Section 3: Imaginary-axis resolvent extension and Gearhart–Prüss lower-bound stability -/

section LowerBoundResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Imaginary-axis resolvent membership from an a priori lower bound**: for a complex-linear
contraction semigroup `S` on a complex Hilbert space `H`, a uniform lower bound
`c ‖x‖ ≤ ‖(i ω) x - A x‖` (`c > 0`) places the entire imaginary axis `i ℝ` in the resolvent set of
the complex generator `A`. -/
theorem ContractionSemigroup.mem_resolventSet_imag_of_lowerBound
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤
        ‖((ω : ℂ) * Complex.I) • (x : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS x‖)
    (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈
      LinearPMap.continuousResolventSet
        (S.toStronglyContinuousSemigroup.complexGenerator hS) := by
  set A := S.toStronglyContinuousSemigroup.complexGenerator hS
  set σ : ℝ := c / 4
  have hσ : 0 < σ := by positivity
  set z : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hz_re : 0 < z.re := by simp [z, hσ]
  have hz_mem : z ∈ A.continuousResolventSet :=
    S.toStronglyContinuousSemigroup.mem_continuousResolventSet_complexGenerator hS
      S.hasGrowthBound hz_re
  have hz_lower : ∀ x : A.domain, (3 * c / 4) * ‖(x : H)‖ ≤ ‖z • (x : H) - A x‖ := by
    intro x
    have hsplit : ((ω : ℂ) * Complex.I) • (x : H) - A x =
        (z • (x : H) - A x) - (σ : ℂ) • (x : H) := by
      dsimp only [z]
      rw [add_smul]
      abel
    have hsub : ‖((ω : ℂ) * Complex.I) • (x : H) - A x‖ - σ * ‖(x : H)‖ ≤
        ‖z • (x : H) - A x‖ := by
      have hle : ‖((ω : ℂ) * Complex.I) • (x : H) - A x‖ ≤
          ‖z • (x : H) - A x‖ + ‖(σ : ℂ) • (x : H)‖ := by
        rw [hsplit]
        exact norm_sub_le _ _
      have hnormσ : ‖(σ : ℂ) • (x : H)‖ = σ * ‖(x : H)‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
      linarith
    have hc_le := hbound ω x
    dsimp only [σ] at hsub
    linarith
  have hR_norm : ‖A.resolvent z‖ ≤ (3 * c / 4)⁻¹ :=
    (LinearPMap.isResolventAt_resolvent hz_mem).norm_le_inv (by positivity) hz_lower
  have hdist : ‖((ω : ℂ) * Complex.I) - z‖ = σ := by
    have hsub : ((ω : ℂ) * Complex.I) - z = -(σ : ℂ) := by
      dsimp only [z]
      ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have hlt : ‖((ω : ℂ) * Complex.I) - z‖ * ‖A.resolvent z‖ < 1 := by
    calc ‖((ω : ℂ) * Complex.I) - z‖ * ‖A.resolvent z‖
        ≤ σ * (3 * c / 4)⁻¹ := by
          rw [hdist]
          exact mul_le_mul_of_nonneg_left hR_norm hσ.le
      _ = 1 / 3 := by
          dsimp only [σ]
          field_simp [hc.ne']
      _ < 1 := by norm_num
  exact TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hz_mem hlt

/-- **Quantitative imaginary-axis resolvent bound from an a priori lower bound**: under the
hypotheses of `ContractionSemigroup.mem_resolventSet_imag_of_lowerBound`, the resolvent satisfies
`‖R(i ω, A)‖ ≤ 1 / c` for every `ω ∈ ℝ`. -/
theorem ContractionSemigroup.norm_resolvent_imag_le_of_lowerBound
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤
        ‖((ω : ℂ) * Complex.I) • (x : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS x‖)
    (ω : ℝ) :
    ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
        ((ω : ℂ) * Complex.I)‖ ≤ 1 / c := by
  have hmem := S.mem_resolventSet_imag_of_lowerBound hS hc hbound ω
  exact ((LinearPMap.isResolventAt_resolvent hmem).norm_le_inv hc (hbound ω)).trans_eq
    (inv_eq_one_div c)

/-- **Complex Hilbert-space exponential stability from an imaginary-axis lower bound**: a
complex-linear contraction semigroup on a complex Hilbert space is uniformly exponentially stable
whenever `c ‖x‖ ≤ ‖(i ω) x - A x‖` uniformly for `ω ∈ ℝ` and `x ∈ dom(A)`. -/
theorem ContractionSemigroup.isUniformlyExponentiallyStable_of_lowerBound_imag
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      c * ‖(x : H)‖ ≤
        ‖((ω : ℂ) * Complex.I) • (x : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS x‖) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  (S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS).mpr
    ⟨S.mem_resolventSet_imag_of_lowerBound hS hc hbound, 1 / c,
      S.norm_resolvent_imag_le_of_lowerBound hS hc hbound⟩

end LowerBoundResolvent

section RealLowerBoundStability

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Real Hilbert-space exponential stability from a complexified imaginary-axis lower bound**: a
contraction semigroup `S` on a real Hilbert space `X` is uniformly exponentially stable whenever its
`L²`-complexified generator `A_ℂ` obeys `c ‖z‖ ≤ ‖(i ω) z - A_ℂ z‖` uniformly for `ω ∈ ℝ` and
`z ∈ dom(A_ℂ)`. -/
theorem ContractionSemigroup.isUniformlyExponentiallyStable_of_complexifyL2_lowerBound_imag
    (S : ContractionSemigroup X) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ (ω : ℝ) (x : S.toStronglyContinuousSemigroup.generator.complexifyL2.domain),
      c * ‖(x : WithLp 2 (TauCeti.Complexification X))‖ ≤
        ‖((ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification X)) -
          S.toStronglyContinuousSemigroup.generator.complexifyL2 x‖) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  have hgen :
      S.complexifyL2.toStronglyContinuousSemigroup.complexGenerator
        S.isComplexLinear_complexifyL2 =
        S.toStronglyContinuousSemigroup.generator.complexifyL2 := by
    simp only [ContractionSemigroup.complexifyL2_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.complexGenerator_complexifyL2]
  have hbound' : ∀ (ω : ℝ)
      (x : (S.complexifyL2.toStronglyContinuousSemigroup.complexGenerator
        S.isComplexLinear_complexifyL2).domain),
      c * ‖(x : WithLp 2 (TauCeti.Complexification X))‖ ≤
        ‖((ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification X)) -
          S.complexifyL2.toStronglyContinuousSemigroup.complexGenerator
            S.isComplexLinear_complexifyL2 x‖ := by
    rw [hgen]
    exact hbound
  have hstab := S.complexifyL2.isUniformlyExponentiallyStable_of_lowerBound_imag
    S.isComplexLinear_complexifyL2 hc hbound'
  rw [ContractionSemigroup.complexifyL2_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.isUniformlyExponentiallyStable_complexifyL2_iff] at hstab
  exact hstab

end RealLowerBoundStability

/-! ### Section 4: Concrete non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma dampedIdContraction_generator_eq :
    ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
        (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
          zero_le_one)).toStronglyContinuousSemigroup.generator =
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ := by
  have hsc :
      ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
          (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
            zero_le_one)).toStronglyContinuousSemigroup =
        StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup]
    exact ofBounded_neg_one_id_eq_expShift.symm
  rw [hsc, StronglyContinuousSemigroup.ofBounded_generator]
  rfl

/-- Positive witness on `ℝ`: the damped contraction semigroup `t ↦ exp (-t) • id` satisfies the
`L²`-complexified imaginary-axis lower bound with `c = 1`. -/
theorem dampedIdContraction_complexifyL2_lowerBound (ω : ℝ)
    (x : (((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
        (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
          zero_le_one)).toStronglyContinuousSemigroup.generator).complexifyL2.domain) :
    (1 : ℝ) * ‖(x : WithLp 2 (TauCeti.Complexification ℝ))‖ ≤
      ‖((ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification ℝ)) -
        ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
          (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
            zero_le_one)).toStronglyContinuousSemigroup.generator.complexifyL2 x‖ := by
  have hgen :
      ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
        (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
          zero_le_one)).toStronglyContinuousSemigroup.generator.complexifyL2 x =
        -(x : WithLp 2 (TauCeti.Complexification ℝ)) := by
    have hx_re : (x : WithLp 2 (TauCeti.Complexification ℝ)).ofLp.re ∈
        ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
          (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
            zero_le_one)).toStronglyContinuousSemigroup.generator.domain :=
      ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).1
    have hx_im : (x : WithLp 2 (TauCeti.Complexification ℝ)).ofLp.im ∈
        ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
          (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
            zero_le_one)).toStronglyContinuousSemigroup.generator.domain :=
      ((LinearPMap.mem_complexifyL2_domain _ _).mp x.property).2
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re,
        LinearPMap.congr_fun dampedIdContraction_generator_eq hx_re Submodule.mem_top]
      simp
    · rw [LinearPMap.complexifyL2_apply_im,
        LinearPMap.congr_fun dampedIdContraction_generator_eq hx_im Submodule.mem_top]
      simp
  rw [hgen, sub_neg_eq_add]
  have hsmul : ((ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification ℝ)) +
      (x : WithLp 2 (TauCeti.Complexification ℝ)) =
      ((1 : ℂ) + (ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification ℝ)) := by
    rw [add_smul, one_smul, add_comm]
  rw [hsmul, norm_smul, one_mul]
  have hnorm_ge : 1 ≤ ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
    have hre : ((1 : ℂ) + (ω : ℂ) * Complex.I).re = 1 := by simp
    calc (1 : ℝ) = |((1 : ℂ) + (ω : ℂ) * Complex.I).re| := by simp [hre]
      _ ≤ ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  exact le_mul_of_one_le_left (norm_nonneg _) hnorm_ge

/-- Positive stability witness on `ℝ`: the damped contraction semigroup `t ↦ exp (-t) • id` is
uniformly exponentially stable via the `L²`-complexified imaginary-axis lower-bound criterion. -/
theorem dampedIdContraction_isUniformlyExponentiallyStable :
    ((StronglyContinuousSemigroup.id ℝ).expShiftContraction 1
        (StronglyContinuousSemigroup.id_hasGrowthBound.mono_omega
          zero_le_one)).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  ContractionSemigroup.isUniformlyExponentiallyStable_of_complexifyL2_lowerBound_imag
    _ one_pos dampedIdContraction_complexifyL2_lowerBound

/-- Negative kernel witness on `ℝ`: the nonzero real vector `1 + 0 i` belongs to the kernel of the
`L²`-complexified generator of `ContractionSemigroup.id ℝ`. -/
theorem toLp_ofReal_one_mem_ker_idContraction_complexifyL2 :
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (1 : ℝ)) ∈
      (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.generator.complexifyL2.ker ∧
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (1 : ℝ)) ≠ 0 := by
  let z₀ : WithLp 2 (TauCeti.Complexification ℝ) :=
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (1 : ℝ))
  have hgen0 : (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.generator = 0 := by
    rw [ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_generator_eq_zero]
  have hz₀_dom : z₀ ∈
      (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.generator.complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    simp
  refine ⟨(LinearPMap.mem_ker_iff).mpr ⟨⟨z₀, hz₀_dom⟩, rfl, ?_⟩, ?_⟩
  · have hre : z₀.ofLp.re ∈
        (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.generator.domain :=
      ((LinearPMap.mem_complexifyL2_domain _ _).mp hz₀_dom).1
    have him : z₀.ofLp.im ∈
        (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.generator.domain :=
      ((LinearPMap.mem_complexifyL2_domain _ _).mp hz₀_dom).2
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re,
        LinearPMap.congr_fun hgen0 hre Submodule.mem_top]
      rfl
    · rw [LinearPMap.complexifyL2_apply_im,
        LinearPMap.congr_fun hgen0 him Submodule.mem_top]
      rfl
  · intro h0
    have hre := congrArg (fun v : WithLp 2 (TauCeti.Complexification ℝ) ↦ v.ofLp.re) h0
    simp at hre

/-- Negative lower-bound witness on `ℝ`: no positive constant `c > 0` can satisfy the
`L²`-complexified imaginary-axis lower bound for `ContractionSemigroup.id ℝ`. -/
theorem not_idContraction_complexifyL2_lowerBound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (ω : ℝ)
        (x : (ContractionSemigroup.id
          ℝ).toStronglyContinuousSemigroup.generator.complexifyL2.domain),
        c * ‖(x : WithLp 2 (TauCeti.Complexification ℝ))‖ ≤
          ‖((ω : ℂ) * Complex.I) • (x : WithLp 2 (TauCeti.Complexification ℝ)) -
            (ContractionSemigroup.id
              ℝ).toStronglyContinuousSemigroup.generator.complexifyL2 x‖ := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨hker, hne⟩ := toLp_ofReal_one_mem_ker_idContraction_complexifyL2
  obtain ⟨x, hx_eq, hx0⟩ := LinearPMap.mem_ker_iff.mp hker
  have h0 := hbound 0 x
  rw [Complex.ofReal_zero, zero_mul, zero_smul, hx0, sub_self, norm_zero, ← hx_eq] at h0
  have hnorm : 0 < ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal (1 : ℝ))‖ :=
    norm_pos_iff.mpr hne
  nlinarith

/-- Negative sharpness witness on `ℝ`: `ContractionSemigroup.id ℝ` is not uniformly exponentially
stable. -/
theorem not_idContraction_isUniformlyExponentiallyStable :
    ¬ (ContractionSemigroup.id ℝ).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [ContractionSemigroup.id_toStronglyContinuousSemigroup]
  exact not_id_isUniformlyExponentiallyStable

end Witnesses

end TauCeti.Semigroups

end
