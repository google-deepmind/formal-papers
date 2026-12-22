module

public import TauCeti.Analysis.CStarAlgebra.Action.GaussianSmearing
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Gaussian.Concentration

/-!
# Limits of KMS States and Strongly Converging $C^*$-Dynamics

This module develops stability of KMS states under simultaneous strong convergence of
one-parameter $C^*$-dynamics, convergence of inverse temperatures, and weak-* convergence of
states, together with the construction of limit one-parameter $C^*$-actions from pointwise
convergence on a norm-dense subset.

## Main declarations

- `CStarAlgebra.tendsto_entireExtension_gaussianSmear_of_tendsto_action_of_tendsto`,
  `CStarAlgebra.tendsto_entireExtension_gaussianSmear_of_tendsto_action`,
  `CStarAlgebra.tendsto_gaussianSmear_of_tendsto_action`: norm convergence of Gaussian smearings
  and their complex-time extensions under strongly converging $C^*$-actions.
- `CStarAlgebra.isKMSState_of_tendsto_action_of_tendsto`,
  `CStarAlgebra.isKMSState_of_tendsto_action`,
  `CStarAlgebra.isKMSState_of_tendsto_action_of_unital`,
  `CStarAlgebra.isKMSState_of_tendsto_action_nat`: stability of KMS states under converging
  $C^*$-actions, inverse temperatures, and states.
- `CStarAlgebra.tendsto_cstarAction_of_dense`,
  `CStarAlgebra.continuous_limUnder_of_tendstoUniformlyOn`,
  `CStarAlgebra.cstarActionOfTendstoOnDense`, `CStarAlgebra.cstarActionOfTendstoOnDense_apply`,
  `CStarAlgebra.tendsto_cstarActionOfTendstoOnDense`,
  `CStarAlgebra.cstarActionOfUniformCauchyOnDense`,
  `CStarAlgebra.cstarActionOfUniformCauchyOnDense_apply`,
  `CStarAlgebra.tendsto_cstarActionOfUniformCauchyOnDense`: construction of a strong limit
  $C^*$-action from convergence on a dense subset.
- `CStarAlgebra.tendsto_inner_cstarAction_of_tendsto_hermitian`,
  `CStarAlgebra.tendsto_gibbsState_of_tendsto_hermitian`,
  `CStarAlgebra.isKMSState_gibbsState_fin2_limit_witness`: finite-dimensional matrix Gibbs
  state convergence and non-commuting $2 \times 2$ witness.

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
  second edition, Springer, 1997, Proposition 5.3.23.
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  second edition, Springer, 1987, Section 2.5.3.
* Arka Adhikari, Joscha Henheik, Marius Lemm, Tom Wessel, *Uniform-in-temperature locality
  estimates for weakly interacting quantum systems*, arXiv:2508.15907 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u v

open Complex Filter MeasureTheory Real Topology
open scoped ComplexOrder

namespace CStarAlgebra

/-! ### Convergence of Gaussian smearings -/

section GaussianSmearing

variable {A : Type u} [NonUnitalCStarAlgebra A] {ι : Type v} {l : Filter ι}
variable {α : ι → TauCeti.CStarAction (Multiplicative ℝ) A}
variable {α₀ : TauCeti.CStarAction (Multiplicative ℝ) A}

/-- Under strong convergence of one-parameter $C^*$-actions along a countably generated filter and
convergence of complex times `z i → z₀`, the complex-time extensions of Gaussian smearings converge
in norm. -/
theorem tendsto_entireExtension_gaussianSmear_of_tendsto_action_of_tendsto
    [l.IsCountablyGenerated]
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    {z : ι → ℂ} {z₀ : ℂ} (hz : Filter.Tendsto z l (𝓝 z₀)) (c : ℝ) (a : A) :
    Filter.Tendsto (fun i ↦ (α i).entireExtension ((α i).gaussianSmear c a) (z i)) l
      (𝓝 (α₀.entireExtension (α₀.gaussianSmear c a) z₀)) := by
  simp only [TauCeti.CStarAction.entireExtension_gaussianSmear]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [tendsto_const_nhds]
  set D : ℝ := ‖z₀‖ + 1
  have hD : ∀ᶠ i in l, ‖z i‖ ≤ D :=
    (hz.eventually (Metric.ball_mem_nhds z₀ one_pos)).mono fun _ hi ↦ (norm_lt_of_mem_ball hi).le
  let bound : ℝ → ℝ := fun t ↦
    (‖(c : ℂ) / √π‖ * rexp (c ^ 2 * D ^ 2) * ‖a‖) * rexp (-(c ^ 2 / 2) * t ^ 2)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · exact .of_forall fun i ↦ (Continuous.smul (by fun_prop)
      ((α i).continuous_apply continuous_ofAdd continuous_const)).aestronglyMeasurable
  · filter_upwards [hD] with i hi
    refine ae_of_all _ fun t ↦ ?_
    rw [norm_smul, norm_mul, StarAlgEquiv.norm_map]
    calc ‖(c : ℂ) / √π‖ * ‖cexp (-(c * (t - z i)) ^ 2)‖ * ‖a‖
        ≤ ‖(c : ℂ) / √π‖ * (rexp (c ^ 2 * D ^ 2) * rexp (-(c ^ 2 / 2) * t ^ 2)) * ‖a‖ := by
          gcongr
          exact Complex.norm_cexp_neg_mul_sub_sq_le c t hi
      _ = bound t := by simp only [bound]; ring
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < c ^ 2 / 2)).const_mul _
  · refine ae_of_all _ fun t ↦ ?_
    have hcont : Continuous fun w : ℂ ↦ (c : ℂ) / √π * cexp (-(c * ((t : ℂ) - w)) ^ 2) := by
      fun_prop
    exact ((hcont.tendsto z₀).comp hz).smul (hα t a)

/-- Under strong convergence of one-parameter $C^*$-actions along a countably generated filter, the
complex-time extensions of Gaussian smearings at any fixed `z : ℂ` converge in norm. -/
theorem tendsto_entireExtension_gaussianSmear_of_tendsto_action
    [l.IsCountablyGenerated]
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (c : ℝ) (a : A) (z : ℂ) :
    Filter.Tendsto (fun i ↦ (α i).entireExtension ((α i).gaussianSmear c a) z) l
      (𝓝 (α₀.entireExtension (α₀.gaussianSmear c a) z)) :=
  tendsto_entireExtension_gaussianSmear_of_tendsto_action_of_tendsto hα tendsto_const_nhds c a

/-- Under strong convergence of one-parameter $C^*$-actions along a countably generated filter,
Gaussian smearings converge in norm. -/
theorem tendsto_gaussianSmear_of_tendsto_action
    [l.IsCountablyGenerated]
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (c : ℝ) (a : A) :
    Filter.Tendsto (fun i ↦ (α i).gaussianSmear c a) l (𝓝 (α₀.gaussianSmear c a)) := by
  simpa only [fun i ↦ ((α i).isEntireAnalytic_gaussianSmear c a).entireExtension_apply_zero,
    (α₀.isEntireAnalytic_gaussianSmear c a).entireExtension_apply_zero] using
    tendsto_entireExtension_gaussianSmear_of_tendsto_action hα c a 0

end GaussianSmearing

/-! ### Stability of KMS states under strongly converging dynamics -/

section KMSLimit

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
variable {ι : Type v} {l : Filter ι}

/-- Joint continuity of evaluation for uniformly bounded pointwise-converging positive linear
functionals. -/
private lemma tendsto_eval_of_eventually_opNorm_le_one
    {ω : ι → A →P[ℂ] ℂ} {ω₀ : A →P[ℂ] ℂ}
    (hbound : ∀ᶠ i in l, ‖(ω i : A →L[ℂ] ℂ)‖ ≤ 1)
    (hω : ∀ a : A, Filter.Tendsto (fun i ↦ ω i a) l (𝓝 (ω₀ a)))
    {x : ι → A} {x₀ : A} (hx : Filter.Tendsto x l (𝓝 x₀)) :
    Filter.Tendsto (fun i ↦ ω i (x i)) l (𝓝 (ω₀ x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun i ↦ ‖x i - x₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hx
  have h2 : Filter.Tendsto (fun i ↦ ‖ω i x₀ - ω₀ x₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hω x₀)
  refine squeeze_zero' (.of_forall fun i ↦ norm_nonneg _) ?_ (by simpa using h1.add h2)
  filter_upwards [hbound] with i hi
  calc ‖ω i (x i) - ω₀ x₀‖
      = ‖ω i (x i - x₀) + (ω i x₀ - ω₀ x₀)‖ := by rw [map_sub]; ring_nf
    _ ≤ ‖ω i (x i - x₀)‖ + ‖ω i x₀ - ω₀ x₀‖ := norm_add_le _ _
    _ ≤ ‖(ω i : A →L[ℂ] ℂ)‖ * ‖x i - x₀‖ + ‖ω i x₀ - ω₀ x₀‖ := by
        gcongr; exact (ω i : A →L[ℂ] ℂ).le_opNorm _
    _ ≤ 1 * ‖x i - x₀‖ + ‖ω i x₀ - ω₀ x₀‖ := by gcongr
    _ = ‖x i - x₀‖ + ‖ω i x₀ - ω₀ x₀‖ := by rw [one_mul]

variable [StarOrderedRing A]
variable {α : ι → TauCeti.CStarAction (Multiplicative ℝ) A}
variable {α₀ : TauCeti.CStarAction (Multiplicative ℝ) A}

/-- **Stability of KMS states under converging dynamics and inverse temperatures.** If `α i → α₀`
strongly along a countably generated nontrivial filter `l`, `β i → β₀`, the positive functionals
`ω i` are eventually `β i`-KMS states for `α i`, and `ω i → ω₀` pointwise to a positive functional
of norm one, then `ω₀` is a `β₀`-KMS state for `α₀`. -/
theorem isKMSState_of_tendsto_action_of_tendsto
    [l.NeBot] [l.IsCountablyGenerated] {β : ι → ℝ} {β₀ : ℝ}
    {ω : ι → A →P[ℂ] ℂ} {ω₀ : A →P[ℂ] ℂ}
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (hβ : Filter.Tendsto β l (𝓝 β₀))
    (hω_kms : ∀ᶠ i in l, (α i).IsKMSState (β i) (ω i))
    (hω_lim : ∀ a : A, Filter.Tendsto (fun i ↦ ω i a) l (𝓝 (ω₀ a)))
    (hnorm : ‖(ω₀ : A →L[ℂ] ℂ)‖ = 1) :
    α₀.IsKMSState β₀ ω₀ := by
  let s : Set A := {x : A | ∃ (c : ℝ) (b : A), x = α₀.gaussianSmear c b}
  have hs : Dense s := fun a ↦
    mem_closure_of_tendsto (α₀.tendsto_gaussianSmear a) (.of_forall fun c ↦ ⟨c, a, rfl⟩)
  have hinv : IsInvariant (fun t a ↦ α₀ t a) s := by
    rintro t _ ⟨c, b, rfl⟩
    refine ⟨c, α₀ t b, ?_⟩
    simpa only [ofAdd_toAdd] using α₀.apply_gaussianSmear c (Multiplicative.toAdd t) b
  have hentire : ∀ b ∈ s, α₀.IsEntireAnalytic b := by
    rintro _ ⟨c, b, rfl⟩
    exact α₀.isEntireAnalytic_gaussianSmear c b
  have hbound : ∀ᶠ i in l, ‖(ω i : A →L[ℂ] ℂ)‖ ≤ 1 :=
    hω_kms.mono fun i hi ↦ hi.norm_eq_one.le
  have hβI : Filter.Tendsto (fun i ↦ (β i : ℂ) * I) l (𝓝 ((β₀ : ℂ) * I)) :=
    (Complex.continuous_ofReal.tendsto β₀ |>.comp hβ).mul tendsto_const_nhds
  refine (TauCeti.CStarAction.isKMSState_iff_of_dense hs hinv hentire).mpr ⟨hnorm, ?_⟩
  rintro a _ _ ⟨c, b, rfl⟩
  have hL : Filter.Tendsto
      (fun i ↦ ω i (a * (α i).entireExtension ((α i).gaussianSmear c b) ((β i : ℂ) * I))) l
      (𝓝 (ω₀ (a * α₀.entireExtension (α₀.gaussianSmear c b) ((β₀ : ℂ) * I)))) :=
    tendsto_eval_of_eventually_opNorm_le_one hbound hω_lim
      (tendsto_const_nhds.mul
        (tendsto_entireExtension_gaussianSmear_of_tendsto_action_of_tendsto hα hβI c b))
  have hR : Filter.Tendsto (fun i ↦ ω i ((α i).gaussianSmear c b * a)) l
      (𝓝 (ω₀ (α₀.gaussianSmear c b * a))) :=
    tendsto_eval_of_eventually_opNorm_le_one hbound hω_lim
      ((tendsto_gaussianSmear_of_tendsto_action hα c b).mul tendsto_const_nhds)
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  filter_upwards [hω_kms] with i hi
  exact hi.apply_mul_entireExtension_mul_I a ((α i).isEntireAnalytic_gaussianSmear c b)

/-- **Stability of KMS states under converging dynamics at fixed inverse temperature.** If
`α i → α₀` strongly along a countably generated nontrivial filter `l`, `ω i` is eventually a
`β`-KMS state for `α i`, and `ω i → ω₀` pointwise to a positive functional of norm one, then `ω₀`
is a `β`-KMS state for `α₀`. -/
theorem isKMSState_of_tendsto_action
    [l.NeBot] [l.IsCountablyGenerated] {β : ℝ} {ω : ι → A →P[ℂ] ℂ} {ω₀ : A →P[ℂ] ℂ}
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (hω_kms : ∀ᶠ i in l, (α i).IsKMSState β (ω i))
    (hω_lim : ∀ a : A, Filter.Tendsto (fun i ↦ ω i a) l (𝓝 (ω₀ a)))
    (hnorm : ‖(ω₀ : A →L[ℂ] ℂ)‖ = 1) :
    α₀.IsKMSState β ω₀ :=
  isKMSState_of_tendsto_action_of_tendsto hα tendsto_const_nhds hω_kms hω_lim hnorm

/-- Sequential specialization of `isKMSState_of_tendsto_action` for sequences indexed by `ℕ`. -/
theorem isKMSState_of_tendsto_action_nat
    {α : ℕ → TauCeti.CStarAction (Multiplicative ℝ) A}
    {α₀ : TauCeti.CStarAction (Multiplicative ℝ) A}
    {β : ℝ} {ω : ℕ → A →P[ℂ] ℂ} {ω₀ : A →P[ℂ] ℂ}
    (hα : ∀ (t : ℝ) (a : A),
      Filter.Tendsto (fun n ↦ α n (Multiplicative.ofAdd t) a) atTop
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (hω_kms : ∀ᶠ n in atTop, (α n).IsKMSState β (ω n))
    (hω_lim : ∀ a : A, Filter.Tendsto (fun n ↦ ω n a) atTop (𝓝 (ω₀ a)))
    (hnorm : ‖(ω₀ : A →L[ℂ] ℂ)‖ = 1) :
    α₀.IsKMSState β ω₀ :=
  isKMSState_of_tendsto_action hα hω_kms hω_lim hnorm

end KMSLimit

section KMSLimitUnital

variable {B : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable {ι : Type v} {l : Filter ι}

/-- On a unital $C^*$-algebra, the norm-one condition on the weak-* limit functional `ω₀` is
automatic from `ω i 1 = 1` and pointwise convergence at `1`. -/
theorem isKMSState_of_tendsto_action_of_unital
    [l.NeBot] [l.IsCountablyGenerated]
    {α : ι → TauCeti.CStarAction (Multiplicative ℝ) B}
    {α₀ : TauCeti.CStarAction (Multiplicative ℝ) B}
    {β : ι → ℝ} {β₀ : ℝ} {ω : ι → B →P[ℂ] ℂ} {ω₀ : B →P[ℂ] ℂ}
    (hα : ∀ (t : ℝ) (a : B),
      Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
        (𝓝 (α₀ (Multiplicative.ofAdd t) a)))
    (hβ : Filter.Tendsto β l (𝓝 β₀))
    (hω_kms : ∀ᶠ i in l, (α i).IsKMSState (β i) (ω i))
    (hω_lim : ∀ a : B, Filter.Tendsto (fun i ↦ ω i a) l (𝓝 (ω₀ a))) :
    α₀.IsKMSState β₀ ω₀ := by
  refine isKMSState_of_tendsto_action_of_tendsto hα hβ hω_kms hω_lim ?_
  have h1 : ω₀ 1 = 1 := tendsto_nhds_unique (hω_lim 1)
    (tendsto_const_nhds.congr' <| hω_kms.mono fun i hi ↦ by
      beta_reduce
      rw [← PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, hi.norm_eq_one, ofReal_one])
  exact_mod_cast (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ω₀).trans h1

end KMSLimitUnital

/-! ### Constructing a limit $C^*$-action from convergence on a dense subset -/

section ActionLimit

variable {A : Type u} [NonUnitalCStarAlgebra A] {ι : Type v} {l : Filter ι}
variable {α : ι → TauCeti.CStarAction (Multiplicative ℝ) A}

/-- A family of isometric automorphisms that is Cauchy on a dense set is Cauchy everywhere and
converges to `limUnder`. -/
private lemma tendsto_limUnder_of_cauchy_on_dense
    [l.NeBot] {s : Set A} (hs : Dense s)
    (hcauchy : ∀ (t : ℝ), ∀ a ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd t) a) l))
    (t : Multiplicative ℝ) (a : A) :
    Filter.Tendsto (fun i ↦ α i t a) l (𝓝 (limUnder l (fun i ↦ α i t a))) := by
  have hC : Cauchy (Filter.map (fun i ↦ α i t a) l) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨b, hab, hb⟩ := Metric.dense_iff.mp hs a (ε / 3) (by positivity)
    have hba : dist b a < ε / 3 := Metric.mem_ball.mp hab
    have hab' : dist a b < ε / 3 := by rwa [dist_comm]
    have hCb : Cauchy (Filter.map (fun i ↦ α i t b) l) := by
      simpa only [ofAdd_toAdd] using hcauchy (Multiplicative.toAdd t) b hb
    obtain ⟨U, hU, hUdiam⟩ := (Metric.cauchy_iff.mp hCb).2 (ε / 3) (by positivity)
    refine ⟨(fun i ↦ α i t a) '' ((fun i ↦ α i t b) ⁻¹' U), Filter.image_mem_map hU, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    calc dist (α i t a) (α j t a)
        ≤ dist (α i t a) (α i t b) + dist (α i t b) (α j t b) + dist (α j t b) (α j t a) :=
          dist_triangle4 _ _ _ _
      _ = dist a b + dist (α i t b) (α j t b) + dist b a := by
          rw [(StarAlgEquiv.isometry (α i t)).dist_eq, (StarAlgEquiv.isometry (α j t)).dist_eq]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have hij : dist (α i t b) (α j t b) < ε / 3 := hUdiam _ hi _ hj
          linarith
      _ = ε := by ring
  obtain ⟨y, hy⟩ := CompleteSpace.complete hC
  exact tendsto_nhds_limUnder ⟨y, hy⟩

/-- Pointwise limit automorphisms assembled into a group homomorphism
`Multiplicative ℝ →* (A ≃⋆ₐ[ℂ] A)`. -/
private noncomputable def limitMonoidHomOfCauchyOnDense
    [l.NeBot] {s : Set A} (hs : Dense s)
    (hcauchy : ∀ (t : ℝ), ∀ a ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd t) a) l)) :
    Multiplicative ℝ →* (A ≃⋆ₐ[ℂ] A) := by
  let g : Multiplicative ℝ → A → A := fun t a ↦ limUnder l (fun i ↦ α i t a)
  have hg (t : Multiplicative ℝ) (a : A) : Filter.Tendsto (fun i ↦ α i t a) l (𝓝 (g t a)) :=
    tendsto_limUnder_of_cauchy_on_dense hs hcauchy t a
  have hmul_act (t₁ t₂ : Multiplicative ℝ) (a : A) : g (t₁ * t₂) a = g t₁ (g t₂ a) := by
    have hcomp : Filter.Tendsto (fun i ↦ α i (t₁ * t₂) a) l (𝓝 (g t₁ (g t₂ a))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hd1 : Filter.Tendsto (fun i ↦ dist (α i t₂ a) (g t₂ a)) l (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hg t₂ a)
      have hd2 : Filter.Tendsto (fun i ↦ dist (α i t₁ (g t₂ a)) (g t₁ (g t₂ a))) l (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hg t₁ (g t₂ a))
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) (by simpa using hd1.add hd2)
      calc dist (α i (t₁ * t₂) a) (g t₁ (g t₂ a))
          = dist (α i t₁ (α i t₂ a)) (g t₁ (g t₂ a)) := by rw [(α i).mul_apply]
        _ ≤ dist (α i t₁ (α i t₂ a)) (α i t₁ (g t₂ a)) +
              dist (α i t₁ (g t₂ a)) (g t₁ (g t₂ a)) := dist_triangle _ _ _
        _ = dist (α i t₂ a) (g t₂ a) + dist (α i t₁ (g t₂ a)) (g t₁ (g t₂ a)) := by
            rw [(StarAlgEquiv.isometry (α i t₁)).dist_eq]
    exact tendsto_nhds_unique (hg (t₁ * t₂) a) hcomp
  have hone_act (a : A) : g 1 a = a :=
    tendsto_nhds_unique (hg 1 a) (tendsto_const_nhds.congr fun i ↦ ((α i).one_apply a).symm)
  exact
    { toFun t :=
        { toFun := g t
          invFun := g t⁻¹
          left_inv a := by rw [← hmul_act, inv_mul_cancel, hone_act]
          right_inv a := by rw [← hmul_act, mul_inv_cancel, hone_act]
          map_mul' a b := tendsto_nhds_unique (hg t (a * b))
            (((hg t a).mul (hg t b)).congr fun i ↦ (map_mul (α i t) a b).symm)
          map_add' a b := tendsto_nhds_unique (hg t (a + b))
            (((hg t a).add (hg t b)).congr fun i ↦ (map_add (α i t) a b).symm)
          map_smul' c a := tendsto_nhds_unique (hg t (c • a))
            (((hg t a).const_smul c).congr fun i ↦ (map_smul (α i t) c a).symm)
          map_star' a := tendsto_nhds_unique (hg t (star a))
            (((hg t a).star).congr fun i ↦ (map_star (α i t) a).symm) }
      map_one' := StarAlgEquiv.ext hone_act
      map_mul' t₁ t₂ := StarAlgEquiv.ext (hmul_act t₁ t₂) }

/-- If a family of one-parameter $C^*$-actions is pointwise Cauchy along a nontrivial filter on a
dense subset `s`, then it converges strongly on all of `A` to a group homomorphism
`Multiplicative ℝ →* (A ≃⋆ₐ[ℂ] A)`. -/
theorem tendsto_cstarAction_of_dense
    [l.NeBot] {s : Set A} (hs : Dense s)
    (hcauchy : ∀ (t : ℝ), ∀ a ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd t) a) l)) :
    ∃ φ : Multiplicative ℝ →* (A ≃⋆ₐ[ℂ] A),
      ∀ (t : ℝ) (a : A),
        Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
          (𝓝 (φ (Multiplicative.ofAdd t) a)) :=
  ⟨limitMonoidHomOfCauchyOnDense hs hcauchy,
    fun t a ↦ tendsto_limUnder_of_cauchy_on_dense hs hcauchy (Multiplicative.ofAdd t) a⟩

/-- Uniform convergence of $C^*$-action orbits on every compact interval `[-T, T]` implies
continuity of the pointwise limit orbit `t ↦ limUnder l (fun i ↦ α i (.ofAdd t) a)`. -/
theorem continuous_limUnder_of_tendstoUniformlyOn
    [l.NeBot] {a : A} {g : ℝ → A}
    (hg : ∀ T : ℝ, TendstoUniformlyOn
      (fun i (t : ℝ) ↦ α i (Multiplicative.ofAdd t) a) g l (Set.Icc (-T) T)) :
    Continuous fun t : ℝ ↦ limUnder l (fun i ↦ α i (Multiplicative.ofAdd t) a) := by
  have heq : (fun t : ℝ ↦ limUnder l (fun i ↦ α i (Multiplicative.ofAdd t) a)) = g := by
    ext t
    exact ((hg |t|).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩).limUnder_eq
  rw [heq, continuous_iff_continuousAt]
  intro t₀
  set T : ℝ := |t₀| + 1
  have hcontOn : ContinuousOn g (Set.Icc (-T) T) :=
    (hg T).continuousOn (.of_forall fun i ↦
      ((α i).continuous_apply continuous_ofAdd continuous_const).continuousOn)
  have ht₀ : t₀ ∈ Set.Ioo (-T) T := ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
  exact hcontOn.continuousAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) Set.Ioo_subset_Icc_self)

section TendstoOnDense

variable [l.NeBot] {s : Set A} (hs : Dense s)
  (hlim : ∀ (t : ℝ), ∀ a ∈ s,
    ∃ y : A, Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l (𝓝 y))
  (hcont : ∀ a ∈ s,
    Continuous fun t : ℝ ↦ limUnder l (fun i ↦ α i (Multiplicative.ofAdd t) a))

/-- Construct the strong limit $C^*$-action from pointwise convergence on a dense subset `s`
together with continuity of the limit orbits on `s`. -/
noncomputable def cstarActionOfTendstoOnDense : TauCeti.CStarAction (Multiplicative ℝ) A := by
  have hcauchy : ∀ (t : ℝ), ∀ a ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd t) a) l) := fun t a ha ↦ by
    obtain ⟨y, hy⟩ := hlim t a ha
    exact hy.cauchy_map
  let φ := limitMonoidHomOfCauchyOnDense hs hcauchy
  refine ⟨φ, fun a ↦ continuous_iff_continuousAt.mpr fun t₀ ↦ ?_⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hab, hb⟩ := Metric.dense_iff.mp hs a (ε / 3) (by positivity)
  have hba : dist b a < ε / 3 := Metric.mem_ball.mp hab
  have hab' : dist a b < ε / 3 := by rwa [dist_comm]
  have hcont_b : Continuous fun t : Multiplicative ℝ ↦ φ t b := by
    have hfun : (fun t : Multiplicative ℝ ↦ φ t b) =
        (fun r : ℝ ↦ limUnder l (fun i ↦ α i (Multiplicative.ofAdd r) b)) ∘
          Multiplicative.toAdd := by
      ext t
      change limUnder l (fun i ↦ α i t b) =
        limUnder l (fun i ↦ α i (Multiplicative.ofAdd (Multiplicative.toAdd t)) b)
      simp
    rw [hfun]
    exact (hcont b hb).comp continuous_toAdd
  filter_upwards [Metric.tendsto_nhds.mp (hcont_b.tendsto t₀) (ε / 3) (by positivity)] with t ht
  calc dist (φ t a) (φ t₀ a)
      ≤ dist (φ t a) (φ t b) + dist (φ t b) (φ t₀ b) + dist (φ t₀ b) (φ t₀ a) :=
        dist_triangle4 _ _ _ _
    _ = dist a b + dist (φ t b) (φ t₀ b) + dist b a := by
        rw [(StarAlgEquiv.isometry (φ t)).dist_eq, (StarAlgEquiv.isometry (φ t₀)).dist_eq]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pointwise evaluation formula for `cstarActionOfTendstoOnDense`. -/
@[simp]
theorem cstarActionOfTendstoOnDense_apply (t : Multiplicative ℝ) (a : A) :
    cstarActionOfTendstoOnDense hs hlim hcont t a = limUnder l (fun i ↦ α i t a) := by
  rfl

/-- Every orbit of `α i` converges strongly to the corresponding orbit of
`cstarActionOfTendstoOnDense`. -/
theorem tendsto_cstarActionOfTendstoOnDense (t : ℝ) (a : A) :
    Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
      (𝓝 (cstarActionOfTendstoOnDense hs hlim hcont (Multiplicative.ofAdd t) a)) := by
  have hcauchy : ∀ (r : ℝ), ∀ b ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd r) b) l) := fun r b hb ↦ by
    obtain ⟨y, hy⟩ := hlim r b hb
    exact hy.cauchy_map
  rw [cstarActionOfTendstoOnDense_apply]
  exact tendsto_limUnder_of_cauchy_on_dense hs hcauchy (Multiplicative.ofAdd t) a

end TendstoOnDense

section UniformCauchyOnDense

variable [l.NeBot] {s : Set A} (hs : Dense s)
  (huc : ∀ a ∈ s, ∀ T : ℝ, UniformCauchySeqOn
    (fun i (t : ℝ) ↦ α i (Multiplicative.ofAdd t) a) l (Set.Icc (-T) T))

/-- Construct the strong limit $C^*$-action directly when the orbits of `α i` are uniformly Cauchy
on every compact interval `[-T, T]` for every element of a dense subset `s`. -/
noncomputable def cstarActionOfUniformCauchyOnDense : TauCeti.CStarAction (Multiplicative ℝ) A :=
  have hlim : ∀ (t : ℝ), ∀ a ∈ s,
      ∃ y : A, Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l (𝓝 y) := fun t a ha ↦
    CompleteSpace.complete
      ((huc a ha |t|).cauchy_map (⟨neg_abs_le t, le_abs_self t⟩ : t ∈ Set.Icc (-|t|) |t|))
  have hcont : ∀ a ∈ s,
      Continuous fun t : ℝ ↦ limUnder l (fun i ↦ α i (Multiplicative.ofAdd t) a) := fun a ha ↦
    continuous_limUnder_of_tendstoUniformlyOn fun T ↦
      (huc a ha T).tendstoUniformlyOn_of_tendsto fun t _ ↦ tendsto_nhds_limUnder (hlim t a ha)
  cstarActionOfTendstoOnDense hs hlim hcont

/-- Pointwise evaluation formula for `cstarActionOfUniformCauchyOnDense`. -/
@[simp]
theorem cstarActionOfUniformCauchyOnDense_apply (t : Multiplicative ℝ) (a : A) :
    cstarActionOfUniformCauchyOnDense hs huc t a = limUnder l (fun i ↦ α i t a) := by
  rfl

/-- Every orbit of `α i` converges strongly to the corresponding orbit of
`cstarActionOfUniformCauchyOnDense`. -/
theorem tendsto_cstarActionOfUniformCauchyOnDense (t : ℝ) (a : A) :
    Filter.Tendsto (fun i ↦ α i (Multiplicative.ofAdd t) a) l
      (𝓝 (cstarActionOfUniformCauchyOnDense hs huc (Multiplicative.ofAdd t) a)) := by
  have hcauchy : ∀ (r : ℝ), ∀ b ∈ s,
      Cauchy (Filter.map (fun i ↦ α i (Multiplicative.ofAdd r) b) l) := fun r b hb ↦
    (huc b hb |r|).cauchy_map ⟨neg_abs_le r, le_abs_self r⟩
  rw [cstarActionOfUniformCauchyOnDense_apply]
  exact tendsto_limUnder_of_cauchy_on_dense hs hcauchy (Multiplicative.ofAdd t) a

end UniformCauchyOnDense

end ActionLimit

/-! ### Finite-dimensional matrix Gibbs witnesses -/

section MatrixWitness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {m : Type u} [Fintype m] [DecidableEq m] {ι : Type v} {l : Filter ι}

/-- Norm convergence of Hermitian matrices implies strong convergence of their inner one-parameter
$C^*$-actions. -/
theorem tendsto_inner_cstarAction_of_tendsto_hermitian
    {H : ι → Matrix m m ℂ} (hH : ∀ i, (H i).IsHermitian)
    {H₀ : Matrix m m ℂ} (hH₀ : H₀.IsHermitian)
    (hlim : Filter.Tendsto H l (𝓝 H₀)) (t : ℝ) (a : Matrix m m ℂ) :
    Filter.Tendsto
      (fun i ↦ selfAdjoint.cstarAction ⟨H i, hH i⟩ (Multiplicative.ofAdd t) a) l
      (𝓝 (selfAdjoint.cstarAction ⟨H₀, hH₀⟩ (Multiplicative.ofAdd t) a)) := by
  simp only [selfAdjoint.cstarAction_apply, toAdd_ofAdd]
  have hexp (c : ℂ) := (NormedSpace.exp_analytic (𝕂 := ℂ) (c • H₀)).continuousAt.tendsto.comp
    (hlim.const_smul c)
  exact ((hexp (I * t)).mul tendsto_const_nhds).mul (hexp (-(I * t)))

variable [Nonempty m]

/-- Norm convergence of Hermitian matrices `H i → H₀` and inverse temperatures `β i → β₀` implies
pointwise convergence of the corresponding Gibbs states. -/
theorem tendsto_gibbsState_of_tendsto_hermitian
    {H : ι → Matrix m m ℂ} (hH : ∀ i, (H i).IsHermitian)
    {H₀ : Matrix m m ℂ} (hH₀ : H₀.IsHermitian) {β : ι → ℝ} {β₀ : ℝ}
    (hHlim : Filter.Tendsto H l (𝓝 H₀)) (hβlim : Filter.Tendsto β l (𝓝 β₀))
    (a : Matrix m m ℂ) :
    Filter.Tendsto (fun i ↦ Matrix.gibbsState (H i) (hH i) (β i) a) l
      (𝓝 (Matrix.gibbsState H₀ hH₀ β₀ a)) := by
  simp only [fun i ↦ (hH i).gibbsState_apply, hH₀.gibbsState_apply]
  have hexp := (NormedSpace.exp_analytic (𝕂 := ℂ) (-(β₀ • H₀))).continuousAt.tendsto.comp
    ((hβlim.smul hHlim).neg)
  have htr : Continuous (Matrix.trace : Matrix m m ℂ → ℂ) :=
    (Matrix.traceLinearMap m ℂ ℂ).continuous_of_finiteDimensional
  have hH₀β : (-(β₀ • H₀)).IsHermitian := (hH₀.smul (IsSelfAdjoint.all β₀)).neg
  exact ((htr.tendsto _).comp (hexp.mul tendsto_const_nhds)).div ((htr.tendsto _).comp hexp)
    hH₀β.trace_exp_pos.ne'

/-- Concrete non-commuting $2 \times 2$ witness instantiating `isKMSState_of_tendsto_action_nat`
for the Pauli-$Z$ Hamiltonian perturbed by `((n + 1)⁻¹)` times Pauli-$X$: the sequence of inner
dynamics converges strongly to the Pauli-$Z$ dynamics, the perturbed Hamiltonians do not commute
with the limit Hamiltonian, and the limit of the perturbed Gibbs states is a `β`-KMS state of the
limit dynamics. -/
theorem isKMSState_gibbsState_fin2_limit_witness (β : ℝ) :
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 0 else (1 : ℂ)
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦ H₀ + ((n : ℝ) + 1)⁻¹ • X
    ∃ (hH₀ : H₀.IsHermitian) (hH : ∀ n, (H n).IsHermitian),
      (∀ n, H n * H₀ ≠ H₀ * H n) ∧
      (∀ (t : ℝ) (a : Matrix (Fin 2) (Fin 2) ℂ),
        Filter.Tendsto
          (fun n ↦ selfAdjoint.cstarAction ⟨H n, hH n⟩ (Multiplicative.ofAdd t) a) atTop
          (𝓝 (selfAdjoint.cstarAction ⟨H₀, hH₀⟩ (Multiplicative.ofAdd t) a))) ∧
      (selfAdjoint.cstarAction ⟨H₀, hH₀⟩).IsKMSState β (Matrix.gibbsState H₀ hH₀ β) := by
  dsimp only
  set H₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0
  set X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else (1 : ℂ)
  set H : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦ H₀ + ((n : ℝ) + 1)⁻¹ • X
  have hH₀ : H₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, Matrix.conjTranspose_apply]
  have hX : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply]
  have hH : ∀ n, (H n).IsHermitian := fun n ↦
    hH₀.add (hX.smul (IsSelfAdjoint.all ((n : ℝ) + 1)⁻¹))
  have hHlim : Filter.Tendsto H atTop (𝓝 H₀) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [H] using tendsto_const_nhds.add (hinv.smul (tendsto_const_nhds (x := X)))
  have hα := tendsto_inner_cstarAction_of_tendsto_hermitian hH hH₀ hHlim
  have hω := tendsto_gibbsState_of_tendsto_hermitian hH hH₀ hHlim
    (β := fun _ ↦ β) tendsto_const_nhds
  have hnoncomm : ∀ n, H n * H₀ ≠ H₀ * H n := fun n heq ↦ by
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [H, H₀, X, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Fin.sum_univ_two] at h01
    norm_num at h01
    have hne : (((n : ℝ) + 1)⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)
    exact hne (by linear_combination h01 / (-2))
  refine ⟨hH₀, hH, hnoncomm, hα, ?_⟩
  have hH₀β : (-(β • H₀)).IsHermitian := (hH₀.smul (IsSelfAdjoint.all β)).neg
  exact isKMSState_of_tendsto_action_nat hα (.of_forall fun n ↦ (hH n).isKMSState_gibbsState β) hω
    (by
      have h1 : Matrix.gibbsState H₀ hH₀ β 1 = 1 := by
        rw [hH₀.gibbsState_apply, Matrix.mul_one, div_self hH₀β.trace_exp_pos.ne']
      exact_mod_cast (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one _).trans h1)

end MatrixWitness

end CStarAlgebra
