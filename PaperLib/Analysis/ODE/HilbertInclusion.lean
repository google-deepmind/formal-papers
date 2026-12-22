module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Aubin–Cellina Existence Theorem for Differential Inclusions in Hilbert Spaces

Local Peano-type existence theory for nonautonomous and autonomous set-valued differential
inclusions $\dot{x}(t) \in F(t, x(t))$ on arbitrary real Hilbert spaces `X`, following
Aubin and Cellina, *Differential Inclusions: Set-Valued Maps and Viability Theory* (1984,
Chapter 2, Section 2, Theorem 3, p. 98):

1. **Locally compact minimal-norm selections** (`ODE.IsLocallyCompactMinNormSelectionOn`): on an
   open domain `Ω ⊆ ℝ × X` of a real Hilbert space `X`, the minimal-norm selection
   $q \mapsto \mathrm{proj}_{F(q)}(0)$ (realized via `Optimization.metricProj (F q) 0`) is locally
   relatively compact on `Ω` when every $p \in \Omega$ admits a neighborhood $U$ such that
   $\overline{\{\mathrm{proj}_{F(q)}(0): q \in U \cap \Omega\}}$ is compact in `X`. On
   finite-dimensional spaces (`[FiniteDimensional ℝ X]`), properness makes this condition
   automatic from local boundedness of minimal-norm selections, from
   `Dynamics.IsLocallyBoundedSetValuedOn F Ω`, or from upper semicontinuity with bounded values.
2. **Aubin–Cellina Hilbert-space existence theorem** (`ODE.exists_local_sol_hilbert_inclusion`):
   for an open domain `Ω ⊆ ℝ × X` containing `(0, x₀)` and an upper semicontinuous set-valued map
   `F: ℝ × X → Set X` on `Ω` with nonempty, closed, convex values satisfying
   `ODE.IsLocallyCompactMinNormSelectionOn F Ω` (with no finite-dimensionality assumption on `X`),
   there exist a horizon `T > 0`, a trajectory `x: ℝ → X`, and a Bochner velocity `v: ℝ → X`
   such that `x 0 = x₀`, `IntervalIntegrable v volume 0 T`, `(t, x t) ∈ Ω` and
   $x(t) = x_0 + \int_0^t v(s)\,ds$ for all $t \in [0, T]$, and `HasDerivAt x (v t) t` with
   `v t ∈ F (t, x t)` almost everywhere on `[0, T]`.
3. **Finite-dimensional and autonomous corollaries**
   (`ODE.exists_local_sol_hilbert_inclusion_of_finiteDimensional`,
   `ODE.exists_local_sol_autonomous_hilbert_inclusion`): specialization to finite-dimensional
   Hilbert spaces with pointwise bounded values and to autonomous inclusions
   $\dot{x}(t) \in G(x(t))$ on arbitrary real Hilbert spaces.
4. **Riesz characterization, Hilbert segment witness, and sharpness counterexamples**
   (`ODE.isLocallyCompactMinNormSelectionOn_singleton_snd_iff`,
   `ODE.exists_local_sol_hilbert_segment_inclusion`,
   `ODE.not_exists_local_sol_signorini_discontinuous`,
   `ODE.not_exists_local_sol_bivalued_nonconvex`): Riesz-lemma equivalence showing that for the
   identity singleton field $F(t, x) = \{x\}$ local compactness of minimal-norm selections holds
   if and only if `FiniteDimensional ℝ X`; an unconditional compact-segment existence witness in
   arbitrary Hilbert spaces; and scalar counterexamples proving that neither upper semicontinuity
   nor convexity of values can be omitted.

## Main declarations

- `ODE.IsLocallyCompactMinNormSelectionOn`, `ODE.isLocallyCompactMinNormSelectionOn_def`,
  `ODE.isLocallyCompactMinNormSelectionOn_iff`, `ODE.IsLocallyCompactMinNormSelectionOn.mono`:
  local relative compactness of minimal-norm selections on `Ω ⊆ ℝ × X`.
- `ODE.isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm`,
  `ODE.isLocallyCompactMinNormSelectionOn_of_isLocallyBoundedSetValuedOn`,
  `ODE.isLocallyCompactMinNormSelectionOn_of_usc_isBounded`: automatic finite-dimensional
  sufficiency criteria.
- `ODE.exists_local_sol_hilbert_inclusion`: Aubin–Cellina local existence theorem on arbitrary
  real Hilbert spaces under standard Lean axioms.
- `ODE.exists_local_sol_hilbert_inclusion_of_finiteDimensional`,
  `ODE.exists_local_sol_autonomous_hilbert_inclusion`: finite-dimensional and autonomous
  corollaries.
- `ODE.isLocallyCompactMinNormSelectionOn_singleton_snd_iff`,
  `ODE.exists_local_sol_hilbert_segment_inclusion`,
  `ODE.not_exists_local_sol_signorini_discontinuous`,
  `ODE.not_exists_local_sol_bivalued_nonconvex`: Riesz characterization, general Hilbert witness,
  and sharpness counterexamples for upper semicontinuity and convexity.

## Source correspondence

- Literature reference: J.-P. Aubin and A. Cellina, *Differential Inclusions: Set-Valued Maps and
  Viability Theory*, Grundlehren der mathematischen Wissenschaften, vol. 264, Springer-Verlag,
  1984 (reprinted 2012), Chapter 2, Section 2, Theorem 3, p. 98.
- `ODE.IsLocallyCompactMinNormSelectionOn`,
  `ODE.isLocallyCompactMinNormSelectionOn_def`, `ODE.isLocallyCompactMinNormSelectionOn_iff`,
  `ODE.IsLocallyCompactMinNormSelectionOn.mono`,
  `ODE.isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm`,
  `ODE.isLocallyCompactMinNormSelectionOn_of_isLocallyBoundedSetValuedOn`,
  `ODE.isLocallyCompactMinNormSelectionOn_of_usc_isBounded`.
- `ODE.exists_local_sol_hilbert_inclusion`,
  `ODE.exists_local_sol_hilbert_inclusion_of_finiteDimensional`.
- `ODE.exists_local_sol_autonomous_hilbert_inclusion`.
-
  `ODE.isLocallyCompactMinNormSelectionOn_singleton_snd_iff`,
  `ODE.exists_local_sol_hilbert_segment_inclusion`,
  `ODE.not_exists_local_sol_signorini_discontinuous`,
  `ODE.not_exists_local_sol_bivalued_nonconvex`.

## References

* Konstantin Sonntag, Sebastian Peitz, *Fast Multiobjective Gradient Methods with Nesterov
  Acceleration via Inertial Gradient-like Systems*, arXiv:2207.12707 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace ODE

/-! ## 1. Locally Compact Minimal-Norm Selections -/

section MinNormSelection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A set-valued vector field `F : ℝ × X → Set X` has a **locally compact minimal-norm selection**
on `Ω ⊆ ℝ × X` if every `p ∈ Ω` admits a neighborhood `U ∈ 𝓝 p` such that the closure of the
image of `U ∩ Ω` under `q ↦ Optimization.metricProj (F q) 0` is compact in `X`. -/
def IsLocallyCompactMinNormSelectionOn (F : ℝ × X → Set X) (Ω : Set (ℝ × X)) : Prop :=
  ∀ p ∈ Ω, ∃ U ∈ 𝓝 p,
    IsCompact (closure ((fun q ↦ Optimization.metricProj (F q) 0) '' (U ∩ Ω)))

/-- Definitional unfolding of `ODE.IsLocallyCompactMinNormSelectionOn`. -/
theorem isLocallyCompactMinNormSelectionOn_def (F : ℝ × X → Set X) (Ω : Set (ℝ × X)) :
    IsLocallyCompactMinNormSelectionOn F Ω =
      (∀ p ∈ Ω, ∃ U ∈ 𝓝 p,
        IsCompact (closure ((fun q ↦ Optimization.metricProj (F q) 0) '' (U ∩ Ω)))) :=
  propext Iff.rfl

/-- Equivalence characterization of `ODE.IsLocallyCompactMinNormSelectionOn`. -/
@[simp, grind =]
theorem isLocallyCompactMinNormSelectionOn_iff {F : ℝ × X → Set X} {Ω : Set (ℝ × X)} :
    IsLocallyCompactMinNormSelectionOn F Ω ↔
      ∀ p ∈ Ω, ∃ U ∈ 𝓝 p,
        IsCompact (closure ((fun q ↦ Optimization.metricProj (F q) 0) '' (U ∩ Ω))) :=
  Iff.rfl

/-- Domain monotonicity of `ODE.IsLocallyCompactMinNormSelectionOn`. -/
theorem IsLocallyCompactMinNormSelectionOn.mono {F : ℝ × X → Set X} {Ω₁ Ω₂ : Set (ℝ × X)}
    (h : IsLocallyCompactMinNormSelectionOn F Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsLocallyCompactMinNormSelectionOn F Ω₁ := by
  rw [isLocallyCompactMinNormSelectionOn_iff] at h ⊢
  intro p hp
  obtain ⟨U, hU, hK⟩ := h p (hsub hp)
  exact ⟨U, hU, hK.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (inter_subset_inter_right U hsub)))⟩

/-- On a finite-dimensional real Hilbert space, local boundedness of the minimal-norm selection
`q ↦ Optimization.metricProj (F q) 0` on `Ω` automatically implies
`ODE.IsLocallyCompactMinNormSelectionOn F Ω`. -/
theorem isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm
    [FiniteDimensional ℝ X] {F : ℝ × X → Set X} {Ω : Set (ℝ × X)}
    (hbdd : ∀ p ∈ Ω, ∃ U ∈ 𝓝 p,
      Bornology.IsBounded ((fun q ↦ Optimization.metricProj (F q) 0) '' (U ∩ Ω))) :
    IsLocallyCompactMinNormSelectionOn F Ω := by
  rw [isLocallyCompactMinNormSelectionOn_iff]
  intro p hp
  obtain ⟨U, hU, hB⟩ := hbdd p hp
  exact ⟨U, hU, isCompact_of_isClosed_isBounded isClosed_closure hB.closure⟩

/-- On a finite-dimensional real Hilbert space, any locally bounded set-valued map `F` with
nonempty, closed, convex values on `Ω` satisfies `ODE.IsLocallyCompactMinNormSelectionOn F Ω`. -/
theorem isLocallyCompactMinNormSelectionOn_of_isLocallyBoundedSetValuedOn
    [FiniteDimensional ℝ X] {F : ℝ × X → Set X} {Ω : Set (ℝ × X)}
    (hne : ∀ p ∈ Ω, (F p).Nonempty) (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p)) (hbdd : Dynamics.IsLocallyBoundedSetValuedOn F Ω) :
    IsLocallyCompactMinNormSelectionOn F Ω := by
  apply isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm
  intro p hp
  obtain ⟨U, hU, hB⟩ := Dynamics.isLocallyBoundedSetValuedWithinAt_iff.mp
    ((Dynamics.isLocallyBoundedSetValuedOn_iff.mp hbdd) p hp)
  refine ⟨U, hU, hB.subset ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact mem_biUnion hq (Optimization.metricProj_mem (hne q hq.2) (hcl q hq.2) (hconv q hq.2) 0)

/-- On a finite-dimensional real Hilbert space, an upper semicontinuous set-valued map `F` on `Ω`
with nonempty, closed, convex, pointwise bounded values automatically satisfies
`ODE.IsLocallyCompactMinNormSelectionOn F Ω`. -/
theorem isLocallyCompactMinNormSelectionOn_of_usc_isBounded
    [FiniteDimensional ℝ X] {F : ℝ × X → Set X} {Ω : Set (ℝ × X)}
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Ω)
    (hne : ∀ p ∈ Ω, (F p).Nonempty) (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p)) (hbdd : ∀ p ∈ Ω, Bornology.IsBounded (F p)) :
    IsLocallyCompactMinNormSelectionOn F Ω := by
  apply isLocallyCompactMinNormSelectionOn_of_isLocallyBoundedSetValuedOn hne hcl hconv
  rw [Dynamics.isLocallyBoundedSetValuedOn_iff]
  intro p hp
  obtain ⟨δ, hδ, hsub⟩ := (Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mp
    ((Dynamics.isUpperSemicontinuousSetValuedOn_iff.mp husc) p hp)) 1 one_pos
  obtain ⟨C, hC⟩ := (hbdd p hp).exists_norm_le
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff]
  refine ⟨ball p δ, ball_mem_nhds p hδ, isBounded_iff_forall_norm_le.mpr ⟨C + 1, ?_⟩⟩
  intro y hy
  obtain ⟨q, hq, hyF⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp (hsub q hq.2 hq.1 hyF)
  calc
    ‖y‖ = ‖z + (y - z)‖ := by abel_nf
    _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
    _ ≤ C + 1 := add_le_add (hC z hz) (by rw [← dist_eq_norm]; exact hyz.le)

end MinNormSelection

/-! ## 2. Hilbert Convex-Hull Convergence and Euler Polygons -/

section ProofInfrastructure

private lemma exists_convexHull_tendsto_of_norm_bounded
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {w : ℕ → H₂} {R : ℝ} (hw : ∀ k : ℕ, ‖w k‖ ≤ R) :
    ∃ (w_lim : H₂) (q : ℕ → H₂),
      (∀ m : ℕ, q m ∈ convexHull ℝ {y : H₂ | ∃ k ≥ m, y = w k}) ∧
      Tendsto q atTop (𝓝 w_lim) := by
  let S : ℕ → Set H₂ := fun m ↦ {y : H₂ | ∃ k ≥ m, y = w k}
  let C : ℕ → Set H₂ := fun m ↦ closure (convexHull ℝ (S m))
  have hC_ne : ∀ m, (C m).Nonempty := fun m ↦
    ⟨w m, subset_closure (subset_convexHull ℝ (S m) ⟨m, le_rfl, rfl⟩)⟩
  have hC_cl : ∀ m, IsClosed (C m) := fun _ ↦ isClosed_closure
  have hC_conv : ∀ m, Convex ℝ (C m) := fun m ↦ (convex_convexHull ℝ (S m)).closure
  have hC_anti : Antitone C := fun _ _ hml ↦
    closure_mono (convexHull_mono fun _ ⟨k, hlk, hky⟩ ↦ ⟨k, hml.trans hlk, hky⟩)
  have hC_bdd : ∀ m, ∀ y ∈ C m, ‖y‖ ≤ R := by
    intro m y hy
    have hsub : C m ⊆ closedBall (0 : H₂) R := by
      refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 R)) isClosed_closedBall
      rintro _ ⟨k, -, rfl⟩; simpa [mem_closedBall_zero_iff] using hw k
    simpa [mem_closedBall_zero_iff] using hsub hy
  let p : ℕ → H₂ := fun m ↦ Optimization.metricProj (C m) 0
  have hp_mem : ∀ m, p m ∈ C m := fun m ↦
    Optimization.metricProj_mem (hC_ne m) (hC_cl m) (hC_conv m) 0
  have hp_step : ∀ {m l : ℕ}, m ≤ l →
      ‖p m‖ ^ 2 ≤ ‖p l‖ ^ 2 ∧ ‖p l - p m‖ ^ 2 ≤ ‖p l‖ ^ 2 - ‖p m‖ ^ 2 := by
    intro m l hml
    have hvi : ⟪(0 : H₂) - p m, p l - p m⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero (hC_ne m) (hC_cl m) (hC_conv m) 0
        (hC_anti hml (hp_mem l))
    rw [zero_sub, inner_neg_left, neg_nonpos] at hvi
    have hsq : ‖p l‖ ^ 2 = ‖p m‖ ^ 2 + 2 * ⟪p m, p l - p m⟫_ℝ + ‖p l - p m‖ ^ 2 := by
      simpa [add_sub_cancel] using norm_add_sq_real (p m) (p l - p m)
    exact ⟨by linarith [sq_nonneg ‖p l - p m‖], by linarith⟩
  have hp_bdd : BddAbove (range fun m ↦ ‖p m‖ ^ 2) :=
    ⟨R ^ 2, by rintro _ ⟨m, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hC_bdd m _ (hp_mem m)) 2⟩
  have hp_sq_conv : Tendsto (fun m ↦ ‖p m‖ ^ 2) atTop (𝓝 (⨆ m, ‖p m‖ ^ 2)) :=
    tendsto_atTop_ciSup (fun _ _ hml ↦ (hp_step hml).1) hp_bdd
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp_sq_conv) (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b → dist (p b) (p a) < ε := by
      intro a b ha hab
      have ha_d := hN a ha; have hb_d := hN b (ha.trans hab)
      rw [Real.dist_eq] at ha_d hb_d
      have hsq_lt : dist (p b) (p a) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm]
        exact ((hp_step hab).2).trans_lt (by linarith [abs_lt.mp ha_d, abs_lt.mp hb_d])
      nlinarith [dist_nonneg (x := p b) (y := p a)]
    rcases le_total m l with hml | hlm
    · simpa [dist_comm] using hbound hm hml
    · exact hbound hl hlm
  obtain ⟨w_lim, hp_tendsto⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hq_ex : ∀ m : ℕ, ∃ y ∈ convexHull ℝ (S m), dist y (p m) < 1 / (m + 1 : ℝ) := fun m ↦ by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hp_mem m) (1 / (m + 1 : ℝ)) (by positivity)
    exact ⟨y, hy, by simpa [dist_comm] using hdist⟩
  choose q hq_mem hq_dist using hq_ex
  refine ⟨w_lim, q, hq_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have h0_nat : Tendsto (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hp_tendsto) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h0_nat) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h1 : dist (p m) w_lim < ε / 2 := hN₁ m ((le_max_left _ _).trans hm)
  have h2 : 1 / (m + 1 : ℝ) < ε / 2 := by
    have := hN₂ m ((le_max_right _ _).trans hm)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  linarith [dist_triangle (q m) (p m) w_lim, hq_dist m]

private lemma integral_norm_le_lp_two_mul_sqrt
    {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 ≤ T)
    (f : Lp X 2 (volume.restrict (Set.Icc 0 T))) :
    ∫ s in Set.Icc 0 T, ‖f s‖ ≤ ‖f‖ * Real.sqrt T := by
  have hμ_univ : (volume.restrict (Set.Icc (0 : ℝ) T)) Set.univ = ENNReal.ofReal T := by
    simp [Real.volume_Icc]
  have heLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable f)
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp, hμ_univ] at heLp
  have hfin_rhs : eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) * ENNReal.ofReal T ^ (1 / 2 : ℝ) ≠
      ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have htoReal := ENNReal.toReal_mono hfin_rhs heLp
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT,
    ← Real.sqrt_eq_rpow] at htoReal
  have hint_eq : ∫ s in Set.Icc 0 T, ‖f s‖ =
      (eLpNorm f 1 (volume.restrict (Set.Icc 0 T))).toReal :=
    (integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)).trans
      (congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)).symm)
  rwa [← hint_eq] at htoReal

private lemma lp_coeFn_finset_sum {X ι : Type*} [NormedAddCommGroup X] {μ : Measure ℝ}
    (s : Finset ι) (f : ι → Lp X 2 μ) :
    ((∑ i ∈ s, f i : Lp X 2 μ) : ℝ → X) =ᵐ[μ] fun t ↦ ∑ i ∈ s, (f i : ℝ → X) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero X 2 μ).trans (Filter.Eventually.of_forall fun _ ↦ by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Lp.coeFn_add (f a) (∑ i ∈ s, f i)).trans ?_
    filter_upwards [ih] with t ht
    rw [Pi.add_apply, ht, Finset.sum_insert ha]

private def clampTime (T t : ℝ) : ℝ :=
  max 0 (min t T)

private lemma clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    clampTime T t ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma clampTime_of_mem_Icc {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    clampTime T t = t := by
  simp [clampTime, min_eq_left ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clampTime (T : ℝ) : LipschitzWith 1 (clampTime T) := by
  unfold clampTime
  simpa using (LipschitzWith.const (0 : ℝ)).max (LipschitzWith.id.min (LipschitzWith.const T))

private noncomputable def eulerNode {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) (T : ℝ) (n : ℕ) : ℕ → X
  | 0 => x₀
  | k + 1 =>
    if k < n + 1 then
      let h := T / (n + 1 : ℝ)
      let z := eulerNode F x₀ T n k
      z + h • Optimization.metricProj (F ((k : ℝ) * h, z)) 0
    else
      eulerNode F x₀ T n k

private noncomputable def eulerVel {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) (T : ℝ) (n : ℕ) (s : ℝ) : X :=
  let h := T / (n + 1 : ℝ)
  ∑ k ∈ Finset.range (n + 1),
    (Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)).indicator
      (fun _ ↦ Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0) s

private noncomputable def eulerPoly {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) (T : ℝ) (n : ℕ) (t : ℝ) : X :=
  x₀ + ∫ s in (0 : ℝ)..clampTime T t, eulerVel F x₀ T n s

private lemma eulerVel_eq_of_mem_Ico {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) {T : ℝ} (hT : 0 < T) (n : ℕ)
    {j : ℕ} (hj : j < n + 1) {s : ℝ}
    (hs : s ∈ Set.Ico ((j : ℝ) * (T / (n + 1 : ℝ))) (((j + 1 : ℕ) : ℝ) * (T / (n + 1 : ℝ)))) :
    eulerVel F x₀ T n s =
      Optimization.metricProj (F ((j : ℝ) * (T / (n + 1 : ℝ)), eulerNode F x₀ T n j)) 0 := by
  unfold eulerVel
  set h := T / (n + 1 : ℝ)
  have hh : 0 < h := by positivity
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hs _
  · intro k _ hkj
    refine Set.indicator_of_notMem (fun hsk ↦ ?_) _
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have h1 : ((k + 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hh.le
      linarith [hs.1, hsk.2]
    · have h1 : ((j + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hh.le
      linarith [hsk.1, hs.2]
  · exact fun hj_not ↦ absurd (Finset.mem_range.mpr hj) hj_not

private lemma mem_euler_cell_of_mem_Ico {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico 0 T) :
    let h := T / (n + 1 : ℝ)
    let j := ⌊s / h⌋₊
    j < n + 1 ∧ s ∈ Set.Ico ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) := by
  intro h j
  have hh : 0 < h := by positivity
  have hsh_nn : 0 ≤ s / h := div_nonneg hs.1 hh.le
  have hsh_lt : s / h < (n + 1 : ℝ) := by
    calc
      s / h < T / h := div_lt_div_of_pos_right hs.2 hh
      _ = (n + 1 : ℝ) := by dsimp [h]; field_simp [hT.ne']
  refine ⟨(Nat.floor_lt hsh_nn).mpr (by exact_mod_cast hsh_lt),
    (le_div_iff₀ hh).mp (Nat.floor_le hsh_nn), ?_⟩
  have := Nat.lt_floor_add_one (s / h)
  push_cast
  exact (div_lt_iff₀ hh).mp this

private lemma eulerVel_eq_zero_of_notMem_Ico {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) {T : ℝ}
    (hT : 0 < T) (n : ℕ) {s : ℝ} (hs : s ∉ Set.Ico 0 T) :
    eulerVel F x₀ T n s = 0 := by
  unfold eulerVel
  set h := T / (n + 1 : ℝ)
  have hh : 0 < h := by positivity
  refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hsk ↦ hs ⟨?_, ?_⟩) _
  · exact (mul_nonneg (Nat.cast_nonneg k) hh.le).trans hsk.1
  · rw [Finset.mem_range] at hk
    calc
      s < ((k + 1 : ℕ) : ℝ) * h := hsk.2
      _ ≤ ((n + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh.le
      _ = T := by dsimp [h]; push_cast; field_simp

private lemma stronglyMeasurable_eulerVel {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (F : ℝ × X → Set X) (x₀ : X) (T : ℝ) (n : ℕ) :
    StronglyMeasurable (eulerVel F x₀ T n) := by
  unfold eulerVel
  exact Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun _ _ ↦
    stronglyMeasurable_const.indicator measurableSet_Ico

private lemma euler_polygon_properties {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {F : ℝ × X → Set X} {x₀ : X}
    {τ₀ r T : ℝ} {M : ℝ≥0} {K : Set X}
    (hT : 0 < T) (hT_le : T ≤ τ₀) (hTM : T * (M : ℝ) ≤ r)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (h0K : (0 : X) ∈ K)
    (hK_norm : ∀ y ∈ K, ‖y‖ ≤ (M : ℝ))
    (hQ_K : ∀ q ∈ Set.Icc 0 τ₀ ×ˢ closedBall x₀ r, Optimization.metricProj (F q) 0 ∈ K)
    (n : ℕ) :
    let h := T / (n + 1 : ℝ)
    (∀ k ≤ n + 1, ((k : ℝ) * h, eulerNode F x₀ T n k) ∈ Set.Icc 0 τ₀ ×ˢ closedBall x₀ r) ∧
    (∀ s : ℝ, eulerVel F x₀ T n s ∈ K) ∧
    (∀ s : ℝ, ‖eulerVel F x₀ T n s‖ ≤ (M : ℝ)) ∧
    IntervalIntegrable (eulerVel F x₀ T n) volume 0 T ∧
    (∀ k ≤ n + 1, eulerPoly F x₀ T n ((k : ℝ) * h) = eulerNode F x₀ T n k) ∧
    LipschitzOnWith M (eulerPoly F x₀ T n) (Set.Ici 0) ∧
    (∀ t ≥ (0 : ℝ), eulerPoly F x₀ T n t ∈ (fun y ↦ x₀ + T • y) '' K) := by
  intro h
  have hh : 0 < h := by positivity
  have hNh : ((n + 1 : ℕ) : ℝ) * h = T := by dsimp [h]; push_cast; field_simp
  have hkh_le : ∀ {k : ℕ}, k ≤ n + 1 → (k : ℝ) * h ≤ T := fun hk ↦
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh
  have hnode_dist : ∀ k ≤ n + 1, ‖eulerNode F x₀ T n k - x₀‖ ≤ (k : ℝ) * h * (M : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [eulerNode]
    | succ k ih =>
      have hk_lt : k < n + 1 := Nat.lt_of_succ_le hk
      have hdist_k : ‖eulerNode F x₀ T n k - x₀‖ ≤ r :=
        (ih hk_lt.le).trans ((mul_le_mul_of_nonneg_right (hkh_le hk_lt.le) M.coe_nonneg).trans hTM)
      have hq_k : ((k : ℝ) * h, eulerNode F x₀ T n k) ∈ Set.Icc 0 τ₀ ×ˢ closedBall x₀ r :=
        ⟨⟨mul_nonneg (Nat.cast_nonneg k) hh.le, (hkh_le hk_lt.le).trans hT_le⟩,
          mem_closedBall_iff_norm.mpr hdist_k⟩
      have hd_norm : ‖Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0‖ ≤ M :=
        hK_norm _ (hQ_K _ hq_k)
      have hstep_eq : eulerNode F x₀ T n (k + 1) = eulerNode F x₀ T n k +
          h • Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0 := by
        simp [eulerNode, hk_lt, h]
      calc
        ‖eulerNode F x₀ T n (k + 1) - x₀‖
            ≤ ‖eulerNode F x₀ T n k - x₀‖ +
                ‖h • Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0‖ := by
              rw [hstep_eq, add_sub_right_comm]; exact norm_add_le _ _
        _ ≤ (k : ℝ) * h * (M : ℝ) + h * (M : ℝ) := by
              gcongr
              · exact ih hk_lt.le
              · rw [norm_smul, Real.norm_of_nonneg hh.le]
                exact mul_le_mul_of_nonneg_left hd_norm hh.le
        _ = ((k + 1 : ℕ) : ℝ) * h * (M : ℝ) := by push_cast; ring
  have hnode_Q : ∀ k ≤ n + 1,
      ((k : ℝ) * h, eulerNode F x₀ T n k) ∈ Set.Icc 0 τ₀ ×ˢ closedBall x₀ r := fun k hk ↦
    ⟨⟨mul_nonneg (Nat.cast_nonneg k) hh.le, (hkh_le hk).trans hT_le⟩, mem_closedBall_iff_norm.mpr
      ((hnode_dist k hk).trans ((mul_le_mul_of_nonneg_right (hkh_le hk) M.coe_nonneg).trans hTM))⟩
  have hvel_K : ∀ s : ℝ, eulerVel F x₀ T n s ∈ K := fun s ↦ by
    by_cases hs : s ∈ Set.Ico 0 T
    · obtain ⟨hj_lt, hs_cell⟩ := mem_euler_cell_of_mem_Ico hT n hs
      rw [eulerVel_eq_of_mem_Ico F x₀ hT n hj_lt hs_cell]
      exact hQ_K _ (hnode_Q _ hj_lt.le)
    · rw [eulerVel_eq_zero_of_notMem_Ico F x₀ hT n hs]; exact h0K
  have hvel_norm : ∀ s : ℝ, ‖eulerVel F x₀ T n s‖ ≤ (M : ℝ) := fun s ↦ hK_norm _ (hvel_K s)
  have hvel_sm : StronglyMeasurable (eulerVel F x₀ T n) := stronglyMeasurable_eulerVel F x₀ T n
  have hvel_int_ab : ∀ a b : ℝ, IntervalIntegrable (eulerVel F x₀ T n) volume a b := fun a b ↦
    (intervalIntegrable_const (c := (M : ℝ))).mono_fun' hvel_sm.aestronglyMeasurable
      (Filter.Eventually.of_forall hvel_norm)
  have hpoly_grid : ∀ k ≤ n + 1, eulerPoly F x₀ T n ((k : ℝ) * h) = eulerNode F x₀ T n k := by
    intro k hk
    induction k with
    | zero => simp [eulerPoly, clampTime_of_mem_Icc ⟨le_rfl, hT.le⟩, eulerNode]
    | succ k ih =>
      have hk_lt : k < n + 1 := Nat.lt_of_succ_le hk
      have hk_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, hkh_le hk_lt.le⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, hkh_le hk⟩
      have hcell_int : ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), eulerVel F x₀ T n s =
          h • Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0 := by
        have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le
        have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) →
            eulerVel F x₀ T n s =
              Optimization.metricProj (F ((k : ℝ) * h, eulerNode F x₀ T n k)) 0 := by
          have hne : ∀ᵐ s ∂volume, s ≠ ((k + 1 : ℕ) : ℝ) * h := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with s hs_ne hs_mem
          rw [Set.uIoc_of_le hle] at hs_mem
          exact eulerVel_eq_of_mem_Ico F x₀ hT n hk_lt ⟨hs_mem.1.le, hs_mem.2.lt_of_ne hs_ne⟩
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
        have hsub : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
        rw [hsub]
      unfold eulerPoly
      rw [clampTime_of_mem_Icc hk1_mem,
        ← intervalIntegral.integral_add_adjacent_intervals (hvel_int_ab 0 ((k : ℝ) * h))
          (hvel_int_ab ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)),
        hcell_int, ← add_assoc]
      have hprev := ih hk_lt.le
      rw [eulerPoly, clampTime_of_mem_Icc hk_mem] at hprev
      rw [hprev]; simp [eulerNode, hk_lt, h]
  have hlip_Icc : LipschitzOnWith M
      (fun τ ↦ x₀ + ∫ s in (0 : ℝ)..τ, eulerVel F x₀ T n s) (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hvel_int_ab 0 T)
      (fun _ _ ↦ by simp) (Filter.Eventually.of_forall hvel_norm)
  have hlip_Ici : LipschitzOnWith M (eulerPoly F x₀ T n) (Set.Ici 0) := by
    have hcomp := hlip_Icc.comp ((lipschitzWith_clampTime T).lipschitzOnWith (s := Set.Ici 0))
      (fun t _ ↦ clampTime_mem_Icc hT.le t)
    rw [mul_one] at hcomp
    exact hcomp
  have hmem_traj : ∀ t ≥ (0 : ℝ), eulerPoly F x₀ T n t ∈ (fun y ↦ x₀ + T • y) '' K := by
    intro t _
    set τ := clampTime T t
    have hτ : τ ∈ Set.Icc 0 T := clampTime_mem_Icc hT.le t
    let g : ℝ → X := (Set.Ioc 0 τ).indicator (eulerVel F x₀ T n)
    have hg_K : ∀ s : ℝ, g s ∈ K := fun s ↦ by
      by_cases hs : s ∈ Set.Ioc 0 τ <;> simp [g, hs, hvel_K s, h0K]
    have hg_int : IntegrableOn g (Set.Ioc 0 T) volume := by
      refine (integrableOn_const (C := (M : ℝ)) (hs := by simp [Real.volume_Ioc])).mono'
        (hvel_sm.indicator measurableSet_Ioc).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Ioc 0 τ <;> simp [g, hs, hvel_norm s]
    have hμ0 : volume (Set.Ioc 0 T) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr hT).ne'
    have hμtop : volume (Set.Ioc 0 T) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have havg_mem : (⨍ s in Set.Ioc 0 T, g s) ∈ K := by
      rw [← hK_cl.closure_eq]
      exact hK_conv.set_average_mem_closure hμ0 hμtop (Filter.Eventually.of_forall hg_K) hg_int
    refine ⟨⨍ s in Set.Ioc 0 T, g s, havg_mem, ?_⟩
    have hint_eq : ∫ s in (0 : ℝ)..τ, eulerVel F x₀ T n s = ∫ s in Set.Ioc 0 T, g s := by
      rw [intervalIntegral.integral_of_le hτ.1,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hτ.2)]
    have hreal_vol : volume.real (Set.Ioc 0 T) = T := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT.le]
    dsimp only
    rw [setAverage_eq, hreal_vol, smul_inv_smul₀ hT.ne', ← hint_eq, eulerPoly]
  exact ⟨hnode_Q, hvel_K, hvel_norm, hvel_int_ab 0 T, hpoly_grid, hlip_Ici, hmem_traj⟩

/-- Extracts a Bochner-integrable velocity `v` on `[0, T]` representing the uniform limit `x` of an
Euler polygon subsequence via Hilbert-space convex-hull convergence in `Lp X 2`. -/
private lemma exists_bochner_density_of_euler_subseq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : ℝ × X → Set X} {x₀ : X} {T : ℝ} {M : ℝ≥0} {φ : ℕ → ℕ} {x : ℝ → X}
    (hT : 0 < T)
    (hvel_norm : ∀ k : ℕ, ∀ s : ℝ, ‖eulerVel F x₀ T (φ k) s‖ ≤ (M : ℝ))
    (hvel_int : ∀ k : ℕ, IntervalIntegrable (eulerVel F x₀ T (φ k)) volume 0 T)
    (hx_pt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun k ↦ eulerPoly F x₀ T (φ k) t) atTop (𝓝 (x t))) :
    ∃ v : ℝ → X, IntervalIntegrable v volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hμ_univ : μ Set.univ = ENNReal.ofReal T := by simp [μ, Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  let u : ℕ → ℝ → X := fun k ↦ eulerVel F x₀ T (φ k)
  have hu_eLp : ∀ k : ℕ,
      eLpNorm (u k) 2 μ ≤ ENNReal.ofReal T ^ (1 / 2 : ℝ) * ENNReal.ofReal (M : ℝ) := by
    intro k
    have h1 := eLpNorm_le_of_ae_bound (μ := μ) (p := 2)
      (stronglyMeasurable_eulerVel F x₀ T (φ k)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hvel_norm k))
    have hexp : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rwa [hμ_univ, hexp] at h1
  have hfin_rhs : ENNReal.ofReal T ^ (1 / 2 : ℝ) * ENNReal.ofReal (M : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hu_memLp : ∀ k : ℕ, MemLp (u k) 2 μ := fun k ↦
    (memLp_top_of_bound (stronglyMeasurable_eulerVel F x₀ T (φ k)).aestronglyMeasurable M
      (Filter.Eventually.of_forall (hvel_norm k))).mono_exponent le_top
  let w : ℕ → Lp X 2 μ := fun k ↦ (hu_memLp k).toLp (u k)
  have hw_norm : ∀ k : ℕ, ‖w k‖ ≤ Real.sqrt T * (M : ℝ) := by
    intro k
    rw [Lp.norm_def]
    have hle : eLpNorm (w k : ℝ → X) 2 μ ≤
        ENNReal.ofReal T ^ (1 / 2 : ℝ) * ENNReal.ofReal (M : ℝ) := by
      rw [eLpNorm_congr_ae (hu_memLp k).coeFn_toLp]
      exact hu_eLp k
    have htoR := ENNReal.toReal_mono hfin_rhs hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal M.coe_nonneg, ← Real.sqrt_eq_rpow] at htoR
  obtain ⟨w_lim, q, hq_hull, hq_tendsto⟩ := exists_convexHull_tendsto_of_norm_bounded hw_norm
  let v : ℝ → X := w_lim
  have hv_int_μ : Integrable v μ := (Lp.memLp w_lim).integrable one_le_two
  have hv_int : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hT.le]
    exact hv_int_μ.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  refine ⟨v, hv_int, fun t ht ↦ ?_⟩
  suffices hzero : ∀ ε > 0, ‖x t - (x₀ + ∫ s in (0 : ℝ)..t, v s)‖ ≤ ε by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hzero ε hε))
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp (hx_pt t ht)) (ε / 2) (half_pos hε)
  obtain ⟨m₂, hm₂⟩ :=
    (Metric.tendsto_atTop.mp hq_tendsto) ((ε / 2) / (Real.sqrt T + 1)) (by positivity)
  set m := max m₁ m₂
  have hm_q : ‖q m - w_lim‖ < (ε / 2) / (Real.sqrt T + 1) := by
    simpa [dist_eq_norm] using hm₂ m (le_max_right _ _)
  obtain ⟨ι, hfin, c, z, hc_nn, hc_sum, hz_mem, hz_comb⟩ :=
    mem_convexHull_iff_exists_fintype.mp (hq_hull m)
  let _ : Fintype ι := hfin
  choose idx hidx_ge hidx_eq using fun i : ι ↦ hz_mem i
  let g_m : ℝ → X := fun s ↦ ∑ i : ι, c i • u (idx i) s
  have hsub_Icc : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
  have hpoly_comb : x₀ + ∫ s in (0 : ℝ)..t, g_m s =
      ∑ i : ι, c i • eulerPoly F x₀ T (φ (idx i)) t := by
    have hint_i : ∀ i : ι, IntervalIntegrable (fun s ↦ c i • u (idx i) s) volume 0 t := fun i ↦
      ((hvel_int (idx i)).mono_set
        (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le]))).smul (c i)
    have hsum_int : ∀ S : Finset ι,
        IntervalIntegrable (fun s ↦ ∑ i ∈ S, c i • u (idx i) s) volume 0 t ∧
          (∫ s in (0 : ℝ)..t, ∑ i ∈ S, c i • u (idx i) s) =
            ∑ i ∈ S, c i • ∫ s in (0 : ℝ)..t, u (idx i) s := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        have hfn : (fun s ↦ ∑ i ∈ insert a S, c i • u (idx i) s) =
            fun s ↦ c a • u (idx a) s + ∑ i ∈ S, c i • u (idx i) s := by
          ext s; exact Finset.sum_insert ha
        rw [hfn, Finset.sum_insert ha]
        refine ⟨(hint_i a).add ih.1, ?_⟩
        rw [intervalIntegral.integral_add (hint_i a) ih.1, intervalIntegral.integral_smul, ih.2]
    have hint_sum : ∫ s in (0 : ℝ)..t, g_m s =
        ∑ i : ι, c i • ∫ s in (0 : ℝ)..t, u (idx i) s := (hsum_int Finset.univ).2
    have hx0_sum : x₀ = ∑ i : ι, c i • x₀ := by rw [← Finset.sum_smul, hc_sum, one_smul]
    conv_lhs => rw [hint_sum, hx0_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eulerPoly, clampTime_of_mem_Icc ht, smul_add]
  have hdiff_pt : ‖x t - (x₀ + ∫ s in (0 : ℝ)..t, g_m s)‖ ≤ ε / 2 := by
    have hxt_sum : x t = ∑ i : ι, c i • x t := by rw [← Finset.sum_smul, hc_sum, one_smul]
    conv_lhs => rw [hpoly_comb, hxt_sum]
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ i : ι, (c i • x t - c i • eulerPoly F x₀ T (φ (idx i)) t)‖
          ≤ ∑ i : ι, ‖c i • (x t - eulerPoly F x₀ T (φ (idx i)) t)‖ := by
            simpa [smul_sub] using norm_sum_le Finset.univ
              (fun i : ι ↦ c i • (x t - eulerPoly F x₀ T (φ (idx i)) t))
      _ ≤ ∑ i : ι, c i * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hc_nn i)]
          refine mul_le_mul_of_nonneg_left ?_ (hc_nn i)
          have hk_dist := hm₁ (idx i) ((le_max_left m₁ m₂).trans (hidx_ge i))
          rw [dist_comm, dist_eq_norm] at hk_dist
          exact hk_dist.le
      _ = ε / 2 := by rw [← Finset.sum_mul, hc_sum, one_mul]
  have hqm_ae : (q m : ℝ → X) =ᵐ[μ] g_m := by
    have h1 : (q m : ℝ → X) =ᵐ[μ] ((∑ i : ι, c i • z i : Lp X 2 μ) : ℝ → X) := by rw [hz_comb]
    refine h1.trans ((lp_coeFn_finset_sum Finset.univ (fun i : ι ↦ c i • z i)).trans ?_)
    have hall : ∀ i : ι, ∀ᶠ s in ae μ,
        ((c i • z i : Lp X 2 μ) : ℝ → X) s = c i • u (idx i) s := by
      intro i; rw [hidx_eq i]
      exact (Lp.coeFn_smul (c i) (w (idx i))).trans
        ((hu_memLp (idx i)).coeFn_toLp.mono fun s hs ↦ by dsimp; rw [hs])
    filter_upwards [eventually_all.mpr hall] with s hs
    simp [g_m, hs]
  have hgm_int_Ioc : IntegrableOn g_m (Set.Ioc 0 t) volume :=
    (((Lp.memLp (q m)).integrable one_le_two).congr hqm_ae).mono_measure
      (Measure.restrict_mono hsub_Icc le_rfl)
  have hv_int_Ioc : IntegrableOn v (Set.Ioc 0 t) volume :=
    hv_int_μ.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)
  have hdiff_int : ‖(∫ s in (0 : ℝ)..t, g_m s) - ∫ s in (0 : ℝ)..t, v s‖ ≤ ε / 2 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_sub hgm_int_Ioc hv_int_Ioc]
    have hae_sub : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        ‖g_m s - v s‖ = ‖((q m - w_lim : Lp X 2 μ) : ℝ → X) s‖ := by
      have hsub_μ : (fun s ↦ g_m s - v s) =ᵐ[μ] ((q m - w_lim : Lp X 2 μ) : ℝ → X) :=
        (hqm_ae.symm.sub (EventuallyEq.rfl : v =ᵐ[μ] v)).trans (Lp.coeFn_sub (q m) w_lim).symm
      exact (hsub_μ.filter_mono (ae_mono (Measure.restrict_mono hsub_Icc le_rfl))).mono
        fun _ hs ↦ congrArg norm hs
    calc
      ‖∫ s in Set.Ioc 0 t, (g_m s - v s)‖
          ≤ ∫ s in Set.Ioc 0 t, ‖g_m s - v s‖ := norm_integral_le_integral_norm _
      _ = ∫ s in Set.Ioc 0 t, ‖((q m - w_lim : Lp X 2 μ) : ℝ → X) s‖ :=
          integral_congr_ae hae_sub
      _ ≤ ∫ s in Set.Icc 0 T, ‖((q m - w_lim : Lp X 2 μ) : ℝ → X) s‖ :=
          setIntegral_mono_set ((Lp.memLp (q m - w_lim)).integrable one_le_two).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsub_Icc)
      _ ≤ ‖q m - w_lim‖ * Real.sqrt T := integral_norm_le_lp_two_mul_sqrt hT.le (q m - w_lim)
      _ ≤ ((ε / 2) / (Real.sqrt T + 1)) * (Real.sqrt T + 1) :=
          mul_le_mul (le_of_lt hm_q) (by linarith [Real.sqrt_nonneg T])
            (Real.sqrt_nonneg T) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  calc
    ‖x t - (x₀ + ∫ s in (0 : ℝ)..t, v s)‖
        ≤ ‖x t - (x₀ + ∫ s in (0 : ℝ)..t, g_m s)‖ +
            ‖(∫ s in (0 : ℝ)..t, g_m s) - ∫ s in (0 : ℝ)..t, v s‖ := by
          rw [show x t - (x₀ + ∫ s in (0 : ℝ)..t, v s) =
            (x t - (x₀ + ∫ s in (0 : ℝ)..t, g_m s)) +
              ((∫ s in (0 : ℝ)..t, g_m s) - ∫ s in (0 : ℝ)..t, v s) by abel]
          exact norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff_pt hdiff_int
    _ = ε := add_halves ε

/-- Verifies `v t ∈ F (t, x t)` at any differentiability point `t ∈ [0, T)` by averaging the Euler
step velocities over short right-hand intervals `[t, t + η]` inside convex open thickenings. -/
private lemma mem_setValued_of_hasDerivAt_euler_limit
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Ω : Set (ℝ × X)} {F : ℝ × X → Set X} {x₀ : X} {T : ℝ} {M : ℝ≥0}
    {φ : ℕ → ℕ} {x : ℝ → X} {t : ℝ} {vt : X}
    (hT : 0 < T) (hM_pos : 0 < (M : ℝ)) (hφ_mono : StrictMono φ)
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Ω)
    (hne : ∀ p ∈ Ω, (F p).Nonempty) (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p))
    (hnode_Ω : ∀ n : ℕ, ∀ j ≤ n + 1,
      ((j : ℝ) * (T / (n + 1 : ℝ)), eulerNode F x₀ T n j) ∈ Ω)
    (hvel_int : ∀ n : ℕ, IntervalIntegrable (eulerVel F x₀ T n) volume 0 T)
    (hpoly_grid : ∀ n : ℕ, ∀ j ≤ n + 1,
      eulerPoly F x₀ T n ((j : ℝ) * (T / (n + 1 : ℝ))) = eulerNode F x₀ T n j)
    (hpoly_lip : ∀ n : ℕ, LipschitzOnWith M (eulerPoly F x₀ T n) (Set.Ici 0))
    (hx_lip : LipschitzOnWith M x (Set.Ici 0))
    (hx_unif_T : TendstoUniformlyOn (fun k ↦ eulerPoly F x₀ T (φ k)) x atTop (Set.Icc 0 T))
    (ht_mem : t ∈ Set.Icc 0 T) (ht_lt : t < T) (htΩ : (t, x t) ∈ Ω)
    (hderiv : HasDerivAt x vt t) :
    vt ∈ F (t, x t) := by
  rw [(hcl (t, x t) htΩ).mem_iff_infDist_zero (hne (t, x t) htΩ)]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, husc_δ⟩ :=
    (Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mp
      ((Dynamics.isUpperSemicontinuousSetValuedOn_iff.mp husc) (t, x t) htΩ)) (ε / 4) hε4
  have hslope : Tendsto (fun η : ℝ ↦ η⁻¹ • (x (t + η) - x t)) (𝓝[>] 0) (𝓝 vt) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
  have hη_bound_pos : 0 < min (T - t) (min (δ / 3) ((δ / 3) / (M : ℝ))) :=
    lt_min (sub_pos.mpr ht_lt) (lt_min (by positivity) (div_pos (by positivity) hM_pos))
  have hev_η : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      η ∈ Set.Ioo 0 (min (T - t) (min (δ / 3) ((δ / 3) / (M : ℝ)))) ∧
        dist (η⁻¹ • (x (t + η) - x t)) vt < ε / 4 :=
    Filter.inter_mem (Ioo_mem_nhdsGT hη_bound_pos) (hslope.eventually (ball_mem_nhds vt hε4))
  obtain ⟨η, ⟨⟨hη_pos, hη_lt_min⟩, hη_slope⟩⟩ := hev_η.exists
  have hη_T : t + η < T := by linarith [lt_of_lt_of_le hη_lt_min (min_le_left _ _)]
  have hη_δ3 : η < δ / 3 :=
    lt_of_lt_of_le hη_lt_min ((min_le_right _ _).trans (min_le_left _ _))
  have hMη_δ3 : (M : ℝ) * η < δ / 3 := by
    have h1 : η < (δ / 3) / (M : ℝ) :=
      lt_of_lt_of_le hη_lt_min ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hM_pos, mul_comm] at h1
  have h0_nat : Tendsto (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh_tendsto : Tendsto (fun k : ℕ ↦ T / (φ k + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using (h0_nat.comp hφ_mono.tendsto_atTop).const_mul T
  have hMh_tendsto : Tendsto (fun k : ℕ ↦ (M : ℝ) * (T / (φ k + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using hh_tendsto.const_mul (M : ℝ)
  have htη_mem : t + η ∈ Set.Icc 0 T := ⟨by linarith [ht_mem.1], hη_T.le⟩
  have hpoly_slope_tendsto :
      Tendsto (fun k : ℕ ↦ η⁻¹ • (eulerPoly F x₀ T (φ k) (t + η) - eulerPoly F x₀ T (φ k) t))
        atTop (𝓝 (η⁻¹ • (x (t + η) - x t))) :=
    ((hx_unif_T.tendsto_at htη_mem).sub (hx_unif_T.tendsto_at ht_mem)).const_smul η⁻¹
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨k, hhk_lt, hMhk_lt, hunif_k, hslope_k⟩ :=
    ((hh_tendsto.eventually (Iio_mem_nhds hδ3)).and
      ((hMh_tendsto.eventually (Iio_mem_nhds hδ3)).and
        ((Metric.tendstoUniformlyOn_iff.mp hx_unif_T (δ / 3) hδ3).and
          (hpoly_slope_tendsto.eventually (ball_mem_nhds _ hε4))))).exists
  change T / (φ k + 1 : ℝ) < δ / 3 at hhk_lt
  change (M : ℝ) * (T / (φ k + 1 : ℝ)) < δ / 3 at hMhk_lt
  set hk := T / (φ k + 1 : ℝ)
  have hhk_pos : 0 < hk := by positivity
  let uk : ℝ → X := eulerVel F x₀ T (φ k)
  have hu_thick : ∀ s ∈ Set.Ioc t (t + η), uk s ∈ Metric.thickening (ε / 4) (F (t, x t)) := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨by linarith [ht_mem.1, hs.1], hs.2.trans_lt hη_T⟩
    have hcell := mem_euler_cell_of_mem_Ico hT (φ k) hs_Ico
    set j := ⌊s / hk⌋₊
    have hj_lt : j < φ k + 1 := hcell.1
    have hs_cell : s ∈ Set.Ico ((j : ℝ) * hk) (((j + 1 : ℕ) : ℝ) * hk) := hcell.2
    let ζ : ℝ × X := ((j : ℝ) * hk, eulerNode F x₀ T (φ k) j)
    have hζ_Ω : ζ ∈ Ω := hnode_Ω (φ k) j hj_lt.le
    have hu_F : uk s ∈ F ζ := by
      have hu_eq : uk s = Optimization.metricProj (F ζ) 0 :=
        eulerVel_eq_of_mem_Ico F x₀ hT (φ k) hj_lt hs_cell
      rw [hu_eq]
      exact Optimization.metricProj_mem (hne ζ hζ_Ω) (hcl ζ hζ_Ω) (hconv ζ hζ_Ω) 0
    have hs_lt_cell : s < ((j : ℝ) + 1) * hk := by
      have := hs_cell.2; push_cast at this; exact this
    refine husc_δ ζ hζ_Ω (max_lt_iff.mpr ⟨?_, ?_⟩) hu_F
    · rw [Real.dist_eq]
      have h1 : |(j : ℝ) * hk - s| < hk :=
        abs_lt.mpr ⟨by linarith, by linarith [hs_cell.1]⟩
      have h2 : |s - t| ≤ η := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc
        |(j : ℝ) * hk - t| = |((j : ℝ) * hk - s) + (s - t)| := by ring_nf
        _ ≤ |(j : ℝ) * hk - s| + |s - t| := abs_add_le _ _
        _ < hk + η := add_lt_add_of_lt_of_le h1 h2
        _ < δ / 3 + δ / 3 := add_lt_add hhk_lt hη_δ3
        _ < δ := by linarith
    · change dist (eulerNode F x₀ T (φ k) j) (x t) < δ
      rw [← hpoly_grid (φ k) j hj_lt.le]
      have hd1 : dist (eulerPoly F x₀ T (φ k) ((j : ℝ) * hk)) (eulerPoly F x₀ T (φ k) s) ≤
          (M : ℝ) * hk := by
        refine ((hpoly_lip (φ k)).dist_le_mul ((j : ℝ) * hk)
          (mul_nonneg (Nat.cast_nonneg j) hhk_pos.le) s hs_Ico.1).trans
          (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
        rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith [hs_cell.1]⟩
      have hd2 : dist (eulerPoly F x₀ T (φ k) s) (x s) < δ / 3 := by
        simpa [dist_comm] using hunif_k s ⟨hs_Ico.1, hs_Ico.2.le⟩
      have hd3 : dist (x s) (x t) ≤ (M : ℝ) * η := by
        refine (hx_lip.dist_le_mul s hs_Ico.1 t ht_mem.1).trans
          (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
        rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [dist_triangle4 (eulerPoly F x₀ T (φ k) ((j : ℝ) * hk))
        (eulerPoly F x₀ T (φ k) s) (x s) (x t)]
  have hμ_η0 : volume (Set.Ioc t (t + η)) ≠ 0 := by
    rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hμ_ηtop : volume (Set.Ioc t (t + η)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hu_int_η : IntegrableOn uk (Set.Ioc t (t + η)) volume := by
    have hint : IntervalIntegrable uk volume t (t + η) :=
      (hvel_int (φ k)).mono_set
        (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hT.le]) (by rwa [Set.uIcc_of_le hT.le]))
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hint
  have havg_cl : (⨍ s in Set.Ioc t (t + η), uk s) ∈
      closure (Metric.thickening (ε / 4) (F (t, x t))) := by
    refine ((hconv (t, x t) htΩ).thickening (ε / 4)).set_average_mem_closure hμ_η0 hμ_ηtop ?_
      hu_int_η
    rw [ae_restrict_iff' measurableSet_Ioc]; exact Filter.Eventually.of_forall hu_thick
  have havg_eq : (⨍ s in Set.Ioc t (t + η), uk s) =
      η⁻¹ • (eulerPoly F x₀ T (φ k) (t + η) - eulerPoly F x₀ T (φ k) t) := by
    have hreal_η : volume.real (Set.Ioc t (t + η)) = η := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hη_pos.le]
    rw [setAverage_eq, hreal_η, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + η)]
    congr 1; unfold eulerPoly
    rw [clampTime_of_mem_Icc htη_mem, clampTime_of_mem_Icc ht_mem, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable uk volume 0 t :=
      (hvel_int (φ k)).mono_set
        (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le]))
    have h2 : IntervalIntegrable uk volume t (t + η) :=
      (hvel_int (φ k)).mono_set
        (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hT.le]) (by rwa [Set.uIcc_of_le hT.le]))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  rw [havg_eq] at havg_cl
  obtain ⟨z₁, hz₁_mem, hz₁_dist⟩ := Metric.mem_closure_iff.mp havg_cl (ε / 4) hε4
  obtain ⟨z₂, hz₂_F, hz₂_dist⟩ := Metric.mem_thickening_iff.mp hz₁_mem
  have hs1 : dist vt (η⁻¹ • (x (t + η) - x t)) < ε / 4 := by rwa [dist_comm]
  have hs2 : dist (η⁻¹ • (x (t + η) - x t))
      (η⁻¹ • (eulerPoly F x₀ T (φ k) (t + η) - eulerPoly F x₀ T (φ k) t)) < ε / 4 := by
    rwa [dist_comm]
  have htri1 := dist_triangle vt z₁ z₂
  have htri2 := dist_triangle4 vt (η⁻¹ • (x (t + η) - x t))
    (η⁻¹ • (eulerPoly F x₀ T (φ k) (t + η) - eulerPoly F x₀ T (φ k) t)) z₁
  linarith [Metric.infDist_le_dist_of_mem (x := vt) hz₂_F]

end ProofInfrastructure

/-! ## 3. Aubin–Cellina Existence Theorem and Corollaries -/

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Aubin–Cellina Local Existence Theorem in Hilbert Spaces** (Aubin & Cellina 1984, Chapter 2,
Section 2, Theorem 3, p. 98): let `Ω ⊆ ℝ × X` be an open domain in `ℝ × X` for a real Hilbert
space `X` containing `(0, x₀)`, and let `F : ℝ × X → Set X` be upper semicontinuous on `Ω` with
nonempty, closed, convex values satisfying `ODE.IsLocallyCompactMinNormSelectionOn F Ω`. Then
there exist `T > 0`, a trajectory `x : ℝ → X`, and a Bochner velocity `v : ℝ → X` such that
`x 0 = x₀`, `IntervalIntegrable v volume 0 T`, `(t, x t) ∈ Ω` and
`x t = x₀ + ∫ s in 0..t, v s` for all `t ∈ Set.Icc 0 T`, and
`HasDerivAt x (v t) t ∧ v t ∈ F (t, x t)` almost everywhere on `Set.Icc 0 T`. -/
theorem exists_local_sol_hilbert_inclusion
    {Ω : Set (ℝ × X)} {x₀ : X} {F : ℝ × X → Set X}
    (hΩ : IsOpen Ω)
    (hx₀ : ((0 : ℝ), x₀) ∈ Ω)
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Ω)
    (hne : ∀ p ∈ Ω, (F p).Nonempty)
    (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p))
    (hcomp : IsLocallyCompactMinNormSelectionOn F Ω) :
    ∃ (T : ℝ) (x v : ℝ → X), 0 < T ∧ x 0 = x₀ ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, (t, x t) ∈ Ω ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ F (t, x t)) := by
  obtain ⟨U, hU, hK₀⟩ := (isLocallyCompactMinNormSelectionOn_iff.mp hcomp) (0, x₀) hx₀
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hΩ.mem_nhds hx₀))
  set τ₀ := ρ / 2
  set r := ρ / 2
  let Q : Set (ℝ × X) := Set.Icc 0 τ₀ ×ˢ closedBall x₀ r
  have hQ_sub : Q ⊆ U ∩ Ω := fun q hq ↦ hball_sub <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]
    exact ⟨hq.1.2.trans_lt (half_lt_self hρ), (mem_closedBall.mp hq.2).trans_lt (half_lt_self hρ)⟩
  have hQ_Ω : Q ⊆ Ω := fun q hq ↦ (hQ_sub hq).2
  let K₁ : Set X := closure ((fun q ↦ Optimization.metricProj (F q) 0) '' Q)
  have hK₁ : IsCompact K₁ :=
    hK₀.of_isClosed_subset isClosed_closure (closure_mono (image_mono hQ_sub))
  let K : Set X := closure (convexHull ℝ (K₁ ∪ {0}))
  have hK : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hK₁.union isCompact_singleton).totallyBounded.convexHull.closure,
      isClosed_closure.isComplete⟩
  have hK_cl : IsClosed K := isClosed_closure
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have h0K : (0 : X) ∈ K := subset_closure (subset_convexHull ℝ _ (Or.inr rfl))
  have hQ_K : ∀ q ∈ Q, Optimization.metricProj (F q) 0 ∈ K := fun q hq ↦
    subset_closure (subset_convexHull ℝ _ (Or.inl (subset_closure ⟨q, hq, rfl⟩)))
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let M : ℝ≥0 := ⟨max B 1, by positivity⟩
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ (M : ℝ) := fun y hy ↦ (hB y hy).trans (le_max_left B 1)
  set T : ℝ := min τ₀ (r / (M : ℝ))
  have hT : 0 < T := lt_min (half_pos hρ) (div_pos (half_pos hρ) hM_pos)
  have hT_le : T ≤ τ₀ := min_le_left _ _
  have hTM : T * (M : ℝ) ≤ r :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
      (div_mul_cancel₀ r hM_pos.ne')
  have heuler := fun n ↦
    euler_polygon_properties (F := F) (x₀ := x₀) hT hT_le hTM hK_cl hK_conv h0K hK_norm hQ_K n
  let K_traj : Set X := (fun y ↦ x₀ + T • y) '' K
  obtain ⟨φ, x, hφ_mono, hx_K_traj, hx_lip, hx_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith
      (hK.image (continuous_const.add (continuous_const_smul T)))
      (fun n t ht ↦ (heuler n).2.2.2.2.2.2 t ht) (fun n ↦ (heuler n).2.2.2.2.2.1)
  have hx_unif_T : TendstoUniformlyOn (fun k ↦ eulerPoly F x₀ T (φ k)) x atTop (Set.Icc 0 T) :=
    hx_unif T hT.le
  have hx0 : x 0 = x₀ := by
    have hconst : ∀ k, eulerPoly F x₀ T (φ k) 0 = x₀ := fun k ↦ by
      have h0 := (heuler (φ k)).2.2.2.2.1 0 (Nat.zero_le _)
      simpa [eulerNode] using h0
    exact tendsto_nhds_unique (hx_unif_T.tendsto_at ⟨le_rfl, hT.le⟩)
      (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
  have hx_Q : ∀ t ∈ Set.Icc 0 T, (t, x t) ∈ Q := by
    intro t ht
    obtain ⟨y, hyK, hy_eq⟩ := hx_K_traj t ht.1
    dsimp [Pi.add_apply] at hy_eq
    refine ⟨⟨ht.1, ht.2.trans hT_le⟩, mem_closedBall_iff_norm.mpr ?_⟩
    change ‖x t - x₀‖ ≤ r
    rw [← hy_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT.le]
    exact (mul_le_mul_of_nonneg_left (hK_norm y hyK) hT.le).trans hTM
  obtain ⟨v, hv_int, hx_rep⟩ := exists_bochner_density_of_euler_subseq hT
    (fun k ↦ (heuler (φ k)).2.2.1) (fun k ↦ (heuler (φ k)).2.2.2.1)
    (fun _ ht ↦ hx_unif_T.tendsto_at ht)
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t :=
    IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int (fun t ht ↦ by rw [hx0]; exact hx_rep t ht)
  have hae_lt_T : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), t ∈ Set.Icc 0 T ∧ t < T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne_T : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hne_T] with t ht_ne ht_mem using ⟨ht_mem, ht_mem.2.lt_of_ne ht_ne⟩
  refine ⟨T, x, v, hT, hx0, hv_int, fun t ht ↦ ⟨hQ_Ω (hx_Q t ht), hx_rep t ht⟩, ?_⟩
  filter_upwards [hae_deriv, hae_lt_T] with t hderiv ⟨ht_mem, ht_lt⟩
  exact ⟨hderiv, mem_setValued_of_hasDerivAt_euler_limit hT hM_pos hφ_mono husc hne hcl hconv
    (fun n j hj ↦ hQ_Ω ((heuler n).1 j hj)) (fun n ↦ (heuler n).2.2.2.1)
    (fun n ↦ (heuler n).2.2.2.2.1) (fun n ↦ (heuler n).2.2.2.2.2.1) hx_lip hx_unif_T
    ht_mem ht_lt (hQ_Ω (hx_Q t ht_mem)) hderiv⟩

/-- **Finite-dimensional Peano–Filippov–Aubin–Cellina corollary**: on a finite-dimensional real
Hilbert space `X`, local compactness of minimal-norm selections holds automatically for any upper
semicontinuous set-valued map `F` on `Ω` with nonempty, closed, convex, bounded values. -/
theorem exists_local_sol_hilbert_inclusion_of_finiteDimensional
    [FiniteDimensional ℝ X] {Ω : Set (ℝ × X)} {x₀ : X} {F : ℝ × X → Set X}
    (hΩ : IsOpen Ω)
    (hx₀ : ((0 : ℝ), x₀) ∈ Ω)
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Ω)
    (hne : ∀ p ∈ Ω, (F p).Nonempty)
    (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p))
    (hbdd : ∀ p ∈ Ω, Bornology.IsBounded (F p)) :
    ∃ (T : ℝ) (x v : ℝ → X), 0 < T ∧ x 0 = x₀ ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, (t, x t) ∈ Ω ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ F (t, x t)) :=
  exists_local_sol_hilbert_inclusion hΩ hx₀ husc hne hcl hconv
    (isLocallyCompactMinNormSelectionOn_of_usc_isBounded husc hne hcl hconv hbdd)

/-- **Autonomous Aubin–Cellina Existence Corollary in Hilbert Spaces**: if `G : X → Set X` is
upper semicontinuous at every point of a real Hilbert space `X` with nonempty, closed, convex
values and locally relatively compact minimal-norm selection
`y ↦ Optimization.metricProj (G y) 0`, then every initial state `x₀ : X` admits a local solution
on `[0, T]` (`T > 0`). -/
theorem exists_local_sol_autonomous_hilbert_inclusion
    {G : X → Set X}
    (husc : ∀ x : X, Dynamics.IsUpperSemicontinuousSetValuedAt G x)
    (hne : ∀ x : X, (G x).Nonempty)
    (hcl : ∀ x : X, IsClosed (G x))
    (hconv : ∀ x : X, Convex ℝ (G x))
    (hcomp : ∀ x : X, ∃ U ∈ 𝓝 x,
      IsCompact (closure ((fun y ↦ Optimization.metricProj (G y) 0) '' U)))
    (x₀ : X) :
    ∃ (T : ℝ) (x v : ℝ → X), 0 < T ∧ x 0 = x₀ ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ G (x t)) := by
  let F : ℝ × X → Set X := fun p ↦ G p.2
  have hF_usc : Dynamics.IsUpperSemicontinuousSetValuedOn F Set.univ := by
    rw [Dynamics.isUpperSemicontinuousSetValuedOn_iff]
    intro p _
    rw [Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff]
    intro ν hν
    obtain ⟨δ, hδ, hsub⟩ := (Dynamics.isUpperSemicontinuousSetValuedAt_iff.mp (husc p.2)) ν hν
    exact ⟨δ, hδ, fun ζ _ hdist ↦ hsub ζ.2 ((le_max_right (dist ζ.1 p.1) _).trans_lt hdist)⟩
  have hF_comp : IsLocallyCompactMinNormSelectionOn F Set.univ := by
    rw [isLocallyCompactMinNormSelectionOn_iff]
    intro p _
    obtain ⟨U, hU, hKU⟩ := hcomp p.2
    refine ⟨Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU,
      hKU.of_isClosed_subset isClosed_closure (closure_mono ?_)⟩
    rintro _ ⟨q, ⟨⟨-, hqU⟩, -⟩, rfl⟩
    exact ⟨q.2, hqU, rfl⟩
  obtain ⟨T, x, v, hT, hx0, hv, hrep, hae⟩ :=
    exists_local_sol_hilbert_inclusion isOpen_univ (Set.mem_univ ((0 : ℝ), x₀)) hF_usc
      (fun p _ ↦ hne p.2) (fun p _ ↦ hcl p.2) (fun p _ ↦ hconv p.2) hF_comp
  exact ⟨T, x, v, hT, hx0, hv, fun t ht ↦ (hrep t ht).2, hae⟩

end MainTheorem

/-! ## 4. Riesz Characterization, Hilbert Segment Witness, and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Riesz characterization for the identity singleton field**: on any real Hilbert space `X`,
the smooth convex-valued map `F (t, x) = {x}` on `Set.univ` satisfies
`ODE.IsLocallyCompactMinNormSelectionOn (fun p : ℝ × X ↦ {p.2}) Set.univ` if and only if
`FiniteDimensional ℝ X`. -/
theorem isLocallyCompactMinNormSelectionOn_singleton_snd_iff
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    IsLocallyCompactMinNormSelectionOn (fun p : ℝ × X ↦ {p.2}) Set.univ ↔
      FiniteDimensional ℝ X := by
  have hproj : ∀ q : ℝ × X, Optimization.metricProj ({q.2} : Set X) 0 = q.2 := fun q ↦
    Optimization.metricProj_mem (singleton_nonempty q.2) isClosed_singleton (convex_singleton q.2) 0
  constructor
  · intro hcomp
    obtain ⟨U, hU, hK⟩ :=
      (isLocallyCompactMinNormSelectionOn_iff.mp hcomp) ((0 : ℝ), (0 : X)) (Set.mem_univ _)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) (half_pos hρ) ?_
    refine hK.of_isClosed_subset isClosed_closedBall (subset_trans ?_ subset_closure)
    intro y hy
    have hy_lt : ‖y‖ < ρ := (mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hρ)
    refine ⟨((0 : ℝ), y), ⟨hball ?_, Set.mem_univ _⟩, hproj ((0 : ℝ), y)⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hρ, by simpa [dist_zero_right] using hy_lt⟩
  · intro _
    refine isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm fun p _ ↦ ?_
    refine ⟨ball p 1, ball_mem_nhds p one_pos, (isBounded_closedBall (x := p.2) (r := 1)).subset ?_⟩
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    dsimp only; rw [hproj]
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    exact mem_closedBall.mpr hq.2.le

/-- **Unconditional Hilbert-space compact-segment witness**: in *any* real Hilbert space `X`
(without `FiniteDimensional ℝ X`), for any vectors `v₀ w₀ x₀ : X`, the time-varying compact
convex segment field `F (t, x) = (fun c : ℝ ↦ Real.cos t • v₀ + c • w₀) '' Set.Icc 0 1` satisfies
all hypotheses of `ODE.exists_local_sol_hilbert_inclusion` on `Set.univ` and therefore admits a
local solution starting at `x₀`. -/
theorem exists_local_sol_hilbert_segment_inclusion
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (v₀ w₀ x₀ : X) :
    let F : ℝ × X → Set X := fun p ↦ (fun c : ℝ ↦ Real.cos p.1 • v₀ + c • w₀) '' Set.Icc 0 1
    IsLocallyCompactMinNormSelectionOn F Set.univ ∧
      ∃ (T : ℝ) (x v : ℝ → X), 0 < T ∧ x 0 = x₀ ∧
        IntervalIntegrable v volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ F (t, x t)) := by
  intro F
  have hne : ∀ p : ℝ × X, (F p).Nonempty := fun p ↦
    ⟨Real.cos p.1 • v₀ + (0 : ℝ) • w₀, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcl : ∀ p : ℝ × X, IsClosed (F p) := fun p ↦
    (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
  have hconv : ∀ p : ℝ × X, Convex ℝ (F p) := by
    intro p
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
    refine ⟨a * c₁ + b * c₂, (convex_Icc (0 : ℝ) 1) hc₁ hc₂ ha hb hab, ?_⟩
    dsimp only
    have hv : Real.cos p.1 • v₀ = a • (Real.cos p.1 • v₀) + b • (Real.cos p.1 • v₀) := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hv, add_smul, mul_smul, mul_smul]
    rw [smul_add, smul_add]
    abel
  have husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Set.univ := by
    rw [Dynamics.isUpperSemicontinuousSetValuedOn_iff]
    intro p _
    rw [Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff]
    intro ν hν
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.cos t • v₀) p.1 :=
      (Real.continuous_cos.continuousAt (x := p.1)).smul continuousAt_const
    obtain ⟨δ, hδ, hcos_lt⟩ := Metric.continuousAt_iff.mp hcont ν hν
    refine ⟨δ, hδ, fun ζ _ hdist y hy ↦ ?_⟩
    rcases hy with ⟨c, hc, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨Real.cos p.1 • v₀ + c • w₀, ⟨c, hc, rfl⟩, ?_⟩
    have ht_lt : dist ζ.1 p.1 < δ := (le_max_left (dist ζ.1 p.1) (dist ζ.2 p.2)).trans_lt hdist
    rw [dist_add_right]
    exact hcos_lt ht_lt
  have hcomp : IsLocallyCompactMinNormSelectionOn F Set.univ := by
    let K_box : Set X :=
      (fun ab : ℝ × ℝ ↦ ab.1 • v₀ + ab.2 • w₀) '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hK_box : IsCompact K_box :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    rw [isLocallyCompactMinNormSelectionOn_iff]
    intro _ _
    refine ⟨Set.univ, Filter.univ_mem,
      hK_box.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_box.isClosed)⟩
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨c, hc, hcq⟩ := Optimization.metricProj_mem (hne q) (hcl q) (hconv q) 0
    exact ⟨(Real.cos q.1, c), ⟨⟨Real.neg_one_le_cos q.1, Real.cos_le_one q.1⟩, hc⟩, hcq⟩
  obtain ⟨T, x, v, hT, hx0, hv, hrep, hae⟩ :=
    exists_local_sol_hilbert_inclusion isOpen_univ (Set.mem_univ ((0 : ℝ), x₀)) husc
      (fun p _ ↦ hne p) (fun p _ ↦ hcl p) (fun p _ ↦ hconv p) hcomp
  exact ⟨hcomp, T, x, v, hT, hx0, hv, fun t ht ↦ (hrep t ht).2, hae⟩

private lemma eq_zero_on_Icc_of_inward_sign_inclusion
    {T : ℝ} {x v : ℝ → ℝ} (hx0 : x 0 = 0)
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, x t = ∫ s in (0 : ℝ)..t, v s)
    (hpos : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 < x s → v s = -1)
    (hneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), x s < 0 → v s = 1) :
    ∀ t ∈ Set.Icc 0 T, x t = 0 := by
  intro t₁ ht₁
  have hT_nn : 0 ≤ T := ht₁.1.trans ht₁.2
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT_nn ⟨v, hv, fun t ht ↦ by simp [hx0, hrep t ht]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let Z : Set ℝ := {s ∈ Set.Icc 0 t₁ | 0 ≤ x s}
    have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, by simp [hx0]⟩
    have hZ_cl : IsClosed Z := isClosed_Icc.isClosed_le continuousOn_const
      (hx_cont.mono (Set.Icc_subset_Icc_right ht₁.2))
    have hZ_bdd : BddAbove Z := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    set s₀ := sSup Z
    have hs₀_mem : s₀ ∈ Z := hZ_cl.csSup_mem hZ_ne hZ_bdd
    have hs₀_lt : s₀ < t₁ := hs₀_mem.1.2.lt_of_ne fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
    have hx_neg_on : ∀ s ∈ Set.Ioc s₀ t₁, x s < 0 := fun s hs ↦ by
      by_contra hnot; push Not at hnot
      exact hs.1.not_ge (le_csSup hZ_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hnot⟩)
    have hae_one : ∀ᵐ s ∂volume, s ∈ Set.uIoc s₀ t₁ → v s = 1 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hneg
      filter_upwards [hneg] with s hs_neg hs_mem
      rw [Set.uIoc_of_le hs₀_lt.le] at hs_mem
      exact hs_neg ⟨hs₀_mem.1.1.trans hs_mem.1.le, hs_mem.2.trans ht₁.2⟩ (hx_neg_on s hs_mem)
    have h1 : IntervalIntegrable v volume 0 s₀ := hv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le hT_nn]; exact ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩))
    have h2 : IntervalIntegrable v volume s₀ t₁ := hv.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hT_nn]; exact ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩)
      (by rw [Set.uIcc_of_le hT_nn]; exact ht₁))
    have hdiff : x t₁ - x s₀ = t₁ - s₀ := by
      rw [hrep t₁ ht₁, hrep s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left,
        intervalIntegral.integral_congr_ae hae_one, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
    linarith [hs₀_mem.2]
  · let Z : Set ℝ := {s ∈ Set.Icc 0 t₁ | x s ≤ 0}
    have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, by simp [hx0]⟩
    have hZ_cl : IsClosed Z := isClosed_Icc.isClosed_le
      (hx_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) continuousOn_const
    have hZ_bdd : BddAbove Z := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    set s₀ := sSup Z
    have hs₀_mem : s₀ ∈ Z := hZ_cl.csSup_mem hZ_ne hZ_bdd
    have hs₀_lt : s₀ < t₁ := hs₀_mem.1.2.lt_of_ne fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
    have hx_pos_on : ∀ s ∈ Set.Ioc s₀ t₁, 0 < x s := fun s hs ↦ by
      by_contra hnot; push Not at hnot
      exact hs.1.not_ge (le_csSup hZ_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hnot⟩)
    have hae_neg_one : ∀ᵐ s ∂volume, s ∈ Set.uIoc s₀ t₁ → v s = -1 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hpos
      filter_upwards [hpos] with s hs_pos hs_mem
      rw [Set.uIoc_of_le hs₀_lt.le] at hs_mem
      exact hs_pos ⟨hs₀_mem.1.1.trans hs_mem.1.le, hs_mem.2.trans ht₁.2⟩ (hx_pos_on s hs_mem)
    have h1 : IntervalIntegrable v volume 0 s₀ := hv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le hT_nn]; exact ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩))
    have h2 : IntervalIntegrable v volume s₀ t₁ := hv.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hT_nn]; exact ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩)
      (by rw [Set.uIcc_of_le hT_nn]; exact ht₁))
    have hdiff : x t₁ - x s₀ = -(t₁ - s₀) := by
      rw [hrep t₁ ht₁, hrep s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left,
        intervalIntegral.integral_congr_ae hae_neg_one, intervalIntegral.integral_const,
        smul_eq_mul, mul_neg_one]
    linarith [hs₀_mem.2]

/-- **Sharpness of upper semicontinuity**: the discontinuous Signorini singleton map
`G (x : ℝ) = if 0 ≤ x then {-1} else {1}` has nonempty, compact, convex values everywhere on `ℝ`
and locally compact minimal-norm selections, violating only upper semicontinuity at `0`, and
admits *no* local absolutely continuous solution starting at `x 0 = 0`. -/
theorem not_exists_local_sol_signorini_discontinuous :
    let G : ℝ → Set ℝ := fun x ↦ if 0 ≤ x then {-1} else {1}
    (∀ x : ℝ, (G x).Nonempty ∧ IsClosed (G x) ∧ Convex ℝ (G x)) ∧
      IsLocallyCompactMinNormSelectionOn (fun p : ℝ × ℝ ↦ G p.2) Set.univ ∧
      ¬ Dynamics.IsUpperSemicontinuousSetValuedAt G 0 ∧
      ¬ ∃ (T : ℝ) (x v : ℝ → ℝ), 0 < T ∧ x 0 = 0 ∧
          IntervalIntegrable v volume 0 T ∧
          (∀ t ∈ Set.Icc 0 T, x t = 0 + ∫ s in (0 : ℝ)..t, v s) ∧
          (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ G (x t)) := by
  intro G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; dsimp [G]; split_ifs <;>
      exact ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
  · refine isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm fun _ _ ↦ ?_
    refine ⟨Set.univ, Filter.univ_mem, (isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_⟩
    rintro _ ⟨q, -, rfl⟩
    dsimp [G]
    split_ifs
    · have h := Optimization.metricProj_mem (singleton_nonempty (-1 : ℝ)) isClosed_singleton
        (convex_singleton (-1 : ℝ)) 0
      rw [mem_singleton_iff.mp h]; norm_num
    · have h := Optimization.metricProj_mem (singleton_nonempty (1 : ℝ)) isClosed_singleton
        (convex_singleton (1 : ℝ)) 0
      rw [mem_singleton_iff.mp h]; norm_num
  · intro husc
    obtain ⟨δ, hδ, hsub⟩ := (Dynamics.isUpperSemicontinuousSetValuedAt_iff.mp husc) 1 one_pos
    have hmem : (1 : ℝ) ∈ G (-(δ / 2)) := by
      have hneg : ¬ (0 : ℝ) ≤ -(δ / 2) := by linarith
      simp [G, hneg]
    have hthick : (1 : ℝ) ∈ Metric.thickening 1 ({(-1 : ℝ)} : Set ℝ) := by
      have hG0 : G 0 = {-1} := by simp [G]
      rw [← hG0]
      refine hsub (-(δ / 2)) ?_ hmem
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith), neg_neg]
      exact half_lt_self hδ
    obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp hthick
    rw [mem_singleton_iff] at hz; subst hz
    rw [Real.dist_eq] at hdist; norm_num at hdist
  · rintro ⟨T, x, v, hT, hx0, hv, hrep, hae⟩
    have hrep0 : ∀ t ∈ Set.Icc 0 T, x t = ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
      simpa using hrep t ht
    have hpos : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 < x s → v s = -1 := by
      filter_upwards [hae] with s hs hxs
      simpa [G, hxs.le] using hs.2
    have hneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), x s < 0 → v s = 1 := by
      filter_upwards [hae] with s hs hxs
      simpa [G, not_le.mpr hxs] using hs.2
    have hx_zero := eq_zero_on_Icc_of_inward_sign_inclusion hx0 hv hrep0 hpos hneg
    have hv_neg_one : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T → v s = -1 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs hs_mem
      rw [Set.uIoc_of_le hT.le] at hs_mem
      have hs_Icc := Set.Ioc_subset_Icc_self hs_mem
      have hvs := (hs hs_Icc).2
      simpa [G, hx_zero s hs_Icc] using hvs
    have hT_eq : x T = -T := by
      rw [hrep0 T ⟨hT.le, le_rfl⟩, intervalIntegral.integral_congr_ae hv_neg_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one]
    linarith [hx_zero T ⟨hT.le, le_rfl⟩]

/-- **Sharpness of convexity**: the bivalued Signorini map
`G (x : ℝ) = if x < 0 then {1} else if 0 < x then {-1} else {-1, 1}` is upper semicontinuous
everywhere on `ℝ` with nonempty, closed, bounded values and locally compact minimal-norm
selections, violating only convexity at `0`, and admits *no* local absolutely continuous solution
starting at `x 0 = 0`. -/
theorem not_exists_local_sol_bivalued_nonconvex :
    let G : ℝ → Set ℝ := fun x ↦ if x < 0 then {1} else if 0 < x then {-1} else {-1, 1}
    (∀ x : ℝ, Dynamics.IsUpperSemicontinuousSetValuedAt G x) ∧
      (∀ x : ℝ, (G x).Nonempty ∧ IsClosed (G x)) ∧
      IsLocallyCompactMinNormSelectionOn (fun p : ℝ × ℝ ↦ G p.2) Set.univ ∧
      ¬ Convex ℝ (G 0) ∧
      ¬ ∃ (T : ℝ) (x v : ℝ → ℝ), 0 < T ∧ x 0 = 0 ∧
          IntervalIntegrable v volume 0 T ∧
          (∀ t ∈ Set.Icc 0 T, x t = 0 + ∫ s in (0 : ℝ)..t, v s) ∧
          (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ G (x t)) := by
  intro G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Dynamics.isUpperSemicontinuousSetValuedAt_iff]
    intro ν hν
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · refine ⟨-x, neg_pos.mpr hx_neg, fun ζ hdist ↦ ?_⟩
      have hζ_neg : ζ < 0 := by rw [Real.dist_eq, abs_lt] at hdist; linarith
      rw [show G ζ = {1} by simp [G, hζ_neg], show G x = {1} by simp [G, hx_neg]]
      exact Metric.self_subset_thickening hν _
    · refine ⟨1, one_pos, fun ζ _ ↦ ?_⟩
      have hG0 : G 0 = {-1, 1} := by simp [G]
      rw [hG0]
      refine Subset.trans ?_ (Metric.self_subset_thickening hν _)
      dsimp [G]; split_ifs <;> intro z hz <;> simp_all
    · refine ⟨x, hx_pos, fun ζ hdist ↦ ?_⟩
      have hζ_pos : 0 < ζ := by rw [Real.dist_eq, abs_lt] at hdist; linarith
      rw [show G ζ = {-1} by simp [G, not_lt.mpr hζ_pos.le, hζ_pos],
        show G x = {-1} by simp [G, not_lt.mpr hx_pos.le, hx_pos]]
      exact Metric.self_subset_thickening hν _
  · intro x; dsimp [G]; split_ifs
    · exact ⟨singleton_nonempty 1, isClosed_singleton⟩
    · exact ⟨singleton_nonempty (-1), isClosed_singleton⟩
    · exact ⟨⟨-1, Or.inl rfl⟩, (Set.finite_insert.mpr (Set.finite_singleton 1)).isClosed⟩
  · refine isLocallyCompactMinNormSelectionOn_of_locallyBounded_minNorm fun _ _ ↦ ?_
    refine ⟨Set.univ, Filter.univ_mem, (isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_⟩
    rintro _ ⟨q, -, rfl⟩
    dsimp only
    by_cases hq_neg : q.2 < 0
    · have hm := Optimization.metricProj_mem (singleton_nonempty (1 : ℝ)) isClosed_singleton
        (convex_singleton (1 : ℝ)) 0
      rw [show G q.2 = {1} by simp [G, hq_neg], mem_singleton_iff.mp hm]
      norm_num
    · by_cases hq_pos : 0 < q.2
      · have hm := Optimization.metricProj_mem (singleton_nonempty (-1 : ℝ)) isClosed_singleton
          (convex_singleton (-1 : ℝ)) 0
        rw [show G q.2 = {-1} by simp [G, hq_neg, hq_pos], mem_singleton_iff.mp hm]
        norm_num
      · have hnc : ¬ Convex ℝ ({(-1 : ℝ), 1} : Set ℝ) := by
          intro hc
          have hmid := hc (Or.inl rfl) (Or.inr rfl) (a := 1 / 2) (b := 1 / 2)
            (by positivity) (by positivity) (by norm_num)
          norm_num at hmid
        have hm := Optimization.metricProj_of_not
          (Ω := ({(-1 : ℝ), 1} : Set ℝ)) (fun h ↦ hnc h.2.2) 0
        simp [G, hq_neg, hq_pos, hm]
  · intro hconv0
    have hG0 : G 0 = {-1, 1} := by simp [G]
    rw [hG0] at hconv0
    have hmid := hconv0 (Or.inl rfl) (Or.inr rfl) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by norm_num)
    norm_num at hmid
  · rintro ⟨T, x, v, hT, hx0, hv, hrep, hae⟩
    have hrep0 : ∀ t ∈ Set.Icc 0 T, x t = ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
      simpa using hrep t ht
    have hpos : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 < x s → v s = -1 := by
      filter_upwards [hae] with s hs hxs
      simpa [G, not_lt.mpr hxs.le, hxs] using hs.2
    have hneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), x s < 0 → v s = 1 := by
      filter_upwards [hae] with s hs hxs
      simpa [G, hxs] using hs.2
    have hx_zero := eq_zero_on_Icc_of_inward_sign_inclusion hx0 hv hrep0 hpos hneg
    have hae_Ioo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), s ∈ Set.Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      have hT_ne : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, hT_ne] with s hs0 hsT hs_mem
      exact ⟨hs_mem.1.lt_of_ne' hs0, hs_mem.2.lt_of_ne hsT⟩
    have hae_false : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), False := by
      filter_upwards [hae, hae_Ioo] with s hs hs_Ioo
      have hderiv0 : HasDerivAt x 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2) fun u hu ↦
            hx_zero u (Set.Ioo_subset_Icc_self hu))
      have hv0 : v s = 0 := hs.1.unique hderiv0
      have hxs0 : x s = 0 := hx_zero s (Set.Ioo_subset_Icc_self hs_Ioo)
      have hvs := hs.2
      rw [hv0, hxs0] at hvs
      simp [G] at hvs
    have hv_neg_one : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T → v s = -1 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_false
      filter_upwards [hae_false] with s hs hs_mem
      rw [Set.uIoc_of_le hT.le] at hs_mem
      exact False.elim (hs (Set.Ioc_subset_Icc_self hs_mem))
    have hT_eq : x T = -T := by
      rw [hrep0 T ⟨hT.le, le_rfl⟩, intervalIntegral.integral_congr_ae hv_neg_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one]
    linarith [hx_zero T ⟨hT.le, le_rfl⟩]

end WitnessesAndSharpness

end ODE
