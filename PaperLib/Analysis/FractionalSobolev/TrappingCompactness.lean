module

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.WeightedSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Trapping Potentials, Compact Embeddings, and Fractional Schrödinger Form

For a finite-dimensional real inner product space `E` (`N = Module.finrank ℝ E`) and `0 < s`, this
module develops the weighted Sobolev spaces, global compact-embedding theory, and fractional
Schrödinger bilinear form for `(-Δ)^s + V` with coercive locally bounded trapping potentials:

1. **Coercive locally bounded trapping potentials (`IsTrappingPotential`) and inhomogeneous
   weighted fractional Sobolev space (`InhomogWeightedFracSobolev`, `2 * s < N`)**:
   a.e.-strongly measurable `V ≥ 0` bounded above on balls with `Tendsto V (cobounded E) atTop`,
   finite sublevel measure, unconditional Hilbert completeness, equivalence with
   `Integrable (V * u²)`, and smooth compact-support lifts.
2. **Global compact embeddings into `L^q(E)` for `2 ≤ q < 2^*_s`**:
   weak-to-strong convergence, sequential compactness, and `IsCompactOperator` of `toLpQCLM` and
   `toL2CLM` under `Tendsto V (cobounded E) atTop`, together with Euclidean witnesses.
3. **Fractional Schrödinger form and shifted dual operators**:
   `schrodingerForm`, `schrodingerEnergy`, `rieszBilin`, `l2DualEmbed`, `shiftedSchrodingerOp`.
4. **Dimension-free inhomogeneous energy space (`InhomogFracSobolev`, all `N`)**:
   unconditional Hilbert completeness, linear isometry equivalence with
   `InhomogWeightedFracSobolev` when `2 * s < N`, global `L²` weak-to-strong convergence, and
   compact embeddings into `L^q(E)` for every `2 ≤ q < ∞` when `N ≤ 2 * s` (`[Nontrivial E]`).

## Main declarations

* `PaperLib.RealFracSobolev.IsTrappingPotential`, `measure_sublevel_lt_top`,
  `measure_one_add_sublevel_lt_top`, `isTrappingPotential_norm_sq_euclidean`,
  `not_isTrappingPotential_zero_euclidean`.
* `PaperLib.RealFracSobolev.InhomogWeightedFracSobolev`, `integrable_one_add_mul_sq_iff`,
  `mkOfIntegrablePotential`, `instCompleteSpace`, `toL2CLM`, `toLpQCLM`, `ofCompactSupport`.
* `PaperLib.RealFracSobolev.InhomogWeightedFracSobolev.tendsto_integral_sq_sub_zero_of_weak`,
  `tendsto_integral_abs_sub_rpow_zero_of_weak`, `tendsto_toLpQCLM_of_weak`,
  `exists_subseq_tendsto_toLpQCLM`, `isCompactOperator_toLpQCLM`, `isCompactOperator_toL2CLM`.
* `PaperLib.RealFracSobolev.InhomogWeightedFracSobolev.schrodingerForm`, `schrodingerEnergy`,
  `rieszBilin`, `l2DualEmbed`, `shiftedSchrodingerOp`.
* `PaperLib.RealFracSobolev.InhomogFracSobolev`, `InhomogFracSobolev.instCompleteSpace`,
  `InhomogFracSobolev.toFracSobolevCLM`, `InhomogFracSobolev.toL2CLM`,
  `InhomogFracSobolev.equivInhomogWeightedFracSobolev`,
  `InhomogFracSobolev.exists_weak_tendsto_subseq`,
  `InhomogFracSobolev.tendsto_integral_sq_sub_zero_of_weak`,
  `InhomogFracSobolev.toLpQCLMOfFinrankLe`,
  `InhomogFracSobolev.tendsto_toLpQCLMOfFinrankLe_of_weak`,
  `InhomogFracSobolev.exists_subseq_tendsto_toLpQCLMOfFinrankLe`,
  `InhomogFracSobolev.isCompactOperator_toLpQCLMOfFinrankLe`.
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Part 1: Coercive Locally Bounded Trapping Potentials -/

section TrappingPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A potential `V : E → ℝ` is a *coercive locally bounded trapping potential* if it is
a.e.-strongly measurable, nonnegative everywhere, bounded above on every ball `Metric.ball 0 R`,
and satisfies `V(x) → +∞` as `‖x‖ → ∞` (`Tendsto V (Bornology.cobounded E) atTop`). -/
def IsTrappingPotential (V : E → ℝ) : Prop :=
  AEStronglyMeasurable V volume ∧ (∀ x : E, 0 ≤ V x) ∧
    (∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) ∧ Tendsto V (cobounded E) atTop

/-- Definitional characterization of `IsTrappingPotential`. -/
theorem isTrappingPotential_def (V : E → ℝ) :
    IsTrappingPotential V ↔
      AEStronglyMeasurable V volume ∧ (∀ x : E, 0 ≤ V x) ∧
        (∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) ∧ Tendsto V (cobounded E) atTop := Iff.rfl

@[simp, grind =]
theorem isTrappingPotential_iff {V : E → ℝ} :
    IsTrappingPotential V ↔
      AEStronglyMeasurable V volume ∧ (∀ x : E, 0 ≤ V x) ∧
        (∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) ∧ Tendsto V (cobounded E) atTop := Iff.rfl

namespace IsTrappingPotential

variable {V : E → ℝ}

/-- A trapping potential is a.e.-strongly measurable. -/
theorem aestronglyMeasurable (hV : IsTrappingPotential V) : AEStronglyMeasurable V volume := hV.1

/-- A trapping potential is pointwise nonnegative. -/
theorem nonneg (hV : IsTrappingPotential V) (x : E) : 0 ≤ V x := hV.2.1 x

/-- A trapping potential is bounded above on every open ball around the origin. -/
theorem bddAbove_ball (hV : IsTrappingPotential V) (R : ℝ) :
    BddAbove (V '' ball (0 : E) R) := hV.2.2.1 R

/-- A trapping potential diverges to `+∞` along `cobounded E`. -/
theorem tendsto_cobounded (hV : IsTrappingPotential V) :
    Tendsto V (cobounded E) atTop := hV.2.2.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every sublevel set `{x : E | V x ≤ M}` of a coercive potential is bounded. -/
theorem isBounded_sublevel (hV_coerc : Tendsto V (cobounded E) atTop) (M : ℝ) :
    IsBounded {x : E | V x ≤ M} := by
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
    (hV_coerc.eventually (eventually_gt_atTop M))
  refine (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_
  by_contra hnot; exact (not_lt_of_ge hx) (hR hnot)

/-- Every sublevel set `{x : E | V x ≤ M}` of a trapping potential has finite Lebesgue measure. -/
theorem measure_sublevel_lt_top (hV : IsTrappingPotential V) (M : ℝ) :
    volume {x : E | V x ≤ M} < ⊤ :=
  (isBounded_sublevel hV.tendsto_cobounded M).measure_lt_top

/-- Every shifted sublevel set `{x : E | 1 + V x ≤ M}` of a trapping potential has finite
Lebesgue measure. -/
theorem measure_one_add_sublevel_lt_top (hV : IsTrappingPotential V) (M : ℝ) :
    volume {x : E | 1 + V x ≤ M} < ⊤ := by
  have hsub : {x : E | 1 + V x ≤ M} ⊆ {x : E | V x ≤ M - 1} := fun x hx ↦ by
    change V x ≤ M - 1; change 1 + V x ≤ M at hx; linarith
  exact (measure_mono hsub).trans_lt (hV.measure_sublevel_lt_top (M - 1))

end IsTrappingPotential

/-- Positive witness: `x ↦ ‖x‖ ^ 2` is a trapping potential on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTrappingPotential_norm_sq_euclidean :
    IsTrappingPotential (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, fun _ ↦ sq_nonneg _,
    fun R ↦ ⟨(max R 0) ^ 2, ?_⟩, (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop⟩
  rintro _ ⟨x, hx, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg x) ((mem_ball_zero_iff.mp hx).le.trans (le_max_left R 0)) 2

/-- Negative witness: the zero potential on `EuclideanSpace ℝ (Fin 2)` is not trapping. -/
theorem not_isTrappingPotential_zero_euclidean :
    ¬ IsTrappingPotential (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall
    (0 : EuclideanSpace ℝ (Fin 2))).eventually_iff.mp
      (h.tendsto_cobounded.eventually (eventually_ge_atTop 1))
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max R 0 + 1)
  have he_norm : ‖e‖ = max R 0 + 1 := by
    simp [e, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
  have he : e ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ := by
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, he_norm, not_le]
    linarith [le_max_left R 0]
  linarith [hR he]

end TrappingPotential

/-! ### Part 2: Inhomogeneous Weighted Fractional Sobolev Space & Compact Embeddings -/

section InhomogSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inhomogeneous weighted fractional Sobolev Hilbert space `ℋ = H^s_{1 + V}(E)` equipped with
the inner product `⟪u, v⟫_ℝ = fracDirichletForm u v + ∫ (1 + V x) u(x) v(x) dx`. -/
abbrev InhomogWeightedFracSobolev {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) :=
  WeightedFracSobolev hs hN (hV_meas.const_add 1)
    (fun x ↦ by linarith [hV_nn x] : ∀ x, 0 ≤ 1 + V x) zero_lt_one

namespace InhomogWeightedFracSobolev

section BasicAndCompactness

variable {s : ℝ} {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
  {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x}

/-- Membership in `InhomogWeightedFracSobolev` is equivalent to `Integrable (V * u²)`. -/
theorem integrable_one_add_mul_sq_iff (u : RealFracSobolev E s) :
    Integrable (fun x : E ↦ (1 + V x) * (u.toLp x) ^ 2) volume ↔
      Integrable (fun x : E ↦ V x * (u.toLp x) ^ 2) volume := by
  have hsq : Integrable (fun x : E ↦ (u.toLp x) ^ 2) volume := (Lp.memLp u.toLp).integrable_sq
  refine ⟨fun h ↦ (h.sub hsq).congr (.of_forall fun x ↦ ?_),
    fun h ↦ (hsq.add h).congr (.of_forall fun x ↦ ?_)⟩
  · change (1 + V x) * (u.toLp x) ^ 2 - (u.toLp x) ^ 2 = V x * (u.toLp x) ^ 2; ring
  · change (u.toLp x) ^ 2 + V x * (u.toLp x) ^ 2 = (1 + V x) * (u.toLp x) ^ 2; ring

/-- Construct an element of `InhomogWeightedFracSobolev` from `u : RealFracSobolev E s` and
integrability of `x ↦ V x * (u.toLp x) ^ 2`. -/
def mkOfIntegrablePotential (u : RealFracSobolev E s)
    (hu : Integrable (fun x : E ↦ V x * (u.toLp x) ^ 2) volume) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn :=
  ⟨u, (integrable_one_add_mul_sq_iff u).mpr hu⟩

@[simp]
theorem toFracSobolev_mkOfIntegrablePotential (u : RealFracSobolev E s)
    (hu : Integrable (fun x : E ↦ V x * (u.toLp x) ^ 2) volume) :
    (mkOfIntegrablePotential (hs := hs) (hN := hN) (hV_meas := hV_meas) (hV_nn := hV_nn)
      u hu).toFracSobolev = u := by rfl

/-- The potential quadratic density `x ↦ V x * (u x) ^ 2` is integrable. -/
theorem integrable_potential_sq (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    Integrable (fun x : E ↦ V x * (u.toFracSobolev.toLp x) ^ 2) volume :=
  (integrable_one_add_mul_sq_iff u.toFracSobolev).mp u.integrable_potential_mul_sq

private theorem integrable_lp_mul (f g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ f x * g x) volume :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr
    (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- The bilinear potential density `x ↦ V x * u x * v x` is integrable. -/
theorem integrable_potential_mul (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    Integrable (fun x : E ↦ V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume := by
  refine ((WeightedFracSobolev.integrable_weightedPotential u v).sub
    (integrable_lp_mul u.toFracSobolev.toLp v.toFracSobolev.toLp)).congr (.of_forall fun x ↦ ?_)
  change (1 + V x) * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x -
    u.toFracSobolev.toLp x * v.toFracSobolev.toLp x =
    V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x; ring

/-- The sublevel `{x | 1 + V x ≤ 1 / 2}` is empty (hence has finite measure) whenever `0 ≤ V`. -/
theorem exists_one_add_sublevel_lt_top (hV_nn : ∀ x : E, 0 ≤ V x) :
    ∃ M > 0, volume {x : E | 1 + V x ≤ M} < ⊤ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hemp : {x : E | 1 + V x ≤ 1 / 2} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    linarith [hV_nn x]
  rw [hemp, measure_empty]; exact ENNReal.zero_lt_top

/-- `InhomogWeightedFracSobolev` is unconditionally a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :=
  WeightedFracSobolev.completeSpace_of_finite_sublevel hs hN (hV_meas.const_add 1)
    (fun x ↦ by linarith [hV_nn x]) zero_lt_one (exists_one_add_sublevel_lt_top hV_nn)

/-- Explicit inner-product splitting in `InhomogWeightedFracSobolev`. -/
theorem inner_eq_split (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ⟪u, v⟫_ℝ = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
      (∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) +
      ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := by
  rw [WeightedFracSobolev.inner_eq, one_mul, WeightedFracSobolev.weightedPotentialForm_def,
    L2.inner_def]
  have hsplit : (∫ x : E, (1 + V x) * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) =
      (∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) +
        ∫ x : E, u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
    rw [← integral_add (integrable_potential_mul u v)
      (integrable_lp_mul u.toFracSobolev.toLp v.toFracSobolev.toLp)]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hL2 : (∫ x : E, ⟪u.toFracSobolev.toLp x, v.toFracSobolev.toLp x⟫_ℝ) =
      ∫ x : E, u.toFracSobolev.toLp x * v.toFracSobolev.toLp x :=
    integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  rw [hsplit, hL2]; ring

/-- Explicit norm-squared splitting in `InhomogWeightedFracSobolev`. -/
theorem norm_sq_eq_split (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖u‖ ^ 2 = u.toFracSobolev.fracSeminormSq +
      (∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2) + ‖u.toFracSobolev.toLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_split, ← fracSeminormSq_def,
    real_inner_self_eq_norm_sq]
  congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- `‖u.toFracSobolev‖ ≤ ‖u‖` for `u : InhomogWeightedFracSobolev`. -/
theorem norm_toFracSobolev_le (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖u.toFracSobolev‖ ≤ ‖u‖ := by
  have hpot_nn : 0 ≤ ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _)
  exact le_of_sq_le_sq (by rw [RealFracSobolev.norm_sq_eq, norm_sq_eq_split]; linarith)
    (norm_nonneg u)

/-- `‖u.toLp‖ ≤ ‖u‖` for `u : InhomogWeightedFracSobolev`. -/
theorem norm_toLp_le (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖u.toFracSobolev.toLp‖ ≤ ‖u‖ :=
  (RealFracSobolev.norm_toLp_le u.toFracSobolev).trans (norm_toFracSobolev_le u)

/-- The potential integral `∫ V x * (u x)²` is bounded by `‖u‖²`. -/
theorem potential_sq_le_norm_sq (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    (∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_split]
  linarith [fracSeminormSq_nonneg u.toFracSobolev, sq_nonneg ‖u.toFracSobolev.toLp‖]

/-- Contractive continuous linear embedding `InhomogWeightedFracSobolev →L[ℝ] Lp ℝ 2 volume`. -/
def toL2CLM (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toFracSobolev.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by change ‖u.toFracSobolev.toLp‖ ≤ 1 * ‖u‖; rw [one_mul]; exact norm_toLp_le u)

@[simp]
theorem toL2CLM_apply (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    toL2CLM hs hN hV_meas hV_nn u = u.toFracSobolev.toLp := by rfl

/-- The `L²` embedding `toL2CLM` is injective. -/
theorem toL2CLM_injective :
    Function.Injective (toL2CLM (E := E) hs hN hV_meas hV_nn) := fun _ _ h ↦
  WeightedFracSobolev.toFracSobolev_injective (RealFracSobolev.toLp_injective h)

/-- Continuous real-linear Sobolev embedding
`InhomogWeightedFracSobolev →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` for `2 ≤ q ≤ critExp E s`. -/
def toLpQCLM (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)] :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  WeightedFracSobolev.toLpQCLM hs hN (hV_meas.const_add 1)
    (fun x ↦ by linarith [hV_nn x]) zero_lt_one hq2 hqr (exists_one_add_sublevel_lt_top hV_nn)

/-- `InhomogWeightedFracSobolev.toLpQCLM` agrees with `WeightedFracSobolev.toLpQCLM` for any
finite-sublevel witness `hsub`. -/
theorem weightedToLpQCLM_eq {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (hsub : ∃ M > 0, volume {x : E | 1 + V x ≤ M} < ⊤) :
    WeightedFracSobolev.toLpQCLM hs hN (hV_meas.const_add 1)
      (fun x ↦ by linarith [hV_nn x]) zero_lt_one hq2 hqr hsub =
      toLpQCLM hs hN hV_meas hV_nn hq2 hqr := by
  ext1 u; rw [WeightedFracSobolev.toLpQCLM_apply, toLpQCLM, WeightedFracSobolev.toLpQCLM_apply]

@[simp]
theorem toLpQCLM_apply {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    toLpQCLM hs hN hV_meas hV_nn hq2 hqr u =
      RealFracSobolev.toLpQCLM hs hN hq2 hqr u.toFracSobolev := by
  rw [toLpQCLM, WeightedFracSobolev.toLpQCLM_apply]

/-- `toLpQCLM u` agrees almost everywhere with `u.toFracSobolev.toLp`. -/
theorem toLpQCLM_ae {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    (toLpQCLM hs hN hV_meas hV_nn hq2 hqr u : E → ℝ) =ᵐ[volume] u.toFracSobolev.toLp := by
  rw [toLpQCLM_apply]; exact RealFracSobolev.toLpQCLM_ae hs hN hq2 hqr u.toFracSobolev

/-- Pointwise absolute value in `InhomogWeightedFracSobolev` for `0 < s < 1`. -/
def abs (hs₁ : s < 1) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn :=
  mkOfIntegrablePotential (TauCeti.RealFracSobolev.abs hs hs₁ u.toFracSobolev) <| by
    refine (integrable_potential_sq u).congr ?_
    filter_upwards [TauCeti.RealFracSobolev.abs_toLp_ae hs hs₁ u.toFracSobolev] with x hx
    rw [hx, sq_abs]

@[simp]
theorem toFracSobolev_abs (hs₁ : s < 1) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    (abs hs₁ u).toFracSobolev = TauCeti.RealFracSobolev.abs hs hs₁ u.toFracSobolev := by rfl

/-- The `L²` representative of `abs hs₁ u` agrees a.e. with `x ↦ |u x|`. -/
theorem abs_toLp_ae (hs₁ : s < 1) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    (abs hs₁ u).toFracSobolev.toLp =ᵐ[volume] fun x : E ↦ |u.toFracSobolev.toLp x| :=
  TauCeti.RealFracSobolev.abs_toLp_ae hs hs₁ u.toFracSobolev

/-- Pointwise absolute value preserves the `L²` norm. -/
theorem norm_toL2_abs (hs₁ : s < 1) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖toL2CLM hs hN hV_meas hV_nn (abs hs₁ u)‖ = ‖toL2CLM hs hN hV_meas hV_nn u‖ :=
  TauCeti.RealFracSobolev.norm_toLp_abs hs hs₁ u.toFracSobolev

/-- Every smooth compactly supported function lifts into `InhomogWeightedFracSobolev` whenever
`V` is bounded above on every ball. -/
def ofCompactSupport (hV_loc : ∀ R : ℝ, BddAbove (V '' ball (0 : E) R))
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn :=
  mkOfIntegrablePotential (RealFracSobolev.ofCompactSupport hf hc) <| by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
    obtain ⟨M, hM⟩ := hV_loc R
    have hf2 : Integrable (fun x : E ↦ max M 0 * (f x) ^ 2) volume :=
      ((hf.continuous.pow 2).integrable_of_hasCompactSupport
        (hc.comp_left (zero_pow two_ne_zero))).const_mul (max M 0)
    refine hf2.mono' (hV_meas.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
    filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (s := s) hf hc] with x hx
    rw [hx, Real.norm_of_nonneg (mul_nonneg (hV_nn x) (sq_nonneg _))]
    by_cases hfx : f x = 0
    · simp [hfx]
    · exact mul_le_mul_of_nonneg_right
        ((hM ⟨x, hR (subset_tsupport f hfx), rfl⟩).trans (le_max_left M 0)) (sq_nonneg _)

@[simp]
theorem toFracSobolev_ofCompactSupport (hV_loc : ∀ R : ℝ, BddAbove (V '' ball (0 : E) R))
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    (ofCompactSupport (hs := hs) (hN := hN) (hV_meas := hV_meas) (hV_nn := hV_nn)
      hV_loc hf hc).toFracSobolev = RealFracSobolev.ofCompactSupport hf hc := by rfl

/-- When `V` is locally bounded on balls, there exist two nonzero `L²`-orthogonal elements in
`InhomogWeightedFracSobolev` supported on disjoint balls. -/
theorem exists_two_orthogonal_in_l2 (hV_loc : ∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) :
    ∃ u₁ u₂ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ⟪toL2CLM hs hN hV_meas hV_nn u₁, toL2CLM hs hN hV_meas hV_nn u₂⟫_ℝ = 0 := by
  have hN_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
  have : Nontrivial E := Module.finrank_pos_iff.mp hN_pos
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  set e : E := ‖x₀‖⁻¹ • x₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let b₁ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump ((3 : ℝ) • e) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u₁ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn :=
    ofCompactSupport hV_loc b₁.contDiff b₁.hasCompactSupport
  let u₂ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn :=
    ofCompactSupport hV_loc b₂.contDiff b₂.hasCompactSupport
  have hae₁ : u₁.toFracSobolev.toLp =ᵐ[volume] b₁ :=
    RealFracSobolev.ofCompactSupport_toLp_ae b₁.contDiff b₁.hasCompactSupport
  have hae₂ : u₂.toFracSobolev.toLp =ᵐ[volume] b₂ :=
    RealFracSobolev.ofCompactSupport_toLp_ae b₂.contDiff b₂.hasCompactSupport
  have hne : ∀ (c : E) (b : ContDiffBump c) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn),
      b.rIn = 1 / 2 → (u.toFracSobolev.toLp =ᵐ[volume] b) → u ≠ 0 := by
    intro c b u hrIn hae h0
    have hzero : ∀ᵐ x ∂volume, x ∉ ball c (1 / 2) := by
      filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hbx hz hxB
      have hb1 : b x = 1 := b.one_of_mem_closedBall (hrIn ▸ ball_subset_closedBall hxB)
      have hu0 : u.toFracSobolev.toLp x = 0 := by
        rw [h0, WeightedFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hz,
          Pi.zero_apply]
      linarith
    exact (measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      (by have h := ae_iff.mp hzero; simp only [not_not] at h; exact h)
  refine ⟨u₁, u₂, hne 0 b₁ u₁ rfl hae₁, hne ((3 : ℝ) • e) b₂ u₂ rfl hae₂, ?_⟩
  rw [toL2CLM_apply, toL2CLM_apply, L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  rw [RCLike.inner_apply, conj_trivial, hx₁, hx₂]
  by_cases h1 : x ∈ ball (0 : E) 1
  · have h2 : x ∉ ball ((3 : ℝ) • e) 1 := fun hmem ↦ by
      have hd1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using h1
      have hd2 : ‖x - (3 : ℝ) • e‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hmem
      have htri : ‖(3 : ℝ) • e‖ ≤ ‖x‖ + ‖(3 : ℝ) • e - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x ((3 : ℝ) • e - x)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one, norm_sub_rev] at htri
      linarith
    simp [Function.notMem_support.mp (by rwa [b₂.support_eq])]
  · simp [Function.notMem_support.mp (by rwa [b₁.support_eq])]

/-- Whenever `V` is locally bounded on balls, `toL2CLM ≠ 0`. -/
theorem toL2CLM_ne_zero (hV_loc : ∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) :
    toL2CLM hs hN hV_meas hV_nn ≠ 0 := by
  obtain ⟨u₁, -, hu₁, -⟩ :=
    exists_two_orthogonal_in_l2 (hs := hs) (hN := hN) (hV_meas := hV_meas) (hV_nn := hV_nn) hV_loc
  exact fun h0 ↦ hu₁ (toL2CLM_injective (by simp [DFunLike.congr_fun h0 u₁]))

/-- Whenever `V` is locally bounded on balls, `InhomogWeightedFracSobolev` has rank > `1`. -/
theorem one_lt_rank (hV_loc : ∀ R : ℝ, BddAbove (V '' ball (0 : E) R)) :
    1 < Module.rank ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, horth⟩ :=
    exists_two_orthogonal_in_l2 (hs := hs) (hN := hN) (hV_meas := hV_meas) (hV_nn := hV_nn) hV_loc
  let J := toL2CLM hs hN hV_meas hV_nn
  have hJu₁ : J u₁ ≠ 0 := fun h ↦ hu₁ (toL2CLM_injective (h.trans J.map_zero.symm))
  have hJu₂ : J u₂ ≠ 0 := fun h ↦ hu₂ (toL2CLM_injective (h.trans J.map_zero.symm))
  have hpair : Pairwise (fun i j : Fin 2 ↦ ⟪![J u₁, J u₂] i, ![J u₁, J u₂] j⟫_ℝ = 0) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact horth | (rw [real_inner_comm]; exact horth)
  have hli_J : LinearIndependent ℝ ![J u₁, J u₂] :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ by fin_cases i <;> assumption) hpair
  have hli : LinearIndependent ℝ ![u₁, u₂] :=
    LinearIndependent.of_comp J.toLinearMap (by convert hli_J using 1; ext i; fin_cases i <;> rfl)
  exact lt_of_lt_of_le (by norm_num : (1 : Cardinal) < 2) (by simpa using hli.cardinal_lift_le_rank)

/-! ### Global Subcritical `L^q` Compactness under Coercive Trapping Potentials -/

private theorem norm_toLpQCLM_rpow_eq_integral {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖toLpQCLM hs hN hV_meas hV_nn hq2 hqr u‖ ^ q = ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  set g := toLpQCLM hs hN hV_meas hV_nn hq2 hqr u
  have hint_g : Integrable (fun x : E ↦ |g x| ^ q) volume := by
    simpa only [hq_to, Real.norm_eq_abs] using
      (Lp.memLp g).integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have heq_enn : eLpNorm g (ENNReal.ofReal q) volume ^ q =
      ∫⁻ x : E, ENNReal.ofReal (|g x| ^ q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable g), hq_to, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (_root_.abs_nonneg _) hq_pos.le]
  rw [Lp.norm_def, ENNReal.toReal_rpow, heq_enn,
    ← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  exact integral_congr_ae ((toLpQCLM_ae hq2 hqr u).mono fun _ hx ↦ congrArg (|·| ^ q) hx)

private theorem tendsto_integral_sq_sub_zero_of_trapping
    {s : ℝ} (hs : 0 < s) {V : E → ℝ} (hV_nn : ∀ x, 0 ≤ V x)
    (hV_coerc : Tendsto V (cobounded E) atTop)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw_frac : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀)))
    {B : ℝ} (hpot_int : ∀ n, Integrable (fun x : E ↦ V x * ((u n - u₀).toLp x) ^ 2) volume)
    (hpot_bdd : ∀ n, (∫ x : E, V x * ((u n - u₀).toLp x) ^ 2) ≤ B ^ 2) :
    Tendsto (fun n ↦ ∫ x : E, ((u n).toLp x - u₀.toLp x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set M : ℝ := 2 * B ^ 2 / ε + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨R₀, -, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
    (hV_coerc.eventually (eventually_ge_atTop M))
  set R : ℝ := max R₀ 0 + 1
  have hR_compl : ∀ x ∉ ball (0 : E) R, M ≤ V x := fun x hx ↦ hR₀ <| by
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    simp only [mem_ball, dist_zero_right, not_lt] at hx; linarith [le_max_left R₀ 0]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (RealFracSobolev.tendsto_setIntegral_sq_sub_zero_of_weak hs R hw_frac) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set d : E → ℝ := fun x ↦ (u n).toLp x - u₀.toLp x
  have hd_ae : ((u n - u₀).toLp : E → ℝ) =ᵐ[volume] d := by
    filter_upwards [Lp.coeFn_sub (u n).toLp u₀.toLp] with x hx
    rw [RealFracSobolev.toLp_sub, hx, Pi.sub_apply]
  have hint_d : Integrable (fun x ↦ (d x) ^ 2) volume :=
    (Lp.memLp (u n - u₀).toLp).integrable_sq.congr (hd_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  have hnear : (∫ x in ball (0 : E) R, (d x) ^ 2) < ε / 2 := by
    have hnn : 0 ≤ ∫ x in ball (0 : E) R, (d x) ^ 2 :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have hdist : dist (∫ x in ball (0 : E) R, (d x) ^ 2) 0 < ε / 2 := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  have hfar : (∫ x in (ball (0 : E) R)ᶜ, (d x) ^ 2) < ε / 2 := by
    have hint_V : Integrable (fun x : E ↦ V x * (d x) ^ 2) volume :=
      (hpot_int n).congr (hd_ae.mono fun x hx ↦ congrArg (fun t ↦ V x * t ^ 2) hx)
    have hM_int : M * (∫ x in (ball (0 : E) R)ᶜ, (d x) ^ 2) ≤ B ^ 2 := by
      rw [← integral_const_mul]
      calc (∫ x in (ball (0 : E) R)ᶜ, M * (d x) ^ 2)
          ≤ ∫ x in (ball (0 : E) R)ᶜ, V x * (d x) ^ 2 :=
            setIntegral_mono_on (hint_d.integrableOn.const_mul M) hint_V.integrableOn
              isOpen_ball.measurableSet.compl fun x hx ↦
                mul_le_mul_of_nonneg_right (hR_compl x hx) (sq_nonneg _)
        _ ≤ ∫ x : E, V x * (d x) ^ 2 :=
            setIntegral_le_integral hint_V (.of_forall fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _))
        _ = ∫ x : E, V x * ((u n - u₀).toLp x) ^ 2 :=
            integral_congr_ae (hd_ae.symm.mono fun x hx ↦ congrArg (fun t ↦ V x * t ^ 2) hx)
        _ ≤ B ^ 2 := hpot_bdd n
    have hlt : B ^ 2 / M < ε / 2 := by
      rw [div_lt_div_iff₀ hM_pos zero_lt_two]
      have hMeq : M * ε = 2 * B ^ 2 + ε := by simp only [M]; field_simp [hε.ne']
      linarith
    exact ((le_div_iff₀' hM_pos).mpr hM_int).trans_lt hlt
  have hnn : 0 ≤ ∫ x : E, (d x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn,
    ← integral_add_compl isOpen_ball.measurableSet hint_d]; linarith

private theorem exists_weak_subseq_unit_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} (hu : ∀ n, u n ∈ closedBall (0 : H) 1) :
    ∃ (u₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H u₀)) := by
  have hcmp : IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) 1) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 1
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun n ↦ toWeakSpace ℝ H (u n)) (fun n ↦ ⟨u n, hu n, rfl⟩)
  exact ⟨u₀, φ, hφ, hlim⟩

private theorem isCompactOperator_of_weak_to_strong_hilbert {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : H →L[ℝ] F}
    (hJ : ∀ {u : ℕ → H} {u₀ : H},
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
      Tendsto (fun n ↦ J (u n)) atTop (𝓝 (J u₀))) : IsCompactOperator J := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr ?_
  have hw_closed : IsClosed (toWeakSpace ℝ H '' closedBall (0 : H) 1) := by
    have hc := (convex_closedBall (0 : H) 1).toWeakSpace_closure ℝ
    rw [isClosed_closedBall.closure_eq] at hc; rw [hc]; exact isClosed_closure
  have hclosed : IsClosed ((J : _ → _) '' closedBall 0 1) := by
    refine IsSeqClosed.isClosed fun y y₀ hy hlim ↦ ?_
    choose u hu_ball huy using hy
    obtain ⟨u₀, φ, hφ, hu_weak⟩ := exists_weak_subseq_unit_ball hu_ball
    have heq : J u₀ = y₀ := tendsto_nhds_unique (hJ hu_weak)
      ((hlim.comp hφ.tendsto_atTop).congr fun k ↦ (huy (φ k)).symm)
    obtain ⟨w, hw_mem, hw_eq⟩ := hw_closed.mem_of_tendsto hu_weak
      (.of_forall fun k ↦ mem_image_of_mem _ (hu_ball (φ k)))
    exact ⟨u₀, ((toWeakSpace ℝ _).injective hw_eq) ▸ hw_mem, heq⟩
  change IsCompact (closure ((J : _ → _) '' closedBall 0 1))
  rw [hclosed.closure_eq]; refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hy' := hy; choose u hu_ball huy using hy'
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := exists_weak_subseq_unit_ball hu_ball
  have hJu : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (J u₀)) := (hJ hu_weak).congr fun k ↦ huy (φ k)
  exact ⟨J u₀, hclosed.mem_of_tendsto hJu (.of_forall fun k ↦ hy (φ k)), φ, hφ, hJu⟩

private theorem l2_sub_norm_sq_eq_integral {s : ℝ}
    {u u₀ : RealFracSobolev E s} (h_eq : (u - u₀).toLp = u.toLp - u₀.toLp) :
    (eLpNorm (u - u₀).toLp 2 (volume : Measure E)).toReal ^ (2 : ℝ) =
      ∫ x : E, (u.toLp x - u₀.toLp x) ^ 2 := by
  have hsq : ‖(u - u₀).toLp‖ ^ 2 = ∫ x : E, (u.toLp x - u₀.toLp x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u.toLp u₀.toLp] with x hx
    simp only [h_eq, hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
  rw [← hsq, Lp.norm_def, Real.rpow_two]

private theorem tendsto_eLpNorm_of_L2_and_bdd {s : ℝ}
    {q r K : ℝ} (hq2 : 2 ≤ q) (hqr : q < r) (hr2 : 2 < r) (hK_pos : 0 < K)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (h_sub : ∀ n, (u n - u₀).toLp = (u n).toLp - u₀.toLp)
    (hw_L2 : Tendsto (fun n ↦ ∫ x : E, ((u n).toLp x - u₀.toLp x) ^ 2) atTop (𝓝 0))
    (hbdd_r : ∀ n, eLpNorm (u n - u₀).toLp (ENNReal.ofReal r) volume ≤ ENNReal.ofReal K) :
    Tendsto (fun n ↦ (eLpNorm (u n - u₀).toLp (ENNReal.ofReal q) volume).toReal)
      atTop (𝓝 0) := by
  set θ : ℝ := (q⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)
  have h0 := eLpNorm_interp_le (f := (0 : E → ℝ)) (μ := (volume : Measure E)) hq2 hqr.le hr2
  have hθ_pos : 0 < θ := h0.2.2.1 hqr
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr h0.2.1
  have hle : ∀ n : ℕ, (eLpNorm (u n - u₀).toLp (ENNReal.ofReal q) volume).toReal ≤
      (∫ x : E, ((u n).toLp x - u₀.toLp x) ^ 2) ^ (θ / 2) * K ^ (1 - θ) := fun n ↦ by
    set w := u n - u₀
    have hinterp := eLpNorm_interp_le (f := w.toLp) (μ := (volume : Measure E)) hq2 hqr.le hr2
    have hprod : eLpNorm w.toLp (ENNReal.ofReal q) volume ≤
        eLpNorm w.toLp 2 volume ^ θ * ENNReal.ofReal K ^ (1 - θ) :=
      hinterp.2.2.2.trans (by gcongr; exact hbdd_r n)
    have htop : eLpNorm w.toLp 2 volume ^ θ * ENNReal.ofReal K ^ (1 - θ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ_pos.le (Lp.eLpNorm_ne_top w.toLp))
        (ENNReal.rpow_ne_top_of_nonneg h1mθ ENNReal.ofReal_ne_top)
    have hreal : (eLpNorm w.toLp (ENNReal.ofReal q) volume).toReal ≤
        (eLpNorm w.toLp 2 volume).toReal ^ θ * K ^ (1 - θ) := by
      have h := ENNReal.toReal_mono htop hprod
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hK_pos.le] at h
    rw [← l2_sub_norm_sq_eq_integral (h_sub n), ← Real.rpow_mul ENNReal.toReal_nonneg]
    exact hreal.trans_eq (by congr 2; ring)
  have h1 : Tendsto (fun n ↦
      (∫ x : E, ((u n).toLp x - u₀.toLp x) ^ 2) ^ (θ / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (half_pos hθ_pos).ne'] using
      (Real.continuous_rpow_const (half_pos hθ_pos).le).continuousAt.tendsto.comp hw_L2
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle
    (by simpa only [zero_mul] using h1.mul_const (K ^ (1 - θ)))

/-- **Weak-to-strong convergence in `L²(E)` under coercive trapping**. -/
theorem tendsto_integral_sq_sub_zero_of_weak (hV_coerc : Tendsto V (cobounded E) atTop)
    {u : ℕ → InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    {u₀ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ((u n).toFracSobolev.toLp x - u₀.toFracSobolev.toLp x) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  exact tendsto_integral_sq_sub_zero_of_trapping hs hV_nn hV_coerc
    (WeightedFracSobolev.tendsto_weak_toFracSobolev (exists_one_add_sublevel_lt_top hV_nn) hw)
    (B := max (B₀ + ‖u₀‖) 1) (fun n ↦ integrable_potential_sq (u n - u₀))
    fun n ↦ (potential_sq_le_norm_sq (u n - u₀)).trans <|
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (u n) u₀).trans
        ((add_le_add_left (hB₀ (u n) (mem_range_self n)) ‖u₀‖).trans (le_max_left _ _))) 2

/-- **Weak-to-strong convergence of `toLpQCLM` (`2 ≤ q < 2^*_s`)** under
`Tendsto V (cobounded E) atTop`. -/
theorem tendsto_toLpQCLM_of_weak (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    {u₀ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le (u n)) atTop
      (𝓝 (toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le u₀)) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C_crit, hCc_pos, hCc⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  set K : ℝ := max (C_crit * (B₀ + ‖u₀‖)) 1
  have hnorm : Tendsto (fun n ↦ (eLpNorm ((u n).toFracSobolev - u₀.toFracSobolev).toLp
      (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_L2_and_bdd (K := K) hq2 hqr (two_lt_critExp hs hN)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (fun _ ↦ rfl)
      (tendsto_integral_sq_sub_zero_of_weak hV_coerc hw) fun n ↦ ?_
    rw [← critExpENN_def]; refine (hCc _).trans ?_; rw [← ENNReal.ofReal_mul hCc_pos.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((norm_toFracSobolev_le (u n - u₀)).trans ((norm_sub_le (u n) u₀).trans
        (add_le_add_left (hB₀ (u n) (mem_range_self n)) ‖u₀‖))) hCc_pos.le).trans
      (le_max_left _ _))
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine hnorm.congr fun n ↦ ?_
  rw [← map_sub, Lp.norm_def, eLpNorm_congr_ae (toLpQCLM_ae hq2 hqr.le (u n - u₀))]; rfl

/-- **Weak-to-strong subcritical `L^q` integral convergence (`2 ≤ q < 2^*_s`)** under
`Tendsto V (cobounded E) atTop`. -/
theorem tendsto_integral_abs_sub_rpow_zero_of_weak (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s)
    {u : ℕ → InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    {u₀ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, |(u n).toFracSobolev.toLp x - u₀.toFracSobolev.toLp x| ^ q)
      atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hpow : Tendsto (fun n ↦ ‖toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le (u n) -
      toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le u₀‖ ^ q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
      (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp
        (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_toLpQCLM_of_weak hV_coerc hq2 hqr hw))
  refine hpow.congr fun n ↦ ?_
  rw [← map_sub, norm_toLpQCLM_rpow_eq_integral hq2 hqr.le (u n - u₀)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u n).toFracSobolev.toLp u₀.toFracSobolev.toLp] with x hx
  rw [WeightedFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub, hx, Pi.sub_apply]

/-- **Sequential compactness in `L^q(E)` (`2 ≤ q < 2^*_s`)** under
`Tendsto V (cobounded E) atTop`. -/
theorem exists_subseq_tendsto_toLpQCLM (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (u₀ : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le (u (φ n))) atTop
        (𝓝 (toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le u₀)) :=
  let ⟨u₀, φ, hφ, hw⟩ :=
    WeightedFracSobolev.exists_weak_tendsto_subseq (exists_one_add_sublevel_lt_top hV_nn) hbdd
  ⟨u₀, φ, hφ, tendsto_toLpQCLM_of_weak hV_coerc hq2 hqr hw⟩

/-- **Compactness of the global Sobolev embedding `toLpQCLM`** (`2 ≤ q < 2^*_s`) under
`Tendsto V (cobounded E) atTop`. -/
theorem isCompactOperator_toLpQCLM (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s) [Fact (1 ≤ ENNReal.ofReal q)] :
    IsCompactOperator (toLpQCLM hs hN hV_meas hV_nn hq2 hqr.le) :=
  isCompactOperator_of_weak_to_strong_hilbert fun hw ↦ tendsto_toLpQCLM_of_weak hV_coerc hq2 hqr hw

/-- **Compactness of the global `L²` embedding `toL2CLM`** under `Tendsto V (cobounded E) atTop`. -/
theorem isCompactOperator_toL2CLM (hV_coerc : Tendsto V (cobounded E) atTop) :
    IsCompactOperator (toL2CLM hs hN hV_meas hV_nn) := by
  refine isCompactOperator_of_weak_to_strong_hilbert fun {u u₀} hw ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq := tendsto_integral_sq_sub_zero_of_weak hV_coerc hw
  have heq : (fun n ↦ ‖toL2CLM hs hN hV_meas hV_nn (u n) - toL2CLM hs hN hV_meas hV_nn u₀‖) =
      fun n ↦ Real.sqrt (∫ x : E, ((u n).toFracSobolev.toLp x - u₀.toFracSobolev.toLp x) ^ 2) := by
    funext n
    have hnorm : ‖toL2CLM hs hN hV_meas hV_nn (u n) - toL2CLM hs hN hV_meas hV_nn u₀‖ ^ 2 =
        ∫ x : E, ((u n).toFracSobolev.toLp x - u₀.toFracSobolev.toLp x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u n).toFracSobolev.toLp u₀.toFracSobolev.toLp] with x hx
      simp only [toL2CLM_apply, RCLike.inner_apply, conj_trivial]
      change ((u n).toFracSobolev.toLp - u₀.toFracSobolev.toLp) x *
          ((u n).toFracSobolev.toLp - u₀.toFracSobolev.toLp) x = _
      rw [hx, Pi.sub_apply, sq]
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]; simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-! ### Part 3a: Fractional Schrödinger Form and Dual Operators -/

/-- The symmetric fractional Schrödinger bilinear form
`schrodingerForm u v = fracDirichletForm u v + ∫ x, V x * u x * v x`. -/
def schrodingerForm (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) : ℝ :=
  u.toFracSobolev.fracDirichletForm v.toFracSobolev +
    ∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x

/-- Definitional formula for `schrodingerForm`. -/
theorem schrodingerForm_def (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerForm u v = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
      ∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by rfl

/-- The fractional Schrödinger quadratic energy
`schrodingerEnergy u = fracSeminormSq u + ∫ x, V x * (u x) ^ 2`. -/
def schrodingerEnergy (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) : ℝ :=
  u.toFracSobolev.fracSeminormSq + ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2

/-- Definitional formula for `schrodingerEnergy`. -/
theorem schrodingerEnergy_def (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerEnergy u =
      u.toFracSobolev.fracSeminormSq + ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by rfl

/-- Relation between the `InhomogWeightedFracSobolev` inner product and `schrodingerForm`. -/
theorem inner_eq_schrodingerForm_add (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ⟪u, v⟫_ℝ =
      schrodingerForm u v + ⟪toL2CLM hs hN hV_meas hV_nn u, toL2CLM hs hN hV_meas hV_nn v⟫_ℝ := by
  rw [inner_eq_split, schrodingerForm_def, toL2CLM_apply, toL2CLM_apply]

/-- Relation between the `InhomogWeightedFracSobolev` norm squared and `schrodingerEnergy`. -/
theorem norm_sq_eq_schrodingerEnergy_add (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    ‖u‖ ^ 2 = schrodingerEnergy u + ‖toL2CLM hs hN hV_meas hV_nn u‖ ^ 2 := by
  rw [norm_sq_eq_split, schrodingerEnergy_def, toL2CLM_apply]

/-- Diagonal evaluation `schrodingerForm u u = schrodingerEnergy u`. -/
@[simp]
theorem schrodingerForm_self (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerForm u u = schrodingerEnergy u := by
  rw [schrodingerForm_def, schrodingerEnergy_def, ← fracSeminormSq_def]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- Symmetry of `schrodingerForm`. -/
theorem schrodingerForm_symm (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerForm u v = schrodingerForm v u := by
  have h1 := inner_eq_schrodingerForm_add u v; have h2 := inner_eq_schrodingerForm_add v u
  linarith [real_inner_comm u v,
    real_inner_comm (toL2CLM hs hN hV_meas hV_nn u) (toL2CLM hs hN hV_meas hV_nn v)]

/-- Nonnegativity of `schrodingerEnergy`. -/
theorem schrodingerEnergy_nonneg (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    0 ≤ schrodingerEnergy u :=
  add_nonneg (fracSeminormSq_nonneg u.toFracSobolev)
    (integral_nonneg fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _))

/-- Positive definiteness of `schrodingerEnergy`: `schrodingerEnergy u = 0 ↔ u = 0`. -/
@[simp]
theorem schrodingerEnergy_eq_zero_iff {u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn} :
    schrodingerEnergy u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hsemi : u.toFracSobolev.fracSeminormSq = 0 := by
      have h1 := fracSeminormSq_nonneg u.toFracSobolev
      have h2 : 0 ≤ ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 :=
        integral_nonneg fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _)
      rw [schrodingerEnergy_def] at h0; linarith
    obtain ⟨S, -, hS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs hN
    have heLp : (eLpNorm u.toFracSobolev.toLp (critExpENN E s) volume).toReal = 0 := by
      have hle := hS u.toFracSobolev; rw [hsemi, mul_zero] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have htop := (memLp_critExp hs hN u.toFracSobolev).eLpNorm_ne_top
    have hpos : critExpENN E s ≠ 0 := by
      rw [critExpENN_def]; exact (ENNReal.ofReal_pos.mpr (critExp_pos hs hN)).ne'
    have hae := (eLpNorm_eq_zero_iff hpos).mp
      ((ENNReal.toReal_eq_zero_iff _).mp heLp |>.resolve_right htop)
    exact toL2CLM_injective
      ((Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm)).trans
      (toL2CLM hs hN hV_meas hV_nn).map_zero.symm)
  · rintro rfl
    have h := norm_sq_eq_schrodingerEnergy_add (0 : InhomogWeightedFracSobolev hs hN hV_meas hV_nn)
    simp only [norm_zero, map_zero, zero_pow two_ne_zero, add_zero] at h; exact h.symm

/-- Contraction of `schrodingerEnergy` under pointwise absolute value (`0 < s < 1`). -/
theorem schrodingerEnergy_abs_le (hs₁ : s < 1)
    (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerEnergy (abs hs₁ u) ≤ schrodingerEnergy u := by
  rw [schrodingerEnergy_def, schrodingerEnergy_def, toFracSobolev_abs]
  have hint :
      (∫ x : E, V x * ((TauCeti.RealFracSobolev.abs hs hs₁ u.toFracSobolev).toLp x) ^ 2) =
      ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.RealFracSobolev.abs_toLp_ae hs hs₁ u.toFracSobolev] with x hx
    rw [hx, sq_abs]
  rw [hint]; linarith [TauCeti.RealFracSobolev.fracSeminormSq_abs_le hs hs₁ u.toFracSobolev]

/-- Homogeneous scaling of `schrodingerEnergy`. -/
theorem schrodingerEnergy_smul (c : ℝ) (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerEnergy (c • u) = c ^ 2 * schrodingerEnergy u := by
  have h1 := norm_sq_eq_schrodingerEnergy_add (c • u); have h2 := norm_sq_eq_schrodingerEnergy_add u
  rw [norm_smul, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h1; nlinarith

/-- The Riesz duality continuous bilinear form `u ↦ (v ↦ ⟪u, v⟫_ℝ)`. -/
def rieszBilin (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    W →L[ℝ] StrongDual ℝ W := innerSL ℝ (E := W)

@[simp]
theorem rieszBilin_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) : rieszBilin W u v = ⟪u, v⟫_ℝ := by rw [rieszBilin, innerSL_apply_apply]

/-- The `L²` dual embedding `l2DualEmbed : ℋ →L[ℝ] StrongDual ℝ ℋ`. -/
def l2DualEmbed (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn →L[ℝ]
      StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :=
  (ContinuousLinearMap.toSesqForm (toL2CLM hs hN hV_meas hV_nn)).comp
    (toL2CLM hs hN hV_meas hV_nn)

/-- Definitional characterization of `l2DualEmbed`. -/
theorem l2DualEmbed_def :
    l2DualEmbed hs hN hV_meas hV_nn =
      (ContinuousLinearMap.toSesqForm (toL2CLM hs hN hV_meas hV_nn)).comp
        (toL2CLM hs hN hV_meas hV_nn) := by rfl

@[simp]
theorem l2DualEmbed_apply (w v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    l2DualEmbed hs hN hV_meas hV_nn w v =
      ⟪toL2CLM hs hN hV_meas hV_nn w, toL2CLM hs hN hV_meas hV_nn v⟫_ℝ := by
  simp [l2DualEmbed_def, ContinuousLinearMap.toSesqForm_apply_coe]

/-- The shifted fractional Schrödinger operator `shiftedSchrodingerOp μ`. -/
def shiftedSchrodingerOp (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) (μ : ℝ) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn →L[ℝ]
      StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :=
  rieszBilin (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) -
    (1 + μ) • l2DualEmbed hs hN hV_meas hV_nn

/-- Definitional formula for `shiftedSchrodingerOp`. -/
theorem shiftedSchrodingerOp_def (μ : ℝ) :
    shiftedSchrodingerOp hs hN hV_meas hV_nn μ =
      rieszBilin (InhomogWeightedFracSobolev hs hN hV_meas hV_nn) -
        (1 + μ) • l2DualEmbed hs hN hV_meas hV_nn := by rfl

@[simp]
theorem shiftedSchrodingerOp_apply (μ : ℝ)
    (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    shiftedSchrodingerOp hs hN hV_meas hV_nn μ u v =
      schrodingerForm u v -
        μ * ⟪toL2CLM hs hN hV_meas hV_nn u, toL2CLM hs hN hV_meas hV_nn v⟫_ℝ := by
  rw [shiftedSchrodingerOp_def]
  simp only [sub_apply, smul_apply, rieszBilin_apply, l2DualEmbed_apply, smul_eq_mul,
    inner_eq_schrodingerForm_add]; ring

/-- Symmetry of `shiftedSchrodingerOp μ`. -/
theorem shiftedSchrodingerOp_symm (μ : ℝ)
    (u v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    shiftedSchrodingerOp hs hN hV_meas hV_nn μ u v =
      shiftedSchrodingerOp hs hN hV_meas hV_nn μ v u := by
  simp only [shiftedSchrodingerOp_apply, schrodingerForm_symm u v,
    real_inner_comm (toL2CLM hs hN hV_meas hV_nn u) (toL2CLM hs hN hV_meas hV_nn v)]

end BasicAndCompactness

end InhomogWeightedFracSobolev

end InhomogSpace

/-! ### Part 4: Dimension-Free Inhomogeneous Energy Space `InhomogFracSobolev` -/

section DimensionFreeInhomogSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dimension-free inhomogeneous fractional Sobolev energy space `H^s(E) ∩ L²(E, V dx)` for
`0 < s`, a.e.-strongly measurable `V : E → ℝ`, and `0 ≤ V`, equipped with the inner product
`⟪u, v⟫_ℝ = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
  (∫ x, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) +
  ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ`
without requiring `2 * s < dim E`. -/
@[ext]
structure InhomogFracSobolev
    {s : ℝ} (hs : 0 < s) {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume)
    (hV_nn : ∀ x, 0 ≤ V x) where
  /-- The underlying unweighted real fractional Sobolev element in `RealFracSobolev E s`. -/
  toFracSobolev : RealFracSobolev E s
  /-- Integrability of the weighted quadratic density `x ↦ V x * (u.toLp x)²`. -/
  integrable_potential_sq :
    Integrable (fun x : E ↦ V x * (toFracSobolev.toLp x) ^ 2) volume

namespace InhomogFracSobolev

section Core

variable {s : ℝ} {hs : 0 < s} {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume}
  {hV_nn : ∀ x, 0 ≤ V x}

/-- The forgetful projection `toFracSobolev` into `RealFracSobolev E s` is injective. -/
theorem toFracSobolev_injective :
    Function.Injective
      (toFracSobolev (E := E) (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn)) :=
  fun _ _ h ↦ InhomogFracSobolev.ext h

private theorem integrable_pot_add (u v : InhomogFracSobolev hs hV_meas hV_nn) :
    Integrable (fun x : E ↦ V x * ((u.toFracSobolev + v.toFracSobolev).toLp x) ^ 2) volume := by
  refine ((u.integrable_potential_sq.const_mul 2).add
      (v.integrable_potential_sq.const_mul 2)).mono'
    (hV_meas.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
  filter_upwards [Lp.coeFn_add u.toFracSobolev.toLp v.toFracSobolev.toLp] with x hadd
  change ‖V x * ((u.toFracSobolev + v.toFracSobolev).toLp x) ^ 2‖ ≤
    2 * (V x * (u.toFracSobolev.toLp x) ^ 2) + 2 * (V x * (v.toFracSobolev.toLp x) ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (hV_nn x) (sq_nonneg _)), RealFracSobolev.toLp_add, hadd,
    Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left (show (u.toFracSobolev.toLp x + v.toFracSobolev.toLp x) ^ 2 ≤
    2 * (u.toFracSobolev.toLp x) ^ 2 + 2 * (v.toFracSobolev.toLp x) ^ 2 by
      nlinarith [sq_nonneg (u.toFracSobolev.toLp x - v.toFracSobolev.toLp x)]) (hV_nn x)]

private theorem integrable_pot_smul (c : ℝ) (u : InhomogFracSobolev hs hV_meas hV_nn) :
    Integrable (fun x : E ↦ V x * ((c • u.toFracSobolev).toLp x) ^ 2) volume := by
  refine (u.integrable_potential_sq.const_mul (c ^ 2)).congr ?_
  filter_upwards [Lp.coeFn_smul c u.toFracSobolev.toLp] with x hsmul
  rw [RealFracSobolev.toLp_smul, hsmul, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero element of `InhomogFracSobolev`. -/
instance : Zero (InhomogFracSobolev hs hV_meas hV_nn) where
  zero := ⟨0, (integrable_zero E ℝ volume).congr <| by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
    rw [RealFracSobolev.toLp_zero, hx, Pi.zero_apply, zero_pow two_ne_zero, mul_zero]⟩

/-- Addition on `InhomogFracSobolev`. -/
instance : Add (InhomogFracSobolev hs hV_meas hV_nn) where
  add u v := ⟨u.toFracSobolev + v.toFracSobolev, by exact integrable_pot_add u v⟩

/-- Negation on `InhomogFracSobolev`. -/
instance : Neg (InhomogFracSobolev hs hV_meas hV_nn) where
  neg u := ⟨-u.toFracSobolev, by simpa only [neg_one_smul] using integrable_pot_smul (-1) u⟩

/-- Subtraction on `InhomogFracSobolev`. -/
instance : Sub (InhomogFracSobolev hs hV_meas hV_nn) where
  sub u v := ⟨u.toFracSobolev - v.toFracSobolev, by
    rw [sub_eq_add_neg]; exact integrable_pot_add u (-v)⟩

/-- Real scalar multiplication on `InhomogFracSobolev`. -/
instance : SMul ℝ (InhomogFracSobolev hs hV_meas hV_nn) where
  smul c u := ⟨c • u.toFracSobolev, by exact integrable_pot_smul c u⟩

/-- Natural scalar multiplication on `InhomogFracSobolev`. -/
instance : SMul ℕ (InhomogFracSobolev hs hV_meas hV_nn) where
  smul n u := ⟨n • u.toFracSobolev, by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact integrable_pot_smul (n : ℝ) u⟩

/-- Integer scalar multiplication on `InhomogFracSobolev`. -/
instance : SMul ℤ (InhomogFracSobolev hs hV_meas hV_nn) where
  smul n u := ⟨n • u.toFracSobolev, by
    rw [← Int.cast_smul_eq_zsmul ℝ]; exact integrable_pot_smul (n : ℝ) u⟩

@[simp] theorem toFracSobolev_zero :
    (0 : InhomogFracSobolev hs hV_meas hV_nn).toFracSobolev = 0 := by rfl

@[simp] theorem toFracSobolev_add (u v : InhomogFracSobolev hs hV_meas hV_nn) :
    (u + v).toFracSobolev = u.toFracSobolev + v.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_neg (u : InhomogFracSobolev hs hV_meas hV_nn) :
    (-u).toFracSobolev = -u.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_sub (u v : InhomogFracSobolev hs hV_meas hV_nn) :
    (u - v).toFracSobolev = u.toFracSobolev - v.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_smul (c : ℝ) (u : InhomogFracSobolev hs hV_meas hV_nn) :
    (c • u).toFracSobolev = c • u.toFracSobolev := by rfl

/-- Additive commutative group structure on `InhomogFracSobolev`. -/
instance instAddCommGroup : AddCommGroup (InhomogFracSobolev hs hV_meas hV_nn) :=
  fast_instance% toFracSobolev_injective.addCommGroup _ toFracSobolev_zero toFracSobolev_add
    toFracSobolev_neg toFracSobolev_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `InhomogFracSobolev`. -/
instance instModuleReal : Module ℝ (InhomogFracSobolev hs hV_meas hV_nn) :=
  fast_instance% toFracSobolev_injective.module ℝ
    { toFun := toFracSobolev, map_zero' := toFracSobolev_zero, map_add' := toFracSobolev_add }
    toFracSobolev_smul

private theorem memLp_sqrtPot (u : InhomogFracSobolev hs hV_meas hV_nn) :
    MemLp (fun x : E ↦ Real.sqrt (V x) * u.toFracSobolev.toLp x) 2 volume := by
  refine (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.comp_aestronglyMeasurable
    hV_meas).mul (Lp.aestronglyMeasurable u.toFracSobolev.toLp))).mpr ?_
  refine u.integrable_potential_sq.congr (.of_forall fun x ↦ ?_)
  change V x * (u.toFracSobolev.toLp x) ^ 2 = (Real.sqrt (V x) * u.toFracSobolev.toLp x) ^ 2
  rw [mul_pow, Real.sq_sqrt (hV_nn x)]

private def sqrtPotLM :
    InhomogFracSobolev hs hV_meas hV_nn →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun u := (memLp_sqrtPot u).toLp _
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_sqrtPot (u + v)).coeFn_toLp, (memLp_sqrtPot u).coeFn_toLp,
      (memLp_sqrtPot v).coeFn_toLp,
      Lp.coeFn_add ((memLp_sqrtPot u).toLp _) ((memLp_sqrtPot v).toLp _),
      Lp.coeFn_add u.toFracSobolev.toLp v.toFracSobolev.toLp] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, toFracSobolev_add, RealFracSobolev.toLp_add, h5,
      Pi.add_apply, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_sqrtPot (c • u)).coeFn_toLp, (memLp_sqrtPot u).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_sqrtPot u).toLp _),
      Lp.coeFn_smul c u.toFracSobolev.toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, toFracSobolev_smul,
      RealFracSobolev.toLp_smul, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem pot_integral_eq_inner (u v : InhomogFracSobolev hs hV_meas hV_nn) :
    (∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) =
      ⟪sqrtPotLM u, sqrtPotLM v⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_sqrtPot u).coeFn_toLp, (memLp_sqrtPot v).coeFn_toLp] with x hu hv
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    show (sqrtPotLM u : E → ℝ) x = (memLp_sqrtPot u).toLp _ x from rfl,
    show (sqrtPotLM v : E → ℝ) x = (memLp_sqrtPot v).toLp _ x from rfl, hu, hv]
  calc V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x
      = (Real.sqrt (V x) * Real.sqrt (V x)) * u.toFracSobolev.toLp x *
          v.toFracSobolev.toLp x := by rw [Real.mul_self_sqrt (hV_nn x)]
    _ = Real.sqrt (V x) * v.toFracSobolev.toLp x *
          (Real.sqrt (V x) * u.toFracSobolev.toLp x) := by ring

/-- Real inner product space core on `InhomogFracSobolev`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (InhomogFracSobolev hs hV_meas hV_nn) where
  inner u v := u.toFracSobolev.fracDirichletForm v.toFracSobolev +
    (∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) +
    ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial, RealFracSobolev.fracDirichletForm_symm, real_inner_comm]
    congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine add_nonneg (add_nonneg (RealFracSobolev.fracSeminormSq_def u.toFracSobolev ▸
      RealFracSobolev.fracSeminormSq_nonneg u.toFracSobolev) ?_) real_inner_self_nonneg
    rw [pot_integral_eq_inner]; exact real_inner_self_nonneg
  definite u hu := by
    have h1 := RealFracSobolev.fracSeminormSq_def u.toFracSobolev ▸
      RealFracSobolev.fracSeminormSq_nonneg u.toFracSobolev
    have h2 : 0 ≤ ∫ x : E, V x * u.toFracSobolev.toLp x * u.toFracSobolev.toLp x := by
      rw [pot_integral_eq_inner]; exact real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ := real_inner_self_nonneg
    have hlp : ⟪u.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ = 0 := by linarith
    exact toFracSobolev_injective (RealFracSobolev.toLp_injective
      ((inner_self_eq_zero.mp hlp).trans RealFracSobolev.toLp_zero.symm))
  add_left u v w := by
    rw [pot_integral_eq_inner (u + v) w, pot_integral_eq_inner u w, pot_integral_eq_inner v w]
    simp only [toFracSobolev_add, RealFracSobolev.fracDirichletForm_add_left,
      map_add, RealFracSobolev.toLp_add, inner_add_left]; ring
  smul_left u v r := by
    rw [pot_integral_eq_inner (r • u) v, pot_integral_eq_inner u v]
    simp only [toFracSobolev_smul, RealFracSobolev.fracDirichletForm_smul_left,
      map_smul, RealFracSobolev.toLp_smul, inner_smul_left, conj_trivial]; ring

/-- Normed additive commutative group structure on `InhomogFracSobolev`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (InhomogFracSobolev hs hV_meas hV_nn) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup
    (cd := InhomogFracSobolev.innerCore (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn))

/-- Real inner product space structure on `InhomogFracSobolev`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) :=
  fast_instance% InnerProductSpace.ofCore
    (InhomogFracSobolev.innerCore (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn)).toCore

/-- Explicit inner-product splitting in `InhomogFracSobolev`. -/
theorem inner_eq_split (u v : InhomogFracSobolev hs hV_meas hV_nn) :
    ⟪u, v⟫_ℝ = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
      (∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) +
      ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := rfl

/-- Explicit norm-squared splitting in `InhomogFracSobolev`. -/
theorem norm_sq_eq_split (u : InhomogFracSobolev hs hV_meas hV_nn) :
    ‖u‖ ^ 2 = u.toFracSobolev.fracSeminormSq +
      (∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2) + ‖u.toFracSobolev.toLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_split, ← RealFracSobolev.fracSeminormSq_def,
    real_inner_self_eq_norm_sq]
  congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- The `H^s(E)` norm is bounded by the `InhomogFracSobolev` norm: `‖u.toFracSobolev‖ ≤ ‖u‖`. -/
theorem norm_toFracSobolev_le (u : InhomogFracSobolev hs hV_meas hV_nn) :
    ‖u.toFracSobolev‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by
    have hpot_nn : 0 ≤ ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _)
    rw [RealFracSobolev.norm_sq_eq, norm_sq_eq_split]; linarith) (norm_nonneg u)

/-- The `L²(E)` norm is bounded by the `InhomogFracSobolev` norm: `‖u.toLp‖ ≤ ‖u‖`. -/
theorem norm_toLp_le (u : InhomogFracSobolev hs hV_meas hV_nn) :
    ‖u.toFracSobolev.toLp‖ ≤ ‖u‖ :=
  (RealFracSobolev.norm_toLp_le u.toFracSobolev).trans (norm_toFracSobolev_le u)

/-- The potential integral `∫ V x * (u x)²` is bounded by `‖u‖²`. -/
theorem potential_sq_le_norm_sq (u : InhomogFracSobolev hs hV_meas hV_nn) :
    (∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_split]
  linarith [RealFracSobolev.fracSeminormSq_nonneg u.toFracSobolev,
    sq_nonneg ‖u.toFracSobolev.toLp‖]

private def sqrtPotCLM :
    InhomogFracSobolev hs hV_meas hV_nn →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  sqrtPotLM.mkContinuous 1 fun u ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [← real_inner_self_eq_norm_sq, ← pot_integral_eq_inner]
    simpa only [sq, mul_assoc] using potential_sq_le_norm_sq u

/-- Continuous real-linear forgetful map `InhomogFracSobolev →L[ℝ] RealFracSobolev E s`. -/
def toFracSobolevCLM (hs : 0 < s) (hV_meas : AEStronglyMeasurable V volume)
    (hV_nn : ∀ x, 0 ≤ V x) :
    InhomogFracSobolev hs hV_meas hV_nn →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous
    { toFun := toFracSobolev, map_add' := toFracSobolev_add, map_smul' := toFracSobolev_smul }
    1 (fun u ↦ by simpa using norm_toFracSobolev_le u)

@[simp]
theorem toFracSobolevCLM_apply (u : InhomogFracSobolev hs hV_meas hV_nn) :
    toFracSobolevCLM hs hV_meas hV_nn u = u.toFracSobolev := by rfl

/-- Contractive continuous linear embedding `InhomogFracSobolev →L[ℝ] Lp ℝ 2 volume`. -/
def toL2CLM (hs : 0 < s) (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) :
    InhomogFracSobolev hs hV_meas hV_nn →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (RealFracSobolev.toLpCLM (E := E) (s := s)).comp (toFracSobolevCLM hs hV_meas hV_nn)

@[simp]
theorem toL2CLM_apply (u : InhomogFracSobolev hs hV_meas hV_nn) :
    toL2CLM hs hV_meas hV_nn u = u.toFracSobolev.toLp := by simp [toL2CLM]

/-- `InhomogFracSobolev` is unconditionally a complete real Hilbert space for every dimension. -/
instance instCompleteSpace : CompleteSpace (InhomogFracSobolev hs hV_meas hV_nn) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete
    ((toFracSobolevCLM hs hV_meas hV_nn).uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete
    ((sqrtPotCLM (hs := hs) (hV_meas := hV_meas)
      (hV_nn := hV_nn)).uniformContinuous.comp_cauchySeq hu)
  have htoLp : Tendsto (fun n ↦ (u n).toFracSobolev.toLp) atTop (𝓝 w₀.toLp) := by
    simpa only [Function.comp_def, RealFracSobolev.toLpCLM_apply, toFracSobolevCLM_apply] using
      (RealFracSobolev.toLpCLM.continuous.tendsto w₀).comp hw₀
  obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htoLp).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg₀.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hall_sqrt : ∀ᵐ x ∂volume, ∀ k : ℕ,
      (sqrtPotCLM (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn) (u (φ (ψ k))) : E → ℝ) x =
        Real.sqrt (V x) * (u (φ (ψ k))).toFracSobolev.toLp x :=
    ae_all_iff.mpr fun k ↦ (memLp_sqrtPot (u (φ (ψ k)))).coeFn_toLp
  have hg_ae : (g₀ : E → ℝ) =ᵐ[volume] fun x : E ↦ Real.sqrt (V x) * w₀.toLp x := by
    filter_upwards [hφ_ae, hψ_ae, hall_sqrt] with x hwx hgx hsqx
    exact tendsto_nhds_unique hgx
      (((hwx.comp hψ.tendsto_atTop).const_mul (Real.sqrt (V x))).congr fun k ↦ (hsqx k).symm)
  let u₀ : InhomogFracSobolev hs hV_meas hV_nn := ⟨w₀, (Lp.memLp g₀).integrable_sq.congr
    (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_pow, Real.sq_sqrt (hV_nn x)])⟩
  have hsqrt_u₀ : sqrtPotLM u₀ = g₀ := Lp.ext ((memLp_sqrtPot u₀).coeFn_toLp.trans hg_ae.symm)
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq_le : ∀ n : ℕ, ‖u n - u₀‖ ^ 2 ≤ ‖(u n).toFracSobolev - w₀‖ ^ 2 +
      ‖sqrtPotCLM (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn) (u n) - g₀‖ ^ 2 := fun n ↦ by
    have hpot : (∫ x : E, V x * ((u n - u₀).toFracSobolev.toLp x) ^ 2) =
        ‖sqrtPotCLM (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn) (u n) - g₀‖ ^ 2 := by
      change (∫ x : E, V x * ((u n - u₀).toFracSobolev.toLp x) ^ 2) = ‖sqrtPotLM (u n) - g₀‖ ^ 2
      rw [← hsqrt_u₀, ← map_sub, ← real_inner_self_eq_norm_sq, ← pot_integral_eq_inner]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    rw [norm_sq_eq_split, hpot, toFracSobolev_sub]
    have hfn := RealFracSobolev.norm_sq_eq ((u n).toFracSobolev - w₀); linarith
  have hw₀_0 : Tendsto (fun n ↦ ‖(u n).toFracSobolev - w₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toFracSobolevCLM_apply, zero_pow two_ne_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hw₀).pow 2
  have hg₀_0 : Tendsto (fun n ↦
      ‖sqrtPotCLM (hs := hs) (hV_meas := hV_meas) (hV_nn := hV_nn) (u n) - g₀‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hg₀).pow 2
  exact (by simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le
      (by simpa using hw₀_0.add hg₀_0)) : Tendsto (fun n ↦ Real.sqrt (‖u n - u₀‖ ^ 2))
      atTop (𝓝 0)).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Weak sequential compactness: every norm-bounded sequence in `InhomogFracSobolev` admits a
weakly convergent subsequence. -/
theorem exists_weak_tendsto_subseq {u : ℕ → InhomogFracSobolev hs hV_meas hV_nn}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : InhomogFracSobolev hs hV_meas hV_nn) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) u₀)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hcmp : IsCompact (toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) ''
      closedBall (0 : InhomogFracSobolev hs hV_meas hV_nn) M) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 M
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun n ↦ toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) (u n))
    (fun n ↦ ⟨u n, mem_closedBall_zero_iff.mpr (hM n), rfl⟩)
  exact ⟨u₀, φ, hφ, hlim⟩

/-- Weak convergence in `InhomogFracSobolev` implies weak convergence of `toFracSobolev`. -/
theorem tendsto_weak_toFracSobolev {u : ℕ → InhomogFracSobolev hs hV_meas hV_nn}
    {u₀ : InhomogFracSobolev hs hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n).toFracSobolev) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀.toFracSobolev)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  intro f; simpa only [ContinuousLinearMap.comp_apply, toFracSobolevCLM_apply] using
    hw (f.comp (toFracSobolevCLM hs hV_meas hV_nn))

/-- Canonical linear isometry equivalence
`InhomogWeightedFracSobolev hs hN hV_meas hV_nn ≃ₗᵢ[ℝ] InhomogFracSobolev hs hV_meas hV_nn`. -/
def equivInhomogWeightedFracSobolev (hN : 2 * s < Module.finrank ℝ E) :
    InhomogWeightedFracSobolev hs hN hV_meas hV_nn ≃ₗᵢ[ℝ] InhomogFracSobolev hs hV_meas hV_nn where
  toFun u := ⟨u.toFracSobolev, InhomogWeightedFracSobolev.integrable_potential_sq u⟩
  invFun u := InhomogWeightedFracSobolev.mkOfIntegrablePotential u.toFracSobolev
    u.integrable_potential_sq
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := InhomogFracSobolev.ext rfl
  map_smul' _ _ := InhomogFracSobolev.ext rfl
  norm_map' u := by
    have hsq : ‖(⟨u.toFracSobolev, InhomogWeightedFracSobolev.integrable_potential_sq u⟩ :
        InhomogFracSobolev hs hV_meas hV_nn)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_split, InhomogWeightedFracSobolev.norm_sq_eq_split]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

@[simp] theorem equivInhomogWeightedFracSobolev_toFracSobolev (hN : 2 * s < Module.finrank ℝ E)
    (u : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    (equivInhomogWeightedFracSobolev hN u).toFracSobolev = u.toFracSobolev := by rfl

@[simp] theorem equivInhomogWeightedFracSobolev_symm_toFracSobolev
    (hN : 2 * s < Module.finrank ℝ E) (u : InhomogFracSobolev hs hV_meas hV_nn) :
    ((equivInhomogWeightedFracSobolev hN).symm u).toFracSobolev = u.toFracSobolev := by rfl

end Core

section SupercriticalCompactness
variable {s : ℝ} {hs : 0 < s} {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume}
  {hV_nn : ∀ x, 0 ≤ V x}

/-- **Weak-to-strong convergence in `L²(E)` under coercive trapping** for `InhomogFracSobolev`. -/
theorem tendsto_integral_sq_sub_zero_of_weak (hV_coerc : Tendsto V (cobounded E) atTop)
    {u : ℕ → InhomogFracSobolev hs hV_meas hV_nn} {u₀ : InhomogFracSobolev hs hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ((u n).toFracSobolev.toLp x - u₀.toFracSobolev.toLp x) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  exact InhomogWeightedFracSobolev.tendsto_integral_sq_sub_zero_of_trapping hs hV_nn hV_coerc
    (tendsto_weak_toFracSobolev hw) (B := max (B₀ + ‖u₀‖) 1)
    (fun n ↦ (u n - u₀).integrable_potential_sq)
    fun n ↦ (potential_sq_le_norm_sq (u n - u₀)).trans <|
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (u n) u₀).trans
        ((add_le_add_left (hB₀ (u n) (mem_range_self n)) ‖u₀‖).trans (le_max_left _ _))) 2

/-- Continuous real-linear embedding
`InhomogFracSobolev →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` for `dim E ≤ 2 * s` (`2 ≤ q`). -/
def toLpQCLMOfFinrankLe [Nontrivial E] (hs : 0 < s) (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] :
    InhomogFracSobolev hs hV_meas hV_nn →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  (RealFracSobolev.toLpQCLMOfFinrankLe hN hq2).comp (toFracSobolevCLM hs hV_meas hV_nn)

@[simp] theorem toLpQCLMOfFinrankLe_apply [Nontrivial E] (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] (u : InhomogFracSobolev hs hV_meas hV_nn) :
    toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 u =
      RealFracSobolev.toLpQCLMOfFinrankLe hN hq2 u.toFracSobolev := by rfl

/-- `toLpQCLMOfFinrankLe u` agrees almost everywhere with `u.toFracSobolev.toLp`. -/
theorem toLpQCLMOfFinrankLe_ae [Nontrivial E] (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] (u : InhomogFracSobolev hs hV_meas hV_nn) :
    (toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 u : E → ℝ) =ᵐ[volume] u.toFracSobolev.toLp :=
  RealFracSobolev.toLpQCLMOfFinrankLe_ae hN hq2 u.toFracSobolev

/-- **Weak-to-strong convergence of `toLpQCLMOfFinrankLe` (`dim E ≤ 2 * s`, `2 ≤ q`)** under
`Tendsto V (cobounded E) atTop`. -/
theorem tendsto_toLpQCLMOfFinrankLe_of_weak [Nontrivial E]
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → InhomogFracSobolev hs hV_meas hV_nn} {u₀ : InhomogFracSobolev hs hV_meas hV_nn}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) (u n))
      atTop (𝓝 (toWeakSpace ℝ (InhomogFracSobolev hs hV_meas hV_nn) u₀))) :
    Tendsto (fun n ↦ toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 (u n)) atTop
      (𝓝 (toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 u₀)) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    RealFracSobolev.exists_eLpNorm_le_mul_norm_of_finrank_le (E := E) hN (by linarith : 2 ≤ 2 * q)
  set K : ℝ := max (C₂ * (B₀ + ‖u₀‖)) 1
  have hnorm : Tendsto (fun n ↦ (eLpNorm ((u n).toFracSobolev - u₀.toFracSobolev).toLp
      (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
    refine InhomogWeightedFracSobolev.tendsto_eLpNorm_of_L2_and_bdd (K := K) hq2
      (by linarith : q < 2 * q) (by linarith : 2 < 2 * q)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (fun _ ↦ rfl)
      (tendsto_integral_sq_sub_zero_of_weak hV_coerc hw) fun n ↦ ?_
    refine (hC₂ _).trans ?_; rw [← ENNReal.ofReal_mul hC₂_pos.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((norm_toFracSobolev_le (u n - u₀)).trans ((norm_sub_le (u n) u₀).trans
        (add_le_add_left (hB₀ (u n) (mem_range_self n)) ‖u₀‖))) hC₂_pos.le).trans
      (le_max_left _ _))
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine hnorm.congr fun n ↦ ?_
  rw [← map_sub, Lp.norm_def, eLpNorm_congr_ae (toLpQCLMOfFinrankLe_ae hN hq2 (u n - u₀))]; rfl

/-- **Sequential compactness in `L^q(E)` (`dim E ≤ 2 * s`, `2 ≤ q`)** under coercive trapping. -/
theorem exists_subseq_tendsto_toLpQCLMOfFinrankLe [Nontrivial E]
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → InhomogFracSobolev hs hV_meas hV_nn} (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (u₀ : InhomogFracSobolev hs hV_meas hV_nn) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 (u (φ n))) atTop
        (𝓝 (toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2 u₀)) :=
  let ⟨u₀, φ, hφ, hw⟩ := exists_weak_tendsto_subseq hbdd
  ⟨u₀, φ, hφ, tendsto_toLpQCLMOfFinrankLe_of_weak hN hV_coerc hq2 hw⟩

/-- **Compactness of `toLpQCLMOfFinrankLe` (`dim E ≤ 2 * s`, `2 ≤ q`)** under coercive trapping. -/
theorem isCompactOperator_toLpQCLMOfFinrankLe [Nontrivial E]
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hV_coerc : Tendsto V (cobounded E) atTop)
    {q : ℝ} (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] :
    IsCompactOperator (toLpQCLMOfFinrankLe hs hN hV_meas hV_nn hq2) :=
  InhomogWeightedFracSobolev.isCompactOperator_of_weak_to_strong_hilbert fun hw ↦
    tendsto_toLpQCLMOfFinrankLe_of_weak hN hV_coerc hq2 hw

end SupercriticalCompactness
end InhomogFracSobolev
end DimensionFreeInhomogSpace
end PaperLib.RealFracSobolev
