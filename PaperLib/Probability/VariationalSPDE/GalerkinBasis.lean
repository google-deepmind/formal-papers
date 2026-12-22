module

public import PaperLib.Probability.VariationalSPDE.ProgressiveMeasure
public import PaperLib.Probability.VariationalSPDE.Solution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Probability.VariationalSPDE.GalerkinInvariant
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Nested Galerkin Bases, Operator Continuity, and Product Tent Mollification

Finite-dimensional Galerkin approximation infrastructure for the Krylov–Rozovskii variational SPDE
existence proof: Carathéodory strong progressivity, polynomial dual-growth continuity of monotone
hemicontinuous drifts and Hilbert–Schmidt diffusions, nested finite-dimensional subspaces
$S_n \subset V$ and $H_n = \iota(S_n) \subset H$ with continuous inverses and orthogonal
projections, elementary product tent mollification on finite-dimensional Hilbert spaces (with
exact Jensen, Lipschitz, monotonicity, coercivity, and Riemann-sum strong progressivity estimates),
and globally Lipschitz radially cut-off regularized Galerkin coefficients.

## Main declarations

* `isStronglyProgressiveOn_comp_caratheodory`, `add_rpow_le_two_rpow_mul`
* `norm_drift_le_of_growth`, `hilbertSchmidtNorm_sq_le_of_coercive_growth`,
  `continuous_drift_apply_of_coerciveMonotone`,
  `continuous_hsToColumns_diffusion_of_coerciveMonotone`
* `galerkinSubspace`, `galerkinHilbert`, `galerkinLift`, `embed_galerkinLift`, `galerkinProj`,
  `tendsto_galerkinProj`, `galerkinDriftVec`, `inner_galerkinDriftVec`, `galerkinDiffOp`
* `tent1D`, `tentProd`, `integral_tentProd`, `mollifyH`, `norm_mollifyH_sub_le`,
  `norm_sq_mollifyH_le`, `norm_rpow_mollifyH_le`, `tendsto_mollifyH_zero`,
  `isStronglyProgressiveOn_mollifyH`, `radialCutoff`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Carathéodory strong progressivity and real power inequalities -/

section CaratheodoryAndPowers

/-- **Carathéodory strong progressivity**: if `G t ω x` is strongly progressive in `(t, ω)` for
every fixed `x : E` and continuous in `x` for every `t ≤ T` and `ω : Ω`, then composing `G` with
any strongly progressive `E`-valued process `X` preserves strong progressivity on `[0, T]`. -/
theorem isStronglyProgressiveOn_comp_caratheodory {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {G : ℝ≥0 → Ω → E → F} {X : ℝ≥0 → Ω → E}
    (hG_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ G t ω x))
    (hG_cont : ∀ t ≤ T, ∀ ω, Continuous (G t ω))
    (hX : IsStronglyProgressiveOn ℱ T X) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ G t ω (X t ω)) := by
  intro t ht
  let m : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hXsm : StronglyMeasurable[m] (fun p : Iic t × Ω ↦ X p.1.val p.2) := hX t ht
  have happrox_sm : ∀ k : ℕ,
      StronglyMeasurable[m] (fun p : Iic t × Ω ↦ G p.1.val p.2 (hXsm.approx k p)) := by
    intro k
    let s : SimpleFunc (Iic t × Ω) E := hXsm.approx k
    have heq : (fun p : Iic t × Ω ↦ G p.1.val p.2 (s p)) =
        fun p : Iic t × Ω ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun q ↦ G q.1.val q.2 y) p := by
      ext p
      rw [Finset.sum_eq_single (s p)]
      · simp
      · intro y _ hne
        simp [Set.indicator_of_notMem (show p ∉ s ⁻¹' {y} from fun h ↦ hne h.symm)]
      · intro hnot
        exact (hnot (s.mem_range_self p)).elim
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum s.range fun y _ ↦ ?_
    exact (hG_prog y t ht).indicator (s.measurableSet_fiber y)
  refine @stronglyMeasurable_of_tendsto (Iic t × Ω) F ℕ m _ _ atTop _ _
    (fun k p ↦ G p.1.val p.2 (hXsm.approx k p)) _ happrox_sm ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hG_cont p.1.val (p.1.property.trans ht) p.2).continuousAt.tendsto.comp
      (hXsm.tendsto_approx p)

/-- Convex-like doubling bound `(a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r)` for `a, b, r ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) :=
  (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hr).trans
    ((Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))).trans_le
      (mul_le_mul_of_nonneg_left (by
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.rpow_nonneg hb r]
        · linarith [Real.rpow_nonneg ha r]) (Real.rpow_nonneg zero_le_two r)))

/-- Convert polynomial dual growth `‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p` into the
sublinear dual bound `‖A v‖ ≤ f ^ ((p - 1) / p) + Cgrow ^ ((p - 1) / p) * ‖v‖ ^ (p - 1)`. -/
theorem norm_drift_le_of_growth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → StrongDual ℝ V} {p f Cgrow : ℝ} (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) (v : V) :
    ‖A v‖ ≤ f ^ ((p - 1) / p) + Cgrow ^ ((p - 1) / p) * ‖v‖ ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hr0 : 0 < (p - 1) / p := div_pos hp1 hp0
  have hr1 : (p - 1) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have hinv : p / (p - 1) * ((p - 1) / p) = 1 := by field_simp [hp0.ne', hp1.ne']
  have hmul : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  calc ‖A v‖ = (‖A v‖ ^ (p / (p - 1))) ^ ((p - 1) / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), hinv, Real.rpow_one]
    _ ≤ (f + Cgrow * ‖v‖ ^ p) ^ ((p - 1) / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hgrow v) hr0.le
    _ ≤ f ^ ((p - 1) / p) + (Cgrow * ‖v‖ ^ p) ^ ((p - 1) / p) :=
        Real.rpow_add_le_add_rpow hf (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)) hr0.le hr1
    _ = f ^ ((p - 1) / p) + Cgrow ^ ((p - 1) / p) * ‖v‖ ^ (p - 1) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), hmul]

/-- From coercivity and polynomial dual growth, deduce the explicit quadratic-plus-`p` growth bound
`‖B v‖_HS ^ 2 ≤ K * ‖ι v‖ ^ 2 + 3 * f + (2 * Cgrow + 2) * ‖v‖ ^ p`. -/
theorem hilbertSchmidtNorm_sq_le_of_coercive_growth {U V H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)}
    {p θ K f Cgrow : ℝ} (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow)
    (hcoer : IsVariationalCoercive ι A B p θ K f)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) (v : V) :
    (B v).hilbertSchmidtNorm ^ 2 ≤ K * ‖ι v‖ ^ 2 + 3 * f + (2 * Cgrow + 2) * ‖v‖ ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0, hp1]; ring⟩
  have hyoung := Real.young_inequality_of_nonneg (norm_nonneg v) (norm_nonneg (A v)) hpq
  have hq1 : (1 : ℝ) ≤ p / (p - 1) := (one_le_div (by linarith)).mpr (by linarith)
  have h1 : ‖v‖ ^ p / p ≤ ‖v‖ ^ p :=
    div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp.le
  have h2 : ‖A v‖ ^ (p / (p - 1)) / (p / (p - 1)) ≤ ‖A v‖ ^ (p / (p - 1)) :=
    div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq1
  have habs : |A v v| ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
  have hneg : -(A v v) ≤ ‖v‖ ^ p + (f + Cgrow * ‖v‖ ^ p) := by
    have hlow : -(A v v) ≤ |A v v| := neg_le_abs _
    have hmul : ‖A v‖ * ‖v‖ = ‖v‖ * ‖A v‖ := mul_comm _ _
    linarith [hgrow v]
  have hco := hcoer.coercive_bound v
  have hθ : 0 ≤ θ * ‖v‖ ^ p := mul_nonneg hcoer.alpha_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
  have _ := hf; have _ := hC
  linarith

end CaratheodoryAndPowers

/-! ### Demicontinuity of drift and Hilbert–Schmidt continuity of diffusion -/

section OperatorContinuity

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_closedBall_bound {A : V → StrongDual ℝ V} {h₀ c₃ p : ℝ} (hp : 1 < p)
    (hc₃ : 0 ≤ c₃) (hH4 : ∀ u : V, ‖A u‖ ≤ h₀ + c₃ * ‖u‖ ^ (p - 1)) {v u : V}
    (hu : u ∈ Metric.closedBall v 1) : ‖A u‖ ≤ max 0 h₀ + c₃ * (‖v‖ + 1) ^ (p - 1) :=
  (hH4 u).trans (add_le_add (le_max_right 0 h₀) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg u)
      (by linarith [norm_sub_norm_le u v, Metric.mem_closedBall.mp hu, dist_eq_norm u v])
      (by linarith)) hc₃))

/-- **Demicontinuity of monotone hemicontinuous drifts**: under hemicontinuity, monotonicity, and
polynomial dual growth, `v ↦ A v w` is continuous on `V` for every fixed `w : V`. -/
theorem continuous_drift_apply_of_coerciveMonotone (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {p f K Cgrow : ℝ} (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow)
    (hhemi : IsHemicontinuous A) (hmon : IsVariationalMonotone ι A B K)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) (w : V) :
    Continuous (fun v : V ↦ A v w) := by
  have hH4 : ∀ u : V, ‖A u‖ ≤ f ^ ((p - 1) / p) + Cgrow ^ ((p - 1) / p) * ‖u‖ ^ (p - 1) :=
    norm_drift_le_of_growth hp hf hC hgrow
  have hc₃ : 0 ≤ Cgrow ^ ((p - 1) / p) := Real.rpow_nonneg hC _
  have hH2 : ∀ u v : V, 2 * (A u - A v) (u - v) ≤ K * ‖ι (u - v)‖ ^ 2 := fun u v ↦ by
    linarith [hmon.two_mul_sub_add_hilbertSchmidtNorm_sq_le u v,
      sq_nonneg (B u - B v).hilbertSchmidtNorm]
  rw [continuous_iff_continuousAt]; intro v
  let R : ℝ := max 0 (f ^ ((p - 1) / p)) + Cgrow ^ ((p - 1) / p) * (‖v‖ + 1) ^ (p - 1)
  have hbd : ∀ u ∈ Metric.closedBall v 1, ‖A u‖ ≤ R :=
    fun u hu ↦ norm_closedBall_bound hp hc₃ hH4 hu
  let g : V → WeakDual ℝ V := fun u ↦ StrongDual.toWeakDual (A u)
  have hg_lim : Tendsto g (𝓝 v) (𝓝 (g v)) := by
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ V)
        R).tendsto_nhds_of_unique_mapClusterPt
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds v zero_lt_one)
        fun u hu ↦ by simpa [g] using hbd u hu) fun η _ hcl ↦ DFunLike.ext η (g v) fun z ↦ ?_
    suffices hle : ∀ y : V, η y - A v y ≤ 0 by
      have h2 : -(η z - A v z) ≤ 0 := by simpa [map_neg] using hle (-z)
      simp only [g, StrongDual.toWeakDual_apply]; linarith [hle z]
    intro y
    have hε_le : ∀ ε > (0 : ℝ), η y - A (v - ε • y) y ≤ (max 0 K * ‖ι y‖ ^ 2 / 2) * ε := by
      intro ε hε; set vε := v - ε • y
      have h_cl_real : ∀ δ > (0 : ℝ), 2 * ε * (η y - A vε y) ≤
          max 0 K * ε ^ 2 * ‖ι y‖ ^ 2 + δ := fun δ hδ ↦ by
        let rhs : V → ℝ := fun u ↦
          max 0 K * ‖ι ((u - v) + ε • y)‖ ^ 2 + 2 * R * ‖u - v‖ + 2 * A vε (u - v)
        have hrhs_lim : Tendsto rhs (𝓝 v) (𝓝 (max 0 K * ε ^ 2 * ‖ι y‖ ^ 2)) := by
          have hc : Continuous rhs := by fun_prop
          simpa [rhs, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, mul_assoc, mul_left_comm]
            using hc.tendsto v
        refine isClosed_Iic.mem_of_mapClusterPt (hcl.continuousAt_comp (continuous_const.mul
          ((WeakDual.continuous_eval (f := fun x : WeakDual ℝ V ↦ x) continuous_id y).sub
            continuous_const)).continuousAt) ?_
        filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one,
          hrhs_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hδ))] with u hu₁ hu₂
        rw [mem_Iic]; simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, g,
          StrongDual.toWeakDual_apply]
        have hm := hH2 u vε; rw [sub_apply] at hm
        have hsub : u - vε = (u - v) + ε • y := by dsimp only [vε]; abel
        have hAu : -(R * ‖u - v‖) ≤ A u (u - v) := by
          nlinarith [(neg_le_abs _).trans ((A u).le_opNorm (u - v)), hbd u hu₁, norm_nonneg (u - v)]
        have hc_le : K * ‖ι (u - vε)‖ ^ 2 ≤ max 0 K * ‖ι ((u - v) + ε • y)‖ ^ 2 :=
          hsub ▸ mul_le_mul_of_nonneg_right (le_max_right 0 K) (sq_nonneg _)
        rw [show A u (u - vε) - A vε (u - vε) =
            A u (u - v) + ε * A u y - A vε (u - v) - ε * A vε y by
          rw [hsub, map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]; ring] at hm
        dsimp only [rhs] at hu₂; linarith
      have h2ε : 2 * ε * (η y - A vε y) ≤ max 0 K * ε ^ 2 * ‖ι y‖ ^ 2 :=
        le_of_forall_pos_lt_add fun δ hδ ↦ (h_cl_real (δ / 2) (half_pos hδ)).trans_lt (by linarith)
      have hdiv : η y - A vε y ≤ (max 0 K * ε ^ 2 * ‖ι y‖ ^ 2) / (2 * ε) :=
        (le_div_iff₀ (by positivity : 0 < 2 * ε)).mpr (by linarith)
      exact hdiv.trans_eq (by field_simp)
    have h_hemi : Tendsto (fun r : ℝ ↦ η y - A (v + (-r) • y) y) (𝓝[>] 0) (𝓝 (η y - A v y)) := by
      have hc : Continuous (fun r : ℝ ↦ η y - A (v + (-r) • y) y) :=
        continuous_const.sub ((hhemi v y y).comp continuous_neg)
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have h_rhs : Tendsto (fun r : ℝ ↦ (max 0 K * ‖ι y‖ ^ 2 / 2) * r) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ (max 0 K * ‖ι y‖ ^ 2 / 2) * r) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    refine le_of_tendsto_of_tendsto h_hemi h_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [sub_eq_add_neg, neg_smul] using hε_le ε hε
  exact ((WeakDual.continuous_eval continuous_id w).tendsto (g v)).comp hg_lim

/-- **Hilbert–Schmidt norm continuity of diffusion**: under monotonicity and polynomial dual
growth, `‖B u - B v‖_HS → 0` as `u → v` in `V`. -/
theorem tendsto_hilbertSchmidtNorm_diffusion_of_coerciveMonotone (ι : V →L[ℝ] H)
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p f K Cgrow : ℝ}
    (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow) (hmon : IsVariationalMonotone ι A B K)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) (v : V) :
    Tendsto (fun u : V ↦ (B u - B v).hilbertSchmidtNorm) (𝓝 v) (𝓝 0) := by
  have hH4 : ∀ u : V, ‖A u‖ ≤ f ^ ((p - 1) / p) + Cgrow ^ ((p - 1) / p) * ‖u‖ ^ (p - 1) :=
    norm_drift_le_of_growth hp hf hC hgrow
  have hc₃ : 0 ≤ Cgrow ^ ((p - 1) / p) := Real.rpow_nonneg hC _
  let R : ℝ := max 0 (f ^ ((p - 1) / p)) + Cgrow ^ ((p - 1) / p) * (‖v‖ + 1) ^ (p - 1)
  have hbd : ∀ u ∈ Metric.closedBall v 1, ‖A u‖ ≤ R :=
    fun u hu ↦ norm_closedBall_bound hp hc₃ hH4 hu
  let bnd : V → ℝ := fun u ↦ max 0 K * (‖ι‖ * ‖u - v‖) ^ 2 + 4 * R * ‖u - v‖
  have hbnd_lim : Tendsto (fun u ↦ Real.sqrt (bnd u)) (𝓝 v) (𝓝 0) := by
    have hcont : Continuous (fun u : V ↦ Real.sqrt (bnd u)) := by fun_prop
    simpa [bnd] using hcont.tendsto v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd_lim
    (Eventually.of_forall fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_
  filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one] with u hu
  have hm := hmon.two_mul_sub_add_hilbertSchmidtNorm_sq_le u v
  rw [sub_apply] at hm
  have hAu : -(R * ‖u - v‖) ≤ A u (u - v) := by
    nlinarith [(neg_le_abs _).trans ((A u).le_opNorm (u - v)), hbd u hu, norm_nonneg (u - v)]
  have hAv_le : A v (u - v) ≤ R * ‖u - v‖ :=
    ((le_abs_self _).trans ((A v).le_opNorm (u - v))).trans
      (mul_le_mul_of_nonneg_right (hbd v (Metric.mem_closedBall_self zero_le_one)) (norm_nonneg _))
  have hc_le : K * ‖ι (u - v)‖ ^ 2 ≤ max 0 K * (‖ι‖ * ‖u - v‖) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 K) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm (u - v)) 2)
        (le_max_left 0 K))
  rw [← Real.sqrt_sq (B u - B v).hilbertSchmidtNorm_nonneg]
  exact Real.sqrt_le_sqrt (by dsimp only [bnd]; linarith)

/-- Column-space continuity of `v ↦ hsToColumns e (B v)` under monotonicity and dual growth. -/
theorem continuous_hsToColumns_diffusion_of_coerciveMonotone {κ : Type*} [CompleteSpace H]
    (e : HilbertBasis κ ℝ U)
    (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p f K Cgrow : ℝ}
    (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow) (hmon : IsVariationalMonotone ι A B K)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) :
    Continuous (fun v : V ↦ hsToColumns e (B v)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ u : V, ‖hsToColumns e (B u) - hsToColumns e (B v)‖ =
      (B u - B v).hilbertSchmidtNorm := fun u ↦ by
    rw [← e.hilbertSchmidtNorm_columnOperator, map_sub,
      columnOperator_hsToColumns e (hmon.isHilbertSchmidt u),
      columnOperator_hsToColumns e (hmon.isHilbertSchmidt v)]
  simp_rw [hnorm]
  exact tendsto_hilbertSchmidtNorm_diffusion_of_coerciveMonotone ι hp hf hC hmon hgrow v

end OperatorContinuity

/-! ### Nested finite-dimensional Galerkin subspaces, lifts, projections, and coefficients -/

section GalerkinSubspaces

variable {κ U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nested finite-dimensional Galerkin subspace `S_n = span {d 0, ..., d (n - 1)} ⊂ V`. -/
noncomputable def galerkinSubspace (d : ℕ → V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (d '' Iio n)

/-- Embedded finite-dimensional Galerkin subspace `H_n = ι(S_n) ⊂ H`. -/
noncomputable def galerkinHilbert (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) : Submodule ℝ H :=
  (galerkinSubspace d n).map ι.toLinearMap

instance instFiniteDimensionalGalerkinSubspace (d : ℕ → V) (n : ℕ) :
    FiniteDimensional ℝ (galerkinSubspace d n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image d)

instance instFiniteDimensionalGalerkinHilbert (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) :
    FiniteDimensional ℝ (galerkinHilbert ι d n) :=
  Module.Finite.map (galerkinSubspace d n) ι.toLinearMap

theorem galerkinSubspace_mono (d : ℕ → V) {m n : ℕ} (h : m ≤ n) :
    galerkinSubspace d m ≤ galerkinSubspace d n :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem galerkinHilbert_mono (ι : V →L[ℝ] H) (d : ℕ → V) {m n : ℕ} (h : m ≤ n) :
    galerkinHilbert ι d m ≤ galerkinHilbert ι d n :=
  Submodule.map_mono (galerkinSubspace_mono d h)

theorem mem_galerkinSubspace_of_lt (d : ℕ → V) {i n : ℕ} (hi : i < n) :
    d i ∈ galerkinSubspace d n :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Continuous inverse lift `j_n : H_n →L[ℝ] V` of the injective Gelfand embedding `ι` on `H_n`. -/
noncomputable def galerkinLift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) : galerkinHilbert ι d n →L[ℝ] V :=
  ((galerkinSubspace d n).subtype.comp
    ((galerkinSubspace d n).equivMapOfInjective ι.toLinearMap hι_inj).symm.toLinearMap
      ).toContinuousLinearMap

@[simp]
theorem embed_galerkinLift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (x : galerkinHilbert ι d n) :
    ι (galerkinLift ι hι_inj d n x) = x.val := by
  let e := (galerkinSubspace d n).equivMapOfInjective ι.toLinearMap hι_inj
  have h1 : e (e.symm x) = x := e.apply_symm_apply x
  have h2 : (e (e.symm x)).val = ι (e.symm x).val := rfl
  change ι (e.symm x).val = x.val
  rw [← h2, h1]

theorem galerkinLift_mem (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (x : galerkinHilbert ι d n) :
    galerkinLift ι hι_inj d n x ∈ galerkinSubspace d n :=
  (((galerkinSubspace d n).equivMapOfInjective ι.toLinearMap hι_inj).symm x).property

theorem galerkinLift_mk_embed (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {v : V} (hv : v ∈ galerkinSubspace d n) :
    galerkinLift ι hι_inj d n ⟨ι v, ⟨v, hv, rfl⟩⟩ = v :=
  hι_inj (embed_galerkinLift ι hι_inj d n ⟨ι v, ⟨v, hv, rfl⟩⟩)

theorem norm_le_mul_norm_galerkinLift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (x : galerkinHilbert ι d n) :
    ‖x‖ ≤ ‖ι‖ * ‖galerkinLift ι hι_inj d n x‖ := by
  have h1 : ‖x‖ = ‖ι (galerkinLift ι hι_inj d n x)‖ := by
    rw [embed_galerkinLift]; rfl
  rw [h1]
  exact ι.le_opNorm _

/-- Orthogonal projection `Q_n : H →L[ℝ] H` onto the Galerkin Hilbert subspace `H_n`. -/
noncomputable def galerkinProj (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) : H →L[ℝ] H :=
  (galerkinHilbert ι d n).starProjection

theorem norm_galerkinProj_le_one (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) :
    ‖galerkinProj ι d n‖ ≤ 1 :=
  (galerkinHilbert ι d n).starProjection_norm_le

theorem galerkinProj_embed_eq_self (ι : V →L[ℝ] H) (d : ℕ → V) (n : ℕ) {v : V}
    (hv : v ∈ galerkinSubspace d n) : galerkinProj ι d n (ι v) = ι v :=
  (galerkinHilbert ι d n).starProjection_eq_self_iff.mpr ⟨v, hv, rfl⟩

/-- Strong convergence `Q_n h → h` in `H` whenever `d` is dense in `V` and `ι` has dense range. -/
theorem tendsto_galerkinProj (ι : V →L[ℝ] H) (d : ℕ → V) (hd : DenseRange d)
    (hι_dense : DenseRange ι) (h : H) :
    Tendsto (fun n ↦ galerkinProj ι d n h) atTop (𝓝 h) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hι_dense h (ε / 4) (by positivity)
  have hC : 0 < ‖ι‖ + 1 := by positivity
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd v (ε / (4 * (‖ι‖ + 1))) (div_pos hε (by positivity))
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  have hdk_mem : d k ∈ galerkinSubspace d n := mem_galerkinSubspace_of_lt d (Nat.lt_of_succ_le hn)
  have hfix : galerkinProj ι d n (ι (d k)) = ι (d k) := galerkinProj_embed_eq_self ι d n hdk_mem
  have hdist_ι : ‖ι (d k) - h‖ < ε / 2 := by
    have h1 : ‖ι (d k) - ι v‖ ≤ ‖ι‖ * ‖d k - v‖ := by rw [← map_sub]; exact ι.le_opNorm _
    have h2 : ‖d k - v‖ < ε / (4 * (‖ι‖ + 1)) := by rwa [← dist_eq_norm, dist_comm]
    have h3 : ‖ι‖ * ‖d k - v‖ < ε / 4 := by
      calc ‖ι‖ * ‖d k - v‖ ≤ ‖ι‖ * (ε / (4 * (‖ι‖ + 1))) :=
            mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        _ < (‖ι‖ + 1) * (ε / (4 * (‖ι‖ + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε / 4 := by field_simp [hC.ne']
    have h4 : ‖ι v - h‖ < ε / 4 := by rwa [← dist_eq_norm, dist_comm]
    calc ‖ι (d k) - h‖ = ‖(ι (d k) - ι v) + (ι v - h)‖ := by abel_nf
      _ ≤ ‖ι (d k) - ι v‖ + ‖ι v - h‖ := norm_add_le _ _
      _ < ε / 2 := by linarith
  have hproj_le : ‖galerkinProj ι d n (h - ι (d k))‖ ≤ ‖h - ι (d k)‖ :=
    ((galerkinProj ι d n).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_galerkinProj_le_one ι d n))
  rw [dist_eq_norm]
  calc ‖galerkinProj ι d n h - h‖
      = ‖galerkinProj ι d n (h - ι (d k)) + (ι (d k) - h)‖ := by
        rw [map_sub, hfix]; abel_nf
    _ ≤ ‖galerkinProj ι d n (h - ι (d k))‖ + ‖ι (d k) - h‖ := norm_add_le _ _
    _ ≤ ‖h - ι (d k)‖ + ‖ι (d k) - h‖ := add_le_add hproj_le le_rfl
    _ = 2 * ‖ι (d k) - h‖ := by rw [norm_sub_rev]; ring
    _ < ε := by linarith

/-- Finite-dimensional Galerkin drift vector `b_n(x) ∈ H_n` satisfying
`⟪b_n(x), y⟫ = A (j_n x) (j_n y)` for all `x, y : H_n`. -/
noncomputable def galerkinDriftVec (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (A : V → StrongDual ℝ V) (x : galerkinHilbert ι d n) :
    galerkinHilbert ι d n :=
  let b := stdOrthonormalBasis ℝ (galerkinHilbert ι d n)
  let j := galerkinLift ι hι_inj d n
  ∑ i, (A (j x) (j (b i))) • b i

theorem inner_galerkinDriftVec (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (A : V → StrongDual ℝ V) (x y : galerkinHilbert ι d n) :
    ⟪galerkinDriftVec ι hι_inj d n A x, y⟫_ℝ =
      A (galerkinLift ι hι_inj d n x) (galerkinLift ι hι_inj d n y) := by
  let b := stdOrthonormalBasis ℝ (galerkinHilbert ι d n)
  let j := galerkinLift ι hι_inj d n
  have hsum : y = ∑ i, ⟪b i, y⟫_ℝ • b i := (b.sum_repr' y).symm
  calc ⟪galerkinDriftVec ι hι_inj d n A x, y⟫_ℝ
      = ∑ i, A (j x) (j (b i)) * ⟪b i, y⟫_ℝ := by
        simp [galerkinDriftVec, b, j, sum_inner, real_inner_smul_left]
    _ = A (j x) (j (∑ i, ⟪b i, y⟫_ℝ • b i)) := by
        simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = A (j x) (j y) := by rw [← hsum]

theorem norm_galerkinDriftVec_le (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (A : V → StrongDual ℝ V) (x : galerkinHilbert ι d n) :
    ‖galerkinDriftVec ι hι_inj d n A x‖ ≤
      ‖galerkinLift ι hι_inj d n‖ * ‖A (galerkinLift ι hι_inj d n x)‖ := by
  let v := galerkinDriftVec ι hι_inj d n A x
  let j := galerkinLift ι hι_inj d n
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0]; positivity
  · have hsq : ‖v‖ * ‖v‖ = A (j x) (j v) := by
      rw [← real_inner_self_eq_norm_mul_norm, inner_galerkinDriftVec]
    have hle : ‖v‖ * ‖v‖ ≤ ‖A (j x)‖ * (‖j‖ * ‖v‖) := by
      rw [hsq]
      exact ((le_abs_self _).trans ((A (j x)).le_opNorm (j v))).trans
        (mul_le_mul_of_nonneg_left (j.le_opNorm v) (norm_nonneg _))
    nlinarith

/-- Finite-dimensional Galerkin diffusion operator `σ_n(x) = P_n ∘ B(j_n x) : U →L[ℝ] H_n`. -/
noncomputable def galerkinDiffOp (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) (B : V → (U →L[ℝ] H)) (x : galerkinHilbert ι d n) :
    U →L[ℝ] galerkinHilbert ι d n :=
  (galerkinHilbert ι d n).orthogonalProjectionOnto.comp (B (galerkinLift ι hι_inj d n x))

theorem isHilbertSchmidt_comp_left_of_norm_le_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L : H₁ →L[ℝ] H₂} (hL : ‖L‖ ≤ 1) {T : U →L[ℝ] H₁} (hT : T.IsHilbertSchmidt) :
    (L.comp T).IsHilbertSchmidt ∧ (L.comp T).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm := by
  refine ⟨hT.comp_left L, ?_⟩
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le L T
    (ContinuousLinearMap.id ℝ U) b (hT.hilbertSchmidtEnergy_ne_top b)
  rw [ContinuousLinearMap.comp_id] at hle
  exact (hle.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg L) T.hilbertSchmidtNorm_nonneg)
    ContinuousLinearMap.norm_id_le)).trans
    (mul_le_of_le_one_left T.hilbertSchmidtNorm_nonneg hL)

theorem isHilbertSchmidt_galerkinDiffOp (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {B : V → (U →L[ℝ] H)} {x : galerkinHilbert ι d n}
    (hB : (B (galerkinLift ι hι_inj d n x)).IsHilbertSchmidt) :
    (galerkinDiffOp ι hι_inj d n B x).IsHilbertSchmidt :=
  hB.comp_left _

theorem hilbertSchmidtNorm_galerkinDiffOp_le [CompleteSpace H]
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {B : V → (U →L[ℝ] H)} {x : galerkinHilbert ι d n}
    (hB : (B (galerkinLift ι hι_inj d n x)).IsHilbertSchmidt) :
    (galerkinDiffOp ι hι_inj d n B x).hilbertSchmidtNorm ≤
      (B (galerkinLift ι hι_inj d n x)).hilbertSchmidtNorm :=
  (isHilbertSchmidt_comp_left_of_norm_le_one
    (galerkinHilbert ι d n).orthogonalProjectionOnto_norm_le hB).2

theorem hilbertSchmidtNorm_galerkinDiffOp_sub_le [CompleteSpace H]
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {B : V → (U →L[ℝ] H)} {x y : galerkinHilbert ι d n}
    (hBx : (B (galerkinLift ι hι_inj d n x)).IsHilbertSchmidt)
    (hBy : (B (galerkinLift ι hι_inj d n y)).IsHilbertSchmidt) :
    (galerkinDiffOp ι hι_inj d n B x - galerkinDiffOp ι hι_inj d n B y).hilbertSchmidtNorm ≤
      (B (galerkinLift ι hι_inj d n x) - B (galerkinLift ι hι_inj d n y)).hilbertSchmidtNorm := by
  have hsub : galerkinDiffOp ι hι_inj d n B x - galerkinDiffOp ι hι_inj d n B y =
      (galerkinHilbert ι d n).orthogonalProjectionOnto.comp
        (B (galerkinLift ι hι_inj d n x) - B (galerkinLift ι hι_inj d n y)) := by
    simp [galerkinDiffOp, ContinuousLinearMap.comp_sub]
  rw [hsub]
  exact (isHilbertSchmidt_comp_left_of_norm_le_one
    (galerkinHilbert ι d n).orthogonalProjectionOnto_norm_le (hBx.sub hBy)).2

theorem continuous_galerkinDriftVec (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)}
    {p f K Cgrow : ℝ} (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow)
    (hhemi : IsHemicontinuous A) (hmon : IsVariationalMonotone ι A B K)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) :
    Continuous (galerkinDriftVec ι hι_inj d n A) := by
  unfold galerkinDriftVec
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact Continuous.smul
    ((continuous_drift_apply_of_coerciveMonotone ι hp hf hC hhemi hmon hgrow _).comp
      (galerkinLift ι hι_inj d n).continuous)
    continuous_const

theorem continuous_hsToColumns_galerkinDiffOp [CompleteSpace H] (e : HilbertBasis κ ℝ U)
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p f K Cgrow : ℝ}
    (hp : 1 < p) (hf : 0 ≤ f) (hC : 0 ≤ Cgrow) (hmon : IsVariationalMonotone ι A B K)
    (hgrow : ∀ v : V, ‖A v‖ ^ (p / (p - 1)) ≤ f + Cgrow * ‖v‖ ^ p) :
    Continuous (fun x : galerkinHilbert ι d n ↦
      hsToColumns e (galerkinDiffOp ι hι_inj d n B x)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ x : galerkinHilbert ι d n,
      ‖hsToColumns e (galerkinDiffOp ι hι_inj d n B x) -
        hsToColumns e (galerkinDiffOp ι hι_inj d n B y)‖ ≤
      (B (galerkinLift ι hι_inj d n x) - B (galerkinLift ι hι_inj d n y)).hilbertSchmidtNorm := by
    intro x
    have hhsx := isHilbertSchmidt_galerkinDiffOp ι hι_inj d n (B := B) (x := x)
      (hmon.isHilbertSchmidt _)
    have hhsy := isHilbertSchmidt_galerkinDiffOp ι hι_inj d n (B := B) (x := y)
      (hmon.isHilbertSchmidt _)
    rw [← e.hilbertSchmidtNorm_columnOperator, map_sub,
      columnOperator_hsToColumns e hhsx, columnOperator_hsToColumns e hhsy]
    exact hilbertSchmidtNorm_galerkinDiffOp_sub_le ι hι_inj d n
      (hmon.isHilbertSchmidt _) (hmon.isHilbertSchmidt _)
  have hlim := (tendsto_hilbertSchmidtNorm_diffusion_of_coerciveMonotone ι hp hf hC hmon hgrow
    (galerkinLift ι hι_inj d n y)).comp (galerkinLift ι hι_inj d n).continuous.continuousAt.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hnorm)

theorem isStronglyProgressiveOn_galerkinDriftVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {A : ℝ≥0 → Ω → V → StrongDual ℝ V}
    (hA_prog : ∀ u w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω u w))
    (x : galerkinHilbert ι d n) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ galerkinDriftVec ι hι_inj d n (A t ω) x) := by
  intro t ht
  unfold galerkinDriftVec
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  exact (hA_prog _ _ t ht).smul stronglyMeasurable_const

theorem isStronglyProgressiveOn_hsToColumns_galerkinDiffOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace.SeparableSpace U] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    (hB_prog : ∀ u : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω u))
    (hB_hs : ∀ t ≤ T, ∀ ω, ∀ u : V, (B t ω u).IsHilbertSchmidt)
    (x : galerkinHilbert ι d n) :
    IsStronglyProgressiveOn ℱ T
      (fun t ω ↦ hsToColumns e (galerkinDiffOp ι hι_inj d n (B t ω) x)) := by
  have hcomp_prog : IsStronglyProgressiveOn ℱ T
      (fun t ω ↦ galerkinDiffOp ι hι_inj d n (B t ω) x) := by
    intro t ht
    let P_n := (galerkinHilbert ι d n).orthogonalProjectionOnto
    let L : (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] galerkinHilbert ι d n) :=
      ContinuousLinearMap.compL ℝ U H (galerkinHilbert ι d n) P_n
    exact L.continuous.comp_stronglyMeasurable (hB_prog (galerkinLift ι hι_inj d n x) t ht)
  exact hcomp_prog.comp_hsToColumns e fun t ht ω ↦
    isHilbertSchmidt_galerkinDiffOp ι hι_inj d n (hB_hs t ht ω _)

end GalerkinSubspaces

/-! ### Product tent mollification, Jensen inequalities, and radial cutoff -/

section TentMollifier

/-- Elementary 1D tent kernel `ψ_ε(s) = max 0 (ε - |s|) / ε^2` on `ℝ`. -/
noncomputable def tent1D (ε s : ℝ) : ℝ := max 0 (ε - |s|) / ε ^ 2

theorem tent1D_nonneg {ε : ℝ} (s : ℝ) : 0 ≤ tent1D ε s :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

theorem tent1D_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : tent1D ε s ≤ 1 / ε := by
  unfold tent1D
  rw [div_le_div_iff₀ (sq_pos_of_pos hε) hε]
  have h1 : max 0 (ε - |s|) ≤ ε := max_le hε.le (by linarith [abs_nonneg s])
  nlinarith

theorem tent1D_eq_zero_of_le_abs {ε s : ℝ} (h : ε ≤ |s|) : tent1D ε s = 0 := by
  unfold tent1D
  rw [max_eq_left (by linarith), zero_div]

theorem tent1D_continuous {ε : ℝ} : Continuous (tent1D ε) := by
  unfold tent1D; fun_prop

theorem tent1D_lipschitz {ε : ℝ} (hε : 0 < ε) (s₁ s₂ : ℝ) :
    |tent1D ε s₁ - tent1D ε s₂| ≤ (1 / ε ^ 2) * |s₁ - s₂| := by
  unfold tent1D
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hε)]
  have hmax : |max (0 : ℝ) (ε - |s₁|) - max 0 (ε - |s₂|)| ≤ |s₁ - s₂| := by
    have h1 : |(ε - |s₁|) - (ε - |s₂|)| ≤ |s₁ - s₂| := by
      rw [show (ε - |s₁|) - (ε - |s₂|) = |s₂| - |s₁| by ring]
      exact abs_abs_sub_abs_le s₂ s₁ |>.trans_eq (abs_sub_comm s₂ s₁)
    rw [abs_le] at h1 ⊢
    rcases le_total 0 (ε - |s₁|) with ha | ha <;> rcases le_total 0 (ε - |s₂|) with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> constructor <;> linarith
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hmax (sq_nonneg ε)

theorem integral_tent1D {ε : ℝ} (hε : 0 < ε) : ∫ s : ℝ, tent1D ε s = 1 := by
  have hsupp : Function.support (tent1D ε) ⊆ Icc (-ε) ε := fun s hs ↦ by
    by_contra hnot
    have habs : ε ≤ |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hs (tent1D_eq_zero_of_le_abs habs)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
    by_contra hne; exact hs (hsupp hne)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hint_pos : IntervalIntegrable (fun s ↦ (ε - s) / ε ^ 2) volume 0 ε :=
    (Continuous.intervalIntegrable (by fun_prop) 0 ε)
  have hint_neg : IntervalIntegrable (fun s ↦ (ε + s) / ε ^ 2) volume (-ε) 0 :=
    (Continuous.intervalIntegrable (by fun_prop) (-ε) 0)
  have hint1 : IntervalIntegrable (tent1D ε) volume (-ε) 0 :=
    tent1D_continuous.intervalIntegrable (-ε) 0
  have hint2 : IntervalIntegrable (tent1D ε) volume 0 ε :=
    tent1D_continuous.intervalIntegrable 0 ε
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL : ∫ s in (-ε)..0, tent1D ε s = ∫ s in (-ε)..0, (ε + s) / ε ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    simp only [tent1D, abs_of_nonpos hs.2, sub_neg_eq_add,
      max_eq_right (by linarith [hs.1] : 0 ≤ ε + s)]
  have hR : ∫ s in (0 : ℝ)..ε, tent1D ε s = ∫ s in (0 : ℝ)..ε, (ε - s) / ε ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hε.le] at hs
    simp only [tent1D, abs_of_nonneg hs.1, max_eq_right (by linarith [hs.2] : 0 ≤ ε - s)]
  rw [hL, hR]
  have hF1 : ∫ s in (-ε)..0, (ε + s) / ε ^ 2 = 1 / 2 := by
    have hderiv : ∀ s ∈ uIcc (-ε) 0,
        HasDerivAt (fun x ↦ (ε * x + x ^ 2 / 2) / ε ^ 2) ((ε + s) / ε ^ 2) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ε * x) ε s := by simpa using (hasDerivAt_id s).const_mul ε
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      exact (h1.add h2).div_const (ε ^ 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_neg]
    field_simp [hε.ne']; ring
  have hF2 : ∫ s in (0 : ℝ)..ε, (ε - s) / ε ^ 2 = 1 / 2 := by
    have hderiv : ∀ s ∈ uIcc 0 ε,
        HasDerivAt (fun x ↦ (ε * x - x ^ 2 / 2) / ε ^ 2) ((ε - s) / ε ^ 2) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ε * x) ε s := by simpa using (hasDerivAt_id s).const_mul ε
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      exact (h1.sub h2).div_const (ε ^ 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pos]
    field_simp [hε.ne']; ring
  rw [hF1, hF2]; norm_num

/-- Product tent kernel `φ_ε(z) = ∏_i ψ_ε(z_i)` on `Fin k → ℝ`. -/
noncomputable def tentProd {k : ℕ} (ε : ℝ) (z : Fin k → ℝ) : ℝ := ∏ i : Fin k, tent1D ε (z i)

theorem tentProd_nonneg {k : ℕ} {ε : ℝ} (z : Fin k → ℝ) : 0 ≤ tentProd ε z :=
  Finset.prod_nonneg fun _ _ ↦ tent1D_nonneg _

theorem tentProd_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Fin k → ℝ) :
    tentProd ε z ≤ (1 / ε) ^ k := by
  unfold tentProd
  calc ∏ i : Fin k, tent1D ε (z i) ≤ ∏ _i : Fin k, (1 / ε) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ tent1D_nonneg _) (fun i _ ↦ tent1D_le hε (z i))
    _ = (1 / ε) ^ k := by simp

theorem tentProd_continuous {k : ℕ} {ε : ℝ} : Continuous (tentProd (k := k) ε) := by
  unfold tentProd
  exact continuous_finsetProd _ fun i _ ↦ tent1D_continuous.comp (continuous_apply i)

theorem tentProd_eq_zero_of_not_mem {k : ℕ} {ε : ℝ} {z : Fin k → ℝ}
    (hz : z ∉ Set.pi univ (fun _ : Fin k ↦ Icc (-ε) ε)) : tentProd ε z = 0 := by
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall, mem_Icc, not_and_or,
    not_le] at hz
  obtain ⟨i, hi⟩ := hz
  have habs : ε ≤ |z i| := by
    rcases hi with h1 | h2
    · linarith [neg_le_abs (z i)]
    · linarith [le_abs_self (z i)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (tent1D_eq_zero_of_le_abs habs)

theorem integral_tentProd {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Fin k → ℝ, tentProd ε z = 1 := by
  unfold tentProd
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (tent1D ε), integral_tent1D hε, one_pow]

theorem tentProd_lipschitz {k : ℕ} {ε : ℝ} (hε : 0 < ε) (z w : Fin k → ℝ) :
    |tentProd ε z - tentProd ε w| ≤ (k : ℝ) * (1 / ε) ^ (k + 1) * ‖z - w‖ := by
  have hstep : ∀ s : Finset (Fin k),
      |∏ i ∈ s, tent1D ε (z i) - ∏ i ∈ s, tent1D ε (w i)| ≤
        (s.card : ℝ) * (1 / ε) ^ (s.card + 1) * ‖z - w‖ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hdecomp : tent1D ε (z a) * (∏ i ∈ s, tent1D ε (z i)) -
          tent1D ε (w a) * (∏ i ∈ s, tent1D ε (w i)) =
          (tent1D ε (z a) - tent1D ε (w a)) * (∏ i ∈ s, tent1D ε (z i)) +
          tent1D ε (w a) * (∏ i ∈ s, tent1D ε (z i) - ∏ i ∈ s, tent1D ε (w i)) := by ring
      rw [hdecomp]
      have hp1 : |∏ i ∈ s, tent1D ε (z i)| ≤ (1 / ε) ^ s.card := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ tent1D_nonneg _)]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ tent1D_nonneg _)
          (fun i _ ↦ tent1D_le hε _)).trans_eq (by simp)
      have hdiff_a : |tent1D ε (z a) - tent1D ε (w a)| ≤ (1 / ε ^ 2) * ‖z - w‖ :=
        (tent1D_lipschitz hε (z a) (w a)).trans
          (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - w) a)
            (by positivity))
      have hwa : |tent1D ε (w a)| ≤ 1 / ε := by
        rw [abs_of_nonneg (tent1D_nonneg _)]; exact tent1D_le hε _
      have htri := abs_add_le
        ((tent1D ε (z a) - tent1D ε (w a)) * (∏ i ∈ s, tent1D ε (z i)))
        (tent1D ε (w a) * (∏ i ∈ s, tent1D ε (z i) - ∏ i ∈ s, tent1D ε (w i)))
      rw [abs_mul, abs_mul] at htri
      have hterm1 : |tent1D ε (z a) - tent1D ε (w a)| * |∏ i ∈ s, tent1D ε (z i)| ≤
          (1 / ε) ^ (s.card + 2) * ‖z - w‖ := by
        calc |tent1D ε (z a) - tent1D ε (w a)| * |∏ i ∈ s, tent1D ε (z i)|
            ≤ ((1 / ε ^ 2) * ‖z - w‖) * (1 / ε) ^ s.card :=
              mul_le_mul hdiff_a hp1 (abs_nonneg _) (by positivity)
          _ = (1 / ε) ^ (s.card + 2) * ‖z - w‖ := by
              rw [pow_add, pow_two]; ring
      have hterm2 : |tent1D ε (w a)| * |∏ i ∈ s, tent1D ε (z i) - ∏ i ∈ s, tent1D ε (w i)| ≤
          (s.card : ℝ) * (1 / ε) ^ (s.card + 2) * ‖z - w‖ := by
        calc |tent1D ε (w a)| * |∏ i ∈ s, tent1D ε (z i) - ∏ i ∈ s, tent1D ε (w i)|
            ≤ (1 / ε) * ((s.card : ℝ) * (1 / ε) ^ (s.card + 1) * ‖z - w‖) :=
              mul_le_mul hwa ih (abs_nonneg _) (by positivity)
          _ = (s.card : ℝ) * (1 / ε) ^ (s.card + 2) * ‖z - w‖ := by
              rw [show s.card + 2 = (s.card + 1) + 1 by omega, pow_succ]; ring
      push_cast
      linarith
  simpa [tentProd] using hstep Finset.univ

section MollifyHilbert

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Orthonormal coordinate map `E → (Fin (finrank ℝ E) → ℝ)`. -/
noncomputable def eucCoord (x : E) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i ↦ ((stdOrthonormalBasis ℝ E).repr x).ofLp i

/-- Orthonormal reconstruction map `(Fin (finrank ℝ E) → ℝ) → E`. -/
noncomputable def eucLift (z : Fin (Module.finrank ℝ E) → ℝ) : E :=
  (stdOrthonormalBasis ℝ E).repr.symm (WithLp.toLp 2 z)

theorem eucLift_eucCoord (x : E) : eucLift (eucCoord x) = x := by
  change (stdOrthonormalBasis ℝ E).repr.symm ((stdOrthonormalBasis ℝ E).repr x) = x
  exact (stdOrthonormalBasis ℝ E).repr.symm_apply_apply x

theorem eucCoord_eucLift (z : Fin (Module.finrank ℝ E) → ℝ) : eucCoord (eucLift z) = z := by
  ext i; simp [eucLift, eucCoord]

theorem eucLift_sub (z w : Fin (Module.finrank ℝ E) → ℝ) :
    eucLift (z - w) = eucLift z - eucLift w := by
  simp [eucLift]

theorem norm_eucCoord_sub_le (x y : E) : ‖eucCoord x - eucCoord y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h1 : ‖(eucCoord x - eucCoord y) i‖ = ‖((stdOrthonormalBasis ℝ E).repr (x - y)).ofLp i‖ := by
    simp [eucCoord]
  rw [h1]
  exact (PiLp.norm_apply_le ((stdOrthonormalBasis ℝ E).repr (x - y)) i).trans_eq
    ((stdOrthonormalBasis ℝ E).repr.norm_map (x - y))

theorem norm_eucLift_le (z : Fin (Module.finrank ℝ E) → ℝ) :
    ‖eucLift z‖ ≤ Real.sqrt (Module.finrank ℝ E) * ‖z‖ := by
  rw [eucLift, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (Module.finrank ℝ E), ‖z i‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ‖z‖ ^ 2 := by
    calc ∑ i : Fin (Module.finrank ℝ E), ‖z i‖ ^ 2
        ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = (Module.finrank ℝ E : ℝ) * ‖z‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ‖z i‖ ^ 2)
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Module.finrank ℝ E) * ‖z‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem continuous_eucLift : Continuous (eucLift (E := E)) := by
  unfold eucLift
  exact (stdOrthonormalBasis ℝ E).repr.symm.continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ))

/-- Product tent mollification of a map `G : E → F` at radius `ε > 0`. -/
noncomputable def mollifyH (ε : ℝ) (G : E → F) (x : E) : F :=
  ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z • G (x - eucLift z)

omit [CompleteSpace F] in
theorem mollifyH_def (ε : ℝ) (G : E → F) (x : E) :
    mollifyH ε G x =
      ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z • G (x - eucLift z) := rfl

omit [CompleteSpace F] in
theorem integrable_tentProd_smul (ε : ℝ) {G : E → F} (hG : Continuous G) (x : E) :
    Integrable (fun z : Fin (Module.finrank ℝ E) → ℝ ↦ tentProd ε z • G (x - eucLift z)) := by
  let K : Set (Fin (Module.finrank ℝ E) → ℝ) := Set.pi univ (fun _ ↦ Icc (-ε) ε)
  have hK_cpct : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun z : Fin (Module.finrank ℝ E) → ℝ ↦
      tentProd ε z • G (x - eucLift z)) :=
    tentProd_continuous.smul (hG.comp (continuous_const.sub continuous_eucLift))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK_cpct fun z hz ↦ ?_)
  by_contra hnot
  exact hz (by simp [tentProd_eq_zero_of_not_mem hnot])

omit [CompleteSpace F] in
theorem mollifyH_eq_setIntegral_box (ε : ℝ) (G : E → F) (x : E) :
    mollifyH ε G x =
      ∫ z in Set.pi univ (fun _ : Fin (Module.finrank ℝ E) ↦ Icc (-ε) ε),
        tentProd ε z • G (x - eucLift z) := by
  unfold mollifyH
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp [tentProd_eq_zero_of_not_mem hz]

omit [CompleteSpace F] in
theorem mollifyH_eq_integral_sub {ε : ℝ} (G : E → F) (x : E) :
    mollifyH ε G x =
      ∫ w : Fin (Module.finrank ℝ E) → ℝ, tentProd ε (eucCoord x - w) • G (eucLift w) := by
  unfold mollifyH
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun z : Fin (Module.finrank ℝ E) → ℝ ↦ tentProd ε z • G (x - eucLift z))
    volume (eucCoord x)
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [eucLift_sub, eucLift_eucCoord, sub_sub_cancel]

omit [CompleteSpace F] in
/-- Uniform bound on `mollifyH ε G x` from a bound on `G` on the `√k · ε` neighborhood of `x`. -/
theorem norm_mollifyH_le {ε M : ℝ} (hε : 0 < ε) {G : E → F} (hG : Continuous G)
    {x : E} (hbd : ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      z ∈ Set.pi univ (fun _ ↦ Icc (-ε) ε) → ‖G (x - eucLift z)‖ ≤ M) :
    ‖mollifyH ε G x‖ ≤ M := by
  have hint := integrable_tentProd_smul ε hG x
  have htp_int : Integrable (tentProd (k := Module.finrank ℝ E) ε) := by
    have h1 := integrable_tentProd_smul (E := E) (F := ℝ) (G := fun _ ↦ (1 : ℝ))
      ε continuous_const (0 : E)
    simpa [smul_eq_mul] using h1
  calc ‖mollifyH ε G x‖
      ≤ ∫ z : Fin (Module.finrank ℝ E) → ℝ, ‖tentProd ε z • G (x - eucLift z)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z * M := by
        refine integral_mono hint.norm (htp_int.mul_const M) fun z ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (tentProd_nonneg z)]
        by_cases hz : z ∈ Set.pi univ (fun _ : Fin (Module.finrank ℝ E) ↦ Icc (-ε) ε)
        · exact mul_le_mul_of_nonneg_left (hbd z hz) (tentProd_nonneg z)
        · simp [tentProd_eq_zero_of_not_mem hz]
    _ = M := by rw [integral_mul_const, integral_tentProd hε, one_mul]

omit [CompleteSpace F] in
/-- Local Lipschitz bound for `mollifyH ε G` on balls `‖x‖, ‖y‖ ≤ R` with explicit constant
depending only on `(finrank E, ε, R, M)`. -/
theorem norm_mollifyH_sub_le {ε R M : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    {G : E → F} (hG : Continuous G)
    (hbd : ∀ y : E, ‖y‖ ≤ Real.sqrt (Module.finrank ℝ E) * (R + ε) → ‖G y‖ ≤ M)
    {x₁ x₂ : E} (hx₁ : ‖x₁‖ ≤ R) (hx₂ : ‖x₂‖ ≤ R) :
    ‖mollifyH ε G x₁ - mollifyH ε G x₂‖ ≤
      (2 * (R + ε)) ^ Module.finrank ℝ E *
        ((Module.finrank ℝ E : ℝ) * (1 / ε) ^ (Module.finrank ℝ E + 1) * M) * ‖x₁ - x₂‖ := by
  let k := Module.finrank ℝ E
  let B : Set (Fin k → ℝ) := Set.pi univ (fun _ ↦ Icc (-(R + ε)) (R + ε))
  have hint1 : Integrable (fun w : Fin k → ℝ ↦ tentProd ε (eucCoord x₁ - w) • G (eucLift w)) := by
    have h0 := (integrable_tentProd_smul ε hG x₁).comp_sub_left (eucCoord x₁)
    refine h0.congr (Eventually.of_forall fun w ↦ ?_)
    simp [eucLift_sub, eucLift_eucCoord]
  have hint2 : Integrable (fun w : Fin k → ℝ ↦ tentProd ε (eucCoord x₂ - w) • G (eucLift w)) := by
    have h0 := (integrable_tentProd_smul ε hG x₂).comp_sub_left (eucCoord x₂)
    refine h0.congr (Eventually.of_forall fun w ↦ ?_)
    simp [eucLift_sub, eucLift_eucCoord]
  rw [mollifyH_eq_integral_sub, mollifyH_eq_integral_sub, ← integral_sub hint1 hint2]
  have hzero_out : ∀ w ∉ B,
      tentProd ε (eucCoord x₁ - w) • G (eucLift w) -
        tentProd ε (eucCoord x₂ - w) • G (eucLift w) = 0 := by
    intro w hw
    have hnot : ∀ x : E, ‖x‖ ≤ R →
        eucCoord x - w ∉ Set.pi univ (fun _ : Fin k ↦ Icc (-ε) ε) := by
      intro x hx hmem
      apply hw
      intro i _
      have hi := hmem i (mem_univ i)
      have hxi : |eucCoord x i| ≤ R := by
        have hle := norm_eucCoord_sub_le x 0
        have h0 : eucCoord (0 : E) = 0 := by ext j; simp [eucCoord]
        rw [h0, sub_zero, sub_zero] at hle
        have hcoord : |eucCoord x i| ≤ ‖eucCoord x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (eucCoord x) i
        exact hcoord.trans (hle.trans hx)
      rw [abs_le] at hxi
      simp only [Pi.sub_apply, mem_Icc] at hi ⊢
      constructor <;> linarith
    rw [tentProd_eq_zero_of_not_mem (hnot x₁ hx₁), tentProd_eq_zero_of_not_mem (hnot x₂ hx₂)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hvol : (volume B).toReal = (2 * (R + ε)) ^ k := by
    have hpi : volume B = ∏ _i : Fin k, volume (Icc (-(R + ε)) (R + ε)) :=
      Measure.pi_pi _ _
    rw [hpi, ENNReal.toReal_prod]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have hB_fin : volume B ≠ ∞ := by
    have hpi : volume B = ∏ _i : Fin k, volume (Icc (-(R + ε)) (R + ε)) := Measure.pi_pi _ _
    rw [hpi]
    exact ENNReal.prod_ne_top fun _ _ ↦ measure_Icc_lt_top.ne
  let Lc : ℝ := (k : ℝ) * (1 / ε) ^ (k + 1) * M * ‖x₁ - x₂‖
  calc ‖∫ w in B, (tentProd ε (eucCoord x₁ - w) • G (eucLift w) -
          tentProd ε (eucCoord x₂ - w) • G (eucLift w))‖
      ≤ ∫ w in B, ‖tentProd ε (eucCoord x₁ - w) • G (eucLift w) -
          tentProd ε (eucCoord x₂ - w) • G (eucLift w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _w in B, Lc := by
        refine setIntegral_mono_on (hint1.sub hint2).norm.integrableOn
          (integrableOn_const hB_fin) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
          fun w hw ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hlip := (tentProd_lipschitz hε (eucCoord x₁ - w) (eucCoord x₂ - w)).trans
          (mul_le_mul_of_nonneg_left (by
            simpa [sub_sub_sub_cancel_right] using norm_eucCoord_sub_le x₁ x₂) (by positivity))
        have hw_norm : ‖w‖ ≤ R + ε := by
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i
          have hi := hw i (mem_univ i)
          rw [Real.norm_eq_abs, abs_le]
          exact hi
        have hGw : ‖G (eucLift w)‖ ≤ M :=
          hbd (eucLift w) ((norm_eucLift_le w).trans
            (mul_le_mul_of_nonneg_left hw_norm (Real.sqrt_nonneg _)))
        have hprod := mul_le_mul hlip hGw (norm_nonneg _) (by positivity)
        dsimp only [Lc]
        linarith
    _ = (2 * (R + ε)) ^ k * ((k : ℝ) * (1 / ε) ^ (k + 1) * M) * ‖x₁ - x₂‖ := by
        rw [setIntegral_const, Measure.real, hvol, smul_eq_mul]
        dsimp only [Lc]
        ring

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- **Jensen inequality for `‖·‖ ^ r`** (`1 ≤ r`) on the product tent mollifier:
`‖∫ φ_ε(z) • h(z) dz‖ ^ r ≤ ∫ φ_ε(z) * ‖h(z)‖ ^ r dz`. -/
theorem norm_rpow_integral_tentProd_le {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r)
    {h : (Fin (Module.finrank ℝ E) → ℝ) → F} (hh : Continuous h) :
    ‖∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z • h z‖ ^ r ≤
      ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z * ‖h z‖ ^ r := by
  let k := Module.finrank ℝ E
  let K : Set (Fin k → ℝ) := Set.pi univ (fun _ ↦ Icc (-ε) ε)
  have hK_cpct : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp : ∀ g : (Fin k → ℝ) → ℝ, Continuous g →
      Integrable (fun z ↦ tentProd ε z * g z) := fun g hg ↦
    (tentProd_continuous.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_cpct fun z hz ↦ by
        by_contra hnot; exact hz (by simp [tentProd_eq_zero_of_not_mem hnot]))
  have hint_h : Integrable (fun z : Fin k → ℝ ↦ tentProd ε z • h z) :=
    (tentProd_continuous.smul hh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_cpct fun z hz ↦ by
        by_contra hnot; exact hz (by simp [tentProd_eq_zero_of_not_mem hnot]))
  have hnorm_le : ‖∫ z, tentProd ε z • h z‖ ≤ ∫ z, tentProd ε z * ‖h z‖ := by
    calc ‖∫ z, tentProd ε z • h z‖ ≤ ∫ z, ‖tentProd ε z • h z‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z, tentProd ε z * ‖h z‖ :=
          integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only; rw [norm_smul, Real.norm_of_nonneg (tentProd_nonneg z)])
  rcases hr.eq_or_lt with rfl | hr_gt
  · simpa only [Real.rpow_one] using hnorm_le
  · let q : ℝ := r / (r - 1)
    have hconj : r.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hr_gt, by
      dsimp only [q]
      have hr0 : r ≠ 0 := by linarith
      have hr1 : r - 1 ≠ 0 := by linarith
      field_simp [hr0, hr1]; ring⟩
    let a : (Fin k → ℝ) → ℝ := fun z ↦ (tentProd ε z) ^ (1 / r) * ‖h z‖
    let b : (Fin k → ℝ) → ℝ := fun z ↦ (tentProd ε z) ^ (1 / q)
    have hprod : ∀ z, a z * b z = tentProd ε z * ‖h z‖ := fun z ↦ by
      dsimp only [a, b]
      rw [mul_right_comm, ← Real.rpow_add' (tentProd_nonneg z) (by
        have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith)]
      have h1 : 1 / r + 1 / q = 1 := by
        simpa only [one_div] using hconj.inv_add_inv_eq_one
      rw [h1, Real.rpow_one]
    have hpow_a : ∀ z, a z ^ r = tentProd ε z * ‖h z‖ ^ r := fun z ↦ by
      dsimp only [a]
      rw [Real.mul_rpow (Real.rpow_nonneg (tentProd_nonneg z) _) (norm_nonneg _),
        ← Real.rpow_mul (tentProd_nonneg z), one_div_mul_cancel (by linarith), Real.rpow_one]
    have hpow_b : ∀ z, b z ^ q = tentProd ε z := fun z ↦ by
      dsimp only [b]
      rw [← Real.rpow_mul (tentProd_nonneg z), one_div_mul_cancel hconj.symm.ne_zero, Real.rpow_one]
    have ha_int : Integrable (fun z ↦ a z ^ r) := by
      simp_rw [hpow_a]; exact hsupp _ (hh.norm.rpow_const fun _ ↦ Or.inr (by linarith))
    have hb_int : Integrable (fun z ↦ b z ^ q) := by
      simp_rw [hpow_b]; simpa using hsupp (fun _ ↦ (1 : ℝ)) continuous_const
    have hA_nn : 0 ≤ ∫ z, tentProd ε z * ‖h z‖ ^ r :=
      integral_nonneg fun z ↦ mul_nonneg (tentProd_nonneg z) (Real.rpow_nonneg (norm_nonneg _) _)
    have hI_nn : 0 ≤ ∫ z, tentProd ε z * ‖h z‖ :=
      integral_nonneg fun z ↦ mul_nonneg (tentProd_nonneg z) (norm_nonneg _)
    suffices hstep : (∫ z, tentProd ε z * ‖h z‖) ^ r ≤ ∫ z, tentProd ε z * ‖h z‖ ^ r by
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)).trans hstep
    by_cases hA0 : ∫ z, tentProd ε z * ‖h z‖ ^ r = 0
    · have hae0 : ∀ᵐ z, tentProd ε z * ‖h z‖ ^ r = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun z ↦
            mul_nonneg (tentProd_nonneg z) (Real.rpow_nonneg (norm_nonneg _) _))
          (by simpa [hpow_a] using ha_int)).mp hA0
      have hI0 : ∫ z, tentProd ε z * ‖h z‖ = 0 := by
        refine integral_eq_zero_of_ae (hae0.mono fun z hz ↦ ?_)
        rcases mul_eq_zero.mp hz with h1 | h2
        · simp [h1]
        · have hhz : ‖h z‖ = 0 := by
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r).ne' h2
          simp [hhz]
      rw [hI0, hA0, Real.zero_rpow (by linarith)]
    · have hA_pos : 0 < ∫ z, tentProd ε z * ‖h z‖ ^ r := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let c : ℝ := (∫ z, tentProd ε z * ‖h z‖ ^ r) ^ (1 / r)
      have hc_pos : 0 < c := Real.rpow_pos_of_pos hA_pos _
      have hcr : c ^ r = ∫ z, tentProd ε z * ‖h z‖ ^ r := by
        dsimp only [c]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel (by linarith),
          Real.rpow_one]
      have hy : ∀ z, (a z / c) * b z ≤ (a z / c) ^ r / r + b z ^ q / q := fun z ↦
        Real.young_inequality_of_nonneg
          (div_nonneg (mul_nonneg (Real.rpow_nonneg (tentProd_nonneg z) _) (norm_nonneg _))
            hc_pos.le)
          (Real.rpow_nonneg (tentProd_nonneg z) _) hconj
      have hle_int : ∫ z, (a z * b z) / c ≤
          (∫ z, a z ^ r) / (c ^ r * r) + (∫ z, b z ^ q) / q := by
        have hint_lhs : Integrable (fun z ↦ (a z * b z) / c) := by
          simp_rw [hprod]; exact (hsupp _ hh.norm).div_const c
        have hint_r1 : Integrable (fun z ↦ (a z / c) ^ r / r) := by
          have hrew : (fun z ↦ (a z / c) ^ r / r) = fun z ↦ a z ^ r / (c ^ r * r) := by
            ext z
            rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (tentProd_nonneg z) _)
              (norm_nonneg _)) hc_pos.le, div_div]
          rw [hrew]; exact ha_int.div_const _
        have hint_r2 : Integrable (fun z ↦ b z ^ q / q) := hb_int.div_const q
        have hmono := integral_mono hint_lhs (hint_r1.fun_add hint_r2) fun z ↦ by
          simpa [div_mul_eq_mul_div] using hy z
        rw [integral_add hint_r1 hint_r2] at hmono
        have hrew1 : ∫ z, (a z / c) ^ r / r = (∫ z, a z ^ r) / (c ^ r * r) := by
          have : (fun z ↦ (a z / c) ^ r / r) = fun z ↦ a z ^ r / (c ^ r * r) := by
            ext z
            rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (tentProd_nonneg z) _)
              (norm_nonneg _)) hc_pos.le, div_div]
          rw [this, integral_div]
        have hrew2 : ∫ z, b z ^ q / q = (∫ z, b z ^ q) / q := integral_div q _
        rw [hrew1, hrew2] at hmono
        exact hmono
      simp_rw [hprod, hpow_a, hpow_b] at hle_int
      rw [integral_div, integral_tentProd hε, hcr, div_mul_eq_div_div,
        div_self hA_pos.ne'] at hle_int
      have h1 : 1 / r + 1 / q = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
      have hle_c : ∫ z, tentProd ε z * ‖h z‖ ≤ c := by
        have hle1 : (∫ z, tentProd ε z * ‖h z‖) / c ≤ 1 := by linarith
        exact (div_le_one hc_pos).mp hle1
      exact (Real.rpow_le_rpow hI_nn hle_c (by linarith)).trans_eq hcr

omit [CompleteSpace F] in
/-- Quadratic Jensen inequality for `mollifyH`:
`‖mollifyH ε G x‖ ^ 2 ≤ ∫ z, tentProd ε z * ‖G (x - eucLift z)‖ ^ 2`. -/
theorem norm_sq_mollifyH_le {ε : ℝ} (hε : 0 < ε) {G : E → F} (hG : Continuous G) (x : E) :
    ‖mollifyH ε G x‖ ^ 2 ≤
      ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z * ‖G (x - eucLift z)‖ ^ 2 := by
  have h := norm_rpow_integral_tentProd_le (E := E) hε (r := 2) (by norm_num)
    (h := fun z ↦ G (x - eucLift z)) (hG.comp (continuous_const.sub continuous_eucLift))
  simpa only [mollifyH, Real.rpow_two] using h

omit [CompleteSpace F] in
/-- `r`-th power Jensen inequality for `mollifyH` (`1 ≤ r`). -/
theorem norm_rpow_mollifyH_le {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r)
    {G : E → F} (hG : Continuous G) (x : E) :
    ‖mollifyH ε G x‖ ^ r ≤
      ∫ z : Fin (Module.finrank ℝ E) → ℝ, tentProd ε z * ‖G (x - eucLift z)‖ ^ r :=
  norm_rpow_integral_tentProd_le (E := E) hε hr
    (h := fun z ↦ G (x - eucLift z)) (hG.comp (continuous_const.sub continuous_eucLift))

/-- Pointwise convergence `mollifyH (ε_m) G x → G x` as `ε_m → 0` (`ε_m > 0`) for continuous `G`. -/
theorem tendsto_mollifyH_zero {G : E → F} (hG : Continuous G) (x : E)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m ↦ mollifyH (ε m) G x) atTop (𝓝 (G x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hG.continuousAt (x := x)) (δ / 2) (half_pos hδ)
  have hsqrt : 0 < Real.sqrt (Module.finrank ℝ E) + 1 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim) (r / (Real.sqrt (Module.finrank ℝ E) + 1))
    (div_pos hr_pos hsqrt)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hεm : ε m < r / (Real.sqrt (Module.finrank ℝ E) + 1) := by
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at h1
    exact h1
  have hsub_eq : mollifyH (ε m) G x - G x = mollifyH (ε m) (fun y ↦ G y - G x) x := by
    have hconst : mollifyH (ε m) (fun _ ↦ G x) x = G x := by
      unfold mollifyH
      rw [integral_smul_const, integral_tentProd (hε_pos m), one_smul]
    calc mollifyH (ε m) G x - G x
        = mollifyH (ε m) G x - mollifyH (ε m) (fun _ ↦ G x) x := by rw [hconst]
      _ = ∫ z, (tentProd (ε m) z • G (x - eucLift z) - tentProd (ε m) z • G x) := by
          unfold mollifyH
          exact (integral_sub (integrable_tentProd_smul (ε m) hG x)
            (integrable_tentProd_smul (ε m) continuous_const x)).symm
      _ = mollifyH (ε m) (fun y ↦ G y - G x) x := by
          unfold mollifyH
          exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  rw [dist_eq_norm, hsub_eq]
  have hbd : ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      z ∈ Set.pi univ (fun _ ↦ Icc (-ε m) (ε m)) → ‖G (x - eucLift z) - G x‖ ≤ δ / 2 := by
    intro z hz
    have hz_le : ‖z‖ ≤ ε m := by
      rw [pi_norm_le_iff_of_nonneg (hε_pos m).le]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact hz i (mem_univ i)
    have hdist : dist (x - eucLift z) x < r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      calc ‖eucLift z‖ ≤ Real.sqrt (Module.finrank ℝ E) * ‖z‖ := norm_eucLift_le z
        _ ≤ Real.sqrt (Module.finrank ℝ E) * ε m :=
            mul_le_mul_of_nonneg_left hz_le (Real.sqrt_nonneg _)
        _ < (Real.sqrt (Module.finrank ℝ E) + 1) * (r / (Real.sqrt (Module.finrank ℝ E) + 1)) := by
            calc Real.sqrt (Module.finrank ℝ E) * ε m
                ≤ (Real.sqrt (Module.finrank ℝ E) + 1) * ε m :=
                  mul_le_mul_of_nonneg_right (by linarith) (hε_pos m).le
              _ < (Real.sqrt (Module.finrank ℝ E) + 1) *
                    (r / (Real.sqrt (Module.finrank ℝ E) + 1)) :=
                  mul_lt_mul_of_pos_left hεm hsqrt
        _ = r := by field_simp [hsqrt.ne']
    have hlt : ‖G (x - eucLift z) - G x‖ < δ / 2 := by simpa [dist_eq_norm] using hr hdist
    exact hlt.le
  exact (norm_mollifyH_le (hε_pos m) (hG.sub continuous_const) hbd).trans_lt
    (by linarith)

private noncomputable def gridIdx (ε : ℝ) (N : ℕ) (s : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊(s + ε) / ((2 * ε) / (N + 1 : ℝ))⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

private noncomputable def gridPt (ε : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  -ε + (j : ℝ) * ((2 * ε) / (N + 1 : ℝ))

private lemma gridPt_mem_Icc {ε : ℝ} (hε : 0 < ε) (N : ℕ) (j : Fin (N + 1)) :
    gridPt ε N j ∈ Icc (-ε) ε := by
  unfold gridPt
  have hδ : 0 < (2 * ε) / (N + 1 : ℝ) := by positivity
  have hj_le : (j : ℝ) ≤ N + 1 := by exact_mod_cast j.isLt.le
  constructor
  · have : 0 ≤ (j : ℝ) * ((2 * ε) / (N + 1 : ℝ)) := by positivity
    linarith
  · have hmul : (j : ℝ) * ((2 * ε) / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * ((2 * ε) / (N + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hj_le hδ.le
    have hcancel : (N + 1 : ℝ) * ((2 * ε) / (N + 1 : ℝ)) = 2 * ε := by
      have hne : (N + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith

private lemma abs_sub_gridPt_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) {s : ℝ} (hs : s ∈ Icc (-ε) ε) :
    |s - gridPt ε N (gridIdx ε N s)| ≤ (2 * ε) / (N + 1 : ℝ) := by
  set δ : ℝ := (2 * ε) / (N + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  set u : ℝ := (s + ε) / δ
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hs.1]) hδ.le
  have hu_le : u ≤ N + 1 := by
    have hmul : (N + 1 : ℝ) * δ = 2 * ε := by
      change (N + 1 : ℝ) * ((2 * ε) / (N + 1 : ℝ)) = 2 * ε
      have hne : (N + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [div_le_iff₀ hδ]; linarith [hs.2]
  have hs_eq : s + ε = u * δ := (div_mul_cancel₀ _ hδ.ne').symm
  unfold gridPt gridIdx
  dsimp only
  by_cases hfl : ⌊u⌋₊ ≤ N
  · rw [Nat.min_eq_right hfl]
    have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
    have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    rw [abs_le]
    have hsub : s - (-ε + (⌊u⌋₊ : ℝ) * δ) = (u - (⌊u⌋₊ : ℝ)) * δ := by linarith
    rw [hsub]
    constructor <;> nlinarith
  · push Not at hfl
    rw [Nat.min_eq_left hfl.le]
    have hge : (N + 1 : ℝ) ≤ u := by
      have hnat : N + 1 ≤ ⌊u⌋₊ := hfl
      exact (by exact_mod_cast hnat : (N + 1 : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans (Nat.floor_le hu0)
    have hu_eq : u = N + 1 := le_antisymm hu_le hge
    rw [hu_eq] at hs_eq
    have hsub : s - (-ε + (N : ℝ) * δ) = δ := by linarith
    rw [hsub, abs_of_pos hδ]

/-- **Strong progressivity of mollified Carathéodory maps** via finite uniform-grid Riemann sums
on `[-ε, ε]^k`. -/
theorem isStronglyProgressiveOn_mollifyH {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {G : ℝ≥0 → Ω → E → F}
    (hG_prog : ∀ y : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ G t ω y))
    (hG_cont : ∀ t ≤ T, ∀ ω, Continuous (G t ω)) (x : E) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ mollifyH ε (G t ω) x) := by
  let k := Module.finrank ℝ E
  let B : Set (Fin k → ℝ) := Set.pi univ (fun _ ↦ Icc (-ε) ε)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_fin : volume B < ∞ := by
    have hpi : volume B = ∏ _i : Fin k, volume (Icc (-ε) ε) := Measure.pi_pi _ _
    rw [hpi]
    exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top
  let snap : ℕ → (Fin k → ℝ) → (Fin k → ℝ) := fun N z i ↦ gridPt ε N (gridIdx ε N (z i))
  let cell : ∀ N : ℕ, (Fin k → Fin (N + 1)) → Set (Fin k → ℝ) :=
    fun N J ↦ B ∩ {z | ∀ i : Fin k, gridIdx ε N (z i) = J i}
  have hidx_meas : ∀ N, Measurable (gridIdx ε N) := fun N ↦ by
    have hfloor : Measurable (fun s : ℝ ↦ ⌊(s + ε) / ((2 * ε) / (N + 1 : ℝ))⌋₊) :=
      Nat.measurable_floor.comp ((measurable_id.add measurable_const).div_const _)
    exact (measurable_of_countable (fun m : ℕ ↦
      (⟨min N m, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ : Fin (N + 1)))).comp hfloor
  have hcell_meas : ∀ N (J : Fin k → Fin (N + 1)), MeasurableSet (cell N J) := fun N J ↦ by
    refine hB_meas.inter ?_
    have heq : {z : Fin k → ℝ | ∀ i : Fin k, gridIdx ε N (z i) = J i} =
        ⋂ i : Fin k, (fun z : Fin k → ℝ ↦ gridIdx ε N (z i)) ⁻¹' {J i} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      ((hidx_meas N).comp (measurable_pi_apply i)) (measurableSet_singleton (J i))
  have hcell_cover : ∀ N, B = ⋃ J ∈ (Finset.univ : Finset (Fin k → Fin (N + 1))), cell N J := by
    intro N; ext z; simp only [mem_iUnion, Finset.mem_univ, cell, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨fun i ↦ gridIdx ε N (z i), ⟨trivial, hz, fun _ ↦ rfl⟩⟩,
      fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hcell_disj : ∀ N, Set.PairwiseDisjoint (Finset.univ : Finset (Fin k → Fin (N + 1)))
      (cell N) := by
    intro N J₁ _ J₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    ext i
    rw [← hz₁.2 i, hz₂.2 i]
  let riemann : ℕ → ℝ≥0 → Ω → F := fun N t ω ↦
    ∑ J : Fin k → Fin (N + 1),
      (volume (cell N J)).toReal •
        (tentProd ε (fun i ↦ gridPt ε N (J i)) • G t ω (x - eucLift (fun i ↦ gridPt ε N (J i))))
  have hriemann_eq : ∀ N t ω,
      riemann N t ω = ∫ z in B, tentProd ε (snap N z) • G t ω (x - eucLift (snap N z)) := by
    intro N t ω
    have hsplit : ∫ z in B, tentProd ε (snap N z) • G t ω (x - eucLift (snap N z)) =
        ∑ J ∈ (Finset.univ : Finset (Fin k → Fin (N + 1))),
          ∫ z in cell N J, tentProd ε (snap N z) • G t ω (x - eucLift (snap N z)) := by
      conv_lhs => rw [hcell_cover N]
      refine MeasureTheory.integral_biUnion_finset (Finset.univ) (fun J _ ↦ hcell_meas N J)
        (hcell_disj N) fun J _ ↦ ?_
      have hcongr : ∀ z ∈ cell N J,
          tentProd ε (snap N z) • G t ω (x - eucLift (snap N z)) =
            tentProd ε (fun i ↦ gridPt ε N (J i)) •
              G t ω (x - eucLift (fun i ↦ gridPt ε N (J i))) := fun z hz ↦ by
        have hsn : snap N z = fun i ↦ gridPt ε N (J i) := funext fun i ↦ by simp [snap, hz.2 i]
        rw [hsn]
      exact (integrableOn_const ((measure_mono Set.inter_subset_left).trans_lt hB_fin).ne).congr_fun
        (fun z hz ↦ (hcongr z hz).symm) (hcell_meas N J)
    rw [hsplit]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hcongr : EqOn (fun z ↦ tentProd ε (snap N z) • G t ω (x - eucLift (snap N z)))
        (fun _ ↦ tentProd ε (fun i ↦ gridPt ε N (J i)) •
          G t ω (x - eucLift (fun i ↦ gridPt ε N (J i)))) (cell N J) := fun z hz ↦ by
      dsimp only
      have hsn : snap N z = fun i ↦ gridPt ε N (J i) := funext fun i ↦ by simp [snap, hz.2 i]
      rw [hsn]
    rw [setIntegral_congr_fun (hcell_meas N J) hcongr, setIntegral_const, Measure.real]
  have hriemann_prog : ∀ N, IsStronglyProgressiveOn ℱ T (riemann N) := fun N t ht ↦ by
    unfold riemann
    refine Finset.stronglyMeasurable_fun_sum _ fun J _ ↦ ?_
    exact ((hG_prog _ t ht).const_smul _).const_smul _
  intro t ht
  refine @stronglyMeasurable_of_tendsto (Iic t × Ω) F ℕ (Subtype.instMeasurableSpace.prod (ℱ t))
    _ _ atTop _ _ (fun N p ↦ riemann N p.1.val p.2) _ (fun N ↦ hriemann_prog N t ht) ?_
  rw [tendsto_pi_nhds]
  intro p
  dsimp only
  rw [mollifyH_eq_setIntegral_box ε]
  simp_rw [hriemann_eq]
  let hfun : (Fin k → ℝ) → F := fun z ↦ tentProd ε z • G p.1.val p.2 (x - eucLift z)
  have hh_cont : Continuous hfun :=
    tentProd_continuous.smul ((hG_cont p.1.val (p.1.property.trans ht) p.2).comp
      (continuous_const.sub continuous_eucLift))
  obtain ⟨M, hM⟩ := hB_cpct.exists_bound_of_continuousOn hh_cont.continuousOn
  have hsnap_mem : ∀ N, ∀ z ∈ B, snap N z ∈ B := fun N z _ i _ ↦ gridPt_mem_Icc hε N _
  have hsnap_lim : ∀ z ∈ B, Tendsto (fun N ↦ snap N z) atTop (𝓝 z) := by
    intro z hz
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ε / δ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : ‖z - snap N z‖ ≤ (2 * ε) / (N + 1 : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs]
      exact abs_sub_gridPt_le hε N (hz i (mem_univ i))
    have hlt : (2 * ε) / (N + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
      have h1 : 2 * ε / δ < (N + 1 : ℝ) := by
        have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
        linarith
      have h2 := (div_lt_iff₀ hδ).mp h1
      linarith
    exact hle.trans_lt hlt
  have hsnap_meas : ∀ N, Measurable (snap N) := fun N ↦
    measurable_pi_iff.mpr fun i ↦
      (measurable_of_countable (gridPt ε N)).comp ((hidx_meas N).comp (measurable_pi_apply i))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun N ↦ (hh_cont.comp_stronglyMeasurable
      (hsnap_meas N).stronglyMeasurable).aestronglyMeasurable)
    (integrableOn_const hB_fin.ne)
    (fun N ↦ (ae_restrict_mem hB_meas).mono fun z hz ↦ hM (snap N z) (hsnap_mem N z hz))
    ((ae_restrict_mem hB_meas).mono fun z hz ↦ hh_cont.continuousAt.tendsto.comp (hsnap_lim z hz))

end MollifyHilbert

/-- 1-Lipschitz radial cutoff `η_M(r) = max 0 (min 1 (M + 1 - r))`: equals `1` on `(-∞, M]`
and `0` on `[M + 1, ∞)`. -/
def radialCutoff (M r : ℝ) : ℝ := max 0 (min 1 (M + 1 - r))

theorem radialCutoff_nonneg (M r : ℝ) : 0 ≤ radialCutoff M r := le_max_left _ _

theorem radialCutoff_le_one (M r : ℝ) : radialCutoff M r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem radialCutoff_sq_le (M r : ℝ) : radialCutoff M r ^ 2 ≤ radialCutoff M r := by
  have h0 := radialCutoff_nonneg M r
  have h1 := radialCutoff_le_one M r
  nlinarith

theorem radialCutoff_eq_one_of_le {M r : ℝ} (h : r ≤ M) : radialCutoff M r = 1 := by
  unfold radialCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem radialCutoff_eq_zero_of_le {M r : ℝ} (h : M + 1 ≤ r) : radialCutoff M r = 0 := by
  unfold radialCutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem radialCutoff_lipschitz (M r₁ r₂ : ℝ) :
    |radialCutoff M r₁ - radialCutoff M r₂| ≤ |r₁ - r₂| := by
  unfold radialCutoff
  have h1 : |min 1 (M + 1 - r₁) - min 1 (M + 1 - r₂)| ≤ |r₁ - r₂| := by
    have hd : |(M + 1 - r₁) - (M + 1 - r₂)| = |r₁ - r₂| := by
      rw [show (M + 1 - r₁) - (M + 1 - r₂) = -(r₁ - r₂) by ring, abs_neg]
    have hle := abs_le.mp (le_of_eq hd)
    rw [abs_le]
    rcases le_total 1 (M + 1 - r₁) with ha | ha <;> rcases le_total 1 (M + 1 - r₂) with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith
  rw [abs_le] at h1 ⊢
  rcases le_total 0 (min 1 (M + 1 - r₁)) with ha | ha <;>
    rcases le_total 0 (min 1 (M + 1 - r₂)) with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb] <;> constructor <;> linarith

theorem radialCutoff_continuous (M : ℝ) : Continuous (radialCutoff M) := by
  unfold radialCutoff; fun_prop

end TentMollifier

end ProbabilityTheory

