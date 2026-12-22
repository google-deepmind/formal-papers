module

public import PaperLib.Combinatorics.Graph.RootedMultigraph
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Local Weak Convergence and Local Convergence in Probability of Random Multigraphs

This module develops Benjamini--Schramm local weak convergence and local convergence in probability
for sequences of finite random multigraphs over the canonical Polish--Borel space
`Graph.RootedMultigraphClass`, under standard Lean axioms.

## Main declarations

* `Graph.RootedMultigraphClass.isClopen_ball_pred`, `Graph.RootedMultigraphClass.isClopen_ball_eq`,
  `Graph.RootedMultigraphClass.ballIndicatorBCF`,
  `Graph.RootedMultigraphClass.integral_ballIndicatorBCF`: clopen ball-fiber sets and bounded
  continuous cylinder indicator functions on `Graph.RootedMultigraphClass`.
* `Graph.empiricalRootedAvg`, `Graph.ballRootedProp`, `Graph.empiricalRootedMeasure`,
  `Graph.integral_empiricalRootedMeasure`, `Graph.empiricalRootedMeasure_real_ball`: empirical
  rooted averages, radius-`r` ball proportions, and empirical rooted probability measures on finite
  locally finite multigraphs.
* `ProbabilityTheory.TendstoLocallyWeakly`, `ProbabilityTheory.TendstoLocallyInProb`: Benjamini--
  Schramm local weak convergence and local convergence in probability of random locally finite
  multigraph sequences.
* `ProbabilityTheory.aestronglyMeasurable_empiricalRootedAvg_of_countable`,
  `ProbabilityTheory.aestronglyMeasurable_empiricalRootedAvg_of_ballRootedProp`: almost-everywhere
  strong measurability criteria for empirical rooted averages.
* `ProbabilityTheory.tendstoLocallyWeakly_ballRootedProp`,
  `ProbabilityTheory.tendstoLocallyWeakly_of_ballRootedProp`,
  `ProbabilityTheory.tendstoLocallyWeakly_iff_forall_ballRootedProp`: cylinder characterization of
  local weak convergence via expected positive-radius ball proportions.
* `ProbabilityTheory.tendstoLocallyInProb_iff_forall_bcf`,
  `ProbabilityTheory.TendstoLocallyInProb.tendstoLocallyWeakly`,
  `ProbabilityTheory.TendstoLocallyInProb.tendstoLocallyWeakly_of_countable`,
  `ProbabilityTheory.tendstoLocallyInProb_const_iff_tendstoInMeasure`,
  `ProbabilityTheory.TendstoLocallyInProb.tendstoInMeasure_empiricalRootedAvg`: equivalence of
  local convergence in probability with bounded continuous test functions, implication to local
  weak convergence, and bridge to `MeasureTheory.TendstoInMeasure`.
* `ProbabilityTheory.exists_edgeless_localConvergence`: explicit non-vacuity and limit-separation
  benchmark on growing `(n + 1)`-vertex edgeless multigraphs.

## References

* Remco van der Hofstad, Manish Pandey, *Connectivity of random graphs after centrality-based
  vertex removal*, arXiv:2303.16596 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Graph NNReal Topology

universe u v u₁ u₂ u₃

namespace Graph

/-! ### Clopen Cylinder Fibers and Bounded Continuous Ball Indicators -/

namespace RootedMultigraphClass

private theorem isOpen_ball_pred (r : ℕ) (P : RootedMultigraphClass → Prop) :
    IsOpen {x : RootedMultigraphClass | P (ball r x)} :=
  Metric.isOpen_iff.mpr fun x hx ↦ ⟨1 / ((r : ℝ) + 1), by positivity, fun y hy ↦ by
    have hball : ball r y = ball r x := by
      rw [← ball_ball_of_le r.le_succ y, ← ball_ball_of_le r.le_succ x,
        (dist_lt_one_div_add_one_iff y x r).mp hy]
    simpa [Set.mem_ofPred_eq, hball] using hx⟩

/-- For every radius `r : ℕ` and predicate `P : RootedMultigraphClass → Prop`, the cylinder event
`{x | P (ball r x)}` is clopen in `RootedMultigraphClass`. -/
theorem isClopen_ball_pred (r : ℕ) (P : RootedMultigraphClass → Prop) :
    IsClopen {x : RootedMultigraphClass | P (ball r x)} :=
  ⟨isOpen_compl_iff.mp (isOpen_ball_pred r fun z ↦ ¬ P z), isOpen_ball_pred r P⟩

/-- Every radius-`r` ball fiber `{x | ball r x = z}` is clopen in `RootedMultigraphClass`. -/
theorem isClopen_ball_eq (r : ℕ) (z : RootedMultigraphClass) :
    IsClopen {x : RootedMultigraphClass | ball r x = z} :=
  isClopen_ball_pred r (· = z)

/-- The indicator function `s.indicator 1 : RootedMultigraphClass → ℝ` of any clopen subset `s` is
continuous. -/
theorem continuous_indicator_one_of_isClopen {s : Set RootedMultigraphClass} (hs : IsClopen s) :
    Continuous (s.indicator (1 : RootedMultigraphClass → ℝ)) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let g : RootedMultigraphClass → ℝ := 1
  change Tendsto (s.indicator g) (𝓝 x) (𝓝 (s.indicator g x))
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx g]
    exact tendsto_const_nhds.congr' (eventuallyEq_of_mem (hs.2.mem_nhds hx)
      fun y hy ↦ (Set.indicator_of_mem hy g).symm)
  · rw [Set.indicator_of_notMem hx g]
    exact tendsto_const_nhds.congr' (eventuallyEq_of_mem (hs.1.isOpen_compl.mem_nhds hx)
      fun y hy ↦ (Set.indicator_of_notMem hy g).symm)

/-- Bounded continuous indicator of the clopen cylinder `{x | ball r x = z}`. -/
noncomputable def ballIndicatorBCF (r : ℕ) (z : RootedMultigraphClass) :
    RootedMultigraphClass →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    ({x : RootedMultigraphClass | ball r x = z}.indicator 1)
    (continuous_indicator_one_of_isClopen (isClopen_ball_eq r z)) 1
    fun x ↦ by
      classical
      by_cases hx : ball r x = z
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; norm_num
      · rw [Set.indicator_of_notMem hx]; norm_num

/-- Function-level unfolding identity for `ballIndicatorBCF`. -/
theorem ballIndicatorBCF_def (r : ℕ) (z : RootedMultigraphClass) :
    (ballIndicatorBCF r z : RootedMultigraphClass → ℝ) =
      {x : RootedMultigraphClass | ball r x = z}.indicator 1 := (rfl)

@[simp] theorem ballIndicatorBCF_apply (r : ℕ) (z x : RootedMultigraphClass) :
    ballIndicatorBCF r z x =
      ({y : RootedMultigraphClass | ball r y = z}.indicator
        (1 : RootedMultigraphClass → ℝ) x) := (rfl)

/-- `ballIndicatorBCF r z x = 1` when `ball r x = z`. -/
theorem ballIndicatorBCF_eq_one {r : ℕ} {z x : RootedMultigraphClass} (h : ball r x = z) :
    ballIndicatorBCF r z x = 1 := by
  rw [ballIndicatorBCF_apply, Set.indicator_of_mem h, Pi.one_apply]

/-- `ballIndicatorBCF r z x = 0` when `ball r x ≠ z`. -/
theorem ballIndicatorBCF_eq_zero {r : ℕ} {z x : RootedMultigraphClass} (h : ball r x ≠ z) :
    ballIndicatorBCF r z x = 0 := by
  rw [ballIndicatorBCF_apply, Set.indicator_of_notMem h]

/-- Nonnegativity `0 ≤ ballIndicatorBCF r z x`. -/
theorem ballIndicatorBCF_nonneg (r : ℕ) (z x : RootedMultigraphClass) :
    0 ≤ ballIndicatorBCF r z x := by
  classical
  by_cases h : ball r x = z
  · rw [ballIndicatorBCF_eq_one h]; positivity
  · rw [ballIndicatorBCF_eq_zero h]

/-- Pointwise upper bound `ballIndicatorBCF r z x ≤ 1`. -/
theorem ballIndicatorBCF_le_one (r : ℕ) (z x : RootedMultigraphClass) :
    ballIndicatorBCF r z x ≤ 1 := by
  classical
  by_cases h : ball r x = z
  · rw [ballIndicatorBCF_eq_one h]
  · rw [ballIndicatorBCF_eq_zero h]; norm_num

/-- Norm bound `‖ballIndicatorBCF r z‖ ≤ 1`. -/
theorem norm_ballIndicatorBCF_le (r : ℕ) (z : RootedMultigraphClass) :
    ‖ballIndicatorBCF r z‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- Integrating `ballIndicatorBCF r z` against any Borel measure `μ` yields the real measure of the
cylinder `{x | ball r x = z}`. -/
theorem integral_ballIndicatorBCF (μ : Measure RootedMultigraphClass) (r : ℕ)
    (z : RootedMultigraphClass) :
    ∫ x, ballIndicatorBCF r z x ∂μ = μ.real {x | ball r x = z} := by
  rw [← integral_indicator_one (isClopen_ball_eq r z).2.measurableSet]; rfl

private theorem sum_mul_ballIndicatorBCF_of_mem {r : ℕ} {F : Finset RootedMultigraphClass}
    (c : RootedMultigraphClass → ℝ) {x : RootedMultigraphClass} (hx : ball r x ∈ F) :
    ∑ z ∈ F, c z * ballIndicatorBCF r z x = c (ball r x) := by
  classical
  rw [Finset.sum_eq_single (ball r x)]
  · rw [ballIndicatorBCF_eq_one rfl, mul_one]
  · intro _ _ hne; rw [ballIndicatorBCF_eq_zero hne.symm, mul_zero]
  · intro hnot; exact absurd hx hnot

private theorem sum_mul_ballIndicatorBCF_of_notMem {r : ℕ} {F : Finset RootedMultigraphClass}
    (c : RootedMultigraphClass → ℝ) {x : RootedMultigraphClass} (hx : ball r x ∉ F) :
    ∑ z ∈ F, c z * ballIndicatorBCF r z x = 0 :=
  Finset.sum_eq_zero fun _ hz ↦ by
    rw [ballIndicatorBCF_eq_zero (fun h ↦ hx (h ▸ hz)), mul_zero]

/-- Over any finite set `F` containing `ball r x`, the cylinder indicators sum to `1` at `x`. -/
theorem sum_ballIndicatorBCF_eq_one_of_mem {r : ℕ} {F : Finset RootedMultigraphClass}
    {x : RootedMultigraphClass} (hx : ball r x ∈ F) :
    ∑ z ∈ F, ballIndicatorBCF r z x = 1 := by
  simpa only [one_mul] using sum_mul_ballIndicatorBCF_of_mem (fun _ ↦ 1) hx

/-- Over any finite set `F` not containing `ball r x`, the cylinder indicators sum to `0` at `x`. -/
theorem sum_ballIndicatorBCF_eq_zero_of_notMem {r : ℕ} {F : Finset RootedMultigraphClass}
    {x : RootedMultigraphClass} (hx : ball r x ∉ F) :
    ∑ z ∈ F, ballIndicatorBCF r z x = 0 := by
  simpa only [one_mul] using sum_mul_ballIndicatorBCF_of_notMem (fun _ ↦ 1) hx

/-- Pointwise partition-of-unity bound `∑ z ∈ F, ballIndicatorBCF r z x ≤ 1`. -/
theorem sum_ballIndicatorBCF_le_one (r : ℕ) (F : Finset RootedMultigraphClass)
    (x : RootedMultigraphClass) :
    ∑ z ∈ F, ballIndicatorBCF r z x ≤ 1 := by
  classical
  by_cases hx : ball r x ∈ F
  · rw [sum_ballIndicatorBCF_eq_one_of_mem hx]
  · rw [sum_ballIndicatorBCF_eq_zero_of_notMem hx]; norm_num

end RootedMultigraphClass

/-! ### Empirical Rooted Averages, Ball Proportions, and Empirical Rooted Measures -/

section EmpiricalObservables

variable {α : Type u} {β : Type v}

/-- Empirical average of `f : RootedMultigraphClass → ℝ` over uniformly chosen roots `v ∈ V(G)`. -/
noncomputable def empiricalRootedAvg (G : Graph α β) (hloc : G.IsLocallyFinite)
    (f : RootedMultigraphClass → ℝ) : ℝ :=
  (∑' v : V(G), f (rootedComponentClass G hloc v.val v.property)) / (Nat.card V(G) : ℝ)

/-- Unfolding identity for `Graph.empiricalRootedAvg`. -/
theorem empiricalRootedAvg_def (G : Graph α β) (hloc : G.IsLocallyFinite)
    (f : RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc f =
      (∑' v : V(G), f (rootedComponentClass G hloc v.val v.property)) / (Nat.card V(G) : ℝ) := (rfl)

@[simp] theorem empiricalRootedAvg_bot (hloc : (⊥ : Graph α β).IsLocallyFinite)
    (f : RootedMultigraphClass → ℝ) :
    (⊥ : Graph α β).empiricalRootedAvg hloc f = 0 := by
  have : IsEmpty V((⊥ : Graph α β)) := ⟨fun v ↦ v.property⟩
  rw [empiricalRootedAvg_def, Nat.card_of_isEmpty, Nat.cast_zero, div_zero]

@[simp] theorem empiricalRootedAvg_zero (G : Graph α β) (hloc : G.IsLocallyFinite) :
    G.empiricalRootedAvg hloc (fun _ ↦ 0) = 0 := by
  rw [empiricalRootedAvg_def, tsum_zero, zero_div]

/-- On a finite nonempty multigraph, `empiricalRootedAvg` of a constant `c` equals `c`. -/
theorem empiricalRootedAvg_const (G : Graph α β) [Finite V(G)] (hne : V(G).Nonempty)
    (hloc : G.IsLocallyFinite) (c : ℝ) :
    G.empiricalRootedAvg hloc (fun _ ↦ c) = c := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have : Nonempty V(G) := hne.to_subtype
  have hpos : (Nat.card V(G) : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [empiricalRootedAvg_def, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_div_cancel_left₀ c hpos]

/-- Linearity of `empiricalRootedAvg` under scalar multiplication. -/
theorem empiricalRootedAvg_smul (G : Graph α β) (hloc : G.IsLocallyFinite) (c : ℝ)
    (f : RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc (fun x ↦ c * f x) = c * G.empiricalRootedAvg hloc f := by
  rw [empiricalRootedAvg_def, empiricalRootedAvg_def, tsum_mul_left, mul_div_assoc]

/-- Negation commutes with `empiricalRootedAvg`. -/
theorem empiricalRootedAvg_neg (G : Graph α β) (hloc : G.IsLocallyFinite)
    (f : RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc (fun x ↦ -f x) = -G.empiricalRootedAvg hloc f := by
  simpa only [neg_one_mul] using G.empiricalRootedAvg_smul hloc (-1) f

/-- Additivity of `empiricalRootedAvg` on a finite-vertex multigraph. -/
theorem empiricalRootedAvg_add (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite)
    (f g : RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc (fun x ↦ f x + g x) =
      G.empiricalRootedAvg hloc f + G.empiricalRootedAvg hloc g := by
  rw [empiricalRootedAvg_def, empiricalRootedAvg_def, empiricalRootedAvg_def,
    Summable.tsum_add Summable.of_finite Summable.of_finite, add_div]

/-- Subtraction formula for `empiricalRootedAvg` on a finite-vertex multigraph. -/
theorem empiricalRootedAvg_sub (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite)
    (f g : RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc (fun x ↦ f x - g x) =
      G.empiricalRootedAvg hloc f - G.empiricalRootedAvg hloc g := by
  rw [empiricalRootedAvg_def, empiricalRootedAvg_def, empiricalRootedAvg_def,
    Summable.tsum_sub Summable.of_finite Summable.of_finite, sub_div]

/-- Finite-sum linearity of `empiricalRootedAvg` on a finite-vertex multigraph. -/
theorem empiricalRootedAvg_finset_sum {ι : Type*} (G : Graph α β) [Finite V(G)]
    (hloc : G.IsLocallyFinite) (s : Finset ι) (f : ι → RootedMultigraphClass → ℝ) :
    G.empiricalRootedAvg hloc (fun x ↦ ∑ i ∈ s, f i x) =
      ∑ i ∈ s, G.empiricalRootedAvg hloc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [G.empiricalRootedAvg_add hloc, ih]

/-- Monotonicity of `empiricalRootedAvg` on a finite-vertex multigraph. -/
theorem empiricalRootedAvg_mono (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite)
    {f g : RootedMultigraphClass → ℝ} (hfg : ∀ x, f x ≤ g x) :
    G.empiricalRootedAvg hloc f ≤ G.empiricalRootedAvg hloc g := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [empiricalRootedAvg_def, empiricalRootedAvg_def, tsum_fintype, tsum_fintype]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ hfg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `empiricalRootedAvg` for nonnegative observables. -/
theorem empiricalRootedAvg_nonneg (G : Graph α β) (hloc : G.IsLocallyFinite)
    {f : RootedMultigraphClass → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ G.empiricalRootedAvg hloc f := by
  classical
  by_cases hfin : Finite V(G)
  · let _ : Fintype V(G) := @Fintype.ofFinite _ hfin
    rw [empiricalRootedAvg_def, tsum_fintype]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (Nat.cast_nonneg _)
  · have : Infinite V(G) := not_finite_iff_infinite.mp hfin
    rw [empiricalRootedAvg_def, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero]

/-- Uniform supremum bound for `empiricalRootedAvg`: if `|f x| ≤ M` everywhere, then
`|G.empiricalRootedAvg hloc f| ≤ M`. -/
theorem abs_empiricalRootedAvg_le (G : Graph α β) (hloc : G.IsLocallyFinite)
    {f : RootedMultigraphClass → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |G.empiricalRootedAvg hloc f| ≤ M := by
  classical
  obtain ⟨x₀, -, -, -⟩ := exists_ne_rootedMultigraphClass
  have hM : 0 ≤ M := (abs_nonneg (f x₀)).trans (hf x₀)
  by_cases hfin : Finite V(G)
  · let _ : Fintype V(G) := @Fintype.ofFinite _ hfin
    rcases eq_or_ne (Nat.card V(G)) 0 with h0 | hne
    · rw [empiricalRootedAvg_def, h0, Nat.cast_zero, div_zero, abs_zero]; exact hM
    · have hpos : (0 : ℝ) < Nat.card V(G) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [empiricalRootedAvg_def, tsum_fintype, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ v : V(G), f (rootedComponentClass G hloc v.val v.property)|
        _ ≤ ∑ v : V(G), |f (rootedComponentClass G hloc v.val v.property)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : V(G), M := Finset.sum_le_sum fun _ _ ↦ hf _
        _ = M * (Nat.card V(G) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
              mul_comm]
  · have : Infinite V(G) := not_finite_iff_infinite.mp hfin
    rw [empiricalRootedAvg_def, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, abs_zero]
    exact hM

/-- Empirical proportion of vertices `v ∈ V(G)` whose rooted `r`-ball equals `z`. -/
noncomputable def ballRootedProp (G : Graph α β) (hloc : G.IsLocallyFinite) (r : ℕ)
    (z : RootedMultigraphClass) : ℝ :=
  G.empiricalRootedAvg hloc (RootedMultigraphClass.ballIndicatorBCF r z)

/-- Unfolding identity for `Graph.ballRootedProp`. -/
theorem ballRootedProp_def (G : Graph α β) (hloc : G.IsLocallyFinite) (r : ℕ)
    (z : RootedMultigraphClass) :
    G.ballRootedProp hloc r z =
      G.empiricalRootedAvg hloc (RootedMultigraphClass.ballIndicatorBCF r z) := (rfl)

/-- `Graph.ballRootedProp` agrees with `empiricalRootedAvg` of `ballIndicatorBCF r z`. -/
theorem ballRootedProp_eq_empiricalRootedAvg_bcf (G : Graph α β) (hloc : G.IsLocallyFinite)
    (r : ℕ) (z : RootedMultigraphClass) :
    G.ballRootedProp hloc r z =
      G.empiricalRootedAvg hloc (RootedMultigraphClass.ballIndicatorBCF r z) := (rfl)

@[simp] theorem ballRootedProp_bot (hloc : (⊥ : Graph α β).IsLocallyFinite) (r : ℕ)
    (z : RootedMultigraphClass) :
    (⊥ : Graph α β).ballRootedProp hloc r z = 0 :=
  empiricalRootedAvg_bot hloc _

/-- Nonnegativity of `Graph.ballRootedProp`. -/
theorem ballRootedProp_nonneg (G : Graph α β) (hloc : G.IsLocallyFinite) (r : ℕ)
    (z : RootedMultigraphClass) : 0 ≤ G.ballRootedProp hloc r z :=
  G.empiricalRootedAvg_nonneg hloc (RootedMultigraphClass.ballIndicatorBCF_nonneg r z)

/-- Upper bound `G.ballRootedProp hloc r z ≤ 1`. -/
theorem ballRootedProp_le_one (G : Graph α β) (hloc : G.IsLocallyFinite) (r : ℕ)
    (z : RootedMultigraphClass) : G.ballRootedProp hloc r z ≤ 1 :=
  (le_abs_self _).trans (G.abs_empiricalRootedAvg_le hloc fun x ↦ by
    rw [abs_of_nonneg (RootedMultigraphClass.ballIndicatorBCF_nonneg r z x)]
    exact RootedMultigraphClass.ballIndicatorBCF_le_one r z x)

/-- On any finite-vertex multigraph, the empirical `r`-ball proportions over a finite set `F` sum to
at most `1`. -/
theorem sum_ballRootedProp_le_one (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite)
    (r : ℕ) (F : Finset RootedMultigraphClass) :
    ∑ z ∈ F, G.ballRootedProp hloc r z ≤ 1 := by
  simp_rw [ballRootedProp_def, ← G.empiricalRootedAvg_finset_sum hloc]
  exact (le_abs_self _).trans (G.abs_empiricalRootedAvg_le hloc fun x ↦ by
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ ↦
      RootedMultigraphClass.ballIndicatorBCF_nonneg r z x)]
    exact RootedMultigraphClass.sum_ballIndicatorBCF_le_one r F x)

/-- Empirical rooted probability measure on `RootedMultigraphClass` of a finite nonempty locally
finite multigraph `G`. -/
noncomputable def empiricalRootedMeasure (G : Graph α β) [Finite V(G)]
    (hloc : G.IsLocallyFinite) (hne : V(G).Nonempty) :
    ProbabilityMeasure RootedMultigraphClass :=
  let μ₀ : Measure RootedMultigraphClass :=
    (Nat.card V(G) : ℝ≥0)⁻¹ •
      Measure.sum (fun v : V(G) ↦ Measure.dirac (rootedComponentClass G hloc v.val v.property))
  have hprob : IsProbabilityMeasure μ₀ := by
    classical
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have : Nonempty V(G) := hne.to_subtype
    have hcard_pos : 0 < Nat.card V(G) := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    have hpos : (Nat.card V(G) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, Measure.sum_apply_of_countable, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, tsum_fintype, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
    change ↑((Nat.card V(G) : ℝ≥0)⁻¹) * (Nat.card V(G) : ℝ≥0∞) = 1
    rw [ENNReal.coe_inv hpos, ENNReal.coe_natCast]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)
  ⟨μ₀, hprob⟩

/-- Underlying Borel measure of `G.empiricalRootedMeasure`. -/
theorem empiricalRootedMeasure_coe (G : Graph α β) [Finite V(G)]
    (hloc : G.IsLocallyFinite) (hne : V(G).Nonempty) :
    (G.empiricalRootedMeasure hloc hne : Measure RootedMultigraphClass) =
      (Nat.card V(G) : ℝ≥0)⁻¹ •
        Measure.sum (fun v : V(G) ↦ Measure.dirac
            (rootedComponentClass G hloc v.val v.property)) := (rfl)

/-- Integrating any bounded continuous function against `G.empiricalRootedMeasure` yields
`G.empiricalRootedAvg`. -/
@[simp] theorem integral_empiricalRootedMeasure (G : Graph α β) [Finite V(G)]
    (hloc : G.IsLocallyFinite) (hne : V(G).Nonempty) (f : RootedMultigraphClass →ᵇ ℝ) :
    ∫ x, f x ∂(G.empiricalRootedMeasure hloc hne : Measure RootedMultigraphClass) =
      G.empiricalRootedAvg hloc f := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let ν : Measure RootedMultigraphClass :=
    Measure.sum (fun v : V(G) ↦ Measure.dirac (rootedComponentClass G hloc v.val v.property))
  have hν : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.sum_apply_of_countable, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top _⟩
  rw [empiricalRootedMeasure_coe, integral_smul_nnreal_measure,
    integral_sum_measure (f.integrable ν)]
  simp only [integral_dirac, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast,
    empiricalRootedAvg_def, div_eq_inv_mul]

/-- The real measure of `{x | ball r x = z}` under `G.empiricalRootedMeasure` equals
`G.ballRootedProp hloc r z`. -/
theorem empiricalRootedMeasure_real_ball (G : Graph α β) [Finite V(G)]
    (hloc : G.IsLocallyFinite) (hne : V(G).Nonempty) (r : ℕ) (z : RootedMultigraphClass) :
    (G.empiricalRootedMeasure hloc hne : Measure RootedMultigraphClass).real
      {x | RootedMultigraphClass.ball r x = z} = G.ballRootedProp hloc r z := by
  rw [← RootedMultigraphClass.integral_ballIndicatorBCF, integral_empiricalRootedMeasure,
    ballRootedProp_def]

end EmpiricalObservables

end Graph

/-! ### Local Weak Convergence and Local Convergence in Probability -/

namespace ProbabilityTheory

open Graph

private theorem tendsto_finset_sum_real {ι α₀ : Type*} {l : Filter α₀} (s : Finset ι)
    {f : ι → α₀ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_finset_sum_real {ι Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_real {ι Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (f j) P := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (integrable_finset_sum_real s hs), ih hs]

private theorem integrable_fun_sub_real {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {f g : Ω₀ → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω - g ω) P := hf.sub hg

private theorem integral_fun_sub_real {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {f g : Ω₀ → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f ω - g ω) ∂P = ∫ ω, f ω ∂P - ∫ ω, g ω ∂P := integral_sub hf hg

private theorem abs_empiricalRootedAvg_sub_sum_le {α₀ : Type u₂} {β₀ : Type u₃}
    (G : Graph α₀ β₀) [Finite V(G)] (hne : V(G).Nonempty) (hloc : G.IsLocallyFinite)
    (f : RootedMultigraphClass → ℝ) (r : ℕ) (F : Finset RootedMultigraphClass) (c M : ℝ)
    (hpt : ∀ x, |f x - ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x| ≤
      c + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x)) :
    |G.empiricalRootedAvg hloc f - ∑ z ∈ F, f z * G.ballRootedProp hloc r z| ≤
      c + M * (1 - ∑ z ∈ F, G.ballRootedProp hloc r z) := by
  have hrew1 : (∑ z ∈ F, f z * G.ballRootedProp hloc r z) =
      G.empiricalRootedAvg hloc
        (fun x ↦ ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x) := by
    simp_rw [ballRootedProp_def, ← G.empiricalRootedAvg_smul hloc,
      ← G.empiricalRootedAvg_finset_sum hloc]
  have hrew2 : c + M * (1 - ∑ z ∈ F, G.ballRootedProp hloc r z) =
      G.empiricalRootedAvg hloc
        (fun x ↦ c + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x)) := by
    simp_rw [ballRootedProp_def]
    rw [G.empiricalRootedAvg_add hloc, G.empiricalRootedAvg_const hne hloc,
      G.empiricalRootedAvg_smul hloc, G.empiricalRootedAvg_sub hloc,
      G.empiricalRootedAvg_const hne hloc, G.empiricalRootedAvg_finset_sum hloc]
  rw [hrew1, ← G.empiricalRootedAvg_sub hloc, hrew2]
  refine abs_le.mpr ⟨?_, G.empiricalRootedAvg_mono hloc fun x ↦ (abs_le.mp (hpt x)).2⟩
  rw [← G.empiricalRootedAvg_neg hloc]
  exact G.empiricalRootedAvg_mono hloc fun x ↦ (abs_le.mp (hpt x)).1

section Modes

variable {Ω : ℕ → Type u₁} [∀ n, MeasurableSpace (Ω n)]
variable {α : ℕ → Type u₂} {β : ℕ → Type u₃}

/-- **Local weak convergence (Benjamini--Schramm convergence)** of a sequence of random locally
finite multigraphs `(G n)` under laws `(P n)` to a probability measure `μ` on
`Graph.RootedMultigraphClass`. -/
def TendstoLocallyWeakly (P : ∀ n, Measure (Ω n)) (G : ∀ n, Ω n → Graph (α n) (β n))
    (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) : Prop :=
  ∀ f : RootedMultigraphClass →ᵇ ℝ,
    Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n))
      atTop (nhds (∫ x, f x ∂(μ : Measure RootedMultigraphClass)))

/-- Unfolding identity for `ProbabilityTheory.TendstoLocallyWeakly`. -/
theorem tendstoLocallyWeakly_def (P : ∀ n, Measure (Ω n)) (G : ∀ n, Ω n → Graph (α n) (β n))
    (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) :
    TendstoLocallyWeakly P G hloc μ ↔
      ∀ f : RootedMultigraphClass →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n))
          atTop (nhds (∫ x, f x ∂(μ : Measure RootedMultigraphClass))) := Iff.rfl

@[simp] theorem tendstoLocallyWeakly_iff (P : ∀ n, Measure (Ω n))
    (G : ∀ n, Ω n → Graph (α n) (β n)) (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) :
    TendstoLocallyWeakly P G hloc μ ↔
      ∀ f : RootedMultigraphClass →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n))
          atTop (nhds (∫ x, f x ∂(μ : Measure RootedMultigraphClass))) := Iff.rfl

/-- **Local convergence in probability** of a sequence of random locally finite multigraphs `(G n)`
under laws `(P n)` to a probability measure `μ` on `Graph.RootedMultigraphClass`. -/
def TendstoLocallyInProb (P : ∀ n, Measure (Ω n)) (G : ∀ n, Ω n → Graph (α n) (β n))
    (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (z : RootedMultigraphClass) (ε : ℝ), 0 < ε →
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
      (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|})
      atTop (nhds 0)

/-- Unfolding identity for `ProbabilityTheory.TendstoLocallyInProb`. -/
theorem tendstoLocallyInProb_def (P : ∀ n, Measure (Ω n)) (G : ∀ n, Ω n → Graph (α n) (β n))
    (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) :
    TendstoLocallyInProb P G hloc μ ↔
      ∀ (r : ℕ), 0 < r → ∀ (z : RootedMultigraphClass) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
          (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|})
          atTop (nhds 0) := Iff.rfl

@[simp] theorem tendstoLocallyInProb_iff (P : ∀ n, Measure (Ω n))
    (G : ∀ n, Ω n → Graph (α n) (β n)) (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
    (μ : ProbabilityMeasure RootedMultigraphClass) :
    TendstoLocallyInProb P G hloc μ ↔
      ∀ (r : ℕ), 0 < r → ∀ (z : RootedMultigraphClass) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
          (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|})
          atTop (nhds 0) := Iff.rfl

end Modes

/-! ### Measurability Helpers and Clopen Fiber Approximation -/

section Approximation

/-- On a countable discrete measurable space, every empirical rooted average is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_empiricalRootedAvg_of_countable {Ω₀ : Type u₁}
    [MeasurableSpace Ω₀] [Countable Ω₀] [MeasurableSingletonClass Ω₀] (P : Measure Ω₀)
    {α₀ : Type u₂} {β₀ : Type u₃} (G : Ω₀ → Graph α₀ β₀)
    (hloc : ∀ ω, (G ω).IsLocallyFinite) (f : RootedMultigraphClass → ℝ) :
    AEStronglyMeasurable (fun ω ↦ (G ω).empiricalRootedAvg (hloc ω) f) P :=
  (measurable_of_countable _).aestronglyMeasurable

/-- If all positive-radius ball proportions `ω ↦ (G ω).ballRootedProp (hloc ω) r z` are
`AEStronglyMeasurable` and each `V(G ω)` is finite, then `ω ↦ (G ω).empiricalRootedAvg (hloc ω) f`
is `AEStronglyMeasurable` for every `f : RootedMultigraphClass →ᵇ ℝ`. -/
theorem aestronglyMeasurable_empiricalRootedAvg_of_ballRootedProp {Ω₀ : Type u₁}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {α₀ : Type u₂} {β₀ : Type u₃}
    {G : Ω₀ → Graph α₀ β₀} {hloc : ∀ ω, (G ω).IsLocallyFinite}
    (hfin : ∀ ω, V(G ω).Finite)
    (hball : ∀ r : ℕ, 0 < r → ∀ z : RootedMultigraphClass,
      AEStronglyMeasurable (fun ω ↦ (G ω).ballRootedProp (hloc ω) r z) P)
    (f : RootedMultigraphClass →ᵇ ℝ) :
    AEStronglyMeasurable (fun ω ↦ (G ω).empiricalRootedAvg (hloc ω) f) P := by
  classical
  obtain ⟨x₀, -, -, -⟩ := exists_ne_rootedMultigraphClass
  have hstep : ∀ m : ℕ, AEStronglyMeasurable
      (fun ω ↦ (G ω).empiricalRootedAvg (hloc ω)
        (fun x ↦ f (RootedMultigraphClass.ball (m + 1) x))) P := by
    intro m
    let r := m + 1
    have hr : 0 < r := Nat.succ_pos m
    obtain ⟨e, he⟩ := (RootedMultigraphClass.countable_range_ball r).exists_eq_range
      ⟨RootedMultigraphClass.ball r x₀, x₀, rfl⟩
    let F : ℕ → Finset RootedMultigraphClass := fun N ↦ (Finset.range N).image e
    have hFN : ∀ N, AEStronglyMeasurable
        (fun ω ↦ ∑ z ∈ F N, f z * (G ω).ballRootedProp (hloc ω) r z) P :=
      fun N ↦ Finset.aestronglyMeasurable_fun_sum (F N) fun z _ ↦ (hball r hr z).const_mul (f z)
    refine aestronglyMeasurable_of_tendsto_ae atTop hFN (Filter.Eventually.of_forall fun ω ↦ ?_)
    have : Finite V(G ω) := (hfin ω).to_subtype
    let _ : Fintype V(G ω) := Fintype.ofFinite V(G ω)
    have hidx : ∀ v : V(G ω), ∃ k : ℕ,
        e k = RootedMultigraphClass.ball r (rootedComponentClass (G ω) (hloc ω) v.val v.property) :=
      fun v ↦ by
        have hm : RootedMultigraphClass.ball r (rootedComponentClass (G ω)
            (hloc ω) v.val v.property) ∈
            Set.range e := by rw [← he]; exact ⟨_, rfl⟩
        exact hm
    choose idx hidx using hidx
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.univ.sup idx + 1) fun N hN ↦ ?_
    simp_rw [ballRootedProp_def, ← (G ω).empiricalRootedAvg_smul (hloc ω),
      ← (G ω).empiricalRootedAvg_finset_sum (hloc ω)]
    rw [empiricalRootedAvg_def, empiricalRootedAvg_def, tsum_fintype, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmemF : RootedMultigraphClass.ball r (rootedComponentClass (G ω)
        (hloc ω) v.val v.property) ∈
        F N := Finset.mem_image.mpr ⟨idx v, Finset.mem_range.mpr
          (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ v))
            (lt_of_lt_of_le (Nat.lt_succ_self _) hN)), hidx v⟩
    exact RootedMultigraphClass.sum_mul_ballIndicatorBCF_of_mem f hmemF
  refine aestronglyMeasurable_of_tendsto_ae atTop hstep (Filter.Eventually.of_forall fun ω ↦ ?_)
  have : Finite V(G ω) := (hfin ω).to_subtype
  let _ : Fintype V(G ω) := Fintype.ofFinite V(G ω)
  simp_rw [empiricalRootedAvg_def, tsum_fintype]
  refine Tendsto.div_const (tendsto_finset_sum_real Finset.univ fun v _ ↦ ?_) _
  refine f.continuous.continuousAt.tendsto.comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun m hm ↦ ?_⟩
  let xv := rootedComponentClass (G ω) (hloc ω) v.val v.property
  have hd : dist (RootedMultigraphClass.ball (m + 1) xv) xv ≤ 1 / ((m : ℝ) + 1) :=
    (RootedMultigraphClass.dist_le_one_div_add_one_iff _ xv m).mpr
      (RootedMultigraphClass.ball_ball_of_le m.le_succ xv)
  have hm' : (K : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
  exact (hd.trans (one_div_le_one_div_of_le (by positivity) hm')).trans_lt hK

private theorem exists_finset_ball_approx (μ : ProbabilityMeasure RootedMultigraphClass)
    (f : RootedMultigraphClass →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℕ) (_ : 0 < r) (F : Finset RootedMultigraphClass) (M : ℝ),
      0 < M ∧
      (∀ x, |f x - ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x| ≤
        η / 4 + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x)) ∧
      1 - η / (4 * M) < ∑ z ∈ F, (μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.ball r x = z} ∧
      |∫ x, f x ∂(μ : Measure RootedMultigraphClass) -
        ∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
          {x | RootedMultigraphClass.ball r x = z}| ≤ η / 2 := by
  classical
  let ν : Measure RootedMultigraphClass := μ
  let M : ℝ := max ‖f‖ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hfM : ∀ x, |f x| ≤ M := fun x ↦
    (Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x).trans (le_max_left _ _)
  let η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le_one : η₀ ≤ 1 := min_le_right _ _
  have hη₀_le : η₀ ≤ η := min_le_left _ _
  let δ : ℝ := η₀ / (8 * M + 8)
  have hδ_pos : 0 < δ := div_pos hη₀_pos (by linarith)
  have hδ_lt_one : δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hδ_lt_quarter : δ ≤ η / 4 := by
    have h1 : δ ≤ η₀ / 8 := div_le_div_of_nonneg_left hη₀_pos.le (by positivity) (by linarith)
    linarith
  have h2δ_lt : 2 * δ < η / (4 * M) := by
    have h1 : 2 * δ < η₀ / (4 * M) := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    exact h1.trans_le (div_le_div_of_nonneg_right hη₀_le (by positivity))
  let Good : ℕ → Set RootedMultigraphClass := fun r ↦
    {x | ∀ y₁ y₂, RootedMultigraphClass.ball r y₁ = RootedMultigraphClass.ball r x →
      RootedMultigraphClass.ball r y₂ = RootedMultigraphClass.ball r x → |f y₁ - f y₂| ≤ δ}
  have hGood_mono : Monotone fun k : ℕ ↦ Good (k + 1) := fun k₁ k₂ hk x hx y₁ y₂ hy₁ hy₂ ↦ by
    have hs : k₁ + 1 ≤ k₂ + 1 := Nat.add_le_add_right hk 1
    exact hx y₁ y₂
      (by rw [← RootedMultigraphClass.ball_ball_of_le hs y₁,
            ← RootedMultigraphClass.ball_ball_of_le hs x, hy₁])
      (by rw [← RootedMultigraphClass.ball_ball_of_le hs y₂,
            ← RootedMultigraphClass.ball_ball_of_le hs x, hy₂])
  have hGood_univ : (⋃ k : ℕ, Good (k + 1)) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (δ / 2)
      (half_pos hδ_pos)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
    refine ⟨k, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    have hd₁ := ((RootedMultigraphClass.dist_lt_one_div_add_one_iff y₁ x k).mpr hy₁).trans hk
    have hd₂ := ((RootedMultigraphClass.dist_lt_one_div_add_one_iff y₂ x k).mpr hy₂).trans hk
    have hf₁ : |f y₁ - f x| < δ / 2 := by simpa [Real.dist_eq] using hcont hd₁
    have hf₂ : |f y₂ - f x| < δ / 2 := by simpa [Real.dist_eq] using hcont hd₂
    calc |f y₁ - f y₂| = |(f y₁ - f x) - (f y₂ - f x)| := by ring_nf
      _ ≤ |f y₁ - f x| + |f y₂ - f x| := abs_sub _ _
      _ ≤ δ := by linarith
  have hGood_tendsto : Tendsto (fun k ↦ ν.real (Good (k + 1))) atTop (nhds 1) := by
    have hm := tendsto_measure_iUnion_atTop (μ := ν) hGood_mono
    rw [hGood_univ, measure_univ] at hm
    exact ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hm).congr fun _ ↦ rfl
  obtain ⟨k, hk⟩ := (hGood_tendsto.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).exists
  let r := k + 1
  have hr : 0 < r := Nat.succ_pos k
  have hGood_ne : (Good r).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at hk
    linarith
  let S : Set RootedMultigraphClass := RootedMultigraphClass.ball r '' Good r
  obtain ⟨e, he⟩ := ((RootedMultigraphClass.countable_range_ball r).mono
    (image_subset_range _ _)).exists_eq_range (hGood_ne.image _)
  let FN : ℕ → Finset RootedMultigraphClass := fun N ↦ (Finset.range N).image e
  let UN : ℕ → Set RootedMultigraphClass :=
    fun N ↦ ⋃ z ∈ FN N, {x | RootedMultigraphClass.ball r x = z}
  have hUN_mono : Monotone UN := fun _ _ hN _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨z, hz, hxz⟩
    exact mem_iUnion₂.mpr ⟨z, Finset.image_subset_image (Finset.range_mono hN) hz, hxz⟩
  have hUN_eq : (⋃ N : ℕ, UN N) = Good r := by
    ext x; simp only [UN, mem_iUnion]
    refine ⟨fun ⟨_, z, hzF, hxz⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzF
      have hej : e j ∈ S := by dsimp [S]; rw [he]; exact ⟨j, rfl⟩
      rcases hej with ⟨x₀, hx₀, hx₀z⟩
      exact fun y₁ y₂ hy₁ hy₂ ↦ hx₀ y₁ y₂ (hy₁.trans (hxz.trans hx₀z.symm))
        (hy₂.trans (hxz.trans hx₀z.symm))
    · have hmem : RootedMultigraphClass.ball r x ∈ Set.range e := by rw [← he]; exact ⟨x, hx, rfl⟩
      rcases hmem with ⟨j, hj⟩
      exact ⟨j + 1, e j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩,
        hj.symm⟩
  have hUN_tendsto : Tendsto (fun N ↦ ν.real (UN N)) atTop (nhds (ν.real (Good r))) := by
    have hm := tendsto_measure_iUnion_atTop (μ := ν) hUN_mono
    rw [hUN_eq] at hm
    exact ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hm).congr fun _ ↦ rfl
  obtain ⟨N, hN⟩ := (hUN_tendsto.eventually
    (lt_mem_nhds (by linarith : 1 - 2 * δ < ν.real (Good r)))).exists
  let F := FN N
  have hUN_sum : ν.real (UN N) =
      ∑ z ∈ F, ν.real {x | RootedMultigraphClass.ball r x = z} :=
    measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂))
      (fun z _ ↦ (RootedMultigraphClass.isClopen_ball_eq r z).2.measurableSet)
  have hF_osc : ∀ z ∈ F, ∀ y, RootedMultigraphClass.ball r y = z → |f y - f z| ≤ δ := by
    intro z hz y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    have hej : e j ∈ S := by dsimp [S]; rw [he]; exact ⟨j, rfl⟩
    rcases hej with ⟨x₀, hx₀, hx₀z⟩
    exact hx₀ y (e j) (hy.trans hx₀z.symm)
      (by rw [← hx₀z, RootedMultigraphClass.ball_ball_of_le le_rfl])
  have hpt : ∀ x, |f x - ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x| ≤
      δ + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x) := fun x ↦ by
    by_cases hxF : RootedMultigraphClass.ball r x ∈ F
    · rw [RootedMultigraphClass.sum_ballIndicatorBCF_eq_one_of_mem hxF,
        RootedMultigraphClass.sum_mul_ballIndicatorBCF_of_mem f hxF, sub_self, mul_zero, add_zero]
      exact hF_osc _ hxF x rfl
    · rw [RootedMultigraphClass.sum_ballIndicatorBCF_eq_zero_of_notMem hxF,
        RootedMultigraphClass.sum_mul_ballIndicatorBCF_of_notMem f hxF, sub_zero, sub_zero, mul_one]
      linarith [hfM x]
  refine ⟨r, hr, F, M, hM0, fun x ↦ (hpt x).trans (by linarith), by linarith [hUN_sum ▸ hN], ?_⟩
  have hint_ind : ∀ z ∈ F, Integrable (RootedMultigraphClass.ballIndicatorBCF r z) ν :=
    fun z _ ↦ (RootedMultigraphClass.ballIndicatorBCF r z).integrable ν
  have hint_g : Integrable
      (fun x ↦ ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x) ν :=
    integrable_finset_sum_real F fun z hz ↦ (hint_ind z hz).const_mul (f z)
  have hint_s : Integrable (fun x ↦ ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x) ν :=
    integrable_finset_sum_real F hint_ind
  have hg_int : ∫ x, (∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x) ∂ν =
      ∑ z ∈ F, f z * ν.real {x | RootedMultigraphClass.ball r x = z} := by
    rw [integral_finset_sum_real F fun z hz ↦ (hint_ind z hz).const_mul (f z)]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [integral_const_mul, RootedMultigraphClass.integral_ballIndicatorBCF]
  have hs_int : ∫ x, (∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x) ∂ν =
      ∑ z ∈ F, ν.real {x | RootedMultigraphClass.ball r x = z} := by
    rw [integral_finset_sum_real F hint_ind]
    exact Finset.sum_congr rfl fun z _ ↦ RootedMultigraphClass.integral_ballIndicatorBCF ν r z
  have hsub_int : Integrable
      (fun x ↦ 1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x) ν :=
    integrable_fun_sub_real (integrable_const 1) hint_s
  have hh_int : ∫ x, (δ + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x)) ∂ν =
      δ + M * (1 - ∑ z ∈ F, ν.real {x | RootedMultigraphClass.ball r x = z}) := by
    rw [integral_add (integrable_const δ) (hsub_int.const_mul M), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_fun_sub_real (integrable_const 1) hint_s,
      integral_const, probReal_univ, one_smul, hs_int]
  calc |∫ x, f x ∂ν - ∑ z ∈ F, f z * ν.real {x | RootedMultigraphClass.ball r x = z}|
    _ = ‖∫ x, (f x - ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x) ∂ν‖ := by
        rw [← hg_int, ← integral_fun_sub_real (f.integrable ν) hint_g, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - ∑ z ∈ F, f z * RootedMultigraphClass.ballIndicatorBCF r z x‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (δ + M * (1 - ∑ z ∈ F, RootedMultigraphClass.ballIndicatorBCF r z x)) ∂ν :=
        integral_mono (integrable_fun_sub_real (f.integrable ν) hint_g).norm
          ((integrable_const δ).add (hsub_int.const_mul M))
          fun x ↦ by rw [Real.norm_eq_abs]; exact hpt x
    _ = δ + M * (1 - ∑ z ∈ F, ν.real {x | RootedMultigraphClass.ball r x = z}) := hh_int
    _ ≤ δ + M * (2 * δ) := by have := hUN_sum ▸ hN; nlinarith
    _ ≤ η₀ / 2 := by
        have h4M : (4 * M + 4) * δ = η₀ / 2 := by dsimp [δ]; field_simp; ring
        nlinarith
    _ ≤ η / 2 := by linarith

end Approximation

/-! ### Cylinder Criteria, Bounded-Continuous Equivalence, and Mode Implications -/

section MainEquivalences

variable {Ω : ℕ → Type u₁} [∀ n, MeasurableSpace (Ω n)]
variable {α : ℕ → Type u₂} {β : ℕ → Type u₃}

/-- Local weak convergence implies convergence of expected empirical `r`-ball proportions for every
radius `r : ℕ` and rooted ball class `z`. -/
theorem tendstoLocallyWeakly_ballRootedProp {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass} (h : TendstoLocallyWeakly P G hloc μ)
    (r : ℕ) (z : RootedMultigraphClass) :
    Tendsto (fun n ↦ ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) atTop
      (nhds ((μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z})) :=
  by
    have hf := h (RootedMultigraphClass.ballIndicatorBCF r z)
    rwa [RootedMultigraphClass.integral_ballIndicatorBCF] at hf

/-- **Cylinder characterization of local weak convergence**: convergence of expected empirical
`r`-ball proportions for all `r > 0` and `z` implies `TendstoLocallyWeakly`. -/
theorem tendstoLocallyWeakly_of_ballRootedProp {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    (hmeas : ∀ (f : RootedMultigraphClass →ᵇ ℝ) (n : ℕ),
      AEStronglyMeasurable (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f) (P n))
    (hball : ∀ (r : ℕ), 0 < r → ∀ z : RootedMultigraphClass,
      Tendsto (fun n ↦ ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) atTop
        (nhds ((μ : Measure RootedMultigraphClass).real
          {x | RootedMultigraphClass.ball r x = z}))) :
    TendstoLocallyWeakly P G hloc μ := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, F, M, hM, hpt, hmass, hint⟩ := exists_finset_ball_approx μ f (half_pos hε)
  have hsum_mass : Tendsto
      (fun n ↦ ∑ z ∈ F, ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) atTop
      (nhds (∑ z ∈ F, (μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.ball r x = z})) :=
    tendsto_finset_sum_real F fun z _ ↦ hball r hr z
  have hsum_val : Tendsto
      (fun n ↦ ∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) atTop
      (nhds (∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.ball r x = z})) :=
    tendsto_finset_sum_real F fun z _ ↦ (hball r hr z).const_mul (f z)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hsum_mass.eventually (lt_mem_nhds hmass))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsum_val (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hint_f : Integrable (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f) (P n) :=
    Integrable.of_bound (hmeas f n) ‖f‖ (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (G n ω).abs_empiricalRootedAvg_le (hloc n ω) fun x ↦
        Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x)
  have hint_z : ∀ z : RootedMultigraphClass,
      Integrable (fun ω ↦ (G n ω).ballRootedProp (hloc n ω) r z) (P n) := fun z ↦ by
    simp_rw [ballRootedProp_def]
    exact Integrable.of_bound (hmeas (RootedMultigraphClass.ballIndicatorBCF r z) n) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, ← ballRootedProp_def,
          abs_of_nonneg ((G n ω).ballRootedProp_nonneg (hloc n ω) r z)]
        exact (G n ω).ballRootedProp_le_one (hloc n ω) r z)
  have hint_fz : Integrable (fun ω ↦ ∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z) (P n) :=
    integrable_finset_sum_real F fun z _ ↦ (hint_z z).const_mul (f z)
  have hint_sz : Integrable (fun ω ↦ ∑ z ∈ F, (G n ω).ballRootedProp (hloc n ω) r z) (P n) :=
    integrable_finset_sum_real F fun z _ ↦ hint_z z
  have havg_diff : |∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n) -
      ∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)| ≤
      (ε / 2) / 4 + M * (1 - ∑ z ∈ F, ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) := by
    have hlin : (∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) =
        ∫ ω, (∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z) ∂(P n) := by
      rw [integral_finset_sum_real F fun z _ ↦ (hint_z z).const_mul (f z)]
      exact Finset.sum_congr rfl fun z _ ↦ (integral_const_mul _ _).symm
    have hsub_int : Integrable
        (fun ω ↦ 1 - ∑ z ∈ F, (G n ω).ballRootedProp (hloc n ω) r z) (P n) :=
      integrable_fun_sub_real (integrable_const 1) hint_sz
    calc |∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n) -
          ∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)|
      _ = ‖∫ ω, ((G n ω).empiricalRootedAvg (hloc n ω) f -
            ∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z) ∂(P n)‖ := by
          rw [hlin, ← integral_fun_sub_real hint_f hint_fz, Real.norm_eq_abs]
      _ ≤ ∫ ω, ‖(G n ω).empiricalRootedAvg (hloc n ω) f -
            ∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z‖ ∂(P n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ((ε / 2) / 4 + M *
            (1 - ∑ z ∈ F, (G n ω).ballRootedProp (hloc n ω) r z)) ∂(P n) :=
          integral_mono (integrable_fun_sub_real hint_f hint_fz).norm
            ((integrable_const _).add (hsub_int.const_mul M))
            fun ω ↦ by
              rw [Real.norm_eq_abs]
              have : Finite V(G n ω) := (hfin n ω).to_subtype
              exact abs_empiricalRootedAvg_sub_sum_le (G n ω) (hne n ω) (hloc n ω) f r F
                ((ε / 2) / 4) M hpt
      _ = (ε / 2) / 4 + M * (1 - ∑ z ∈ F, ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) := by
          rw [integral_add (integrable_const _) (hsub_int.const_mul M),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_fun_sub_real (integrable_const 1) hint_sz,
            integral_const, probReal_univ, one_smul,
            integral_finset_sum_real F fun z _ ↦ hint_z z]
  have hb₁ : |∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n) -
      ∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)| < ε / 4 := by
    have hm_n := hN₁ n hn₁
    have hmul := mul_lt_mul_of_pos_left (by linarith :
      1 - ∑ z ∈ F, ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n) < (ε / 2) / (4 * M)) hM
    have hsimp : M * ((ε / 2) / (4 * M)) = ε / 8 := by field_simp; ring
    linarith
  have hb₂ : |∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n) -
      ∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.ball r x = z}| < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ n hn₂
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂(P n))
    (∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n))
    (∫ x, f x ∂(μ : Measure RootedMultigraphClass))
  have htri2 := abs_sub_le
    (∑ z ∈ F, f z * ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n))
    (∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
      {x | RootedMultigraphClass.ball r x = z})
    (∫ x, f x ∂(μ : Measure RootedMultigraphClass))
  rw [abs_sub_comm] at hint
  linarith

/-- Equivalence between `TendstoLocallyWeakly` and convergence of all positive-radius expected
empirical ball proportions. -/
theorem tendstoLocallyWeakly_iff_forall_ballRootedProp {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    (hmeas : ∀ (f : RootedMultigraphClass →ᵇ ℝ) (n : ℕ),
      AEStronglyMeasurable (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f) (P n)) :
    TendstoLocallyWeakly P G hloc μ ↔
      ∀ (r : ℕ), 0 < r → ∀ z : RootedMultigraphClass,
        Tendsto (fun n ↦ ∫ ω, (G n ω).ballRootedProp (hloc n ω) r z ∂(P n)) atTop
          (nhds ((μ : Measure RootedMultigraphClass).real
            {x | RootedMultigraphClass.ball r x = z})) :=
  ⟨fun h r _ z ↦ tendstoLocallyWeakly_ballRootedProp h r z,
    tendstoLocallyWeakly_of_ballRootedProp hfin hne hmeas⟩

private theorem tendsto_prob_finset_sum {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {ι : Type*} (F : Finset ι) (c : ι → ℝ) (Δ : ι → ∀ n, Ω n → ℝ)
    (hΔ : ∀ z ∈ F, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ |Δ z n ω|}) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |∑ z ∈ F, c z * Δ z n ω|}) atTop (nhds 0) := by
  let δz : ι → ℝ := fun z ↦ ε / (((F.card : ℝ) + 1) * (|c z| + 1))
  have hδz : ∀ z, 0 < δz z := fun z ↦
    div_pos hε (mul_pos (by positivity) (by positivity))
  have hsub : ∀ n, {ω | ε ≤ |∑ z ∈ F, c z * Δ z n ω|} ⊆
      ⋃ z ∈ F, {ω | δz z ≤ |Δ z n ω|} := fun n ω hω ↦ by
    by_contra hnot
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hterm : ∀ z ∈ F, |c z * Δ z n ω| ≤ ε / ((F.card : ℝ) + 1) := fun z hz ↦ by
      have hc_ne : |c z| + 1 ≠ 0 := by positivity
      have hf_ne : (F.card : ℝ) + 1 ≠ 0 := by positivity
      rw [abs_mul]
      calc |c z| * |Δ z n ω|
        _ ≤ (|c z| + 1) * |Δ z n ω| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (|c z| + 1) * δz z := mul_le_mul_of_nonneg_left (hnot z hz).le (by positivity)
        _ = ε / ((F.card : ℝ) + 1) := by dsimp [δz]; field_simp
    have htot : |∑ z ∈ F, c z * Δ z n ω| < ε := by
      calc |∑ z ∈ F, c z * Δ z n ω|
        _ ≤ ∑ z ∈ F, |c z * Δ z n ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ F, ε / ((F.card : ℝ) + 1) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ) * (ε / ((F.card : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    exact not_le_of_gt htot hω
  refine squeeze_zero (g := fun n ↦ ∑ z ∈ F, (P n).real {ω | δz z ≤ |Δ z n ω|})
    (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n) (measure_ne_top (P n) _)).trans
      (measureReal_biUnion_finset_le F _)) ?_
  simpa using tendsto_finset_sum_real F fun z hz ↦ hΔ z hz (δz z) (hδz z)

/-- **Equivalence of `TendstoLocallyInProb` with in-probability convergence of empirical averages
for all bounded continuous functions**. -/
theorem tendstoLocallyInProb_iff_forall_bcf {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty) :
    TendstoLocallyInProb P G hloc μ ↔
      ∀ (f : RootedMultigraphClass →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε ≤
          |(G n ω).empiricalRootedAvg (hloc n ω) f -
            ∫ x, f x ∂(μ : Measure RootedMultigraphClass)|}) atTop (nhds 0) := by
  refine ⟨fun hprob f ε hε ↦ ?_, fun hbcf r _ z ε hε ↦ ?_⟩
  · let η := ε / 2
    have hη : 0 < η := half_pos hε
    obtain ⟨r, hr, F, M, hM, hpt, hmass, hint⟩ := exists_finset_ball_approx μ f hη
    let Δ : RootedMultigraphClass → ∀ n, Ω n → ℝ := fun z n ω ↦
      (G n ω).ballRootedProp (hloc n ω) r z -
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}
    have hΔ : ∀ z ∈ F, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ (P n).real {ω | δ ≤ |Δ z n ω|}) atTop (nhds 0) :=
      fun z _ δ hδ ↦ hprob r hr z δ hδ
    have ht₁ := tendsto_prob_finset_sum (P := P) F (fun _ ↦ 1) Δ hΔ
      (div_pos hη (by positivity) : 0 < η / (4 * M))
    have ht₂ := tendsto_prob_finset_sum (P := P) F (fun z ↦ f z) Δ hΔ
      (by positivity : 0 < ε / 4)
    have hsub : ∀ n, {ω | ε ≤ |(G n ω).empiricalRootedAvg (hloc n ω) f -
        ∫ x, f x ∂(μ : Measure RootedMultigraphClass)|} ⊆
        {ω | η / (4 * M) ≤ |∑ z ∈ F, (1 : ℝ) * Δ z n ω|} ∪
          {ω | ε / 4 ≤ |∑ z ∈ F, f z * Δ z n ω|} := by
      intro n ω hω
      change ε ≤ |(G n ω).empiricalRootedAvg (hloc n ω) f -
        ∫ x, f x ∂(μ : Measure RootedMultigraphClass)| at hω
      by_contra hnot
      simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le, one_mul] at hnot
      have : Finite V(G n ω) := (hfin n ω).to_subtype
      have havg_pt := abs_empiricalRootedAvg_sub_sum_le (G n ω) (hne n ω) (hloc n ω) f r F
        (η / 4) M hpt
      have h1 : |∑ z ∈ F, (G n ω).ballRootedProp (hloc n ω) r z -
          ∑ z ∈ F, (μ : Measure RootedMultigraphClass).real
            {x | RootedMultigraphClass.ball r x = z}| < η / (4 * M) := by
        simpa only [Δ, Finset.sum_sub_distrib] using hnot.1
      have h2 : |∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z -
          ∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
            {x | RootedMultigraphClass.ball r x = z}| < ε / 4 := by
        simpa only [Δ, mul_sub, Finset.sum_sub_distrib] using hnot.2
      have hhalf : η / (4 * M) + η / (4 * M) = η / (2 * M) := by field_simp; ring
      have hmass_ω : 1 - ∑ z ∈ F, (G n ω).ballRootedProp (hloc n ω) r z < η / (2 * M) := by
        linarith [(abs_lt.mp h1).1]
      have havg_lt : |(G n ω).empiricalRootedAvg (hloc n ω) f -
          ∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z| < 3 * η / 4 := by
        have hM_mul := mul_lt_mul_of_pos_left hmass_ω hM
        have hM_simp : M * (η / (2 * M)) = η / 2 := by field_simp
        linarith
      have htri1 := abs_sub_le ((G n ω).empiricalRootedAvg (hloc n ω) f)
        (∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z)
        (∫ x, f x ∂(μ : Measure RootedMultigraphClass))
      have htri2 := abs_sub_le (∑ z ∈ F, f z * (G n ω).ballRootedProp (hloc n ω) r z)
        (∑ z ∈ F, f z * (μ : Measure RootedMultigraphClass).real
          {x | RootedMultigraphClass.ball r x = z})
        (∫ x, f x ∂(μ : Measure RootedMultigraphClass))
      rw [abs_sub_comm] at hint
      dsimp [η] at havg_lt hint
      linarith
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n) (measure_ne_top (P n) _)).trans
        (measureReal_union_le _ _)) ?_
    simpa using ht₁.add ht₂
  · have hf := hbcf (RootedMultigraphClass.ballIndicatorBCF r z) ε hε
    rwa [RootedMultigraphClass.integral_ballIndicatorBCF] at hf

/-- **Local convergence in probability implies local weak convergence** under almost-everywhere
strong measurability of empirical rooted averages. -/
theorem TendstoLocallyInProb.tendstoLocallyWeakly {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty)
    (hmeas : ∀ (f : RootedMultigraphClass →ᵇ ℝ) (n : ℕ),
      AEStronglyMeasurable (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f) (P n)) :
    TendstoLocallyWeakly P G hloc μ := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := ∫ x, f x ∂(μ : Measure RootedMultigraphClass)
  have hc : |c| ≤ ‖f‖ := by
    simpa [c, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (C := ‖f‖)
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)).trans (by simp [probReal_univ])
  have htail := (tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob f (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun n ↦ (2 * ‖f‖) * (P n).real {ω | ε / 2 ≤
      |(G n ω).empiricalRootedAvg (hloc n ω) f - c|}) atTop (nhds 0) := by
    simpa using htail.const_mul (2 * ‖f‖)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  let X : Ω n → ℝ := fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f
  have hX_le : ∀ ω, |X ω| ≤ ‖f‖ := fun ω ↦
    (G n ω).abs_empiricalRootedAvg_le (hloc n ω) fun x ↦
      Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x
  let Y : Ω n → ℝ := fun ω ↦ max (-‖f‖) (min ‖f‖ ((hmeas f n).mk X ω))
  have hY_meas : Measurable Y :=
    measurable_const.max (measurable_const.min (hmeas f n).measurable_mk)
  have hXY : X =ᵐ[P n] Y := by
    filter_upwards [(hmeas f n).ae_eq_mk] with ω hω
    dsimp [Y]
    rw [← hω, min_eq_right (abs_le.mp (hX_le ω)).2, max_eq_right (abs_le.mp (hX_le ω)).1]
  have hY_le : ∀ ω, |Y ω - c| ≤ 2 * ‖f‖ := fun ω ↦ by
    have hY_abs : |Y ω| ≤ ‖f‖ := abs_le.mpr
      ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg f)) (min_le_left _ _)⟩
    calc |Y ω - c| ≤ |Y ω| + |c| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith
  let E : Set (Ω n) := {ω | ε / 2 ≤ |Y ω - c|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hY_meas.sub measurable_const))
  have hE_prob : (P n).real E = (P n).real {ω | ε / 2 ≤ |X ω - c|} := by
    rw [measureReal_def, measureReal_def]
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hXY] with ω hω; simp [E, hω]
  have hsplit : ∀ ω, ‖Y ω - c‖ ≤ ε / 2 + E.indicator (fun _ ↦ 2 * ‖f‖) ω := fun ω ↦ by
    rw [Real.norm_eq_abs]
    classical
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact (hY_le ω).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hω, add_zero]; exact le_of_lt (not_le.mp hω)
  have hintY0 : Integrable Y (P n) :=
    Integrable.of_bound hY_meas.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr
          ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg f)) (min_le_left _ _)⟩)
  have hint_ind : Integrable (E.indicator fun _ : Ω n ↦ 2 * ‖f‖) (P n) :=
    (integrable_const (2 * ‖f‖)).indicator hE_meas
  have hdiff : |∫ ω, X ω ∂(P n) - c| ≤ ε / 2 + (2 * ‖f‖) * (P n).real E := by
    have hZ : ∫ ω, X ω ∂(P n) - c = ∫ ω, (Y ω - c) ∂(P n) := by
      rw [integral_congr_ae hXY, integral_sub hintY0 (integrable_const c),
        integral_const, probReal_univ, one_smul]
    calc |∫ ω, X ω ∂(P n) - c|
      _ = ‖∫ ω, (Y ω - c) ∂(P n)‖ := by rw [hZ, Real.norm_eq_abs]
      _ ≤ ∫ ω, ‖Y ω - c‖ ∂(P n) := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (ε / 2 + E.indicator (fun _ ↦ 2 * ‖f‖) ω) ∂(P n) :=
          integral_mono (hintY0.sub (integrable_const c)).norm
            ((integrable_const _).add hint_ind) hsplit
      _ = ε / 2 + (2 * ‖f‖) * (P n).real E := by
          rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ,
            one_smul, integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
  have hn_lt : (2 * ‖f‖) * (P n).real {ω | ε / 2 ≤ |X ω - c|} < ε / 2 := by
    have h0 := hN n hn
    rw [Real.dist_eq, sub_zero] at h0
    exact (le_abs_self _).trans_lt h0
  rw [Real.dist_eq]
  linarith [hE_prob ▸ hdiff]

/-- Under measurability of positive-radius ball proportions, `TendstoLocallyInProb` implies
`TendstoLocallyWeakly`. -/
theorem TendstoLocallyInProb.tendstoLocallyWeakly_of_ballMeasurable {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty)
    (hball : ∀ (n : ℕ) (r : ℕ), 0 < r → ∀ z : RootedMultigraphClass,
      AEStronglyMeasurable (fun ω ↦ (G n ω).ballRootedProp (hloc n ω) r z) (P n)) :
    TendstoLocallyWeakly P G hloc μ :=
  hprob.tendstoLocallyWeakly hfin hne fun f n ↦
    aestronglyMeasurable_empiricalRootedAvg_of_ballRootedProp (hfin n) (hball n) f

/-- On countable discrete probability spaces, `TendstoLocallyInProb` implies
`TendstoLocallyWeakly` without separate measurability assumptions. -/
theorem TendstoLocallyInProb.tendstoLocallyWeakly_of_countable {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, Countable (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty) :
    TendstoLocallyWeakly P G hloc μ :=
  hprob.tendstoLocallyWeakly hfin hne fun f n ↦
    aestronglyMeasurable_empiricalRootedAvg_of_countable (P n) (G n) (hloc n) f

/-- On a fixed probability space `(Ω₀, P₀)`, `TendstoLocallyInProb` is equivalent to
`MeasureTheory.TendstoInMeasure` of all positive-radius ball proportions. -/
theorem tendstoLocallyInProb_const_iff_tendstoInMeasure {Ω₀ : Type u₁} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {G : ∀ n, Ω₀ → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass} :
    TendstoLocallyInProb (fun _ ↦ P₀) G hloc μ ↔
      ∀ (r : ℕ), 0 < r → ∀ z : RootedMultigraphClass,
        TendstoInMeasure P₀ (fun n ω ↦ (G n ω).ballRootedProp (hloc n ω) r z) atTop
          (fun _ ↦ (μ : Measure RootedMultigraphClass).real
            {x | RootedMultigraphClass.ball r x = z}) := by
  simp_rw [tendstoLocallyInProb_iff, tendstoInMeasure_iff_norm, Real.norm_eq_abs]
  refine ⟨fun h r hr z ε hε ↦ ?_, fun h r hr z ε hε ↦ ?_⟩
  · have ht := h r hr z ε hε
    let A : ℕ → Set Ω₀ := fun n ↦ {ω | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
      (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|}
    have heq : (fun n ↦ P₀ (A n)) = fun n ↦ ENNReal.ofReal (P₀.real (A n)) := by
      ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₀ (A n))]
    change Tendsto (fun n ↦ P₀ (A n)) atTop (nhds 0)
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  · exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h r hr z ε hε)).congr fun _ ↦ rfl

/-- On a fixed probability space `(Ω₀, P₀)`, `TendstoLocallyInProb` implies
`MeasureTheory.TendstoInMeasure` of `empiricalRootedAvg` for every bounded continuous function. -/
theorem TendstoLocallyInProb.tendstoInMeasure_empiricalRootedAvg {Ω₀ : Type u₁}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G : ∀ n, Ω₀ → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb (fun _ ↦ P₀) G hloc μ)
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    (f : RootedMultigraphClass →ᵇ ℝ) :
    TendstoInMeasure P₀ (fun n ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) f) atTop
      (fun _ ↦ ∫ x, f x ∂(μ : Measure RootedMultigraphClass)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp_rw [Real.norm_eq_abs]
  have ht := (tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob f ε hε
  let A : ℕ → Set Ω₀ := fun n ↦ {ω | ε ≤ |(G n ω).empiricalRootedAvg (hloc n ω) f -
    ∫ x, f x ∂(μ : Measure RootedMultigraphClass)|}
  have heq : (fun n ↦ P₀ (A n)) = fun n ↦ ENNReal.ofReal (P₀.real (A n)) := by
    ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₀ (A n))]
  change Tendsto (fun n ↦ P₀ (A n)) atTop (nhds 0)
  rw [heq, ← ENNReal.ofReal_zero]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

end MainEquivalences

/-! ### Explicit Non-Vacuity and Limit-Separation Benchmark on Growing Edgeless Multigraphs -/

section NonVacuity

private def edgelessGraph (n : ℕ) : Graph (Fin (n + 1)) Empty where
  vertexSet := Set.univ
  edgeSet := ∅
  IsLink e _ _ := Empty.elim e
  isLink_symm := fun e ↦ Empty.elim e
  eq_or_eq_of_isLink_of_isLink e := Empty.elim e
  edge_mem_iff_exists_isLink e := Empty.elim e
  left_mem_of_isLink e := Empty.elim e

@[simp] private theorem edgelessGraph_vertexSet (n : ℕ) : V(edgelessGraph n) = Set.univ := (rfl)

@[simp] private theorem edgelessGraph_edgeSet (n : ℕ) : E(edgelessGraph n) = ∅ := (rfl)

private instance instLooplessEdgelessGraph (n : ℕ) : (edgelessGraph n).Loopless :=
  ⟨fun e ↦ Empty.elim e⟩

private theorem edgelessGraph_isLocallyFinite (n : ℕ) : (edgelessGraph n).IsLocallyFinite :=
  have : Finite E(edgelessGraph n) := by rw [edgelessGraph_edgeSet]; exact Set.finite_empty
  Graph.IsLocallyFinite.of_finite_edgeSet (edgelessGraph n)

private theorem edgelessGraph_closedBallSet_eq_singleton (n : ℕ) (v : Fin (n + 1)) (r : ℕ) :
    (edgelessGraph n).closedBallSet v r = {v} := by
  have hv : v ∈ V(edgelessGraph n) := by simp
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨_, hxV, hd⟩ := mem_closedBallSet_iff.mp hx
    have hne_top : (edgelessGraph n).toSimpleGraph.edist ⟨v, hv⟩ ⟨x, hxV⟩ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top r))
    obtain ⟨p⟩ := SimpleGraph.edist_ne_top_iff_reachable.mp hne_top
    cases p with
    | nil => exact Set.mem_singleton _
    | @cons _ _ _ h _ => obtain ⟨_, e, _⟩ := h; exact Empty.elim e
  · rw [Set.mem_singleton_iff.mp hx]
    exact (edgelessGraph n).self_mem_closedBallSet hv r

private theorem edgelessGraph_ball_rootedComponentClass (n : ℕ) (v : Fin (n + 1))
    (hv : v ∈ V(edgelessGraph n)) (r : ℕ) :
    RootedMultigraphClass.ball r
        (rootedComponentClass (edgelessGraph n) (edgelessGraph_isLocallyFinite n) v hv) =
      RootedMultigraphClass.ball 0
        (rootedComponentClass (edgelessGraph n) (edgelessGraph_isLocallyFinite n) v hv) := by
  have hsub : (edgelessGraph n).ballSubgraph v r = (edgelessGraph n).ballSubgraph v 0 := by
    change (edgelessGraph n).induce ((edgelessGraph n).closedBallSet v r) =
      (edgelessGraph n).induce ((edgelessGraph n).closedBallSet v 0)
    rw [edgelessGraph_closedBallSet_eq_singleton, edgelessGraph_closedBallSet_eq_singleton]
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass]
  congr 1

private theorem edgelessGraph_rootedComponentClass_eq (n : ℕ) (v : V(edgelessGraph n)) :
    rootedComponentClass (edgelessGraph n) (edgelessGraph_isLocallyFinite n) v.val v.property =
      rootedComponentClass (edgelessGraph 0) (edgelessGraph_isLocallyFinite 0) 0 (by simp) := by
  refine RootedMultigraphClass.eq_iff_forall_ball_eq.mpr fun r ↦ ?_
  rw [edgelessGraph_ball_rootedComponentClass n, edgelessGraph_ball_rootedComponentClass 0]
  exact RootedMultigraphClass.ball_zero_eq_of_loopless
    (RootedMultigraphClass.isLoopless_rootedComponentClass (edgelessGraph n)
      (edgelessGraph_isLocallyFinite n) v.val v.property)
    (RootedMultigraphClass.isLoopless_rootedComponentClass (edgelessGraph 0)
      (edgelessGraph_isLocallyFinite 0) 0 (by simp))

/-- **Explicit non-vacuity and limit-separation benchmark**: the growing sequence of
`(n + 1)`-vertex edgeless multigraphs converges locally in probability and locally weakly to the
Dirac point mass `μ` at the isolated-vertex class, while strictly failing both convergence modes
toward a distinct probability measure `ν` on `RootedMultigraphClass`. -/
theorem exists_edgeless_localConvergence :
    ∃ (G : ∀ n : ℕ, Unit → Graph (Fin (n + 1)) Empty)
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
      (μ ν : ProbabilityMeasure RootedMultigraphClass),
      (∀ n, Nat.card V(G n ()) = n + 1) ∧
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc μ ∧
      TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc μ ∧
      ¬ TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc ν ∧
      ¬ TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc ν := by
  classical
  let G : ∀ n : ℕ, Unit → Graph (Fin (n + 1)) Empty := fun n _ ↦ edgelessGraph n
  let hloc : ∀ n ω, (G n ω).IsLocallyFinite := fun n _ ↦ edgelessGraph_isLocallyFinite n
  let x₀ : RootedMultigraphClass :=
    rootedComponentClass (edgelessGraph 0) (edgelessGraph_isLocallyFinite 0) 0 (by simp)
  obtain ⟨a, b, -, hab, -, -, -, -⟩ := exists_ne_rootedMultigraphClass
  let y₀ : RootedMultigraphClass := if a = x₀ then b else a
  have hy₀_ne : y₀ ≠ x₀ := by
    dsimp [y₀]
    split_ifs with hax
    · exact fun hbx ↦ hab (hax.trans hbx.symm)
    · exact hax
  let μ : ProbabilityMeasure RootedMultigraphClass := ⟨Measure.dirac x₀, inferInstance⟩
  let ν : ProbabilityMeasure RootedMultigraphClass := ⟨Measure.dirac y₀, inferInstance⟩
  have hcard : ∀ n, Nat.card V(G n ()) = n + 1 := fun n ↦ by
    change Nat.card (Set.univ : Set (Fin (n + 1))) = n + 1
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hfin : ∀ n ω, V(G n ω).Finite := fun n _ ↦ by
    change (Set.univ : Set (Fin (n + 1))).Finite; exact Set.finite_univ
  have hne : ∀ n ω, V(G n ω).Nonempty := fun _ _ ↦ ⟨0, Set.mem_univ _⟩
  have havg_eq : ∀ (n : ℕ) (f : RootedMultigraphClass → ℝ),
      (G n ()).empiricalRootedAvg (hloc n ()) f = f x₀ := fun n f ↦ by
    have : Finite V(G n ()) := (hfin n ()).to_subtype
    have hcongr : (fun v : V(G n ()) ↦
        f (rootedComponentClass (G n ()) (hloc n ()) v.val v.property)) = fun _ ↦ f x₀ := by
      ext v; exact congrArg f (edgelessGraph_rootedComponentClass_eq n v)
    simpa only [empiricalRootedAvg_def, hcongr] using
      (G n ()).empiricalRootedAvg_const (hne n ()) (hloc n ()) (f x₀)
  have hprob : TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc μ := by
    intro r _ z ε hε
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hval : (G n ()).ballRootedProp (hloc n ()) r z =
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z} := by
      rw [ballRootedProp_def, havg_eq, ← RootedMultigraphClass.integral_ballIndicatorBCF,
        show (μ : Measure RootedMultigraphClass) = Measure.dirac x₀ from rfl, integral_dirac]
    have hem : {ω : Unit | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|} =
        ∅ := by
      ext ⟨⟩; simp [hval, not_le_of_gt hε]
    dsimp only
    rw [hem, measureReal_empty]
  have hweak : TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc μ :=
    hprob.tendstoLocallyWeakly_of_countable hfin hne
  have hnot_weak : ¬ TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc ν := fun hw ↦ by
    have hex : ∃ r : ℕ, RootedMultigraphClass.ball r y₀ ≠ RootedMultigraphClass.ball r x₀ := by
      by_contra hall; push Not at hall
      exact hy₀_ne (RootedMultigraphClass.eq_iff_forall_ball_eq.mpr hall)
    obtain ⟨r₀, hr₀⟩ := hex
    let r := r₀ + 1
    have hr_ne : RootedMultigraphClass.ball r y₀ ≠ RootedMultigraphClass.ball r x₀ := fun heq ↦
      hr₀ (by
        rw [← RootedMultigraphClass.ball_ball_of_le r₀.le_succ y₀,
          ← RootedMultigraphClass.ball_ball_of_le r₀.le_succ x₀, heq])
    let f := RootedMultigraphClass.ballIndicatorBCF r (RootedMultigraphClass.ball r x₀)
    have heq_lim := tendsto_nhds_unique (hweak f) (hw f)
    rw [show (μ : Measure RootedMultigraphClass) = Measure.dirac x₀ from rfl,
      show (ν : Measure RootedMultigraphClass) = Measure.dirac y₀ from rfl,
      integral_dirac, integral_dirac,
      RootedMultigraphClass.ballIndicatorBCF_eq_one rfl,
      RootedMultigraphClass.ballIndicatorBCF_eq_zero hr_ne] at heq_lim
    norm_num at heq_lim
  exact ⟨G, hloc, μ, ν, hcard, fun n ω ↦ ⟨hfin n ω, hne n ω⟩,
    hprob, hweak, hnot_weak, fun hp ↦ hnot_weak (hp.tendstoLocallyWeakly_of_countable hfin hne)⟩

end NonVacuity

end ProbabilityTheory
