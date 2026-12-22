module

public import PaperLib.Topology.BMetricSpace.Contraction
public import PaperLib.Topology.FixedPoint.ClassicalContraction

import Mathlib.Tactic

/-!
# Product-Filter Cauchy Criterion, Lipschitz Maps, and Discrete Metrics on $b$-Metric Spaces

Building on `PaperLib.Topology.BMetricSpace.Contraction` and
`PaperLib.Topology.FixedPoint.ClassicalContraction`, this module develops reusable Lipschitz,
metric-bridge, and discrete-metric infrastructure for Bakhtin–Czerwik $b$-metric spaces:

1. **Product-filter Cauchy criterion**: `BMetric.IsCauchySeq d x` coincides with convergence of
   `(m, n) ↦ d (x m) (x n)` to `0` along `atTop ×ˢ atTop`.
2. **Distance-Lipschitz maps (`BMetric.IsLipschitzWith`)**: identity, composition, monotonicity,
   specialization from `BMetric.IsContraction`, sequential continuity under `BMetric.ConvergesTo`,
   topological continuity between `BMetric.inducedTopology` spaces, and bridges to `LipschitzWith`,
   `ContractingWith`, and `_root_.IsKannanContraction` on metric and pseudometric spaces.
3. **Discrete metric (`BMetric.discreteDist`, `BMetric.DiscreteMetric`) and witnesses**:
   decidability-free discrete distance on an arbitrary type $X$, complete $1$-$b$-metric and
   canonical discrete `MetricSpace` structures, and positive/negative Lipschitz witnesses on
   $(\mathbb{R}, \mathrm{sqDist})$.

## Main declarations

- `BMetric.IsBMetric.isCauchySeq_iff_tendsto_prod`.
- `BMetric.IsLipschitzWith`, `BMetric.IsContraction.isLipschitzWith`,
  `BMetric.IsLipschitzWith.convergesTo_comp`, `BMetric.IsLipschitzWith.continuous_inducedTopology`,
  `BMetric.isLipschitzWith_dist_iff`, `BMetric.isContraction_dist_iff`,
  `BMetric.isKannanContraction_one_dist_iff`.
- `BMetric.discreteDist`, `BMetric.isBMetric_one_discreteDist`, `BMetric.isComplete_discreteDist`,
  `BMetric.DiscreteMetric`, `BMetric.instMetricSpaceDiscreteMetric`,
  `BMetric.instDiscreteTopologyDiscreteMetric`, `BMetric.instCompleteSpaceDiscreteMetric`,
  `BMetric.isLipschitzWith_sqDist_mul`, `BMetric.not_isLipschitzWith_sqDist_discontStepMap`.

## References

* Nicola Fabiano, *Fixed Point Theorem for Path-Averaged Contractions in Complete b-Metric
  Spaces*, arXiv:2510.03820 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace BMetric

/-! ### Joint Product-Filter Cauchy Characterization -/

section CauchyProd

variable {X : Type*}

/-- In any $b$-metric space $(X, d)$, a sequence $(x_n)_{n \in \mathbb{N}}$ is Cauchy if and only if
$(m, n) \mapsto d(x_m, x_n)$ tends to $0$ along `atTop ×ˢ atTop`. -/
theorem IsBMetric.isCauchySeq_iff_tendsto_prod {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} :
    IsCauchySeq d x ↔
      Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) := by
  rw [isCauchySeq_iff, Metric.tendsto_nhds]
  constructor
  · intro hx ε hε
    rcases hx ε hε with ⟨N, hN⟩
    refine Filter.mem_of_superset (Filter.prod_mem_prod (mem_atTop N) (mem_atTop N)) ?_
    rintro ⟨m, n⟩ ⟨hm, hn⟩
    change dist (d (x m) (x n)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x m) (x n))]
    exact hN m hm n hn
  · intro ht ε hε
    rcases Filter.mem_prod_iff.mp (ht ε hε) with ⟨S, hS, T, hT, hST⟩
    rcases mem_atTop_sets.mp hS with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hT with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hmem : (m, n) ∈ S ×ˢ T :=
      ⟨hN₁ m ((le_max_left _ _).trans hm), hN₂ n ((le_max_right _ _).trans hn)⟩
    have hlt : dist (d (x m) (x n)) 0 < ε := hST hmem
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x m) (x n))] at hlt

end CauchyProd

/-! ### Distance-Lipschitz Maps and Metric Bridges -/

section Lipschitz

/-- A map $f : X \to Y$ is *distance-Lipschitz* with constant $L \in \mathbb{R}$ from $(X, d_X)$ to
$(Y, d_Y)$ if $L \ge 0$ and $d_Y(f(x), f(y)) \le L \, d_X(x, y)$ for all $x, y \in X$. -/
def IsLipschitzWith {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (L : ℝ) (f : X → Y) : Prop :=
  0 ≤ L ∧ ∀ x y, dY (f x) (f y) ≤ L * dX x y

/-- Definitional unfolding of `BMetric.IsLipschitzWith`. -/
lemma isLipschitzWith_def {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (L : ℝ) (f : X → Y) :
    IsLipschitzWith dX dY L f = (0 ≤ L ∧ ∀ x y, dY (f x) (f y) ≤ L * dX x y) := rfl

/-- Unfolding characterization of `BMetric.IsLipschitzWith`. -/
@[simp, grind =]
lemma isLipschitzWith_iff {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {L : ℝ} {f : X → Y} :
    IsLipschitzWith dX dY L f ↔ 0 ≤ L ∧ ∀ x y, dY (f x) (f y) ≤ L * dX x y := Iff.rfl

/-- Nonnegativity of the Lipschitz constant in `BMetric.IsLipschitzWith`. -/
lemma IsLipschitzWith.nonneg {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {L : ℝ}
    {f : X → Y} (hf : IsLipschitzWith dX dY L f) : 0 ≤ L := hf.1

/-- Pointwise distance bound for a `BMetric.IsLipschitzWith` map. -/
lemma IsLipschitzWith.dist_le_mul {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {L : ℝ}
    {f : X → Y} (hf : IsLipschitzWith dX dY L f) (x y : X) : dY (f x) (f y) ≤ L * dX x y :=
  hf.2 x y

/-- The identity map on $(X, d_X)$ is distance-Lipschitz with constant $1$. -/
theorem IsLipschitzWith.id {X : Type*} (dX : X → X → ℝ) :
    IsLipschitzWith dX dX 1 (_root_.id : X → X) := ⟨zero_le_one, fun _ _ ↦ by simp⟩

/-- Composition of distance-Lipschitz maps multiplies their Lipschitz constants. -/
theorem IsLipschitzWith.comp {X Y Z : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {L₁ L₂ : ℝ} {f : X → Y} {g : Y → Z} (hg : IsLipschitzWith dY dZ L₂ g)
    (hf : IsLipschitzWith dX dY L₁ f) : IsLipschitzWith dX dZ (L₂ * L₁) (g ∘ f) :=
  ⟨mul_nonneg hg.nonneg hf.nonneg, fun x y ↦ by
    calc dZ (g (f x)) (g (f y)) ≤ L₂ * dY (f x) (f y) := hg.dist_le_mul (f x) (f y)
      _ ≤ L₂ * (L₁ * dX x y) := mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) hg.nonneg
      _ = (L₂ * L₁) * dX x y := by ring⟩

/-- Monotonicity of `BMetric.IsLipschitzWith` in the Lipschitz constant when $d_X \ge 0$. -/
theorem IsLipschitzWith.mono {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {L₁ L₂ : ℝ}
    {f : X → Y} (hf : IsLipschitzWith dX dY L₁ f) (hdX : ∀ x y, 0 ≤ dX x y) (hL : L₁ ≤ L₂) :
    IsLipschitzWith dX dY L₂ f :=
  ⟨hf.nonneg.trans hL, fun x y ↦
    (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL (hdX x y))⟩

/-- Every Banach contraction `BMetric.IsContraction d α T` is distance-Lipschitz with constant
$\alpha$. -/
theorem IsContraction.isLipschitzWith {X : Type*} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) : IsLipschitzWith d d α T := by
  rcases isContraction_iff.mp hT with ⟨hα0, _, hle⟩
  exact ⟨hα0, hle⟩

/-- Sequential continuity of distance-Lipschitz maps when $d_Y \ge 0$. -/
theorem IsLipschitzWith.convergesTo_comp {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {L : ℝ} {f : X → Y} (hf : IsLipschitzWith dX dY L f) (hdY : ∀ u v, 0 ≤ dY u v)
    {u : ℕ → X} {l : X} (hu : ConvergesTo dX u l) : ConvergesTo dY (fun n ↦ f (u n)) (f l) := by
  rw [convergesTo_iff] at hu ⊢
  exact squeeze_zero (fun n ↦ hdY (f (u n)) (f l)) (fun n ↦ hf.dist_le_mul (u n) l)
    (by simpa [mul_zero] using hu.const_mul L)

/-- Topological continuity of distance-Lipschitz maps between `inducedTopology dX` and
`inducedTopology dY` whenever $d_X \ge 0$ (even when $d_X$ or $d_Y$ fails to be continuous). -/
theorem IsLipschitzWith.continuous_inducedTopology {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {L : ℝ} {f : X → Y} (hf : IsLipschitzWith dX dY L f) (hdX : ∀ x y, 0 ≤ dX x y) :
    @Continuous X Y (inducedTopology dX) (inducedTopology dY) f := by
  rw [@continuous_def X Y (inducedTopology dX) (inducedTopology dY)]
  intro V hV x hx
  rcases isOpen_inducedTopology_iff.mp hV (f x) hx with ⟨r, hr, hsub⟩
  have hL1 : 0 < L + 1 := by linarith [hf.nonneg]
  refine ⟨r / (L + 1), div_pos hr hL1, fun y hy ↦ hsub ?_⟩
  rw [mem_bBall_iff] at hy ⊢
  calc dY (f x) (f y) ≤ L * dX x y := hf.dist_le_mul x y
    _ ≤ (L + 1) * dX x y := mul_le_mul_of_nonneg_right (by linarith) (hdX x y)
    _ < (L + 1) * (r / (L + 1)) := mul_lt_mul_of_pos_left hy hL1
    _ = r := mul_div_cancel₀ r hL1.ne'

/-- On pseudometric spaces, `BMetric.IsLipschitzWith dist dist K f` ($K \in \mathbb{R}_{\ge 0}$)
coincides with `LipschitzWith K f`. -/
theorem isLipschitzWith_dist_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} :
    IsLipschitzWith (dist : X → X → ℝ) (dist : Y → Y → ℝ) K f ↔ LipschitzWith K f := by
  rw [isLipschitzWith_iff, lipschitzWith_iff_dist_le_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨K.coe_nonneg, h⟩⟩

/-- On a metric space, `BMetric.IsContraction dist K T` ($K \in \mathbb{R}_{\ge 0}$) coincides with
Mathlib's `ContractingWith K T`. -/
theorem isContraction_dist_iff {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X} :
    IsContraction (dist : X → X → ℝ) K T ↔ ContractingWith K T := by
  rw [isContraction_iff]
  constructor
  · rintro ⟨_, hK1, hle⟩
    exact ⟨NNReal.coe_lt_one.mp hK1, lipschitzWith_iff_dist_le_mul.mpr hle⟩
  · rintro ⟨hK1, hlip⟩
    exact ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK1, lipschitzWith_iff_dist_le_mul.mp hlip⟩

/-- On a pseudometric space, `BMetric.IsKannanContraction 1 dist a T` coincides with
`_root_.IsKannanContraction a T`. -/
theorem isKannanContraction_one_dist_iff {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X} :
    IsKannanContraction 1 (dist : X → X → ℝ) a T ↔ _root_.IsKannanContraction a T := by
  rw [isKannanContraction_iff, _root_.isKannanContraction_iff]
  have hmin : min (1 / 2 : ℝ) (1 / 1) = 1 / 2 := by norm_num
  rw [hmin]

end Lipschitz

/-! ### Discrete Metric and Lipschitz Benchmark Witnesses -/

section DiscreteMetric

/-- The discrete distance $d_{\mathrm{disc}}(x, y)$ on an arbitrary type $X$, equal to $0$ if
$x = y$ and $1$ if $x \ne y$ (defined classically without `[DecidableEq X]`). -/
noncomputable def discreteDist {X : Type*} (x y : X) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1

/-- Definitional unfolding of `BMetric.discreteDist`. -/
lemma discreteDist_def {X : Type*} (x y : X) :
    discreteDist x y = @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1 := rfl

/-- Self-distance vanishes for `BMetric.discreteDist`. -/
@[simp, grind =]
lemma discreteDist_self {X : Type*} (x : X) : discreteDist x x = 0 := by simp [discreteDist_def]

/-- Distinct points have `discreteDist` equal to $1$. -/
lemma discreteDist_of_ne {X : Type*} {x y : X} (h : x ≠ y) : discreteDist x y = 1 := by
  simp [discreteDist_def, h]

/-- Compatibility of `BMetric.discreteDist` with any `[DecidableEq X]` instance. -/
lemma discreteDist_eq_ite {X : Type*} [DecidableEq X] (x y : X) :
    discreteDist x y = if x = y then 0 else 1 := by
  by_cases h : x = y <;> simp [discreteDist_def, h]

/-- Symmetry of `BMetric.discreteDist`. -/
theorem discreteDist_symm {X : Type*} (x y : X) : discreteDist x y = discreteDist y x := by
  classical simp only [discreteDist_eq_ite, eq_comm]

/-- Nonnegativity of `BMetric.discreteDist`. -/
theorem discreteDist_nonneg {X : Type*} (x y : X) : 0 ≤ discreteDist x y := by
  classical rw [discreteDist_eq_ite]; split_ifs <;> norm_num

/-- `BMetric.discreteDist x y = 0` if and only if $x = y$. -/
@[simp, grind =]
theorem discreteDist_eq_zero_iff {X : Type*} {x y : X} : discreteDist x y = 0 ↔ x = y := by
  classical rw [discreteDist_eq_ite]; split_ifs with h <;> simp [h]

/-- Ordinary triangle inequality for `BMetric.discreteDist`. -/
theorem discreteDist_triangle {X : Type*} (x y z : X) :
    discreteDist x z ≤ discreteDist x y + discreteDist y z := by
  classical
  simp only [discreteDist_eq_ite]
  by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all

/-- For every type $X$, `BMetric.discreteDist` is a $b$-metric with constant $s = 1$. -/
theorem isBMetric_one_discreteDist (X : Type*) : IsBMetric 1 (discreteDist : X → X → ℝ) :=
  isBMetric_one_iff.mpr ⟨discreteDist_nonneg, fun _ _ ↦ discreteDist_eq_zero_iff, discreteDist_symm,
    fun x y z ↦ discreteDist_triangle x z y⟩

/-- For every type $X$, $(X, \mathrm{discreteDist})$ is complete under `BMetric.IsComplete`. -/
theorem isComplete_discreteDist (X : Type*) : IsComplete (discreteDist : X → X → ℝ) := by
  rw [isComplete_iff]
  intro x hx
  rcases isCauchySeq_iff.mp hx 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨x N, (isBMetric_one_discreteDist X).convergesTo_iff_eps.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : discreteDist (x n) (x N) < 1 := hN n hn N le_rfl
  by_cases hne : x n = x N
  · rwa [hne, discreteDist_self]
  · exact False.elim (lt_irrefl 1 ((discreteDist_of_ne hne) ▸ hlt))

/-- Type synonym equipping an arbitrary type $X$ with the discrete `{0, 1}`-valued metric. -/
def DiscreteMetric (X : Type*) : Type _ := X

/-- Canonical equivalence from $X$ to `DiscreteMetric X`. -/
def DiscreteMetric.toDiscrete {X : Type*} : X ≃ DiscreteMetric X := Equiv.refl X

/-- Definitional unfolding of `DiscreteMetric.toDiscrete`. -/
lemma DiscreteMetric.toDiscrete_def {X : Type*} :
    (DiscreteMetric.toDiscrete : X ≃ DiscreteMetric X) = Equiv.refl X := rfl

/-- `DiscreteMetric X` inherits `Nonempty` from $X$. -/
instance DiscreteMetric.instNonempty {X : Type*} [Nonempty X] : Nonempty (DiscreteMetric X) := ‹_›

/-- `DiscreteMetric X` inherits `Inhabited` from $X$. -/
instance DiscreteMetric.instInhabited {X : Type*} [Inhabited X] :
    Inhabited (DiscreteMetric X) := ‹_›

/-- `DiscreteMetric X` inherits `Subsingleton` from $X$. -/
instance DiscreteMetric.instSubsingleton {X : Type*} [Subsingleton X] :
    Subsingleton (DiscreteMetric X) := ‹_›

/-- `DiscreteMetric X` inherits `Nontrivial` from $X$. -/
instance DiscreteMetric.instNontrivial {X : Type*} [Nontrivial X] :
    Nontrivial (DiscreteMetric X) := ‹_›

/-- Canonical `{0, 1}`-valued discrete `MetricSpace` structure on `DiscreteMetric X`. -/
noncomputable instance instMetricSpaceDiscreteMetric (X : Type*) :
    MetricSpace (DiscreteMetric X) where
  dist x y := discreteDist (DiscreteMetric.toDiscrete.symm x) (DiscreteMetric.toDiscrete.symm y)
  dist_self x := discreteDist_self _
  dist_comm x y := discreteDist_symm _ _
  dist_triangle x y z := discreteDist_triangle _ _ _
  eq_of_dist_eq_zero h := DiscreteMetric.toDiscrete.symm.injective (discreteDist_eq_zero_iff.mp h)

/-- Distance in `DiscreteMetric X` evaluates to `discreteDist` on underlying elements of $X$. -/
@[simp, grind =]
lemma dist_discreteMetric {X : Type*} (x y : DiscreteMetric X) :
    dist x y =
      discreteDist (DiscreteMetric.toDiscrete.symm x) (DiscreteMetric.toDiscrete.symm y) := rfl

/-- The metric topology on `DiscreteMetric X` is the discrete topology. -/
instance instDiscreteTopologyDiscreteMetric (X : Type*) : DiscreteTopology (DiscreteMetric X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hball : ({x} : Set (DiscreteMetric X)) = Metric.ball x 1 := by
    ext y
    simp only [mem_singleton_iff, Metric.mem_ball, dist_discreteMetric]
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx, discreteDist_of_ne (DiscreteMetric.toDiscrete.symm.injective.ne hyx)]
  exact hball ▸ Metric.isOpen_ball

/-- Every discrete metric space `DiscreteMetric X` is complete. -/
instance instCompleteSpaceDiscreteMetric (X : Type*) : CompleteSpace (DiscreteMetric X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  have hlt := hN n hn N le_rfl
  rw [dist_discreteMetric, discreteDist_of_ne (DiscreteMetric.toDiscrete.symm.injective.ne hne)]
    at hlt
  exact lt_irrefl 1 hlt

/-- Positive witness on $(\mathbb{R}, \mathrm{sqDist})$: for every $c \in \mathbb{R}$, linear
scaling $x \mapsto c x$ is distance-Lipschitz with constant $L = c^2$. -/
theorem isLipschitzWith_sqDist_mul (c : ℝ) :
    IsLipschitzWith sqDist sqDist (c ^ 2) (fun x : ℝ ↦ c * x) :=
  ⟨sq_nonneg c, fun x y ↦ by
    simp only [sqDist_apply]
    exact (by ring : (c * x - c * y) ^ 2 = c ^ 2 * (x - y) ^ 2).le⟩

/-- Negative witness on $(\mathbb{R}, \mathrm{sqDist})$: the step map `BMetric.discontStepMap` is
not distance-Lipschitz on $(\mathbb{R}, \mathrm{sqDist})$ for any constant $L \in \mathbb{R}$. -/
theorem not_isLipschitzWith_sqDist_discontStepMap (L : ℝ) :
    ¬ IsLipschitzWith sqDist sqDist L discontStepMap := by
  intro hL
  have hL0 : 0 ≤ L := hL.nonneg
  have hL1 : 0 < 2 * (L + 1) := by linarith
  let y : ℝ := 2 + 1 / (2 * (L + 1))
  have hy_gt : 2 < y := by
    have hpos : 0 < 1 / (2 * (L + 1)) := one_div_pos.mpr hL1
    linarith
  have hbd := hL.dist_le_mul 2 y
  have h2 : discontStepMap 2 = 0 := by norm_num [discontStepMap_apply]
  have hy : discontStepMap y = -1 / 2 := by
    simp [discontStepMap_apply, not_le.mpr hy_gt]
  rw [h2, hy, sqDist_apply, sqDist_apply] at hbd
  have hsub : 2 - y = -(1 / (2 * (L + 1))) := by dsimp [y]; ring
  rw [hsub] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (sq_nonneg (2 * (L + 1)))
  have hden : 2 * (L + 1) ≠ 0 := hL1.ne'
  have hsimp : L * (-(1 / (2 * (L + 1)))) ^ 2 * (2 * (L + 1)) ^ 2 = L := by
    field_simp [hden]
  rw [hsimp] at hmul
  nlinarith [sq_nonneg L]

end DiscreteMetric

end BMetric
