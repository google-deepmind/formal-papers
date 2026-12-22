module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Affine Cantor Sets and Mass Distribution Dimension Bounds

This module formalizes Hausdorff dimension upper bounds via countable coverings, the Mass
Distribution Principle on Borel extended metric spaces, the infinite product of uniform probability
measures on $\mathbb{N} \to \mathrm{Fin}\,N$, and Hausdorff dimension lower bounds for homogeneous
Cantor trees, nested closed-interval trees, and contracting one-dimensional affine iterated
function systems (including the classical middle-third ternary Cantor system).

## Main declarations

- `Dynamics.dimH_le_one`, `Dynamics.dimH_eq_one_of_volume_ne_zero`,
  `Dynamics.dimH_le_of_forall_ediam_le_tsum`: Hausdorff dimension upper bounds on $\mathbb{R}$ and
  countable-cover upper bounds on Borel extended metric spaces.
- `Dynamics.le_dimH_of_forall_ediam_le`: Mass Distribution Principle on Borel extended metric
  spaces.
- `Dynamics.uniformCylinderMeasure`: infinite product of uniform probability measures on
  $\mathbb{N} \to \mathrm{Fin}\,N$.
- `Dynamics.le_dimH_of_dist_le_and_dist_ge_mul_pow`: Hausdorff dimension lower bound for
  homogeneous Cantor trees in Borel metric spaces.
- `Dynamics.le_dimH_of_nested_Icc`: Hausdorff dimension lower bound for nested closed-interval
  Cantor trees in $\mathbb{R}$.
- `Dynamics.ifsEval`: $n$-step iterated function system evaluation along a symbolic sequence.
- `Dynamics.le_dimH_of_affine_ifs`, `Dynamics.le_dimH_of_affine_ifs_add_mul`: Hausdorff dimension
  lower bounds for homogeneous 1D affine iterated function systems and their affine embeddings.
- `Dynamics.middleThirdIFS`, `Dynamics.le_dimH_of_middleThirdIFS`: classical middle-third Cantor
  contractions on $\mathbb{R}$ and the $\log 2 / \log 3$ Hausdorff dimension lower bound.

## Source correspondence

- `sec:affine-cantor-hausdorff-dimension`: module overview
- `def:uniform-cylinder-measure-cantor`: `Dynamics.uniformCylinderMeasure`,
  `Dynamics.uniformCylinderMeasure_def`, `Dynamics.instIsProbabilityMeasureUniformCylinderMeasure`,
  `Dynamics.uniformCylinderMeasure_pi_finset_singleton`,
  `Dynamics.uniformCylinderMeasure_pi_singleton`,
  `Dynamics.uniformCylinderMeasure_pi_Iio_singleton`, `Dynamics.uniformCylinderMeasure_singleton`,
  `Dynamics.ifsEval`, `Dynamics.ifsEval_zero`, `Dynamics.ifsEval_succ_left`, `Dynamics.ifsEval_one`,
  `Dynamics.ifsEval_const_map`, `Dynamics.ifsEval_id`, `Dynamics.ifsEval_const_seq`
- `thm:mass-distribution-and-affine-ifs-dimension`: `Dynamics.dimH_le_one`,
  `Dynamics.dimH_eq_one_of_volume_ne_zero`, `Dynamics.dimH_le_of_forall_ediam_le_tsum`,
  `Dynamics.le_dimH_of_forall_ediam_le`, `Dynamics.exists_pow_le_and_lt_pow`,
  `Dynamics.continuous_of_dist_le_mul_pow`, `Dynamics.preimage_subset_pi_singleton_of_ediam_lt`,
  `Dynamics.map_uniformCylinderMeasure_apply_eq_zero_of_ediam_eq_zero`,
  `Dynamics.inv_nat_pow_le_inv_mul_rpow_of_mul_pow_le`,
  `Dynamics.map_uniformCylinderMeasure_apply_le_of_ediam_le`,
  `Dynamics.le_dimH_of_dist_le_and_dist_ge_mul_pow`, `Dynamics.iSup_mem_Icc_of_nested`,
  `Dynamics.exists_first_ne_of_ne`, `Dynamics.le_dimH_of_nested_Icc`, `Dynamics.ifsEval_succ`,
  `Dynamics.ifsEval_congr`, `Dynamics.ifsEval_sub`, `Dynamics.ifsEval_mono`,
  `Dynamics.ifsEval_le_iff`, `Dynamics.ifsEval_inv_pow_mul_sub`,
  `Dynamics.exists_pos_sep_of_lt_or_lt`, `Dynamics.le_dimH_of_affine_ifs`,
  `Dynamics.dimH_preimage_add_mul_le`, `Dynamics.le_dimH_of_affine_ifs_add_mul`,
  `Dynamics.middleThirdIFS`, `Dynamics.middleThirdIFS_def`, `Dynamics.middleThirdIFS_apply`,
  `Dynamics.le_dimH_of_middleThirdIFS`

## References

* Mumtaz Hussain, Benjamin Ward, *Liminf approximation sets for abstract rationals*,
  arXiv:2309.13338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section HausdorffDimensionBounds

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- Every subset $S \subseteq \mathbb{R}$ has Hausdorff dimension at most $1$. -/
theorem dimH_le_one (S : Set ℝ) : dimH S ≤ 1 := by
  simpa only [Real.dimH_univ] using dimH_mono (Set.subset_univ S)

/-- Any subset $S \subseteq \mathbb{R}$ with non-zero outer Lebesgue measure satisfies
$\dim_H(S) = 1$. -/
theorem dimH_eq_one_of_volume_ne_zero {S : Set ℝ} (hS : volume S ≠ 0) : dimH S = 1 := by
  refine le_antisymm (dimH_le_one S) ?_
  have hH : μH[(1 : ℝ≥0)] S ≠ 0 := by
    rw [NNReal.coe_one, hausdorffMeasure_real]
    exact hS
  simpa only [ENNReal.coe_one] using le_dimH_of_hausdorffMeasure_ne_zero hH

/-- Let $X$ be a Borel extended metric space and $S \subseteq X$. If $S$ is covered at each stage
$n \in \mathbb{N}$ by a countable family $(t_{n, i})_{i \in \iota_n}$ of sets of extended diameter
at most $r_n \to 0$ satisfying $\sum_i (\mathrm{diam}(t_{n, i}))^d \le M < \infty$ with $d \ge 0$,
then $\dim_H(S) \le d$. -/
theorem dimH_le_of_forall_ediam_le_tsum {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : ℕ → Type*} [∀ n, Countable (ι n)] {S : Set X} {d : ℝ}
    (hd : 0 ≤ d) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0)) (t : ∀ n, ι n → Set X)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (ht : ∀ n i, Metric.ediam (t n i) ≤ r n)
    (hcov : ∀ n, S ⊆ ⋃ i, t n i)
    (hsum : ∀ n, (∑' i, Metric.ediam (t n i) ^ d) ≤ M) :
    dimH S ≤ ENNReal.ofReal d := by
  let d₀ : ℝ≥0 := Real.toNNReal d
  have hd₀ : (d₀ : ℝ) = d := Real.coe_toNNReal d hd
  have hle : μH[d₀] S ≤ M := by
    calc
      μH[d₀] S ≤ Filter.liminf (fun n ↦ ∑' i, Metric.ediam (t n i) ^ (d₀ : ℝ)) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum d₀ S r hr t (Eventually.of_forall ht)
          (Eventually.of_forall hcov)
      _ ≤ Filter.liminf (fun _ : ℕ ↦ M) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) ?_
        · rw [hd₀]
          exact hsum n
        · isBoundedDefault
      _ = M := Filter.liminf_const M
  have hne : μH[d₀] S ≠ ⊤ := (hle.trans_lt hM.lt_top).ne
  exact dimH_le_of_hausdorffMeasure_ne_top hne

/-- **Mass Distribution Principle**: let $X$ be a Borel extended metric space and $S \subseteq X$.
If $\mu$ is a measure on $X$ with $\mu(S) \ne 0$ and there exist $C \in (0, \infty)$ and
$\varepsilon > 0$ such that $\mu(U) \le C (\mathrm{diam}\, U)^d$ ($d \ge 0$) for every
$U \subseteq X$ of extended diameter at most $\varepsilon$, then $d \le \dim_H(S)$. -/
theorem le_dimH_of_forall_ediam_le {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {d : ℝ} (hd : 0 ≤ d) (μ : Measure X) (hμS : μ S ≠ 0) {C : ℝ≥0} (hC : C ≠ 0)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hU : ∀ U : Set X, Metric.ediam U ≤ ε → μ U ≤ (C : ℝ≥0∞) * Metric.ediam U ^ d) :
    ENNReal.ofReal d ≤ dimH S := by
  let d₀ : ℝ≥0 := Real.toNNReal d
  have hd₀ : (d₀ : ℝ) = d := Real.coe_toNNReal d hd
  have hle : (C⁻¹ : ℝ≥0) • μ ≤ μH[d₀] := by
    refine Measure.le_hausdorffMeasure d₀ ((C⁻¹ : ℝ≥0) • μ) ε hε fun U hUε ↦ ?_
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hC, hd₀]
    calc
      (C : ℝ≥0∞)⁻¹ * μ U ≤ (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * Metric.ediam U ^ d) := by
        gcongr
        exact hU U hUε
      _ = Metric.ediam U ^ d :=
        ENNReal.inv_mul_cancel_left (ENNReal.coe_ne_zero.mpr hC) ENNReal.coe_ne_top
  have hne : μH[d₀] S ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (hle S))
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hC]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) hμS
  exact le_dimH_of_hausdorffMeasure_ne_zero hne

end HausdorffDimensionBounds

section UniformCylinderMeasure

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- For any $0 \le r < 1$ and $0 < x < 1$, there exists $n \in \mathbb{N}$ such that
$r^{n + 1} \le x < r^n$. -/
lemma exists_pow_le_and_lt_pow {r x : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hx₀ : 0 < x)
    (hx₁ : x < 1) :
    ∃ n : ℕ, r ^ (n + 1) ≤ x ∧ x < r ^ n := by
  have h_ev : ∀ᶠ k : ℕ in atTop, r ^ k < x :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).eventually (gt_mem_nhds hx₀)
  obtain ⟨K, hK⟩ := h_ev.exists
  have h_ind : ∀ k : ℕ, r ^ k ≤ x → ∃ n : ℕ, r ^ (n + 1) ≤ x ∧ x < r ^ n := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [pow_zero] at hk
      linarith
    | succ m ih =>
      intro hm
      rcases lt_or_ge x (r ^ m) with hlt | hge
      · exact ⟨m, hm, hlt⟩
      · exact ih hge
  exact h_ind K hK.le

/-- Let $\iota$ carry the discrete topology and let $Y$ be a pseudometric space. Any map
$f : (\mathbb{N} \to \iota) \to Y$ satisfying $\mathrm{dist}(f(\alpha), f(\beta)) \le L_0 r^n$
($L_0 \in \mathbb{R}$, $0 \le r < 1$) whenever $\alpha$ and $\beta$ agree on
$\{0, \dots, n - 1\}$ is continuous. -/
lemma continuous_of_dist_le_mul_pow {ι Y : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [PseudoMetricSpace Y] {L₀ r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {f : (ℕ → ι) → Y}
    (hlip : ∀ (α β : ℕ → ι) (n : ℕ), (∀ k < n, α k = β k) → dist (f α) (f β) ≤ L₀ * r ^ n) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h_tend : Tendsto (fun n : ℕ ↦ L₀ * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Tendsto.const_mul L₀ (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  obtain ⟨n, hn⟩ := (h_tend.eventually (gt_mem_nhds hε)).exists
  have h_nhds : (Set.pi (Finset.range n : Set ℕ) fun k ↦ ({α k} : Set ι)) ∈ 𝓝 α :=
    set_pi_mem_nhds (Finset.finite_toSet _) fun k _ ↦ mem_nhds_discrete.mpr rfl
  refine Filter.mem_of_superset h_nhds fun β hβ ↦ lt_of_le_of_lt ?_ hn
  rw [dist_comm]
  refine hlip α β n fun k hk ↦ ?_
  have hmem := hβ k (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- The countable product of uniform probability measures on the symbolic sequence space
$\mathbb{N} \to \mathrm{Fin}\,N$ for $N \ge 1$. -/
noncomputable def uniformCylinderMeasure (N : ℕ) [NeZero N] : Measure (ℕ → Fin N) :=
  Measure.infinitePi fun _ : ℕ ↦
    (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
        (ENNReal.natCast_ne_top N))).toMeasure

/-- Explicit unfolding equation for `Dynamics.uniformCylinderMeasure`. -/
lemma uniformCylinderMeasure_def (N : ℕ) [NeZero N] :
    uniformCylinderMeasure N =
      Measure.infinitePi fun _ : ℕ ↦
        (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
            (ENNReal.natCast_ne_top N))).toMeasure :=
  rfl

/-- The countable product measure `Dynamics.uniformCylinderMeasure` on
$\mathbb{N} \to \mathrm{Fin}\,N$ ($N \ge 1$) is a probability measure. -/
instance instIsProbabilityMeasureUniformCylinderMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformCylinderMeasure N) := by
  rw [uniformCylinderMeasure_def]
  infer_instance

/-- Under `Dynamics.uniformCylinderMeasure`, the cylinder fixing coordinates on a finite set
$s \subseteq \mathbb{N}$ has measure $N^{-|s|}$. -/
lemma uniformCylinderMeasure_pi_finset_singleton {N : ℕ} [NeZero N] (s : Finset ℕ)
    (α : ℕ → Fin N) :
    uniformCylinderMeasure N ((s : Set ℕ).pi fun k ↦ ({α k} : Set (Fin N))) =
      ((N : ℝ≥0∞)⁻¹) ^ s.card := by
  rw [uniformCylinderMeasure_def,
    Measure.infinitePi_pi _ (fun k _ ↦ MeasurableSet.singleton (α k))]
  simp

/-- Under `Dynamics.uniformCylinderMeasure`, a length-$n$ cylinder over `Finset.range n` in
$\mathbb{N} \to \mathrm{Fin}\,N$ has measure $N^{-n}$. -/
lemma uniformCylinderMeasure_pi_singleton {N : ℕ} [NeZero N] (n : ℕ) (α : ℕ → Fin N) :
    uniformCylinderMeasure N (Set.pi (Finset.range n) fun k ↦ ({α k} : Set (Fin N))) =
      ((N : ℝ≥0∞)⁻¹) ^ n := by
  simpa only [Finset.card_range] using
    uniformCylinderMeasure_pi_finset_singleton (Finset.range n) α

/-- Under `Dynamics.uniformCylinderMeasure`, a length-$n$ cylinder over `Set.Iio n` in
$\mathbb{N} \to \mathrm{Fin}\,N$ has measure $N^{-n}$. -/
@[simp]
lemma uniformCylinderMeasure_pi_Iio_singleton {N : ℕ} [NeZero N] (n : ℕ) (α : ℕ → Fin N) :
    uniformCylinderMeasure N ((Set.Iio n).pi fun k ↦ ({α k} : Set (Fin N))) =
      ((N : ℝ≥0∞)⁻¹) ^ n := by
  rw [← Finset.coe_range, uniformCylinderMeasure_pi_singleton]

/-- For $N \ge 2$, every singleton in $\mathbb{N} \to \mathrm{Fin}\,N$ has measure $0$ under
`Dynamics.uniformCylinderMeasure`. -/
lemma uniformCylinderMeasure_singleton {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℕ → Fin N) :
    uniformCylinderMeasure N {α} = 0 := by
  have hle : ∀ n : ℕ, uniformCylinderMeasure N {α} ≤ ((N : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
    rw [← uniformCylinderMeasure_pi_singleton n α]
    exact measure_mono (Set.singleton_subset_iff.mpr fun _ _ ↦ rfl)
  have hinv_lt : (N : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one, Nat.one_lt_cast]
    omega
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt) (Eventually.of_forall hle))

/-- Let $Y$ be a pseudometric space. If $f : (\mathbb{N} \to \iota) \to Y$ separates sequences
disagreeing at index $k$ by at least $\delta r^k$ ($\delta \ge 0$, $0 \le r \le 1$), then the
preimage of any set $V \subseteq Y$ of extended diameter $< \delta r^n$ containing $f(\alpha_0)$ is
contained in the cylinder of length $n + 1$ around $\alpha_0$. -/
lemma preimage_subset_pi_singleton_of_ediam_lt {ι Y : Type*} [PseudoMetricSpace Y] {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {f : (ℕ → ι) → Y}
    (hsep : ∀ (α β : ℕ → ι) (k : ℕ), α k ≠ β k → δ * r ^ k ≤ dist (f α) (f β))
    {V : Set Y} {α₀ : ℕ → ι} (hα₀ : α₀ ∈ f ⁻¹' V) {n : ℕ}
    (hdiam : Metric.ediam V < ENNReal.ofReal (δ * r ^ n)) :
    f ⁻¹' V ⊆ Set.pi (Finset.range (n + 1)) fun k ↦ ({α₀ k} : Set ι) := by
  intro β hβ k hk
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hle_pow : δ * r ^ n ≤ δ * r ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁ hk) hδ
  have hdist : δ * r ^ n ≤ dist (f α₀) (f β) := hle_pow.trans (hsep α₀ β k (Ne.symm hne))
  have hedist : ENNReal.ofReal (δ * r ^ n) ≤ Metric.ediam V := by
    calc
      ENNReal.ofReal (δ * r ^ n) ≤ ENNReal.ofReal (dist (f α₀) (f β)) :=
        ENNReal.ofReal_le_ofReal hdist
      _ = edist (f α₀) (f β) := (edist_dist (f α₀) (f β)).symm
      _ ≤ Metric.ediam V := Metric.edist_le_ediam_of_mem hα₀ hβ
  exact not_le_of_gt hdiam hedist

/-- Let $X$ be a Borel metric space, $N \ge 2$, $\delta > 0$, and $0 < r < 1$. If
$f : (\mathbb{N} \to \mathrm{Fin}\,N) \to X$ is continuous and satisfies
$\delta r^k \le \mathrm{dist}(f(\alpha), f(\beta))$ whenever $\alpha(k) \ne \beta(k)$, then the
pushforward of `Dynamics.uniformCylinderMeasure` under $f$ assigns measure $0$ to every set
$U \subseteq X$ with extended diameter $0$. -/
lemma map_uniformCylinderMeasure_apply_eq_zero_of_ediam_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {δ r : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r) (hr₁ : r < 1) {f : (ℕ → Fin N) → X} (hf : Continuous f)
    (hsep : ∀ (α β : ℕ → Fin N) (k : ℕ), α k ≠ β k → δ * r ^ k ≤ dist (f α) (f β))
    {U : Set X} (hdiam : Metric.ediam U = 0) :
    (uniformCylinderMeasure N).map f U = 0 := by
  let V := closure U
  have hV_meas : MeasurableSet V := isClosed_closure.measurableSet
  have hV_diam : Metric.ediam V = 0 := by rw [Metric.ediam_closure, hdiam]
  have hle_V : (uniformCylinderMeasure N).map f U ≤ (uniformCylinderMeasure N).map f V :=
    measure_mono subset_closure
  rw [Measure.map_apply hf.measurable hV_meas] at hle_V
  rcases Set.eq_empty_or_nonempty (f ⁻¹' V) with hemp | ⟨α₀, hα₀⟩
  · rw [hemp, measure_empty] at hle_V
    exact nonpos_iff_eq_zero.mp hle_V
  · have hle_n : ∀ n : ℕ, (uniformCylinderMeasure N).map f U ≤ ((N : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      intro n
      have hlt : Metric.ediam V < ENNReal.ofReal (δ * r ^ n) := by
        rw [hV_diam]
        exact ENNReal.ofReal_pos.mpr (mul_pos hδ (pow_pos hr₀ n))
      calc
        (uniformCylinderMeasure N).map f U ≤ uniformCylinderMeasure N (f ⁻¹' V) := hle_V
        _ ≤ uniformCylinderMeasure N
              (Set.pi (Finset.range (n + 1)) fun k ↦ ({α₀ k} : Set (Fin N))) :=
          measure_mono
            (preimage_subset_pi_singleton_of_ediam_lt hδ.le hr₀.le hr₁.le hsep hα₀ hlt)
        _ = ((N : ℝ≥0∞)⁻¹) ^ (n + 1) := uniformCylinderMeasure_pi_singleton (n + 1) α₀
    have hinv_lt : (N : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one, Nat.one_lt_cast]
      omega
    have htend : Tendsto (fun n : ℕ ↦ ((N : ℝ≥0∞)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt).comp (tendsto_add_atTop_nat 1)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle_n))

/-- Scaling inequality at exponent $d = -\frac{\log N}{\log r}$ for $N \ge 2$, $\delta > 0$, and
$0 < r < 1$: whenever $\delta r^{n + 1} \le u$, we have
$((N : \mathbb{R})^{-1})^n \le ((\delta r)^{-1})^d u^d$. -/
lemma inv_nat_pow_le_inv_mul_rpow_of_mul_pow_le {N : ℕ} (hN : 2 ≤ N) {δ r u : ℝ} (hδ : 0 < δ)
    (hr₀ : 0 < r) (hr₁ : r < 1) {n : ℕ} (hle : δ * r ^ (n + 1) ≤ u) :
    ((N : ℝ)⁻¹) ^ n ≤ ((δ * r)⁻¹) ^ (-Real.log N / Real.log r) *
      u ^ (-Real.log N / Real.log r) := by
  let d := -Real.log N / Real.log r
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog_neg : Real.log r < 0 := Real.log_neg hr₀ hr₁
  have hd_pos : 0 < d := div_pos_of_neg_of_neg
    (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hN))) hlog_neg
  have hrd : r ^ d = (N : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hr₀, mul_div_cancel₀ _ hlog_neg.ne, ← Real.log_inv,
      Real.exp_log (inv_pos.mpr hN_pos)]
  have hpow_d : (r ^ n) ^ d = ((N : ℝ)⁻¹) ^ n := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr₀.le, mul_comm, Real.rpow_mul hr₀.le,
      Real.rpow_natCast, hrd]
  have hδr_pos : 0 < δ * r := mul_pos hδ hr₀
  have h1 : (δ * r) ^ d * ((N : ℝ)⁻¹) ^ n ≤ u ^ d := by
    rw [← hpow_d, ← Real.mul_rpow hδr_pos.le (pow_nonneg hr₀.le n), mul_assoc, ← pow_succ']
    exact Real.rpow_le_rpow (mul_pos hδ (pow_pos hr₀ (n + 1))).le hle hd_pos.le
  calc
    ((N : ℝ)⁻¹) ^ n = ((δ * r)⁻¹) ^ d * ((δ * r) ^ d * ((N : ℝ)⁻¹) ^ n) := by
      rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hδr_pos.le) hδr_pos.le,
        inv_mul_cancel₀ hδr_pos.ne', Real.one_rpow, one_mul]
    _ ≤ ((δ * r)⁻¹) ^ d * u ^ d :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (inv_nonneg.mpr hδr_pos.le) d)

/-- Let $X$ be a Borel metric space, $N \ge 2$, $\delta > 0$, and $0 < r < 1$. If
$f : (\mathbb{N} \to \mathrm{Fin}\,N) \to X$ is continuous and satisfies
$\delta r^k \le \mathrm{dist}(f(\alpha), f(\beta))$ whenever $\alpha(k) \ne \beta(k)$, then for
every $U \subseteq X$ of extended diameter at most $\delta r$, the pushforward $\mu = f_* \nu_N$
of `Dynamics.uniformCylinderMeasure` satisfies
$\mu(U) \le ((\delta r)^{-1})^d (\mathrm{diam}\,U)^d$ with $d = -\frac{\log N}{\log r}$. -/
lemma map_uniformCylinderMeasure_apply_le_of_ediam_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {δ r : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r) (hr₁ : r < 1) {f : (ℕ → Fin N) → X} (hf : Continuous f)
    (hsep : ∀ (α β : ℕ → Fin N) (k : ℕ), α k ≠ β k → δ * r ^ k ≤ dist (f α) (f β))
    {U : Set X} (hdiam : Metric.ediam U ≤ ENNReal.ofReal (δ * r)) :
    (uniformCylinderMeasure N).map f U ≤
      ENNReal.ofReal (((δ * r)⁻¹) ^ (-Real.log N / Real.log r)) *
        Metric.ediam U ^ (-Real.log N / Real.log r) := by
  let d := -Real.log N / Real.log r
  rcases eq_zero_or_pos (Metric.ediam U) with h0 | hpos
  · rw [map_uniformCylinderMeasure_apply_eq_zero_of_ediam_eq_zero hN hδ hr₀ hr₁ hf hsep h0]
    exact zero_le
  · let V := closure U
    have hle_V : (uniformCylinderMeasure N).map f U ≤ uniformCylinderMeasure N (f ⁻¹' V) := by
      rw [← Measure.map_apply hf.measurable isClosed_closure.measurableSet]
      exact measure_mono subset_closure
    rcases Set.eq_empty_or_nonempty (f ⁻¹' V) with hemp | ⟨α₀, hα₀⟩
    · rw [hemp, measure_empty] at hle_V
      exact hle_V.trans zero_le
    · have hne_top : Metric.ediam U ≠ ⊤ := (hdiam.trans_lt ENNReal.ofReal_lt_top).ne
      let u := (Metric.ediam U).toReal
      have hu_pos : 0 < u := ENNReal.toReal_pos hpos.ne' hne_top
      have hu_le : u ≤ δ * r := ENNReal.toReal_le_of_le_ofReal (mul_pos hδ hr₀).le hdiam
      obtain ⟨n, hn_le, hn_lt⟩ := exists_pow_le_and_lt_pow hr₀.le hr₁ (div_pos hu_pos hδ)
        ((div_lt_iff₀ hδ).mpr (by nlinarith))
      have hlt_V : Metric.ediam V < ENNReal.ofReal (δ * r ^ n) := by
        rw [Metric.ediam_closure, ← ENNReal.ofReal_toReal hne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (pow_pos hr₀ n))).mpr
          ((div_lt_iff₀' hδ).mp hn_lt)
      have hle_cyl : uniformCylinderMeasure N (f ⁻¹' V) ≤ ((N : ℝ≥0∞)⁻¹) ^ n := by
        calc
          uniformCylinderMeasure N (f ⁻¹' V) ≤ uniformCylinderMeasure N
              (Set.pi (Finset.range (n + 1)) fun k ↦ ({α₀ k} : Set (Fin N))) :=
            measure_mono
              (preimage_subset_pi_singleton_of_ediam_lt hδ.le hr₀.le hr₁.le hsep hα₀ hlt_V)
          _ = ((N : ℝ≥0∞)⁻¹) ^ (n + 1) := uniformCylinderMeasure_pi_singleton (n + 1) α₀
          _ ≤ ((N : ℝ≥0∞)⁻¹) ^ n := pow_le_pow_right_of_le_one
              (ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.le_succ n)
      have hreal := inv_nat_pow_le_inv_mul_rpow_of_mul_pow_le hN hδ hr₀ hr₁
        ((le_div_iff₀' hδ).mp hn_le)
      have hcast : ((N : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (((N : ℝ)⁻¹) ^ n) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_natCast]
      calc
        (uniformCylinderMeasure N).map f U ≤ ((N : ℝ≥0∞)⁻¹) ^ n := hle_V.trans hle_cyl
        _ ≤ ENNReal.ofReal (((δ * r)⁻¹) ^ d * u ^ d) := hcast ▸ ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (((δ * r)⁻¹) ^ d) * Metric.ediam U ^ d := by
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hu_pos,
            ENNReal.ofReal_toReal hne_top]

/-- **Homogeneous Cantor tree Hausdorff dimension lower bound**: let $X$ be a Borel metric space
and $S \subseteq X$. If $f : (\mathbb{N} \to \mathrm{Fin}\,N) \to X$ ($N \ge 2$) maps into $S$ and
satisfies $\mathrm{dist}(f(\alpha), f(\beta)) \le L_0 r^n$ ($L_0 \in \mathbb{R}$) whenever
$\alpha, \beta$ agree on $\{0, \dots, n - 1\}$ and
$\mathrm{dist}(f(\alpha), f(\beta)) \ge \delta r^n$ whenever $\alpha(n) \ne \beta(n)$
($\delta > 0$, $0 < r < 1$), then $-\frac{\log N}{\log r} \le \dim_H(S)$. -/
theorem le_dimH_of_dist_le_and_dist_ge_mul_pow {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} (hN : 2 ≤ N) {δ L₀ r : ℝ} (hδ : 0 < δ)
    (hr₀ : 0 < r) (hr₁ : r < 1) {S : Set X} {f : (ℕ → Fin N) → X} (hrange : Set.range f ⊆ S)
    (hlip : ∀ (α β : ℕ → Fin N) (n : ℕ), (∀ k < n, α k = β k) → dist (f α) (f β) ≤ L₀ * r ^ n)
    (hsep : ∀ (α β : ℕ → Fin N) (n : ℕ), α n ≠ β n → δ * r ^ n ≤ dist (f α) (f β)) :
    ENNReal.ofReal (-Real.log N / Real.log r) ≤ dimH S := by
  have : NeZero N := ⟨by omega⟩
  have hf : Continuous f := continuous_of_dist_le_mul_pow hr₀.le hr₁ hlip
  let d := -Real.log N / Real.log r
  have hd_pos : 0 < d := div_pos_of_neg_of_neg
    (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hN))) (Real.log_neg hr₀ hr₁)
  let μ := (uniformCylinderMeasure N).map f
  have hμS : μ S ≠ 0 := by
    have hcomp : MeasurableSet (Set.range f) := (isCompact_range hf).isClosed.measurableSet
    have h1 : μ (Set.range f) = 1 := by
      rw [Measure.map_apply hf.measurable hcomp, Set.preimage_range, measure_univ]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (h1 ▸ measure_mono hrange))
  let C : ℝ≥0 := Real.toNNReal (((δ * r)⁻¹) ^ d)
  have hC_pos : 0 < (((δ * r)⁻¹) ^ d) := Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hδ hr₀)) d
  have hC_ne : C ≠ 0 := (Real.toNNReal_pos.mpr hC_pos).ne'
  refine le_dimH_of_forall_ediam_le hd_pos.le μ hμS hC_ne
    (ENNReal.ofReal_pos.mpr (mul_pos hδ hr₀)) fun U hU ↦ ?_
  exact map_uniformCylinderMeasure_apply_le_of_ediam_le hN hδ hr₀ hr₁ hf hsep hU

end UniformCylinderMeasure

section NestedIntervalCantor

open scoped ENNReal

/-- For any nested sequence of closed intervals $[A_n, B_n] \subseteq \mathbb{R}$ satisfying
$A_n \le B_n$, $A_n \le A_{n+1}$, and $B_{n+1} \le B_n$, the supremum $\sup_n A_n$ belongs to
$[A_m, B_m]$ for every $m \in \mathbb{N}$. -/
lemma iSup_mem_Icc_of_nested {A B : ℕ → ℝ} (hle : ∀ n, A n ≤ B n)
    (hA : ∀ n, A n ≤ A (n + 1)) (hB : ∀ n, B (n + 1) ≤ B n) (m : ℕ) :
    (⨆ n, A n) ∈ Set.Icc (A m) (B m) := by
  have hmono : Monotone A := monotone_nat_of_le_succ hA
  have hanti : Antitone B := antitone_nat_of_succ_le hB
  have hAB : ∀ n k, A n ≤ B k := fun n k ↦ by
    rcases le_total n k with h | h
    · exact (hmono h).trans (hle k)
    · exact (hle n).trans (hanti h)
  exact ⟨le_ciSup ⟨B 0, Set.forall_mem_range.mpr fun n ↦ hAB n 0⟩ m, ciSup_le fun n ↦ hAB n m⟩

/-- If two sequences $\alpha, \beta : \mathbb{N} \to \iota$ differ at index $n$, there exists a
least index $m \le n$ at which they differ. -/
lemma exists_first_ne_of_ne {ι : Type*} {n : ℕ} {α β : ℕ → ι} (hne : α n ≠ β n) :
    ∃ m ≤ n, (∀ k < m, α k = β k) ∧ α m ≠ β m := by
  induction n generalizing α β with
  | zero =>
    exact ⟨0, le_rfl, fun k hk ↦ by omega, hne⟩
  | succ n ih =>
    rcases eq_or_ne (α 0) (β 0) with h0 | h0
    · obtain ⟨m, hmn, hm_eq, hm_ne⟩ := ih (α := fun k ↦ α (k + 1)) (β := fun k ↦ β (k + 1)) hne
      refine ⟨m + 1, Nat.succ_le_succ hmn, fun k hk ↦ ?_, hm_ne⟩
      rcases k with _ | k
      · exact h0
      · exact hm_eq k (Nat.lt_of_succ_lt_succ hk)
    · exact ⟨0, Nat.zero_le _, fun k hk ↦ by omega, h0⟩

/-- **Nested closed-interval Cantor tree Hausdorff dimension lower bound**: given a nested family
of closed intervals $[a_n(\alpha), b_n(\alpha)] \subseteq \mathbb{R}$ ($n \in \mathbb{N}$,
$\alpha : \mathbb{N} \to \mathrm{Fin}\,N$, $N \ge 2$) depending only on
$(\alpha(0), \dots, \alpha(n - 1))$, of length at most $L_0 r^n$ ($L_0 \in \mathbb{R}$,
$0 < r < 1$), whose level-$(n+1)$ siblings are separated by at least $\delta r^n$ ($\delta > 0$)
and whose intersection points lie in $S \subseteq \mathbb{R}$, we have
$-\frac{\log N}{\log r} \le \dim_H(S)$. -/
theorem le_dimH_of_nested_Icc {N : ℕ} (hN : 2 ≤ N) {δ L₀ r : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r)
    (hr₁ : r < 1) {S : Set ℝ} {a b : ℕ → (ℕ → Fin N) → ℝ}
    (hle : ∀ n α, a n α ≤ b n α)
    (hnest_a : ∀ n α, a n α ≤ a (n + 1) α)
    (hnest_b : ∀ n α, b (n + 1) α ≤ b n α)
    (heq_a : ∀ n α β, (∀ k < n, α k = β k) → a n α = a n β)
    (heq_b : ∀ n α β, (∀ k < n, α k = β k) → b n α = b n β)
    (hdiam : ∀ n α, b n α - a n α ≤ L₀ * r ^ n)
    (hsep : ∀ n α β, (∀ k < n, α k = β k) → α n ≠ β n →
      ∀ x ∈ Set.Icc (a (n + 1) α) (b (n + 1) α),
      ∀ y ∈ Set.Icc (a (n + 1) β) (b (n + 1) β), δ * r ^ n ≤ |x - y|)
    (hmem : ∀ α x, (∀ n, x ∈ Set.Icc (a n α) (b n α)) → x ∈ S) :
    ENNReal.ofReal (-Real.log N / Real.log r) ≤ dimH S := by
  let f : (ℕ → Fin N) → ℝ := fun α ↦ ⨆ n, a n α
  have hf_mem : ∀ α m, f α ∈ Set.Icc (a m α) (b m α) :=
    fun α m ↦ iSup_mem_Icc_of_nested (hle · α) (hnest_a · α) (hnest_b · α) m
  have hrange : Set.range f ⊆ S := by
    rintro x ⟨α, rfl⟩
    exact hmem α (f α) (hf_mem α)
  refine le_dimH_of_dist_le_and_dist_ge_mul_pow (L₀ := L₀) hN hδ hr₀ hr₁ hrange ?_ ?_
  · intro α β n h_agree
    have hα := hf_mem α n
    have hβ := hf_mem β n
    rw [← heq_a n α β h_agree, ← heq_b n α β h_agree] at hβ
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hα.1, hβ.2, hdiam n α], by linarith [hα.2, hβ.1, hdiam n α]⟩
  · intro α β n hne
    obtain ⟨m, hmn, hm_eq, hm_ne⟩ := exists_first_ne_of_ne hne
    have hpow : δ * r ^ n ≤ δ * r ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀.le hr₁.le hmn) hδ.le
    rw [Real.dist_eq]
    exact hpow.trans (hsep m α β hm_eq hm_ne (f α) (hf_mem α (m + 1)) (f β) (hf_mem β (m + 1)))

end NestedIntervalCantor

section AffineIteratedFunctionSystem

open scoped ENNReal

/-- Evaluation of $n$ steps of an indexed family of self-maps $T : \iota \to X \to X$ along a
symbolic sequence $\alpha : \mathbb{N} \to \iota$ starting at $u \in X$. -/
def ifsEval {ι X : Type*} (T : ι → X → X) : ℕ → (ℕ → ι) → X → X
  | 0, _, u => u
  | n + 1, α, u => T (α 0) (ifsEval T n (fun k ↦ α (k + 1)) u)

/-- Zero-step evaluation of `Dynamics.ifsEval` is the identity on the starting point. -/
@[simp, grind =]
lemma ifsEval_zero {ι X : Type*} (T : ι → X → X) (α : ℕ → ι) (u : X) :
    ifsEval T 0 α u = u :=
  rfl

/-- Left-shift recursive step identity for `Dynamics.ifsEval`. -/
@[simp, grind =]
lemma ifsEval_succ_left {ι X : Type*} (T : ι → X → X) (n : ℕ) (α : ℕ → ι) (u : X) :
    ifsEval T (n + 1) α u = T (α 0) (ifsEval T n (fun k ↦ α (k + 1)) u) :=
  rfl

/-- One-step evaluation of `Dynamics.ifsEval` applies $T_{\alpha(0)}$. -/
lemma ifsEval_one {ι X : Type*} (T : ι → X → X) (α : ℕ → ι) (u : X) :
    ifsEval T 1 α u = T (α 0) u :=
  rfl

/-- Evaluating a constant family `fun _ ↦ f` for $n$ steps equals the $n$-th iterate $f^{[n]}$. -/
@[simp]
lemma ifsEval_const_map {ι X : Type*} (f : X → X) (n : ℕ) (α : ℕ → ι) (u : X) :
    ifsEval (fun _ : ι ↦ f) n α u = f^[n] u := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih => rw [ifsEval_succ_left, ih, Function.iterate_succ_apply']

/-- Evaluating the constant identity family for $n$ steps returns the starting point $u$. -/
lemma ifsEval_id {ι X : Type*} (n : ℕ) (α : ℕ → ι) (u : X) :
    ifsEval (fun _ : ι ↦ (id : X → X)) n α u = u := by
  simp

/-- Evaluating `Dynamics.ifsEval` along a constant sequence `fun _ ↦ i` equals $(T_i)^{[n]}$. -/
@[simp]
lemma ifsEval_const_seq {ι X : Type*} (T : ι → X → X) (n : ℕ) (i : ι) (u : X) :
    ifsEval T n (fun _ ↦ i) u = (T i)^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ifsEval_succ_left, ih, Function.iterate_succ_apply']

/-- Right-append step identity for `Dynamics.ifsEval`:
$E_T(n + 1, \alpha, u) = E_T(n, \alpha, T_{\alpha_n}(u))$. -/
lemma ifsEval_succ {ι X : Type*} (T : ι → X → X) (n : ℕ) (α : ℕ → ι) (u : X) :
    ifsEval T (n + 1) α u = ifsEval T n α (T (α n) u) := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih => exact congr_arg (T (α 0)) (ih (fun k ↦ α (k + 1)))

/-- The evaluation `Dynamics.ifsEval` at step $n$ depends only on the first $n$ entries of
$\alpha$: if $\alpha(k) = \beta(k)$ for all $k < n$, then
$E_T(n, \alpha, u) = E_T(n, \beta, u)$. -/
lemma ifsEval_congr {ι X : Type*} (T : ι → X → X) {n : ℕ} {α β : ℕ → ι}
    (h : ∀ k < n, α k = β k) (u : X) :
    ifsEval T n α u = ifsEval T n β u := by
  induction n generalizing α β with
  | zero => rfl
  | succ n ih =>
    simp only [ifsEval_succ_left, h 0 (Nat.zero_lt_succ n),
      ih fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

/-- Over a ring $R$, if every map $T_i : R \to R$ scales differences on the left by $r \in R$,
then `Dynamics.ifsEval` at step $n$ scales differences by $r^n$:
$E_T(n, \alpha, u) - E_T(n, \alpha, v) = r^n(u - v)$. -/
lemma ifsEval_sub {ι R : Type*} [Ring R] {T : ι → R → R} {r : R}
    (hslope : ∀ i u v, T i u - T i v = r * (u - v)) (n : ℕ) (α : ℕ → ι) (u v : R) :
    ifsEval T n α u - ifsEval T n α v = r ^ n * (u - v) := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [ifsEval_succ_left, ifsEval_succ_left, hslope, ih (fun k ↦ α (k + 1)), ← mul_assoc,
      ← pow_succ']

/-- If every map $T_i : \mathbb{R} \to \mathbb{R}$ scales differences by $r \ge 0$, then
`Dynamics.ifsEval` at step $n$ is monotone in the initial point. -/
lemma ifsEval_mono {ι : Type*} {T : ι → ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hslope : ∀ i u v, T i u - T i v = r * (u - v)) (n : ℕ) (α : ℕ → ι) {u v : ℝ} (huv : u ≤ v) :
    ifsEval T n α u ≤ ifsEval T n α v := by
  have h := ifsEval_sub hslope n α v u
  have hnonneg : 0 ≤ r ^ n * (v - u) := mul_nonneg (pow_nonneg hr n) (sub_nonneg.mpr huv)
  linarith

/-- If every map $T_i : \mathbb{R} \to \mathbb{R}$ scales differences by $r > 0$, then
$E_T(n, \alpha, u) \le E_T(n, \alpha, v)$ if and only if $u \le v$. -/
lemma ifsEval_le_iff {ι : Type*} {T : ι → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hslope : ∀ i u v, T i u - T i v = r * (u - v)) (n : ℕ) (α : ℕ → ι) {u v : ℝ} :
    ifsEval T n α u ≤ ifsEval T n α v ↔ u ≤ v := by
  have h := ifsEval_sub hslope n α v u
  have hrn : 0 < r ^ n := pow_pos hr n
  refine ⟨fun hle ↦ ?_, ifsEval_mono hr.le hslope n α⟩
  have hprod : 0 ≤ r ^ n * (v - u) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hrn)

/-- Left-inverse rescaling identity for `Dynamics.ifsEval` when every map $T_i$ has
non-zero slope $r \ne 0$: $E_T(n, \alpha, r^{-n}(x - E_T(n, \alpha, 0))) = x$. -/
lemma ifsEval_inv_pow_mul_sub {ι : Type*} {T : ι → ℝ → ℝ} {r : ℝ}
    (hslope : ∀ i u v, T i u - T i v = r * (u - v)) (hr : r ≠ 0) (n : ℕ) (α : ℕ → ι) (x : ℝ) :
    ifsEval T n α ((r ^ n)⁻¹ * (x - ifsEval T n α 0)) = x := by
  have h := ifsEval_sub hslope n α ((r ^ n)⁻¹ * (x - ifsEval T n α 0)) 0
  rw [sub_zero, mul_inv_cancel_left₀ (pow_ne_zero n hr)] at h
  linarith

/-- For any finite collection of pairwise separated closed intervals $[a_i, b_i] \subseteq
\mathbb{R}$ ($i \in \mathrm{Fin}\,N$, $N \ge 2$) satisfying $b_i < a_j$ or $b_j < a_i$ for
$i \ne j$, there exists $\delta > 0$ such that $|u - v| \ge \delta$ whenever $i \ne j$,
$u \in [a_i, b_i]$, and $v \in [a_j, b_j]$. -/
lemma exists_pos_sep_of_lt_or_lt {N : ℕ} (hN : 2 ≤ N) {a b : Fin N → ℝ}
    (hsep : ∀ i j : Fin N, i ≠ j → b i < a j ∨ b j < a i) :
    ∃ δ > 0, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Set.Icc (a i) (b i), ∀ v ∈ Set.Icc (a j) (b j), δ ≤ |u - v| := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hS_ne : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp
  let g (p : Fin N × Fin N) : ℝ := max (a p.1 - b p.2) (a p.2 - b p.1)
  have hg_pos : ∀ p ∈ S, 0 < g p := by
    intro p hp
    rcases hsep p.1 p.2 (Finset.mem_filter.mp hp).2 with h1 | h2
    · exact lt_max_of_lt_right (sub_pos.mpr h1)
    · exact lt_max_of_lt_left (sub_pos.mpr h2)
  refine ⟨S.inf' hS_ne g, (Finset.lt_inf'_iff hS_ne).mpr hg_pos, fun i j hij u hu v hv ↦ ?_⟩
  have hle : S.inf' hS_ne g ≤ g (i, j) :=
    Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  dsimp only [g] at hle
  rcases hsep i j hij with h1 | h2
  · have hmax : max (a i - b j) (a j - b i) = a j - b i :=
      max_eq_right (by linarith [hu.1, hu.2, hv.1, hv.2])
    have huv : u - v ≤ 0 := by linarith [hu.2, hv.1]
    rw [abs_of_nonpos huv]
    linarith [hu.2, hv.1]
  · have hmax : max (a i - b j) (a j - b i) = a i - b j :=
      max_eq_left (by linarith [hu.1, hu.2, hv.1, hv.2])
    have huv : 0 ≤ u - v := by linarith [hu.1, hv.2]
    rw [abs_of_nonneg huv]
    linarith [hu.1, hv.2]

/-- **Homogeneous 1D affine IFS Hausdorff dimension lower bound**: if
$T_i : \mathbb{R} \to \mathbb{R}$ ($i \in \mathrm{Fin}\,N$, $N \ge 2$) satisfy
$T_i(u) - T_i(v) = r(u - v)$ with $r \in (0, 1)$, $0 \le T_i(0)$, $T_i(1) \le 1$, and
$T_i(1) < T_j(0)$ or $T_j(1) < T_i(0)$ for $i \ne j$, and $S \subseteq \mathbb{R}$ contains every
intersection point of $\bigcap_{n \ge 0} [E_T(n, \alpha, 0), E_T(n, \alpha, 1)]$ for every
$\alpha : \mathbb{N} \to \mathrm{Fin}\,N$, then $-\frac{\log N}{\log r} \le \dim_H(S)$. -/
theorem le_dimH_of_affine_ifs {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {T : Fin N → ℝ → ℝ} (hslope : ∀ i u v, T i u - T i v = r * (u - v))
    (h0 : ∀ i, 0 ≤ T i 0) (h1 : ∀ i, T i 1 ≤ 1)
    (hsep : ∀ i j : Fin N, i ≠ j → T i 1 < T j 0 ∨ T j 1 < T i 0)
    {S : Set ℝ}
    (hmem : ∀ α x, (∀ n, x ∈ Set.Icc (ifsEval T n α 0) (ifsEval T n α 1)) → x ∈ S) :
    ENNReal.ofReal (-Real.log N / Real.log r) ≤ dimH S := by
  obtain ⟨δ, hδ, hδ_sep⟩ := exists_pos_sep_of_lt_or_lt hN hsep
  refine le_dimH_of_nested_Icc (L₀ := 1) hN hδ hr₀ hr₁
    (a := fun n α ↦ ifsEval T n α 0) (b := fun n α ↦ ifsEval T n α 1)
    (fun n α ↦ ifsEval_mono hr₀.le hslope n α zero_le_one)
    (fun n α ↦ by rw [ifsEval_succ]; exact ifsEval_mono hr₀.le hslope n α (h0 (α n)))
    (fun n α ↦ by rw [ifsEval_succ]; exact ifsEval_mono hr₀.le hslope n α (h1 (α n)))
    (fun n α β h ↦ ifsEval_congr T h 0)
    (fun n α β h ↦ ifsEval_congr T h 1)
    (fun n α ↦ by rw [ifsEval_sub hslope n α 1 0]; linarith)
    (fun n α β h_eq hne x hx y hy ↦ ?_) hmem
  rw [ifsEval_succ, ifsEval_succ] at hx hy
  rw [← ifsEval_congr T h_eq (T (β n) 0), ← ifsEval_congr T h_eq (T (β n) 1)] at hy
  let u := (r ^ n)⁻¹ * (x - ifsEval T n α 0)
  let v := (r ^ n)⁻¹ * (y - ifsEval T n α 0)
  have hrn : 0 < r ^ n := pow_pos hr₀ n
  have hx_eq : x = ifsEval T n α u := (ifsEval_inv_pow_mul_sub hslope hr₀.ne' n α x).symm
  have hy_eq : y = ifsEval T n α v := (ifsEval_inv_pow_mul_sub hslope hr₀.ne' n α y).symm
  have hu_mem : u ∈ Set.Icc (T (α n) 0) (T (α n) 1) := by
    rwa [hx_eq, Set.mem_Icc, ifsEval_le_iff hr₀ hslope, ifsEval_le_iff hr₀ hslope] at hx
  have hv_mem : v ∈ Set.Icc (T (β n) 0) (T (β n) 1) := by
    rwa [hy_eq, Set.mem_Icc, ifsEval_le_iff hr₀ hslope, ifsEval_le_iff hr₀ hslope] at hy
  have hxy : x - y = r ^ n * (u - v) := by
    rw [hx_eq, hy_eq, ifsEval_sub hslope n α u v]
  rw [hxy, abs_mul, abs_of_pos hrn, mul_comm (r ^ n)]
  exact mul_le_mul_of_nonneg_right (hδ_sep (α n) (β n) hne u hu_mem v hv_mem) hrn.le

/-- Taking the preimage of any set $S \subseteq \mathbb{R}$ under a non-degenerate affine map
$t \mapsto c_0 + s_0 t$ ($s_0 \ne 0$) does not increase Hausdorff dimension. -/
lemma dimH_preimage_add_mul_le (c₀ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (S : Set ℝ) :
    dimH ((fun t ↦ c₀ + s₀ * t) ⁻¹' S) ≤ dimH S := by
  let g : ℝ → ℝ := fun y ↦ s₀⁻¹ * (y - c₀)
  have hg_lip : LipschitzWith (Real.toNNReal |s₀⁻¹|) g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
    have heq : g y₁ - g y₂ = s₀⁻¹ * (y₁ - y₂) := by dsimp only [g]; ring
    rw [heq, abs_mul]
  have hsub : (fun t ↦ c₀ + s₀ * t) ⁻¹' S ⊆ g '' S := by
    intro t ht
    refine ⟨c₀ + s₀ * t, ht, ?_⟩
    dsimp only [g]
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hs₀]
  exact (dimH_mono hsub).trans (hg_lip.dimH_image_le S)

/-- **Affine-embedded homogeneous 1D IFS Hausdorff dimension lower bound**: let $N \ge 2$,
$0 < r < 1$, and $T_i : \mathbb{R} \to \mathbb{R}$ ($i \in \mathrm{Fin}\,N$) satisfy
$T_i(u) - T_i(v) = r(u - v)$ for all $u, v \in \mathbb{R}$, $0 \le T_i(0)$, $T_i(1) \le 1$, and
$T_i(1) < T_j(0)$ or $T_j(1) < T_i(0)$ whenever $i \ne j$. Given $c_0, s_0 \in \mathbb{R}$ with
$s_0 \ne 0$ and $S \subseteq \mathbb{R}$, if $c_0 + s_0 x \in S$ for every
$\alpha : \mathbb{N} \to \mathrm{Fin}\,N$ and every
$x \in \bigcap_{n \ge 0} [E_T(n, \alpha, 0), E_T(n, \alpha, 1)]$, then
$-\frac{\log N}{\log r} \le \dim_H(S)$. -/
theorem le_dimH_of_affine_ifs_add_mul {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {T : Fin N → ℝ → ℝ} (hslope : ∀ i u v, T i u - T i v = r * (u - v))
    (h0 : ∀ i, 0 ≤ T i 0) (h1 : ∀ i, T i 1 ≤ 1)
    (hsep : ∀ i j : Fin N, i ≠ j → T i 1 < T j 0 ∨ T j 1 < T i 0)
    (c₀ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) {S : Set ℝ}
    (hmem : ∀ α x, (∀ n, x ∈ Set.Icc (ifsEval T n α 0) (ifsEval T n α 1)) → c₀ + s₀ * x ∈ S) :
    ENNReal.ofReal (-Real.log N / Real.log r) ≤ dimH S :=
  (le_dimH_of_affine_ifs hN hr₀ hr₁ hslope h0 h1 hsep hmem).trans
    (dimH_preimage_add_mul_le c₀ hs₀ S)

/-- The classical middle-third Cantor affine iterated function system on $\mathbb{R}$, given by
$T_0(u) = u / 3$ and $T_1(u) = u / 3 + 2 / 3$ for $i \in \mathrm{Fin}\,2$. -/
noncomputable def middleThirdIFS : Fin 2 → ℝ → ℝ :=
  fun i u ↦ if i.val = 0 then u / 3 else u / 3 + 2 / 3

/-- Explicit unfolding equation for `Dynamics.middleThirdIFS`. -/
lemma middleThirdIFS_def :
    middleThirdIFS = fun (i : Fin 2) (u : ℝ) ↦ if i.val = 0 then u / 3 else u / 3 + 2 / 3 :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.middleThirdIFS`. -/
@[simp, grind =]
lemma middleThirdIFS_apply (i : Fin 2) (u : ℝ) :
    middleThirdIFS i u = if i.val = 0 then u / 3 else u / 3 + 2 / 3 :=
  rfl

/-- **Middle-third Cantor set Hausdorff dimension lower bound**: any set $S \subseteq \mathbb{R}$
containing every ternary Cantor intersection point
$x \in \bigcap_{n \ge 0} [E_T(n, \alpha, 0), E_T(n, \alpha, 1)]$ for the middle-third affine
contractions `Dynamics.middleThirdIFS` ($T_0(u) = u / 3$, $T_1(u) = u / 3 + 2 / 3$) satisfies
$\frac{\log 2}{\log 3} \le \dim_H(S)$. -/
theorem le_dimH_of_middleThirdIFS {S : Set ℝ}
    (hmem : ∀ α x,
      (∀ n, x ∈ Set.Icc (ifsEval middleThirdIFS n α 0) (ifsEval middleThirdIFS n α 1)) →
      x ∈ S) :
    ENNReal.ofReal (Real.log 2 / Real.log 3) ≤ dimH S := by
  have hlog : -Real.log (2 : ℕ) / Real.log ((1 : ℝ) / 3) = Real.log 2 / Real.log 3 := by
    rw [Nat.cast_ofNat, one_div, Real.log_inv, neg_div_neg_eq]
  rw [← hlog]
  refine le_dimH_of_affine_ifs le_rfl (by norm_num) (by norm_num)
    (fun i u v ↦ by simp only [middleThirdIFS_apply]; split_ifs <;> ring)
    (fun i ↦ by simp only [middleThirdIFS_apply]; split_ifs <;> norm_num)
    (fun i ↦ by simp only [middleThirdIFS_apply]; split_ifs <;> norm_num)
    (fun i j hij ↦ ?_) hmem
  rcases Nat.eq_zero_or_pos i.val with hi | hi <;> rcases Nat.eq_zero_or_pos j.val with hj | hj
  · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  · left
    simp only [middleThirdIFS_apply, hi, hj.ne', ↓reduceIte]
    norm_num
  · right
    simp only [middleThirdIFS_apply, hi.ne', hj, ↓reduceIte]
    norm_num
  · exact absurd (Fin.ext (by omega)) hij

end AffineIteratedFunctionSystem

end Dynamics
