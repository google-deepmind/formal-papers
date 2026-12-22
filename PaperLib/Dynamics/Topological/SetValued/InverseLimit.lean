module

public import PaperLib.Dynamics.Topological.SetValued.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Topology.Order.Bornology

/-!
# Generalized Inverse Limits, Discounted Metric, and Shift Periodic Points

This module develops Mahavier's generalized inverse limits $\varprojlim F$ for set-valued maps
$F : X \to \mathcal{P}(X)$, the shift map $\sigma : \varprojlim F \to \varprojlim F$, the
discounted metric $\rho(x, y) = \sum_{i=0}^\infty d(x_i, y_i) / 2^i$, compactness and
nonemptiness criteria, and the relationship between periodic points of $\sigma$ and $F$:

1. **Generalized inverse limit (`SetValuedMap.InverseLimit`)**: the subtype
   $\{x \in X^{\mathbb{N}} \mid \forall i,\, x_i \in F(x_{i+1})\}$ equipped with the subspace
   product topology, coordinate projections `SetValuedMap.InverseLimit.proj`, and cylinder open
   sets.
2. **Shift dynamics (`SetValuedMap.shift`)**: continuity of $\sigma(x)_i = x_{i+1}$, closedness
   and compactness of $\varprojlim F$ when $\Gamma(F)$ is closed or $F$ is upper hemicontinuous
   with closed values, and nonemptiness via lifting any initial point $a \in X$ when $F(X) = X$.
3. **Discounted metric (`SetValuedMap.discountedDist`)**: convergence, metric axioms, compatibility
   with the product/subspace topology for bounded metric spaces (hence all compact metric spaces),
   coordinate bound $d(x_i, y_i) \le 2^i \rho(x, y)$, and Lipschitz bound
   $\rho(\sigma(x), \sigma(y)) \le 2 \rho(x, y)$.
4. **Periodic points under the shift (`thm:svd-invlim-periodic-shift`)**: the inclusion
   $P(\sigma) \subseteq \varprojlim (F|_{P(F)})$, surjective descent of dense periodic points from
   $\varprojlim F$ to $X$, and exact counterexamples on `Bool` showing that neither
   $P(\sigma) = \varprojlim (F|_{P(F)})$ nor $\overline{P(F)} = X \implies
   \overline{P(\sigma)} = \varprojlim F$ holds in general.

## Main declarations

- `SetValuedMap.inverseLimitSet`, `SetValuedMap.InverseLimit`,
  `SetValuedMap.InverseLimit.proj`: generalized inverse limit space and projections.
- `SetValuedMap.shift`: continuous shift endomorphism $\sigma : \varprojlim F \to \varprojlim F$.
- `SetValuedMap.discountedDist`, `SetValuedMap.discountedMetricSpace`,
  `SetValuedMap.instMetricSpaceInverseLimit`: discounted $\ell^1$ metric compatible with the
  product topology on bounded metric spaces.
- `SetValuedMap.compactSpace_inverseLimit_of_isClosed_graph`,
  `SetValuedMap.compactSpace_inverseLimit_of_upperHemicontinuous`,
  `SetValuedMap.exists_mem_inverseLimit_proj_zero`, `SetValuedMap.nonempty_inverseLimit`,
  `SetValuedMap.dist_proj_le_mul_pow`, `SetValuedMap.dist_shift_le_two_mul`: compactness,
  nonemptiness, and metric bounds.
- `SetValuedMap.apply_mem_periodicPts_of_mem_periodicPts_shift`,
  `SetValuedMap.periodicPts_shift_subset_inverseLimit_restrict`,
  `SetValuedMap.dense_periodicPts_of_dense_periodicPts_shift`,
  `SetValuedMap.exists_mem_inverseLimit_restrict_notMem_periodicPts_shift`,
  `SetValuedMap.exists_dense_periodicPts_not_dense_periodicPts_shift`: periodic-point descent and
  sharpness counterexamples.

## References

* Yingcui Zhao, Lidong Wang, Nan Wang, *Devaney Chaos on a Set-valued Map and Its Inverse
  Limit*, arXiv:2210.13719 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace SetValuedMap

/-! ### Generalized inverse limit and shift map -/

section InverseLimitBasic

variable {X : Type*}

/-- The subset of `ℕ → X` consisting of generalized inverse-limit threads `x i ∈ F (x (i + 1))`. -/
@[expose] def inverseLimitSet (F : X → Set X) : Set (ℕ → X) :=
  { x : ℕ → X | ∀ i : ℕ, x i ∈ F (x (i + 1)) }

/-- Definitional unfolding of `SetValuedMap.inverseLimitSet`. -/
lemma inverseLimitSet_def (F : X → Set X) :
    inverseLimitSet F = { x : ℕ → X | ∀ i : ℕ, x i ∈ F (x (i + 1)) } :=
  rfl

/-- Membership characterization for `SetValuedMap.inverseLimitSet`. -/
@[simp, grind =]
lemma mem_inverseLimitSet_iff {F : X → Set X} {x : ℕ → X} :
    x ∈ inverseLimitSet F ↔ ∀ i : ℕ, x i ∈ F (x (i + 1)) :=
  Iff.rfl

/-- Mahavier's generalized inverse limit $\varprojlim F$ of a set-valued map `F : X → Set X`,
realized as sequences `val : ℕ → X` satisfying `val i ∈ F (val (i + 1))` for all `i : ℕ`. -/
structure InverseLimit (F : X → Set X) where
  /-- Underlying sequence in `ℕ → X`. -/
  val : ℕ → X
  /-- Coherence condition `val i ∈ F (val (i + 1))` for every `i : ℕ`. -/
  coherent : ∀ i : ℕ, val i ∈ F (val (i + 1))

namespace InverseLimit

/-- Coercion from `SetValuedMap.InverseLimit F` to `ℕ → X`. -/
instance instCoeFun (F : X → Set X) : CoeFun (InverseLimit F) (fun _ ↦ ℕ → X) :=
  ⟨InverseLimit.val⟩

/-- Evaluation of the sequence coercion on `InverseLimit.mk`. -/
@[simp]
lemma coe_mk {F : X → Set X} (f : ℕ → X) (hf : ∀ i : ℕ, f i ∈ F (f (i + 1))) :
    (InverseLimit.mk f hf : ℕ → X) = f :=
  rfl

/-- Extensionality for `SetValuedMap.InverseLimit F` by underlying sequences. -/
lemma ext_val {F : X → Set X} {x y : InverseLimit F} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only at h
  subst h
  rfl

/-- Injectivity of `SetValuedMap.InverseLimit.val`. -/
lemma val_injective (F : X → Set X) : Function.Injective (val : InverseLimit F → ℕ → X) :=
  fun _ _ h ↦ ext_val h

/-- Coordinatewise extensionality for `SetValuedMap.InverseLimit F`. -/
@[ext]
lemma ext {F : X → Set X} {x y : InverseLimit F} (h : ∀ i : ℕ, x i = y i) : x = y :=
  ext_val (funext h)

/-- Range of `SetValuedMap.InverseLimit.val` equals `SetValuedMap.inverseLimitSet F`. -/
@[simp]
lemma range_val (F : X → Set X) :
    Set.range (val : InverseLimit F → ℕ → X) = inverseLimitSet F := by
  ext x
  exact ⟨by rintro ⟨⟨f, hf⟩, rfl⟩; exact hf, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Membership coherence law for `x : SetValuedMap.InverseLimit F`. -/
@[simp]
lemma mem_apply {F : X → Set X} (x : InverseLimit F) (i : ℕ) : x i ∈ F (x (i + 1)) :=
  x.coherent i

/-- The $n$-th coordinate projection `SetValuedMap.InverseLimit F → X`. -/
@[expose] def proj {F : X → Set X} (n : ℕ) (x : InverseLimit F) : X :=
  x.val n

/-- Definitional unfolding of `SetValuedMap.InverseLimit.proj`. -/
lemma proj_def {F : X → Set X} (n : ℕ) :
    proj (F := F) n = fun x : InverseLimit F ↦ x.val n :=
  rfl

/-- Evaluation lemma for `SetValuedMap.InverseLimit.proj`. -/
@[simp, grind =]
lemma proj_apply {F : X → Set X} (n : ℕ) (x : InverseLimit F) : proj n x = x n :=
  rfl

/-- Subspace topology on `SetValuedMap.InverseLimit F` inherited from the product topology on
`ℕ → X`. -/
@[instance_reducible]
instance instTopologicalSpace [TopologicalSpace X] (F : X → Set X) :
    TopologicalSpace (InverseLimit F) :=
  TopologicalSpace.induced (val : InverseLimit F → ℕ → X) inferInstance

/-- `SetValuedMap.InverseLimit.val : InverseLimit F → ℕ → X` is a topological embedding. -/
lemma isEmbedding_val [TopologicalSpace X] (F : X → Set X) :
    Topology.IsEmbedding (val : InverseLimit F → ℕ → X) :=
  ⟨⟨rfl⟩, val_injective F⟩

/-- `SetValuedMap.InverseLimit.val : InverseLimit F → ℕ → X` is continuous. -/
@[continuity, fun_prop]
lemma continuous_val [TopologicalSpace X] (F : X → Set X) :
    Continuous (val : InverseLimit F → ℕ → X) :=
  continuous_induced_dom

/-- Each coordinate projection `SetValuedMap.InverseLimit.proj n` is continuous. -/
@[continuity, fun_prop]
lemma continuous_proj [TopologicalSpace X] (F : X → Set X) (n : ℕ) :
    Continuous (proj (F := F) n) :=
  (continuous_apply n).comp (continuous_val F)

/-- The open cylinder `{x : InverseLimit F | ∀ i < n, x i ∈ U i}` is open when each `U i` is
open. -/
lemma isOpen_cylinder [TopologicalSpace X] (F : X → Set X) {n : ℕ} {U : ℕ → Set X}
    (hU : ∀ i < n, IsOpen (U i)) :
    IsOpen { x : InverseLimit F | ∀ i < n, x i ∈ U i } := by
  have heq : { x : InverseLimit F | ∀ i < n, x i ∈ U i } =
      ⋂ i : Fin n, proj (F := F) i.val ⁻¹' U i.val := by
    ext x
    simp [Fin.forall_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (hU i.val i.isLt).preimage (continuous_proj F i.val)

end InverseLimit

/-- The shift map $\sigma : \varprojlim F \to \varprojlim F$ sending $(x_0, x_1, \dots)$ to
$(x_1, x_2, \dots)$. -/
@[expose] def shift (F : X → Set X) (x : InverseLimit F) : InverseLimit F :=
  ⟨fun i ↦ x.val (i + 1), fun i ↦ x.coherent (i + 1)⟩

/-- Definitional unfolding of `SetValuedMap.shift`. -/
lemma shift_def (F : X → Set X) (x : InverseLimit F) :
    shift F x = ⟨fun i ↦ x.val (i + 1), fun i ↦ x.coherent (i + 1)⟩ :=
  rfl

/-- Coordinatewise evaluation of `SetValuedMap.shift`. -/
@[simp, grind =]
lemma shift_apply (F : X → Set X) (x : InverseLimit F) (i : ℕ) :
    shift F x i = x (i + 1) :=
  rfl

/-- Coordinatewise evaluation of the $n$-th iterate of `SetValuedMap.shift`. -/
@[simp]
lemma shift_iterate_apply (F : X → Set X) (n : ℕ) (x : InverseLimit F) (i : ℕ) :
    (shift F)^[n] x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift_apply, ih]
    exact congrArg (fun k ↦ x k) (by omega)

/-- The shift map `SetValuedMap.shift F` is continuous for the subspace product topology. -/
@[continuity, fun_prop]
theorem continuous_shift [TopologicalSpace X] (F : X → Set X) : Continuous (shift F) :=
  continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ (continuous_apply (i + 1)).comp (InverseLimit.continuous_val F)

/-- If `SetValuedMap.graph F` is closed in `X × X`, then `SetValuedMap.inverseLimitSet F` is
closed in `ℕ → X`. -/
theorem isClosed_inverseLimitSet_of_isClosed_graph [TopologicalSpace X] {F : X → Set X}
    (hgr : IsClosed (SetValuedMap.graph F)) :
    IsClosed (inverseLimitSet F) := by
  have heq : inverseLimitSet F =
      ⋂ i : ℕ, (fun x : ℕ → X ↦ (x (i + 1), x i)) ⁻¹' SetValuedMap.graph F := by
    ext x
    simp [SetValuedMap.mem_graph_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    hgr.preimage ((continuous_apply (i + 1)).prodMk (continuous_apply i))

/-- If `X` is compact and `SetValuedMap.graph F` is closed in `X × X`, then
`SetValuedMap.inverseLimitSet F` is compact in `ℕ → X`. -/
theorem isCompact_inverseLimitSet_of_isClosed_graph [TopologicalSpace X] [CompactSpace X]
    {F : X → Set X} (hgr : IsClosed (SetValuedMap.graph F)) :
    IsCompact (inverseLimitSet F) :=
  (isClosed_inverseLimitSet_of_isClosed_graph hgr).isCompact

/-- If `X` is compact and `SetValuedMap.graph F` is closed in `X × X`, then
`SetValuedMap.InverseLimit F` is a compact topological space. -/
theorem compactSpace_inverseLimit_of_isClosed_graph [TopologicalSpace X] [CompactSpace X]
    {F : X → Set X} (hgr : IsClosed (SetValuedMap.graph F)) :
    CompactSpace (InverseLimit F) := by
  refine ⟨(InverseLimit.isEmbedding_val F).isInducing.isCompact_iff.mpr ?_⟩
  rw [Set.image_univ, InverseLimit.range_val]
  exact isCompact_inverseLimitSet_of_isClosed_graph hgr

/-- If `X` is compact Hausdorff and `F : X → Set X` is upper hemicontinuous with closed values,
then `SetValuedMap.InverseLimit F` is compact. -/
theorem compactSpace_inverseLimit_of_upperHemicontinuous
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {F : X → Set X}
    (hF : UpperHemicontinuous F) (hcl : ∀ x : X, IsClosed (F x)) :
    CompactSpace (InverseLimit F) :=
  compactSpace_inverseLimit_of_isClosed_graph
    (isClosed_graph_of_upperHemicontinuous hF fun x ↦ (hcl x).isCompact)

/-- If $F(X) = X$ (every point of $X$ lies in `F y` for some `y : X`), then every `a : X` lifts
to a point `x : SetValuedMap.InverseLimit F` with `x 0 = a`. -/
theorem exists_mem_inverseLimit_proj_zero {F : X → Set X}
    (hsurj : SetValuedMap.image F Set.univ = Set.univ) (a : X) :
    ∃ x : InverseLimit F, x 0 = a := by
  classical
  have hpre : ∀ z : X, ∃ y : X, z ∈ F y := fun z ↦ by
    have hz : z ∈ SetValuedMap.image F Set.univ := by rw [hsurj]; exact Set.mem_univ z
    obtain ⟨y, _, hyz⟩ := SetValuedMap.mem_image_iff.mp hz
    exact ⟨y, hyz⟩
  let seq : ℕ → X := Nat.rec a fun _ prev ↦ (hpre prev).choose
  refine ⟨⟨seq, fun i ↦ ?_⟩, rfl⟩
  exact (hpre (seq i)).choose_spec

/-- If `X` is nonempty and $F(X) = X$, then `SetValuedMap.InverseLimit F` is nonempty. -/
theorem nonempty_inverseLimit [Nonempty X] {F : X → Set X}
    (hsurj : SetValuedMap.image F Set.univ = Set.univ) :
    Nonempty (InverseLimit F) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨x, _⟩ := exists_mem_inverseLimit_proj_zero hsurj a
  exact ⟨x⟩

end InverseLimitBasic

/-! ### Discounted metric on sequence space and inverse limits -/

section DiscountedMetric

variable {X : Type*}

/-- The discounted $\ell^1$ distance $\rho(x, y) = \sum_{i=0}^\infty d(x_i, y_i) / 2^i$ on
`ℕ → X` for a pseudometric space `X`. -/
@[expose] noncomputable def discountedDist [PseudoMetricSpace X] (x y : ℕ → X) : ℝ :=
  ∑' i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i

/-- Definitional unfolding of `SetValuedMap.discountedDist`. -/
lemma discountedDist_def [PseudoMetricSpace X] (x y : ℕ → X) :
    discountedDist x y = ∑' i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i :=
  rfl

section PseudoMetric

variable [PseudoMetricSpace X]

/-- Nonnegativity of `SetValuedMap.discountedDist`. -/
lemma discountedDist_nonneg (x y : ℕ → X) : 0 ≤ discountedDist x y := by
  rw [discountedDist_def]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Self-distance vanishes for `SetValuedMap.discountedDist`. -/
@[simp]
lemma discountedDist_self (x : ℕ → X) : discountedDist x x = 0 := by
  simp [discountedDist_def]

/-- Symmetry of `SetValuedMap.discountedDist`. -/
lemma discountedDist_comm (x y : ℕ → X) : discountedDist x y = discountedDist y x := by
  simp only [discountedDist_def, dist_comm]

end PseudoMetric

section BoundedPseudoMetric

variable [PseudoMetricSpace X] [BoundedSpace X]

private lemma term_le_diam_div (x y : ℕ → X) (i : ℕ) :
    dist (x i) (y i) / (2 : ℝ) ^ i ≤ Metric.diam (Set.univ : Set X) / (2 : ℝ) ^ i := by
  gcongr
  exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
    (Set.mem_univ _) (Set.mem_univ _)

/-- On a bounded pseudometric space (in particular any compact metric space), the discounted series
defining `SetValuedMap.discountedDist x y` is summable. -/
theorem summable_discountedDist (x y : ℕ → X) :
    Summable fun i : ℕ ↦ dist (x i) (y i) / (2 : ℝ) ^ i := by
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (term_le_diam_div x y) ?_
  have hgeo := summable_geometric_two' (2 * Metric.diam (Set.univ : Set X))
  convert hgeo using 1
  ext i
  ring

/-- Triangle inequality for `SetValuedMap.discountedDist`. -/
lemma discountedDist_triangle (x y z : ℕ → X) :
    discountedDist x z ≤ discountedDist x y + discountedDist y z := by
  have hsum : (fun i : ℕ ↦ dist (x i) (z i) / (2 : ℝ) ^ i) ≤
      fun i : ℕ ↦ dist (x i) (y i) / (2 : ℝ) ^ i + dist (y i) (z i) / (2 : ℝ) ^ i := by
    intro i
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle (x i) (y i) (z i)) (by positivity)
  calc
    discountedDist x z
        ≤ ∑' i : ℕ, (dist (x i) (y i) / (2 : ℝ) ^ i + dist (y i) (z i) / (2 : ℝ) ^ i) := by
          rw [discountedDist_def]
          exact (summable_discountedDist x z).tsum_le_tsum hsum
            ((summable_discountedDist x y).add (summable_discountedDist y z))
    _ = discountedDist x y + discountedDist y z := by
          rw [discountedDist_def, discountedDist_def]
          exact (summable_discountedDist x y).tsum_add (summable_discountedDist y z)

/-- Coordinatewise distance bound: $d(x_i, y_i) \le 2^i \rho(x, y)$. -/
theorem dist_apply_le_mul_pow_discountedDist (x y : ℕ → X) (i : ℕ) :
    dist (x i) (y i) ≤ (2 : ℝ) ^ i * discountedDist x y := by
  have hle : dist (x i) (y i) / (2 : ℝ) ^ i ≤ discountedDist x y := by
    rw [discountedDist_def]
    exact (summable_discountedDist x y).le_tsum i fun j _ ↦ by positivity
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  exact (div_le_iff₀' hpos).mp hle

/-- Shift contraction bound: $\rho(x(\cdot + 1), y(\cdot + 1)) \le 2 \rho(x, y)$. -/
theorem discountedDist_shift_le (x y : ℕ → X) :
    discountedDist (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1)) ≤ 2 * discountedDist x y := by
  have hsum := (summable_discountedDist x y).sum_add_tsum_nat_add 1
  have htail : ∑' i : ℕ, dist (x (i + 1)) (y (i + 1)) / (2 : ℝ) ^ (i + 1) =
      (1 / 2 : ℝ) * discountedDist (fun i ↦ x (i + 1)) (fun i ↦ y (i + 1)) := by
    rw [discountedDist_def, ← tsum_mul_left]
    congr 1
    ext i
    rw [pow_succ']
    ring
  rw [Finset.sum_range_one, pow_zero, div_one, htail, ← discountedDist_def] at hsum
  have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
  linarith [hsum]

/-- Open sets in the product topology on `ℕ → X` coincide with open sets for
`SetValuedMap.discountedDist` when `X` is a bounded pseudometric space. -/
theorem isOpen_iff_discountedDist (s : Set (ℕ → X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : ℕ → X, discountedDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    rw [isOpen_pi_iff] at hs
    obtain ⟨J, U, hUo, hsub⟩ := hs x hx
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · refine ⟨1, zero_lt_one, fun y _ ↦ hsub ?_⟩
      simp
    have hrad : ∀ i : J, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (x i.val) δ ⊆ U i.val := fun i ↦
      Metric.isOpen_iff.mp (hUo i.val i.property).1 (x i.val) (hUo i.val i.property).2
    choose δ hδ_pos hδ_sub using hrad
    let ε : ℝ := J.attach.inf' (Finset.attach_nonempty_iff.mpr hJne)
      fun i ↦ δ i / (2 : ℝ) ^ i.val
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact div_pos (hδ_pos i) (by positivity)
    refine ⟨ε, hε_pos, fun y hy ↦ hsub fun i hiJ ↦ ?_⟩
    have hi_dist : dist (x i) (y i) < δ ⟨i, hiJ⟩ := by
      have hε_le : ε ≤ δ ⟨i, hiJ⟩ / (2 : ℝ) ^ i :=
        Finset.inf'_le _ (Finset.mem_attach J ⟨i, hiJ⟩)
      have h1 := dist_apply_le_mul_pow_discountedDist x y i
      have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      calc
        dist (x i) (y i) ≤ (2 : ℝ) ^ i * discountedDist x y := h1
        _ < (2 : ℝ) ^ i * ε := mul_lt_mul_of_pos_left hy hpow
        _ ≤ (2 : ℝ) ^ i * (δ ⟨i, hiJ⟩ / (2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_left hε_le hpow.le
        _ = δ ⟨i, hiJ⟩ := mul_div_cancel₀ _ hpow.ne'
    exact hδ_sub ⟨i, hiJ⟩ (by simpa [Metric.mem_ball, dist_comm] using hi_dist)
  · intro h
    rw [isOpen_pi_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have htend : Tendsto (fun N : ℕ ↦ (2 * D) * ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * D)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
    let η : ℝ := ε / (2 * (N + 1 : ℝ))
    have hη : 0 < η := by positivity
    refine ⟨Finset.range (N + 1), fun i ↦ Metric.ball (x i) η,
      fun i _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self hη⟩, ?_⟩
    intro y hy
    refine hball y ?_
    have hsplit := (summable_discountedDist x y).sum_add_tsum_nat_add (N + 1)
    have hhead : (∑ i ∈ Finset.range (N + 1), dist (x i) (y i) / (2 : ℝ) ^ i) < ε / 2 := by
      have hterm : ∀ i ∈ Finset.range (N + 1), dist (x i) (y i) / (2 : ℝ) ^ i < η := fun i hi ↦ by
        have hyi : dist (y i) (x i) < η := Metric.mem_ball.mp (hy i (Finset.mem_coe.mpr hi))
        rw [dist_comm] at hyi
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact (div_le_self dist_nonneg hpow).trans_lt hyi
      have hle : (∑ i ∈ Finset.range (N + 1), dist (x i) (y i) / (2 : ℝ) ^ i) <
          ∑ _ ∈ Finset.range (N + 1), η :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ hterm
      refine hle.trans_le ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, η]
      have hposN : (N : ℝ) + 1 ≠ 0 := by positivity
      calc
        ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) = ε / 2 := by
          field_simp [hposN]
        _ ≤ ε / 2 := le_rfl
    have htail_le : (∑' i : ℕ, dist (x (i + (N + 1))) (y (i + (N + 1))) /
        (2 : ℝ) ^ (i + (N + 1))) ≤ ε / 2 := by
      have hdom : ∀ i : ℕ, dist (x (i + (N + 1))) (y (i + (N + 1))) / (2 : ℝ) ^ (i + (N + 1)) ≤
          (D / (2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ i := fun i ↦ by
        rw [pow_add, mul_comm ((2 : ℝ) ^ i), ← div_div, div_eq_mul_one_div, one_div_pow]
        gcongr
        exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
          (Set.mem_univ _) (Set.mem_univ _)
      have hsum_tail : Summable fun i : ℕ ↦
          dist (x (i + (N + 1))) (y (i + (N + 1))) / (2 : ℝ) ^ (i + (N + 1)) :=
        (summable_discountedDist x y).comp_injective (add_left_injective (N + 1))
      have hsum_rhs : Summable fun i : ℕ ↦ (D / (2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ i :=
        summable_geometric_two.mul_left (D / (2 : ℝ) ^ (N + 1))
      have hlt_tail : (∑' i : ℕ, dist (x (i + (N + 1))) (y (i + (N + 1))) /
          (2 : ℝ) ^ (i + (N + 1))) < ε / 2 := by
        calc
          (∑' i : ℕ, dist (x (i + (N + 1))) (y (i + (N + 1))) / (2 : ℝ) ^ (i + (N + 1)))
              ≤ ∑' i : ℕ, (D / (2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ i :=
                hsum_tail.tsum_le_tsum hdom hsum_rhs
          _ = (D / (2 : ℝ) ^ (N + 1)) * 2 := by
                rw [tsum_mul_left, tsum_geometric_two]
          _ ≤ (2 * D) * ((1 / 2 : ℝ) ^ N) := by
                rw [pow_succ, one_div_pow]
                have hsimp : (D / ((2 : ℝ) ^ N * 2)) * 2 = D / (2 : ℝ) ^ N := by field_simp
                have hrhs : (2 * D) * (1 / (2 : ℝ) ^ N) = 2 * (D / (2 : ℝ) ^ N) := by ring
                rw [hsimp, hrhs]
                exact le_mul_of_one_le_left (div_nonneg hD (by positivity)) (by norm_num)
          _ < ε / 2 := hN
      exact hlt_tail.le
    rw [discountedDist_def, ← hsplit]
    linarith

end BoundedPseudoMetric

section BoundedMetric

variable [MetricSpace X] [BoundedSpace X]

/-- Separation of points for `SetValuedMap.discountedDist` on a bounded metric space. -/
theorem eq_of_discountedDist_eq_zero {x y : ℕ → X} (h : discountedDist x y = 0) : x = y := by
  funext i
  have hle : dist (x i) (y i) ≤ (2 : ℝ) ^ i * discountedDist x y :=
    dist_apply_le_mul_pow_discountedDist x y i
  rw [h, mul_zero] at hle
  exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

/-- Canonical discounted `MetricSpace` structure on `SetValuedMap.InverseLimit F` whose
underlying topology coincides definitionally with the subspace product topology. -/
@[instance_reducible]
noncomputable instance instMetricSpaceInverseLimit (F : X → Set X) :
    MetricSpace (InverseLimit F) :=
  MetricSpace.ofDistTopology (fun x y ↦ discountedDist x.val y.val)
    (fun x ↦ discountedDist_self x.val)
    (fun x y ↦ discountedDist_comm x.val y.val)
    (fun x y z ↦ discountedDist_triangle x.val y.val z.val)
    (fun s ↦ by
      rw [(InverseLimit.isEmbedding_val F).isInducing.isOpen_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩ x hx
        obtain ⟨ε, hε, hball⟩ := (isOpen_iff_discountedDist t).mp ht x.val hx
        exact ⟨ε, hε, fun y hy ↦ hball y.val hy⟩
      · intro h
        choose ε hε hsub using fun x : s ↦ h x.val x.property
        let ballSet : s → Set (ℕ → X) := fun x ↦ { z : ℕ → X | discountedDist x.val.val z < ε x }
        have hballOpen : ∀ x : s, IsOpen (ballSet x) := fun x ↦ by
          rw [isOpen_iff_discountedDist]
          intro z hz
          refine ⟨ε x - discountedDist x.val.val z, sub_pos.mpr hz, fun w hw ↦ ?_⟩
          have htri := discountedDist_triangle x.val.val z w
          exact htri.trans_lt (by linarith)
        refine ⟨⋃ x : s, ballSet x, isOpen_iUnion hballOpen, ?_⟩
        ext y
        simp only [Set.mem_preimage, Set.mem_iUnion, ballSet, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨x, hx, hy⟩ ↦ hsub ⟨x, hx⟩ y hy,
          fun hy ↦ ⟨y, hy, by simpa using hε ⟨y, hy⟩⟩⟩)
    (fun x y h ↦ InverseLimit.ext_val (eq_of_discountedDist_eq_zero h))

/-- Definitional formula for distance on `SetValuedMap.InverseLimit F`. -/
lemma inverseLimit_dist_def {F : X → Set X} (x y : InverseLimit F) :
    dist x y = ∑' i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i :=
  rfl

/-- Coordinatewise distance bound on `SetValuedMap.InverseLimit F`:
$d(x_i, y_i) \le 2^i \rho(x, y)$. -/
theorem dist_proj_le_mul_pow {F : X → Set X} (x y : InverseLimit F) (i : ℕ) :
    dist (x i) (y i) ≤ (2 : ℝ) ^ i * dist x y :=
  dist_apply_le_mul_pow_discountedDist x.val y.val i

/-- Shift distance bound on `SetValuedMap.InverseLimit F`:
$\rho(\sigma(x), \sigma(y)) \le 2 \rho(x, y)$. -/
theorem dist_shift_le_two_mul {F : X → Set X} (x y : InverseLimit F) :
    dist (shift F x) (shift F y) ≤ 2 * dist x y :=
  discountedDist_shift_le x.val y.val

end BoundedMetric

/-- Discounted metric space structure on `ℕ → X` (not registered as a global instance to avoid
typeclass diamonds with other metrics on `ℕ → X`). -/
@[expose, instance_reducible]
noncomputable def discountedMetricSpace (X : Type*) [MetricSpace X] [BoundedSpace X] :
    MetricSpace (ℕ → X) :=
  MetricSpace.ofDistTopology discountedDist discountedDist_self discountedDist_comm
    discountedDist_triangle isOpen_iff_discountedDist fun _ _ h ↦ eq_of_discountedDist_eq_zero h

end DiscountedMetric

/-! ### Periodic points under the shift map -/

section PeriodicPointsShift

variable {X : Type*}

/-- Every coordinate of a periodic point of `SetValuedMap.shift F` is a periodic point of `F`. -/
theorem apply_mem_periodicPts_of_mem_periodicPts_shift {F : X → Set X} {x : InverseLimit F}
    (hx : x ∈ Function.periodicPts (shift F)) (i : ℕ) :
    x i ∈ SetValuedMap.periodicPts F := by
  obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hx
  have hper : ∀ j : ℕ, x (j + m) = x j := fun j ↦ by
    have heq := congrArg (fun z : InverseLimit F ↦ z j) hfp.eq
    simpa [shift_iterate_apply] using heq
  let s : ℕ → X := fun k ↦ x (i + (m - k % m) % m)
  refine SetValuedMap.mem_periodicPts_iff.mpr ⟨s, ?_, m, hm, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp [s]
    simp
  · dsimp [s]
    have hlt : k % m < m := Nat.mod_lt k hm
    rcases Nat.eq_or_lt_of_le hm with rfl | h1m
    · have hstep1 : x i ∈ F (x (i + 1)) := x.coherent i
      have h1 : x (i + 1) = x i := hper i
      simpa [Nat.mod_one, h1] using hstep1
    · have hone : 1 % m = 1 := Nat.mod_eq_of_lt h1m
      by_cases hk0 : k % m = 0
      · have hm0 : (m - k % m) % m = 0 := by simp [hk0]
        have hmod1 : (k + 1) % m = 1 := by
          rw [Nat.add_mod, hk0, zero_add, hone, Nat.mod_eq_of_lt h1m]
        have hsub1 : (m - (k + 1) % m) % m = m - 1 := by
          rw [hmod1]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm0, hsub1, add_zero]
        rw [← hper i]
        have hstep := x.coherent (i + m - 1)
        have heq1 : i + m - 1 + 1 = i + m := by omega
        have heq2 : i + m - 1 = i + (m - 1) := by omega
        rwa [heq1, heq2] at hstep
      · have hk_pos : 0 < k % m := Nat.pos_of_ne_zero hk0
        have hmk : (m - k % m) % m = m - k % m := Nat.mod_eq_of_lt (by omega)
        rw [hmk]
        by_cases hlast : k % m + 1 = m
        · have hmod0 : (k + 1) % m = 0 := by
            rw [Nat.add_mod, hone, hlast, Nat.mod_self]
          have h1 : (m - (k + 1) % m) % m = 0 := by simp [hmod0]
          rw [h1, show m - k % m = 1 by omega, add_zero]
          exact x.coherent i
        · have hlt1 : k % m + 1 < m := by omega
          have hmod1 : (k + 1) % m = k % m + 1 := by
            rw [Nat.add_mod, hone, Nat.mod_eq_of_lt hlt1]
          have hmk1 : (m - (k + 1) % m) % m = m - (k % m + 1) := by
            rw [hmod1]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmk1]
          have hstep := x.coherent (i + (m - (k % m + 1)))
          have heq1 : i + (m - (k % m + 1)) + 1 = i + (m - k % m) := by omega
          rwa [heq1] at hstep
  · dsimp [s]
    rw [Nat.add_mod_right]

/-- Every periodic point of `SetValuedMap.shift F` lies in the inverse limit of the codomain
restriction `SetValuedMap.restrictCodomain F (SetValuedMap.periodicPts F)`. -/
theorem periodicPts_shift_subset_inverseLimit_restrict {F : X → Set X}
    {x : InverseLimit F} (hx : x ∈ Function.periodicPts (shift F)) :
    x.val ∈ inverseLimitSet (SetValuedMap.restrictCodomain F (SetValuedMap.periodicPts F)) :=
  fun i ↦ ⟨x.coherent i, apply_mem_periodicPts_of_mem_periodicPts_shift hx i⟩

/-- If $F(X) = X$ and the periodic points of `SetValuedMap.shift F` are dense in
`SetValuedMap.InverseLimit F`, then `SetValuedMap.periodicPts F` is dense in `X`. -/
theorem dense_periodicPts_of_dense_periodicPts_shift [TopologicalSpace X] {F : X → Set X}
    (hsurj : SetValuedMap.image F Set.univ = Set.univ)
    (hdense : Dense (Function.periodicPts (shift F))) :
    Dense (SetValuedMap.periodicPts F) := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨a, haU⟩ := hUne
  obtain ⟨p, hp0⟩ := exists_mem_inverseLimit_proj_zero hsurj a
  let Ucyl : Set (InverseLimit F) := InverseLimit.proj (F := F) 0 ⁻¹' U
  have hUcyl_open : IsOpen Ucyl := hUo.preimage (InverseLimit.continuous_proj F 0)
  have hUcyl_ne : Ucyl.Nonempty := ⟨p, by simpa [Ucyl, hp0] using haU⟩
  obtain ⟨q, hq_cyl, hq_per⟩ := hdense.inter_open_nonempty Ucyl hUcyl_open hUcyl_ne
  exact ⟨q 0, hq_cyl, apply_mem_periodicPts_of_mem_periodicPts_shift hq_per 0⟩

/-- Counterexample separating $P(\sigma)$ from $\varprojlim (F|_{P(F)})$: for the constant map
`F(x) = Set.univ` on `Bool`, `(true, false, false, ...)` belongs to the inverse limit of
`F|_{P(F)}` yet is not periodic under the shift. -/
theorem exists_mem_inverseLimit_restrict_notMem_periodicPts_shift :
    let F : Bool → Set Bool := fun _ ↦ Set.univ
    ∃ x : InverseLimit F,
      x.val ∈
        inverseLimitSet (SetValuedMap.restrictCodomain F (SetValuedMap.periodicPts F)) ∧
      x ∉ Function.periodicPts (shift F) := by
  intro F
  have hper : ∀ b : Bool, b ∈ SetValuedMap.periodicPts F := fun b ↦
    ⟨fun _ ↦ b, rfl, 1, le_rfl, fun _ ↦ Set.mem_univ b, fun _ ↦ rfl⟩
  let seq : ℕ → Bool := fun i ↦ if i = 0 then true else false
  let x : InverseLimit F := ⟨seq, fun _ ↦ Set.mem_univ _⟩
  refine ⟨x, fun i ↦ ⟨Set.mem_univ _, hper _⟩, fun hperx ↦ ?_⟩
  obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hperx
  have h0 := congrArg (fun z : InverseLimit F ↦ z 0) hfp.eq
  simp only [shift_iterate_apply, zero_add] at h0
  have hne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hxm : x m = false := by simp [x, seq, hne]
  have hx0 : x 0 = true := by simp [x, seq]
  rw [hxm, hx0] at h0
  exact Bool.false_ne_true h0

/-- Counterexample showing $\overline{P(F)} = X$ does not imply
$\overline{P(\sigma)} = \varprojlim F$, even for a continuous surjective set-valued map on
`Bool`: with `G false = Set.univ` and `G true = {true}`, $G(X) = X$ and $P(G) = X$, yet the open
cylinder $\{y \mid y_0 = \mathrm{true},\, y_1 = \mathrm{false}\}$ avoids $P(\sigma)$. -/
theorem exists_dense_periodicPts_not_dense_periodicPts_shift :
    let G : Bool → Set Bool := fun b ↦ if b then {true} else Set.univ
    UpperHemicontinuous G ∧
      LowerHemicontinuous G ∧
      SetValuedMap.image G Set.univ = Set.univ ∧
      Dense (SetValuedMap.periodicPts G) ∧
      ¬ Dense (Function.periodicPts (shift G)) := by
  intro G
  refine ⟨upperHemicontinuous_iff_forall_isOpen.mpr fun b V _ hGV ↦
      Filter.eventually_of_mem ((isOpen_discrete {b}).mem_nhds rfl) fun t ht ↦ ?_,
    lowerHemicontinuous_iff.mpr fun b ↦ lowerHemicontinuousAt_iff.mpr fun V _ ⟨y, hyG, hyV⟩ ↦
      Filter.eventually_of_mem ((isOpen_discrete {b}).mem_nhds rfl) fun t ht ↦ ⟨y, ?_, hyV⟩,
    ?_, ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    rwa [ht]
  · rw [Set.mem_singleton_iff] at ht
    rwa [ht]
  · ext b
    simp only [SetValuedMap.mem_image_iff, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨false, Set.mem_univ b⟩⟩
  · have hall : SetValuedMap.periodicPts G = Set.univ := Set.eq_univ_of_forall fun b ↦ by
      refine ⟨fun _ ↦ b, rfl, 1, le_rfl, fun _ ↦ ?_, fun _ ↦ rfl⟩
      cases b <;> simp [G]
    rw [hall]
    exact dense_univ
  · intro hdense
    let U : Set (InverseLimit G) := { y : InverseLimit G | y 0 = true ∧ y 1 = false }
    have hUopen : IsOpen U := by
      have heq : U = (InverseLimit.proj (F := G) 0 ⁻¹' {true}) ∩
          (InverseLimit.proj (F := G) 1 ⁻¹' {false}) := by
        ext y
        simp [U]
      rw [heq]
      exact ((isOpen_discrete _).preimage (InverseLimit.continuous_proj G 0)).inter
        ((isOpen_discrete _).preimage (InverseLimit.continuous_proj G 1))
    let pseq : ℕ → Bool := fun i ↦ if i = 0 then true else false
    have hpcoh : ∀ i : ℕ, pseq i ∈ G (pseq (i + 1)) := fun i ↦ by
      cases i <;> simp [pseq, G]
    have hUne : U.Nonempty := ⟨⟨pseq, hpcoh⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨y, ⟨hy0, hy1⟩, hy_per⟩ := hdense.inter_open_nonempty U hUopen hUne
    have htail : ∀ k : ℕ, 1 ≤ k → y k = false := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hy1
      | succ k _ ih =>
        have hmem := y.coherent k
        rw [ih] at hmem
        by_contra hktrue
        have hkt : y (k + 1) = true := Bool.eq_true_of_not_eq_false hktrue
        simp [G, hkt] at hmem
    obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hy_per
    have h0 := congrArg (fun z : InverseLimit G ↦ z 0) hfp.eq
    simp only [shift_iterate_apply, zero_add] at h0
    rw [htail m hm, hy0] at h0
    exact Bool.false_ne_true h0

end PeriodicPointsShift

end SetValuedMap
