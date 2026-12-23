module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Contractions on Decreasing Chains of Metric Spaces

General metric-space fixed-point theory for operators acting along a decreasing chain of complete
metric spaces `(X_j, d_j)_{j ≥ 0}` with controlled inclusion moduli
`d_j(x, y) ≤ α_{j+1} d_{j+1}(x, y)` and step-shifting Lipschitz bounds
`d_{j+1}(P x, P y) ≤ L_{j+1} d_j(x, y)`, following Bufetov and Zavolokin
(*Regular and Chaotic Dynamics* 30:4 (2025), 566–581, Sections 1–2):

1. **Decreasing chains of metric spaces**: each `PaperLib.Metric.DecreasingChain.Level`
   carries its own complete metric. The inclusions between levels have product Lipschitz bounds.
2. **Chain contractions and tail rate series**: the limsup criterion implies eventual uniform
   contractivity. The tail sums give a uniform error constant and a factorial decay estimate.
3. **Existence, uniqueness, and quantitative convergence**: iterates converge in each fixed
   level to the unique fixed point, with explicit distance estimates.
4. **Single-metric chains and a concrete example**: a rational quadratic contraction acts on
   nested intervals whose radii decay factorially.

## Main declarations

- `PaperLib.Metric.DecreasingChain`, `PaperLib.Metric.DecreasingChain.Level`,
  `PaperLib.Metric.DecreasingChain.lift`,
  `PaperLib.Metric.DecreasingChain.dist_lift_le_prod`.
- `PaperLib.Metric.DecreasingChain.Level.equivSubtype`,
  `PaperLib.Metric.DecreasingChain.Level.dist_eq`, `PaperLib.Metric.DecreasingChain.Level.edist_eq`:
  relate the level metric to the chosen metric on the underlying subtype.
- `PaperLib.Metric.IsChainContraction`, `PaperLib.Metric.IsChainContraction.of_limsup_lt_one`,
  `PaperLib.Metric.IsChainContraction.iteratePt`.
- `PaperLib.Metric.chainRateSeries`, `PaperLib.Metric.chainRateConst`,
  `PaperLib.Metric.summable_chainRateSeries`,
  `PaperLib.Metric.bddAbove_range_chainRateSeries`, `PaperLib.Metric.chainRateConst_factorial_le`.
- `PaperLib.Metric.IsChainContraction.existsUnique_fixedPt`,
  `PaperLib.Metric.IsChainContraction.fixedPt`,
  `PaperLib.Metric.IsChainContraction.dist_fixedPt_iterate_le`,
  `PaperLib.Metric.IsChainContraction.tendsto_iteratePt`,
  `PaperLib.Metric.IsChainContraction.dist_fixedPt_iterate_factorial_le`.
- `PaperLib.Metric.SingleMetricChainContraction`,
  `PaperLib.Metric.existsUnique_fixedPt_of_singleMetricChain`,
  `PaperLib.Metric.dist_iterate_fixedPt_le_of_singleMetricChain`.
- `PaperLib.Metric.factorialIntervalChain`, `PaperLib.Metric.rationalQuadraticContraction`,
  `PaperLib.Metric.isChainContraction_rationalQuadraticContraction`.

## References

* Alexander I. Bufetov, Ilya I. Zavolokin, *On the Picard-Lindelöf Argument and the
  Banach-Caccioppoli Contraction Mapping Principle*, arXiv:2512.24283 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology Metric

namespace PaperLib.Metric

section DecreasingChain

/-- A decreasing chain of complete metric spaces on an ambient type `X`: nested subsets
`space j` starting from `space 0 = Set.univ`, each equipped with a complete metric whose inclusion
`space (j + 1) ↪ space j` is Lipschitz with positive constant `scale (j + 1)`. -/
@[ext]
structure DecreasingChain (X : Type*) where
  /-- The `j`-th subset in the decreasing filtration of `X`. -/
  space : ℕ → Set X
  /-- The top level `space 0` coincides with `Set.univ`. -/
  space_zero : space 0 = Set.univ
  /-- The subsets shrink monotonically as the level index increases. -/
  antitone : Antitone space
  /-- Positive inclusion Lipschitz moduli between consecutive levels. -/
  scale : ℕ → ℝ
  /-- Positivity of the step-`j + 1` inclusion modulus `scale (j + 1)`. -/
  scale_pos : ∀ j, 0 < scale (j + 1)
  /-- Complete metric structure on each level `space j`. -/
  instMetric : ∀ j, MetricSpace (space j)
  /-- Completeness of each level `space j` with respect to `instMetric j`. -/
  instComplete : ∀ j, CompleteSpace (space j)
  /-- Lipschitz bound for the canonical inclusion `space (j + 1) ↪ space j`. -/
  dist_le_scale_mul_dist :
    ∀ j (x y : space (j + 1)),
      @dist (space j) (instMetric j).toDist
        ⟨x.val, antitone (Nat.le_succ j) x.property⟩ ⟨y.val, antitone (Nat.le_succ j) y.property⟩ ≤
        scale (j + 1) * @dist (space (j + 1)) (instMetric (j + 1)).toDist x y

/-- A point of level `j`, with the chain's metric rather than the subspace metric that
`C.space j` inherits when the ambient type already has a metric. -/
@[ext]
structure DecreasingChain.Level {X : Type*} (C : DecreasingChain X) (j : ℕ) where
  /-- The underlying point. -/
  val : X
  /-- The point belongs to the level set. -/
  property : val ∈ C.space j

namespace DecreasingChain.Level

variable {X : Type*} {C : DecreasingChain X} {j : ℕ}

instance : CoeOut (C.Level j) X := ⟨val⟩

/-- Forget the level wrapper without changing the underlying point. -/
def equivSubtype : C.Level j ≃ C.space j where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forgetting the level wrapper preserves the point and its membership proof. -/
@[simp]
theorem equivSubtype_apply (x : C.Level j) :
    equivSubtype x = (⟨x.val, x.property⟩ : C.space j) := by rfl

/-- View a point of the subtype as a point of the corresponding level. -/
@[simp]
theorem equivSubtype_symm_apply (x : C.space j) :
    equivSubtype.symm x = (⟨x.val, x.property⟩ : C.Level j) := by rfl

instance : MetricSpace (C.Level j) :=
  MetricSpace.induced equivSubtype equivSubtype.injective (C.instMetric j)

/-- Distances on a level use the chain's metric, independently of any ambient metric. -/
theorem dist_eq (x y : C.Level j) :
    dist x y = @dist (C.space j) (C.instMetric j).toDist (equivSubtype x) (equivSubtype y) := by
  rfl

/-- Extended distances on a level also use the chain's metric. -/
theorem edist_eq (x y : C.Level j) :
    edist x y = @edist (C.space j) (C.instMetric j).toEDist (equivSubtype x) (equivSubtype y) := by
  rfl

instance : CompleteSpace (C.Level j) := by
  let := C.instMetric j
  let e : C.Level j ≃ᵢ C.space j := ⟨equivSubtype, fun _ _ ↦ rfl⟩
  exact e.completeSpace_iff.mpr (C.instComplete j)

end DecreasingChain.Level

/-- Every point of `X` belongs to the top level `C.space 0`. -/
theorem DecreasingChain.mem_space_zero {X : Type*} (C : DecreasingChain X) (x : X) :
    x ∈ C.space 0 := by
  rw [C.space_zero]; exact Set.mem_univ x

/-- Membership in `C.space j` implies membership in `C.space i` whenever `i ≤ j`. -/
theorem DecreasingChain.mem_of_le {X : Type*} (C : DecreasingChain X) {i j : ℕ} (h : i ≤ j)
    {x : X} (hx : x ∈ C.space j) : x ∈ C.space i :=
  C.antitone h hx

/-- Canonical inclusion map `C.Level j → C.Level i` for `i ≤ j`. -/
def DecreasingChain.lift {X : Type*} (C : DecreasingChain X) {i j : ℕ} (h : i ≤ j)
    (x : C.Level j) : C.Level i :=
  ⟨x.val, C.mem_of_le h x.property⟩

@[simp]
theorem DecreasingChain.lift_self {X : Type*} (C : DecreasingChain X) (j : ℕ) (x : C.Level j) :
    C.lift le_rfl x = x := by rfl

@[simp]
theorem DecreasingChain.coe_lift {X : Type*} (C : DecreasingChain X) {i j : ℕ} (h : i ≤ j)
    (x : C.Level j) : ((C.lift h x : C.Level i) : X) = x := by rfl

/-- Iterated inclusion `C.Level n ↪ C.Level j` (`j ≤ n`) is Lipschitz with constant
`∏ k ∈ Finset.Ico j n, C.scale (k + 1)`. -/
theorem DecreasingChain.dist_lift_le_prod {X : Type*} (C : DecreasingChain X) {j n : ℕ}
    (h : j ≤ n) (x y : C.Level n) :
    dist (C.lift h x) (C.lift h y) ≤ (∏ k ∈ Finset.Ico j n, C.scale (k + 1)) * dist x y := by
  induction h with
  | refl => simp
  | @step m hjm ih =>
    have h1 : C.lift (Nat.le_succ_of_le hjm) x = C.lift hjm (C.lift (Nat.le_succ m) x) := rfl
    have h2 : C.lift (Nat.le_succ_of_le hjm) y = C.lift hjm (C.lift (Nat.le_succ m) y) := rfl
    rw [h1, h2, Finset.prod_Ico_succ_top hjm, mul_assoc]
    exact (ih (C.lift (Nat.le_succ m) x) (C.lift (Nat.le_succ m) y)).trans
      (mul_le_mul_of_nonneg_left (C.dist_le_scale_mul_dist m
        (DecreasingChain.Level.equivSubtype x) (DecreasingChain.Level.equivSubtype y))
        (Finset.prod_nonneg fun k _ ↦ (C.scale_pos k).le))

end DecreasingChain

section ChainContractionDef

/-- A self-map `P : X → X` is a chain contraction along `C : DecreasingChain X` with step rates
`rate : ℕ → ℝ` if `P` maps `C.space j` into `C.space (j + 1)` with Lipschitz constant
`rate (j + 1) > 0` and the combined scale-rate products `C.scale (j + 1) * rate (j + 1)` are
eventually bounded strictly below `1`. -/
structure IsChainContraction {X : Type*} (C : DecreasingChain X) (P : X → X)
    (rate : ℕ → ℝ) : Prop where
  /-- Positivity of each step Lipschitz rate `rate (j + 1)`. -/
  rate_pos : ∀ j, 0 < rate (j + 1)
  /-- Level-advancing invariance `P (C.space j) ⊆ C.space (j + 1)`. -/
  mapsTo : ∀ j, Set.MapsTo P (C.space j) (C.space (j + 1))
  /-- Step-`j + 1` Lipschitz bound from `C.Level j` into `C.Level (j + 1)`. -/
  dist_le :
    ∀ j (x y : C.Level j),
      dist (⟨P x.val, mapsTo j x.property⟩ : C.Level (j + 1)) ⟨P y.val, mapsTo j y.property⟩ ≤
        rate (j + 1) * dist x y
  /-- Eventual uniform contractivity `C.scale (j + 1) * rate (j + 1) ≤ r < 1`. -/
  eventually_scale_mul_rate_le :
    ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r

/-- A strict limsup bound `limsup_{j → ∞} (C.scale (j + 1) * rate (j + 1)) < 1` in `EReal`
implies eventual uniform boundedness `C.scale (j + 1) * rate (j + 1) ≤ r < 1`. -/
theorem exists_scale_mul_rate_le_of_limsup_lt_one {X : Type*} (C : DecreasingChain X)
    {rate : ℕ → ℝ} (hrate : ∀ j, 0 < rate (j + 1))
    (hlim :
      Filter.limsup (fun j ↦ ((C.scale (j + 1) * rate (j + 1) : ℝ) : EReal)) Filter.atTop < 1) :
    ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r := by
  set u : ℕ → EReal := fun j ↦ ((C.scale (j + 1) * rate (j + 1) : ℝ) : EReal)
  have hlim_nonneg : (0 : EReal) ≤ Filter.limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun j ↦
      EReal.coe_nonneg.mpr (mul_pos (C.scale_pos j) (hrate j)).le))
  obtain ⟨b, hlim_lt_b, hb_lt_one⟩ := exists_between hlim
  have hb_eq : (b.toReal : EReal) = b :=
    EReal.coe_toReal (ne_top_of_lt hb_lt_one) (ne_bot_of_gt (hlim_nonneg.trans_lt hlim_lt_b))
  have hev : ∀ᶠ j in Filter.atTop, u j < (b.toReal : EReal) :=
    Filter.eventually_lt_of_limsup_lt (hb_eq.symm ▸ hlim_lt_b)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, b.toReal, EReal.coe_lt_coe_iff.mp (hb_eq.symm ▸ hb_lt_one),
    fun j hj ↦ (EReal.coe_lt_coe_iff.mp (hN j hj)).le⟩

/-- Construct an `IsChainContraction` from a strict `EReal` limsup bound
`Filter.limsup (fun j ↦ (C.scale (j + 1) * rate (j + 1) : EReal)) Filter.atTop < 1`. -/
theorem IsChainContraction.of_limsup_lt_one {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hrate : ∀ j, 0 < rate (j + 1))
    (hmaps : ∀ j, Set.MapsTo P (C.space j) (C.space (j + 1)))
    (hdist : ∀ j (x y : C.Level j),
      dist (⟨P x.val, hmaps j x.property⟩ : C.Level (j + 1)) ⟨P y.val, hmaps j y.property⟩ ≤
        rate (j + 1) * dist x y)
    (hlim :
      Filter.limsup (fun j ↦ ((C.scale (j + 1) * rate (j + 1) : ℝ) : EReal)) Filter.atTop < 1) :
    IsChainContraction C P rate where
  rate_pos := hrate
  mapsTo := hmaps
  dist_le := hdist
  eventually_scale_mul_rate_le := exists_scale_mul_rate_le_of_limsup_lt_one C hrate hlim

/-- The `n`-th iterate `(P^[n]) x` belongs to `C.space n` for every `x : X`. -/
theorem IsChainContraction.iterate_mem_space {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (n : ℕ) (x : X) :
    (P^[n]) x ∈ C.space n := by
  induction n with
  | zero => exact C.mem_space_zero x
  | succ n ih => rw [Function.iterate_succ_apply']; exact hP.mapsTo n ih

/-- The `n`-th iterate `(P^[n]) x` belongs to `C.space j` whenever `j ≤ n`. -/
theorem IsChainContraction.iterate_mem_space_of_le {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) {j n : ℕ} (h : j ≤ n) (x : X) :
    (P^[n]) x ∈ C.space j :=
  C.mem_of_le h (hP.iterate_mem_space n x)

/-- The `n`-th iterate `(P^[n]) x` viewed as an element of `C.Level j` for `j ≤ n`. -/
def IsChainContraction.iteratePt {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) {j n : ℕ} (h : j ≤ n) (x : X) :
    C.Level j :=
  ⟨(P^[n]) x, hP.iterate_mem_space_of_le h x⟩

@[simp]
theorem IsChainContraction.coe_iteratePt {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) {j n : ℕ} (h : j ≤ n) (x : X) :
    ((hP.iteratePt h x : C.Level j) : X) = (P^[n]) x := by rfl

end ChainContractionDef

section TailSeries

/-- Tail product series starting at index `n`:
`∑' m : ℕ, ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1)`. -/
noncomputable def chainRateSeries {X : Type*} (C : DecreasingChain X) (rate : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1)

/-- Uniform supremum of the tail product series `chainRateSeries C rate n` over all `n : ℕ`. -/
noncomputable def chainRateConst {X : Type*} (C : DecreasingChain X) (rate : ℕ → ℝ) : ℝ :=
  ⨆ n : ℕ, chainRateSeries C rate n

/-- Expand the tail series into its sum of finite products. -/
theorem chainRateSeries_def {X : Type*} (C : DecreasingChain X) (rate : ℕ → ℝ) (n : ℕ) :
    chainRateSeries C rate n =
      ∑' m : ℕ, ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1) := by rfl

/-- The uniform constant is the supremum over starting indices. -/
theorem chainRateConst_def {X : Type*} (C : DecreasingChain X) (rate : ℕ → ℝ) :
    chainRateConst C rate = ⨆ n : ℕ, chainRateSeries C rate n := by rfl

private lemma step_term_nonneg {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 ≤ rate (j + 1)) (n m : ℕ) :
    0 ≤ ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1) :=
  Finset.prod_nonneg fun k _ ↦ mul_nonneg (C.scale_pos (n + k)).le (hrate (n + k))

/-- Nonnegativity of the tail product series `chainRateSeries C rate n`. -/
theorem nonneg_chainRateSeries {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 ≤ rate (j + 1)) (n : ℕ) : 0 ≤ chainRateSeries C rate n :=
  tsum_nonneg (step_term_nonneg C hrate n)

private lemma prod_le_pow_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hr : ∀ i ∈ s, f i ≤ r) : ∏ i ∈ s, f i ≤ r ^ s.card := by
  simpa using Finset.prod_le_prod₀ hf hr

private lemma tail_prod_le_geometric {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 ≤ rate (j + 1)) {N : ℕ} {r : ℝ}
    (hbnd : ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) {n : ℕ} (hn : N ≤ n) (m : ℕ) :
    ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1) ≤ r ^ m := by
  simpa using prod_le_pow_of_le (Finset.range m)
    (fun k ↦ C.scale (n + k + 1) * rate (n + k + 1)) r
    (fun k _ ↦ mul_nonneg (C.scale_pos (n + k)).le (hrate (n + k)))
    (fun k _ ↦ hbnd (n + k) (by omega))

private lemma summable_tail_of_ge {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1)) {N : ℕ} {r : ℝ} (hr : r < 1)
    (hbnd : ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) {n : ℕ} (hn : N ≤ n) :
    Summable (fun m : ℕ ↦ ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1)) ∧
      chainRateSeries C rate n ≤ (1 - r)⁻¹ := by
  have hr_nonneg : 0 ≤ r := (mul_pos (C.scale_pos N) (hrate N)).le.trans (hbnd N le_rfl)
  have hsum_geom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_nonneg hr
  have hsum := Summable.of_nonneg_of_le (step_term_nonneg C (fun j ↦ (hrate j).le) n)
    (tail_prod_le_geometric C (fun j ↦ (hrate j).le) hbnd hn) hsum_geom
  refine ⟨hsum, ?_⟩
  rw [chainRateSeries, ← tsum_geometric_of_lt_one hr_nonneg hr]
  exact hsum.tsum_le_tsum (tail_prod_le_geometric C (fun j ↦ (hrate j).le) hbnd hn) hsum_geom

/-- Summability of the tail product series `chainRateSeries C rate n` at every level `n : ℕ`. -/
theorem summable_chainRateSeries {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) (n : ℕ) :
    Summable (fun m : ℕ ↦ ∏ k ∈ Finset.range m, C.scale (n + k + 1) * rate (n + k + 1)) := by
  rcases hev with ⟨N, r, hr, hbnd⟩
  by_cases hn : N ≤ n
  · exact (summable_tail_of_ge C hrate hr hbnd hn).1
  · push Not at hn
    set d : ℕ := N - n
    set c : ℝ := ∑ i ∈ Finset.range (d + 1),
      ∏ k ∈ Finset.range i, C.scale (n + k + 1) * rate (n + k + 1)
    have hr_nonneg : 0 ≤ r := (mul_pos (C.scale_pos N) (hrate N)).le.trans (hbnd N le_rfl)
    have hc_nonneg : 0 ≤ c :=
      Finset.sum_nonneg fun i _ ↦ step_term_nonneg C (fun j ↦ (hrate j).le) n i
    have hsum_maj : Summable (fun m : ℕ ↦ c * r ^ (m - d)) := by
      rw [← summable_nat_add_iff d]
      simpa [Nat.add_sub_cancel_left] using (summable_geometric_of_lt_one hr_nonneg hr).mul_left c
    refine Summable.of_nonneg_of_le (step_term_nonneg C (fun j ↦ (hrate j).le) n)
      (fun m ↦ ?_) hsum_maj
    by_cases hm : d ≤ m
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Finset.prod_range_add, Nat.add_sub_cancel_left, show
        (∏ k ∈ Finset.range q, C.scale (n + (d + k) + 1) * rate (n + (d + k) + 1)) =
          ∏ k ∈ Finset.range q, C.scale ((n + d) + k + 1) * rate ((n + d) + k + 1) from
        Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_assoc n d k]]
      exact mul_le_mul (Finset.single_le_sum (fun i _ ↦ step_term_nonneg C (fun j ↦ (hrate j).le)
        n i) (Finset.mem_range.mpr (Nat.lt_succ_self d)))
        (tail_prod_le_geometric C (fun j ↦ (hrate j).le) hbnd (by omega) q)
        (step_term_nonneg C (fun j ↦ (hrate j).le) (n + d) q) hc_nonneg
    · push Not at hm
      rw [Nat.sub_eq_zero_of_le hm.le, pow_zero, mul_one]
      exact Finset.single_le_sum (fun i _ ↦ step_term_nonneg C (fun j ↦ (hrate j).le) n i)
        (Finset.mem_range.mpr (by omega))

/-- Lower bound `1 ≤ chainRateSeries C rate n` coming from the `m = 0` empty product term. -/
theorem one_le_chainRateSeries {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) (n : ℕ) :
    1 ≤ chainRateSeries C rate n := by
  have h0 : (∏ k ∈ Finset.range 0, C.scale (n + k + 1) * rate (n + k + 1)) ≤
      chainRateSeries C rate n :=
    (summable_chainRateSeries C hrate hev n).le_tsum 0
      (fun m _ ↦ step_term_nonneg C (fun j ↦ (hrate j).le) n m)
  simpa using h0

/-- The family `n ↦ chainRateSeries C rate n` is uniformly bounded above over `ℕ`. -/
theorem bddAbove_range_chainRateSeries {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) :
    BddAbove (Set.range (chainRateSeries C rate)) := by
  rcases hev with ⟨N, r, hr, hbnd⟩
  refine ⟨max (1 - r)⁻¹ (∑ k ∈ Finset.range N, chainRateSeries C rate k), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact ((summable_tail_of_ge C hrate hr hbnd hn).2).trans (le_max_left _ _)
  · push Not at hn
    exact (Finset.single_le_sum (fun k _ ↦ nonneg_chainRateSeries C (fun j ↦ (hrate j).le) k)
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)

/-- Each level series `chainRateSeries C rate n` is bounded above by `chainRateConst C rate`. -/
theorem chainRateSeries_le_chainRateConst {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) (n : ℕ) :
    chainRateSeries C rate n ≤ chainRateConst C rate :=
  le_ciSup (bddAbove_range_chainRateSeries C hrate hev) n

/-- Uniform lower bound `1 ≤ chainRateConst C rate`. -/
theorem one_le_chainRateConst {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) :
    1 ≤ chainRateConst C rate :=
  (one_le_chainRateSeries C hrate hev 0).trans (chainRateSeries_le_chainRateConst C hrate hev 0)

private lemma prod_range_div_factorial (c : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, c / (k + 1 : ℝ)) = c ^ n / (n.factorial : ℝ) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  exact_mod_cast Finset.prod_range_add_one_eq_factorial n

private lemma factorial_step_prod_le {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    {α L : ℝ} (hscale : ∀ j, C.scale (j + 1) = α) (hrate : ∀ j, rate (j + 1) = L / (j + 1))
    (hα : 0 < α) (hL : 0 ≤ L) (j m : ℕ) :
    ∏ k ∈ Finset.range m, C.scale (j + k + 1) * rate (j + k + 1) ≤
      (α * L) ^ m / (m.factorial : ℝ) := by
  have hc_nonneg : 0 ≤ α * L := mul_nonneg hα.le hL
  refine (Finset.prod_le_prod₀ (s := Finset.range m) (fun k _ ↦ ?_) (fun k _ ↦ ?_)).trans_eq
    (prod_range_div_factorial (α * L) m)
  · rw [hscale, hrate]; positivity
  · rw [hscale, hrate, show α * (L / ((j + k : ℕ) + 1 : ℝ)) = (α * L) / ((j + k : ℕ) + 1 : ℝ) by
      ring]
    exact div_le_div_of_nonneg_left hc_nonneg (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])

/-- Factorial rate specialization: when `C.scale (j + 1) = α` (`0 < α`) and
`rate (j + 1) = L / (j + 1)` (`0 ≤ L`), the uniform constant satisfies
`chainRateConst C rate * (∏ k ∈ Finset.range n, α * (L / (k + 1))) ≤
Real.exp (α * L) * ((α * L) ^ n / n!)`. -/
theorem chainRateConst_factorial_le {X : Type*} (C : DecreasingChain X) {rate : ℕ → ℝ}
    {α L : ℝ} (hscale : ∀ j, C.scale (j + 1) = α) (hrate : ∀ j, rate (j + 1) = L / (j + 1))
    (hα : 0 < α) (hL : 0 ≤ L) (n : ℕ) :
    chainRateConst C rate * (∏ k ∈ Finset.range n, α * (L / (k + 1))) ≤
      Real.exp (α * L) * ((α * L) ^ n / (n.factorial : ℝ)) := by
  have hc_nonneg : 0 ≤ α * L := mul_nonneg hα.le hL
  have hprod_n :
      (∏ k ∈ Finset.range n, α * (L / (k + 1))) = (α * L) ^ n / (n.factorial : ℝ) := by
    rw [show (fun k : ℕ ↦ α * (L / (k + 1 : ℝ))) = fun k : ℕ ↦ (α * L) / (k + 1 : ℝ) by
      ext k; ring, prod_range_div_factorial]
  have hseries_le : ∀ j : ℕ, chainRateSeries C rate j ≤ Real.exp (α * L) := by
    intro j
    have hsum := Summable.of_nonneg_of_le
      (fun m ↦ Finset.prod_nonneg fun k _ ↦ by rw [hscale, hrate]; positivity)
      (factorial_step_prod_le C hscale hrate hα hL j) (Real.summable_pow_div_factorial (α * L))
    refine hsum.tsum_le_of_sum_le fun s ↦ ?_
    calc
      ∑ m ∈ s, ∏ k ∈ Finset.range m, C.scale (j + k + 1) * rate (j + k + 1)
          ≤ ∑ m ∈ s, (α * L) ^ m / (m.factorial : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ factorial_step_prod_le C hscale hrate hα hL j m
      _ ≤ ∑ m ∈ Finset.range (s.sup id + 1), (α * L) ^ m / (m.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
          (fun m _ _ ↦ by positivity)
      _ ≤ Real.exp (α * L) := Real.sum_le_exp_of_nonneg hc_nonneg _
  rw [hprod_n]
  exact mul_le_mul_of_nonneg_right (ciSup_le hseries_le) (by positivity)

end TailSeries

section FixedPoint

private def iterateSub {X : Type*} {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : IsChainContraction C P rate) (j : ℕ) : (m : ℕ) → C.Level j → C.Level (j + m)
  | 0, u => u
  | m + 1, u => ⟨P (iterateSub hP j m u).val, hP.mapsTo (j + m) (iterateSub hP j m u).property⟩

private lemma coe_iterateSub {X : Type*} {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : IsChainContraction C P rate) (j m : ℕ) (u : C.Level j) :
    ((iterateSub hP j m u : C.Level (j + m)) : X) = (P^[m]) u.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change P (iterateSub hP j m u).val = (P^[m + 1]) u.val
    rw [ih, Function.iterate_succ_apply']

private lemma dist_iterateSub_le {X : Type*} {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : IsChainContraction C P rate) (j m : ℕ) (u v : C.Level j) :
    dist (iterateSub hP j m u) (iterateSub hP j m v) ≤
      (∏ k ∈ Finset.range m, rate (j + k + 1)) * dist u v := by
  induction m with
  | zero => simp [iterateSub]
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm _ (rate (j + m + 1)), mul_assoc]
    exact (hP.dist_le (j + m) (iterateSub hP j m u) (iterateSub hP j m v)).trans
      (mul_le_mul_of_nonneg_left ih (hP.rate_pos (j + m)).le)

private lemma prod_Ico_shift (f : ℕ → ℝ) (j m : ℕ) :
    (∏ k ∈ Finset.Ico j (j + m), f k) = ∏ k ∈ Finset.range m, f (j + k) := by
  simpa using Finset.prod_Ico_eq_prod_range f j (j + m)

private lemma dist_iteratePt_add_succ_le {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (x : X) (j m : ℕ) :
    dist (hP.iteratePt (by omega : j ≤ j + m + 1) x) (hP.iteratePt (by omega : j ≤ j + m) x) ≤
      (∏ k ∈ Finset.range m, C.scale (j + k + 1) * rate (j + k + 1)) *
        dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x) := by
  have hu : hP.iteratePt (by omega : j ≤ j + m + 1) x =
      C.lift (Nat.le_add_right j m) (iterateSub hP j m (hP.iteratePt (Nat.le_succ j) x)) := by
    ext
    change (P^[j + m + 1]) x =
      ((iterateSub hP j m (hP.iteratePt (Nat.le_succ j) x) : C.Level (j + m)) : X)
    rw [coe_iterateSub, show j + m + 1 = m + (j + 1) by omega, Function.iterate_add_apply]; rfl
  have hv : hP.iteratePt (by omega : j ≤ j + m) x =
      C.lift (Nat.le_add_right j m) (iterateSub hP j m (hP.iteratePt le_rfl x)) := by
    ext
    change (P^[j + m]) x = ((iterateSub hP j m (hP.iteratePt le_rfl x) : C.Level (j + m)) : X)
    rw [coe_iterateSub, show j + m = m + j by omega, Function.iterate_add_apply]; rfl
  rw [hu, hv]
  refine ((C.dist_lift_le_prod (Nat.le_add_right j m) _ _).trans
    (mul_le_mul_of_nonneg_left (dist_iterateSub_le hP j m _ _)
      (Finset.prod_nonneg fun k _ ↦ (C.scale_pos k).le))).trans_eq ?_
  rw [prod_Ico_shift (fun k ↦ C.scale (k + 1)) j m, ← mul_assoc, ← Finset.prod_mul_distrib]

private lemma dist_iteratePt_telescoping {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (x : X) (j p q : ℕ) :
    dist (hP.iteratePt (Nat.le_add_right j p) x)
        (hP.iteratePt (Nat.le_add_right j (p + q)) x) ≤
      chainRateConst C rate * (∏ k ∈ Finset.Ico j (j + p), C.scale (k + 1) * rate (k + 1)) *
        dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x) := by
  let a : ℕ → ℝ := fun k ↦ C.scale (k + 1) * rate (k + 1)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (C.scale_pos k).le (hP.rate_pos k).le
  have hsum_bound : dist (hP.iteratePt (Nat.le_add_right j p) x)
      (hP.iteratePt (Nat.le_add_right j (p + q)) x) ≤
      (∑ m ∈ Finset.range q, ∏ k ∈ Finset.range (p + m), a (j + k)) *
        dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x) := by
    rw [Finset.sum_mul]
    apply dist_le_range_sum_of_dist_le (f := fun m ↦ hP.iteratePt (Nat.le_add_right j (p + m)) x)
    intro m _
    rw [dist_comm]
    exact dist_iteratePt_add_succ_le hP x j (p + m)
  have hfactor : (∑ m ∈ Finset.range q, ∏ k ∈ Finset.range (p + m), a (j + k)) =
      (∏ k ∈ Finset.Ico j (j + p), a k) *
        (∑ m ∈ Finset.range q, ∏ k ∈ Finset.range m, a ((j + p) + k)) := by
    rw [prod_Ico_shift a j p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_range_add]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_assoc]
  have htail_le :
      (∑ m ∈ Finset.range q, ∏ k ∈ Finset.range m, a ((j + p) + k)) ≤ chainRateConst C rate :=
    ((summable_chainRateSeries C hP.rate_pos hP.eventually_scale_mul_rate_le (j + p)).sum_le_tsum
      (Finset.range q) (fun m _ ↦ Finset.prod_nonneg fun k _ ↦ ha_nonneg _)).trans
      (chainRateSeries_le_chainRateConst C hP.rate_pos hP.eventually_scale_mul_rate_le (j + p))
  refine hsum_bound.trans ?_
  rw [hfactor]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [mul_comm (chainRateConst C rate)]
  exact mul_le_mul_of_nonneg_left htail_le (Finset.prod_nonneg fun k _ ↦ ha_nonneg k)

private lemma tendsto_prod_Ico_scale_mul_rate {X : Type*} {C : DecreasingChain X} {rate : ℕ → ℝ}
    (hrate : ∀ j, 0 < rate (j + 1))
    (hev : ∃ N : ℕ, ∃ r < (1 : ℝ), ∀ j ≥ N, C.scale (j + 1) * rate (j + 1) ≤ r) (j : ℕ) :
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Ico j n, C.scale (k + 1) * rate (k + 1))
      Filter.atTop (nhds 0) := by
  rcases hev with ⟨N, r, hr, hbnd⟩
  let a : ℕ → ℝ := fun k ↦ C.scale (k + 1) * rate (k + 1)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (C.scale_pos k).le (hrate k).le
  have hr_nonneg : 0 ≤ r := (mul_pos (C.scale_pos N) (hrate N)).le.trans (hbnd N le_rfl)
  set M : ℕ := max j N
  have hdom : Filter.Tendsto (fun n : ℕ ↦ (∏ k ∈ Finset.Ico j M, a k) * r ^ (n - M))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr).comp
      (tendsto_sub_atTop_nat M)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun n ↦ Finset.prod_nonneg fun k _ ↦ ha_nonneg k) ?_
  rw [Filter.eventually_atTop]
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [← Finset.prod_Ico_consecutive a (Nat.le_max_left j N) hn]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ ha_nonneg k)
  simpa using prod_le_pow_of_le (Finset.Ico M n) a r (fun k _ ↦ ha_nonneg k)
    (fun k hk ↦ hbnd k ((Nat.le_max_right j N).trans (Finset.mem_Ico.mp hk).1))

private lemma cauchySeq_iteratePt {X : Type*} {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : IsChainContraction C P rate) (x : X) (j : ℕ) :
    CauchySeq (fun m ↦ hP.iteratePt (Nat.le_add_right j m) x) := by
  let D := dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x)
  refine cauchySeq_of_le_tendsto_0' (fun p ↦ chainRateConst C rate *
    (∏ k ∈ Finset.Ico j (j + p), C.scale (k + 1) * rate (k + 1)) * D) ?_ ?_
  · intro p n hpn
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hpn
    exact dist_iteratePt_telescoping hP x j p q
  · have h := (tendsto_prod_Ico_scale_mul_rate hP.rate_pos hP.eventually_scale_mul_rate_le j).comp
      (tendsto_add_atTop_nat j)
    simpa only [Function.comp_def, Nat.add_comm, mul_zero, zero_mul] using
      (h.const_mul (chainRateConst C rate)).mul_const D

private lemma exists_fixedPt_and_tendsto_of_seed {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (x : X) :
    ∃ x_inf : X, Function.IsFixedPt P x_inf ∧
      ∀ j : ℕ, ∃ hx : x_inf ∈ C.space j,
        Filter.Tendsto (fun m ↦ hP.iteratePt (Nat.le_add_right j m) x)
          Filter.atTop (nhds ⟨x_inf, hx⟩) := by
  choose z hz using fun j ↦ cauchySeq_tendsto_of_complete (cauchySeq_iteratePt hP x j)
  have hcompat : ∀ j : ℕ, C.lift (Nat.zero_le j) (z j) = z 0 := by
    intro j
    have hcont := (LipschitzWith.of_dist_le' (C.dist_lift_le_prod (Nat.zero_le j))).continuous
    have hcomp := (hz 0).comp (tendsto_add_atTop_nat j)
    rw [show ((fun m ↦ hP.iteratePt (Nat.le_add_right 0 m) x) ∘ fun m ↦ m + j) =
      fun m ↦ C.lift (Nat.zero_le j) (hP.iteratePt (Nat.le_add_right j m) x) by
        ext m; simp [Nat.add_comm]] at hcomp
    exact tendsto_nhds_unique ((hcont.tendsto (z j)).comp (hz j)) hcomp
  have hfix : Function.IsFixedPt P (z 0).val := by
    let phi : C.Level 0 → C.Level 1 := fun w ↦ ⟨P w.val, hP.mapsTo 0 w.property⟩
    have hphi_cont := (LipschitzWith.of_dist_le' (hP.dist_le 0)).continuous
    have h2 : Filter.Tendsto (fun m ↦ phi (hP.iteratePt (Nat.le_add_right 0 m) x))
        Filter.atTop (nhds (z 1)) := by
      rw [show (fun m ↦ phi (hP.iteratePt (Nat.le_add_right 0 m) x)) =
        fun m ↦ hP.iteratePt (Nat.le_add_right 1 m) x by
          ext m; change P ((P^[0 + m]) x) = (P^[1 + m]) x
          rw [Nat.zero_add, ← Function.iterate_succ_apply' P m x, Nat.add_comm]]
      exact hz 1
    exact (congrArg DecreasingChain.Level.val
      (tendsto_nhds_unique ((hphi_cont.tendsto (z 0)).comp (hz 0)) h2)).trans
      (congrArg DecreasingChain.Level.val (hcompat 1))
  refine ⟨(z 0).val, hfix, fun j ↦ ?_⟩
  have hmem : (z 0).val ∈ C.space j := by
    rw [← congrArg DecreasingChain.Level.val (hcompat j)]; exact (z j).property
  refine ⟨hmem, ?_⟩
  rw [show (⟨(z 0).val, hmem⟩ : C.Level j) = z j from
    DecreasingChain.Level.ext (congrArg DecreasingChain.Level.val (hcompat j)).symm]
  exact hz j

private lemma isFixedPt_mem_space {X : Type*} {C : DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) {y : X} (hy : Function.IsFixedPt P y)
    (j : ℕ) : y ∈ C.space j := by
  have hmem := hP.iterate_mem_space j y; rwa [hy.iterate j] at hmem

private lemma eq_of_isFixedPt {X : Type*} {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : IsChainContraction C P rate) {y₁ y₂ : X} (hy₁ : Function.IsFixedPt P y₁)
    (hy₂ : Function.IsFixedPt P y₂) : y₁ = y₂ := by
  let w₁ : ∀ j : ℕ, C.Level j := fun j ↦ ⟨y₁, isFixedPt_mem_space hP hy₁ j⟩
  let w₂ : ∀ j : ℕ, C.Level j := fun j ↦ ⟨y₂, isFixedPt_mem_space hP hy₂ j⟩
  have hdist_n :
      ∀ n : ℕ, dist (w₁ n) (w₂ n) ≤ (∏ k ∈ Finset.range n, rate (k + 1)) * dist (w₁ 0) (w₂ 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm _ (rate (n + 1)), mul_assoc]
      have hle := hP.dist_le n (w₁ n) (w₂ n)
      rw [show (⟨P (w₁ n).val, hP.mapsTo n (w₁ n).property⟩ : C.Level (n + 1)) = w₁ (n + 1) from
        DecreasingChain.Level.ext hy₁,
        show (⟨P (w₂ n).val, hP.mapsTo n (w₂ n).property⟩ : C.Level (n + 1)) = w₂ (n + 1) from
        DecreasingChain.Level.ext hy₂] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left ih (hP.rate_pos n).le)
  have hdist_zero : ∀ n : ℕ, dist (w₁ 0) (w₂ 0) ≤
      (∏ k ∈ Finset.Ico 0 n, C.scale (k + 1) * rate (k + 1)) * dist (w₁ 0) (w₂ 0) := by
    intro n
    refine ((C.dist_lift_le_prod (Nat.zero_le n) (w₁ n) (w₂ n)).trans
      (mul_le_mul_of_nonneg_left (hdist_n n)
        (Finset.prod_nonneg fun k _ ↦ (C.scale_pos k).le))).trans_eq ?_
    rw [Nat.Ico_zero_eq_range, ← mul_assoc, ← Finset.prod_mul_distrib]
  have htend : Filter.Tendsto
      (fun n ↦ (∏ k ∈ Finset.Ico 0 n, C.scale (k + 1) * rate (k + 1)) * dist (w₁ 0) (w₂ 0))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_prod_Ico_scale_mul_rate hP.rate_pos hP.eventually_scale_mul_rate_le 0).mul_const
        (dist (w₁ 0) (w₂ 0))
  exact congrArg DecreasingChain.Level.val
    (dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist_zero))

/-- Existence and uniqueness of the fixed point of a chain contraction `hP` on a nonempty space
`X`. -/
theorem IsChainContraction.existsUnique_fixedPt {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) :
    ∃! x_inf : X, Function.IsFixedPt P x_inf := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x_inf, hfix, _⟩ := exists_fixedPt_and_tendsto_of_seed hP x₀
  exact ⟨x_inf, hfix, fun y hy ↦ eq_of_isFixedPt hP hy hfix⟩

/-- The unique fixed point of a chain contraction `hP` on a nonempty space `X`. -/
noncomputable def IsChainContraction.fixedPt {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) : X :=
  hP.existsUnique_fixedPt.choose

/-- `hP.fixedPt` is a fixed point of `P`. -/
theorem IsChainContraction.isFixedPt_fixedPt {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) :
    Function.IsFixedPt P hP.fixedPt :=
  hP.existsUnique_fixedPt.choose_spec.1

/-- Every fixed point of `P` equals `hP.fixedPt`. -/
theorem IsChainContraction.eq_fixedPt_of_isFixedPt {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) {y : X}
    (hy : Function.IsFixedPt P y) : y = hP.fixedPt :=
  hP.existsUnique_fixedPt.choose_spec.2 y hy

/-- `hP.fixedPt` belongs to `C.space j` at every level `j : ℕ`. -/
theorem IsChainContraction.fixedPt_mem_space {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (j : ℕ) :
    hP.fixedPt ∈ C.space j :=
  isFixedPt_mem_space hP hP.isFixedPt_fixedPt j

/-- `hP.fixedPt` belongs to the intersection `⋂ j, C.space j` of all levels of the chain. -/
theorem IsChainContraction.fixedPt_mem_iInter {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) :
    hP.fixedPt ∈ ⋂ j, C.space j :=
  Set.mem_iInter.mpr hP.fixedPt_mem_space

/-- Convergence of the iterates `hP.iteratePt (Nat.le_add_left j n) x` to `hP.fixedPt` in
`C.Level j` for every initial point `x : X` and every level `j : ℕ`. -/
theorem IsChainContraction.tendsto_iteratePt {X : Type*} [Nonempty X] {C : DecreasingChain X}
    {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate) (x : X) (j : ℕ) :
    Filter.Tendsto (fun n ↦ hP.iteratePt (Nat.le_add_left j n) x)
      Filter.atTop (nhds ⟨hP.fixedPt, hP.fixedPt_mem_space j⟩) := by
  obtain ⟨x_inf, hfix, hconv⟩ := exists_fixedPt_and_tendsto_of_seed hP x
  obtain ⟨hx, ht⟩ := hconv j
  rw [show (fun n ↦ hP.iteratePt (Nat.le_add_left j n) x) =
    fun n ↦ hP.iteratePt (Nat.le_add_right j n) x by ext n; simp [Nat.add_comm],
    ← show (⟨x_inf, hx⟩ : C.Level j) = ⟨hP.fixedPt, hP.fixedPt_mem_space j⟩ from
      DecreasingChain.Level.ext (hP.eq_fixedPt_of_isFixedPt hfix)]
  exact ht

/-- Quantitative error estimate at level `j` between the unique fixed point `hP.fixedPt` and the
`n`-th iterate `(P^[n]) x` (`j ≤ n`). -/
theorem IsChainContraction.dist_fixedPt_iterate_le {X : Type*} [Nonempty X]
    {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate)
    (x : X) {j n : ℕ} (hjn : j ≤ n) :
    dist (⟨hP.fixedPt, hP.fixedPt_mem_space j⟩ : C.Level j) (hP.iteratePt hjn x) ≤
      chainRateConst C rate * (∏ k ∈ Finset.Ico j n, C.scale (k + 1) * rate (k + 1)) *
        dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have htend_q :
      Filter.Tendsto (fun q ↦ hP.iteratePt (Nat.le_add_right j (p + q)) x)
        Filter.atTop (nhds ⟨hP.fixedPt, hP.fixedPt_mem_space j⟩) := by
    have h1 := (hP.tendsto_iteratePt x j).comp (tendsto_add_atTop_nat p)
    rwa [show ((fun n ↦ hP.iteratePt (Nat.le_add_left j n) x) ∘ fun a ↦ a + p) =
      fun q ↦ hP.iteratePt (Nat.le_add_right j (p + q)) x by
        ext q; change (P^[q + p + j]) x = (P^[j + (p + q)]) x
        rw [show q + p + j = j + (p + q) by omega]] at h1
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist htend_q)
    (Eventually.of_forall fun q ↦ dist_iteratePt_telescoping hP x j p q)

/-- Factorial convergence rate at level `0` when `C.scale (j + 1) = α` (`0 < α`) and
`rate (j + 1) = L / (j + 1)` (`0 ≤ L`). -/
theorem IsChainContraction.dist_fixedPt_iterate_factorial_le {X : Type*} [Nonempty X]
    {C : DecreasingChain X} {P : X → X} {rate : ℕ → ℝ} (hP : IsChainContraction C P rate)
    {α L : ℝ} (hscale : ∀ j, C.scale (j + 1) = α) (hrate : ∀ j, rate (j + 1) = L / (j + 1))
    (hα : 0 < α) (hL : 0 ≤ L) (x : X) (n : ℕ) :
    dist (⟨hP.fixedPt, hP.fixedPt_mem_space 0⟩ : C.Level 0) (hP.iteratePt (Nat.zero_le n) x) ≤
      Real.exp (α * L) * ((α * L) ^ n / (n.factorial : ℝ)) *
        dist (hP.iteratePt (Nat.zero_le 1) x) (hP.iteratePt le_rfl x) := by
  have hbase := hP.dist_fixedPt_iterate_le x (Nat.zero_le n)
  rw [Nat.Ico_zero_eq_range, show (∏ k ∈ Finset.range n, C.scale (k + 1) * rate (k + 1)) =
    ∏ k ∈ Finset.range n, α * (L / (k + 1)) from
      Finset.prod_congr rfl fun k _ ↦ by rw [hscale, hrate]] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (chainRateConst_factorial_le C hscale hrate hα hL n) dist_nonneg)

end FixedPoint

section SingleMetricChain

/-- A single-metric chain contraction on a metric space `X`: a decreasing sequence of closed sets
`H : ℕ → Set X` with `H 0 = Set.univ`, together with a self-map `T : X → X` mapping `H n` into
`H (n + 1)` that is `κ n`-Lipschitz on `H n` with `0 < κ n < 1`. -/
structure SingleMetricChainContraction {X : Type*} [MetricSpace X] (H : ℕ → Set X) (T : X → X)
    (κ : ℕ → ℝ) : Prop where
  /-- The top level `H 0` equals `Set.univ`. -/
  space_zero : H 0 = Set.univ
  /-- The closed sets shrink monotonically. -/
  antitone : Antitone H
  /-- Each level `H n` is closed in `X`. -/
  isClosed : ∀ n, IsClosed (H n)
  /-- Each step Lipschitz factor satisfies `0 < κ n < 1`. -/
  rate_bounds : ∀ n, 0 < κ n ∧ κ n < 1
  /-- Level-advancing invariance `T (H n) ⊆ H (n + 1)`. -/
  mapsTo : ∀ n, Set.MapsTo T (H n) (H (n + 1))
  /-- Level-wise contraction inequality on `H n`. -/
  dist_le : ∀ n, ∀ x ∈ H n, ∀ y ∈ H n, dist (T x) (T y) ≤ κ n * dist x y

/-- View a decreasing sequence of closed subsets `H n` of a complete metric space `X` with unit
scales as a `DecreasingChain X`. -/
def SingleMetricChainContraction.toDecreasingChain {X : Type*} [MetricSpace X] [CompleteSpace X]
    {H : ℕ → Set X} {T : X → X} {κ : ℕ → ℝ} (hT : SingleMetricChainContraction H T κ) :
    DecreasingChain X where
  space := H
  space_zero := hT.space_zero
  antitone := hT.antitone
  scale := fun _ ↦ 1
  scale_pos := fun _ ↦ zero_lt_one
  instMetric := fun _ ↦ inferInstance
  instComplete := fun n ↦ (hT.isClosed n).completeSpace_coe
  dist_le_scale_mul_dist := fun _ x y ↦ by change dist (x : X) y ≤ 1 * dist (x : X) y; simp

section

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {H : ℕ → Set X} {T : X → X}
  {κ : ℕ → ℝ} (hT : SingleMetricChainContraction H T κ)

/-- The associated chain has the original level sets. -/
@[simp]
theorem SingleMetricChainContraction.toDecreasingChain_space (j : ℕ) :
    hT.toDecreasingChain.space j = H j := by rfl

/-- The inclusions in the associated chain have unit scale. -/
@[simp]
theorem SingleMetricChainContraction.toDecreasingChain_scale (j : ℕ) :
    hT.toDecreasingChain.scale j = 1 := by rfl

/-- Each level of a single-metric chain carries the ambient distance. -/
theorem SingleMetricChainContraction.toDecreasingChain_dist {j : ℕ}
    (x y : hT.toDecreasingChain.Level j) : dist x y = dist x.val y.val := by rfl

end

/-- Every `SingleMetricChainContraction` induces an `IsChainContraction` on
`hT.toDecreasingChain` with capped rates `fun j ↦ min (κ (j - 1)) (κ 0)`. -/
theorem SingleMetricChainContraction.isChainContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] {H : ℕ → Set X} {T : X → X} {κ : ℕ → ℝ}
    (hT : SingleMetricChainContraction H T κ) :
    IsChainContraction hT.toDecreasingChain T (fun j ↦ min (κ (j - 1)) (κ 0)) where
  rate_pos := fun j ↦ lt_min (hT.rate_bounds j).1 (hT.rate_bounds 0).1
  mapsTo := hT.mapsTo
  dist_le := fun j x y ↦ by
    change dist (T x.val) (T y.val) ≤ min (κ j) (κ 0) * dist x.val y.val
    rw [min_mul_of_nonneg _ _ dist_nonneg]
    refine le_min (hT.dist_le j x.val x.property y.val y.property) (hT.dist_le 0 x.val ?_ y.val ?_)
    · rw [hT.space_zero]; exact Set.mem_univ _
    · rw [hT.space_zero]; exact Set.mem_univ _
  eventually_scale_mul_rate_le := by
    refine ⟨0, κ 0, (hT.rate_bounds 0).2, fun j _ ↦ ?_⟩
    change 1 * min (κ j) (κ 0) ≤ κ 0; rw [one_mul]; exact min_le_right _ _

/-- Existence and uniqueness of a fixed point `p ∈ ⋂ n, H n` for a single-metric chain contraction
on a nonempty complete metric space. -/
theorem existsUnique_fixedPt_of_singleMetricChain {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {H : ℕ → Set X} {T : X → X} {κ : ℕ → ℝ}
    (hT : SingleMetricChainContraction H T κ) :
    ∃! p : X, Function.IsFixedPt T p ∧ p ∈ ⋂ n, H n := by
  let hC := hT.isChainContraction
  refine ⟨hC.fixedPt, ⟨hC.isFixedPt_fixedPt, hC.fixedPt_mem_iInter⟩, ?_⟩
  rintro q ⟨hq, -⟩; exact hC.eq_fixedPt_of_isFixedPt hq

/-- Product contraction estimate `dist ((T^[n]) x) p ≤ (∏ k ∈ Finset.range n, κ k) * dist x p`
for any fixed point `p` of a single-metric chain contraction `T`. -/
theorem dist_iterate_fixedPt_le_of_singleMetricChain {X : Type*} [MetricSpace X]
    {H : ℕ → Set X} {T : X → X} {κ : ℕ → ℝ} (hT : SingleMetricChainContraction H T κ)
    {p : X} (hp : Function.IsFixedPt T p) (x : X) (n : ℕ) :
    dist ((T^[n]) x) p ≤ (∏ k ∈ Finset.range n, κ k) * dist x p := by
  have hx_mem : ∀ k : ℕ, (T^[k]) x ∈ H k := fun k ↦ by
    induction k with
    | zero => rw [hT.space_zero]; exact Set.mem_univ x
    | succ k ih => rw [Function.iterate_succ_apply']; exact hT.mapsTo k ih
  have hp_mem : ∀ k : ℕ, p ∈ H k := fun k ↦ by
    induction k with
    | zero => rw [hT.space_zero]; exact Set.mem_univ p
    | succ k ih => rw [← hp.eq]; exact hT.mapsTo k ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.prod_range_succ, mul_comm _ (κ n), mul_assoc]
    conv_lhs => rw [← hp.eq]
    exact (hT.dist_le n ((T^[n]) x) (hx_mem n) p (hp_mem n)).trans
      (mul_le_mul_of_nonneg_left ih (hT.rate_bounds n).1.le)

end SingleMetricChain

section Witness

/-- Concrete non-degenerate decreasing chain on `ℝ` given by `H 0 = Set.univ` and
`H (j + 1) = [-1 / (j + 1)!, 1 / (j + 1)!]` with unit inclusion scales. -/
noncomputable def factorialIntervalChain : DecreasingChain ℝ where
  space
    | 0 => Set.univ
    | j + 1 => Set.Icc (-(1 / ((j + 1).factorial : ℝ))) (1 / ((j + 1).factorial : ℝ))
  space_zero := rfl
  antitone := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    cases j with
    | zero => intro x _; exact Set.mem_univ x
    | succ j =>
      intro x hx; rw [Set.mem_Icc] at hx ⊢
      have hpos : 1 / ((j + 2).factorial : ℝ) ≤ 1 / ((j + 1).factorial : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      exact ⟨(neg_le_neg hpos).trans hx.1, hx.2.trans hpos⟩
  scale := fun _ ↦ 1
  scale_pos := fun _ ↦ zero_lt_one
  instMetric := fun _ ↦ inferInstance
  instComplete := fun j ↦ by
    cases j with
    | zero => exact isClosed_univ.completeSpace_coe
    | succ j => exact isClosed_Icc.completeSpace_coe
  dist_le_scale_mul_dist := fun _ x y ↦ by change dist (x : ℝ) y ≤ 1 * dist (x : ℝ) y; simp

/-- Nonlinear smooth self-map `x ↦ x ^ 2 / (2 * (1 + x ^ 2))` on `ℝ`, contracting the factorial
interval chain `factorialIntervalChain` with factorial rates `1 / j!`. -/
noncomputable def rationalQuadraticContraction (x : ℝ) : ℝ :=
  x ^ 2 / (2 * (1 + x ^ 2))

/-- Step rate sequence `j ↦ 1 / (j - 1)!` (with `rate (j + 1) = 1 / j!`) for
`rationalQuadraticContraction` on `factorialIntervalChain`. -/
noncomputable def factorialIntervalRate (j : ℕ) : ℝ :=
  1 / ((j - 1).factorial : ℝ)

/-- The positive levels of the factorial chain are closed intervals. -/
@[simp]
theorem factorialIntervalChain_space_succ (j : ℕ) :
    factorialIntervalChain.space (j + 1) =
      Set.Icc (-(1 / ((j + 1).factorial : ℝ))) (1 / ((j + 1).factorial : ℝ)) := by rfl

/-- The factorial chain has unit inclusion scales. -/
@[simp]
theorem factorialIntervalChain_scale (j : ℕ) : factorialIntervalChain.scale j = 1 := by rfl

/-- On each factorial interval the metric is the ordinary real distance. -/
theorem factorialIntervalChain_dist {j : ℕ} (x y : factorialIntervalChain.Level j) :
    dist x y = dist x.val y.val := by rfl

/-- Evaluation of the rational quadratic map. -/
theorem rationalQuadraticContraction_apply (x : ℝ) :
    rationalQuadraticContraction x = x ^ 2 / (2 * (1 + x ^ 2)) := by rfl

/-- Evaluation of the factorial rate, including the zeroth index. -/
theorem factorialIntervalRate_apply (j : ℕ) :
    factorialIntervalRate j = 1 / ((j - 1).factorial : ℝ) := by rfl

private lemma rationalQuadraticContraction_sub (x y : ℝ) :
    rationalQuadraticContraction x - rationalQuadraticContraction y =
      (x - y) * (x + y) / (2 * (1 + x ^ 2) * (1 + y ^ 2)) := by
  dsimp [rationalQuadraticContraction]
  have hx : 0 < 2 * (1 + x ^ 2) := by positivity
  have hy : 0 < 2 * (1 + y ^ 2) := by positivity
  have hxy : 0 < 2 * (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  field_simp; ring

private lemma rationalQuadraticContraction_mem_succ (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(1 / ((j + 1).factorial : ℝ))) (1 / ((j + 1).factorial : ℝ))) :
    rationalQuadraticContraction x ∈
      Set.Icc (-(1 / ((j + 2).factorial : ℝ))) (1 / ((j + 2).factorial : ℝ)) := by
  rw [Set.mem_Icc] at hx ⊢
  have hfac1 : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < ((j + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnonneg : 0 ≤ rationalQuadraticContraction x := by
    dsimp [rationalQuadraticContraction]; positivity
  refine ⟨(neg_nonpos.mpr (by positivity)).trans hnonneg, ?_⟩
  have habs : |x| ≤ 1 / ((j + 1).factorial : ℝ) := abs_le.mpr hx
  have hsq : x ^ 2 ≤ (1 / ((j + 1).factorial : ℝ)) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  have hval_le : rationalQuadraticContraction x ≤ x ^ 2 / 2 := by
    dsimp [rationalQuadraticContraction]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg x]
  have hfac_cmp : ((j + 2).factorial : ℝ) ≤ 2 * ((j + 1).factorial : ℝ) ^ 2 := by
    exact_mod_cast (show (j + 2).factorial ≤ 2 * (j + 1).factorial ^ 2 by
      rw [Nat.factorial_succ, sq]
      have h1 : j + 2 ≤ 2 * (j + 1) := by omega
      have h2 : j + 1 ≤ (j + 1).factorial := Nat.self_le_factorial (j + 1)
      nlinarith)
  refine hval_le.trans ?_
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hfac2]
  have hsq_mul : x ^ 2 * ((j + 1).factorial : ℝ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg ((j + 1).factorial : ℝ))
    have hne : ((j + 1).factorial : ℝ) ≠ 0 := hfac1.ne'
    have hone : (1 / ((j + 1).factorial : ℝ)) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 = 1 := by field_simp
    linarith
  nlinarith [sq_nonneg x]

private lemma rationalQuadraticContraction_dist_succ (j : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (-(1 / ((j + 1).factorial : ℝ))) (1 / ((j + 1).factorial : ℝ)))
    (hy : y ∈ Set.Icc (-(1 / ((j + 1).factorial : ℝ))) (1 / ((j + 1).factorial : ℝ))) :
    |rationalQuadraticContraction x - rationalQuadraticContraction y| ≤
      (1 / ((j + 1).factorial : ℝ)) * |x - y| := by
  rw [rationalQuadraticContraction_sub, abs_div, abs_mul]
  have hden_pos : 0 < 2 * (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  rw [abs_of_pos hden_pos]
  have hsum_abs : |x + y| ≤ 2 / ((j + 1).factorial : ℝ) := by
    have h1 := abs_add_le x y
    have hx_abs := abs_le.mpr (Set.mem_Icc.mp hx)
    have hy_abs := abs_le.mpr (Set.mem_Icc.mp hy)
    linarith [show 1 / ((j + 1).factorial : ℝ) + 1 / ((j + 1).factorial : ℝ) =
      2 / ((j + 1).factorial : ℝ) by ring]
  have hden_ge : (2 : ℝ) ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hquot : |x + y| / (2 * (1 + x ^ 2) * (1 + y ^ 2)) ≤ 1 / ((j + 1).factorial : ℝ) :=
    (div_le_div₀ (by positivity) hsum_abs (by norm_num) hden_ge).trans_eq (by ring)
  calc
    |x - y| * |x + y| / (2 * (1 + x ^ 2) * (1 + y ^ 2))
        = (|x + y| / (2 * (1 + x ^ 2) * (1 + y ^ 2))) * |x - y| := by ring
    _ ≤ (1 / ((j + 1).factorial : ℝ)) * |x - y| :=
      mul_le_mul_of_nonneg_right hquot (abs_nonneg _)

/-- Non-degenerate intended-domain witness: `rationalQuadraticContraction` is a chain contraction
along `factorialIntervalChain` with factorial rates `factorialIntervalRate`. -/
theorem isChainContraction_rationalQuadraticContraction :
    IsChainContraction factorialIntervalChain rationalQuadraticContraction
      factorialIntervalRate where
  rate_pos := fun j ↦ by dsimp [factorialIntervalRate]; positivity
  mapsTo := fun j x hx ↦ by
    cases j with
    | zero =>
      change rationalQuadraticContraction x ∈
        Set.Icc (-(1 / ((1 : ℕ).factorial : ℝ))) (1 / ((1 : ℕ).factorial : ℝ))
      rw [Set.mem_Icc]; dsimp [rationalQuadraticContraction]
      have hden : 0 < 2 * (1 + x ^ 2) := by positivity
      exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg x]),
        (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg x])⟩
    | succ j => exact rationalQuadraticContraction_mem_succ j hx
  dist_le := fun j x y ↦ by
    change |rationalQuadraticContraction x.val - rationalQuadraticContraction y.val| ≤
      factorialIntervalRate (j + 1) * |x.val - y.val|
    cases j with
    | zero =>
      rw [rationalQuadraticContraction_sub, abs_div, abs_mul]
      have hden_pos : 0 < 2 * (1 + x.val ^ 2) * (1 + y.val ^ 2) := by positivity
      rw [abs_of_pos hden_pos]
      dsimp [factorialIntervalRate]; rw [div_le_iff₀ hden_pos]
      have hsum : |x.val + y.val| ≤ |x.val| + |y.val| := abs_add_le x.val y.val
      have hx_b : 2 * |x.val| ≤ 1 + x.val ^ 2 := by
        nlinarith [sq_nonneg (|x.val| - 1), sq_abs x.val]
      have hy_b : 2 * |y.val| ≤ 1 + y.val ^ 2 := by
        nlinarith [sq_nonneg (|y.val| - 1), sq_abs y.val]
      have hxy_b : |x.val + y.val| ≤ 2 * (1 + x.val ^ 2) * (1 + y.val ^ 2) := by
        nlinarith [sq_nonneg x.val, sq_nonneg y.val]
      calc
        |x.val - y.val| * |x.val + y.val| ≤
          |x.val - y.val| * (2 * (1 + x.val ^ 2) * (1 + y.val ^ 2)) :=
          mul_le_mul_of_nonneg_left hxy_b (abs_nonneg _)
        _ = 1 / ((0 : ℕ).factorial : ℝ) * |x.val - y.val| * (2 * (1 + x.val ^ 2) * (1 +
          y.val ^ 2)) := by
          simp
    | succ j =>
      dsimp [factorialIntervalRate]
      exact rationalQuadraticContraction_dist_succ j x.property y.property
  eventually_scale_mul_rate_le := by
    refine ⟨2, 1 / 2, by norm_num, fun j hj ↦ ?_⟩
    change (1 : ℝ) * factorialIntervalRate (j + 1) ≤ 1 / 2
    dsimp [factorialIntervalRate]; simp only [one_mul]
    exact one_div_le_one_div_of_le (by norm_num) (Nat.cast_le.mpr (Nat.factorial_le hj))

/-- The unique fixed point of `rationalQuadraticContraction` is `0`. -/
theorem fixedPt_rationalQuadraticContraction_eq_zero :
    isChainContraction_rationalQuadraticContraction.fixedPt = 0 := by
  symm
  refine isChainContraction_rationalQuadraticContraction.eq_fixedPt_of_isFixedPt ?_
  simp [Function.IsFixedPt, rationalQuadraticContraction]

end Witness

end PaperLib.Metric
