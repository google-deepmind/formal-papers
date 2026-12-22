module

public import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Segment Condition and Global Smooth Density in `W^{k,p}(Ω)`

An open subset `Ω` of a finite-dimensional real inner product space `E` satisfies the
**segment condition** (`Set.SatisfiesSegmentCondition`) if every boundary point `x ∈ frontier Ω`
has an open neighborhood `U` and a nonzero vector `y` such that `z + t • y ∈ Ω` for every
`z ∈ closure Ω ∩ U` and every `t ∈ (0, 1)` (Adams--Fournier, *Sobolev Spaces*, 2nd ed., §3.21).

Building on `TauCeti.Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift`, this module
proves Adams--Fournier's Theorem 3.22
(`TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition` and its first-order
specialization `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition`):
for every open set `Ω ⊆ E` (bounded or unbounded) satisfying the segment condition, every order `k`,
and every `1 ≤ p < ∞`, the restrictions to `Ω` of whole-space test functions `C_c^∞(E)` are dense
in `W^{k,p}(Ω)` in the full Sobolev norm.

We also prove that the strict epigraph `{z | φ z.snd < z.fst}` and strict hypograph
`{z | z.fst < φ z.snd}` of any continuous function `φ` satisfy the segment condition globally
(witnessed by the upward/downward unit normal), and that the punctured real line `ℝ \ {0}` fails
the segment condition.

## Main declarations

* `Set.SatisfiesSegmentCondition`, `Set.satisfiesSegmentCondition_def`,
  `Set.satisfiesSegmentCondition_iff`: the segment condition of Adams--Fournier §3.21.
* `Set.satisfiesSegmentCondition_epigraph`, `Set.satisfiesSegmentCondition_hypograph`:
  epigraphs and hypographs of continuous functions on `E₁` satisfy the segment condition.
* `Set.not_satisfiesSegmentCondition_compl_singleton_real`: `ℝ \ {0}` fails the segment condition.
* `TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition`:
  Adams--Fournier Theorem 3.22 for all orders `k : ℕ` and `1 ≤ p < ∞` on arbitrary (possibly
  unbounded) open sets satisfying the segment condition.
* `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition`:
  the first-order `W^{1,p}(Ω)` specialization.

## References

* Pekka Koskela, Zheng Zhu, *Sobolev extensions over Cantor-cuspidal graphs*, arXiv:2312.09497
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold Pointwise Topology

/-! ### The segment condition -/

namespace Set

section SegmentConditionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open set `Ω ⊆ E` satisfies the **segment condition** (Adams--Fournier §3.21) if every
boundary point `x ∈ frontier Ω` admits an open neighborhood `U` and a nonzero vector `y ∈ E`
such that `z + t • y ∈ Ω` for every `z ∈ closure Ω ∩ U` and every `t ∈ Ioo (0 : ℝ) 1`. -/
def SatisfiesSegmentCondition (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ y : E, y ≠ 0 ∧ ∀ z ∈ closure Ω ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω

/-- Definitional unfolding of `Set.SatisfiesSegmentCondition`. -/
theorem satisfiesSegmentCondition_def (Ω : Set E) :
    Ω.SatisfiesSegmentCondition =
      (∀ x ∈ frontier Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ y : E, y ≠ 0 ∧ ∀ z ∈ closure Ω ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω) := by
  rfl

/-- Pointwise characterization of `Set.SatisfiesSegmentCondition`. -/
@[simp, grind =]
theorem satisfiesSegmentCondition_iff (Ω : Set E) :
    Ω.SatisfiesSegmentCondition ↔
      ∀ x ∈ frontier Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ y : E, y ≠ 0 ∧ ∀ z ∈ closure Ω ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω :=
  Iff.rfl

/-- The whole space satisfies the segment condition vacuously (its frontier is empty). -/
theorem satisfiesSegmentCondition_univ : (univ : Set E).SatisfiesSegmentCondition := by
  intro x hx
  simp at hx

/-- The strict epigraph `{p : E₁ × ℝ | φ p.1 < p.2}` of any continuous function `φ : E₁ → ℝ`
satisfies the segment condition globally with shift vector `(0, 1)`. -/
theorem satisfiesSegmentCondition_epigraph {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {φ : E₁ → ℝ} (hφ : Continuous φ) :
    ({p : WithLp 2 (E₁ × ℝ) | φ (WithLp.ofLp p).1 < (WithLp.ofLp p).2}).SatisfiesSegmentCondition
      := by
  set Ω : Set (WithLp 2 (E₁ × ℝ)) := {p | φ (WithLp.ofLp p).1 < (WithLp.ofLp p).2}
  have hcl : closure Ω ⊆ {p | φ (WithLp.ofLp p).1 ≤ (WithLp.ofLp p).2} :=
    closure_minimal (fun p (hp : φ (WithLp.ofLp p).1 < (WithLp.ofLp p).2) ↦ le_of_lt hp)
      (isClosed_le (hφ.comp (WithLp.prod_continuous_ofLp 2 E₁ ℝ).fst)
        (WithLp.prod_continuous_ofLp 2 E₁ ℝ).snd)
  intro x _
  refine ⟨univ, isOpen_univ, mem_univ x, WithLp.toLp 2 (0, 1), ?_, fun z hz t ht ↦ ?_⟩
  · intro h0
    have := congrArg (fun p : WithLp 2 (E₁ × ℝ) ↦ (WithLp.ofLp p).2) h0
    simp at this
  · have hzle : φ (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2 := hcl hz.1
    change φ ((WithLp.ofLp z).1 + t • (0 : E₁)) < (WithLp.ofLp z).2 + t • (1 : ℝ)
    simp only [smul_zero, add_zero, smul_eq_mul, mul_one]
    linarith [ht.1]

/-- The strict hypograph `{p : E₁ × ℝ | p.2 < φ p.1}` of any continuous function `φ : E₁ → ℝ`
satisfies the segment condition globally with shift vector `(0, -1)`. -/
theorem satisfiesSegmentCondition_hypograph {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {φ : E₁ → ℝ} (hφ : Continuous φ) :
    ({p : WithLp 2 (E₁ × ℝ) | (WithLp.ofLp p).2 < φ (WithLp.ofLp p).1}).SatisfiesSegmentCondition
      := by
  set Ω : Set (WithLp 2 (E₁ × ℝ)) := {p | (WithLp.ofLp p).2 < φ (WithLp.ofLp p).1}
  have hcl : closure Ω ⊆ {p | (WithLp.ofLp p).2 ≤ φ (WithLp.ofLp p).1} :=
    closure_minimal (fun p (hp : (WithLp.ofLp p).2 < φ (WithLp.ofLp p).1) ↦ le_of_lt hp)
      (isClosed_le (WithLp.prod_continuous_ofLp 2 E₁ ℝ).snd
        (hφ.comp (WithLp.prod_continuous_ofLp 2 E₁ ℝ).fst))
  intro x _
  refine ⟨univ, isOpen_univ, mem_univ x, WithLp.toLp 2 (0, -1), ?_, fun z hz t ht ↦ ?_⟩
  · intro h0
    have := congrArg (fun p : WithLp 2 (E₁ × ℝ) ↦ (WithLp.ofLp p).2) h0
    simp at this
  · have hzle : (WithLp.ofLp z).2 ≤ φ (WithLp.ofLp z).1 := hcl hz.1
    change (WithLp.ofLp z).2 + t • (-1 : ℝ) < φ ((WithLp.ofLp z).1 + t • (0 : E₁))
    simp only [smul_zero, add_zero, smul_eq_mul, mul_neg, mul_one]
    linarith [ht.1]

/-- Negative sharpness witness: the punctured line `ℝ \ {0}` fails the segment condition at `0`,
since any small positive multiple of a nonzero `y` sends `-t • y ∈ U` to `0 ∉ ℝ \ {0}`. -/
theorem not_satisfiesSegmentCondition_compl_singleton_real :
    ¬ ({(0 : ℝ)}ᶜ : Set ℝ).SatisfiesSegmentCondition := by
  intro h
  have hcl : closure ({(0 : ℝ)}ᶜ : Set ℝ) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      rw [Metric.mem_closure_iff]
      intro r hr
      exact ⟨r / 2, by simp [ne_of_gt (half_pos hr)], by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hr)]; linarith⟩
    · exact subset_closure hx
  have h0 : (0 : ℝ) ∈ frontier ({(0 : ℝ)}ᶜ : Set ℝ) := by
    refine ⟨hcl ▸ mem_univ 0, fun hmem ↦ ?_⟩
    exact (interior_subset hmem : (0 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ)) rfl
  obtain ⟨U, hUo, h0U, y, hy0, hseg⟩ := h 0 h0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let t : ℝ := min (1 / 2) (ε / (2 * |y|))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hty_lt : t * |y| < ε := by
    have h1 : t ≤ ε / (2 * |y|) := min_le_right _ _
    have hy_pos : 0 < |y| := abs_pos.mpr hy0
    calc t * |y| ≤ (ε / (2 * |y|)) * |y| := mul_le_mul_of_nonneg_right h1 hy_pos.le
      _ = ε / 2 := by field_simp [hy_pos.ne']
      _ < ε := half_lt_self hε
  have hzU : -(t • y) ∈ U := hεU (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, Real.norm_eq_abs]
    exact hty_lt)
  have hmem := hseg (-(t • y)) ⟨hcl ▸ mem_univ _, hzU⟩ t ⟨ht_pos, ht_lt⟩
  simp at hmem

end SegmentConditionDefs

end Set

/-! ### Adams--Fournier Theorem 3.22: global smooth density under the segment condition -/

section SegmentDensity

open TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (mu Ω p) in
/-- The closed submodule of `W^{k,p}(Ω)` generated by restrictions of whole-space test functions. -/
private abbrev segTestClosure (k : ℕ) : Submodule ℝ (Wkp mu Ω p k) :=
  (LinearMap.range ((Wkp.restrictL (le_top : Ω ≤ ⊤) k).toLinearMap ∘ₗ
    Wkp.ofTestFunctionₗ (mu := mu) (p := p) k)).topologicalClosure

private theorem mem_segTestClosure_iff {k : ℕ} {u : Wkp mu Ω p k} :
    u ∈ segTestClosure mu Ω p k ↔ u ∈ closure (range fun psi : 𝓓((⊤ : Opens E), ℝ) ↦
      Wkp.restrictL (le_top : Ω ≤ ⊤) k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k psi)) := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  rfl

/-- An interior piece supported in a compact subset of `Ω` belongs to `segTestClosure`. -/
private theorem mem_segTestClosure_of_compact_subset (hp : p ≠ (∞ : ℝ≥0∞)) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) (w : Wkp mu Ω p k)
    (hw : ∀ᵐ x ∂mu.restrict Ω, x ∉ K → Wkp.value k w x = 0) :
    w ∈ segTestClosure mu Ω p k := by
  rw [mem_segTestClosure_iff]
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  let r : ℕ → ℝ := fun j ↦ δ / 2 * (1 / ((j : ℝ) + 1))
  have hr : ∀ j, 0 < r j := fun j ↦ by positivity
  have hrδ : ∀ j, 2 * r j ≤ δ := fun j ↦ by
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h2 : δ / 2 * (1 / ((j : ℝ) + 1)) ≤ δ / 2 := mul_le_of_le_one_right (by positivity) h1
    dsimp only [r]
    linarith
  let phi : ℕ → ContDiffBump (0 : E) := fun j ↦
    ⟨r j / 2, r j, by linarith [hr j], half_lt_self (hr j)⟩
  have hphi : Tendsto (fun j ↦ (phi j).rOut) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := δ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [mul_zero] at h
  refine Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift hp hK hphi
    (tendsto_const_nhds (x := (0 : E))) (fun j x _ ↦ ?_) k w hw
  rw [add_zero]
  by_cases hdis : Disjoint (closedBall x (phi j).rOut) K
  · exact Or.inr hdis
  left
  obtain ⟨y, hyB, hyK⟩ := not_disjoint_iff.1 hdis
  intro z hz
  exact hδΩ (mem_cthickening_of_dist_le z y δ K hyK (by
    have htri := dist_triangle z x y
    rw [mem_closedBall] at hyB hz
    rw [dist_comm] at hyB
    have hrj := hrδ j
    dsimp only [phi] at hyB hz
    linarith))

/-- A boundary piece supported inside a segment-condition ball `ball x₀ δ` (with
`closedBall x₀ (2 * δ) ⊆ U`) belongs to `segTestClosure`. -/
private theorem mem_segTestClosure_of_segment_ball (hp : p ≠ (∞ : ℝ≥0∞))
    {x₀ : E} {δ : ℝ} (hδ : 0 < δ) {U : Set E} (hUball : closedBall x₀ (2 * δ) ⊆ U)
    {y : E} (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ ball x₀ δ)
    (k : ℕ) (w : Wkp mu Ω p k)
    (hw : ∀ᵐ x ∂mu.restrict Ω, x ∉ K → Wkp.value k w x = 0) :
    w ∈ segTestClosure mu Ω p k := by
  rw [mem_segTestClosure_iff]
  let L : Set E := closedBall x₀ (3 / 2 * δ)
  have hLU : L ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hUball
  have hLc : IsCompact (closure (Ω : Set E) ∩ L) :=
    (isCompact_closedBall x₀ (3 / 2 * δ)).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) inter_subset_right
  -- Choose shift parameter `t j = c / (j + 2)` with `t j * ‖y‖ ≤ δ / 4` and `t j ∈ (0, 1)`.
  let c : ℝ := min 1 (δ / (4 * (‖y‖ + 1)))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_y : c * ‖y‖ ≤ δ / 4 := by
    have h1 : c ≤ δ / (4 * (‖y‖ + 1)) := min_le_right _ _
    have h2 : 0 < ‖y‖ + 1 := by positivity
    calc c * ‖y‖ ≤ (δ / (4 * (‖y‖ + 1))) * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
      _ ≤ (δ / (4 * (‖y‖ + 1))) * (‖y‖ + 1) := by gcongr; linarith
      _ = δ / 4 := by field_simp [h2.ne']
  let t : ℕ → ℝ := fun j ↦ c / ((j : ℝ) + 2)
  have ht_pos : ∀ j, 0 < t j := fun j ↦ div_pos hc_pos (by positivity)
  have ht_lt_one : ∀ j, t j < 1 := fun j ↦ by
    dsimp only [t]
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have ht_y : ∀ j, t j * ‖y‖ ≤ δ / 4 := fun j ↦ by
    have hj : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have htj : t j ≤ c := div_le_self hc_pos.le hj
    exact (mul_le_mul_of_nonneg_right htj (norm_nonneg y)).trans hc_y
  have hshift : Tendsto (fun j ↦ t j • y) atTop (𝓝 0) := by
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t, div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul h1
    simpa using ht0.smul_const y
  -- For each `j`, `C j = (closure Ω ∩ L) + {t j • y}` is compact inside `Ω`, so it has a positive
  -- closed thickening inside `Ω`.
  have hthick : ∀ j : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ δ / 4 ∧ r ≤ 1 / ((j : ℝ) + 1) ∧
      cthickening r ((· + t j • y) '' (closure (Ω : Set E) ∩ L)) ⊆ Ω := by
    intro j
    have hCj_comp : IsCompact ((· + t j • y) '' (closure (Ω : Set E) ∩ L)) :=
      hLc.image (continuous_id.add continuous_const)
    have hCj_sub : (· + t j • y) '' (closure (Ω : Set E) ∩ L) ⊆ Ω := by
      rintro _ ⟨z, ⟨hzcl, hzL⟩, rfl⟩
      exact hseg z ⟨hzcl, hLU hzL⟩ (t j) ⟨ht_pos j, ht_lt_one j⟩
    obtain ⟨η, hη_pos, hη_sub⟩ := hCj_comp.exists_cthickening_subset_open Ω.isOpen hCj_sub
    let r : ℝ := min η (min (δ / 4) (1 / ((j : ℝ) + 1)))
    refine ⟨r, lt_min hη_pos (lt_min (by positivity) (by positivity)),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _),
      (cthickening_mono (min_le_left _ _) _).trans hη_sub⟩
  choose r hr_pos hr_δ hr_inv hr_sub using hthick
  let phi : ℕ → ContDiffBump (0 : E) := fun j ↦
    ⟨r j / 2, r j, by linarith [hr_pos j], half_lt_self (hr_pos j)⟩
  have hphi : Tendsto (fun j ↦ (phi j).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hr_pos j).le) hr_inv tendsto_one_div_add_atTop_nhds_zero_nat
  refine Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift hp hK hphi hshift
    (fun j x hx ↦ ?_) k w hw
  by_cases hdis : Disjoint (closedBall (x + t j • y) (phi j).rOut) K
  · exact Or.inr hdis
  left
  obtain ⟨v, hvB, hvK⟩ := not_disjoint_iff.1 hdis
  have hvx₀ : dist v x₀ < δ := mem_ball.mp (hKB hvK)
  have hxv : dist x v ≤ t j * ‖y‖ + r j := by
    have h1 : dist x (x + t j • y) = t j * ‖y‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ht_pos j)]
    have h2 : dist (x + t j • y) v ≤ r j := by
      simpa [phi, dist_comm] using mem_closedBall.mp hvB
    linarith [dist_triangle x (x + t j • y) v]
  have hxL : x ∈ L := by
    rw [mem_closedBall]
    have htri := dist_triangle x v x₀
    have hty := ht_y j
    have hrj := hr_δ j
    linarith
  have hxC : x + t j • y ∈ (· + t j • y) '' (closure (Ω : Set E) ∩ L) :=
    ⟨x, ⟨subset_closure hx, hxL⟩, rfl⟩
  intro z hz
  exact hr_sub j (mem_cthickening_of_dist_le z (x + t j • y) (r j) _ hxC
    (by simpa [phi] using mem_closedBall.mp hz))

/-- A compactly supported element of `W^{k,p}(Ω)` on an open set satisfying the segment condition
lies in `segTestClosure`. -/
private theorem mem_segTestClosure_of_compactSupport (hp : p ≠ (∞ : ℝ≥0∞))
    (hseg : (Ω : Set E).SatisfiesSegmentCondition) {K₀ : Set E} (hK₀ : IsCompact K₀)
    (k : ℕ) (u : Wkp mu Ω p k)
    (hu : ∀ᵐ x ∂mu.restrict Ω, x ∉ K₀ → Wkp.value k u x = 0) :
    u ∈ segTestClosure mu Ω p k := by
  classical
  -- Cover the compact set `K₀ ∩ frontier Ω` by finitely many segment-condition balls.
  have hF_comp : IsCompact (K₀ ∩ frontier (Ω : Set E)) :=
    hK₀.of_isClosed_subset (hK₀.isClosed.inter isClosed_frontier) inter_subset_left
  have hcover_pt : ∀ x ∈ K₀ ∩ frontier (Ω : Set E),
      ∃ (δ : ℝ) (U : Set E) (y : E),
        0 < δ ∧ closedBall x (2 * δ) ⊆ U ∧
        ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω := by
    intro x hx
    obtain ⟨U, hUo, hxU, y, _, hxy⟩ := hseg x hx.2
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hUo x hxU
    refine ⟨r / 3, U, y, by positivity, ?_, hxy⟩
    exact (closedBall_subset_ball (by linarith)).trans hrU
  choose! δ U y hδ_pos hUball hy_seg using hcover_pt
  obtain ⟨t, ht_sub, ht_cov⟩ := hF_comp.elim_nhds_subcover (fun x ↦ ball x (δ x))
    (fun x hx ↦ ball_mem_nhds x (hδ_pos x hx))
  -- Build a bounded open cover of the compact set `S := K₀ ∩ closure Ω`:
  -- `V none = Ω ∩ ball 0 R` (interior piece) and `V (some x) = ball x (δ x)` for `x ∈ t`.
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall (0 : E)
  have hK₀_ball : K₀ ⊆ ball (0 : E) (max R 0 + 1) :=
    hR.trans (closedBall_subset_ball (by linarith [le_max_left R 0]))
  let S : Set E := K₀ ∩ closure (Ω : Set E)
  have hS_closed : IsClosed S := hK₀.isClosed.inter isClosed_closure
  let V : Option t → Set E := fun i ↦
    i.elim ((Ω : Set E) ∩ ball (0 : E) (max R 0 + 1)) fun x ↦ ball (x : E) (δ x)
  have hVo : ∀ i, IsOpen (V i) := by
    rintro (_ | x)
    · exact Ω.isOpen.inter isOpen_ball
    · exact isOpen_ball
  have hVb : ∀ i, Bornology.IsBounded (V i) := by
    rintro (_ | x)
    · exact isBounded_ball.subset inter_subset_right
    · exact isBounded_ball
  have hVc : S ⊆ ⋃ i, V i := by
    intro z hz
    by_cases hzΩ : z ∈ (Ω : Set E)
    · exact mem_iUnion.mpr ⟨none, ⟨hzΩ, hK₀_ball hz.1⟩⟩
    · have hzF : z ∈ K₀ ∩ frontier (Ω : Set E) :=
        ⟨hz.1, hz.2, by rwa [Ω.isOpen.interior_eq]⟩
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht_cov hzF)
      exact mem_iUnion.mpr ⟨some ⟨x, hxt⟩, hzx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hS_closed V hVo hVc
  have hρ_cont : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i ↦ (ρ i).contMDiff.contDiff
  have hρ_cpt : ∀ i, HasCompactSupport (ρ i) := fun i ↦
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hVb i).subset (hρ i))
  -- Split `u` into pieces `w i = ρ i * u`.
  have hpiece : ∀ i : Option t, ∃ w : Wkp mu Ω p k,
      (Wkp.value k w : E → ℝ) =ᵐ[mu.restrict Ω] fun z ↦ ρ i z * Wkp.value k u z :=
    fun i ↦ Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k (hρ_cont i) (hρ_cpt i) u
  choose w hw using hpiece
  have hvanish : ∀ i : Option t,
      ∀ᵐ z ∂mu.restrict Ω, z ∉ tsupport (ρ i) → Wkp.value k (w i) z = 0 := fun i ↦ by
    filter_upwards [hw i] with z hz hzK
    rw [hz, image_eq_zero_of_notMem_tsupport hzK, zero_mul]
  -- Check `u = ∑ i, w i`.
  have hsum_eq : u = ∑ i : Option t, w i := by
    refine Wkp.ext k (Lp.ext ?_)
    have hval_sum : (Wkp.value k (∑ i : Option t, w i) : E → ℝ) =ᵐ[mu.restrict Ω]
        fun z ↦ ∑ i : Option t, Wkp.value k (w i) z :=
      Wkp.value_finsetSum_ae k (Finset.univ : Finset (Option t)) w
    have hval_all : ∀ᵐ z ∂mu.restrict Ω,
        ∀ i : Option t, Wkp.value k (w i) z = ρ i z * Wkp.value k u z :=
      ae_all_iff.mpr hw
    filter_upwards [hval_sum, hval_all, hu, ae_restrict_mem Ω.isOpen.measurableSet] with
      z hzsum hzw hzu hzΩ
    rw [hzsum]
    have hsum_z : ∑ i : Option t, Wkp.value k (w i) z =
        (∑ i : Option t, ρ i z) * Wkp.value k u z := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ hzw i
    rw [hsum_z]
    by_cases hzK₀ : z ∈ K₀
    · have hzS : z ∈ S := ⟨hzK₀, subset_closure hzΩ⟩
      have h1 : ∑ i : Option t, ρ i z = 1 := by
        simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hzS
      rw [h1, one_mul]
    · rw [hzu hzK₀, mul_zero]
  rw [hsum_eq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  cases i with
  | none =>
    exact mem_segTestClosure_of_compact_subset hp (hρ_cpt none)
      ((hρ none).trans inter_subset_left) k (w none) (hvanish none)
  | some x =>
    have hxF : (x : E) ∈ K₀ ∩ frontier (Ω : Set E) := ht_sub x x.property
    exact mem_segTestClosure_of_segment_ball hp (hδ_pos x hxF) (hUball x hxF) (hy_seg x hxF)
      (hρ_cpt (some x)) (hρ (some x)) k (w (some x)) (hvanish (some x))

/-- Smooth cutoff equal to `1` on `closedBall 0 (n + 1)` and vanishing outside
`ball 0 (2 * (n + 1))`. -/
private def segTruncCutoff (n : ℕ) : E → ℝ :=
  fun x ↦ (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)) (((n : ℝ) + 1)⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_segTruncCutoff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (segTruncCutoff (E := E) n) :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).contDiff.comp (contDiff_const_smul _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_segTruncCutoff (n : ℕ) :
    HasCompactSupport (segTruncCutoff (E := E) n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    le_inv_mul_iff₀ hn]
  have hx' : 2 * ((n : ℝ) + 1) < ‖x‖ := by
    simpa [mem_closedBall_zero_iff, not_le] using hx
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem segTruncCutoff_eq_one_of_norm_lt {n : ℕ} {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    segTruncCutoff n x = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn, mul_one]
  exact hx.le

omit [MeasurableSpace E] [BorelSpace E] in
private theorem segTruncCutoff_eventuallyEq_one {n : ℕ} {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    segTruncCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
  exact segTruncCutoff_eq_one_of_norm_lt (mem_ball_zero_iff.mp hy)

/-- Expanding smooth cutoffs approximate any `C^∞(Ω)` representative of `u ∈ W^{k,p}(Ω)` in the
full `W^{k,p}(Ω)` norm, for `1 ≤ p < ∞`. -/
private theorem mem_segTestClosure_of_contDiffOn (hp : p ≠ (∞ : ℝ≥0∞))
    (hseg : (Ω : Set E).SatisfiesSegmentCondition) (k : ℕ) (u : Wkp mu Ω p k) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hu : (Wkp.value k u : E → ℝ) =ᵐ[mu.restrict Ω] f) :
    u ∈ segTestClosure mu Ω p k := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p (mu.restrict Ω) :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn k u (hf.of_le (by simp)) hu
  have hbdd : ∀ i : ℕ, ∃ B : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := fun i ↦
    ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (m := i)
      (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hbdd
  let g : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * f x
  have hg_cont : ∀ n : ℕ, ContDiffOn ℝ ∞ (g n) Ω := fun n ↦
    ((χ.contDiff.comp (contDiff_const_smul _)).contDiffOn).mul hf
  -- Each `g n` is represented by `v n ∈ W^{k,p}(Ω)` vanishing off `closedBall 0 (2 * (n + 1))`.
  have hv_ex : ∀ n : ℕ, ∃ v : Wkp mu Ω p k,
      (Wkp.value k v : E → ℝ) =ᵐ[mu.restrict Ω] g n := fun n ↦ by
    obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k
      (contDiff_segTruncCutoff (E := E) n) (hasCompactSupport_segTruncCutoff (E := E) n) u
    refine ⟨v, ?_⟩
    filter_upwards [hv, hu] with x hx hux
    rw [hx, hux]
    rfl
  choose v hv using hv_ex
  have hv_mem : ∀ n : ℕ, v n ∈ segTestClosure mu Ω p k := fun n ↦ by
    refine mem_segTestClosure_of_compactSupport hp hseg
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) k (v n) ?_
    filter_upwards [hv n] with x hx hxK
    rw [hx]
    have h0 : segTruncCutoff n x = 0 := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      apply χ.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        le_inv_mul_iff₀ hn]
      have hx' : 2 * ((n : ℝ) + 1) < ‖x‖ := by
        simpa [mem_closedBall_zero_iff, not_le] using hxK
      linarith
    change segTruncCutoff n x * f x = 0
    rw [h0, zero_mul]
  -- Show `eLpNorm (iteratedFDeriv ℝ i (g n) - iteratedFDeriv ℝ i f) p (mu.restrict Ω) → 0` for
  -- every `i ≤ k`, by dominated convergence.
  have hderiv_lim : ∀ i ≤ k, Tendsto (fun n : ℕ ↦
      eLpNorm (iteratedFDeriv ℝ i (g n) - iteratedFDeriv ℝ i f) p (mu.restrict Ω))
      atTop (𝓝 0) := by
    intro i hi
    let err : ℕ → E → ℝ := fun n x ↦ (χ (((n : ℝ) + 1)⁻¹ • x) - 1) * f x
    have herr_cont : ∀ n : ℕ, ContDiffOn ℝ i (err n) Ω := fun n ↦
      ((((χ.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const_smul _)).sub contDiff_const).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffOn.mul (hf.of_le (by simp))
    have herr_ae : ∀ n : ℕ,
        iteratedFDeriv ℝ i (err n) =ᵐ[mu.restrict Ω]
          iteratedFDeriv ℝ i (g n) - iteratedFDeriv ℝ i f := fun n ↦ by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hU : (Ω : Set E) ∈ 𝓝 x := Ω.isOpen.mem_nhds hx
      have h1 : ContDiffAt ℝ i (g n) x := ((hg_cont n).of_le (by simp)).contDiffAt hU
      have h2 : ContDiffAt ℝ i f x := (hf.of_le (by simp)).contDiffAt hU
      have heq : err n = fun y ↦ g n y - f y := by
        ext y; simp [err, g, sub_mul]
      rw [heq]
      exact fun_iteratedFDeriv_sub_apply h1 h2
    let bound : E → ℝ := fun x ↦ ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * (1 + B j) * ‖iteratedFDeriv ℝ (i - j) f x‖
    have hbmem : MemLp bound p (mu.restrict Ω) := by
      apply memLp_finsetSum
      intro j _
      exact (hmem (i - j) ((Nat.sub_le _ _).trans hi)).norm.const_smul
        ((i.choose j : ℝ) * (1 + B j))
    have hdom : ∀ n : ℕ, ∀ᵐ x ∂mu.restrict Ω,
        ‖iteratedFDeriv ℝ i (err n) x‖ₑ ≤ ‖bound x‖ₑ := fun n ↦ by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← iteratedFDerivWithin_of_isOpen i Ω.isOpen hx]
      have hle := norm_iteratedFDerivWithin_mul_le
        ((((χ.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const_smul ((n : ℝ) + 1)⁻¹)).sub
          (contDiff_const (c := (1 : ℝ)))).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        (hf.of_le (by simp)) Ω.isOpen.uniqueDiffOn hx (n := i) le_rfl
      refine hle.trans ?_
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (le_abs_self _)
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [iteratedFDerivWithin_of_isOpen j Ω.isOpen hx,
        iteratedFDerivWithin_of_isOpen (i - j) Ω.isOpen hx]
      have hd := norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm (hB j)
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1) 1 x
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa [add_comm] using hd) (Nat.cast_nonneg _))
        (norm_nonneg _)
    have hpt : ∀ᵐ x ∂mu.restrict Ω, Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ i (err n) x)
        atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x _
      have hlim : ∀ᶠ n : ℕ in atTop, iteratedFDeriv ℝ i (err n) x = 0 := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
        have h1 : err n =ᶠ[𝓝 x] 0 := by
          filter_upwards [segTruncCutoff_eventuallyEq_one (n := n) (x := x) (by linarith)] with y hy
          change (segTruncCutoff n y - 1) * f y = 0
          rw [hy, sub_self, zero_mul]
        simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (h1.iteratedFDeriv ℝ i).eq_of_nhds
      exact (tendsto_congr' hlim).mpr tendsto_const_nhds
    have ht := tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (g := 0) hp
      (Eventually.of_forall fun n ↦
        (ContinuousOn.continuousOn_iteratedFDeriv (herr_cont n) Ω.isOpen
          le_rfl).aestronglyMeasurable Ω.isOpen.measurableSet)
      hbmem
      (Eventually.of_forall fun n ↦ (hdom n).mono fun x hx ↦ by simpa using hx)
      hpt
    refine ht.congr fun n ↦ ?_
    simpa only [sub_zero] using eLpNorm_congr_ae (herr_ae n)
  -- Upgrade derivative `Lᵖ` convergence to full `W^{k,p}(Ω)` convergence `v n → u`.
  have hconv : Tendsto v atTop (𝓝 u) := by
    suffices h : ∀ (m : ℕ) (u' : Wkp mu Ω p m) (v' : ℕ → Wkp mu Ω p m),
        (Wkp.value m u' : E → ℝ) =ᵐ[mu.restrict Ω] f →
        (∀ n, (Wkp.value m (v' n) : E → ℝ) =ᵐ[mu.restrict Ω] g n) →
        m ≤ k → Tendsto v' atTop (𝓝 u') from h k u v hu hv le_rfl
    intro m
    induction m with
    | zero =>
      intro u' v' hu' hv' _
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (hderiv_lim 0 (Nat.zero_le k)).congr fun n ↦ ?_
      refine eLpNorm_congr_norm_ae
        (((ContinuousOn.continuousOn_iteratedFDeriv (n := (0 : ℕ))
            ((hg_cont n).of_le (by simp)) Ω.isOpen (by simp)).aestronglyMeasurable
            Ω.isOpen.measurableSet).sub
          ((ContinuousOn.continuousOn_iteratedFDeriv (n := (0 : ℕ))
            (hf.of_le (by simp)) Ω.isOpen (by simp)).aestronglyMeasurable
            Ω.isOpen.measurableSet))
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hv' n, hu', ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hxO
      simp only [Wkp.value_zero] at hx hy
      rw [Pi.sub_apply, Pi.sub_apply, hx, hy]
      exact (congrArg norm (fun_iteratedFDeriv_sub_apply
        (((hg_cont n).of_le (by simp)).contDiffAt (Ω.isOpen.mem_nhds hxO))
        ((hf.of_le (by simp)).contDiffAt (Ω.isOpen.mem_nhds hxO)))).symm.trans
        (norm_iteratedFDeriv_zero (f := g n - f) (x := x))
    | succ m ih =>
      intro u' v' hu' hv' hm
      rw [Wkp.tendsto_iff_lowerOrder_iteratedGradient]
      refine ⟨ih (Wkp.lowerOrder m u') (fun n ↦ Wkp.lowerOrder m (v' n))
        (by simpa only [Wkp.value_succ] using hu')
        (fun n ↦ by simpa only [Wkp.value_succ] using hv' n) (Nat.le_of_succ_le hm), ?_⟩
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (hderiv_lim (m + 1) hm).congr fun n ↦ ?_
      have hgrad_u := Wkp.iteratedGradient_ae_eq_of_contDiffOn m u' (hf.of_le (by simp)) hu'
      have hgrad_v := Wkp.iteratedGradient_ae_eq_of_contDiffOn m (v' n)
        ((hg_cont n).of_le (by simp)) (hv' n)
      refine eLpNorm_congr_norm_ae
        (((ContinuousOn.continuousOn_iteratedFDeriv (n := ((m + 1 : ℕ) : WithTop ℕ∞))
            ((hg_cont n).of_le (by simp)) Ω.isOpen (by simp)).aestronglyMeasurable
            Ω.isOpen.measurableSet).sub
          ((ContinuousOn.continuousOn_iteratedFDeriv (n := ((m + 1 : ℕ) : WithTop ℕ∞))
            (hf.of_le (by simp)) Ω.isOpen (by simp)).aestronglyMeasurable
            Ω.isOpen.measurableSet))
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hgrad_v, hgrad_u, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hxO
      rw [Pi.sub_apply, Pi.sub_apply, hx, hy]
      exact (norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub m).symm
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hconv
    (Eventually.of_forall hv_mem)

/-- **Adams--Fournier Theorem 3.22 (global smooth density under the segment condition).**
For any open set `Ω ⊆ E` (bounded or unbounded) satisfying `Set.SatisfiesSegmentCondition`,
every order `k : ℕ`, and every `1 ≤ p < ∞`, the restrictions to `Ω` of whole-space test functions
`C_c^∞(E)` are dense in `W^{k,p}(Ω)` in the full Sobolev norm. -/
theorem TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition
    (hp : p ≠ (∞ : ℝ≥0∞)) (hseg : (Ω : Set E).SatisfiesSegmentCondition) (k : ℕ) :
    DenseRange fun psi : 𝓓((⊤ : Opens E), ℝ) ↦
      Wkp.restrictL (le_top : Ω ≤ ⊤) k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k psi) := by
  intro u
  rw [← mem_segTestClosure_iff]
  have hsub : {v : Wkp mu Ω p k | ∃ f : E → ℝ, ContDiffOn ℝ ∞ f Ω ∧
      (Wkp.value k v : E → ℝ) =ᵐ[mu.restrict Ω] f} ⊆
        (segTestClosure mu Ω p k : Set (Wkp mu Ω p k)) := by
    rintro v ⟨f, hf, hae⟩
    exact mem_segTestClosure_of_contDiffOn hp hseg k v hf hae
  have hcl := closure_minimal hsub (Submodule.isClosed_topologicalClosure _)
  rw [(Wkp.dense_contDiffOn_representatives (mu := mu) (Omega := Ω) hp k).closure_eq] at hcl
  exact hcl (mem_univ u)

/-- **Adams--Fournier Theorem 3.22 for `W^{1,p}(Ω)`**: if an open set `Ω ⊆ E` satisfies the segment
condition and `1 ≤ p < ∞`, then restrictions to `Ω` of whole-space test functions `C_c^∞(E)` are
dense in `W^{1,p}(Ω)`. -/
theorem TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition
    (hp : p ≠ (∞ : ℝ≥0∞)) (hseg : (Ω : Set E).SatisfiesSegmentCondition) :
    DenseRange fun psi : 𝓓((⊤ : Opens E), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p psi) := by
  have h := Metric.denseRange_iff.mp
    (Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition (mu := mu) (Ω := Ω)
      (p := p) hp hseg 1)
  rw [Metric.denseRange_iff]
  intro u r hr
  let u' : Wkp mu Ω p 1 := u
  obtain ⟨psi, hpsi⟩ := h u' r hr
  refine ⟨psi, ?_⟩
  rw [dist_eq_norm] at hpsi
  rw [dist_eq_norm]
  rw [Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one] at hpsi
  exact hpsi

end SegmentDensity

end
