module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Equicontractive Operator Families, Karakostas' Fixed-Point Theorem, and Krasnosel'skii Sums

This module formalizes equicontractive two-variable operator families on pseudometric and normed
spaces, the parametric Banach contraction resolver and its quantitative stability and continuity on
topological parameter spaces, G. Karakostas' 2003 fixed-point theorem for coupled operators
`z ↦ F z (J z)` on nonempty closed convex subsets of real Banach spaces, M. A. Krasnosel'skii's
1955 contraction-plus-compact sum fixed-point theorem `A z + B z = z` with automatic closure
extension of cross-sum invariance, a genuinely non-separable planar realization on the closed unit
disk in `EuclideanSpace ℝ (Fin 2)`, and three sharpness counterexamples.

## Main declarations

- `FixedPoint.IsEquicontractiveWith`, `FixedPoint.isEquicontractiveWith_def`,
  `FixedPoint.isEquicontractiveWith_iff`, `FixedPoint.IsEquicontractiveOn`,
  `FixedPoint.isEquicontractiveOn_def`, `FixedPoint.isEquicontractiveOn_iff`:
  equicontractive two-variable operator families with explicit real constant `k` and with some
  strict constant `k < 1`.
- `FixedPoint.IsEquicontractiveWith.mono`, `FixedPoint.IsEquicontractiveWith.mono_const`,
  `FixedPoint.IsEquicontractiveWith.mono_sets`, `FixedPoint.IsEquicontractiveWith.max_zero`,
  `FixedPoint.IsEquicontractiveOn.mono_sets`, `FixedPoint.IsEquicontractiveOn.exists_nonneg_lt_one`,
  `FixedPoint.isEquicontractiveWith_iff_lipschitzOnWith`,
  `FixedPoint.isEquicontractiveWith_iff_norm`, `FixedPoint.isEquicontractiveOn_iff_norm`:
  monotonicity in constants and domain sets, slicewise `LipschitzOnWith` equivalence, and
  seminorm/norm characterizations.
- `FixedPoint.existsUnique_fixedPoint_of_isEquicontractiveWith`,
  `FixedPoint.tendsto_iterate_of_isEquicontractiveWith`:
  parametric Banach contraction existence, uniqueness in `D`, and Picard iteration convergence for
  each parameter `y ∈ K`.
- `FixedPoint.equicontractiveFixedPt`, `FixedPoint.equicontractiveFixedPt_def`,
  `FixedPoint.equicontractiveFixedPt_mem`, `FixedPoint.equicontractiveFixedPt_fixed`,
  `FixedPoint.eq_equicontractiveFixedPt_of_mem_of_fixed`,
  `FixedPoint.equicontractiveFixedPt_congr_fallback`,
  `FixedPoint.tendsto_iterate_equicontractiveFixedPt`:
  parametric fixed-point resolver `Q → P`, invariance, fixed-point equation, uniqueness
  characterization, fallback independence, and Picard convergence.
- `FixedPoint.one_sub_max_mul_dist_equicontractiveFixedPt_le`,
  `FixedPoint.one_sub_mul_dist_equicontractiveFixedPt_le`,
  `FixedPoint.dist_equicontractiveFixedPt_le_div`,
  `FixedPoint.continuousOn_equicontractiveFixedPt`,
  `FixedPoint.continuousOn_slice_of_continuousOn_uncurry`,
  `FixedPoint.continuousOn_equicontractiveFixedPt_of_uncurry`:
  quantitative parametric stability bounds and continuity of `equicontractiveFixedPt` on `K` under
  slicewise or joint continuity.
- `FixedPoint.karakostasFixedPoint`, `FixedPoint.karakostasFixedPoint_uncurry`,
  `FixedPoint.karakostasFixedPoint_closedBall`,
  `FixedPoint.karakostasFixedPoint_closedBall_uncurry`:
  Karakostas' fixed-point theorem `∃ z ∈ D, F z (J z) = z` under slicewise continuity, joint
  continuity on `D ×ˢ closure (J '' D)`, and on closed balls `Metric.closedBall x₀ ρ`.
- `FixedPoint.add_mem_of_mem_closure_image`, `FixedPoint.krasnoselskiiSumFixedPoint`,
  `FixedPoint.krasnoselskiiSumFixedPoint_closedBall`:
  automatic closure extension of `A x + B y ∈ D` to `y' ∈ closure (B '' D)` and Krasnosel'skii's
  1955 contraction-plus-compact sum fixed-point theorem `∃ z ∈ D, A z + B z = z`.
- `FixedPoint.karakostasPlanarMap`, `FixedPoint.karakostasPlanarParam`,
  `FixedPoint.exists_karakostas_planar_nonseparable_witness`,
  `FixedPoint.exists_counterexample_karakostas_one_lipschitz`,
  `FixedPoint.exists_counterexample_karakostas_locally_compact_unbounded`,
  `FixedPoint.exists_counterexample_karakostas_without_invariance`:
  non-separable planar witness on the closed unit disk in `EuclideanSpace ℝ (Fin 2)` and sharpness
  counterexamples for `k < 1`, global relative compactness of `J '' D`, and domain invariance.

## References

- G. Karakostas, *An extension of Krasnosel'skii's fixed point theorem for contractions and compact
  mappings*, Topol. Methods Nonlinear Anal. **22**(1) (2003), 181–191.
- M. A. Krasnosel'skii, *Two remarks on the method of successive approximations*, Uspekhi Mat. Nauk
  **10**(1) (1955), 123–127.
* Sebastiàn Lalvay, Adriàn Padilla-segarra, Walid Zouhair, *On the existence and uniqueness of
  solutions for non-autonomous semi-linear systems with non-instantaneous impulses, delay, and
  non-local conditions*, arXiv:2203.05905 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace FixedPoint

/-! ### 1. Equicontractive Operator Families -/

section Equicontractive

/-- A two-variable operator `F : P → Q → P` is *equicontractive with constant `k`* on `D ×ˢ K` if
every slice `x ↦ F x y` (`y ∈ K`) satisfies `dist (F x₁ y) (F x₂ y) ≤ k * dist x₁ x₂` for all
`x₁, x₂ ∈ D`. -/
def IsEquicontractiveWith {P Q : Type*} [PseudoMetricSpace P] (k : ℝ) (D : Set P) (K : Set Q)
    (F : P → Q → P) : Prop :=
  ∀ ⦃y⦄, y ∈ K → ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → dist (F x₁ y) (F x₂ y) ≤ k * dist x₁ x₂

/-- Definitional unfolding of `FixedPoint.IsEquicontractiveWith`. -/
theorem isEquicontractiveWith_def {P Q : Type*} [PseudoMetricSpace P] (k : ℝ) (D : Set P)
    (K : Set Q) (F : P → Q → P) :
    IsEquicontractiveWith k D K F =
      (∀ ⦃y⦄, y ∈ K → ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D →
        dist (F x₁ y) (F x₂ y) ≤ k * dist x₁ x₂) := rfl

/-- Pointwise metric characterization of `FixedPoint.IsEquicontractiveWith`. -/
@[simp, grind =]
theorem isEquicontractiveWith_iff {P Q : Type*} [PseudoMetricSpace P] {k : ℝ} {D : Set P}
    {K : Set Q} {F : P → Q → P} :
    IsEquicontractiveWith k D K F ↔
      ∀ ⦃y⦄, y ∈ K → ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D →
        dist (F x₁ y) (F x₂ y) ≤ k * dist x₁ x₂ := Iff.rfl

/-- A two-variable operator `F : P → Q → P` is *equicontractive* on `D ×ˢ K` if there exists a
strict contraction constant `k < 1` such that `IsEquicontractiveWith k D K F` holds. -/
def IsEquicontractiveOn {P Q : Type*} [PseudoMetricSpace P] (D : Set P) (K : Set Q)
    (F : P → Q → P) : Prop :=
  ∃ k < 1, IsEquicontractiveWith k D K F

/-- Definitional unfolding of `FixedPoint.IsEquicontractiveOn`. -/
theorem isEquicontractiveOn_def {P Q : Type*} [PseudoMetricSpace P] (D : Set P) (K : Set Q)
    (F : P → Q → P) :
    IsEquicontractiveOn D K F = (∃ k < 1, IsEquicontractiveWith k D K F) := rfl

/-- Existential characterization of `FixedPoint.IsEquicontractiveOn`. -/
@[simp, grind =]
theorem isEquicontractiveOn_iff {P Q : Type*} [PseudoMetricSpace P] {D : Set P} {K : Set Q}
    {F : P → Q → P} :
    IsEquicontractiveOn D K F ↔ ∃ k < 1, IsEquicontractiveWith k D K F := Iff.rfl

/-- Joint monotonicity of `IsEquicontractiveWith` in the constant `k` and subsets `D`, `K`. -/
theorem IsEquicontractiveWith.mono {P Q : Type*} [PseudoMetricSpace P] {k k' : ℝ}
    {D D' : Set P} {K K' : Set Q} {F : P → Q → P} (h : IsEquicontractiveWith k D K F)
    (hk : k ≤ k') (hD : D' ⊆ D) (hK : K' ⊆ K) :
    IsEquicontractiveWith k' D' K' F :=
  fun _ hy _ hx₁ _ hx₂ ↦
    (h (hK hy) (hD hx₁) (hD hx₂)).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)

/-- Monotonicity of `IsEquicontractiveWith` in the Lipschitz constant `k`. -/
theorem IsEquicontractiveWith.mono_const {P Q : Type*} [PseudoMetricSpace P] {k k' : ℝ}
    {D : Set P} {K : Set Q} {F : P → Q → P} (h : IsEquicontractiveWith k D K F) (hk : k ≤ k') :
    IsEquicontractiveWith k' D K F :=
  h.mono hk Subset.rfl Subset.rfl

/-- Monotonicity of `IsEquicontractiveWith` under shrinking the state set `D` and parameter set
`K`. -/
theorem IsEquicontractiveWith.mono_sets {P Q : Type*} [PseudoMetricSpace P] {k : ℝ}
    {D D' : Set P} {K K' : Set Q} {F : P → Q → P} (h : IsEquicontractiveWith k D K F)
    (hD : D' ⊆ D) (hK : K' ⊆ K) :
    IsEquicontractiveWith k D' K' F :=
  h.mono le_rfl hD hK

/-- Clamping an arbitrary real equicontraction constant `k` to `max k 0 ≥ 0` preserves
`IsEquicontractiveWith`. -/
theorem IsEquicontractiveWith.max_zero {P Q : Type*} [PseudoMetricSpace P] {k : ℝ}
    {D : Set P} {K : Set Q} {F : P → Q → P} (h : IsEquicontractiveWith k D K F) :
    IsEquicontractiveWith (max k 0) D K F :=
  h.mono_const (le_max_left k 0)

/-- Monotonicity of `IsEquicontractiveOn` under shrinking the state set `D` and parameter set
`K`. -/
theorem IsEquicontractiveOn.mono_sets {P Q : Type*} [PseudoMetricSpace P]
    {D D' : Set P} {K K' : Set Q} {F : P → Q → P} (h : IsEquicontractiveOn D K F)
    (hD : D' ⊆ D) (hK : K' ⊆ K) :
    IsEquicontractiveOn D' K' F :=
  let ⟨k, hk, hF⟩ := h
  ⟨k, hk, hF.mono_sets hD hK⟩

/-- Every equicontractive family admits a nonnegative contraction constant `0 ≤ k < 1`. -/
theorem IsEquicontractiveOn.exists_nonneg_lt_one {P Q : Type*} [PseudoMetricSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (h : IsEquicontractiveOn D K F) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ IsEquicontractiveWith k D K F :=
  let ⟨k, hk, hF⟩ := h
  ⟨max k 0, le_max_right k 0, max_lt hk zero_lt_one, hF.max_zero⟩

/-- For a nonnegative constant `k : ℝ≥0`, `IsEquicontractiveWith (k : ℝ) D K F` is equivalent to
uniform slicewise `LipschitzOnWith k (F · y) D` across all `y ∈ K`. -/
theorem isEquicontractiveWith_iff_lipschitzOnWith {P Q : Type*} [PseudoMetricSpace P]
    {k : ℝ≥0} {D : Set P} {K : Set Q} {F : P → Q → P} :
    IsEquicontractiveWith (k : ℝ) D K F ↔ ∀ y ∈ K, LipschitzOnWith k (fun x ↦ F x y) D :=
  ⟨fun h _ hy ↦ LipschitzOnWith.of_dist_le_mul fun _ hx₁ _ hx₂ ↦ h hy hx₁ hx₂,
    fun h _ hy _ hx₁ _ hx₂ ↦ (h _ hy).dist_le_mul _ hx₁ _ hx₂⟩

/-- Seminorm/norm characterization of `IsEquicontractiveWith` on a seminormed additive commutative
group. -/
theorem isEquicontractiveWith_iff_norm {P Q : Type*} [SeminormedAddCommGroup P] {k : ℝ}
    {D : Set P} {K : Set Q} {F : P → Q → P} :
    IsEquicontractiveWith k D K F ↔
      ∀ ⦃y⦄, y ∈ K → ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D →
        ‖F x₁ y - F x₂ y‖ ≤ k * ‖x₁ - x₂‖ := by
  simp only [isEquicontractiveWith_iff, dist_eq_norm]

/-- Seminorm/norm characterization of `IsEquicontractiveOn` on a seminormed additive commutative
group. -/
theorem isEquicontractiveOn_iff_norm {P Q : Type*} [SeminormedAddCommGroup P]
    {D : Set P} {K : Set Q} {F : P → Q → P} :
    IsEquicontractiveOn D K F ↔
      ∃ k < 1, ∀ ⦃y⦄, y ∈ K → ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D →
        ‖F x₁ y - F x₂ y‖ ≤ k * ‖x₁ - x₂‖ := by
  simp only [isEquicontractiveOn_iff, isEquicontractiveWith_iff_norm]

end Equicontractive

/-! ### 2. Parametric Banach Contraction Resolver -/

section ParametricBanach

/-- Build the restricted slice contraction `ContractingWith ⟨max k 0, _⟩` on a forward-invariant
subset `D` for a fixed parameter `y ∈ K`. -/
private lemma contractingWith_restrict_slice {P Q : Type*} [MetricSpace P]
    {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P}
    (hk : k < 1) (hF_contr : IsEquicontractiveWith k D K F)
    {y : Q} (hy : y ∈ K) (hmap : MapsTo (fun x ↦ F x y) D D) :
    ContractingWith ⟨max k 0, le_max_right k 0⟩ (hmap.restrict (fun x ↦ F x y) D D) := by
  let k' : ℝ≥0 := ⟨max k 0, le_max_right k 0⟩
  have hk' : k' < 1 := by
    rw [← NNReal.coe_lt_one]
    exact max_lt hk zero_lt_one
  have hlip : LipschitzOnWith k' (fun x ↦ F x y) D :=
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ hF_contr.max_zero hy hx₁ hx₂
  exact ⟨hk', fun u v ↦ hlip u.property v.property⟩

/-- **Parametric Banach contraction existence and uniqueness**: if `D` is a nonempty closed subset
of a complete metric space `P`, `F · y` maps `D` into `D` for all `y ∈ K`, and `F` is
equicontractive with constant `k < 1` on `D ×ˢ K`, then for every `y ∈ K` there exists a unique
`x ∈ D` satisfying `F x y = x`. -/
theorem existsUnique_fixedPoint_of_isEquicontractiveWith {P Q : Type*} [MetricSpace P]
    [CompleteSpace P] {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P}
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty) (hk : k < 1)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveWith k D K F) {y : Q} (hy : y ∈ K) :
    ∃! x, x ∈ D ∧ F x y = x := by
  have hmap : MapsTo (fun x ↦ F x y) D D := fun x hx ↦ hF_maps hx hy
  have hcontr := contractingWith_restrict_slice hk hF_contr hy hmap
  obtain ⟨x₁, hx₁⟩ := hD_ne
  obtain ⟨x, hxD, hfix, -, -⟩ :=
    hcontr.exists_fixedPoint' hD_closed.isComplete hmap hx₁ (edist_ne_top x₁ (F x₁ y))
  refine ⟨x, ⟨hxD, hfix.eq⟩, fun z ⟨hzD, hfz⟩ ↦ ?_⟩
  have hdist : dist z x ≤ max k 0 * dist z x := by
    calc dist z x = dist (F z y) (F x y) := by rw [hfz, hfix.eq]
      _ ≤ max k 0 * dist z x := hF_contr.max_zero hy hzD hxD
  have hpos : 0 < 1 - max k 0 := sub_pos.2 (max_lt hk zero_lt_one)
  have hle : dist z x ≤ 0 := by nlinarith
  exact dist_le_zero.1 hle

/-- **Picard iteration convergence** for an equicontractive slice: starting from any `x₁ ∈ D`, the
iterates `(fun x ↦ F x y)^[n] x₁` converge to the unique fixed point in `D`. -/
theorem tendsto_iterate_of_isEquicontractiveWith {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P}
    (hD_closed : IsClosed D) (hk : k < 1)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveWith k D K F) {y : Q} (hy : y ∈ K)
    {x x₁ : P} (hxD : x ∈ D) (hfx : F x y = x) (hx₁ : x₁ ∈ D) :
    Tendsto (fun n ↦ (fun u ↦ F u y)^[n] x₁) atTop (𝓝 x) := by
  have hmap : MapsTo (fun u ↦ F u y) D D := fun u hu ↦ hF_maps hu hy
  have hcontr := contractingWith_restrict_slice hk hF_contr hy hmap
  obtain ⟨x', hx'D, hfix', htend, -⟩ :=
    hcontr.exists_fixedPoint' hD_closed.isComplete hmap hx₁ (edist_ne_top x₁ (F x₁ y))
  obtain ⟨z, -, hz_uniq⟩ :=
    existsUnique_fixedPoint_of_isEquicontractiveWith hD_closed ⟨x₁, hx₁⟩ hk hF_maps hF_contr hy
  have hx_eq : x = z := hz_uniq x ⟨hxD, hfx⟩
  have hx'_eq : x' = z := hz_uniq x' ⟨hx'D, hfix'.eq⟩
  exact (hx'_eq.trans hx_eq.symm) ▸ htend

/-- **Parametric fixed-point resolver**: for each `y : Q`, selects a fixed point `x ∈ D` of
`x ↦ F x y` when one exists, and returns the fallback point `x₀ : P` otherwise. Under the
hypotheses of `existsUnique_fixedPoint_of_isEquicontractiveWith`, this is the unique fixed point of
`F · y` in `D` for every `y ∈ K`. -/
noncomputable def equicontractiveFixedPt {P Q : Type*} (D : Set P) (F : P → Q → P) (x₀ : P)
    (y : Q) : P :=
  @dite P (∃ x ∈ D, F x y = x) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
    (fun _ ↦ x₀)

/-- Definitional characterization of `FixedPoint.equicontractiveFixedPt`. -/
theorem equicontractiveFixedPt_def {P Q : Type*} (D : Set P) (F : P → Q → P) (x₀ : P) (y : Q) :
    equicontractiveFixedPt D F x₀ y =
      @dite P (∃ x ∈ D, F x y = x) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
        (fun _ ↦ x₀) := rfl

/-- For every `y ∈ K`, the parametric resolver `equicontractiveFixedPt D F x₀ y` lies in `D`. -/
theorem equicontractiveFixedPt_mem {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) {y : Q} (hy : y ∈ K) :
    equicontractiveFixedPt D F x₀ y ∈ D := by
  obtain ⟨k, hk, hFk⟩ := hF_contr
  obtain ⟨x, ⟨hxD, hfx⟩, -⟩ :=
    existsUnique_fixedPoint_of_isEquicontractiveWith hD_closed hD_ne hk hF_maps hFk hy
  have hex : ∃ z ∈ D, F z y = z := ⟨x, hxD, hfx⟩
  rw [equicontractiveFixedPt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- Fixed-point equation for `equicontractiveFixedPt`: for every `y ∈ K`,
`F (equicontractiveFixedPt D F x₀ y) y = equicontractiveFixedPt D F x₀ y`. -/
theorem equicontractiveFixedPt_fixed {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) {y : Q} (hy : y ∈ K) :
    F (equicontractiveFixedPt D F x₀ y) y = equicontractiveFixedPt D F x₀ y := by
  obtain ⟨k, hk, hFk⟩ := hF_contr
  obtain ⟨x, ⟨hxD, hfx⟩, -⟩ :=
    existsUnique_fixedPoint_of_isEquicontractiveWith hD_closed hD_ne hk hF_maps hFk hy
  have hex : ∃ z ∈ D, F z y = z := ⟨x, hxD, hfx⟩
  rw [equicontractiveFixedPt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- Uniqueness characterization of `equicontractiveFixedPt`: any `x ∈ D` satisfying `F x y = x`
at `y ∈ K` equals `equicontractiveFixedPt D F x₀ y`. -/
theorem eq_equicontractiveFixedPt_of_mem_of_fixed {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) {x : P} {y : Q} (hx : x ∈ D) (hy : y ∈ K)
    (hfx : F x y = x) :
    x = equicontractiveFixedPt D F x₀ y := by
  obtain ⟨k, hk, hFk⟩ := hF_contr
  obtain ⟨z, -, hz_uniq⟩ :=
    existsUnique_fixedPoint_of_isEquicontractiveWith hD_closed ⟨x, hx⟩ hk hF_maps hFk hy
  have h1 : x = z := hz_uniq x ⟨hx, hfx⟩
  have h2 : equicontractiveFixedPt D F x₀ y = z :=
    hz_uniq _ ⟨equicontractiveFixedPt_mem x₀ hD_closed ⟨x, hx⟩ hF_maps ⟨k, hk, hFk⟩ hy,
      equicontractiveFixedPt_fixed x₀ hD_closed ⟨x, hx⟩ hF_maps ⟨k, hk, hFk⟩ hy⟩
  exact h1.trans h2.symm

/-- On `K`, `equicontractiveFixedPt D F x₀ y` is independent of the fallback point `x₀`. -/
theorem equicontractiveFixedPt_congr_fallback {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ x₀' : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) {y : Q} (hy : y ∈ K) :
    equicontractiveFixedPt D F x₀ y = equicontractiveFixedPt D F x₀' y :=
  eq_equicontractiveFixedPt_of_mem_of_fixed x₀' hD_closed hF_maps hF_contr
    (equicontractiveFixedPt_mem x₀ hD_closed hD_ne hF_maps hF_contr hy) hy
    (equicontractiveFixedPt_fixed x₀ hD_closed hD_ne hF_maps hF_contr hy)

/-- Picard iterates `(fun u ↦ F u y)^[n] x₁` converge to `equicontractiveFixedPt D F x₀ y` for
every `y ∈ K` and initial state `x₁ ∈ D`. -/
theorem tendsto_iterate_equicontractiveFixedPt {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) {y : Q} (hy : y ∈ K) {x₁ : P} (hx₁ : x₁ ∈ D) :
    Tendsto (fun n ↦ (fun u ↦ F u y)^[n] x₁) atTop (𝓝 (equicontractiveFixedPt D F x₀ y)) := by
  obtain ⟨k, hk, hFk⟩ := hF_contr
  exact tendsto_iterate_of_isEquicontractiveWith hD_closed hk hF_maps hFk hy
    (equicontractiveFixedPt_mem x₀ hD_closed ⟨x₁, hx₁⟩ hF_maps ⟨k, hk, hFk⟩ hy)
    (equicontractiveFixedPt_fixed x₀ hD_closed ⟨x₁, hx₁⟩ hF_maps ⟨k, hk, hFk⟩ hy) hx₁

/-- **Quantitative parametric stability bound** (with clamped constant `max k 0`): for all
`y₁, y₂ ∈ K`, `(1 - max k 0) * dist (φ y₁) (φ y₂) ≤ dist (F (φ y₂) y₁) (F (φ y₂) y₂)`. -/
theorem one_sub_max_mul_dist_equicontractiveFixedPt_le {P Q : Type*} [MetricSpace P]
    [CompleteSpace P] {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty) (hk : k < 1)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveWith k D K F) {y₁ y₂ : Q} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
    (1 - max k 0) * dist (equicontractiveFixedPt D F x₀ y₁) (equicontractiveFixedPt D F x₀ y₂) ≤
      dist (F (equicontractiveFixedPt D F x₀ y₂) y₁)
        (F (equicontractiveFixedPt D F x₀ y₂) y₂) := by
  have hcontr : IsEquicontractiveOn D K F := ⟨k, hk, hF_contr⟩
  set u₁ := equicontractiveFixedPt D F x₀ y₁
  set u₂ := equicontractiveFixedPt D F x₀ y₂
  have hu₁ : u₁ ∈ D := equicontractiveFixedPt_mem x₀ hD_closed hD_ne hF_maps hcontr hy₁
  have hu₂ : u₂ ∈ D := equicontractiveFixedPt_mem x₀ hD_closed hD_ne hF_maps hcontr hy₂
  have hf₁ : F u₁ y₁ = u₁ := equicontractiveFixedPt_fixed x₀ hD_closed hD_ne hF_maps hcontr hy₁
  have hf₂ : F u₂ y₂ = u₂ := equicontractiveFixedPt_fixed x₀ hD_closed hD_ne hF_maps hcontr hy₂
  have htri : dist u₁ u₂ ≤ max k 0 * dist u₁ u₂ + dist (F u₂ y₁) (F u₂ y₂) := by
    calc dist u₁ u₂ = dist (F u₁ y₁) (F u₂ y₂) := by rw [hf₁, hf₂]
      _ ≤ dist (F u₁ y₁) (F u₂ y₁) + dist (F u₂ y₁) (F u₂ y₂) := dist_triangle _ _ _
      _ ≤ max k 0 * dist u₁ u₂ + dist (F u₂ y₁) (F u₂ y₂) :=
        add_le_add_left (hF_contr.max_zero hy₁ hu₁ hu₂) _
  linarith

/-- Quantitative parametric stability bound for a nonnegative contraction constant `0 ≤ k < 1`. -/
theorem one_sub_mul_dist_equicontractiveFixedPt_le {P Q : Type*} [MetricSpace P]
    [CompleteSpace P] {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty) (hk₀ : 0 ≤ k) (hk : k < 1)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveWith k D K F) {y₁ y₂ : Q} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
    (1 - k) * dist (equicontractiveFixedPt D F x₀ y₁) (equicontractiveFixedPt D F x₀ y₂) ≤
      dist (F (equicontractiveFixedPt D F x₀ y₂) y₁)
        (F (equicontractiveFixedPt D F x₀ y₂) y₂) := by
  have h := one_sub_max_mul_dist_equicontractiveFixedPt_le x₀ hD_closed hD_ne hk hF_maps hF_contr
    hy₁ hy₂
  rwa [max_eq_left hk₀] at h

/-- Divided form of the quantitative parametric stability bound:
`dist (φ y₁) (φ y₂) ≤ dist (F (φ y₂) y₁) (F (φ y₂) y₂) / (1 - max k 0)`. -/
theorem dist_equicontractiveFixedPt_le_div {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    {k : ℝ} {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty) (hk : k < 1)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveWith k D K F) {y₁ y₂ : Q} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
    dist (equicontractiveFixedPt D F x₀ y₁) (equicontractiveFixedPt D F x₀ y₂) ≤
      dist (F (equicontractiveFixedPt D F x₀ y₂) y₁)
        (F (equicontractiveFixedPt D F x₀ y₂) y₂) / (1 - max k 0) := by
  have hpos : 0 < 1 - max k 0 := sub_pos.2 (max_lt hk zero_lt_one)
  rw [le_div_iff₀ hpos, mul_comm]
  exact one_sub_max_mul_dist_equicontractiveFixedPt_le x₀ hD_closed hD_ne hk hF_maps hF_contr
    hy₁ hy₂

/-- **Continuity of the parametric Banach resolver**: if `y ↦ F x y` is continuous on `K` for
every `x ∈ D`, then `equicontractiveFixedPt D F x₀` is continuous on `K`. -/
theorem continuousOn_equicontractiveFixedPt {P Q : Type*} [MetricSpace P] [CompleteSpace P]
    [TopologicalSpace Q] {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    (hF_cont : ∀ x ∈ D, ContinuousOn (F x) K)
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) :
    ContinuousOn (equicontractiveFixedPt D F x₀) K := by
  obtain ⟨k, hk, hFk⟩ := hF_contr
  have hpos : 0 < 1 - max k 0 := sub_pos.2 (max_lt hk zero_lt_one)
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set u₀ := equicontractiveFixedPt D F x₀ y₀
  have hu₀ : u₀ ∈ D := equicontractiveFixedPt_mem x₀ hD_closed hD_ne hF_maps ⟨k, hk, hFk⟩ hy₀
  have hcont₀ := Metric.tendsto_nhds.1 (hF_cont u₀ hu₀ y₀ hy₀)
  have hev : ∀ᶠ y in 𝓝[K] y₀, dist (F u₀ y) (F u₀ y₀) < (1 - max k 0) * ε :=
    hcont₀ ((1 - max k 0) * ε) (mul_pos hpos hε)
  refine Filter.mem_of_superset (Filter.inter_mem hev self_mem_nhdsWithin) ?_
  rintro y ⟨hF_lt, hyK⟩
  have hstab :=
    dist_equicontractiveFixedPt_le_div x₀ hD_closed hD_ne hk hF_maps hFk hyK hy₀
  exact hstab.trans_lt ((div_lt_iff₀ hpos).2 (by simpa [mul_comm] using hF_lt))

/-- Joint continuity of `Function.uncurry F` on `D ×ˢ K` implies slicewise continuity of `F x` on
`K` for every `x ∈ D`. -/
theorem continuousOn_slice_of_continuousOn_uncurry {P Q R : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace R] {D : Set P} {K : Set Q} {F : P → Q → R}
    (hF : ContinuousOn (Function.uncurry F) (D ×ˢ K)) {x : P} (hx : x ∈ D) :
    ContinuousOn (F x) K :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ ⟨hx, hy⟩)

/-- Convenience corollary: joint continuity of `Function.uncurry F` on `D ×ˢ K` implies continuity
of `equicontractiveFixedPt D F x₀` on `K`. -/
theorem continuousOn_equicontractiveFixedPt_of_uncurry {P Q : Type*} [MetricSpace P]
    [CompleteSpace P] [TopologicalSpace Q] {D : Set P} {K : Set Q} {F : P → Q → P} (x₀ : P)
    (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    (hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ K))
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D K F) :
    ContinuousOn (equicontractiveFixedPt D F x₀) K :=
  continuousOn_equicontractiveFixedPt x₀ hD_closed hD_ne
    (fun _ hx ↦ continuousOn_slice_of_continuousOn_uncurry hF_cont hx) hF_maps hF_contr

end ParametricBanach

/-! ### 3. Karakostas' Fixed-Point Theorem -/

section Karakostas

/-- **Karakostas' Fixed-Point Theorem** (slicewise continuity form): let `D` be a nonempty closed
convex subset of a real Banach space `P`, let `Q` be a topological space, let `J : P → Q` be
continuous on `D` such that `closure (J '' D)` is compact, and let `F : P → Q → P` have continuous
parameter slices `F x` on `closure (J '' D)` for each `x ∈ D`, map `D ×ˢ closure (J '' D)` into
`D`, and be equicontractive on `D ×ˢ closure (J '' D)`. Then there exists `z ∈ D` such that
`F z (J z) = z`. -/
theorem karakostasFixedPoint {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [TopologicalSpace Q] {D : Set P} {J : P → Q} {F : P → Q → P}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hJ_cont : ContinuousOn J D) (hJ_comp : IsCompact (closure (J '' D)))
    (hF_cont : ∀ x ∈ D, ContinuousOn (F x) (closure (J '' D)))
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (J '' D) → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D (closure (J '' D)) F) :
    ∃ z ∈ D, F z (J z) = z := by
  let K : Set Q := closure (J '' D)
  let x₀ : P := hD_ne.some
  let φ : Q → P := equicontractiveFixedPt D F x₀
  have hφ_cont : ContinuousOn φ K :=
    continuousOn_equicontractiveFixedPt x₀ hD_closed hD_ne hF_cont hF_maps hF_contr
  have hJK : MapsTo J D K := fun x hx ↦ subset_closure (mem_image_of_mem J hx)
  let T : P → P := fun x ↦ φ (J x)
  have hT_cont : ContinuousOn T D := hφ_cont.comp hJ_cont hJK
  have hT_maps : MapsTo T D D :=
    fun x hx ↦ equicontractiveFixedPt_mem x₀ hD_closed hD_ne hF_maps hF_contr (hJK hx)
  have hφK_comp : IsCompact (φ '' K) := hJ_comp.image_of_continuousOn hφ_cont
  have hTD_sub : T '' D ⊆ φ '' K := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem φ (hJK hx)
  have hcl_sub : closure (T '' D) ⊆ φ '' K := closure_minimal hTD_sub hφK_comp.isClosed
  have hT_comp : IsCompact (closure (T '' D)) :=
    hφK_comp.of_isClosed_subset isClosed_closure hcl_sub
  obtain ⟨z, hzD, hTz⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn
      hD_closed hD_conv hD_ne hT_cont hT_maps hT_comp
  have hz_eq : φ (J z) = z := hTz.eq
  have hJz : J z ∈ K := hJK hzD
  refine ⟨z, hzD, ?_⟩
  calc F z (J z) = F (φ (J z)) (J z) := by rw [hz_eq]
    _ = φ (J z) := equicontractiveFixedPt_fixed x₀ hD_closed hD_ne hF_maps hF_contr hJz
    _ = z := hz_eq

/-- **Karakostas' Fixed-Point Theorem** (joint continuity form, Karakostas 2003): assuming
`Function.uncurry F` is continuous on `D ×ˢ closure (J '' D)`. -/
theorem karakostasFixedPoint_uncurry {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [TopologicalSpace Q] {D : Set P} {J : P → Q} {F : P → Q → P}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hJ_cont : ContinuousOn J D) (hJ_comp : IsCompact (closure (J '' D)))
    (hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ closure (J '' D)))
    (hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (J '' D) → F x y ∈ D)
    (hF_contr : IsEquicontractiveOn D (closure (J '' D)) F) :
    ∃ z ∈ D, F z (J z) = z :=
  karakostasFixedPoint hD_closed hD_conv hD_ne hJ_cont hJ_comp
    (fun _ hx ↦ continuousOn_slice_of_continuousOn_uncurry hF_cont hx) hF_maps hF_contr

/-- **Karakostas' Fixed-Point Theorem on a closed ball** `Metric.closedBall x₀ ρ` (`0 ≤ ρ`),
discharging closedness, convexity, and nonemptiness automatically. -/
theorem karakostasFixedPoint_closedBall {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [TopologicalSpace Q] {x₀ : P} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {J : P → Q} {F : P → Q → P}
    (hJ_cont : ContinuousOn J (closedBall x₀ ρ))
    (hJ_comp : IsCompact (closure (J '' closedBall x₀ ρ)))
    (hF_cont : ∀ x ∈ closedBall x₀ ρ, ContinuousOn (F x) (closure (J '' closedBall x₀ ρ)))
    (hF_maps : ∀ ⦃x⦄, x ∈ closedBall x₀ ρ → ∀ ⦃y⦄, y ∈ closure (J '' closedBall x₀ ρ) →
      F x y ∈ closedBall x₀ ρ)
    (hF_contr : IsEquicontractiveOn (closedBall x₀ ρ) (closure (J '' closedBall x₀ ρ)) F) :
    ∃ z ∈ closedBall x₀ ρ, F z (J z) = z :=
  karakostasFixedPoint isClosed_closedBall (convex_closedBall x₀ ρ) (nonempty_closedBall.2 hρ)
    hJ_cont hJ_comp hF_cont hF_maps hF_contr

/-- Joint-continuity form of `karakostasFixedPoint_closedBall` on `Metric.closedBall x₀ ρ`. -/
theorem karakostasFixedPoint_closedBall_uncurry {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [TopologicalSpace Q] {x₀ : P} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {J : P → Q} {F : P → Q → P}
    (hJ_cont : ContinuousOn J (closedBall x₀ ρ))
    (hJ_comp : IsCompact (closure (J '' closedBall x₀ ρ)))
    (hF_cont : ContinuousOn (Function.uncurry F)
      (closedBall x₀ ρ ×ˢ closure (J '' closedBall x₀ ρ)))
    (hF_maps : ∀ ⦃x⦄, x ∈ closedBall x₀ ρ → ∀ ⦃y⦄, y ∈ closure (J '' closedBall x₀ ρ) →
      F x y ∈ closedBall x₀ ρ)
    (hF_contr : IsEquicontractiveOn (closedBall x₀ ρ) (closure (J '' closedBall x₀ ρ)) F) :
    ∃ z ∈ closedBall x₀ ρ, F z (J z) = z :=
  karakostasFixedPoint_uncurry isClosed_closedBall (convex_closedBall x₀ ρ)
    (nonempty_closedBall.2 hρ) hJ_cont hJ_comp hF_cont hF_maps hF_contr

end Karakostas

/-! ### 4. Krasnosel'skii's Contraction-Plus-Compact Sum Fixed-Point Theorem -/

section KrasnoselskiiSum

/-- **Automatic closure extension of cross-sum invariance**: if `D` is closed in a topological
space with continuous addition and `A x + B y ∈ D` for all `x, y ∈ D`, then `A x + w ∈ D` for all
`x ∈ D` and `w ∈ closure (B '' D)`. -/
theorem add_mem_of_mem_closure_image {P : Type*} [TopologicalSpace P] [Add P] [ContinuousAdd P]
    {D : Set P} (hD_closed : IsClosed D) {A B : P → P}
    (hAB : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → A x + B y ∈ D)
    {x w : P} (hx : x ∈ D) (hw : w ∈ closure (B '' D)) :
    A x + w ∈ D := by
  have hclosed_pre : IsClosed ((fun u ↦ A x + u) ⁻¹' D) :=
    hD_closed.preimage (continuous_const.add continuous_id)
  have hsub : B '' D ⊆ (fun u ↦ A x + u) ⁻¹' D := by
    rintro _ ⟨y, hy, rfl⟩
    exact hAB hx hy
  exact closure_minimal hsub hclosed_pre hw

/-- **Krasnosel'skii's 1955 Contraction-Plus-Compact Sum Fixed-Point Theorem**: let `D` be a
nonempty closed convex subset of a real Banach space `P`. If `A : P → P` is a strict contraction on
`D`, `B : P → P` is continuous on `D` with `closure (B '' D)` compact, and `A x + B y ∈ D` for all
`x, y ∈ D`, then there exists `z ∈ D` such that `A z + B z = z`. -/
theorem krasnoselskiiSumFixedPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {D : Set P} {A B : P → P}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hA_contr : ∃ k < 1, ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ‖A x₁ - A x₂‖ ≤ k * ‖x₁ - x₂‖)
    (hB_cont : ContinuousOn B D) (hB_comp : IsCompact (closure (B '' D)))
    (hAB_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → A x + B y ∈ D) :
    ∃ z ∈ D, A z + B z = z := by
  let F : P → P → P := fun x y ↦ A x + y
  have hF_cont : ∀ x ∈ D, ContinuousOn (F x) (closure (B '' D)) :=
    fun x _ ↦ (continuous_const.add continuous_id).continuousOn
  have hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (B '' D) → F x y ∈ D :=
    fun _ hx _ hy ↦ add_mem_of_mem_closure_image hD_closed hAB_maps hx hy
  obtain ⟨k, hk, hAk⟩ := hA_contr
  have hF_contr : IsEquicontractiveOn D (closure (B '' D)) F := by
    rw [isEquicontractiveOn_iff_norm]
    refine ⟨k, hk, fun y _ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simpa only [F, add_sub_add_right_eq_sub] using hAk hx₁ hx₂
  exact karakostasFixedPoint hD_closed hD_conv hD_ne hB_cont hB_comp hF_cont hF_maps hF_contr

/-- **Krasnosel'skii's Sum Fixed-Point Theorem on a closed ball** `Metric.closedBall x₀ ρ`
(`0 ≤ ρ`). -/
theorem krasnoselskiiSumFixedPoint_closedBall {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {x₀ : P} {ρ : ℝ} (hρ : 0 ≤ ρ) {A B : P → P}
    (hA_contr : ∃ k < 1, ∀ ⦃x₁⦄, x₁ ∈ closedBall x₀ ρ → ∀ ⦃x₂⦄, x₂ ∈ closedBall x₀ ρ →
      ‖A x₁ - A x₂‖ ≤ k * ‖x₁ - x₂‖)
    (hB_cont : ContinuousOn B (closedBall x₀ ρ))
    (hB_comp : IsCompact (closure (B '' closedBall x₀ ρ)))
    (hAB_maps : ∀ ⦃x⦄, x ∈ closedBall x₀ ρ → ∀ ⦃y⦄, y ∈ closedBall x₀ ρ →
      A x + B y ∈ closedBall x₀ ρ) :
    ∃ z ∈ closedBall x₀ ρ, A z + B z = z :=
  krasnoselskiiSumFixedPoint isClosed_closedBall (convex_closedBall x₀ ρ)
    (nonempty_closedBall.2 hρ) hA_contr hB_cont hB_comp hAB_maps

end KrasnoselskiiSum

/-! ### 5. Non-Separable Planar Realization and Sharpness Counterexamples -/

section Witnesses

/-- Coupled non-separable planar operator `F x y = (1 / (2 + ‖y‖)) • x + (1 / 3) • y` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def karakostasPlanarMap (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / (2 + ‖y‖)) • x + (1 / 3 : ℝ) • y

/-- Definitional unfolding of `FixedPoint.karakostasPlanarMap`. -/
theorem karakostasPlanarMap_def (x y : EuclideanSpace ℝ (Fin 2)) :
    karakostasPlanarMap x y = (1 / (2 + ‖y‖)) • x + (1 / 3 : ℝ) • y := rfl

/-- Pointwise evaluation of `FixedPoint.karakostasPlanarMap`. -/
@[simp, grind =]
theorem karakostasPlanarMap_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    karakostasPlanarMap x y i = (1 / (2 + ‖y‖)) * x i + (1 / 3 : ℝ) * y i := rfl

/-- Planar parameter map `J x = (1 / 2) • x + (1 / 2) • e₁` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def karakostasPlanarParam (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `FixedPoint.karakostasPlanarParam`. -/
theorem karakostasPlanarParam_def (x : EuclideanSpace ℝ (Fin 2)) :
    karakostasPlanarParam x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Pointwise evaluation of `FixedPoint.karakostasPlanarParam`. -/
@[simp, grind =]
theorem karakostasPlanarParam_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    karakostasPlanarParam x i =
      (1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * EuclideanSpace.single (0 : Fin 2) (1 : ℝ) i := rfl

/-- **Non-separable 2D realization on the closed unit disk**: `karakostasPlanarMap` and
`karakostasPlanarParam` satisfy every hypothesis of Karakostas' fixed-point theorem on
`D = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` with contraction constant `1 / 2 < 1`,
admit no additive decomposition `F x y = A x + B y` on `D ×ˢ closure (J '' D)`, and possess a
nonzero fixed point `z ∈ D` satisfying `F z (J z) = z`. -/
theorem exists_karakostas_planar_nonseparable_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closure (karakostasPlanarParam '' D)
    ContinuousOn karakostasPlanarParam D ∧
      IsCompact K ∧
      ContinuousOn (Function.uncurry karakostasPlanarMap) (D ×ˢ K) ∧
      (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → karakostasPlanarMap x y ∈ D) ∧
      IsEquicontractiveWith (1 / 2 : ℝ) D K karakostasPlanarMap ∧
      (¬ ∃ A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ∀ x ∈ D, ∀ y ∈ K, karakostasPlanarMap x y = A x + B y) ∧
      (∃ z ∈ D, z ≠ 0 ∧ karakostasPlanarMap z (karakostasPlanarParam z) = z) := by
  intro D K
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hJ_cont_glob : Continuous karakostasPlanarParam := by
    rw [funext karakostasPlanarParam_def]
    fun_prop
  have hJ_cont : ContinuousOn karakostasPlanarParam D := hJ_cont_glob.continuousOn
  have hJD_sub : karakostasPlanarParam '' D ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [karakostasPlanarParam_def]
    calc ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e₀‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • e₀‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖e₀‖ := by
        simp [norm_smul]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by
        rw [he₀_norm]
        linarith
      _ = 1 := by norm_num
  have hK_sub : K ⊆ D := closure_minimal hJD_sub isClosed_closedBall
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      isClosed_closure hK_sub
  have hdenom_ne : ∀ y : EuclideanSpace ℝ (Fin 2), 2 + ‖y‖ ≠ 0 := fun y ↦ by
    have : 0 ≤ ‖y‖ := norm_nonneg y
    linarith
  have hF_cont_glob : Continuous (Function.uncurry karakostasPlanarMap) := by
    have h_eq : Function.uncurry karakostasPlanarMap =
        fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (1 / (2 + ‖p.2‖)) • p.1 + (1 / 3 : ℝ) • p.2 := rfl
    rw [h_eq]
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / (2 + ‖p.2‖) : ℝ)) :=
      continuous_const.div (continuous_const.add continuous_snd.norm) (fun p ↦ hdenom_ne p.2)
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / (2 + ‖p.2‖)) • p.1) := hc1.smul continuous_fst
    have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 3 : ℝ) • p.2) := by fun_prop
    exact hc2.add hc3
  have hF_cont : ContinuousOn (Function.uncurry karakostasPlanarMap) (D ×ˢ K) :=
    hF_cont_glob.continuousOn
  have hcoeff_le : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / (2 + ‖y‖) ≤ 1 / 2 := fun y ↦ by
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcoeff_nn : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ 1 / (2 + ‖y‖) := fun y ↦ by
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
    positivity
  have hF_maps : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ K → karakostasPlanarMap x y ∈ D := by
    intro x hx y hy
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK_sub hy)
    rw [mem_closedBall_zero_iff, karakostasPlanarMap_def]
    calc ‖(1 / (2 + ‖y‖)) • x + (1 / 3 : ℝ) • y‖
        ≤ ‖(1 / (2 + ‖y‖)) • x‖ + ‖(1 / 3 : ℝ) • y‖ := norm_add_le _ _
      _ = (1 / (2 + ‖y‖)) * ‖x‖ + (1 / 3 : ℝ) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hcoeff_nn y),
          Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 3 : ℝ) * 1 := by
        nlinarith [hcoeff_le y, norm_nonneg x]
      _ ≤ 1 := by norm_num
  have hF_contr_half : IsEquicontractiveWith (1 / 2 : ℝ) D K karakostasPlanarMap := by
    rw [isEquicontractiveWith_iff_norm]
    intro y _ x₁ _ x₂ _
    have hdiff : karakostasPlanarMap x₁ y - karakostasPlanarMap x₂ y =
        (1 / (2 + ‖y‖)) • (x₁ - x₂) := by
      rw [karakostasPlanarMap_def, karakostasPlanarMap_def, add_sub_add_right_eq_sub, ← smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (hcoeff_nn y)]
    exact mul_le_mul_of_nonneg_right (hcoeff_le y) (norm_nonneg _)
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by simp [D]
  have hy₂_eq : karakostasPlanarParam 0 = (1 / 2 : ℝ) • e₀ := by
    ext i
    simp [e₀]
  have h_nonsep : ¬ ∃ A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ D, ∀ y ∈ K, karakostasPlanarMap x y = A x + B y := by
    rintro ⟨A, B, hAB⟩
    have hne₀D : -e₀ ∈ D := by simp [D, he₀_norm]
    have he₁D : e₁ ∈ D := by simp [D, he₁_norm]
    let y₁ := karakostasPlanarParam (-e₀)
    let y₂ := karakostasPlanarParam 0
    have hy₁K : y₁ ∈ K := subset_closure (mem_image_of_mem _ hne₀D)
    have hy₂K : y₂ ∈ K := subset_closure (mem_image_of_mem _ h0D)
    have hy₁_eq : y₁ = 0 := by
      ext i
      simp [y₁, e₀]
    have hy₂_eq' : y₂ = (1 / 2 : ℝ) • e₀ := hy₂_eq
    have hy₂_norm : ‖y₂‖ = 1 / 2 := by
      rw [hy₂_eq', norm_smul, he₀_norm]
      norm_num
    have h1 := congrArg (fun v ↦ v 1) (hAB e₁ he₁D y₁ hy₁K)
    have h2 := congrArg (fun v ↦ v 1) (hAB 0 h0D y₁ hy₁K)
    have h3 := congrArg (fun v ↦ v 1) (hAB e₁ he₁D y₂ hy₂K)
    have h4 := congrArg (fun v ↦ v 1) (hAB 0 h0D y₂ hy₂K)
    simp only [PiLp.add_apply, karakostasPlanarMap_apply] at h1 h2 h3 h4
    rw [hy₁_eq] at h1 h2
    rw [hy₂_norm, hy₂_eq'] at h3 h4
    have he₁1 : e₁ 1 = 1 := by simp [e₁]
    have he₀1 : e₀ 1 = 0 := by simp [e₀]
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, norm_zero, he₁1, he₀1]
      at h1 h2 h3 h4
    linarith
  obtain ⟨z, hzD, hz_fix⟩ := karakostasFixedPoint_closedBall_uncurry (by norm_num : (0 : ℝ) ≤ 1)
    hJ_cont hK_comp hF_cont hF_maps ⟨1 / 2, by norm_num, hF_contr_half⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz_fix
    have h0 := congrArg (fun v ↦ v 0) hz_fix
    rw [hy₂_eq] at h0
    have he₀0 : e₀ 0 = 1 := by simp [e₀]
    simp only [karakostasPlanarMap_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, he₀0]
      at h0
    norm_num at h0
  exact ⟨hJ_cont, hK_comp, hF_cont, hF_maps, hF_contr_half, h_nonsep, z, hzD, hz_ne, hz_fix⟩

/-- **Sharpness counterexample 1 (`k < 1` vs `k = 1`)**: on the nonempty closed convex set
`D = Set.Ici (0 : ℝ)`, `J x = 0` and `F x y = x + 1` satisfy continuity, compactness of
`closure (J '' D)`, invariance `MapsTo`, and `1`-equicontractivity
`IsEquicontractiveWith 1 D (closure (J '' D)) F`, yet `F z (J z) ≠ z` for all `z ∈ D`. -/
theorem exists_counterexample_karakostas_one_lipschitz :
    let D : Set ℝ := Ici 0
    let J : ℝ → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ → ℝ := fun x _ ↦ x + 1
    IsClosed D ∧ Convex ℝ D ∧ D.Nonempty ∧
      ContinuousOn J D ∧ IsCompact (closure (J '' D)) ∧
      ContinuousOn (Function.uncurry F) (D ×ˢ closure (J '' D)) ∧
      (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (J '' D) → F x y ∈ D) ∧
      IsEquicontractiveWith 1 D (closure (J '' D)) F ∧
      ∀ z ∈ D, F z (J z) ≠ z := by
  intro D J F
  have hD_ne : D.Nonempty := ⟨0, le_rfl⟩
  have hJ_img : J '' D = {0} := Nonempty.image_const hD_ne 0
  refine ⟨isClosed_Ici, convex_Ici 0, hD_ne, continuousOn_const, ?_,
    (continuous_fst.add continuous_const).continuousOn, ?_, ?_, ?_⟩
  · rw [hJ_img, closure_singleton]
    exact isCompact_singleton
  · intro x hx _ _
    change 0 ≤ x + 1
    have hx0 : 0 ≤ x := hx
    linarith
  · rw [isEquicontractiveWith_iff_norm]
    intro _ _ x₁ _ x₂ _
    simp [F]
  · intro z _ hz
    change z + 1 = z at hz
    linarith

/-- **Sharpness counterexample 2 (global vs bounded-subset compactness)**: on `D = Set.univ : Set ℝ`
with `J = id` and `F x y = y + 1`, `J` sends every bounded subset `S ⊆ D` to a set with compact
closure, and `F` is `0`-equicontractive (`0 < 1`), jointly continuous, and maps into `D`, yet
`closure (J '' D)` is not compact and `F z (J z) ≠ z` for all `z ∈ D`. -/
theorem exists_counterexample_karakostas_locally_compact_unbounded :
    let D : Set ℝ := univ
    let J : ℝ → ℝ := id
    let F : ℝ → ℝ → ℝ := fun _ y ↦ y + 1
    IsClosed D ∧ Convex ℝ D ∧ D.Nonempty ∧
      ContinuousOn J D ∧
      (∀ S ⊆ D, Bornology.IsBounded S → IsCompact (closure (J '' S))) ∧
      ¬ IsCompact (closure (J '' D)) ∧
      ContinuousOn (Function.uncurry F) (D ×ˢ closure (J '' D)) ∧
      (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (J '' D) → F x y ∈ D) ∧
      IsEquicontractiveWith 0 D (closure (J '' D)) F ∧
      ∀ z ∈ D, F z (J z) ≠ z := by
  intro D J F
  refine ⟨isClosed_univ, convex_univ, univ_nonempty, continuousOn_id, ?_, ?_,
    (continuous_snd.add continuous_const).continuousOn, fun _ _ _ _ ↦ mem_univ _, ?_, ?_⟩
  · intro S _ hS
    simpa [J] using hS.isCompact_closure
  · intro hcomp
    have huniv : closure (J '' D) = (univ : Set ℝ) := by simp [D, J]
    rw [huniv] at hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    have hmem : ‖max R 0 + 1‖ ≤ R :=
      mem_closedBall_zero_iff.1 (hR (mem_univ (max R 0 + 1)))
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    rw [Real.norm_of_nonneg hpos] at hmem
    linarith [le_max_left R 0]
  · rw [isEquicontractiveWith_iff_norm]
    intro _ _ _ _ _ _
    simp [F]
  · intro z _ hz
    change z + 1 = z at hz
    linarith

/-- **Sharpness counterexample 3 (domain invariance)**: on the nonempty compact convex interval
`D = Set.Icc (0 : ℝ) 1` with `J x = 0` and `F x y = 2`, every continuity, compactness, and strict
equicontractivity (`k = 0 < 1`) hypothesis holds, while domain invariance fails and no `z ∈ D`
satisfies `F z (J z) = z`. -/
theorem exists_counterexample_karakostas_without_invariance :
    let D : Set ℝ := Icc 0 1
    let J : ℝ → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    IsCompact D ∧ IsClosed D ∧ Convex ℝ D ∧ D.Nonempty ∧
      ContinuousOn J D ∧ IsCompact (closure (J '' D)) ∧
      ContinuousOn (Function.uncurry F) (D ×ˢ closure (J '' D)) ∧
      IsEquicontractiveWith 0 D (closure (J '' D)) F ∧
      ¬ (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ closure (J '' D) → F x y ∈ D) ∧
      ∀ z ∈ D, F z (J z) ≠ z := by
  intro D J F
  have hD_ne : D.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hJ_img : J '' D = {0} := Nonempty.image_const hD_ne 0
  refine ⟨isCompact_Icc, isClosed_Icc, convex_Icc 0 1, hD_ne, continuousOn_const, ?_,
    continuousOn_const, ?_, ?_, ?_⟩
  · rw [hJ_img, closure_singleton]
    exact isCompact_singleton
  · rw [isEquicontractiveWith_iff_norm]
    intro _ _ _ _ _ _
    simp [F]
  · intro hmaps
    have h0K : (0 : ℝ) ∈ closure (J '' D) := subset_closure ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := hmaps ⟨le_rfl, zero_le_one⟩ h0K
    linarith [h2.2]
  · intro z hz hfix
    change (2 : ℝ) = z at hfix
    linarith [hz.2]

end Witnesses

end FixedPoint
