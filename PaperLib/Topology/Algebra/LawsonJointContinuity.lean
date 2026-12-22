module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Namioka and Lawson Joint Continuity Theorems, Continuous Involutions, and Inverse Semigroups
This module establishes Namioka's joint continuity theorem for separately continuous maps into
pseudometric spaces, Lawson's joint continuity theorem at units of compact (and locally compact
regular) semitopological monoids acting on compact Hausdorff spaces, topological group corollaries
including Ellis's theorem for compact Hausdorff semitopological groups and closedness of the group
of units in compact Hausdorff topological monoids, continuous involution transfer between left and
right continuity, the topological inverse semigroup bridge via `Semigroup.HasUniqueInverses`, and
sharpness examples and counterexamples.

## Main declarations
- `TopologicalSpace.isGδ_setOf_forall_continuousAt_prod`,
  `TopologicalSpace.dense_setOf_forall_continuousAt_prod_of_secondCountable`,
  `TopologicalSpace.exists_nonempty_isOpen_dist_lt_of_separatelyContinuous_locallyCompact_regular`,
  `TopologicalSpace.dense_setOf_forall_continuousAt_prod`,
  `TopologicalSpace.mem_residual_setOf_forall_continuousAt_prod`,
  `TopologicalSpace.exists_dense_isGδ_continuousAt_prod`,
  `TopologicalSpace.exists_dense_isGδ_continuousAt_prod_real`: Namioka's joint continuity theorem.
- `MulAction.continuousAt_smul_of_isUnit`, `MulAction.continuousAt_smul_units`,
  `MulAction.continuous_smul_of_continuous_monoidHom`,
  `MulAction.continuousSMul_of_continuous_monoidHom`: Lawson's joint continuity theorem for
  separately continuous monoid actions on compact Hausdorff spaces.
- `Monoid.continuousAt_mul_left_of_isUnit`, `Monoid.continuousAt_mul_right_of_isUnit`,
  `Monoid.continuousAt_mul_left_units`, `Monoid.continuousAt_mul_right_units`,
  `Monoid.continuous_mul_left_of_continuous_monoidHom`,
  `Monoid.continuous_mul_right_of_continuous_monoidHom`, `Monoid.isTopologicalGroup_units`,
  `IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul`,
  `IsTopologicalAddGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousAdd`,
  `IsTopologicalGroup.of_locallyCompactSpace_t2Space_separatelyContinuousMul`,
  `IsTopologicalGroup.of_compactSpace_t2Space_separatelyContinuousMul`,
  `Monoid.isClosed_setOf_isUnit`, `Monoid.isUnit_of_dense_isUnit`,
  `Monoid.isUnit_of_denseRange_monoidHom`, `Monoid.groupOfDenseIsUnit`,
  `Monoid.isTopologicalGroup_of_dense_isUnit`,
  `Monoid.isTopologicalGroup_of_denseRange_monoidHom`: Lawson's theorem for monoid multiplication,
  Ellis's theorem, and compact topological monoids with dense units.
- `Semigroup.continuous_mul_left_star_iff`, `Semigroup.continuous_mul_right_star_iff`,
  `Semigroup.mem_topologicalCentre_iff_continuous_mul_right_star`,
  `Semigroup.separatelyContinuousMul_of_isRightTopologicalSemigroup_of_continuousStar`,
  `Semigroup.HasUniqueInverses.inv`, `InverseSemigroup.ext_of_toSemigroup_eq`,
  `Semigroup.existsUnique_inverseSemigroup_iff_hasUniqueInverses`,
  `Semigroup.IsInverseSemigroupContinuousInv`: continuous involution transfer and topological
  inverse semigroup theory via `Semigroup.HasUniqueInverses`.
- `Semigroup.OnePointAddInt` and concrete sharpness examples on `Circle`,
  `Multiplicative ℝ`, `Fin 2`, and `Semigroup.OnePointAddInt`.

## References

* K. L. Kozlov, A. G. Leiderman, *On two methods of constructing compactifications of
  topological groups*, arXiv:2507.10353 (2025) (source licensed under CC BY 4.0). -/

public section

open Filter Function Set Topology

/-! ### 1. Namioka's Joint Continuity Theorem -/

namespace TopologicalSpace

section Namioka

private def uniformOscillationSet {X Y Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Z]
    (f : X → Y → Z) (ε : ℝ) : Set X :=
  {x₀ : X | ∃ U ∈ 𝓝 x₀, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, dist (f x₁ y) (f x₂ y) < ε}

private lemma isOpen_uniformOscillationSet {X Y Z : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Z] (f : X → Y → Z) (ε : ℝ) :
    IsOpen (uniformOscillationSet f ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨U, hU, hbound⟩
  obtain ⟨W, hWU, hWopen, hx₀W⟩ := mem_nhds_iff.mp hU
  refine Filter.mem_of_superset (hWopen.mem_nhds hx₀W) fun x hx ↦ ?_
  exact ⟨W, hWopen.mem_nhds hx, fun x₁ hx₁ x₂ hx₂ y ↦ hbound x₁ (hWU hx₁) x₂ (hWU hx₂) y⟩

private lemma setOf_forall_continuousAt_prod_eq_iInter {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] {f : X → Y → Z}
    (hfy : ∀ x : X, Continuous (f x)) :
    {x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)} =
      ⋂ n : ℕ, uniformOscillationSet f (1 / ((n : ℝ) + 1)) := by
  ext x₀
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun hcont n ↦ ?_, fun hosc y₀ ↦ ?_⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hcover : ∀ y : Y, ∃ U : Set X, ∃ V : Set Y,
        IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y ∈ V ∧
          ∀ x' ∈ U, ∀ y' ∈ V, dist (f x' y') (f x₀ y) < (1 / ((n : ℝ) + 1)) / 4 := by
      intro y
      have hnhds : uncurry f ⁻¹' Metric.ball (f x₀ y) ((1 / ((n : ℝ) + 1)) / 4) ∈ 𝓝 (x₀, y) :=
        (hcont y) (Metric.ball_mem_nhds _ (by positivity))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨U', hU', V', hV', hsub⟩
      obtain ⟨U, hUU', hUopen, hx₀U⟩ := mem_nhds_iff.mp hU'
      obtain ⟨V, hVV', hVopen, hyV⟩ := mem_nhds_iff.mp hV'
      refine ⟨U, V, hUopen, hx₀U, hVopen, hyV, fun x' hx' y' hy' ↦ ?_⟩
      have hball : f x' y' ∈ Metric.ball (f x₀ y) ((1 / ((n : ℝ) + 1)) / 4) :=
        hsub (mk_mem_prod (hUU' hx') (hVV' hy'))
      exact Metric.mem_ball.mp hball
    choose U V hUopen hx₀U hVopen hyV hdist using hcover
    obtain ⟨F, hFcover⟩ := isCompact_univ.elim_finite_subcover V hVopen
      (fun y _ ↦ mem_iUnion.mpr ⟨y, hyV y⟩)
    refine ⟨⋂ y ∈ F, U y, (isOpen_biInter_finset fun y _ ↦ hUopen y).mem_nhds
      (mem_iInter₂.mpr fun y _ ↦ hx₀U y), fun x₁ hx₁ x₂ hx₂ y ↦ ?_⟩
    obtain ⟨y₁, hy₁F, hyV₁⟩ := mem_iUnion₂.mp (hFcover (mem_univ y))
    have hx₁U : x₁ ∈ U y₁ := mem_iInter₂.mp hx₁ y₁ hy₁F
    have hx₂U : x₂ ∈ U y₁ := mem_iInter₂.mp hx₂ y₁ hy₁F
    have hd1 := hdist y₁ x₁ hx₁U y hyV₁
    have hd2 := hdist y₁ x₂ hx₂U y hyV₁
    calc dist (f x₁ y) (f x₂ y)
      _ ≤ dist (f x₁ y) (f x₀ y₁) + dist (f x₀ y₁) (f x₂ y) := dist_triangle _ _ _
      _ = dist (f x₁ y) (f x₀ y₁) + dist (f x₂ y) (f x₀ y₁) := by rw [dist_comm (f x₀ y₁)]
      _ < (1 / ((n : ℝ) + 1)) / 4 + (1 / ((n : ℝ) + 1)) / 4 := add_lt_add hd1 hd2
      _ < 1 / ((n : ℝ) + 1) := by linarith
  · rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨U, hU, hbound⟩ := hosc n
    have hV : f x₀ ⁻¹' Metric.ball (f x₀ y₀) (ε / 2) ∈ 𝓝 y₀ :=
      (hfy x₀).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hU hV) ?_
    rintro ⟨x, y⟩ ⟨hxU, hyV⟩
    have hx₀U : x₀ ∈ U := mem_of_mem_nhds hU
    have hd1 : dist (f x y) (f x₀ y) < 1 / ((n : ℝ) + 1) := hbound x hxU x₀ hx₀U y
    have hd2 : dist (f x₀ y) (f x₀ y₀) < ε / 2 := Metric.mem_ball.mp (mem_preimage.mp hyV)
    calc dist (f x y) (f x₀ y₀)
      _ ≤ dist (f x y) (f x₀ y) + dist (f x₀ y) (f x₀ y₀) := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + ε / 2 := add_lt_add hd1 hd2
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

/-- For a map `f : X → Y → Z` into a pseudometric space `Z` over a compact space `Y` that is
continuous in its second argument, the set of points `x : X` at which `Function.uncurry f` is
jointly continuous along `{x} × Y` is a `Gδ` set in `X`. -/
theorem isGδ_setOf_forall_continuousAt_prod {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] {f : X → Y → Z}
    (hfy : ∀ x : X, Continuous (f x)) :
    IsGδ {x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)} := by
  rw [setOf_forall_continuousAt_prod_eq_iInter hfy]
  exact IsGδ.iInter fun n ↦ (isOpen_uniformOscillationSet f _).isGδ

private lemma dense_uniformOscillationSet_of_secondCountable_separable {X Y Z : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [PseudoMetricSpace Z] [SeparableSpace Z] {f : X → Y → Z}
    (hfx : ∀ y : Y, Continuous (fun x ↦ f x y)) (hfy : ∀ x : X, Continuous (f x))
    {ε : ℝ} (hε : 0 < ε) : Dense (uniformOscillationSet f ε) := by
  classical
  by_cases hX : IsEmpty X
  · intro x; exact hX.elim x
  rw [not_isEmpty_iff] at hX
  by_cases hY : IsEmpty Y
  · refine dense_iff_inter_open.mpr fun U _ ⟨x₀, hx₀⟩ ↦ ⟨x₀, hx₀, univ, univ_mem, ?_⟩
    intro _ _ _ _ y; exact hY.elim y
  rw [not_isEmpty_iff] at hY
  have hZ : Nonempty Z := ⟨f hX.some hY.some⟩
  obtain ⟨zSeq, hzDense⟩ := exists_dense_seq Z
  obtain ⟨B, hBcount, _, hBbasis⟩ := exists_countable_basis Y
  have hBne : B.Nonempty := by
    obtain ⟨b, hbB, _, _⟩ := hBbasis.mem_nhds_iff.mp (univ_mem (f := 𝓝 hY.some))
    exact ⟨b, hbB⟩
  obtain ⟨V, hVrange⟩ := hBcount.exists_eq_range hBne
  have hVopen : ∀ m : ℕ, IsOpen (V m) := fun m ↦ hBbasis.isOpen (hVrange ▸ mem_range_self m)
  let closedPiece (L : List (ℕ × ℕ)) : Set X :=
    if univ ⊆ ⋃ p ∈ L, V p.1 then
      ⋂ p ∈ L, ⋂ y ∈ V p.1, {x : X | dist (f x y) (zSeq p.2) ≤ ε / 3}
    else ∅
  have hClosed : ∀ L : List (ℕ × ℕ), IsClosed (closedPiece L) := fun L ↦ by
    dsimp only [closedPiece]
    split_ifs
    · exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_biInter fun y _ ↦
        isClosed_le ((hfx y).dist continuous_const) continuous_const
    · exact isClosed_empty
  have hCoverX : (⋃ L : List (ℕ × ℕ), closedPiece L) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hpt : ∀ y : Y, ∃ m k : ℕ, y ∈ V m ∧ ∀ y' ∈ V m, dist (f x y') (zSeq k) ≤ ε / 3 := by
      intro y
      obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hzDense (f x y)) (ε / 6) (by positivity)
      have hnhds : f x ⁻¹' Metric.ball (f x y) (ε / 6) ∈ 𝓝 y :=
        (hfy x).continuousAt (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨b, hbB, hyb, hbsub⟩ := hBbasis.mem_nhds_iff.mp hnhds
      obtain ⟨m, rfl⟩ := hVrange ▸ hbB
      refine ⟨m, k, hyb, fun y' hy' ↦ ?_⟩
      have hd1 : dist (f x y') (f x y) < ε / 6 := Metric.mem_ball.mp (mem_preimage.mp (hbsub hy'))
      calc dist (f x y') (zSeq k)
        _ ≤ dist (f x y') (f x y) + dist (f x y) (zSeq k) := dist_triangle _ _ _
        _ ≤ ε / 6 + ε / 6 := add_le_add hd1.le hk.le
        _ = ε / 3 := by ring
    choose mIdx kIdx hym hbound using hpt
    obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ V (mIdx y))
      (fun y ↦ hVopen (mIdx y)) (fun y _ ↦ mem_iUnion.mpr ⟨y, hym y⟩)
    let L : List (ℕ × ℕ) := S.toList.map fun y ↦ (mIdx y, kIdx y)
    have hLcov : (univ : Set Y) ⊆ ⋃ p ∈ L, V p.1 := by
      intro y hy
      obtain ⟨y₀, hy₀S, hyV₀⟩ := mem_iUnion₂.mp (hScover hy)
      exact mem_iUnion₂.mpr ⟨(mIdx y₀, kIdx y₀),
        List.mem_map.mpr ⟨y₀, Finset.mem_toList.mpr hy₀S, rfl⟩, hyV₀⟩
    refine mem_iUnion.mpr ⟨L, ?_⟩
    simp only [closedPiece, hLcov, ↓reduceIte, mem_iInter, mem_ofPred_eq]
    intro p hpL y hyVp
    obtain ⟨y₀, _, rfl⟩ := List.mem_map.mp hpL
    exact hbound y₀ y hyVp
  have hDenseInt : Dense (⋃ L : List (ℕ × ℕ), interior (closedPiece L)) :=
    dense_iUnion_interior_of_closed hClosed hCoverX
  refine hDenseInt.mono ?_
  rintro x₀ hx₀
  obtain ⟨L, hx₀L⟩ := mem_iUnion.mp hx₀
  have hLcov : (univ : Set Y) ⊆ ⋃ p ∈ L, V p.1 := by
    by_contra hncov
    simp only [closedPiece, hncov, ↓reduceIte, interior_empty, mem_empty_iff_false] at hx₀L
  refine ⟨interior (closedPiece L), isOpen_interior.mem_nhds hx₀L, fun x₁ hx₁ x₂ hx₂ y ↦ ?_⟩
  obtain ⟨p, hpL, hyVp⟩ := mem_iUnion₂.mp (hLcov (mem_univ y))
  have hx₁F : x₁ ∈ closedPiece L := interior_subset hx₁
  have hx₂F : x₂ ∈ closedPiece L := interior_subset hx₂
  simp only [closedPiece, hLcov, ↓reduceIte, mem_iInter, mem_ofPred_eq] at hx₁F hx₂F
  have hd1 : dist (f x₁ y) (zSeq p.2) ≤ ε / 3 := hx₁F p hpL y hyVp
  have hd2 : dist (f x₂ y) (zSeq p.2) ≤ ε / 3 := hx₂F p hpL y hyVp
  calc dist (f x₁ y) (f x₂ y)
    _ ≤ dist (f x₁ y) (zSeq p.2) + dist (zSeq p.2) (f x₂ y) := dist_triangle _ _ _
    _ = dist (f x₁ y) (zSeq p.2) + dist (f x₂ y) (zSeq p.2) := by rw [dist_comm (zSeq p.2)]
    _ ≤ ε / 3 + ε / 3 := add_le_add hd1 hd2
    _ < ε := by linarith

/-- **Kempisty–Namioka theorem (second-countable compact factor)**: if `X` is a Baire space, `Y` is
a second-countable compact space, and `Z` is a separable pseudometric space, then every separately
continuous map `f : X → Y → Z` is jointly continuous along `{x} × Y` on a dense subset of `X`. -/
theorem dense_setOf_forall_continuousAt_prod_of_secondCountable {X Y Z : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [PseudoMetricSpace Z] [SeparableSpace Z] {f : X → Y → Z}
    (hfx : ∀ y : Y, Continuous (fun x ↦ f x y)) (hfy : ∀ x : X, Continuous (f x)) :
    Dense {x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)} := by
  rw [setOf_forall_continuousAt_prod_eq_iInter hfy]
  exact dense_iInter_of_isOpen_nat (fun _ ↦ isOpen_uniformOscillationSet f _) fun n ↦
    dense_uniformOscillationSet_of_secondCountable_separable hfx hfy (by positivity)

private lemma dense_uniformOscillationSet_of_compact_metrizable {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MetricSpace Z] {f : X → Y → Z} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) {ε : ℝ} (hε : 0 < ε) :
    Dense (uniformOscillationSet f ε) := by
  classical
  by_cases hX : IsEmpty X
  · exact fun x ↦ hX.elim x
  rw [not_isEmpty_iff] at hX
  by_cases hY : IsEmpty Y
  · exact dense_iff_inter_open.mpr fun U _ ⟨x₀, hx₀⟩ ↦
      ⟨x₀, hx₀, univ, univ_mem, fun _ _ _ _ y ↦ hY.elim y⟩
  rw [not_isEmpty_iff] at hY
  obtain ⟨aSeq, haDense⟩ := exists_dense_seq X
  let Ψ : Y → ℕ → Z := fun y k ↦ f (aSeq k) y
  have hΨcont : Continuous Ψ := continuous_pi fun k ↦ hfy (aSeq k)
  let Y_A : Set (ℕ → Z) := range Ψ
  have _ : CompactSpace Y_A := isCompact_iff_compactSpace.mp (isCompact_range hΨcont)
  let qMap : Y → Y_A := rangeFactorization Ψ
  have hqQuot : IsQuotientMap qMap :=
    hΨcont.rangeFactorization.isClosedMap.isQuotientMap hΨcont.rangeFactorization
      rangeFactorization_surjective
  have hfactor : ∀ (x : X) {y₁ y₂ : Y}, Ψ y₁ = Ψ y₂ → f x y₁ = f x y₂ := fun x y₁ y₂ hΨeq ↦
    closure_minimal (by rintro _ ⟨k, rfl⟩; exact congrFun hΨeq k)
      (isClosed_eq (hfx y₁) (hfx y₂)) (haDense x)
  let fHat : X → Y_A → Z := fun x w ↦ f x w.property.choose
  have hfHat_eq : ∀ (x : X) (y : Y), fHat x (qMap y) = f x y :=
    fun x y ↦ hfactor x (qMap y).property.choose_spec
  have hfHat_x : ∀ w : Y_A, Continuous (fun x ↦ fHat x w) := fun w ↦ hfx w.property.choose
  have hfHat_y : ∀ x : X, Continuous (fHat x) := fun x ↦ by
    rw [hqQuot.continuous_iff]; exact (funext (hfHat_eq x) : fHat x ∘ qMap = f x) ▸ hfy x
  let Z₀ : Set Z := closure (⋃ k : ℕ, fHat (aSeq k) '' univ)
  have _ : SeparableSpace Z₀ :=
    (IsSeparable.iUnion fun k ↦ (isCompact_univ.isSeparable).image
      (hfHat_y (aSeq k))).closure.separableSpace
  have hmem_Z₀ : ∀ (x : X) (w : Y_A), fHat x w ∈ Z₀ := fun x w ↦ by
    have himg : fHat x w ∈ closure ((fun z ↦ fHat z w) '' range aSeq) :=
      image_closure_subset_closure_image (hfHat_x w) (mem_image_of_mem _ (haDense x))
    exact closure_mono
      (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact mem_iUnion.mpr ⟨k, w, mem_univ w, rfl⟩) himg
  let fHat₀ : X → Y_A → Z₀ := fun x w ↦ ⟨fHat x w, hmem_Z₀ x w⟩
  have hDense₀ : Dense (uniformOscillationSet fHat₀ ε) :=
    dense_uniformOscillationSet_of_secondCountable_separable
      (fun w ↦ (hfHat_x w).subtype_mk _) (fun x ↦ (hfHat_y x).subtype_mk _) hε
  refine hDense₀.mono ?_
  rintro x₀ ⟨U, hU, hbound⟩
  refine ⟨U, hU, fun x₁ hx₁ x₂ hx₂ y ↦ ?_⟩
  simpa only [Subtype.dist_eq, fHat₀, hfHat_eq] using hbound x₁ hx₁ x₂ hx₂ (qMap y)

private lemma dense_uniformOscillationSet_of_locallyCompact_regular {X Y Z : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MetricSpace Z] {f : X → Y → Z}
    (hfx : ∀ y : Y, Continuous (fun x ↦ f x y)) (hfy : ∀ x : X, Continuous (f x))
    {ε : ℝ} (hε : 0 < ε) : Dense (uniformOscillationSet f ε) := by
  classical
  rw [dense_iff_inter_open]
  rintro U₀ hU₀open ⟨p₀, hp₀U₀⟩
  by_contra hEmpty
  have hDisj : Disjoint ({p₀} : Set X) U₀ᶜ :=
    disjoint_singleton_left.mpr (notMem_compl_iff.mpr hp₀U₀)
  obtain ⟨φ₀, hφ₀_one, hφ₀_zero, hφ₀_supp, -⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU₀open.isClosed_compl hDisj
  let K₀ : Set X := tsupport φ₀
  have _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hφ₀_supp
  have hp₀_one : φ₀ p₀ = 1 := hφ₀_one (mem_singleton p₀)
  have hpos_sub_U₀ : ∀ x : X, 0 < φ₀ x → x ∈ U₀ := by
    intro x hpos
    by_contra hxU₀
    have hz : φ₀ x = 0 := hφ₀_zero hxU₀
    linarith
  have hpos_mem_K₀ : ∀ x : X, 0 < φ₀ x → x ∈ K₀ :=
    fun x hpos ↦ subset_tsupport φ₀ (ne_of_gt hpos)
  by_cases hY : IsEmpty Y
  · exact hEmpty ⟨p₀, hp₀U₀, univ, univ_mem, fun _ _ _ _ y ↦ hY.elim y⟩
  rw [not_isEmpty_iff] at hY
  let projMap (S : Set Y) : K₀ → ℝ × (S → Z) := fun x ↦ (φ₀ x.val, fun b ↦ f x.val b.val)
  have hprojMap_cont : ∀ S : Set Y, Continuous (projMap S) := fun S ↦
    (φ₀.continuous.comp continuous_subtypeVal).prodMk
      (continuous_pi fun b ↦ (hfx b.val).comp continuous_subtypeVal)
  have hCompactRange : ∀ S : Set Y, CompactSpace (range (projMap S)) := fun S ↦
    isCompact_iff_compactSpace.mp (isCompact_range (hprojMap_cont S))
  have hSecondCount : ∀ (S : Set Y), S.Countable →
      SecondCountableTopology (range (projMap S)) := fun S hS ↦ by
    let _ : Countable S := hS.to_subtype
    let _ : CompactSpace (range (projMap S)) := hCompactRange S
    infer_instance
  let nextSet (S : Set Y) (hS : S.Countable) : Set Y :=
    let _ : SecondCountableTopology (range (projMap S)) := hSecondCount S hS
    let BS : Set (Set (range (projMap S))) :=
      Classical.choose (exists_countable_basis (range (projMap S)))
    let witnessY (Ω : Set (range (projMap S))) : Y :=
      if h : ∃ y : Y, ∃ x₁ x₂ : K₀,
          0 < φ₀ x₁.val ∧ 0 < φ₀ x₂.val ∧
            (⟨projMap S x₁, mem_range_self x₁⟩ : range (projMap S)) ∈ Ω ∧
            (⟨projMap S x₂, mem_range_self x₂⟩ : range (projMap S)) ∈ Ω ∧
            3 * ε / 4 ≤ dist (f x₁.val y) (f x₂.val y)
      then h.choose else hY.some
    S ∪ witnessY '' BS
  have hnext_sub : ∀ (S : Set Y) (hS : S.Countable), S ⊆ nextSet S hS :=
    fun _ _ ↦ subset_union_left
  have hnext_count : ∀ (S : Set Y) (hS : S.Countable), (nextSet S hS).Countable := by
    intro S hS
    let _ : SecondCountableTopology (range (projMap S)) := hSecondCount S hS
    exact hS.union ((Classical.choose_spec (exists_countable_basis (range (projMap S)))).1.image _)
  let Bseq : ℕ → {S : Set Y // S.Countable} :=
    Nat.rec ⟨{hY.some}, countable_singleton _⟩ fun _ p ↦ ⟨nextSet p.val p.property, hnext_count
        p.val p.property⟩
  have hBmono : Monotone (fun n ↦ (Bseq n).val) :=
    monotone_nat_of_le_succ fun n ↦ hnext_sub (Bseq n).val (Bseq n).property
  let Binf : Set Y := ⋃ n : ℕ, (Bseq n).val
  have hBinf_count : Binf.Countable := countable_iUnion fun n ↦ (Bseq n).property
  let _ : Countable Binf := hBinf_count.to_subtype
  let Y₀ : Set Y := closure Binf
  let _ : CompactSpace Y₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let projInf : K₀ → ℝ × (Binf → Z) := projMap Binf
  have hprojInf_cont : Continuous projInf := hprojMap_cont Binf
  let Xinf : Set (ℝ × (Binf → Z)) := range projInf
  let _ : CompactSpace Xinf := hCompactRange Binf
  let qInf : K₀ → Xinf := rangeFactorization projInf
  have hqInf_cont : Continuous qInf := hprojInf_cont.rangeFactorization
  have hqInf_quot : IsQuotientMap qInf :=
    hqInf_cont.isClosedMap.isQuotientMap hqInf_cont rangeFactorization_surjective
  have hfactorK : ∀ {x₁ x₂ : K₀}, projInf x₁ = projInf x₂ → ∀ y ∈ Y₀, f x₁.val y = f x₂.val y := by
    intro x₁ x₂ hpeq y hyY₀
    have hcl : IsClosed {y' : Y | f x₁.val y' = f x₂.val y'} :=
        isClosed_eq (hfy x₁.val) (hfy x₂.val)
    have hsub : Binf ⊆ {y' : Y | f x₁.val y' = f x₂.val y'} := fun b hb ↦
      congrFun (congrArg Prod.snd hpeq) ⟨b, hb⟩
    exact closure_minimal hsub hcl hyY₀
  let fTilde : Xinf → Y₀ → Z := fun z y ↦ f z.property.choose.val y.val
  have hfTilde_eq : ∀ (x : K₀) (y : Y₀), fTilde (qInf x) y = f x.val y.val :=
    fun x y ↦ hfactorK (qInf x).property.choose_spec y.val y.property
  have hfTilde_x : ∀ y : Y₀, Continuous (fun z : Xinf ↦ fTilde z y) := fun y ↦ by
    rw [hqInf_quot.continuous_iff]
    have heq : (fun z ↦ fTilde z y) ∘ qInf = fun x : K₀ ↦ f x.val y.val :=
      funext fun x ↦ hfTilde_eq x y
    rw [heq]
    exact (hfx y.val).comp continuous_subtypeVal
  have hfTilde_y : ∀ z : Xinf, Continuous (fTilde z) :=
    fun z ↦ (hfy z.property.choose.val).comp continuous_subtypeVal
  let Ω₀ : Set Xinf := {z : Xinf | 0 < z.val.1}
  have hΩ₀_open : IsOpen Ω₀ :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtypeVal)
  have hp₀K₀ : p₀ ∈ K₀ := hpos_mem_K₀ p₀ (by linarith)
  have hΩ₀_ne : Ω₀.Nonempty := ⟨qInf ⟨p₀, hp₀K₀⟩, by simp [Ω₀, qInf, projInf, projMap, hp₀_one]⟩
  have hDenseTilde : Dense (uniformOscillationSet fTilde (ε / 2)) :=
    dense_uniformOscillationSet_of_compact_metrizable hfTilde_x hfTilde_y (half_pos hε)
  obtain ⟨z₀, hz₀Ω₀, Utilde, hUtilde_nhds, hUtilde_osc⟩ :=
    dense_iff_inter_open.mp hDenseTilde Ω₀ hΩ₀_open hΩ₀_ne
  obtain ⟨Wtilde, hWsubU, hWopen, hz₀W⟩ := mem_nhds_iff.mp hUtilde_nhds
  let W : Set Xinf := Ω₀ ∩ Wtilde
  have hW_open : IsOpen W := hΩ₀_open.inter hWopen
  have hz₀_mem_W : z₀ ∈ W := ⟨hz₀Ω₀, hz₀W⟩
  obtain ⟨x₀K, hx₀K_eq⟩ := z₀.property
  have hφ₀_x₀ : 0 < φ₀ x₀K.val := by
    have : z₀ ∈ Ω₀ := hz₀Ω₀
    simpa [Ω₀, ← hx₀K_eq, projInf, projMap] using this
  obtain ⟨Amb, hAmb_open, hW_eq⟩ := isOpen_induced_iff.mp hW_open
  have hprojx₀_Amb : projInf x₀K ∈ Amb := by
    have : z₀ ∈ Subtype.val ⁻¹' Amb := hW_eq ▸ hz₀_mem_W
    simpa [← hx₀K_eq] using this
  have hAmb_nhds : Amb ∈ 𝓝 (projInf x₀K) := hAmb_open.mem_nhds hprojx₀_Amb
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hAmb_nhds
  rcases hAmb_nhds with ⟨Iset, hI_nhds, Pset, hP_nhds, hIP_sub⟩
  rw [nhds_pi, Filter.mem_pi] at hP_nhds
  rcases hP_nhds with ⟨Ffin, hF_finite, Vcoord, hV_nhds, hF_sub⟩
  obtain ⟨n, hnF⟩ : ∃ n : ℕ, ∀ b ∈ Ffin, b.val ∈ (Bseq n).val := by
    choose idx hidx using fun b : Binf ↦ mem_iUnion.mp b.property
    exact ⟨hF_finite.toFinset.sup idx, fun b hb ↦
      hBmono (Finset.le_sup (hF_finite.mem_toFinset.mpr hb)) (hidx b)⟩
  let S := (Bseq n).val
  have hS : S.Countable := (Bseq n).property
  let XS : Set (ℝ × (S → Z)) := range (projMap S)
  let _ : SecondCountableTopology XS := hSecondCount S hS
  obtain ⟨Io, hIo_sub, hIo_open, hx₀_Io⟩ := mem_nhds_iff.mp hI_nhds
  choose Vo hVo_sub hVo_open hx₀_Vo using fun b : Binf ↦ mem_nhds_iff.mp (hV_nhds b)
  let _ : Finite Ffin := hF_finite.to_subtype
  let CylS : Set (ℝ × (S → Z)) :=
    (Io ∩ Ioi 0) ×ˢ {g : S → Z | ∀ b : Ffin, g ⟨b.val.val, hnF b.val b.property⟩ ∈ Vo b.val}
  have hCylS_open : IsOpen CylS := by
    refine (hIo_open.inter isOpen_Ioi).prod ?_
    have : {g : S → Z | ∀ b : Ffin, g ⟨b.val.val, hnF b.val b.property⟩ ∈ Vo b.val} =
        ⋂ b : Ffin, (fun g : S → Z ↦ g ⟨b.val.val, hnF b.val b.property⟩) ⁻¹' Vo b.val := by
      ext g; simp
    rw [this]
    exact isOpen_iInter_of_finite fun b ↦
      (hVo_open b.val).preimage (continuous_apply (⟨b.val.val, hnF b.val b.property⟩ : S))
  let CylXS : Set XS := Subtype.val ⁻¹' CylS
  have hCylXS_open : IsOpen CylXS := hCylS_open.preimage continuous_subtypeVal
  have hx₀_CylXS : (⟨projMap S x₀K, mem_range_self x₀K⟩ : XS) ∈ CylXS :=
    ⟨⟨hx₀_Io, hφ₀_x₀⟩, fun b ↦ hx₀_Vo b.val⟩
  let BS_spec := Classical.choose_spec (exists_countable_basis XS)
  let BS := Classical.choose (exists_countable_basis XS)
  obtain ⟨Ω, hΩ_BS, hx₀_Ω, hΩ_sub_Cyl⟩ :=
    BS_spec.2.2.mem_nhds_iff.mp (hCylXS_open.mem_nhds hx₀_CylXS)
  have hCyl_to_W : ∀ x : K₀, (⟨projMap S x, mem_range_self x⟩ : XS) ∈ Ω → qInf x ∈ W := by
    intro x hxΩ
    have hxCyl : projMap S x ∈ CylS := hΩ_sub_Cyl hxΩ
    have hxAmb : projInf x ∈ Amb := by
      refine hIP_sub ⟨hIo_sub hxCyl.1.1, hF_sub fun b hb ↦ ?_⟩
      exact hVo_sub b (hxCyl.2 ⟨b, hb⟩)
    have hqAmb : (qInf x : ℝ × (Binf → Z)) ∈ Amb := hxAmb
    exact hW_eq ▸ hqAmb
  obtain ⟨AmbS, hAmbS_open, hΩ_eq⟩ := isOpen_induced_iff.mp (BS_spec.2.2.isOpen hΩ_BS)
  let projS_full : X → ℝ × (S → Z) := fun x ↦ (φ₀ x, fun b ↦ f x b.val)
  have hprojS_full_cont : Continuous projS_full :=
    φ₀.continuous.prodMk (continuous_pi fun b ↦ hfx b.val)
  let Vnm : Set X := {x : X | 0 < φ₀ x} ∩ projS_full ⁻¹' AmbS
  have hVnm_open : IsOpen Vnm :=
    (isOpen_lt continuous_const φ₀.continuous).inter (hAmbS_open.preimage hprojS_full_cont)
  have hx₀_Vnm : x₀K.val ∈ Vnm := by
    refine ⟨hφ₀_x₀, ?_⟩
    have : (⟨projMap S x₀K, mem_range_self x₀K⟩ : XS) ∈ Subtype.val ⁻¹' AmbS := hΩ_eq ▸ hx₀_Ω
    exact this
  have hVnm_not_osc : x₀K.val ∉ uniformOscillationSet f ε := fun hmem ↦
    hEmpty ⟨x₀K.val, hpos_sub_U₀ x₀K.val hφ₀_x₀, hmem⟩
  have hex_bad : ∃ y : Y, ∃ x₁ x₂ : K₀,
      0 < φ₀ x₁.val ∧ 0 < φ₀ x₂.val ∧ (⟨projMap S x₁, mem_range_self x₁⟩ : XS) ∈ Ω ∧
        (⟨projMap S x₂, mem_range_self x₂⟩ : XS) ∈ Ω ∧
            3 * ε / 4 ≤ dist (f x₁.val y) (f x₂.val y) := by
    by_contra! hgood
    refine hVnm_not_osc ⟨Vnm, hVnm_open.mem_nhds hx₀_Vnm, fun x₁ hx₁ x₂ hx₂ y ↦ ?_⟩
    have hx₁K : x₁ ∈ K₀ := hpos_mem_K₀ x₁ hx₁.1
    have hx₂K : x₂ ∈ K₀ := hpos_mem_K₀ x₂ hx₂.1
    have hx₁Ω : (⟨projMap S ⟨x₁, hx₁K⟩, mem_range_self _⟩ : XS) ∈ Ω := hΩ_eq ▸ hx₁.2
    have hx₂Ω : (⟨projMap S ⟨x₂, hx₂K⟩, mem_range_self _⟩ : XS) ∈ Ω := hΩ_eq ▸ hx₂.2
    exact (hgood y ⟨x₁, hx₁K⟩ ⟨x₂, hx₂K⟩ hx₁.1 hx₂.1 hx₁Ω hx₂Ω).trans_le (by linarith)
  let y_wit : Y := hex_bad.choose
  obtain ⟨x₁K, x₂K, _, _, hx₁Ω, hx₂Ω, hdist_ge⟩ := hex_bad.choose_spec
  have hy_next : y_wit ∈ (Bseq (n + 1)).val := by
    change y_wit ∈ nextSet S hS
    refine Or.inr ⟨Ω, hΩ_BS, ?_⟩
    exact dite_eq_left_of_eq_true (eq_true hex_bad)
  have hy_Y₀ : y_wit ∈ Y₀ := subset_closure (mem_iUnion.mpr ⟨n + 1, hy_next⟩)
  have hq₁W : qInf x₁K ∈ Utilde := hWsubU (hCyl_to_W x₁K hx₁Ω).2
  have hq₂W : qInf x₂K ∈ Utilde := hWsubU (hCyl_to_W x₂K hx₂Ω).2
  have hdist_lt : dist (f x₁K.val y_wit) (f x₂K.val y_wit) < ε / 2 := by
    simpa only [hfTilde_eq] using hUtilde_osc (qInf x₁K) hq₁W (qInf x₂K) hq₂W ⟨y_wit, hy_Y₀⟩
  linarith

private lemma dense_uniformOscillationSet_pseudoMetric {X Y Z : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [PseudoMetricSpace Z] {f : X → Y → Z} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) {ε : ℝ} (hε : 0 < ε) :
    Dense (uniformOscillationSet f ε) := by
  let fQ : X → Y → SeparationQuotient Z := fun x y ↦ SeparationQuotient.mk (f x y)
  have hDenseQ := dense_uniformOscillationSet_of_locallyCompact_regular (f := fQ)
    (fun y ↦ SeparationQuotient.continuous_mk.comp (hfx y))
    (fun x ↦ SeparationQuotient.continuous_mk.comp (hfy x)) hε
  refine hDenseQ.mono ?_
  rintro x₀ ⟨U, hU, hbound⟩
  refine ⟨U, hU, fun x₁ hx₁ x₂ hx₂ y ↦ ?_⟩
  simpa only [fQ, SeparationQuotient.dist_mk] using hbound x₁ hx₁ x₂ hx₂ y

/-- For a separately continuous map `f : X → Y → Z` from a locally compact regular space `X` and
a compact space `Y` into a pseudometric space `Z`, every nonempty open set `U₀ ⊆ X` and every
`ε > 0` admit a nonempty open subset `U ⊆ U₀` on which `f` has oscillation `< ε` in its first
variable uniformly across all `y : Y`. -/
theorem exists_nonempty_isOpen_dist_lt_of_separatelyContinuous_locallyCompact_regular
    {X Y Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] {f : X → Y → Z}
    (hfx : ∀ y : Y, Continuous (fun x ↦ f x y)) (hfy : ∀ x : X, Continuous (f x))
    {U₀ : Set X} (hOU₀ : IsOpen U₀) (hU₀ : U₀.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ U₀ ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, dist (f x₁ y) (f x₂ y) < ε := by
  obtain ⟨x₀, hx₀U₀, U₁, hU₁_nhds, hbound⟩ := dense_iff_inter_open.mp
    (dense_uniformOscillationSet_pseudoMetric hfx hfy hε) U₀ hOU₀ hU₀
  obtain ⟨W, hWU₁, hWopen, hx₀W⟩ := mem_nhds_iff.mp hU₁_nhds
  exact ⟨W ∩ U₀, hWopen.inter hOU₀, ⟨x₀, hx₀W, hx₀U₀⟩, inter_subset_right,
    fun x₁ hx₁ x₂ hx₂ y ↦ hbound x₁ (hWU₁ hx₁.1) x₂ (hWU₁ hx₂.1) y⟩

/-- **Namioka's joint continuity theorem**: if `X` is a locally compact regular space (in
particular, any locally compact Hausdorff or compact Hausdorff space), `Y` is a compact space, and
`Z` is a pseudometric space, then every separately continuous map `f : X → Y → Z` is jointly
continuous along `{x} × Y` on a dense subset of `X`. -/
theorem dense_setOf_forall_continuousAt_prod {X Y Z : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [PseudoMetricSpace Z] {f : X → Y → Z} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) :
    Dense {x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)} := by
  rw [setOf_forall_continuousAt_prod_eq_iInter hfy]
  exact dense_iInter_of_isOpen_nat (fun _ ↦ isOpen_uniformOscillationSet f _) fun n ↦
    dense_uniformOscillationSet_pseudoMetric hfx hfy (by positivity)

/-- Under the hypotheses of Namioka's theorem, the set of points `x : X` at which
`Function.uncurry f` is jointly continuous along `{x} × Y` belongs to the residual filter on `X`. -/
theorem mem_residual_setOf_forall_continuousAt_prod {X Y Z : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [PseudoMetricSpace Z] {f : X → Y → Z} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) :
    {x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)} ∈ residual X :=
  mem_residual.mpr ⟨_, Subset.rfl, isGδ_setOf_forall_continuousAt_prod hfy,
    dense_setOf_forall_continuousAt_prod hfx hfy⟩

/-- **Namioka's joint continuity theorem (dense `Gδ` form)**: for a separately continuous map
`f : X → Y → Z` from a locally compact regular space `X` and a compact space `Y` into a
pseudometric space `Z`, there exists a dense `Gδ` subset `G ⊆ X` at all points of which
`Function.uncurry f` is jointly continuous along `{x} × Y`. -/
theorem exists_dense_isGδ_continuousAt_prod {X Y Z : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [PseudoMetricSpace Z] {f : X → Y → Z} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) :
    ∃ G : Set X, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, ∀ y : Y, ContinuousAt (uncurry f) (x, y) :=
  ⟨{x : X | ∀ y : Y, ContinuousAt (uncurry f) (x, y)},
    dense_setOf_forall_continuousAt_prod hfx hfy,
    isGδ_setOf_forall_continuousAt_prod hfy, fun _ hx ↦ hx⟩

/-- **Namioka's joint continuity theorem (real-valued specialization)**: for a separately
continuous function `f : X → Y → ℝ` from a locally compact regular space `X` and a compact space
`Y`, there exists a dense `Gδ` subset `G ⊆ X` such that `Function.uncurry f` is jointly continuous
at `(x, y)` for every `x ∈ G` and every `y : Y`. -/
theorem exists_dense_isGδ_continuousAt_prod_real {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y → ℝ} (hfx : ∀ y : Y, Continuous (fun x ↦ f x y))
    (hfy : ∀ x : X, Continuous (f x)) :
    ∃ G : Set X, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, ∀ y : Y, ContinuousAt (uncurry f) (x, y) :=
  exists_dense_isGδ_continuousAt_prod hfx hfy

end Namioka

end TopologicalSpace

/-! ### 2. Lawson's Joint Continuity Theorem for Monoid Actions -/

namespace MulAction

/-- **Lawson's joint continuity theorem for monoid actions**: if a locally compact regular monoid
`M` with separately continuous multiplication acts on a compact Hausdorff space `X` by separately
continuous maps, then `(m, x) ↦ m • x` is jointly continuous at `(u, x₀)` for every unit `u` of
`M` and every `x₀ : X`. -/
theorem continuousAt_smul_of_isUnit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [LocallyCompactSpace M] [RegularSpace M] [SeparatelyContinuousMul M]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction M X]
    (hsmul_left : ∀ m : M, Continuous (fun x : X ↦ m • x))
    (hsmul_right : ∀ x : X, Continuous (fun m : M ↦ m • x))
    {u : M} (hu : IsUnit u) (x₀ : X) :
    ContinuousAt (fun p : M × X ↦ p.1 • p.2) (u, x₀) := by
  classical
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro ℱ hℱ
  let actMap : M × X → X := fun p ↦ p.1 • p.2
  obtain ⟨z₀, -, hz₀_le⟩ :=
    isCompact_iff_ultrafilter_le_nhds'.mp isCompact_univ (ℱ.map actMap) univ_mem
  have hz₀_tendsto : Tendsto actMap (ℱ : Filter (M × X)) (𝓝 z₀) := hz₀_le
  suffices hz_eq : z₀ = u • x₀ by rwa [hz_eq] at hz₀_tendsto
  by_contra hz_ne
  rw [nhds_prod_eq] at hℱ
  have hfst : Tendsto Prod.fst (ℱ : Filter (M × X)) (𝓝 u) :=
    tendsto_fst.mono_left hℱ
  have hsnd : Tendsto Prod.snd (ℱ : Filter (M × X)) (𝓝 x₀) :=
    tendsto_snd.mono_left hℱ
  let uInv : M := ↑hu.unit⁻¹
  have hu_val : (hu.unit : M) = u := hu.unit_spec
  have hu_left : uInv * u = 1 := by rw [← hu_val, Units.inv_mul]
  have hu_right : u * uInv = 1 := by rw [← hu_val, Units.mul_inv]
  let y₀ : X := uInv • z₀
  have hy₀_ne : y₀ ≠ x₀ := fun hyeq ↦ hz_ne <| by
    calc z₀ = (1 : M) • z₀ := (one_smul M z₀).symm
      _ = (u * uInv) • z₀ := by rw [hu_right]
      _ = u • y₀ := mul_smul u uInv z₀
      _ = u • x₀ := by rw [hyeq]
  let sMap : M × X → M := fun p ↦ uInv * p.1
  have hs_tendsto : Tendsto sMap (ℱ : Filter (M × X)) (𝓝 1) := by
    rw [← hu_left]
    exact ((continuous_const_mul uInv).tendsto u).comp hfst
  have hsy_tendsto : Tendsto (fun p : M × X ↦ sMap p • p.2) (ℱ : Filter (M × X)) (𝓝 y₀) := by
    have heq : (fun p : M × X ↦ sMap p • p.2) = fun p ↦ uInv • actMap p :=
      funext fun p ↦ mul_smul uInv p.1 p.2
    rw [heq]
    exact ((hsmul_left uInv).tendsto z₀).comp hz₀_tendsto
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀)) (isClosed_singleton (x := y₀))
    (disjoint_singleton.mpr hy₀_ne.symm)
  have hgx₀ : g x₀ = 0 := hg0 (mem_singleton x₀)
  have hgy₀ : g y₀ = 1 := hg1 (mem_singleton y₀)
  let F : M → X → ℝ := fun m x ↦ g (m • x)
  have hFx : ∀ x : X, Continuous (fun m : M ↦ F m x) :=
    fun x ↦ g.continuous.comp (hsmul_right x)
  have hFy : ∀ m : M, Continuous (F m) :=
    fun m ↦ g.continuous.comp (hsmul_left m)
  obtain ⟨Gset, hG_dense, -, hG_cont⟩ :=
    TopologicalSpace.exists_dense_isGδ_continuousAt_prod_real hFx hFy
  let U₁ : Set M := {m : M | F m x₀ < 1 / 3 ∧ 2 / 3 < F m y₀}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt (hFx x₀) continuous_const).inter (isOpen_lt continuous_const (hFx y₀))
  have h1_mem_U₁ : (1 : M) ∈ U₁ := by
    simp only [U₁, F, mem_ofPred_eq, one_smul, hgx₀, hgy₀]
    norm_num
  obtain ⟨m₀, hm₀U₁, hm₀G⟩ := dense_iff_inter_open.mp hG_dense U₁ hU₁_open ⟨1, h1_mem_U₁⟩
  have hm₀_ms : Tendsto (fun p : M × X ↦ (m₀ * sMap p, p.2)) (ℱ : Filter (M × X)) (𝓝 (m₀, x₀)) := by
    have hms : Tendsto (fun p : M × X ↦ m₀ * sMap p) (ℱ : Filter (M × X)) (𝓝 (m₀ * 1)) :=
      ((continuous_const_mul m₀).tendsto 1).comp hs_tendsto
    rw [mul_one] at hms
    exact hms.prodMk_nhds hsnd
  have hlim_left : Tendsto (fun p : M × X ↦ F (m₀ * sMap p) p.2)
      (ℱ : Filter (M × X)) (𝓝 (F m₀ x₀)) :=
    (hG_cont m₀ hm₀G x₀).tendsto.comp hm₀_ms
  have hlim_right : Tendsto (fun p : M × X ↦ F (m₀ * sMap p) p.2)
      (ℱ : Filter (M × X)) (𝓝 (F m₀ y₀)) := by
    have heq : (fun p : M × X ↦ F (m₀ * sMap p) p.2) = fun p ↦ F m₀ (sMap p • p.2) :=
      funext fun p ↦ congrArg g (mul_smul m₀ (sMap p) p.2)
    rw [heq]
    exact ((hFy m₀).tendsto y₀).comp hsy_tendsto
  have heq_lim : F m₀ x₀ = F m₀ y₀ := tendsto_nhds_unique hlim_left hlim_right
  linarith [hm₀U₁.1, hm₀U₁.2]

/-- Explicit units specialization of `MulAction.continuousAt_smul_of_isUnit`: `(m, x) ↦ m • x` is
jointly continuous at `((u : M), x₀)` for every `u : Mˣ` and `x₀ : X`. -/
theorem continuousAt_smul_units {M X : Type*} [Monoid M] [TopologicalSpace M]
    [LocallyCompactSpace M] [RegularSpace M] [SeparatelyContinuousMul M]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction M X]
    (hsmul_left : ∀ m : M, Continuous (fun x : X ↦ m • x))
    (hsmul_right : ∀ x : X, Continuous (fun m : M ↦ m • x))
    (u : Mˣ) (x₀ : X) :
    ContinuousAt (fun p : M × X ↦ p.1 • p.2) (u, x₀) :=
  continuousAt_smul_of_isUnit hsmul_left hsmul_right u.isUnit x₀

/-- If `φ : G →* M` is a continuous monoid homomorphism from a group `G` equipped with a topology
into a locally compact regular monoid `M` with separately continuous multiplication acting
separately continuously on a compact Hausdorff space `X`, then `(g, x) ↦ φ g • x` is jointly
continuous on `G × X`. -/
theorem continuous_smul_of_continuous_monoidHom {G M X : Type*} [Group G] [TopologicalSpace G]
    [Monoid M] [TopologicalSpace M] [LocallyCompactSpace M] [RegularSpace M]
    [SeparatelyContinuousMul M] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction M X]
    (hsmul_left : ∀ m : M, Continuous (fun x : X ↦ m • x))
    (hsmul_right : ∀ x : X, Continuous (fun m : M ↦ m • x))
    {φ : G →* M} (hφ : Continuous φ) :
    Continuous (fun p : G × X ↦ φ p.1 • p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g, x⟩
  have hact : ContinuousAt (fun q : M × X ↦ q.1 • q.2) (φ g, x) :=
    continuousAt_smul_of_isUnit hsmul_left hsmul_right ((Group.isUnit g).map φ) x
  have hmap : ContinuousAt (fun p : G × X ↦ (φ p.1, p.2)) (g, x) :=
    ((hφ.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact ContinuousAt.comp' (f := fun p : G × X ↦ (φ p.1, p.2))
    (g := fun q : M × X ↦ q.1 • q.2) hact hmap

/-- Induced `ContinuousSMul G X` along a continuous monoid homomorphism `φ : G →* M` into a locally
compact regular monoid `M` with separately continuous multiplication acting separately continuously
on a compact Hausdorff space `X`. -/
theorem continuousSMul_of_continuous_monoidHom {G M X : Type*} [Group G] [TopologicalSpace G]
    [Monoid M] [TopologicalSpace M] [LocallyCompactSpace M] [RegularSpace M]
    [SeparatelyContinuousMul M] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction M X] [SMul G X]
    (hsmul_left : ∀ m : M, Continuous (fun x : X ↦ m • x))
    (hsmul_right : ∀ x : X, Continuous (fun m : M ↦ m • x))
    {φ : G →* M} (hφ : Continuous φ) (hcompat : ∀ (g : G) (x : X), g • x = φ g • x) :
    ContinuousSMul G X := by
  refine ⟨?_⟩
  have heq : (fun p : G × X ↦ p.1 • p.2) = fun p : G × X ↦ φ p.1 • p.2 :=
    funext fun p ↦ hcompat p.1 p.2
  rw [heq]
  exact continuous_smul_of_continuous_monoidHom hsmul_left hsmul_right hφ

end MulAction

/-! ### 3. Lawson's Theorem for Monoid Multiplication, Ellis's Theorem, and Dense Units -/

namespace Monoid

/-- **Lawson's joint continuity theorem (left-unit multiplication)**: in a compact Hausdorff monoid
`M` with separately continuous multiplication, `(x, y) ↦ x * y` is jointly continuous at `(u, y)`
whenever `IsUnit u`. -/
theorem continuousAt_mul_left_of_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M] {u : M} (hu : IsUnit u) (y : M) :
    ContinuousAt (fun p : M × M ↦ p.1 * p.2) (u, y) :=
  MulAction.continuousAt_smul_of_isUnit (X := M) continuous_const_mul continuous_mul_const hu y

/-- **Lawson's joint continuity theorem (right-unit multiplication)**: in a compact Hausdorff monoid
`M` with separately continuous multiplication, `(x, y) ↦ x * y` is jointly continuous at `(x, u)`
whenever `IsUnit u`. -/
theorem continuousAt_mul_right_of_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M] (x : M) {u : M} (hu : IsUnit u) :
    ContinuousAt (fun p : M × M ↦ p.1 * p.2) (x, u) := by
  have hop : ContinuousAt (fun q : Mᵐᵒᵖ × Mᵐᵒᵖ ↦ q.1 * q.2)
      (MulOpposite.op u, MulOpposite.op x) :=
    continuousAt_mul_left_of_isUnit (M := Mᵐᵒᵖ) hu.op (MulOpposite.op x)
  have hswap : ContinuousAt (fun p : M × M ↦ (MulOpposite.op p.2, MulOpposite.op p.1)) (x, u) :=
    ((MulOpposite.continuous_op.comp continuous_snd).prodMk
      (MulOpposite.continuous_op.comp continuous_fst)).continuousAt
  have hmid : ContinuousAt (fun p : M × M ↦ MulOpposite.op p.2 * MulOpposite.op p.1) (x, u) :=
    ContinuousAt.comp' (f := fun p : M × M ↦ (MulOpposite.op p.2, MulOpposite.op p.1))
      (g := fun q : Mᵐᵒᵖ × Mᵐᵒᵖ ↦ q.1 * q.2) hop hswap
  exact ContinuousAt.comp' (f := fun p : M × M ↦ MulOpposite.op p.2 * MulOpposite.op p.1)
    (g := MulOpposite.unop) MulOpposite.continuous_unop.continuousAt hmid

/-- Explicit units specialization of `Monoid.continuousAt_mul_left_of_isUnit`. -/
theorem continuousAt_mul_left_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M] (u : Mˣ) (y : M) :
    ContinuousAt (fun p : M × M ↦ p.1 * p.2) (u, y) :=
  continuousAt_mul_left_of_isUnit u.isUnit y

/-- Explicit units specialization of `Monoid.continuousAt_mul_right_of_isUnit`. -/
theorem continuousAt_mul_right_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M] (x : M) (u : Mˣ) :
    ContinuousAt (fun p : M × M ↦ p.1 * p.2) (x, u) :=
  continuousAt_mul_right_of_isUnit x u.isUnit

/-- If `φ : G →* M` is a continuous monoid homomorphism from a group `G` equipped with a topology
into a compact Hausdorff monoid `M` with separately continuous multiplication, then
`(g, x) ↦ φ g * x` is jointly continuous on `G × M`. -/
theorem continuous_mul_left_of_continuous_monoidHom {G M : Type*} [Group G] [TopologicalSpace G]
    [Monoid M] [TopologicalSpace M] [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M]
    {φ : G →* M} (hφ : Continuous φ) :
    Continuous (fun p : G × M ↦ φ p.1 * p.2) :=
  MulAction.continuous_smul_of_continuous_monoidHom (X := M)
    continuous_const_mul continuous_mul_const hφ

/-- If `φ : G →* M` is a continuous monoid homomorphism from a group `G` equipped with a topology
into a compact Hausdorff monoid `M` with separately continuous multiplication, then
`(x, g) ↦ x * φ g` is jointly continuous on `M × G`. -/
theorem continuous_mul_right_of_continuous_monoidHom {G M : Type*} [Group G] [TopologicalSpace G]
    [Monoid M] [TopologicalSpace M] [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M]
    {φ : G →* M} (hφ : Continuous φ) :
    Continuous (fun p : M × G ↦ p.1 * φ p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, g⟩
  have hmul : ContinuousAt (fun q : M × M ↦ q.1 * q.2) (x, φ g) :=
    continuousAt_mul_right_of_isUnit x ((Group.isUnit g).map φ)
  have hmap : ContinuousAt (fun p : M × G ↦ (p.1, φ p.2)) (x, g) :=
    (continuous_fst.prodMk (hφ.comp continuous_snd)).continuousAt
  exact ContinuousAt.comp' (f := fun p : M × G ↦ (p.1, φ p.2))
    (g := fun q : M × M ↦ q.1 * q.2) hmul hmap

/-- In any compact Hausdorff monoid `M` with separately continuous multiplication, the group of
units `Mˣ` (equipped with `Units.instTopologicalSpaceUnits`) is a topological group. -/
theorem isTopologicalGroup_units (M : Type*) [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SeparatelyContinuousMul M] :
    IsTopologicalGroup Mˣ := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      rintro ⟨u, v⟩
      have hmul : ContinuousAt (fun q : M × M ↦ q.1 * q.2) (u, v) :=
        continuousAt_mul_left_units u v
      have hval : ContinuousAt (fun p : Mˣ × Mˣ ↦ ((p.1 : M), (p.2 : M))) (u, v) :=
        ((Units.continuous_val.comp continuous_fst).prodMk
          (Units.continuous_val.comp continuous_snd)).continuousAt
      exact ContinuousAt.comp' (f := fun p : Mˣ × Mˣ ↦ ((p.1 : M), (p.2 : M)))
        (g := fun q : M × M ↦ q.1 * q.2) hmul hval
    · have heq : (fun p : Mˣ × Mˣ ↦ (↑(p.1 * p.2)⁻¹ : M)) =
          fun p : Mˣ × Mˣ ↦ (↑p.2⁻¹ : M) * (↑p.1⁻¹ : M) :=
        funext fun p ↦ by simp [mul_inv_rev]
      rw [heq, continuous_iff_continuousAt]
      rintro ⟨u, v⟩
      have hmul : ContinuousAt (fun q : M × M ↦ q.1 * q.2) (↑v⁻¹, ↑u⁻¹) :=
        continuousAt_mul_left_units v⁻¹ ↑u⁻¹
      have hinv : ContinuousAt (fun p : Mˣ × Mˣ ↦ ((↑p.2⁻¹ : M), (↑p.1⁻¹ : M))) (u, v) :=
        ((Units.continuous_coe_inv.comp continuous_snd).prodMk
          (Units.continuous_coe_inv.comp continuous_fst)).continuousAt
      exact ContinuousAt.comp' (f := fun p : Mˣ × Mˣ ↦ ((↑p.2⁻¹ : M), (↑p.1⁻¹ : M)))
        (g := fun q : M × M ↦ q.1 * q.2) hmul hinv
  · exact Units.continuous_iff.mpr ⟨Units.continuous_coe_inv, Units.continuous_val⟩

end Monoid

namespace IsTopologicalGroup

/-- **Ellis's joint continuity and inversion theorem (weakly locally compact form)**: every weakly
locally compact Hausdorff group `G` whose multiplication is separately continuous is a topological
group. -/
theorem of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G := by
  let smulG (g : G) (z : OnePoint G) : OnePoint G := OnePoint.map (g * ·) z
  let actOnePoint : MulAction G (OnePoint G) :=
    { smul := smulG
      one_smul := fun z ↦ by
        cases z using OnePoint.rec with
        | infty => rfl
        | coe x => exact (OnePoint.map_some (1 * ·) x).trans (congrArg OnePoint.some (one_mul x))
      mul_smul := fun g₁ g₂ z ↦ by
        cases z using OnePoint.rec with
        | infty => rfl
        | coe x =>
          change OnePoint.map ((g₁ * g₂) * ·) x = OnePoint.map (g₁ * ·) (OnePoint.map (g₂ * ·) x)
          rw [OnePoint.map_some, OnePoint.map_some, OnePoint.map_some, mul_assoc] }
  have hleft : ∀ g : G, Continuous (fun z : OnePoint G ↦ smulG g z) := fun g ↦ by
    have heq : (fun z : OnePoint G ↦ smulG g z) = (Homeomorph.mulLeft g).onePointCongr :=
      funext fun z ↦ (Homeomorph.onePointCongr_apply (Homeomorph.mulLeft g) z).symm
    exact heq ▸ (Homeomorph.mulLeft g).onePointCongr.continuous
  have hright : ∀ z : OnePoint G, Continuous (fun g : G ↦ smulG g z) := fun z ↦ by
    cases z using OnePoint.rec with
    | infty => exact continuous_const
    | coe h =>
      have heq : (fun g : G ↦ smulG g h) = fun g : G ↦ ((g * h : G) : OnePoint G) :=
        funext fun g ↦ OnePoint.map_some (g * ·) h
      exact heq ▸ OnePoint.continuous_coe.comp (continuous_mul_const h)
  have hlawson : ∀ (g : G) (z : OnePoint G),
      ContinuousAt (fun p : G × OnePoint G ↦ smulG p.1 p.2) (g, z) :=
    fun g z ↦ @MulAction.continuousAt_smul_of_isUnit G (OnePoint G) _ _ _ _ _ _ _ _
      actOnePoint hleft hright g (Group.isUnit g) z
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [continuous_iff_continuousAt]; rintro ⟨g, h⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousAt_iff]
    have hcomp : ((↑) : G → OnePoint G) ∘ (fun p : G × G ↦ p.1 * p.2) =
        fun p : G × G ↦ smulG p.1 (p.2 : OnePoint G) :=
      funext fun p ↦ (OnePoint.map_some (p.1 * ·) p.2).symm
    rw [hcomp]
    have hmap : ContinuousAt (fun p : G × G ↦ (p.1, (p.2 : OnePoint G))) (g, h) :=
      (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)).continuousAt
    exact ContinuousAt.comp' (f := fun p : G × G ↦ (p.1, (p.2 : OnePoint G)))
      (g := fun q : G × OnePoint G ↦ smulG q.1 q.2) (hlawson g (h : OnePoint G)) hmap
  · rw [continuous_iff_continuousAt]; intro g₀
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousAt_iff, ContinuousAt,
      tendsto_iff_ultrafilter]
    intro ℱ hℱ
    let invCoe : G → OnePoint G := fun x ↦ (x⁻¹ : G)
    obtain ⟨z₀, -, hz₀_le⟩ :=
      isCompact_iff_ultrafilter_le_nhds'.mp isCompact_univ (ℱ.map invCoe) univ_mem
    have hz₀_tendsto : Tendsto invCoe (ℱ : Filter G) (𝓝 z₀) := hz₀_le
    have hg₀_tendsto : Tendsto id (ℱ : Filter G) (𝓝 g₀) := hℱ
    have hsmul_lim : Tendsto (fun x : G ↦ smulG x (invCoe x)) (ℱ : Filter G) (𝓝 (smulG g₀ z₀)) :=
      (hlawson g₀ z₀).tendsto.comp (hg₀_tendsto.prodMk_nhds hz₀_tendsto)
    have hconst_one : (fun x : G ↦ smulG x (invCoe x)) = fun _ ↦ ((1 : G) : OnePoint G) :=
      funext fun x ↦ by
        change OnePoint.map (x * ·) (x⁻¹ : G) = ((1 : G) : OnePoint G)
        rw [OnePoint.map_some, mul_inv_cancel]
    rw [hconst_one] at hsmul_lim
    have hgz_eq : smulG g₀ z₀ = ((1 : G) : OnePoint G) :=
      tendsto_nhds_unique hsmul_lim tendsto_const_nhds
    suffices hz_eq : z₀ = ((g₀⁻¹ : G) : OnePoint G) by rwa [hz_eq] at hz₀_tendsto
    cases z₀ using OnePoint.rec with
    | infty => exact False.elim (OnePoint.infty_ne_coe (1 : G) hgz_eq)
    | coe h₀ =>
      change OnePoint.map (g₀ * ·) (h₀ : OnePoint G) = ((1 : G) : OnePoint G) at hgz_eq
      rw [OnePoint.map_some] at hgz_eq
      rw [eq_inv_of_mul_eq_one_right (OnePoint.coe_injective hgz_eq)]

/-- **Ellis's joint continuity and inversion theorem**: every locally compact Hausdorff group `G`
whose multiplication is separately continuous is a topological group. -/
theorem of_locallyCompactSpace_t2Space_separatelyContinuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G := of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul G

/-- Compact Hausdorff specialization of Ellis's theorem: every compact Hausdorff group `G` with
separately continuous multiplication is a topological group. -/
theorem of_compactSpace_t2Space_separatelyContinuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G := of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul G

end IsTopologicalGroup

/-- **Ellis's joint continuity and negation theorem (weakly locally compact additive form)**: every
weakly locally compact Hausdorff additive group `G` whose addition is separately continuous is a
topological additive group. -/
theorem IsTopologicalAddGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousAdd
    (G : Type*) [AddGroup G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousAdd G] : IsTopologicalAddGroup G := by
  have _ : T2Space (Multiplicative G) :=
    t2Space_iff_disjoint_nhds.mpr fun _ _ h ↦
      t2Space_iff_disjoint_nhds.mp ‹T2Space G› (Multiplicative.toAdd.injective.ne h)
  have h : IsTopologicalGroup (Multiplicative G) :=
    IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul
      (Multiplicative G)
  exact
    { continuous_add := continuous_toAdd.comp (h.continuous_mul.comp
        ((continuous_ofAdd.comp continuous_fst).prodMk (continuous_ofAdd.comp continuous_snd)))
      continuous_neg := continuous_toAdd.comp (h.continuous_inv.comp continuous_ofAdd) }

attribute [to_additive existing]
  IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul

namespace Monoid

/-- In a compact Hausdorff topological monoid `M` (with jointly continuous multiplication), the
subset `{x : M | IsUnit x}` of invertible elements is closed in `M`. -/
theorem isClosed_setOf_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] : IsClosed {x : M | IsUnit x} := by
  classical
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨ℱ, hU_mem, hℱ_nhds⟩ := mem_closure_iff_ultrafilter.mp hx
  let invChoice (m : M) : M := if h : IsUnit m then ↑h.unit⁻¹ else 1
  obtain ⟨y, -, hy_le⟩ :=
    isCompact_iff_ultrafilter_le_nhds'.mp isCompact_univ (ℱ.map invChoice) univ_mem
  have hy_tendsto : Tendsto invChoice (ℱ : Filter M) (𝓝 y) := hy_le
  have hx_tendsto : Tendsto id (ℱ : Filter M) (𝓝 x) := hℱ_nhds
  have hev_xy : (fun m : M ↦ m * invChoice m) =ᶠ[ℱ] fun _ ↦ (1 : M) := by
    filter_upwards [hU_mem] with m (hm : IsUnit m)
    change m * (if h : IsUnit m then ↑h.unit⁻¹ else 1) = 1
    rw [dite_eq_left_of_eq_true (eq_true hm)]; exact hm.mul_val_inv
  have hev_yx : (fun m : M ↦ invChoice m * m) =ᶠ[ℱ] fun _ ↦ (1 : M) := by
    filter_upwards [hU_mem] with m (hm : IsUnit m)
    change (if h : IsUnit m then ↑h.unit⁻¹ else 1) * m = 1
    rw [dite_eq_left_of_eq_true (eq_true hm)]; exact hm.val_inv_mul
  exact ⟨⟨x, y, tendsto_nhds_unique ((hx_tendsto.mul hy_tendsto).congr' hev_xy) tendsto_const_nhds,
    tendsto_nhds_unique ((hy_tendsto.mul hx_tendsto).congr' hev_yx) tendsto_const_nhds⟩, rfl⟩

/-- If a compact Hausdorff topological monoid `M` has a dense set of units, then every element of
`M` is a unit. -/
theorem isUnit_of_dense_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (hDense : Dense {x : M | IsUnit x}) (x : M) :
    IsUnit x := by
  have hx : x ∈ closure {x : M | IsUnit x} := hDense x
  rwa [(isClosed_setOf_isUnit (M := M)).closure_eq] at hx

/-- If `φ : G →* M` is a monoid homomorphism with dense range from a group `G` into a compact
Hausdorff topological monoid `M`, then every element of `M` is a unit. -/
theorem isUnit_of_denseRange_monoidHom {G M : Type*} [Group G] [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] {φ : G →* M} (hDense : DenseRange φ) (x : M) :
    IsUnit x :=
  isUnit_of_dense_isUnit (hDense.mono (by rintro _ ⟨g, rfl⟩; exact (Group.isUnit g).map φ)) x

/-- Canonical `Group M` structure extending the underlying `Monoid M` on a compact Hausdorff
topological monoid `M` whose set of units is dense. -/
@[instance_reducible]
noncomputable def groupOfDenseIsUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (hDense : Dense {x : M | IsUnit x}) :
    Group M := groupOfIsUnit (isUnit_of_dense_isUnit hDense)

/-- Unapplied definitional equality for `Monoid.groupOfDenseIsUnit`. -/
theorem groupOfDenseIsUnit_def {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (hDense : Dense {x : M | IsUnit x}) :
    groupOfDenseIsUnit hDense = groupOfIsUnit (isUnit_of_dense_isUnit hDense) := by rfl

@[simp, grind =] theorem groupOfDenseIsUnit_inv {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (hDense : Dense {x : M | IsUnit x}) (x : M) :
    (groupOfDenseIsUnit hDense).inv x = ↑(isUnit_of_dense_isUnit hDense x).unit⁻¹ := by
  let : Group M := groupOfDenseIsUnit hDense
  exact inv_eq_of_mul_eq_one_right (isUnit_of_dense_isUnit hDense x).mul_val_inv

/-- Any compact Hausdorff topological monoid `M` with a dense set of units is a compact Hausdorff
topological group under `Monoid.groupOfDenseIsUnit`. -/
theorem isTopologicalGroup_of_dense_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (hDense : Dense {x : M | IsUnit x}) :
    @IsTopologicalGroup M ‹TopologicalSpace M› (groupOfDenseIsUnit hDense) := by
  let grp : Group M := groupOfDenseIsUnit hDense
  have hmul_eq : grp.toMul = ‹Monoid M›.toMul := by rfl
  have hsep : @SeparatelyContinuousMul M ‹TopologicalSpace M› grp.toMul :=
    hmul_eq ▸ (inferInstance : SeparatelyContinuousMul M)
  exact @IsTopologicalGroup.of_compactSpace_t2Space_separatelyContinuousMul M grp _ _ _ hsep

/-- Any compact Hausdorff topological monoid `M` receiving a dense-range monoid homomorphism
`φ : G →* M` from a group `G` is a compact Hausdorff topological group. -/
theorem isTopologicalGroup_of_denseRange_monoidHom {G M : Type*} [Group G] [Monoid M]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ContinuousMul M]
    {φ : G →* M} (hDense : DenseRange φ) :
    @IsTopologicalGroup M ‹TopologicalSpace M›
      (groupOfIsUnit (isUnit_of_denseRange_monoidHom hDense)) :=
  isTopologicalGroup_of_dense_isUnit
    (hDense.mono (by rintro _ ⟨g, rfl⟩; exact (Group.isUnit g).map φ))

end Monoid

/-! ### 4. Continuous Involution Transfer and Topological Inverse Semigroups -/

namespace Semigroup

/-- In a space with multiplication and a continuous anti-multiplicative involution `star`, right
translation by `y` is continuous if and only if left translation by `star y` is continuous. -/
theorem continuous_mul_left_star_iff {S : Type*} [Mul S] [TopologicalSpace S] [StarMul S]
    [ContinuousStar S] (y : S) :
    Continuous (· * y) ↔ Continuous (star y * ·) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (star y * ·) = fun x : S ↦ star (star x * y) :=
      funext fun x ↦ by rw [star_mul, star_star]
    exact heq ▸ continuous_star.comp (h.comp continuous_star)
  · have heq : (· * y) = fun x : S ↦ star (star y * star x) :=
      funext fun x ↦ by rw [star_mul, star_star, star_star]
    exact heq ▸ continuous_star.comp (h.comp continuous_star)

/-- Left translation by `y` is continuous if and only if right translation by `star y` is
continuous. -/
theorem continuous_mul_right_star_iff {S : Type*} [Mul S] [TopologicalSpace S] [StarMul S]
    [ContinuousStar S] (y : S) :
    Continuous (y * ·) ↔ Continuous (· * star y) := by
  simpa only [star_star] using (continuous_mul_left_star_iff (star y)).symm

/-- In a semigroup with a continuous anti-multiplicative involution, an element `y` belongs to
`topologicalCentre S` if and only if right translation by `star y` is continuous. -/
theorem mem_topologicalCentre_iff_continuous_mul_right_star {S : Type*} [Semigroup S]
    [TopologicalSpace S] [StarMul S] [ContinuousStar S] {y : S} :
    y ∈ topologicalCentre S ↔ Continuous (· * star y) :=
  (mem_topologicalCentre_iff (x := y)).trans (continuous_mul_right_star_iff y)

/-- Every right topological semigroup carrying a continuous anti-multiplicative involution has
separately continuous multiplication. -/
theorem separatelyContinuousMul_of_isRightTopologicalSemigroup_of_continuousStar (S : Type*)
    [Semigroup S] [TopologicalSpace S] [IsRightTopologicalSemigroup S] [StarMul S]
    [ContinuousStar S] : SeparatelyContinuousMul S :=
  { continuous_const_mul := fun {y} ↦
      (continuous_mul_right_star_iff y).mpr
        (IsRightTopologicalSemigroup.continuous_mul_right (star y))
    continuous_mul_const := fun {y} ↦ IsRightTopologicalSemigroup.continuous_mul_right y }

/-- In any right topological semigroup carrying a continuous anti-multiplicative involution, the
topological centre is the entire semigroup. -/
theorem topologicalCentre_eq_top_of_isRightTopologicalSemigroup_of_continuousStar (S : Type*)
    [Semigroup S] [TopologicalSpace S] [IsRightTopologicalSemigroup S] [StarMul S]
    [ContinuousStar S] : topologicalCentre S = ⊤ :=
  let _ : SeparatelyContinuousMul S :=
    separatelyContinuousMul_of_isRightTopologicalSemigroup_of_continuousStar S
  topologicalCentre_eq_top_of_separatelyContinuousMul

/-- Canonical semigroup inverse map on a semigroup satisfying `Semigroup.HasUniqueInverses`. -/
noncomputable def HasUniqueInverses.inv {S : Type*} [Semigroup S] (h : HasUniqueInverses S)
    (s : S) : S := @Star.star S h.toInverseSemigroup.toStar s

/-- Unapplied definitional equality for `Semigroup.HasUniqueInverses.inv`. -/
theorem HasUniqueInverses.inv_def {S : Type*} [Semigroup S] (h : HasUniqueInverses S) :
    h.inv = @Star.star S h.toInverseSemigroup.toStar := by rfl

/-- Every element `s : S` has `h.inv s` as its unique semigroup inverse. -/
theorem HasUniqueInverses.isSemigroupInverse_inv {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) (s : S) : IsSemigroupInverse s (h.inv s) :=
  @InverseSemigroup.isSemigroupInverse_star S h.toInverseSemigroup s

@[simp, grind =] theorem HasUniqueInverses.mul_inv_mul_self {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) (s : S) : s * h.inv s * s = s :=
  (isSemigroupInverse_iff.mp (h.isSemigroupInverse_inv s)).1

@[simp, grind =] theorem HasUniqueInverses.inv_mul_self_mul_inv {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) (s : S) : h.inv s * s * h.inv s = h.inv s :=
  (isSemigroupInverse_iff.mp (h.isSemigroupInverse_inv s)).2

/-- Uniqueness characterization of `Semigroup.HasUniqueInverses.inv`. -/
theorem HasUniqueInverses.eq_inv_iff_isSemigroupInverse {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) {s t : S} : t = h.inv s ↔ IsSemigroupInverse s t :=
  (@InverseSemigroup.isSemigroupInverse_iff_eq_star S h.toInverseSemigroup s t).symm

@[simp, grind =] theorem HasUniqueInverses.inv_inv {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) (s : S) : h.inv (h.inv s) = s :=
  @star_star S h.toInverseSemigroup.toInvolutiveStar s

@[simp, grind =] theorem HasUniqueInverses.inv_mul {S : Type*} [Semigroup S]
    (h : HasUniqueInverses S) (a b : S) : h.inv (a * b) = h.inv b * h.inv a :=
  @star_mul S _ h.toInverseSemigroup.toStarMul a b

/-- On a monoid `M` satisfying `Semigroup.HasUniqueInverses M`, the monoid inverse of every unit
`u : Mˣ` coincides with `h.inv u.1`. -/
theorem HasUniqueInverses.units_inv_eq_inv {M : Type*} [Monoid M] (h : HasUniqueInverses M)
    (u : Mˣ) : (↑u⁻¹ : M) = h.inv u.val := by
  rw [h.eq_inv_iff_isSemigroupInverse, isSemigroupInverse_iff]
  exact ⟨by rw [Units.mul_inv, one_mul], by rw [Units.inv_mul, one_mul]⟩

end Semigroup

namespace InverseSemigroup

/-- Two `InverseSemigroup` structures on the same carrier with the same underlying `Semigroup` are
equal because semigroup inverses in an inverse semigroup are unique. -/
theorem ext_of_toSemigroup_eq {S : Type*} {I₁ I₂ : InverseSemigroup S}
    (h : I₁.toSemigroup = I₂.toSemigroup) : I₁ = I₂ := by
  have hstar : ∀ s : S, @Star.star S I₁.toStar s = @Star.star S I₂.toStar s := fun s ↦ by
    have his₂ : @IsSemigroupInverse S I₁.toSemigroup s (@Star.star S I₂.toStar s) := by
      rw [h]; exact @InverseSemigroup.isSemigroupInverse_star S I₂ s
    exact ((@InverseSemigroup.isSemigroupInverse_iff_eq_star S I₁ s
      (@Star.star S I₂.toStar s)).mp his₂).symm
  rcases I₁ with @⟨hS₁, @⟨@⟨⟨st₁⟩, _⟩, _⟩, _, _⟩
  rcases I₂ with @⟨hS₂, @⟨@⟨⟨st₂⟩, _⟩, _⟩, _, _⟩
  cases h; obtain rfl : st₁ = st₂ := funext hstar; rfl

end InverseSemigroup

namespace Semigroup

/-- A semigroup `S` admits a unique `InverseSemigroup S` structure extending its multiplication if
and only if `Semigroup.HasUniqueInverses S` holds. -/
theorem existsUnique_inverseSemigroup_iff_hasUniqueInverses {S : Type*} [hS : Semigroup S] :
    (∃! I : InverseSemigroup S, I.toSemigroup = hS) ↔ HasUniqueInverses S :=
  ⟨fun ⟨I, hI, _⟩ ↦ hI ▸ @InverseSemigroup.hasUniqueInverses S I,
    fun hU ↦ ⟨hU.toInverseSemigroup, rfl, fun _ hI ↦ InverseSemigroup.ext_of_toSemigroup_eq hI⟩⟩

/-- Predicate asserting that a semigroup `S` with a topology has unique semigroup inverses,
separately continuous multiplication, and continuous semigroup inversion (`h.inv`). -/
def IsInverseSemigroupContinuousInv (S : Type*) [Semigroup S] [TopologicalSpace S] : Prop :=
  ∃ h : HasUniqueInverses S, SeparatelyContinuousMul S ∧ Continuous h.inv

/-- Unapplied definitional equality for `Semigroup.IsInverseSemigroupContinuousInv`. -/
theorem isInverseSemigroupContinuousInv_def (S : Type*) [Semigroup S] [TopologicalSpace S] :
    IsInverseSemigroupContinuousInv S =
      ∃ h : HasUniqueInverses S, SeparatelyContinuousMul S ∧ Continuous h.inv := by rfl

@[simp, grind =]
theorem isInverseSemigroupContinuousInv_iff {S : Type*} [Semigroup S] [TopologicalSpace S] :
    IsInverseSemigroupContinuousInv S ↔
      ∃ h : HasUniqueInverses S, SeparatelyContinuousMul S ∧ Continuous h.inv := Iff.rfl

/-- By continuous involution transfer, a right topological semigroup with unique inverses and
continuous inversion automatically has separately continuous multiplication. -/
theorem isInverseSemigroupContinuousInv_iff_isRightTopologicalSemigroup {S : Type*} [Semigroup S]
    [TopologicalSpace S] :
    IsInverseSemigroupContinuousInv S ↔
      ∃ h : HasUniqueInverses S, IsRightTopologicalSemigroup S ∧ Continuous h.inv := by
  refine ⟨fun ⟨h, hsep, hcont⟩ ↦
    ⟨h, @IsRightTopologicalSemigroup.of_separatelyContinuousMul S _ _ hsep, hcont⟩,
    fun ⟨h, hright, hcont⟩ ↦ ⟨h, ?_, hcont⟩⟩
  let instInv : InverseSemigroup S := h.toInverseSemigroup
  exact @separatelyContinuousMul_of_isRightTopologicalSemigroup_of_continuousStar S _ _ hright
    instInv.toStarMul ⟨hcont⟩

/-- Equivalent existential witness formulation of `Semigroup.IsInverseSemigroupContinuousInv`. -/
theorem isInverseSemigroupContinuousInv_iff_exists_continuous_isSemigroupInverse {S : Type*}
    [Semigroup S] [TopologicalSpace S] :
    IsInverseSemigroupContinuousInv S ↔
      HasUniqueInverses S ∧ SeparatelyContinuousMul S ∧
        ∃ invFun : S → S, Continuous invFun ∧ ∀ s : S, IsSemigroupInverse s (invFun s) := by
  refine ⟨fun ⟨h, hsep, hcont⟩ ↦ ⟨h, hsep, h.inv, hcont, h.isSemigroupInverse_inv⟩,
    fun ⟨h, hsep, invFun, hcont, hspec⟩ ↦ ⟨h, hsep, ?_⟩⟩
  have heq : h.inv = invFun := funext fun s ↦ ((h.eq_inv_iff_isSemigroupInverse).mpr (hspec s)).symm
  rwa [heq]

/-- Extract `Semigroup.HasUniqueInverses S` from `Semigroup.IsInverseSemigroupContinuousInv S`. -/
theorem IsInverseSemigroupContinuousInv.hasUniqueInverses {S : Type*} [Semigroup S]
    [TopologicalSpace S] (h : IsInverseSemigroupContinuousInv S) : HasUniqueInverses S := h.choose

/-- Extract `SeparatelyContinuousMul S` from `Semigroup.IsInverseSemigroupContinuousInv S`. -/
theorem IsInverseSemigroupContinuousInv.separatelyContinuousMul {S : Type*} [Semigroup S]
    [TopologicalSpace S] (h : IsInverseSemigroupContinuousInv S) : SeparatelyContinuousMul S :=
  h.choose_spec.1

/-- In any monoid `M` satisfying `Semigroup.IsInverseSemigroupContinuousInv M`, the canonical
inclusion `Units.val : Mˣ → M` is a topological embedding. -/
theorem IsInverseSemigroupContinuousInv.isEmbedding_units_val {M : Type*} [Monoid M]
    [TopologicalSpace M] (h : IsInverseSemigroupContinuousInv M) :
    IsEmbedding (Units.val : Mˣ → M) := by
  obtain ⟨hU, -, hcont⟩ := h
  exact Units.isEmbedding_val_mk' hcont.continuousOn fun u ↦ (hU.units_inv_eq_inv u).symm

/-- In any compact Hausdorff monoid `M` satisfying `Semigroup.IsInverseSemigroupContinuousInv M`,
the group of units `Mˣ` is a topological group. -/
theorem IsInverseSemigroupContinuousInv.isTopologicalGroup_units {M : Type*} [Monoid M]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] (h : IsInverseSemigroupContinuousInv M) :
    IsTopologicalGroup Mˣ :=
  let _ : SeparatelyContinuousMul M := h.separatelyContinuousMul
  Monoid.isTopologicalGroup_units M

/-- Every topological group satisfies `Semigroup.IsInverseSemigroupContinuousInv`. -/
theorem Group.isInverseSemigroupContinuousInv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsInverseSemigroupContinuousInv G :=
  isInverseSemigroupContinuousInv_iff_exists_continuous_isSemigroupInverse.mpr
    ⟨Group.hasUniqueInverses G, inferInstance, (·⁻¹), continuous_inv,
      fun g ↦ isSemigroupInverse_iff.mpr ⟨by simp, by simp⟩⟩

end Semigroup

namespace InverseSemigroup

/-- Every right topological `InverseSemigroup` with continuous `star` satisfies
`Semigroup.IsInverseSemigroupContinuousInv`. -/
theorem isInverseSemigroupContinuousInv (S : Type*) [InverseSemigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] [ContinuousStar S] :
    Semigroup.IsInverseSemigroupContinuousInv S := by
  refine Semigroup.isInverseSemigroupContinuousInv_iff_isRightTopologicalSemigroup.mpr
    ⟨hasUniqueInverses S, ‹_›, ?_⟩
  have heq : (hasUniqueInverses S).inv = (star : S → S) := funext fun s ↦
    (((hasUniqueInverses S).eq_inv_iff_isSemigroupInverse).mpr (isSemigroupInverse_star s)).symm
  exact heq ▸ continuous_star

end InverseSemigroup

/-! ### 5. Nontrivial Separation and Sharpness Witnesses -/

namespace Semigroup

/-- The compact topological group `Circle` is nontrivial (`1 ≠ -1`). -/
theorem nontrivial_circle : Nontrivial Circle := ⟨1, -1, fun h ↦ by
  have hval : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h; norm_num at hval⟩

/-- `Circle` satisfies `Semigroup.IsInverseSemigroupContinuousInv Circle`. -/
theorem isInverseSemigroupContinuousInv_circle : IsInverseSemigroupContinuousInv Circle :=
  Group.isInverseSemigroupContinuousInv Circle

/-- Continuous homomorphism `Multiplicative ℝ →* Circle` sending `x` to `Circle.exp x.toAdd`. -/
noncomputable def multiplicativeRealToCircleHom : Multiplicative ℝ →* Circle where
  toFun x := Circle.exp (Multiplicative.toAdd x)
  map_one' := Circle.exp_zero
  map_mul' x y := Circle.exp_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- Unapplied definitional equality for `Semigroup.multiplicativeRealToCircleHom`. -/
theorem multiplicativeRealToCircleHom_def :
    (multiplicativeRealToCircleHom : Multiplicative ℝ → Circle) =
      fun x ↦ Circle.exp (Multiplicative.toAdd x) := by rfl

@[simp, grind =] theorem multiplicativeRealToCircleHom_apply (x : Multiplicative ℝ) :
    multiplicativeRealToCircleHom x = Circle.exp (Multiplicative.toAdd x) := by rfl

/-- Concrete witness on `Multiplicative ℝ` and `Circle` for the homomorphism and dense-subgroup
corollaries. -/
theorem continuous_and_denseRange_multiplicativeRealToCircleHom :
    Nontrivial (Multiplicative ℝ) ∧ ¬ CompactSpace (Multiplicative ℝ) ∧
      Continuous multiplicativeRealToCircleHom ∧ DenseRange multiplicativeRealToCircleHom ∧
      Continuous (fun p : Multiplicative ℝ × Circle ↦ multiplicativeRealToCircleHom p.1 * p.2) := by
  have hcont : Continuous multiplicativeRealToCircleHom :=
    Circle.exp.continuous.comp continuous_toAdd
  have hnot_comp : ¬ CompactSpace (Multiplicative ℝ) := fun _ ↦ by
    have hcompR : IsCompact (univ : Set ℝ) := Multiplicative.toAdd.surjective.range_eq ▸
      isCompact_range (f := (Multiplicative.toAdd : Multiplicative ℝ → ℝ)) continuous_toAdd
    obtain ⟨C, hC⟩ := hcompR.isBounded.subset_closedBall 0
    have hmem : max C 0 + 1 ∈ Metric.closedBall (0 : ℝ) C := hC (mem_univ _)
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_pos (by positivity)] at hmem
    linarith [le_max_left C 0]
  exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ zero_ne_one (congrArg Multiplicative.toAdd h)⟩,
    hnot_comp, hcont, (Circle.exp_surjective.comp Multiplicative.toAdd.surjective).denseRange,
    Monoid.continuous_mul_left_of_continuous_monoidHom hcont⟩

/-- Concrete finite compact topological inverse monoid witness on `Fin 2` whose group of units is
closed and not dense. -/
theorem isInverseSemigroupContinuousInv_and_not_dense_units_fin_two :
    Nontrivial (Fin 2) ∧ IsInverseSemigroupContinuousInv (Fin 2) ∧
      IsClosed {u : Fin 2 | IsUnit u} ∧ ¬ Dense {u : Fin 2 | IsUnit u} ∧ ¬ IsUnit (0 : Fin 2) := by
  have hU : HasUniqueInverses (Fin 2) := fun a ↦ ⟨a, by
      dsimp only; rw [isSemigroupInverse_iff]; fin_cases a <;> decide,
    fun b hb ↦ by
      dsimp only at hb; rw [isSemigroupInverse_iff] at hb
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hnot0 : ¬ IsUnit (0 : Fin 2) := by
    rintro ⟨⟨u, v, huv, _⟩, hval⟩; have h0 : (0 : Fin 2) * v = 1 := hval ▸ huv; simp at h0
  refine ⟨inferInstance, ⟨hU, inferInstance, continuous_of_discreteTopology⟩,
    Monoid.isClosed_setOf_isUnit, fun hDense ↦ hnot0 ?_, hnot0⟩
  have h0cl : (0 : Fin 2) ∈ closure {u : Fin 2 | IsUnit u} := hDense 0
  rwa [(Monoid.isClosed_setOf_isUnit (M := Fin 2)).closure_eq] at h0cl

/-- One-point compactification `OnePoint ℤ` equipped with additive monoid multiplication extended by
an absorbing infinity element `∞ * x = x * ∞ = ∞`. -/
@[ext]
structure OnePointAddInt where
  /-- Underlying point in the Alexandroff one-point compactification `OnePoint ℤ`. -/
  raw : OnePoint ℤ

namespace OnePointAddInt

/-- Absorbing point at infinity in `Semigroup.OnePointAddInt`. -/
def infty : OnePointAddInt := ⟨OnePoint.infty⟩

/-- Inclusion of an integer `n : ℤ` as a unit in `Semigroup.OnePointAddInt`. -/
def ofInt (n : ℤ) : OnePointAddInt := ⟨(n : OnePoint ℤ)⟩

/-- Unapplied definitional equality for `Semigroup.OnePointAddInt.infty`. -/
theorem infty_def : infty = ⟨OnePoint.infty⟩ := by rfl

/-- Unapplied definitional equality for `Semigroup.OnePointAddInt.ofInt`. -/
theorem ofInt_def : ofInt = fun n : ℤ ↦ ⟨(n : OnePoint ℤ)⟩ := by rfl

@[simp, grind =] theorem raw_infty : infty.raw = OnePoint.infty := by rfl

@[simp, grind =] theorem raw_ofInt (n : ℤ) : (ofInt n).raw = (n : OnePoint ℤ) := by rfl

@[simp] theorem ofInt_ne_infty (n : ℤ) : ofInt n ≠ infty :=
  fun h ↦ OnePoint.coe_ne_infty n (congrArg raw h)

@[simp] theorem infty_ne_ofInt (n : ℤ) : infty ≠ ofInt n := (ofInt_ne_infty n).symm

@[simp] theorem ofInt_inj {m n : ℤ} : ofInt m = ofInt n ↔ m = n :=
  ⟨fun h ↦ OnePoint.coe_injective (congrArg raw h), congrArg ofInt⟩

/-- Binary multiplication on `Semigroup.OnePointAddInt` extending addition on `ℤ`. -/
def mulOp (x y : OnePointAddInt) : OnePointAddInt :=
  ⟨OnePoint.elim x.raw OnePoint.infty fun m ↦
    OnePoint.elim y.raw OnePoint.infty fun n ↦ ((m + n : ℤ) : OnePoint ℤ)⟩

/-- Multiplication instance on `Semigroup.OnePointAddInt`. -/
instance instMul : Mul OnePointAddInt := ⟨mulOp⟩

/-- Identity element `ofInt 0` on `Semigroup.OnePointAddInt`. -/
instance instOne : One OnePointAddInt := ⟨ofInt 0⟩

@[simp, grind =] theorem one_eq_ofInt_zero : (1 : OnePointAddInt) = ofInt 0 := by rfl

@[simp, grind =] theorem ofInt_mul_ofInt (m n : ℤ) : ofInt m * ofInt n = ofInt (m + n) := by
  ext; simp [HMul.hMul, Mul.mul, mulOp, ofInt, OnePoint.elim_some]

@[simp, grind =] theorem infty_mul (x : OnePointAddInt) : infty * x = infty := by
  ext; simp [HMul.hMul, Mul.mul, mulOp, infty, OnePoint.elim_infty]

@[simp, grind =] theorem mul_infty (x : OnePointAddInt) : x * infty = infty := by
  rcases x with ⟨z⟩; cases z using OnePoint.rec
  · exact infty_mul infty
  · rename_i m; ext
    simp [HMul.hMul, Mul.mul, mulOp, infty, OnePoint.elim_some, OnePoint.elim_infty]

/-- Commutative monoid structure on `Semigroup.OnePointAddInt`. -/
instance instCommMonoid : CommMonoid OnePointAddInt where
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a using OnePoint.rec <;> cases b using OnePoint.rec <;> cases c using OnePoint.rec
    all_goals first
      | (change infty * _ * _ = infty * _; simp)
      | (change _ * infty * _ = _ * (infty * _); simp)
      | (change _ * _ * infty = _ * (_ * infty); simp)
      | (rename_i m n k; change ofInt m * ofInt n * ofInt k = ofInt m * (ofInt n * ofInt k)
         simp [add_assoc])
  one_mul a := by
    rcases a with ⟨a⟩; cases a using OnePoint.rec
    · exact mul_infty 1
    · rename_i m; change ofInt 0 * ofInt m = ofInt m; simp
  mul_one a := by
    rcases a with ⟨a⟩; cases a using OnePoint.rec
    · exact infty_mul 1
    · rename_i m; change ofInt m * ofInt 0 = ofInt m; simp
  mul_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    cases a using OnePoint.rec <;> cases b using OnePoint.rec
    · rfl
    · rename_i n; exact (infty_mul (ofInt n)).trans (mul_infty (ofInt n)).symm
    · rename_i m; exact (mul_infty (ofInt m)).trans (infty_mul (ofInt m)).symm
    · rename_i m n; change ofInt m * ofInt n = ofInt n * ofInt m; simp [add_comm]

/-- Nontriviality of `Semigroup.OnePointAddInt` (`ofInt 0 ≠ infty`). -/
instance instNontrivial : Nontrivial OnePointAddInt := ⟨ofInt 0, infty, ofInt_ne_infty 0⟩

/-- Alexandroff one-point compactification topology on `Semigroup.OnePointAddInt`. -/
instance instTopologicalSpace : TopologicalSpace OnePointAddInt :=
  TopologicalSpace.induced raw inferInstance

/-- Canonical homeomorphism `Semigroup.OnePointAddInt ≃ₜ OnePoint ℤ`. -/
@[expose] def homeomorphOnePoint : OnePointAddInt ≃ₜ OnePoint ℤ where
  toFun := raw
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Compactness of `Semigroup.OnePointAddInt`. -/
instance instCompactSpace : CompactSpace OnePointAddInt := homeomorphOnePoint.symm.compactSpace

/-- Hausdorff separation on `Semigroup.OnePointAddInt`. -/
instance instT2Space : T2Space OnePointAddInt := homeomorphOnePoint.symm.t2Space

private lemma tendsto_coe_cofinite_infty :
    Tendsto (fun n : ℤ ↦ (n : OnePoint ℤ)) cofinite (𝓝 (OnePoint.infty : OnePoint ℤ)) :=
  (OnePoint.continuous_iff_from_discrete (id : OnePoint ℤ → OnePoint ℤ)).mp continuous_id

private lemma continuous_mul_const_aux (y : OnePointAddInt) : Continuous (· * y) := by
  rw [homeomorphOnePoint.isInducing.continuous_iff]
  have hcomp : homeomorphOnePoint ∘ (· * y) =
      (homeomorphOnePoint ∘ (· * y) ∘ homeomorphOnePoint.symm) ∘ homeomorphOnePoint := rfl
  rw [hcomp]; refine Continuous.comp ?_ homeomorphOnePoint.continuous
  rcases y with ⟨y⟩; cases y using OnePoint.rec with
  | infty =>
    have hc : (homeomorphOnePoint ∘ (· * infty) ∘ homeomorphOnePoint.symm) =
        fun _ ↦ OnePoint.infty := funext fun z ↦ congrArg raw (mul_infty ⟨z⟩)
    exact hc ▸ continuous_const
  | coe n =>
    rw [OnePoint.continuous_iff_from_discrete]
    have hfn : (fun m : ℤ ↦ (homeomorphOnePoint ∘ (· * ofInt n) ∘ homeomorphOnePoint.symm) m) =
        fun m : ℤ ↦ ((m + n : ℤ) : OnePoint ℤ) := funext fun m ↦ congrArg raw (ofInt_mul_ofInt m n)
    change Tendsto (fun m : ℤ ↦ (homeomorphOnePoint ∘ (· * ofInt n) ∘ homeomorphOnePoint.symm) m)
      cofinite (𝓝 (raw (infty * ofInt n)))
    rw [hfn, infty_mul, raw_infty]
    exact tendsto_coe_cofinite_infty.comp (Equiv.addRight n).injective.tendsto_cofinite

/-- Separate continuity of multiplication on `Semigroup.OnePointAddInt`. -/
instance instSeparatelyContinuousMul : SeparatelyContinuousMul OnePointAddInt where
  continuous_mul_const := fun {y} ↦ continuous_mul_const_aux y
  continuous_const_mul := fun {x} ↦ by
    have heq : (x * ·) = (· * x) := funext fun y ↦ mul_comm x y
    exact heq ▸ continuous_mul_const_aux x

/-- Semigroup inverse map on `Semigroup.OnePointAddInt` sending `ofInt n` to `ofInt (-n)` and
fixing `infty`. -/
def invOp (x : OnePointAddInt) : OnePointAddInt :=
  ⟨OnePoint.elim x.raw OnePoint.infty fun n ↦ ((-n : ℤ) : OnePoint ℤ)⟩

@[simp, grind =] theorem invOp_infty : invOp infty = infty := by
  ext; simp [invOp, infty, OnePoint.elim_infty]

@[simp, grind =] theorem invOp_ofInt (n : ℤ) : invOp (ofInt n) = ofInt (-n) := by
  ext; simp [invOp, ofInt, OnePoint.elim_some]

/- Sharpness witness for Lawson's theorem and `Monoid.isClosed_setOf_isUnit`:
`Semigroup.OnePointAddInt` is a nontrivial compact Hausdorff commutative monoid satisfying
`Semigroup.IsInverseSemigroupContinuousInv` whose set of units `{u | IsUnit u}` is dense, yet
`infty` is not a unit, `{u | IsUnit u}` is not closed, and multiplication is not jointly continuous
at `(infty, infty)`. -/
example :
    Nontrivial OnePointAddInt ∧ IsInverseSemigroupContinuousInv OnePointAddInt ∧
      Dense {u : OnePointAddInt | IsUnit u} ∧ ¬ IsUnit infty ∧
      ¬ IsClosed {u : OnePointAddInt | IsUnit u} ∧
      ¬ ContinuousAt (fun p : OnePointAddInt × OnePointAddInt ↦ p.1 * p.2) (infty, infty) ∧
      ¬ ContinuousMul OnePointAddInt := by
  have hisInv : ∀ x : OnePointAddInt, IsSemigroupInverse x (invOp x) := fun ⟨z⟩ ↦ by
    cases z using OnePoint.rec with
    | infty =>
      change IsSemigroupInverse infty (invOp infty)
      rw [isSemigroupInverse_iff, invOp_infty, infty_mul, infty_mul]; exact ⟨rfl, rfl⟩
    | coe n =>
      change IsSemigroupInverse (ofInt n) (invOp (ofInt n))
      rw [isSemigroupInverse_iff, invOp_ofInt, ofInt_mul_ofInt, ofInt_mul_ofInt, ofInt_mul_ofInt,
        ofInt_mul_ofInt]
      exact ⟨congrArg ofInt (by omega), congrArg ofInt (by omega)⟩
  have hU : HasUniqueInverses OnePointAddInt := fun ⟨z⟩ ↦ ⟨invOp ⟨z⟩, hisInv ⟨z⟩, fun ⟨w⟩ hw ↦ by
    dsimp only at hw; rcases isSemigroupInverse_iff.mp hw with ⟨hw1, hw2⟩
    cases z using OnePoint.rec <;> cases w using OnePoint.rec
    · change ⟨OnePoint.infty⟩ = invOp infty; rw [invOp_infty]; rfl
    · rename_i n; change ofInt n * infty * ofInt n = ofInt n at hw2
      rw [mul_infty, infty_mul] at hw2; exact False.elim (infty_ne_ofInt n hw2)
    · rename_i m; change ofInt m * infty * ofInt m = ofInt m at hw1
      rw [mul_infty, infty_mul] at hw1; exact False.elim (infty_ne_ofInt m hw1)
    · rename_i m n; change ofInt m * ofInt n * ofInt m = ofInt m at hw1
      rw [ofInt_mul_ofInt, ofInt_mul_ofInt, ofInt_inj] at hw1
      change ofInt n = invOp (ofInt m); rw [invOp_ofInt]; exact congrArg ofInt (by omega)⟩
  have hinv_cont : Continuous invOp := by
    rw [homeomorphOnePoint.isInducing.continuous_iff]
    have hcomp : homeomorphOnePoint ∘ invOp =
        (homeomorphOnePoint ∘ invOp ∘ homeomorphOnePoint.symm) ∘ homeomorphOnePoint := rfl
    rw [hcomp]; refine Continuous.comp ?_ homeomorphOnePoint.continuous
    rw [OnePoint.continuous_iff_from_discrete]
    have hfn : (fun n : ℤ ↦ (homeomorphOnePoint ∘ invOp ∘ homeomorphOnePoint.symm) n) =
        fun n : ℤ ↦ ((-n : ℤ) : OnePoint ℤ) := funext fun n ↦ congrArg raw (invOp_ofInt n)
    change Tendsto (fun n : ℤ ↦ (homeomorphOnePoint ∘ invOp ∘ homeomorphOnePoint.symm) n)
      cofinite (𝓝 (raw (invOp infty)))
    rw [hfn, invOp_infty, raw_infty]
    exact tendsto_coe_cofinite_infty.comp (Equiv.neg ℤ).injective.tendsto_cofinite
  have hInvSem : IsInverseSemigroupContinuousInv OnePointAddInt :=
    isInverseSemigroupContinuousInv_iff_exists_continuous_isSemigroupInverse.mpr
      ⟨hU, inferInstance, invOp, hinv_cont, hisInv⟩
  have hisUnit_ofInt : ∀ n : ℤ, IsUnit (ofInt n) :=
    fun n ↦ ⟨⟨ofInt n, ofInt (-n), by simp, by simp⟩, rfl⟩
  have hDense : Dense {u : OnePointAddInt | IsUnit u} :=
    (homeomorphOnePoint.symm.surjective.denseRange.comp (OnePoint.denseRange_coe (X := ℤ))
      homeomorphOnePoint.symm.continuous).mono (by rintro _ ⟨n, rfl⟩; exact hisUnit_ofInt n)
  have hnotUnit_infty : ¬ IsUnit infty := by
    rintro ⟨⟨u, v, huv, _⟩, hval⟩
    have h1 : infty * v = 1 := hval ▸ huv
    rw [infty_mul, one_eq_ofInt_zero] at h1; exact infty_ne_ofInt 0 h1
  have hnotClosed : ¬ IsClosed {u : OnePointAddInt | IsUnit u} := fun hcl ↦ by
    have hin : infty ∈ closure {u : OnePointAddInt | IsUnit u} := hDense infty
    rw [hcl.closure_eq] at hin; exact hnotUnit_infty hin
  have hnotContAt :
      ¬ ContinuousAt (fun p : OnePointAddInt × OnePointAddInt ↦ p.1 * p.2) (infty, infty) := by
    intro hcont
    have hpos : Tendsto (fun k : ℕ ↦ ofInt (k : ℤ)) atTop (𝓝 infty) := by
      rw [← Nat.cofinite_eq_atTop, homeomorphOnePoint.isInducing.tendsto_nhds_iff]
      exact tendsto_coe_cofinite_infty.comp Nat.cast_injective.tendsto_cofinite
    have hneg : Tendsto (fun k : ℕ ↦ ofInt (-(k : ℤ))) atTop (𝓝 infty) := by
      rw [← Nat.cofinite_eq_atTop, homeomorphOnePoint.isInducing.tendsto_nhds_iff]
      have hinj : Injective (fun k : ℕ ↦ -(k : ℤ)) := fun a b h ↦ Nat.cast_injective (neg_inj.mp h)
      exact tendsto_coe_cofinite_infty.comp hinj.tendsto_cofinite
    have hmul : Tendsto (fun k : ℕ ↦ ofInt (k : ℤ) * ofInt (-(k : ℤ)))
        atTop (𝓝 (infty * infty)) := hcont.tendsto.comp (hpos.prodMk_nhds hneg)
    have hconst : (fun k : ℕ ↦ ofInt (k : ℤ) * ofInt (-(k : ℤ))) = fun _ ↦ ofInt 0 :=
      funext fun k ↦ by rw [ofInt_mul_ofInt, add_neg_cancel]
    rw [hconst, infty_mul] at hmul
    exact ofInt_ne_infty 0 (tendsto_nhds_unique tendsto_const_nhds hmul)
  exact ⟨inferInstance, hInvSem, hDense, hnotUnit_infty, hnotClosed, hnotContAt,
    fun hcm ↦ hnotContAt hcm.continuous_mul.continuousAt⟩

end OnePointAddInt

end Semigroup
