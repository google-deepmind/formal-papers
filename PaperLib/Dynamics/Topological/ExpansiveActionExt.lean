module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Torus.Automorphism

/-!
# Expansive Multiparameter Actions, Adapted Metrics, and Toral Realizations

This module develops metric expansivity for multiplicative and additive group actions on
pseudometric spaces, proves the Meyerovitch–Tsukamoto adapted-metric lemma for continuous expansive
`ℤ^k`-actions on compact metric spaces, establishes two-sided expansivity of Arnold's cat map on
`UnitAddTorus (Fin 2)` with explicit constant `1 / 5`, and constructs Shi–Zhou's continuous
expansive `ℤ^2`-action on the infinite-dimensional torus `UnitAddTorus ℕ`.

## Main declarations

- `Dynamics.IsExpansiveMulActionWith`, `Dynamics.IsExpansiveAddActionWith`,
  `Dynamics.IsExpansiveMulAction`, `Dynamics.IsExpansiveAddAction`: metric expansivity with
  constant `c > 0` and existential metric expansivity for multiplicative and additive actions.
- `Dynamics.isExpansiveMulActionWith_iff_lt_sSup`, `Dynamics.isExpansiveAddActionWith_iff_lt_sSup`,
  `Dynamics.isExpansiveMulAction_iff_lt_sSup`, `Dynamics.isExpansiveAddAction_iff_lt_sSup`:
  orbit-supremum characterizations on bounded pseudometric spaces over nonempty acting types.
- `Dynamics.IsExpansiveMulActionWith.mono`, `Dynamics.IsExpansiveAddActionWith.mono`,
  `Dynamics.isExpansiveAddActionWith_int_iff_isTwoSidedExpansiveWith`,
  `Dynamics.isExpansiveAddAction_int_iff_isTwoSidedExpansive`,
  `Dynamics.isExpansiveMulAction_iff_of_uniformEquiv`,
  `Dynamics.isExpansiveAddAction_iff_of_uniformEquiv`,
  `Dynamics.isExpansiveMulAction_iff_of_homeomorph`,
  `Dynamics.isExpansiveAddAction_iff_of_homeomorph`,
  `Dynamics.continuousSMul_of_discreteTopology`, `Dynamics.continuousVAdd_of_discreteTopology`,
  `Dynamics.not_isExpansiveMulAction_of_trivial_unitInterval`,
  `Dynamics.not_isExpansiveAddAction_of_trivial_unitInterval`,
  `Dynamics.not_isExpansiveMulAction_of_trivial_unitAddCircle`,
  `Dynamics.not_isExpansiveAddAction_of_trivial_unitAddCircle`: threshold monotonicity, two-sided
  homeomorphism bridge, conjugacy invariance, discrete continuity, and trivial-action witnesses.
- `Dynamics.intBox`, `Dynamics.mem_intBox`, `Dynamics.zero_mem_intBox`,
  `Dynamics.nonempty_intBox`, `Dynamics.card_intBox`, `Dynamics.neg_mem_intBox`,
  `Dynamics.intBox_mono`, `Dynamics.add_mem_intBox`: centered integer cubes `[-n, n]^k`.
- `Dynamics.IsExpansiveAddAction.exists_compatible_metric_max_ge`: Meyerovitch–Tsukamoto Lemma 4.4
  constructing an adapted compatible metric `D` and base `α > 1` on any compact metric space with a
  continuous expansive `(Fin k → ℤ)`-action.
- `UnitAddTorus.eq_zero_of_forall_norm_catMap_zpow_le`,
  `UnitAddTorus.isTwoSidedExpansiveWith_catMap`, `UnitAddTorus.isTwoSidedExpansive_catMap`,
  `UnitAddTorus.not_isTwoSidedExpansiveWith_half_catMap`: two-sided expansivity of Arnold's cat map
  on `UnitAddTorus (Fin 2)` with constant `1 / 5` and threshold sharpness at `1 / 2`.
- `UnitAddTorus.shiZhouSeqAddAction`, `UnitAddTorus.continuousVAdd_shiZhouSeqAddAction`,
  `UnitAddTorus.isExpansiveAddAction_shiZhouSeqAddAction`,
  `UnitAddTorus.natEquivIntProdFinTwo`, `UnitAddTorus.unitAddTorusNatEquivSeq`,
  `UnitAddTorus.shiZhouAddAction`, `UnitAddTorus.shiZhouNatMetricSpace`,
  `UnitAddTorus.continuousVAdd_shiZhouAddAction`,
  `UnitAddTorus.isExpansiveAddAction_shiZhouAddAction`,
  `UnitAddTorus.exists_expansive_z2_addAction_nat`: Shi–Zhou's continuous expansive `ℤ^2`-action on
  `ℤ → UnitAddTorus (Fin 2)` and its transport to `UnitAddTorus ℕ`.

## References

* Enhui Shi, Hui Xu, *A dynamical argument for a Ramsey property*, arXiv:2104.02358 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped Matrix NNReal SetRel Topology Uniformity

/-! ### 1. Expansive Multiplicative and Additive Group Actions -/

namespace Dynamics

section ActionExpansivityDefs

/-- Metric expansivity of an additive action of `A` on `X` with constant `c`: `0 < c` and every
pair of distinct points in `X` is separated strictly beyond `c` by some element `a : A`. -/
def IsExpansiveAddActionWith (A : Type*) (c : ℝ) (X : Type*) [PseudoMetricSpace X] [VAdd A X] :
    Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ a : A, c < dist (a +ᵥ x) (a +ᵥ y)

/-- Metric expansivity of a multiplicative action of `G` on `X` with constant `c`: `0 < c` and
every pair of distinct points in `X` is separated strictly beyond `c` by some element `g : G`. -/
@[to_additive existing]
def IsExpansiveMulActionWith (G : Type*) (c : ℝ) (X : Type*) [PseudoMetricSpace X] [SMul G X] :
    Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y)

/-- Definitional unfolding of `Dynamics.IsExpansiveMulActionWith`. -/
@[to_additive /-- Definitional unfolding of `Dynamics.IsExpansiveAddActionWith`. -/]
lemma isExpansiveMulActionWith_def (G : Type*) (c : ℝ) (X : Type*) [PseudoMetricSpace X]
    [SMul G X] :
    IsExpansiveMulActionWith G c X =
      (0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y)) := rfl

/-- Characterization of `Dynamics.IsExpansiveMulActionWith`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `Dynamics.IsExpansiveAddActionWith`. -/]
lemma isExpansiveMulActionWith_iff {G : Type*} {c : ℝ} {X : Type*} [PseudoMetricSpace X]
    [SMul G X] :
    IsExpansiveMulActionWith G c X ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y) := Iff.rfl

/-- Contrapositive characterization of `Dynamics.IsExpansiveMulActionWith`: orbits remaining within
distance `c` along all `g : G` force equality of initial points. -/
@[to_additive /-- Contrapositive characterization of `Dynamics.IsExpansiveAddActionWith`: orbits
remaining within distance `c` along all `a : A` force equality of initial points. -/]
lemma isExpansiveMulActionWith_iff_forall_le {G : Type*} {c : ℝ} {X : Type*}
    [PseudoMetricSpace X] [SMul G X] :
    IsExpansiveMulActionWith G c X ↔
      0 < c ∧ ∀ ⦃x y : X⦄, (∀ g : G, dist (g • x) (g • y) ≤ c) → x = y := by
  refine and_congr_right' ⟨fun h x y hle ↦ ?_, fun h x y hne ↦ ?_⟩
  · by_contra hne
    obtain ⟨g, hg⟩ := h hne
    exact not_lt_of_ge (hle g) hg
  · by_contra! hle
    exact hne (h hle)

/-- Metric expansivity of an additive action of `A` on `X`: existence of an expansivity constant
`c > 0`. -/
def IsExpansiveAddAction (A X : Type*) [PseudoMetricSpace X] [VAdd A X] : Prop :=
  ∃ c : ℝ, IsExpansiveAddActionWith A c X

/-- Metric expansivity of a multiplicative action of `G` on `X`: existence of an expansivity
constant `c > 0`. -/
@[to_additive existing]
def IsExpansiveMulAction (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop :=
  ∃ c : ℝ, IsExpansiveMulActionWith G c X

/-- Definitional unfolding of `Dynamics.IsExpansiveMulAction`. -/
@[to_additive /-- Definitional unfolding of `Dynamics.IsExpansiveAddAction`. -/]
lemma isExpansiveMulAction_def (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsExpansiveMulAction G X = ∃ c : ℝ, IsExpansiveMulActionWith G c X := rfl

/-- Characterization of `Dynamics.IsExpansiveMulAction`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of `Dynamics.IsExpansiveAddAction`. -/]
lemma isExpansiveMulAction_iff {G X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsExpansiveMulAction G X ↔ ∃ c : ℝ, IsExpansiveMulActionWith G c X := Iff.rfl

/-- Metric expansivity with constant `c` implies existential metric expansivity. -/
@[to_additive /-- Additive metric expansivity with constant `c` implies existential additive metric
expansivity. -/]
theorem IsExpansiveMulActionWith.isExpansiveMulAction {G : Type*} {c : ℝ} {X : Type*}
    [PseudoMetricSpace X] [SMul G X] (h : IsExpansiveMulActionWith G c X) :
    IsExpansiveMulAction G X :=
  ⟨c, h⟩

/-- Monotonicity of `Dynamics.IsExpansiveMulActionWith` under lowering a positive expansivity
threshold `0 < c₁ ≤ c₂`. -/
@[to_additive /-- Monotonicity of `Dynamics.IsExpansiveAddActionWith` under lowering a positive
expansivity threshold `0 < c₁ ≤ c₂`. -/]
theorem IsExpansiveMulActionWith.mono {G X : Type*} [PseudoMetricSpace X] [SMul G X] {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (h : IsExpansiveMulActionWith G c₂ X) :
    IsExpansiveMulActionWith G c₁ X :=
  ⟨hc₁, fun _ _ hxy ↦ let ⟨g, hg⟩ := h.2 hxy; ⟨g, lt_of_le_of_lt hc hg⟩⟩

end ActionExpansivityDefs

section ActionExpansivityProperties

/-- On a bounded pseudometric space `X` over a nonempty acting type `G`, `IsExpansiveMulActionWith`
is equivalent to strict separation of the supremum `sSup` of orbit distances beyond `c`. -/
@[to_additive /-- On a bounded pseudometric space `X` over a nonempty acting type `A`,
`IsExpansiveAddActionWith` is equivalent to strict separation of the supremum `sSup` of orbit
distances beyond `c`. -/]
theorem isExpansiveMulActionWith_iff_lt_sSup {G : Type*} {c : ℝ} {X : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty G] [SMul G X] :
    IsExpansiveMulActionWith G c X ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < sSup (Set.range fun g : G ↦ dist (g • x) (g • y)) := by
  obtain ⟨M, hM⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
  refine and_congr_right' (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_)
  have hbdd : BddAbove (Set.range fun g : G ↦ dist (g • x) (g • y)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact hM (mem_univ _) (mem_univ _)
  rw [lt_csSup_iff hbdd (Set.range_nonempty _)]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨dist (g • x) (g • y), ⟨g, rfl⟩, hg⟩,
    fun ⟨_, ⟨g, rfl⟩, hg⟩ ↦ ⟨g, hg⟩⟩

/-- On a bounded pseudometric space `X` over a nonempty acting type `G`, `IsExpansiveMulAction` is
equivalent to the existence of `c > 0` strictly below the orbit-distance supremum of every distinct
pair. -/
@[to_additive /-- On a bounded pseudometric space `X` over a nonempty acting type `A`,
`IsExpansiveAddAction` is equivalent to the existence of `c > 0` strictly below the orbit-distance
supremum of every distinct pair. -/]
theorem isExpansiveMulAction_iff_lt_sSup {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [Nonempty G] [SMul G X] :
    IsExpansiveMulAction G X ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ ⦃x y : X⦄, x ≠ y → c < sSup (Set.range fun g : G ↦ dist (g • x) (g • y)) :=
  exists_congr fun _ ↦ isExpansiveMulActionWith_iff_lt_sSup

/-- When `ℤ` acts on `X` via integer powers of `f : X ≃ₜ X`, additive action expansivity with
constant `c` coincides with `Dynamics.IsTwoSidedExpansiveWith c f`. -/
theorem isExpansiveAddActionWith_int_iff_isTwoSidedExpansiveWith {X : Type*}
    [PseudoMetricSpace X] [VAdd ℤ X] {f : X ≃ₜ X} (hact : ∀ (n : ℤ) (x : X), n +ᵥ x = (f ^ n) x)
    {c : ℝ} :
    IsExpansiveAddActionWith ℤ c X ↔ IsTwoSidedExpansiveWith c f := by
  rw [isExpansiveAddActionWith_iff, isTwoSidedExpansiveWith_iff_exists_gt]
  exact and_congr_right' (forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ exists_congr fun _ ↦ by rw [hact, hact])

/-- When `ℤ` acts on `X` via integer powers of `f : X ≃ₜ X`, additive action expansivity coincides
with `Dynamics.IsTwoSidedExpansive f`. -/
theorem isExpansiveAddAction_int_iff_isTwoSidedExpansive {X : Type*} [PseudoMetricSpace X]
    [VAdd ℤ X] {f : X ≃ₜ X} (hact : ∀ (n : ℤ) (x : X), n +ᵥ x = (f ^ n) x) :
    IsExpansiveAddAction ℤ X ↔ IsTwoSidedExpansive f :=
  exists_congr fun _ ↦ isExpansiveAddActionWith_int_iff_isTwoSidedExpansiveWith hact

@[to_additive]
private lemma isExpansiveMulAction_of_uniformContinuous_equiv {G X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [SMul G X] [SMul G Y] (e : X ≃ Y)
    (huc : UniformContinuous e) (heq : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hY : IsExpansiveMulAction G Y) : IsExpansiveMulAction G X := by
  obtain ⟨c, hc, hsep⟩ := hY
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc c hc
  refine ⟨δ / 2, half_pos hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨g, hg⟩ := hsep (e.injective.ne hxy)
  refine ⟨g, ?_⟩
  by_contra! hle
  have hlt : dist (g • x) (g • y) < δ := lt_of_le_of_lt hle (half_lt_self hδ)
  have he_lt : dist (g • e x) (g • e y) < c := by
    rw [← heq, ← heq]
    exact hdist hlt
  exact not_lt_of_ge he_lt.le hg

/-- Metric expansivity of a `G`-action is invariant under equivariant uniform equivalence
`e : X ≃ᵤ Y`. -/
@[to_additive /-- Metric expansivity of an additive `A`-action is invariant under equivariant
uniform equivalence `e : X ≃ᵤ Y`. -/]
theorem isExpansiveMulAction_iff_of_uniformEquiv {G X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [SMul G X] [SMul G Y] (e : X ≃ᵤ Y)
    (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsExpansiveMulAction G X ↔ IsExpansiveMulAction G Y := by
  have heq_symm : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, heq, e.apply_symm_apply])
  exact ⟨isExpansiveMulAction_of_uniformContinuous_equiv e.symm.toEquiv e.uniformContinuous_invFun
      heq_symm,
    isExpansiveMulAction_of_uniformContinuous_equiv e.toEquiv e.uniformContinuous_toFun heq⟩

/-- On a compact pseudometric space `X`, metric expansivity of a `G`-action is invariant under
conjugacy by an equivariant homeomorphism `e : X ≃ₜ Y`. -/
@[to_additive /-- On a compact pseudometric space `X`, metric expansivity of an additive
`A`-action is invariant under conjugacy by an equivariant homeomorphism `e : X ≃ₜ Y`. -/]
theorem isExpansiveMulAction_iff_of_homeomorph {G X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [SMul G X] [SMul G Y] (e : X ≃ₜ Y)
    (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsExpansiveMulAction G X ↔ IsExpansiveMulAction G Y := by
  have : CompactSpace Y := e.compactSpace
  let eu : X ≃ᵤ Y :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous e.continuous
      uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous e.symm.continuous }
  exact isExpansiveMulAction_iff_of_uniformEquiv eu heq

/-- Any multiplicative action of a discrete topological space `G` on `X` by continuous maps is
jointly continuous (`ContinuousSMul G X`). -/
@[to_additive /-- Any additive action of a discrete topological space `A` on `X` by continuous maps
is jointly continuous (`ContinuousVAdd A X`). -/]
theorem continuousSMul_of_discreteTopology {G X : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] [SMul G X] (h : ∀ g : G, Continuous fun x : X ↦ g • x) :
    ContinuousSMul G X :=
  ⟨continuous_prod_of_discrete_left.mpr h⟩

/-- The trivial `G`-action (`g • x = x`) on `Set.Icc (0 : ℝ) 1` is never expansive. -/
@[to_additive not_isExpansiveAddAction_of_trivial_unitInterval
  /-- The trivial additive `A`-action (`a +ᵥ x = x`) on `Set.Icc (0 : ℝ) 1` is never expansive. -/]
theorem not_isExpansiveMulAction_of_trivial_unitInterval {G : Type*}
    [SMul G (Set.Icc (0 : ℝ) 1)] (hfix : ∀ (g : G) (x : Set.Icc (0 : ℝ) 1), g • x = x) :
    ¬ IsExpansiveMulAction G (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨c, hc, hsep⟩
  let t : ℝ := min (1 / 2) (c / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hc)
  let x : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩⟩
  obtain ⟨g, hg⟩ := hsep (show x ≠ y from fun h ↦ ht_pos.ne (congrArg Subtype.val h))
  rw [hfix, hfix, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht_pos] at hg
  linarith [min_le_right (1 / 2) (c / 2)]

/-- The trivial `G`-action (`g • x = x`) on `UnitAddCircle` is never expansive. -/
@[to_additive not_isExpansiveAddAction_of_trivial_unitAddCircle
  /-- The trivial additive `A`-action (`a +ᵥ x = x`) on `UnitAddCircle` is never expansive. -/]
theorem not_isExpansiveMulAction_of_trivial_unitAddCircle {G : Type*} [SMul G UnitAddCircle]
    (hfix : ∀ (g : G) (x : UnitAddCircle), g • x = x) :
    ¬ IsExpansiveMulAction G UnitAddCircle := by
  rintro ⟨c, hc, hsep⟩
  let t : ℝ := min (1 / 4) (c / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hc)
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_half_c : t ≤ c / 2 := min_le_right _ _
  let y : UnitAddCircle := (t : UnitAddCircle)
  have hy_ne : (0 : UnitAddCircle) ≠ y := fun h ↦
    ht_pos.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht_pos.le, by linarith⟩).mp h.symm)
  obtain ⟨g, hg⟩ := hsep hy_ne
  rw [hfix, hfix, dist_zero_left] at hg
  have hnorm : ‖y‖ = t := by
    have habs : |t| ≤ |(1 : ℝ)| / 2 := by rw [abs_of_pos ht_pos, abs_one]; linarith
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr habs, abs_of_pos ht_pos]
  linarith

end ActionExpansivityProperties

/-! ### 2. Centered Integer Cubes `Dynamics.intBox` -/

section IntBox

/-- The centered `k`-dimensional integer cube `[-n, n]^k ⊆ Fin k → ℤ`. -/
def intBox (k n : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional unfolding of `Dynamics.intBox`. -/
lemma intBox_def (k n : ℕ) :
    intBox k n = Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership in `Dynamics.intBox k n` is equivalent to the `ℓ^∞` bound `|v i| ≤ n` on every
coordinate `i : Fin k`. -/
@[simp, grind =]
lemma mem_intBox {k n : ℕ} {v : Fin k → ℤ} :
    v ∈ intBox k n ↔ ∀ i : Fin k, |v i| ≤ (n : ℤ) := by
  rw [intBox_def, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ by rw [Finset.mem_Icc, abs_le]

/-- The zero vector belongs to `Dynamics.intBox k n` for all `k, n : ℕ`. -/
theorem zero_mem_intBox (k n : ℕ) : (0 : Fin k → ℤ) ∈ intBox k n :=
  mem_intBox.mpr fun _ ↦ by simp

/-- Every centered integer cube `Dynamics.intBox k n` is nonempty. -/
theorem nonempty_intBox (k n : ℕ) : (intBox k n).Nonempty :=
  ⟨0, zero_mem_intBox k n⟩

/-- The cardinality of `Dynamics.intBox k n` equals `(2 * n + 1) ^ k`. -/
@[simp, grind =]
theorem card_intBox (k n : ℕ) : (intBox k n).card = (2 * n + 1) ^ k := by
  rw [intBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

/-- Centered integer cubes are symmetric under negation. -/
theorem neg_mem_intBox {k n : ℕ} {v : Fin k → ℤ} (hv : v ∈ intBox k n) : -v ∈ intBox k n :=
  mem_intBox.mpr fun i ↦ by simpa only [Pi.neg_apply, abs_neg] using mem_intBox.mp hv i

/-- Centered integer cubes grow monotonically with side radius `m ≤ n`. -/
theorem intBox_mono {k m n : ℕ} (hmn : m ≤ n) : intBox k m ⊆ intBox k n :=
  fun _ hv ↦ mem_intBox.mpr fun i ↦ (mem_intBox.mp hv i).trans (Nat.cast_le.mpr hmn)

/-- Pointwise addition maps `intBox k m × intBox k L` into `intBox k (m + L)`. -/
theorem add_mem_intBox {k m L : ℕ} {u w : Fin k → ℤ} (hu : u ∈ intBox k m)
    (hw : w ∈ intBox k L) : u + w ∈ intBox k (m + L) :=
  mem_intBox.mpr fun i ↦ by
    rw [Pi.add_apply, Nat.cast_add]
    exact (abs_add_le (u i) (w i)).trans (add_le_add (mem_intBox.mp hu i) (mem_intBox.mp hw i))

end IntBox

/-! ### 3. Meyerovitch–Tsukamoto Adapted Metric Lemma (`[MT19, Lemma 4.4]`) -/

section MeyerovitchTsukamotoMetric

private def bowenBoxRel {X : Type*} [PseudoMetricSpace X] (k : ℕ) [VAdd (Fin k → ℤ) X]
    (c : ℝ) (m : ℕ) : SetRel X X :=
  {p : X × X | ∀ v ∈ intBox k m, dist (v +ᵥ p.1) (v +ᵥ p.2) ≤ c}

private lemma bowenBoxRel_antitone {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    [VAdd (Fin k → ℤ) X] (c : ℝ) : Antitone (bowenBoxRel (X := X) k c) :=
  fun _ _ hmn _ hp v hv ↦ hp v (intBox_mono hmn hv)

private lemma bowenBoxRel_isClosed {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    [VAdd (Fin k → ℤ) X] [ContinuousVAdd (Fin k → ℤ) X] (c : ℝ) (m : ℕ) :
    IsClosed (bowenBoxRel (X := X) k c m) := by
  have heq : bowenBoxRel (X := X) k c m =
      ⋂ v ∈ intBox k m, {p : X × X | dist (v +ᵥ p.1) (v +ᵥ p.2) ≤ c} := by
    ext p
    simp [bowenBoxRel]
  rw [heq]
  refine isClosed_biInter fun v _ ↦ isClosed_le ?_ continuous_const
  exact continuous_dist.comp
    (((continuous_const_vadd v).comp continuous_fst).prodMk
      ((continuous_const_vadd v).comp continuous_snd))

private lemma bowenBoxRel_hasAntitoneBasis {X : Type*} [MetricSpace X] [CompactSpace X] {k : ℕ}
    [VAdd (Fin k → ℤ) X] [ContinuousVAdd (Fin k → ℤ) X] {c : ℝ}
    (hexp : IsExpansiveAddActionWith (Fin k → ℤ) c X) :
    (𝓤 X).HasAntitoneBasis (bowenBoxRel (X := X) k c) := by
  obtain ⟨hc_pos, hsep⟩ := hexp
  have hmem : ∀ m : ℕ, bowenBoxRel (X := X) k c m ∈ 𝓤 X := fun m ↦ by
    have heq : bowenBoxRel (X := X) k c m =
        ⋂ v ∈ intBox k m,
          Prod.map (v +ᵥ ·) (v +ᵥ ·) ⁻¹' {q : X × X | dist q.1 q.2 ≤ c} := by
      ext p
      simp [bowenBoxRel]
    rw [heq]
    have hball : {q : X × X | dist q.1 q.2 ≤ c} ∈ 𝓤 X :=
      Metric.mem_uniformity_dist.mpr ⟨c, hc_pos, fun {_ _} h ↦ h.le⟩
    exact (Filter.biInter_finset_mem (intBox k m)).mpr fun v _ ↦
      (CompactSpace.uniformContinuous_of_continuous (continuous_const_vadd v)) hball
  refine ⟨⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨m, _, hm⟩ ↦ Filter.mem_of_superset (hmem m) hm⟩⟩,
    bowenBoxRel_antitone k c⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hW
  let O : Set (X × X) := {p : X × X | dist p.1 p.2 < ε}
  have hO_open : IsOpen O := isOpen_lt continuous_dist continuous_const
  have hinter_disj : Disjoint Set.univ (⋂ m : ℕ, bowenBoxRel (X := X) k c m ∩ Oᶜ) := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨-, hmem_all⟩
    have hxy_eq : x = y := by
      by_contra hne
      obtain ⟨v, hv⟩ := hsep hne
      let M : ℕ := Finset.univ.sup fun i : Fin k ↦ (v i).natAbs
      have hv_box : v ∈ intBox k M := mem_intBox.mpr fun i ↦ by
        rw [← Int.natCast_natAbs]
        exact Nat.cast_le.mpr
          (Finset.le_sup (f := fun j : Fin k ↦ (v j).natAbs) (Finset.mem_univ i))
      exact not_lt_of_ge ((Set.mem_iInter.mp hmem_all M).1 v hv_box) hv
    exact (Set.mem_iInter.mp hmem_all 0).2 (by simp [O, hxy_eq, hε])
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed
    (fun m : ℕ ↦ bowenBoxRel (X := X) k c m ∩ Oᶜ)
    (fun m ↦ (bowenBoxRel_isClosed c m).inter hO_open.isClosed_compl) hinter_disj
  refine ⟨t.sup id, trivial, fun p hp ↦ hsub ?_⟩
  by_contra hpO
  refine ht.le_bot ⟨Set.mem_univ p, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
  exact ⟨bowenBoxRel_antitone k c (Finset.le_sup (f := id) hm) hp, hpO⟩

private lemma bowenBoxRel_three_comp_subset {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    [AddAction (Fin k → ℤ) X] {c : ℝ} {L : ℕ}
    (hUL : bowenBoxRel (X := X) k c L ⊆ {p : X × X | dist p.1 p.2 ≤ c / 3}) (m : ℕ) :
    bowenBoxRel (X := X) k c (m + L) ○
      (bowenBoxRel (X := X) k c (m + L) ○ bowenBoxRel (X := X) k c (m + L)) ⊆
      bowenBoxRel (X := X) k c m := by
  have hshift : ∀ {a b : X} {v : Fin k → ℤ},
      (a, b) ∈ bowenBoxRel (X := X) k c (m + L) → v ∈ intBox k m →
        dist (v +ᵥ a) (v +ᵥ b) ≤ c / 3 := fun {a b v} hab hv ↦
    @hUL (v +ᵥ a, v +ᵥ b) fun w hw ↦ by
      rw [vadd_vadd, vadd_vadd, add_comm w v]
      exact hab (v + w) (add_mem_intBox hv hw)
  rintro ⟨x₁, x₄⟩ ⟨x₂, h₁₂, x₃, h₂₃, h₃₄⟩ v hv
  calc
    dist (v +ᵥ x₁) (v +ᵥ x₄)
        ≤ dist (v +ᵥ x₁) (v +ᵥ x₂) + dist (v +ᵥ x₂) (v +ᵥ x₃) + dist (v +ᵥ x₃) (v +ᵥ x₄) :=
          dist_triangle4 _ _ _ _
    _ ≤ c / 3 + c / 3 + c / 3 := by linarith [hshift h₁₂ hv, hshift h₂₃ hv, hshift h₃₄ hv]
    _ = c := by ring

/-- **Meyerovitch–Tsukamoto Adapted Metric Lemma.** For any continuous expansive
`(Fin k → ℤ)`-action on a compact metric space `X`, there exist `α > 1` and a uniformly (hence
topologically) compatible metric `mD : MetricSpace X` such that for every `n : ℕ` and every pair
`x, y : X` satisfying `α ^ (-(n : ℤ)) ≤ dist_D x y`, some translate `v ∈ intBox k n` separates
`v +ᵥ x` and `v +ᵥ y` by at least `1 / (4 * α)` in `mD` (and hence the `sup'` over `intBox k n` is
at least `1 / (4 * α)`). -/
theorem IsExpansiveAddAction.exists_compatible_metric_max_ge
    {X : Type*} [mX : MetricSpace X] [CompactSpace X] {k : ℕ}
    [AddAction (Fin k → ℤ) X] [ContinuousVAdd (Fin k → ℤ) X]
    (hexp : IsExpansiveAddAction (Fin k → ℤ) X) :
    ∃ (α : ℝ) (mD : MetricSpace X),
      1 < α ∧
      mD.toUniformSpace = mX.toUniformSpace ∧
      ∀ (n : ℕ) ⦃x y : X⦄,
        α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        (∃ v ∈ intBox k n, 1 / (4 * α) ≤ @dist X mD.toDist (v +ᵥ x) (v +ᵥ y)) ∧
          1 / (4 * α) ≤ (intBox k n).sup' (nonempty_intBox k n)
            (fun v ↦ @dist X mD.toDist (v +ᵥ x) (v +ᵥ y)) := by
  classical
  obtain ⟨c, hexp_c⟩ := hexp
  have hc_pos : 0 < c := hexp_c.1
  let U : ℕ → SetRel X X := bowenBoxRel (X := X) k c
  have hB : (𝓤 X).HasAntitoneBasis U := bowenBoxRel_hasAntitoneBasis hexp_c
  have hball_mem : {p : X × X | dist p.1 p.2 ≤ c / 3} ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨c / 3, by positivity, fun {_ _} h ↦ h.le⟩
  obtain ⟨L₀, -, hUL₀⟩ := hB.toHasBasis.mem_iff.mp hball_mem
  let L : ℕ := L₀ + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hUL : U L ⊆ {p : X × X | dist p.1 p.2 ≤ c / 3} :=
    (hB.antitone (Nat.le_succ L₀)).trans hUL₀
  have hcomp : ∀ m : ℕ, U (m + L) ○ (U (m + L) ○ U (m + L)) ⊆ U m :=
    bowenBoxRel_three_comp_subset hUL
  let α : ℝ := (2 : ℝ) ^ (1 / (L : ℝ))
  have hα_gt_one : 1 < α := Real.one_lt_rpow (by norm_num) (by positivity)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt_one
  have hαL : α ^ L = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hL_pos.ne',
      Real.rpow_one]
  let r : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα_pos.le⟩
  have hr_pos : 0 < r := NNReal.coe_pos.mp (inv_pos.mpr hα_pos)
  have hr_lt_one : r < 1 := NNReal.coe_lt_coe.mp (inv_lt_one_of_one_lt₀ hα_gt_one)
  have htwo_mul_rL : (2 : ℝ≥0) * r ^ L = 1 := by
    ext; push_cast; change 2 * (α⁻¹) ^ L = 1; rw [inv_pow, hαL]; norm_num
  have hU_comm : ∀ (x y : X) (m : ℕ), (x, y) ∈ U m ↔ (y, x) ∈ U m := fun x y m ↦
    forall₂_congr fun v _ ↦ by rw [dist_comm]
  let ρ : X → X → ℝ≥0 := fun x y ↦ if h : ∃ m : ℕ, (x, y) ∉ U m then r ^ Nat.find h else 0
  have hρ_self : ∀ x : X, ρ x x = 0 := fun x ↦ by
    have hall : ¬ ∃ m : ℕ, (x, x) ∉ U m := by push Not; exact fun _ _ _ ↦ by simp [hc_pos.le]
    exact dite_eq_right hall
  have hρ_comm : ∀ x y : X, ρ x y = ρ y x := fun x y ↦ by
    dsimp only [ρ]; simp only [hU_comm x y]
  have hle_ρ : ∀ {x y : X} {m : ℕ}, r ^ m ≤ ρ x y ↔ (x, y) ∉ U m := by
    intro x y m
    dsimp only [ρ]
    split_ifs with h
    · rw [(pow_right_strictAnti₀ hr_pos hr_lt_one).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨j, hjm, hj⟩ hm ↦ hj (hB.antitone hjm hm), fun hm ↦ ⟨m, le_rfl, hm⟩⟩
    · push Not at h
      simp only [h m, not_true, (pow_pos hr_pos m).not_ge]
  let pm₀ : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist ρ hρ_self hρ_comm
  let d₀ : X → X → ℝ := @dist X pm₀.toDist
  have hd₀_le : ∀ x y : X, d₀ x y ≤ (ρ x y : ℝ) :=
    PseudoMetricSpace.dist_ofPreNNDist_le ρ hρ_self hρ_comm
  have hρ_le_two_d₀ : ∀ x y : X, (ρ x y : ℝ) ≤ 2 * d₀ x y := by
    refine PseudoMetricSpace.le_two_mul_dist_ofPreNNDist ρ hρ_self hρ_comm fun x₁ x₂ x₃ x₄ ↦ ?_
    by_cases H : ∃ m : ℕ, (x₁, x₄) ∉ U m
    · have hρ_eq : ρ x₁ x₄ = r ^ Nat.find H := dite_eq_left H
      have hpow_eq : r ^ Nat.find H = 2 * r ^ (Nat.find H + L) := by
        rw [pow_add, mul_left_comm, htwo_mul_rL, mul_one]
      rw [hρ_eq, hpow_eq, mul_le_mul_iff_right₀ zero_lt_two, le_max_iff, le_max_iff, hle_ρ, hle_ρ,
        hle_ρ]
      by_contra! hall
      exact Nat.find_spec H (hcomp (Nat.find H) ⟨x₂, hall.1, x₃, hall.2.1, hall.2.2⟩)
    · have hρ_eq : ρ x₁ x₄ = 0 := dite_eq_right H
      rw [hρ_eq]
      exact zero_le
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := hr_pos
  have hr_real_lt_one : (r : ℝ) < 1 := hr_lt_one
  have hunif₀ : pm₀.toUniformSpace = mX.toUniformSpace := by
    refine UniformSpace.ext <|
      (@Metric.uniformity_basis_dist_pow X pm₀ (r : ℝ) hr_real_pos hr_real_lt_one).ext
        hB.toHasBasis ?_ ?_
    · refine fun m hm ↦ ⟨m, hm, fun p hp ↦ (hd₀_le p.1 p.2).trans_lt ?_⟩
      rw [← NNReal.coe_pow, NNReal.coe_lt_coe, ← not_le, hle_ρ]
      exact not_not.mpr hp
    · refine fun m _ ↦ ⟨m + L, trivial, fun p hp ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hp
      by_contra hp_not
      have hrm : r ^ m ≤ ρ p.1 p.2 := hle_ρ.mpr hp_not
      have hrm_eq : ((r ^ m : ℝ≥0) : ℝ) = 2 * (r : ℝ) ^ (m + L) := by
        have hnn : r ^ m = 2 * r ^ (m + L) := by
          rw [pow_add, mul_left_comm, htwo_mul_rL, mul_one]
        exact_mod_cast hnn
      have hle1 : 2 * (r : ℝ) ^ (m + L) ≤ (ρ p.1 p.2 : ℝ) := by rw [← hrm_eq]; exact_mod_cast hrm
      have hle2 := hle1.trans (hρ_le_two_d₀ p.1 p.2)
      change d₀ p.1 p.2 < (r : ℝ) ^ (m + L) at hp
      linarith
  let pm : PseudoMetricSpace X :=
    @PseudoMetricSpace.replaceUniformity X mX.toUniformSpace pm₀
      (congrArg (@uniformity X) hunif₀.symm)
  have ht0 : @T0Space X pm.toUniformSpace.toTopologicalSpace :=
    (inferInstance : @T0Space X mX.toUniformSpace.toTopologicalSpace)
  let mD : MetricSpace X := @MetricSpace.ofT0PseudoMetricSpace X pm ht0
  have hunif_mD : mD.toUniformSpace = mX.toUniformSpace := rfl
  refine ⟨α, mD, hα_gt_one, hunif_mD, fun n x y hdist ↦ ?_⟩
  change α ^ (-(n : ℤ)) ≤ d₀ x y at hdist
  have hpow_eq : α ^ (-(n : ℤ)) = ((r ^ n : ℝ≥0) : ℝ) := by
    rw [zpow_neg, zpow_natCast, NNReal.coe_pow]
    change (α ^ n)⁻¹ = (α⁻¹) ^ n
    exact (inv_pow α n).symm
  have hrn_le_ρ : r ^ n ≤ ρ x y := by
    rw [← NNReal.coe_le_coe, ← hpow_eq]
    exact hdist.trans (hd₀_le x y)
  have hnot_Un : (x, y) ∉ U n := hle_ρ.mp hrn_le_ρ
  simp only [U, bowenBoxRel, Set.mem_ofPred_eq, not_forall, not_le] at hnot_Un
  obtain ⟨v, hv_mem, hv_gt⟩ := hnot_Un
  have hnot_U0 : (v +ᵥ x, v +ᵥ y) ∉ U 0 := fun h0 ↦ by
    have hle0 := h0 0 (zero_mem_intBox k 0)
    rw [zero_vadd, zero_vadd] at hle0
    exact not_lt_of_ge hle0 hv_gt
  have hone_le_ρ : (1 : ℝ≥0) ≤ ρ (v +ᵥ x) (v +ᵥ y) := by
    simpa only [pow_zero] using hle_ρ.mpr hnot_U0
  have hone_le_two : (1 : ℝ) ≤ 2 * d₀ (v +ᵥ x) (v +ᵥ y) := by
    have h1 : (1 : ℝ) ≤ (ρ (v +ᵥ x) (v +ᵥ y) : ℝ) := by exact_mod_cast hone_le_ρ
    exact h1.trans (hρ_le_two_d₀ (v +ᵥ x) (v +ᵥ y))
  have hquarter_le_half : 1 / (4 * α) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hd_ge : 1 / (4 * α) ≤ d₀ (v +ᵥ x) (v +ᵥ y) := by linarith
  exact ⟨⟨v, hv_mem, hd_ge⟩,
    hd_ge.trans (Finset.le_sup' (fun w ↦ d₀ (w +ᵥ x) (w +ᵥ y)) hv_mem)⟩

end MeyerovitchTsukamotoMetric

end Dynamics

/-! ### 4. Arnold's Cat Map Expansivity and Shi–Zhou's `ℤ^2`-Action on `UnitAddTorus ℕ` -/

namespace UnitAddTorus

section CatMapExpansivity

private lemma exists_real_lift_norm_eq (u : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = u ∧ |r| = ‖u‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  let m : ℤ := ⌊x + 1 / 2⌋
  let r : ℝ := x - (m : ℝ)
  have hm_zero : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  have hr_coe : (r : UnitAddCircle) = (x : UnitAddCircle) := by
    change ((x - (m : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
    rw [AddCircle.coe_sub, hm_zero, sub_zero]
  have hle1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have habs_le : |r| ≤ |(1 : ℝ)| / 2 := by rw [abs_one, abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨r, hr_coe, ?_⟩
  rw [← hr_coe, ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr habs_le)]

private lemma eq_of_coe_unitAddCircle_eq_of_abs_sub_lt_one {a b : ℝ}
    (hcoe : (a : UnitAddCircle) = (b : UnitAddCircle)) (hab : |a - b| < 1) : a = b := by
  have hzero : ((a - b : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hcoe, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  rw [zsmul_eq_mul, mul_one] at hm
  rw [← hm] at hab
  obtain ⟨h1, h2⟩ := abs_lt.mp (show |m| < 1 by exact_mod_cast hab)
  have hm0 : m = 0 := by omega
  have hsub0 : a - b = 0 := by simpa [hm0] using hm.symm
  linarith

private lemma catHomeo_zpow_sub (n : ℤ) (x y : UnitAddTorus (Fin 2)) :
    ((matrixAutomorphism catMapGL).toHomeomorph ^ n) (x - y) =
      ((matrixAutomorphism catMapGL).toHomeomorph ^ n) x -
        ((matrixAutomorphism catMapGL).toHomeomorph ^ n) y := by
  let f := matrixAutomorphism catMapGL
  have hiter : ∀ (g : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2)) (m : ℕ)
      (a b : UnitAddTorus (Fin 2)), (⇑g.toHomeomorph)^[m] (a - b) =
        (⇑g.toHomeomorph)^[m] a - (⇑g.toHomeomorph)^[m] b := fun g m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih]
      exact map_sub g _ _
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact hiter f m x y
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    simp only [hneg, ← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact hiter f.symm (m + 1) x y

/-- **Zero-orbit rigidity for Arnold's cat map.** Any point `z : UnitAddTorus (Fin 2)` whose full
two-sided orbit under `matrixAutomorphism catMapGL` remains within norm `1 / 5` of `0` must equal
`0`. -/
theorem eq_zero_of_forall_norm_catMap_zpow_le {z : UnitAddTorus (Fin 2)}
    (hz : ∀ n : ℤ, ‖((matrixAutomorphism catMapGL).toHomeomorph ^ n) z‖ ≤ 1 / 5) :
    z = 0 := by
  let catH : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) :=
    (matrixAutomorphism catMapGL).toHomeomorph
  choose w hw_coe hw_abs using fun (n : ℤ) (i : Fin 2) ↦
    exists_real_lift_norm_eq (((catH ^ n) z) i)
  have hw_le : ∀ (n : ℤ) (i : Fin 2), |w n i| ≤ 1 / 5 := fun n i ↦
    (hw_abs n i).trans_le ((norm_le_pi_norm ((catH ^ n) z) i).trans (hz n))
  have hstep_coe : ∀ n : ℤ,
      (fun i : Fin 2 ↦ (w (n + 1) i : UnitAddCircle)) =
        fun i : Fin 2 ↦
          (((TauCeti.catMap.map (Int.castRingHom ℝ)) *ᵥ w n) i : UnitAddCircle) := by
    intro n
    have hz_eq : (catH ^ n) z = fun j : Fin 2 ↦ (w n j : UnitAddCircle) :=
      funext fun j ↦ (hw_coe n j).symm
    have hsucc : (catH ^ (n + 1)) z = matrixEndomorphism TauCeti.catMap ((catH ^ n) z) := by
      rw [add_comm n 1, Dynamics.homeomorph_zpow_add_apply, zpow_one]
      change matrixAutomorphism catMapGL ((catH ^ n) z) = _
      rw [matrixAutomorphism_apply, catMapGL_val]
    ext i
    rw [hw_coe (n + 1) i, hsucc, hz_eq, matrixEndomorphism_coe]
  have hrec0 : ∀ n : ℤ, w (n + 1) 0 = 2 * w n 0 + w n 1 := fun n ↦ by
    have hcoe0 := congrFun (hstep_coe n) 0
    simp only [TauCeti.catMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.coe_castRingHom, Int.cast_ofNat, Int.cast_one, one_mul] at hcoe0
    refine eq_of_coe_unitAddCircle_eq_of_abs_sub_lt_one hcoe0 ?_
    have htri : |w (n + 1) 0 - (2 * w n 0 + w n 1)| ≤
        |w (n + 1) 0| + 2 * |w n 0| + |w n 1| := by
      calc
        |w (n + 1) 0 - (2 * w n 0 + w n 1)|
            ≤ |w (n + 1) 0| + (|2 * w n 0| + |w n 1|) :=
              (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ = |w (n + 1) 0| + 2 * |w n 0| + |w n 1| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith [hw_le (n + 1) 0, hw_le n 0, hw_le n 1]
  have hrec1 : ∀ n : ℤ, w (n + 1) 1 = w n 0 + w n 1 := fun n ↦ by
    have hcoe1 := congrFun (hstep_coe n) 1
    simp only [TauCeti.catMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.coe_castRingHom, Int.cast_one, one_mul] at hcoe1
    refine eq_of_coe_unitAddCircle_eq_of_abs_sub_lt_one hcoe1 ?_
    have htri : |w (n + 1) 1 - (w n 0 + w n 1)| ≤ |w (n + 1) 1| + (|w n 0| + |w n 1|) :=
      (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    linarith [hw_le (n + 1) 1, hw_le n 0, hw_le n 1]
  have htrace : ∀ (n : ℤ) (i : Fin 2), w (n + 1) i + w (n - 1) i = 3 * w n i := fun n i ↦ by
    have h0n := hrec0 n; have h1n := hrec1 n
    have h0p := hrec0 (n - 1); have h1p := hrec1 (n - 1)
    rw [sub_add_cancel] at h0p h1p
    fin_cases i
    · change w (n + 1) 0 + w (n - 1) 0 = 3 * w n 0; linarith
    · change w (n + 1) 1 + w (n - 1) 1 = 3 * w n 1; linarith
  have hw0 : ∀ i : Fin 2, w 0 i = 0 := fun i ↦ by
    let s : Set ℝ := Set.range fun n : ℤ ↦ |w n i|
    have hs_ne : s.Nonempty := ⟨|w 0 i|, 0, rfl⟩
    have hs_bdd : BddAbove s := ⟨1 / 5, by rintro _ ⟨n, rfl⟩; exact hw_le n i⟩
    let S : ℝ := sSup s
    have h0_le_S : |w 0 i| ≤ S := le_csSup hs_bdd ⟨0, rfl⟩
    have hS_le : S ≤ (2 / 3) * S := by
      refine csSup_le hs_ne ?_
      rintro _ ⟨n, rfl⟩
      have hplus : |w (n + 1) i| ≤ S := le_csSup hs_bdd ⟨n + 1, rfl⟩
      have hminus : |w (n - 1) i| ≤ S := le_csSup hs_bdd ⟨n - 1, rfl⟩
      have h3 : 3 * |w n i| ≤ |w (n + 1) i| + |w (n - 1) i| := by
        calc
          3 * |w n i| = |(3 : ℝ) * w n i| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          _ = |w (n + 1) i + w (n - 1) i| := by rw [htrace n i]
          _ ≤ |w (n + 1) i| + |w (n - 1) i| := abs_add_le _ _
      linarith
    have habs0 : |w 0 i| ≤ 0 := by linarith [abs_nonneg (w 0 i)]
    exact abs_nonpos_iff.mp habs0
  ext i
  have h0i := (hw_coe 0 i).symm
  rw [zpow_zero, Homeomorph.one_apply, hw0 i, AddCircle.coe_zero] at h0i
  exact h0i

/-- Arnold's cat map `(matrixAutomorphism catMapGL).toHomeomorph` on `UnitAddTorus (Fin 2)` is
two-sided expansive with explicit constant `1 / 5`. -/
theorem isTwoSidedExpansiveWith_catMap :
    Dynamics.IsTwoSidedExpansiveWith (1 / 5) (matrixAutomorphism catMapGL).toHomeomorph := by
  refine ⟨by norm_num, fun x y hxy ↦ sub_eq_zero.mp ?_⟩
  refine eq_zero_of_forall_norm_catMap_zpow_le fun n ↦ ?_
  rw [catHomeo_zpow_sub, ← dist_eq_norm]
  exact hxy n

/-- Arnold's cat map `(matrixAutomorphism catMapGL).toHomeomorph` on `UnitAddTorus (Fin 2)` is
two-sided expansive. -/
theorem isTwoSidedExpansive_catMap :
    Dynamics.IsTwoSidedExpansive (matrixAutomorphism catMapGL).toHomeomorph :=
  ⟨1 / 5, isTwoSidedExpansiveWith_catMap⟩

/-- Arnold's cat map is not two-sided expansive with threshold `1 / 2`, because the `ℓ^∞` diameter
of `UnitAddTorus (Fin 2)` is `1 / 2`. -/
theorem not_isTwoSidedExpansiveWith_half_catMap :
    ¬ Dynamics.IsTwoSidedExpansiveWith (1 / 2) (matrixAutomorphism catMapGL).toHomeomorph := by
  intro hexp
  let y : UnitAddTorus (Fin 2) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have hy_ne : (0 : UnitAddTorus (Fin 2)) ≠ y := fun h ↦ by
    have h0 := congrFun h 0
    have hnorm := congrArg (‖·‖) h0
    simp only [Pi.zero_apply, norm_zero, y] at hnorm
    have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
      simpa using AddCircle.norm_half_period_eq (1 : ℝ)
    linarith
  refine hy_ne (hexp.2 fun n ↦ ?_)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero

end CatMapExpansivity

/-! ### 5. Shi–Zhou's Continuous Expansive `ℤ^2`-Action on `UnitAddTorus ℕ` -/

section ShiZhouZ2Action

/-- Shi–Zhou's commuting shift-and-cat-map `ℤ^2`-action on bilateral sequences
`ℤ → UnitAddTorus (Fin 2)`, defined by
`(v +ᵥ x) m = ((matrixAutomorphism catMapGL).toHomeomorph ^ (v 1)) (x (m + v 0))`. -/
@[instance_reducible]
def shiZhouSeqAddAction : AddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) where
  vadd v x m := ((matrixAutomorphism catMapGL).toHomeomorph ^ (v 1)) (x (m + v 0))
  zero_vadd x := funext fun m ↦ by
    change ((matrixAutomorphism catMapGL).toHomeomorph ^ ((0 : Fin 2 → ℤ) 1))
      (x (m + (0 : Fin 2 → ℤ) 0)) = x m
    rw [Pi.zero_apply, Pi.zero_apply, zpow_zero, add_zero, Homeomorph.one_apply]
  add_vadd u w x := funext fun m ↦ by
    change ((matrixAutomorphism catMapGL).toHomeomorph ^ ((u + w) 1)) (x (m + (u + w) 0)) =
      ((matrixAutomorphism catMapGL).toHomeomorph ^ (u 1))
        (((matrixAutomorphism catMapGL).toHomeomorph ^ (w 1)) (x (m + u 0 + w 0)))
    simp only [Pi.add_apply]
    rw [Dynamics.homeomorph_zpow_add_apply, add_assoc]

/-- Coordinatewise formula for `UnitAddTorus.shiZhouSeqAddAction`. -/
@[simp, grind =]
lemma shiZhouSeqAddAction_vadd_apply (v : Fin 2 → ℤ) (x : ℤ → UnitAddTorus (Fin 2)) (m : ℤ) :
    @VAdd.vadd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd v x m =
      ((matrixAutomorphism catMapGL).toHomeomorph ^ (v 1)) (x (m + v 0)) := rfl

/-- Joint continuity of `UnitAddTorus.shiZhouSeqAddAction` for the product topology on
`ℤ → UnitAddTorus (Fin 2)`. -/
theorem continuousVAdd_shiZhouSeqAddAction :
    @ContinuousVAdd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd _ _ := by
  refine @Dynamics.continuousVAdd_of_discreteTopology (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) _ _ _
    shiZhouSeqAddAction.toVAdd fun v ↦ continuous_pi fun m ↦ ?_
  exact ((matrixAutomorphism catMapGL).toHomeomorph ^ (v 1)).continuous.comp
    (continuous_apply (m + v 0))

/-- Metric expansivity of `UnitAddTorus.shiZhouSeqAddAction` with respect to
`PiCountable.metricSpace` on `ℤ → UnitAddTorus (Fin 2)`. -/
theorem isExpansiveAddAction_shiZhouSeqAddAction :
    @Dynamics.IsExpansiveAddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2))
      (PiCountable.metricSpace : MetricSpace (ℤ → UnitAddTorus (Fin 2))).toPseudoMetricSpace
      shiZhouSeqAddAction.toVAdd := by
  let c₀ : ℝ := min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℤ)) (1 / 5)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hxy
  obtain ⟨n, hn⟩ :=
    (Dynamics.isTwoSidedExpansiveWith_iff_exists_gt.mp isTwoSidedExpansiveWith_catMap).2 hm
  let z₁ : ℤ → UnitAddTorus (Fin 2) :=
    @VAdd.vadd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd ![m, n] x
  let z₂ : ℤ → UnitAddTorus (Fin 2) :=
    @VAdd.vadd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd ![m, n] y
  refine ⟨![m, n], ?_⟩
  have h0 : dist (z₁ 0) (z₂ 0) =
      dist (((matrixAutomorphism catMapGL).toHomeomorph ^ n) (x m))
        (((matrixAutomorphism catMapGL).toHomeomorph ^ n) (y m)) := by
    simp only [z₁, z₂, shiZhouSeqAddAction_vadd_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add]
  have hmin_le : c₀ ≤ min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℤ)) (dist (z₁ 0) (z₂ 0)) :=
    min_le_min le_rfl (by rw [h0]; exact hn.le)
  have hpi : min ((2⁻¹ : ℝ) ^ Encodable.encode (0 : ℤ)) (dist (z₁ 0) (z₂ 0)) ≤
      @dist (ℤ → UnitAddTorus (Fin 2)) PiCountable.dist z₁ z₂ :=
    PiCountable.min_dist_le_dist_pi z₁ z₂ 0
  change c₀ / 2 < @dist (ℤ → UnitAddTorus (Fin 2)) PiCountable.dist z₁ z₂
  linarith [half_lt_self hc₀_pos]

/-- Explicit computable bijection `ℕ ≃ ℤ × Fin 2` obtained by splitting parity mod `2` and applying
`Dynamics.intNatEquiv.symm` on the quotient. -/
def natEquivIntProdFinTwo : ℕ ≃ ℤ × Fin 2 where
  toFun n := (Dynamics.intNatEquiv.symm (n / 2), ⟨n % 2, Nat.mod_lt n zero_lt_two⟩)
  invFun p := 2 * Dynamics.intNatEquiv p.1 + p.2.val
  left_inv n := by dsimp only; rw [Equiv.apply_symm_apply]; omega
  right_inv := fun ⟨m, ⟨r, hr⟩⟩ ↦ by
    have hdiv : (2 * Dynamics.intNatEquiv m + r) / 2 = Dynamics.intNatEquiv m := by omega
    have hmod : (2 * Dynamics.intNatEquiv m + r) % 2 = r := by omega
    ext
    · dsimp only; rw [hdiv, Equiv.symm_apply_apply]
    · dsimp only; exact hmod

/-- Forward evaluation of `UnitAddTorus.natEquivIntProdFinTwo`. -/
@[simp, grind =]
lemma natEquivIntProdFinTwo_apply (n : ℕ) :
    natEquivIntProdFinTwo n =
      (Dynamics.intNatEquiv.symm (n / 2), ⟨n % 2, Nat.mod_lt n zero_lt_two⟩) := rfl

/-- Inverse evaluation of `UnitAddTorus.natEquivIntProdFinTwo`. -/
@[simp, grind =]
lemma natEquivIntProdFinTwo_symm_apply (p : ℤ × Fin 2) :
    natEquivIntProdFinTwo.symm p = 2 * Dynamics.intNatEquiv p.1 + p.2.val := rfl

/-- Topological additive group isomorphism `UnitAddTorus ℕ ≃ₜ+ (ℤ → UnitAddTorus (Fin 2))`
reindexing coordinates along `UnitAddTorus.natEquivIntProdFinTwo`. -/
def unitAddTorusNatEquivSeq : UnitAddTorus ℕ ≃ₜ+ (ℤ → UnitAddTorus (Fin 2)) where
  toFun x m i := x (natEquivIntProdFinTwo.symm (m, i))
  invFun y n := y (natEquivIntProdFinTwo n).1 (natEquivIntProdFinTwo n).2
  left_inv x := funext fun n ↦ congrArg x (natEquivIntProdFinTwo.symm_apply_apply n)
  right_inv y := funext fun m ↦ funext fun i ↦ by
    dsimp only
    have h := natEquivIntProdFinTwo.apply_symm_apply (m, i)
    rw [congrArg Prod.fst h, congrArg Prod.snd h]
  map_add' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun m ↦ continuous_pi fun i ↦
      continuous_apply (natEquivIntProdFinTwo.symm (m, i))
  continuous_invFun :=
    continuous_pi fun n ↦
      (continuous_apply (natEquivIntProdFinTwo n).2).comp
        (continuous_apply (natEquivIntProdFinTwo n).1)

/-- Coordinatewise evaluation of `UnitAddTorus.unitAddTorusNatEquivSeq`. -/
@[simp, grind =]
lemma unitAddTorusNatEquivSeq_apply (x : UnitAddTorus ℕ) (m : ℤ) (i : Fin 2) :
    unitAddTorusNatEquivSeq x m i = x (natEquivIntProdFinTwo.symm (m, i)) := rfl

/-- Coordinatewise evaluation of `UnitAddTorus.unitAddTorusNatEquivSeq.symm`. -/
@[simp, grind =]
lemma unitAddTorusNatEquivSeq_symm_apply (y : ℤ → UnitAddTorus (Fin 2)) (n : ℕ) :
    unitAddTorusNatEquivSeq.symm y n =
      y (natEquivIntProdFinTwo n).1 (natEquivIntProdFinTwo n).2 := rfl

/-- Shi–Zhou's `ℤ^2`-action on the infinite-dimensional torus `UnitAddTorus ℕ`, transported from
`UnitAddTorus.shiZhouSeqAddAction` along `UnitAddTorus.unitAddTorusNatEquivSeq`. -/
@[instance_reducible]
def shiZhouAddAction : AddAction (Fin 2 → ℤ) (UnitAddTorus ℕ) where
  vadd v x :=
    unitAddTorusNatEquivSeq.symm
      (@VAdd.vadd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd v
        (unitAddTorusNatEquivSeq x))
  zero_vadd x := by
    let _ : AddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) := shiZhouSeqAddAction
    change unitAddTorusNatEquivSeq.symm ((0 : Fin 2 → ℤ) +ᵥ unitAddTorusNatEquivSeq x) = x
    rw [zero_vadd, unitAddTorusNatEquivSeq.symm_apply_apply]
  add_vadd u w x := by
    let _ : AddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) := shiZhouSeqAddAction
    change unitAddTorusNatEquivSeq.symm ((u + w) +ᵥ unitAddTorusNatEquivSeq x) =
      unitAddTorusNatEquivSeq.symm
        (u +ᵥ unitAddTorusNatEquivSeq
          (unitAddTorusNatEquivSeq.symm (w +ᵥ unitAddTorusNatEquivSeq x)))
    rw [unitAddTorusNatEquivSeq.apply_symm_apply, add_vadd]

/-- `UnitAddTorus.unitAddTorusNatEquivSeq` intertwines `UnitAddTorus.shiZhouAddAction` with
`UnitAddTorus.shiZhouSeqAddAction`. -/
@[simp]
lemma unitAddTorusNatEquivSeq_shiZhou_vadd (v : Fin 2 → ℤ) (x : UnitAddTorus ℕ) :
    unitAddTorusNatEquivSeq
      (@VAdd.vadd (Fin 2 → ℤ) (UnitAddTorus ℕ) shiZhouAddAction.toVAdd v x) =
      @VAdd.vadd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) shiZhouSeqAddAction.toVAdd v
        (unitAddTorusNatEquivSeq x) :=
  unitAddTorusNatEquivSeq.apply_symm_apply _

/-- Metric space structure on `UnitAddTorus ℕ` pulled back from `PiCountable.metricSpace` on
`ℤ → UnitAddTorus (Fin 2)` along `UnitAddTorus.unitAddTorusNatEquivSeq`, with `toUniformSpace`
definitionally equal to the product uniformity on `UnitAddTorus ℕ`. -/
@[instance_reducible]
noncomputable def shiZhouNatMetricSpace : MetricSpace (UnitAddTorus ℕ) :=
  let mSeq : MetricSpace (ℤ → UnitAddTorus (Fin 2)) := PiCountable.metricSpace
  let eu : UnitAddTorus ℕ ≃ᵤ (ℤ → UnitAddTorus (Fin 2)) :=
    { toEquiv := unitAddTorusNatEquivSeq.toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_pi.mpr fun m ↦ uniformContinuous_pi.mpr fun i ↦
          Pi.uniformContinuous_proj _ (natEquivIntProdFinTwo.symm (m, i))
      uniformContinuous_invFun :=
        uniformContinuous_pi.mpr fun n ↦
          (Pi.uniformContinuous_proj _ (natEquivIntProdFinTwo n).2).comp
            (Pi.uniformContinuous_proj _ (natEquivIntProdFinTwo n).1) }
  (mSeq.induced unitAddTorusNatEquivSeq unitAddTorusNatEquivSeq.injective).replaceUniformity
    eu.isUniformInducing.comap_uniformity.symm

/-- Joint continuity of `UnitAddTorus.shiZhouAddAction` on `UnitAddTorus ℕ`. -/
theorem continuousVAdd_shiZhouAddAction :
    @ContinuousVAdd (Fin 2 → ℤ) (UnitAddTorus ℕ) shiZhouAddAction.toVAdd _ _ := by
  let _ : AddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) := shiZhouSeqAddAction
  have _ : ContinuousVAdd (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) :=
    continuousVAdd_shiZhouSeqAddAction
  refine @Dynamics.continuousVAdd_of_discreteTopology (Fin 2 → ℤ) (UnitAddTorus ℕ) _ _ _
    shiZhouAddAction.toVAdd fun v ↦ ?_
  change Continuous fun x : UnitAddTorus ℕ ↦
    unitAddTorusNatEquivSeq.symm (v +ᵥ unitAddTorusNatEquivSeq x)
  exact unitAddTorusNatEquivSeq.symm.continuous.comp
    ((continuous_const_vadd v).comp unitAddTorusNatEquivSeq.continuous)

/-- Metric expansivity of `UnitAddTorus.shiZhouAddAction` with respect to
`UnitAddTorus.shiZhouNatMetricSpace`. -/
theorem isExpansiveAddAction_shiZhouAddAction :
    @Dynamics.IsExpansiveAddAction (Fin 2 → ℤ) (UnitAddTorus ℕ)
      shiZhouNatMetricSpace.toPseudoMetricSpace shiZhouAddAction.toVAdd := by
  let _ : MetricSpace (ℤ → UnitAddTorus (Fin 2)) := PiCountable.metricSpace
  let _ : MetricSpace (UnitAddTorus ℕ) := shiZhouNatMetricSpace
  let _ : AddAction (Fin 2 → ℤ) (ℤ → UnitAddTorus (Fin 2)) := shiZhouSeqAddAction
  let _ : AddAction (Fin 2 → ℤ) (UnitAddTorus ℕ) := shiZhouAddAction
  exact (Dynamics.isExpansiveAddAction_iff_of_homeomorph
    unitAddTorusNatEquivSeq.toHomeomorph unitAddTorusNatEquivSeq_shiZhou_vadd).mpr
      isExpansiveAddAction_shiZhouSeqAddAction

/-- **Shi–Zhou Toral Realization.** The infinite-dimensional compact torus `UnitAddTorus ℕ` admits
a uniformly compatible metric and a jointly continuous expansive `(Fin 2 → ℤ)`-action. -/
theorem exists_expansive_z2_addAction_nat :
    ∃ (mT : MetricSpace (UnitAddTorus ℕ)) (act : AddAction (Fin 2 → ℤ) (UnitAddTorus ℕ)),
      mT.toUniformSpace = (inferInstance : UniformSpace (UnitAddTorus ℕ)) ∧
      @ContinuousVAdd (Fin 2 → ℤ) (UnitAddTorus ℕ) act.toVAdd _ _ ∧
      @Dynamics.IsExpansiveAddAction (Fin 2 → ℤ) (UnitAddTorus ℕ)
        mT.toPseudoMetricSpace act.toVAdd :=
  ⟨shiZhouNatMetricSpace, shiZhouAddAction, rfl, continuousVAdd_shiZhouAddAction,
    isExpansiveAddAction_shiZhouAddAction⟩

end ShiZhouZ2Action

end UnitAddTorus
