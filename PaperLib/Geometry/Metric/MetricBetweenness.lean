module

public import PaperLib.Geometry.Metric.PseudometricBetweenness
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Metric Betweenness, Richmond and Richmond's Theorem, and Sharpness Counterexamples

Specialization and geometric realization theory of metric betweenness on metric spaces, building on
`PaperLib.Geometry.Metric.PseudometricBetweenness`:

1. **Strict metric betweenness and degenerate triangles**: `Metric.StrictBetween` (`[rst]_d`),
   symmetry, irreflexivity, Menger's four-point transitivity `StrictBetween.menger`, the
   `IsPseudometricBetweenness` instance `instIsPseudometricBetweennessStrictBetween`, and
   `Metric.IsDegenerateTriangle`.
2. **Equivalence with isometric embeddings into `ℝ`**:
   `Metric.exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real` proving that a
   metric space `V` admits a `StrictBetween`-compatible linear order if and only if it embeds
   isometrically into `ℝ`.
3. **Richmond & Richmond's theorem (1997) and Chvátal & Kantor's six-point theorem (2022)**:
   `Metric.exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle`,
   `Metric.exists_isometry_real_of_forall_isDegenerateTriangle`,
   `Metric.exists_linearOrder_strictBetween_of_fintype`, and
   `Metric.forall_isDegenerateTriangle_of_card_eq_six`.
4. **Sharpness counterexamples**:
   - `Metric.fourCycleMetricSpace`: explicit `4`-point cycle metric on `Fin 4` with unit-side
     distances `1` and diagonal distances `2` in which every `3`-element subset is a degenerate
     triangle yet neither a compatible linear order nor an isometric embedding into `ℝ` exists.
   - `Metric.ptolemyCrossingBetweenness`: Chvátal's `6`-point crossing configuration on `Fin 6`
     forming a valid `IsPseudometricBetweenness` that admits no realizing `MetricSpace (Fin 6)`.

## Main declarations

* `Metric.StrictBetween`, `Metric.strictBetween_def`, `Metric.strictBetween_iff`,
  `Metric.strictBetween_comm`, `Metric.StrictBetween.menger`,
  `Metric.instIsPseudometricBetweennessStrictBetween`.
* `Metric.IsDegenerateTriangle`, `Metric.isDegenerateTriangle_def`,
  `Metric.isDegenerateTriangle_iff`, `Metric.isDegenerateTriangle_triple_iff`.
* `Metric.exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real`.
* `Metric.exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle`,
  `Metric.exists_isometry_real_of_forall_isDegenerateTriangle`,
  `Metric.exists_linearOrder_strictBetween_of_fintype`,
  `Metric.forall_isDegenerateTriangle_of_card_eq_six`.
* `Metric.fourCycleMetricSpace`,
  `Metric.forall_isDegenerateTriangle_fourCycleMetricSpace`,
  `Metric.not_exists_isBetweennessLinearOrder_fourCycleMetricSpace`,
  `Metric.not_exists_isometry_real_fourCycleMetricSpace`.
* `Metric.ptolemyCrossingBetweenness`, `Metric.instIsPseudometricBetweennessPtolemyCrossing`,
  `Metric.not_exists_metricSpace_strictBetween_iff_ptolemyCrossingBetweenness`.

## References

* Vašek Chvátal, Ida Kantor, *Metric spaces in which many triangles are degenerate*,
  arXiv:2209.14361 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Metric

section Dist

variable {V : Type*} [Dist V]

/-- Strict metric betweenness `[rst]` on a type equipped with `Dist`: `r, s, t` are pairwise
distinct and satisfy `dist r s + dist s t = dist r t`. -/
def StrictBetween (r s t : V) : Prop :=
  r ≠ s ∧ s ≠ t ∧ r ≠ t ∧ dist r s + dist s t = dist r t

/-- Unfolding characterization of `Metric.StrictBetween`. -/
theorem strictBetween_def (r s t : V) :
    StrictBetween r s t ↔ r ≠ s ∧ s ≠ t ∧ r ≠ t ∧ dist r s + dist s t = dist r t := Iff.rfl

@[simp, grind =]
lemma strictBetween_iff {r s t : V} :
    StrictBetween r s t ↔ r ≠ s ∧ s ≠ t ∧ r ≠ t ∧ dist r s + dist s t = dist r t := Iff.rfl

/-- Irreflexivity in the first two arguments of `Metric.StrictBetween`.
Tagged `@[simp high]` so it simplifies before `strictBetween_iff` expands the conjunction. -/
@[simp high]
lemma not_strictBetween_self_left (r t : V) : ¬ StrictBetween r r t := by simp

/-- Irreflexivity in the last two arguments of `Metric.StrictBetween`.
Tagged `@[simp high]` so it simplifies before `strictBetween_iff` expands the conjunction. -/
@[simp high]
lemma not_strictBetween_self_right (r s : V) : ¬ StrictBetween r s s := by simp

/-- Irreflexivity in the outer arguments of `Metric.StrictBetween`.
Tagged `@[simp high]` so it simplifies before `strictBetween_iff` expands the conjunction. -/
@[simp high]
lemma not_strictBetween_self_outer (r s : V) : ¬ StrictBetween r s r := by simp

/-- A subset `T : Set V` is a *degenerate triangle* if `T = {r, s, t}` for some triple satisfying
`Metric.StrictBetween r s t`. -/
def IsDegenerateTriangle (T : Set V) : Prop :=
  IsDegenerateFor StrictBetween T

/-- Unfolding characterization of `Metric.IsDegenerateTriangle`. -/
theorem isDegenerateTriangle_def (T : Set V) :
    IsDegenerateTriangle T ↔ IsDegenerateFor StrictBetween T := Iff.rfl

@[simp, grind =]
lemma isDegenerateTriangle_iff {T : Set V} :
    IsDegenerateTriangle T ↔ IsDegenerateFor StrictBetween T := Iff.rfl

end Dist

section PseudoMetricSpace

variable {V : Type*} [PseudoMetricSpace V]

/-- Symmetry of `Metric.StrictBetween` in its outer endpoints. -/
theorem StrictBetween.symm {r s t : V} (h : StrictBetween r s t) : StrictBetween t s r := by
  rcases h with ⟨hrs, hst, hrt, hd⟩
  refine ⟨hst.symm, hrs.symm, hrt.symm, ?_⟩
  rw [dist_comm t s, dist_comm s r, dist_comm t r]; linarith

/-- Equivalence expressing outer-endpoint symmetry of `Metric.StrictBetween`. -/
theorem strictBetween_comm {r s t : V} : StrictBetween r s t ↔ StrictBetween t s r :=
  ⟨StrictBetween.symm, StrictBetween.symm⟩

end PseudoMetricSpace

section MetricSpace

variable {V : Type*} [MetricSpace V]

/-- **Menger's four-point transitivity in metric spaces**: `StrictBetween a b c` and
`StrictBetween a c d` imply `StrictBetween a b d` and `StrictBetween b c d`. -/
theorem StrictBetween.menger {a b c d : V} (habc : StrictBetween a b c)
    (hacd : StrictBetween a c d) :
    StrictBetween a b d ∧ StrictBetween b c d := by
  rcases habc with ⟨hab, hbc, _, hd_abc⟩
  rcases hacd with ⟨_, hcd, had, hd_acd⟩
  have h_tri1 : dist a d ≤ dist a b + dist b d := dist_triangle a b d
  have h_tri2 : dist b d ≤ dist b c + dist c d := dist_triangle b c d
  have hd_abd : dist a b + dist b d = dist a d := by linarith
  have hd_bcd : dist b c + dist c d = dist b d := by linarith
  have hbd : b ≠ d := by
    intro h_eq
    subst h_eq
    have h0 : dist b c = 0 := by
      have hc0 : 0 ≤ dist b c := dist_nonneg
      have hcb : dist c b = dist b c := dist_comm c b
      have hbb : dist b b = 0 := dist_self b
      linarith
    exact hbc (eq_of_dist_eq_zero h0)
  exact ⟨⟨hab, hbd, had, hd_abd⟩, ⟨hbc, hcd, hbd, hd_bcd⟩⟩

/-- Strict metric betweenness on any `MetricSpace` satisfies the axioms of a pseudometric
betweenness (`Metric.IsPseudometricBetweenness`). -/
instance instIsPseudometricBetweennessStrictBetween :
    IsPseudometricBetweenness (StrictBetween (V := V)) where
  ne_of_rel h := ⟨h.1, h.2.1, h.2.2.1⟩
  symm h := h.symm
  not_swap_left {a b c} habc hbac := by
    rcases habc with ⟨hab, _, _, hd1⟩
    rcases hbac with ⟨_, _, _, hd2⟩
    have hba : dist b a = dist a b := dist_comm b a
    have h0 : dist a b = 0 := by linarith
    exact hab (eq_of_dist_eq_zero h0)
  menger := StrictBetween.menger

/-- Characterization of `Metric.IsDegenerateTriangle` on a three-element set `{a, b, c}` of
pairwise distinct points in a metric space.
Tagged `@[simp high]` so it simplifies directly before `isDegenerateTriangle_iff`. -/
@[simp high]
theorem isDegenerateTriangle_triple_iff {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsDegenerateTriangle {a, b, c} ↔
      StrictBetween a b c ∨ StrictBetween b a c ∨ StrictBetween a c b :=
  isDegenerateFor_triple_iff hab hbc hac

@[instance_reducible]
private noncomputable def pullbackLinearOrder {α : Type*} (f : α → ℝ)
    (hf : Function.Injective f) : LinearOrder α where
  le x y := f x ≤ f y
  lt x y := f x < f y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := hf (le_antisymm hxy hyx)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_total x y := le_total (f x) (f y)
  toDecidableLE x y := inferInstanceAs (Decidable (f x ≤ f y))
  toDecidableLT x y := inferInstanceAs (Decidable (f x < f y))
  toDecidableEq x y := decidable_of_iff (f x = f y) hf.eq_iff
  min a b := @ite _ (f a ≤ f b) (inferInstanceAs (Decidable (f a ≤ f b))) a b
  max a b := @ite _ (f a ≤ f b) (inferInstanceAs (Decidable (f a ≤ f b))) b a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b := @compareOfLessAndEq α a b ⟨fun x y ↦ f x < f y⟩
    (inferInstanceAs (Decidable (f a < f b)))
    (fun x y ↦ decidable_of_iff (f x = f y) hf.eq_iff)
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- **Equivalence of compatible linear orders and isometric embeddings into `ℝ`**: a metric space
`V` admits a linear order compatible with `Metric.StrictBetween` if and only if there exists an
isometric embedding `f : V → ℝ`. -/
theorem exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real :
    (∃ l : LinearOrder V, IsBetweennessLinearOrder (StrictBetween (V := V)) l) ↔
      ∃ f : V → ℝ, Isometry f := by
  constructor
  · rintro ⟨l, hl⟩
    rcases isEmpty_or_nonempty V with h_empty | ⟨⟨o⟩⟩
    · exact ⟨isEmptyElim, Isometry.of_dist_eq fun x ↦ isEmptyElim x⟩
    · let f : V → ℝ := fun x ↦ @ite _ (l.le o x) (l.toDecidableLE o x) (dist o x) (-dist o x)
      have dist_le : ∀ x y : V, l.le x y → dist (f x) (f y) = dist x y := by
        intro x y hxy
        have hxy_cases : l.lt x y ∨ x = y := (@le_iff_lt_or_eq V l.toPartialOrder x y).mp hxy
        rcases hxy_cases with hxy_lt | rfl
        · have hox_tri : l.lt o x ∨ o = x ∨ l.lt x o := @lt_trichotomy V l o x
          have hoy_tri : l.lt o y ∨ o = y ∨ l.lt y o := @lt_trichotomy V l o y
          have le_of_lt : ∀ {a b : V}, l.lt a b → l.le a b :=
            fun h ↦ (@le_of_lt V l.toPreorder _ _ h)
          have not_le_of_lt : ∀ {a b : V}, l.lt a b → ¬ l.le b a :=
            fun h ↦ (@not_le_of_gt V l.toPreorder _ _ h)
          have hxy_nn : 0 ≤ dist x y := dist_nonneg
          rcases hox_tri with hox | rfl | hxo
          · have hoy : l.lt o y := @lt_trans V l.toPreorder o x y hox hxy_lt
            have hd := (hl hox hxy_lt).2.2.2
            have hfx : f x = dist o x := ite_eq_left (le_of_lt hox)
            have hfy : f y = dist o y := ite_eq_left (le_of_lt hoy)
            rw [Real.dist_eq, hfx, hfy, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          · have hfx : f o = dist o o := ite_eq_left (l.le_refl o)
            have hfy : f y = dist o y := ite_eq_left (le_of_lt hxy_lt)
            rw [Real.dist_eq, hfx, hfy, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
          · rcases hoy_tri with hoy | rfl | hyo
            · have hd := (hl hxo hoy).2.2.2
              have hfx : f x = -dist o x := ite_eq_right (not_le_of_lt hxo)
              have hfy : f y = dist o y := ite_eq_left (le_of_lt hoy)
              have hxo_symm : dist x o = dist o x := dist_comm x o
              have hnonneg : 0 ≤ dist o x + dist o y := by positivity
              rw [Real.dist_eq, hfx, hfy]
              have hsub : -dist o x - dist o y = -(dist o x + dist o y) := by ring
              rw [hsub, abs_neg, abs_of_nonneg hnonneg]
              linarith
            · have hfx : f x = -dist o x := ite_eq_right (not_le_of_lt hxo)
              have hfy : f o = dist o o := ite_eq_left (l.le_refl o)
              rw [Real.dist_eq, hfx, hfy, dist_self, sub_zero, abs_neg, dist_comm,
                abs_of_nonneg dist_nonneg]
            · have hd := (hl hxy_lt hyo).2.2.2
              have hfx : f x = -dist o x := ite_eq_right (not_le_of_lt hxo)
              have hfy : f y = -dist o y := ite_eq_right (not_le_of_lt hyo)
              have hyo_symm : dist y o = dist o y := dist_comm y o
              have hxo_symm : dist x o = dist o x := dist_comm x o
              rw [Real.dist_eq, hfx, hfy]
              have hsub : -dist o x - -dist o y = -(dist o x - dist o y) := by ring
              rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
              linarith
        · simp
      refine ⟨f, Isometry.of_dist_eq fun x y ↦ ?_⟩
      rcases l.le_total x y with hxy | hyx
      · exact dist_le x y hxy
      · rw [dist_comm (f x) (f y), dist_comm x y]
        exact dist_le y x hyx
  · rintro ⟨f, hf⟩
    refine ⟨pullbackLinearOrder f hf.injective, fun r s t hrs hst ↦ ?_⟩
    have hrs' : f r < f s := hrs
    have hst' : f s < f t := hst
    have hrt' : f r < f t := lt_trans hrs' hst'
    refine ⟨fun e ↦ ne_of_lt hrs' (congrArg f e), fun e ↦ ne_of_lt hst' (congrArg f e),
      fun e ↦ ne_of_lt hrt' (congrArg f e), ?_⟩
    rw [← hf.dist_eq r s, ← hf.dist_eq s t, ← hf.dist_eq r t,
      Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_neg (sub_neg.mpr hrs'), abs_of_neg (sub_neg.mpr hst'), abs_of_neg (sub_neg.mpr hrt')]
    ring

/-- **Richmond and Richmond's Theorem (1997), order form**: if a metric space `V` has extended
cardinality `5 ≤ ENat.card V` (finite or infinite) and every `3`-element subset is a degenerate
triangle, then `V` admits a linear order compatible with `Metric.StrictBetween`. -/
theorem exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle
    (hcard : 5 ≤ ENat.card V) (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder (StrictBetween (V := V)) l :=
  exists_isBetweennessLinearOrder_of_forall_isDegenerateFor hcard hdeg

/-- **Richmond and Richmond's Theorem (1997), isometric-embedding form**: if a metric space `V`
has extended cardinality `5 ≤ ENat.card V` (finite or infinite) and every `3`-element subset is a
degenerate triangle, then `V` embeds isometrically into `ℝ`. -/
theorem exists_isometry_real_of_forall_isDegenerateTriangle
    (hcard : 5 ≤ ENat.card V) (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) :
    ∃ f : V → ℝ, Isometry f :=
  exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real.mp
    (exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle hcard hdeg)

/-- Finite-type specialization of `exists_linearOrder_strictBetween_of_forall_isDegenerateTriangle`
for `[Fintype V]` with `5 ≤ Fintype.card V`. -/
theorem exists_linearOrder_strictBetween_of_fintype [Fintype V] (hcard : 5 ≤ Fintype.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder (StrictBetween (V := V)) l :=
  exists_isBetweennessLinearOrder_of_fintype hcard hdeg

/-- **Chvátal and Kantor's Six-Point 19-of-20 Theorem**: in any `6`-point metric space `V`, if at
least `19` three-element subsets of `V` are degenerate triangles, then all `20` three-element
subsets of `V` are degenerate triangles. -/
theorem forall_isDegenerateTriangle_of_card_eq_six [Fintype V] (hV : Fintype.card V = 6)
    {E : Finset (Finset V)} (hE_card : ∀ T ∈ E, #T = 3) (hE_nineteen : 19 ≤ #E)
    (hE_deg : ∀ T ∈ E, IsDegenerateTriangle (T : Set V)) :
    ∀ T : Set V, T.ncard = 3 → IsDegenerateTriangle T :=
  forall_isDegenerateFor_of_card_eq_six hV hE_card hE_nineteen hE_deg

end MetricSpace

section FourCycleCounterexample

/-- Geometric embedding of `Fin 4` onto the unit `ℓ∞`-diamond in `ℝ × ℝ` realizing the four-point
cycle metric with adjacent distances `1` and diagonal distances `2`. -/
def fourCycleEmbed : Fin 4 → ℝ × ℝ
  | 0 => (-1, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (0, -1)

/-- Injectivity of `Metric.fourCycleEmbed`. -/
theorem fourCycleEmbed_injective : Function.Injective fourCycleEmbed := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [fourCycleEmbed] at hij; norm_num at hij)

/-- **Four-point cycle sharpness metric space** on `Fin 4`: adjacent cycle pairs `(0, 1)`, `(1, 2)`,
`(2, 3)`, `(3, 0)` have distance `1` and diagonals `(0, 2)`, `(1, 3)` have distance `2`. Every
`3`-element subset is a degenerate triangle, yet `Fin 4` admits no compatible linear order and no
isometric embedding into `ℝ`. -/
@[instance_reducible]
def fourCycleMetricSpace : MetricSpace (Fin 4) :=
  MetricSpace.induced fourCycleEmbed fourCycleEmbed_injective inferInstance

/-- Exact distance `dist 0 1 = 1` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_0_1 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 0 1 = 1 := by
  change dist (fourCycleEmbed 0) (fourCycleEmbed 1) = 1
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

/-- Exact distance `dist 1 2 = 1` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_1_2 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 1 2 = 1 := by
  change dist (fourCycleEmbed 1) (fourCycleEmbed 2) = 1
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

/-- Exact distance `dist 2 3 = 1` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_2_3 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 2 3 = 1 := by
  change dist (fourCycleEmbed 2) (fourCycleEmbed 3) = 1
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

/-- Exact distance `dist 3 0 = 1` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_3_0 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 3 0 = 1 := by
  change dist (fourCycleEmbed 3) (fourCycleEmbed 0) = 1
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

/-- Exact diagonal distance `dist 0 2 = 2` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_0_2 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 0 2 = 2 := by
  change dist (fourCycleEmbed 0) (fourCycleEmbed 2) = 2
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

/-- Exact diagonal distance `dist 1 3 = 2` in `Metric.fourCycleMetricSpace`. -/
theorem fourCycleMetricSpace_dist_1_3 :
    @dist (Fin 4) fourCycleMetricSpace.toDist 1 3 = 2 := by
  change dist (fourCycleEmbed 1) (fourCycleEmbed 3) = 2
  rw [Prod.dist_eq]; dsimp [fourCycleEmbed]; rw [Real.dist_eq, Real.dist_eq]; norm_num

private lemma fourCycleMetricSpace_isFourCycle :
    IsBetweennessFourCycle (@StrictBetween (Fin 4) fourCycleMetricSpace.toDist) 0 1 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rw [fourCycleMetricSpace_dist_0_1, fourCycleMetricSpace_dist_1_2,
      fourCycleMetricSpace_dist_0_2]; norm_num
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rw [fourCycleMetricSpace_dist_1_2, fourCycleMetricSpace_dist_2_3,
      fourCycleMetricSpace_dist_1_3]; norm_num
  · refine ⟨by decide, by decide, by decide, ?_⟩
    have h20 : @dist (Fin 4) fourCycleMetricSpace.toDist 2 0 = 2 := by
      rw [@dist_comm (Fin 4) fourCycleMetricSpace.toPseudoMetricSpace 2 0,
        fourCycleMetricSpace_dist_0_2]
    rw [fourCycleMetricSpace_dist_2_3, fourCycleMetricSpace_dist_3_0, h20]; norm_num
  · refine ⟨by decide, by decide, by decide, ?_⟩
    have h31 : @dist (Fin 4) fourCycleMetricSpace.toDist 3 1 = 2 := by
      rw [@dist_comm (Fin 4) fourCycleMetricSpace.toPseudoMetricSpace 3 1,
        fourCycleMetricSpace_dist_1_3]
    rw [fourCycleMetricSpace_dist_3_0, fourCycleMetricSpace_dist_0_1, h31]; norm_num

/-- Every `3`-element subset of `Fin 4` is a degenerate triangle in `Metric.fourCycleMetricSpace`,
showing sharpness of `5 ≤ ENat.card V` in Richmond and Richmond's theorem. -/
theorem forall_isDegenerateTriangle_fourCycleMetricSpace :
    ∀ T : Set (Fin 4), T.ncard = 3 →
      @IsDegenerateTriangle (Fin 4) fourCycleMetricSpace.toDist T := by
  intro T hT
  have hcompl : Tᶜ.ncard = 1 := by
    rw [Set.ncard_compl T, Nat.card_eq_fintype_card, Fintype.card_fin, hT]
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp hcompl
  have hT_eq : T = {k}ᶜ := by rw [← compl_compl T, hk]
  obtain ⟨h012, h123, h230, h301⟩ := fourCycleMetricSpace_isFourCycle
  fin_cases k
  · refine ⟨1, 2, 3, ?_, h123⟩
    rw [hT_eq]; ext x; fin_cases x <;> decide
  · refine ⟨2, 3, 0, ?_, h230⟩
    rw [hT_eq]; ext x; fin_cases x <;> decide
  · refine ⟨3, 0, 1, ?_, h301⟩
    rw [hT_eq]; ext x; fin_cases x <;> decide
  · refine ⟨0, 1, 2, ?_, h012⟩
    rw [hT_eq]; ext x; fin_cases x <;> decide

/-- `Metric.fourCycleMetricSpace` admits no linear order compatible with strict metric
betweenness. -/
theorem not_exists_isBetweennessLinearOrder_fourCycleMetricSpace :
    ¬ ∃ l : LinearOrder (Fin 4),
        IsBetweennessLinearOrder (@StrictBetween (Fin 4) fourCycleMetricSpace.toDist) l :=
  @not_exists_isBetweennessLinearOrder_of_isBetweennessFourCycle (Fin 4)
    (@StrictBetween (Fin 4) fourCycleMetricSpace.toDist)
    (@instIsPseudometricBetweennessStrictBetween (Fin 4) fourCycleMetricSpace)
    0 1 2 3 fourCycleMetricSpace_isFourCycle

/-- `Metric.fourCycleMetricSpace` admits no isometric embedding into `ℝ`. -/
theorem not_exists_isometry_real_fourCycleMetricSpace :
    ¬ ∃ f : Fin 4 → ℝ,
        @Isometry (Fin 4) ℝ fourCycleMetricSpace.toPseudoEMetricSpace inferInstance f := by
  rw [← @exists_isBetweennessLinearOrder_strictBetween_iff_exists_isometry_real
    (Fin 4) fourCycleMetricSpace]
  exact not_exists_isBetweennessLinearOrder_fourCycleMetricSpace

end FourCycleCounterexample

section NonMetricPseudometricWitness

/-- Chvátal's six-point crossing ternary relation on `Fin 6`, consisting of the four symmetric
triples with `4` between `0, 1`, `4` between `2, 3`, `5` between `0, 2`, and `5` between `1, 3`. -/
def ptolemyCrossingBetweenness (a b c : Fin 6) : Prop :=
  (b = 4 ∧ ((a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0) ∨ (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2))) ∨
  (b = 5 ∧ ((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0) ∨ (a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1)))

/-- Unfolding characterization of `Metric.ptolemyCrossingBetweenness`. -/
theorem ptolemyCrossingBetweenness_def (a b c : Fin 6) :
    ptolemyCrossingBetweenness a b c ↔
      (b = 4 ∧ ((a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0) ∨ (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2))) ∨
      (b = 5 ∧ ((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0) ∨ (a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1))) :=
  Iff.rfl

@[simp, grind =]
lemma ptolemyCrossingBetweenness_iff {a b c : Fin 6} :
    ptolemyCrossingBetweenness a b c ↔
      (b = 4 ∧ ((a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0) ∨ (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2))) ∨
      (b = 5 ∧ ((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0) ∨ (a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1))) :=
  Iff.rfl

private lemma ptolemyCrossingBetweenness_mid_val {a b c : Fin 6}
    (h : ptolemyCrossingBetweenness a b c) : 4 ≤ b.val := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

private lemma ptolemyCrossingBetweenness_left_val {a b c : Fin 6}
    (h : ptolemyCrossingBetweenness a b c) : a.val < 4 := by
  rcases h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ |
    ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> decide

private lemma ptolemyCrossingBetweenness_right_val {a b c : Fin 6}
    (h : ptolemyCrossingBetweenness a b c) : c.val < 4 := by
  rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
    ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> decide

/-- `Metric.ptolemyCrossingBetweenness` satisfies all axioms of a pseudometric betweenness. -/
instance instIsPseudometricBetweennessPtolemyCrossing :
    IsPseudometricBetweenness ptolemyCrossingBetweenness where
  ne_of_rel h := by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
  symm h := by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp [ptolemyCrossingBetweenness]
  not_swap_left h1 h2 :=
    Nat.not_lt.mpr (ptolemyCrossingBetweenness_mid_val h2)
      (ptolemyCrossingBetweenness_left_val h1)
  menger h1 h2 :=
    absurd (ptolemyCrossingBetweenness_right_val h1)
      (Nat.not_lt.mpr (ptolemyCrossingBetweenness_mid_val h2))

/-- `Metric.ptolemyCrossingBetweenness` is a non-metric pseudometric betweenness: no `MetricSpace`
structure on `Fin 6` induces `ptolemyCrossingBetweenness` as its `StrictBetween` relation. -/
theorem not_exists_metricSpace_strictBetween_iff_ptolemyCrossingBetweenness :
    ¬ ∃ m : MetricSpace (Fin 6),
        ∀ a b c : Fin 6,
          @StrictBetween (Fin 6) m.toDist a b c ↔ ptolemyCrossingBetweenness a b c := by
  rintro ⟨m, hm⟩
  let d := @dist (Fin 6) m.toDist
  have h041 : d 0 4 + d 4 1 = d 0 1 := ((hm 0 4 1).mpr (by simp)).2.2.2
  have h243 : d 2 4 + d 4 3 = d 2 3 := ((hm 2 4 3).mpr (by simp)).2.2.2
  have h052 : d 0 5 + d 5 2 = d 0 2 := ((hm 0 5 2).mpr (by simp)).2.2.2
  have h153 : d 1 5 + d 5 3 = d 1 3 := ((hm 1 5 3).mpr (by simp)).2.2.2
  have tri_042 : d 0 2 ≤ d 0 4 + d 4 2 := @dist_triangle (Fin 6) m.toPseudoMetricSpace 0 4 2
  have tri_143 : d 1 3 ≤ d 1 4 + d 4 3 := @dist_triangle (Fin 6) m.toPseudoMetricSpace 1 4 3
  have tri_051 : d 0 1 ≤ d 0 5 + d 5 1 := @dist_triangle (Fin 6) m.toPseudoMetricSpace 0 5 1
  have tri_253 : d 2 3 ≤ d 2 5 + d 5 3 := @dist_triangle (Fin 6) m.toPseudoMetricSpace 2 5 3
  have sym_42 : d 4 2 = d 2 4 := @dist_comm (Fin 6) m.toPseudoMetricSpace 4 2
  have sym_14 : d 1 4 = d 4 1 := @dist_comm (Fin 6) m.toPseudoMetricSpace 1 4
  have sym_51 : d 5 1 = d 1 5 := @dist_comm (Fin 6) m.toPseudoMetricSpace 5 1
  have sym_25 : d 2 5 = d 5 2 := @dist_comm (Fin 6) m.toPseudoMetricSpace 2 5
  have heq_042 : d 0 4 + d 4 2 = d 0 2 := by linarith
  have hsb_042 : @StrictBetween (Fin 6) m.toDist 0 4 2 :=
    ⟨by decide, by decide, by decide, heq_042⟩
  have hpt_042 : ptolemyCrossingBetweenness 0 4 2 := (hm 0 4 2).mp hsb_042
  have hnot_042 : ¬ ptolemyCrossingBetweenness 0 4 2 := by simp [ptolemyCrossingBetweenness]
  exact hnot_042 hpt_042

end NonMetricPseudometricWitness

end Metric
