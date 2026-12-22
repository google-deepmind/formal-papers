module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension

import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.LayeredBorelToast
import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Boundary Asymptotic Dimension Reduction for Borel Extended Metrics

This module establishes subtype permanence for Borel extended metrics with finite natural-radius
balls, Borel measurability of persistent metric equivalence-relation boundaries, and the canonical
`borelMin` asymptotic dimension reduction theorem on persistent boundary intersections of locally
finite Borel extended metrics on standard Borel spaces (Conley, Jackson, Marks, Seward, and
Tucker-Drob, *Borel asymptotic dimension and hyperfinite equivalence relations*):

1. **Subtype permanence (`IsBorelExtendedMetric.subtype`,
   `IsBorelExtendedMetric.finite_rhoBall_subtype`)**:
   restricting a Borel extended metric `ρ` to any subset `S : Set X` preserves both
   `IsBorelExtendedMetric` and finiteness of natural-radius closed balls.
2. **Metric boundaries and persistent boundary measurability (`Descriptive.rhoBoundary`,
   `IsBorelExtendedMetric.measurableSet_inter_rhoBoundary`)**:
   natural-radius boundaries `rhoBoundary ρ r F = {x : X | ∃ y ∈ rhoBall ρ x r, ¬ F x y}` and
   persistent boundary intersections `⋂ t ≥ k, {x : X | ∃ y ∈ rhoBall ρ x (2 * r t), ¬ F t x y}`
   of Borel equivalence relations are measurable in `X`.
3. **Boundary asymptotic dimension reduction
   (`IsBorelExtendedMetric.hasBorelAsymptoticDimLe_inter_rhoBoundary`)**:
   if sequences `r R : ℕ → ℕ`, `F : ℕ → Setoid X`, and `D : ℕ → ℕ` satisfy `t + 2 * r t ≤ R t`,
   `(F t).IsBorel`, diameter bound `D t`, and `(n + 2)`-multiplicity on `R t`-balls, then at every
   cutoff `k : ℕ`, selecting the `BorelLE`-least element of the `(F t)`-saturation of the
   `2 * r t`-ball omits the `BorelLE`-greatest class minimum among `F t`-classes meeting an
   `R t`-ball whenever a point lies on the `2 * r t`-boundary, reducing Borel asymptotic dimension
   on `Zk = ⋂ t ≥ k, {x : X | ∃ y ∈ rhoBall ρ x (2 * r t), ¬ F t x y}` to at most `n`.
4. **Domain-authentic witnesses on `ℤ`**:
   subtype permanence of `intStepGraph.pathEDist` on `{0, 1} : Set ℤ`, and explicit dimension
   reduction from `1` to `0` on a nontrivial persistent boundary around `0` in `intStepGraph`
   contrasted with `¬ intStepGraph.HasBorelAsymptoticDimLe 0`.

## Main declarations

- `Descriptive.IsBorelExtendedMetric.subtype`,
  `Descriptive.IsBorelExtendedMetric.finite_rhoBall_subtype`: subtype restriction of Borel extended
  metrics and finite natural-radius balls.
- `Descriptive.rhoBoundary`, `Descriptive.rhoBoundary_def`, `Descriptive.mem_rhoBoundary_iff`,
  `Descriptive.IsBorelExtendedMetric.measurableSet_inter_rhoBoundary`: metric equivalence-relation
  boundaries and persistent boundary measurability.
- `Descriptive.IsBorelExtendedMetric.hasBorelAsymptoticDimLe_inter_rhoBoundary`: boundary Borel
  asymptotic dimension reduction from multiplicity `n + 2` to dimension at most `n`.
- `Descriptive.isBorelExtendedMetric_subtype_pair_intStepGraph`,
  `Descriptive.intBoundaryScaleSetoid`, `Descriptive.intBoundaryScaleSetoid_def`,
  `Descriptive.intBoundaryScaleSetoid_rel`,
  `Descriptive.hasBorelAsymptoticDimLe_zero_intStepBoundary`: positive and sharpness witnesses on
  `ℤ`.

## References

* Ruijun Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*,
  arXiv:2609.17177 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Descriptive

section SubtypeAndBoundaries

/-- Restriction of a Borel extended metric `ρ` on `X` to any subset `S : Set X` is a Borel
extended metric on `S`. -/
theorem IsBorelExtendedMetric.subtype.{u}
    {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) (S : Set X) :
    IsBorelExtendedMetric (fun u v : S ↦ ρ u.val v.val) := by
  refine isBorelExtendedMetric_iff.mpr ⟨fun u ↦ hρ.self u.val, fun u v ↦ hρ.comm u.val v.val,
    fun u v w ↦ hρ.triangle u.val v.val w.val, fun c ↦ ?_⟩
  exact (hρ.measurableSet_le c).preimage
    (Measurable.prodMap measurable_subtypeVal measurable_subtypeVal)

/-- Restriction of a Borel extended metric with finite natural-radius balls to any subset
`S : Set X` still has finite natural-radius balls. -/
theorem IsBorelExtendedMetric.finite_rhoBall_subtype.{u}
    {X : Type u} {ρ : X → X → ℝ≥0∞}
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (S : Set X) (k : ℕ) (u : S) :
    (rhoBall (fun a b : S ↦ ρ a.val b.val) u (k : ℝ≥0∞)).Finite := by
  have himg : Subtype.val '' rhoBall (fun a b : S ↦ ρ a.val b.val) u (k : ℝ≥0∞) ⊆
      rhoBall ρ u.val (k : ℝ≥0∞) := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_rhoBall_iff.mpr (mem_rhoBall_iff.mp hv)
  exact ((hfin_ball k u.val).subset himg).of_finite_image Subtype.coe_injective.injOn

/-- The **`r`-boundary** `Descriptive.rhoBoundary ρ r F` of an equivalence relation `F : Setoid X`
with respect to `ρ : X → X → ℝ≥0∞`, consisting of all `x : X` whose closed `r`-ball contains a
point `y` not `F`-equivalent to `x`. -/
def rhoBoundary.{u} {X : Type u} (ρ : X → X → ℝ≥0∞) (r : ℝ≥0∞) (F : Setoid X) : Set X :=
  {x : X | ∃ y ∈ rhoBall ρ x r, ¬ F x y}

/-- Unfolding identity for `Descriptive.rhoBoundary`. -/
lemma rhoBoundary_def.{u} {X : Type u} (ρ : X → X → ℝ≥0∞) (r : ℝ≥0∞) (F : Setoid X) :
    rhoBoundary ρ r F = {x : X | ∃ y ∈ rhoBall ρ x r, ¬ F x y} := rfl

/-- Membership characterization for `Descriptive.rhoBoundary`. -/
@[simp, grind =]
lemma mem_rhoBoundary_iff.{u} {X : Type u} {ρ : X → X → ℝ≥0∞} {r : ℝ≥0∞} {F : Setoid X} {x : X} :
    x ∈ rhoBoundary ρ r F ↔ ∃ y ∈ rhoBall ρ x r, ¬ F x y := Iff.rfl

/-- On a standard Borel space `X`, the persistent boundary intersection
`⋂ t : ℕ, ⋂ _ : k ≤ t, {x : X | ∃ y ∈ rhoBall ρ x (2 * r t), ¬ F t x y}` is measurable. -/
theorem IsBorelExtendedMetric.measurableSet_inter_rhoBoundary.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (r : ℕ → ℕ) {F : ℕ → Setoid X} (hF_borel : ∀ t : ℕ, (F t).IsBorel) (k : ℕ) :
    MeasurableSet
      (⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : X | ∃ y ∈ rhoBall ρ x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}) :=
  MeasurableSet.iInter fun t ↦
    MeasurableSet.iInter fun _ ↦
      hρ.measurableSet_rhoBoundary hfin_ball (hF_borel t) (2 * r t)

end SubtypeAndBoundaries

section BoundaryDimensionReduction

private lemma exists_mem_forall_borelLE_ge.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {M : Set X} (hne : M.Nonempty) (hfin : M.Finite) :
    ∃ m_max ∈ M, ∀ m ∈ M, BorelLE m m_max := by
  let _ : LinearOrder X := borelLinearOrder X
  have hfin_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  exact ⟨hfin.toFinset.max' hfin_ne,
    hfin.mem_toFinset.mp (Finset.max'_mem _ hfin_ne),
    fun m hm ↦ Finset.le_max' _ m (hfin.mem_toFinset.mpr hm)⟩

private def borelBallSat.{u} {X : Type u} (ρ : X → X → ℝ≥0∞) (rad : ℕ) (F : Setoid X)
    (z : X) : Set X :=
  {w : X | ∃ y ∈ rhoBall ρ z (rad : ℝ≥0∞), F y w}

private lemma self_mem_borelBallSat.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) (rad : ℕ) (F : Setoid X) (z : X) :
    z ∈ borelBallSat ρ rad F z :=
  ⟨z, self_mem_rhoBall (hρ.self z) (rad : ℝ≥0∞), F.refl z⟩

private lemma nonempty_borelBallSat.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) (rad : ℕ) (F : Setoid X) (z : X) :
    (borelBallSat ρ rad F z).Nonempty :=
  ⟨z, self_mem_borelBallSat hρ rad F z⟩

private lemma borelBallSat_subset_rhoBall.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) {rad D : ℕ} {F : Setoid X}
    (hdiam : ∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) (z : X) :
    borelBallSat ρ rad F z ⊆ rhoBall ρ z ((rad + D : ℕ) : ℝ≥0∞) := by
  rintro w ⟨y, hy, hyw⟩
  rw [mem_rhoBall_iff, Nat.cast_add]
  exact (hρ.triangle z y w).trans (add_le_add (mem_rhoBall_iff.mp hy) (hdiam hyw))

private lemma finite_borelBallSat.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    {rad D : ℕ} {F : Setoid X} (hdiam : ∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) (z : X) :
    (borelBallSat ρ rad F z).Finite :=
  (hfin_ball (rad + D) z).subset (borelBallSat_subset_rhoBall hρ hdiam z)

private lemma finiteDistSetoid_of_mem_borelBallSat.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) {rad D : ℕ} {F : Setoid X}
    (hdiam : ∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) {z w : X}
    (hw : w ∈ borelBallSat ρ rad F z) :
    finiteDistSetoid hρ z w := by
  have hle : ρ z w ≤ ((rad + D : ℕ) : ℝ≥0∞) :=
    mem_rhoBall_iff.mp (borelBallSat_subset_rhoBall hρ hdiam z hw)
  exact (finiteDistSetoid_rel hρ).mpr (lt_of_le_of_lt hle (ENNReal.natCast_lt_top (rad + D)))

private noncomputable def borelBallProj.{u} {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (ρ : X → X → ℝ≥0∞) (rad : ℕ) (F : Setoid X)
    (z : X) : X :=
  borelMin (borelBallSat ρ rad F z)

private lemma mem_borelBallSat_iff_gen.{u} {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) {g : ℕ → X → X}
    (hg_gen : ∀ x y : X, finiteDistSetoid hρ x y ↔ ∃ m : ℕ, g m x = y)
    (rad : ℕ) (F : Setoid X) (z a : X) :
    a ∈ borelBallSat ρ rad F z ↔ ∃ i : ℕ, ρ z (g i z) ≤ (rad : ℝ≥0∞) ∧ F (g i z) a := by
  constructor
  · rintro ⟨y, hy, hya⟩
    have hy_le : ρ z y ≤ (rad : ℝ≥0∞) := mem_rhoBall_iff.mp hy
    have hfin : finiteDistSetoid hρ z y :=
      (finiteDistSetoid_rel hρ).mpr (lt_of_le_of_lt hy_le (ENNReal.natCast_lt_top rad))
    obtain ⟨i, rfl⟩ := (hg_gen z y).mp hfin
    exact ⟨i, hy_le, hya⟩
  · rintro ⟨i, hi_le, hia⟩
    exact ⟨g i z, mem_rhoBall_iff.mpr hi_le, hia⟩

private lemma measurableSet_mem_borelBallSat.{u, v} {X : Type u} {α : Type v}
    [MeasurableSpace X] [MeasurableSpace α]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) {g : ℕ → X → X}
    (hg_meas : ∀ m : ℕ, Measurable (g m))
    (hg_gen : ∀ x y : X, finiteDistSetoid hρ x y ↔ ∃ m : ℕ, g m x = y)
    (rad : ℕ) {F : Setoid X} (hF : F.IsBorel)
    {f₁ f₂ : α → X} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    MeasurableSet {p : α | f₂ p ∈ borelBallSat ρ rad F (f₁ p)} := by
  have heq : {p : α | f₂ p ∈ borelBallSat ρ rad F (f₁ p)} =
      ⋃ i : ℕ, {p : α | ρ (f₁ p) (g i (f₁ p)) ≤ (rad : ℝ≥0∞)} ∩
        {p : α | F (g i (f₁ p)) (f₂ p)} := by
    ext p
    simp [mem_borelBallSat_iff_gen hρ hg_gen rad F (f₁ p) (f₂ p)]
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hm1 : MeasurableSet {p : α | ρ (f₁ p) (g i (f₁ p)) ≤ (rad : ℝ≥0∞)} :=
    (hρ.measurableSet_le (rad : ℝ≥0∞)).preimage (hf₁.prodMk ((hg_meas i).comp hf₁))
  have hm2 : MeasurableSet {p : α | F (g i (f₁ p)) (f₂ p)} :=
    hF.measurableSet_setOf.preimage (((hg_meas i).comp hf₁).prodMk hf₂)
  exact hm1.inter hm2

private lemma borelBallProj_eq_iff_gen.{u} {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    {g : ℕ → X → X} (hg_gen : ∀ x y : X, finiteDistSetoid hρ x y ↔ ∃ m : ℕ, g m x = y)
    {rad D : ℕ} {F : Setoid X} (hdiam : ∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞))
    (x y : X) :
    borelBallProj ρ rad F x = borelBallProj ρ rad F y ↔
      ∃ m : ℕ,
        g m x ∈ borelBallSat ρ rad F x ∧
        g m x ∈ borelBallSat ρ rad F y ∧
        (∀ j : ℕ, g j x ∈ borelBallSat ρ rad F x → BorelLE (g m x) (g j x)) ∧
        (∀ j : ℕ, g j y ∈ borelBallSat ρ rad F y → BorelLE (g m x) (g j y)) := by
  constructor
  · intro heq
    have hmem_x : borelBallProj ρ rad F x ∈ borelBallSat ρ rad F x :=
      borelMin_mem (nonempty_borelBallSat hρ rad F x)
        (finite_borelBallSat hρ hfin_ball hdiam x)
    have hmem_y : borelBallProj ρ rad F y ∈ borelBallSat ρ rad F y :=
      borelMin_mem (nonempty_borelBallSat hρ rad F y)
        (finite_borelBallSat hρ hfin_ball hdiam y)
    have hfin_x : finiteDistSetoid hρ x (borelBallProj ρ rad F x) :=
      finiteDistSetoid_of_mem_borelBallSat hρ hdiam hmem_x
    obtain ⟨m, hm⟩ := (hg_gen x (borelBallProj ρ rad F x)).mp hfin_x
    refine ⟨m, hm.symm ▸ hmem_x, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hm, heq]
      exact hmem_y
    · rw [hm]
      exact borelLE_borelMin (nonempty_borelBallSat hρ rad F x)
        (finite_borelBallSat hρ hfin_ball hdiam x) hj
    · rw [hm, heq]
      exact borelLE_borelMin (nonempty_borelBallSat hρ rad F y)
        (finite_borelBallSat hρ hfin_ball hdiam y) hj
  · rintro ⟨m, hmx, hmy, hlex, hley⟩
    have hpx : borelBallProj ρ rad F x = g m x := by
      refine borelMin_eq_of_mem_of_forall_borelLE hmx fun w hw ↦ ?_
      obtain ⟨j, rfl⟩ :=
        (hg_gen x w).mp (finiteDistSetoid_of_mem_borelBallSat hρ hdiam hw)
      exact hlex j hw
    have hpy : borelBallProj ρ rad F y = g m x := by
      refine borelMin_eq_of_mem_of_forall_borelLE hmy fun w hw ↦ ?_
      obtain ⟨j, rfl⟩ :=
        (hg_gen y w).mp (finiteDistSetoid_of_mem_borelBallSat hρ hdiam hw)
      exact hley j hw
    exact hpx.trans hpy.symm

private lemma isBorel_ker_borelBallProj.{u} {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    {rad D : ℕ} {F : Setoid X} (hF : F.IsBorel)
    (hdiam : ∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) :
    (Setoid.ker (borelBallProj ρ rad F)).IsBorel := by
  have hcnt : (finiteDistSetoid hρ).IsCountableBorel :=
    hρ.isCountableBorel_finiteDistSetoid_of_finite_rhoBall hfin_ball
  obtain ⟨g, _, hg_meas, hg_gen⟩ := hcnt.exists_measurable_generators_id
  rw [Setoid.isBorel_iff]
  have heq : {p : X × X | Setoid.ker (borelBallProj ρ rad F) p.1 p.2} =
      ⋃ m : ℕ,
        {p : X × X | g m p.1 ∈ borelBallSat ρ rad F p.1} ∩
        ({p : X × X | g m p.1 ∈ borelBallSat ρ rad F p.2} ∩
          ((⋂ j : ℕ, {p : X × X | g j p.1 ∈ borelBallSat ρ rad F p.1}ᶜ ∪
              {p : X × X | BorelLE (g m p.1) (g j p.1)}) ∩
            (⋂ j : ℕ, {p : X × X | g j p.2 ∈ borelBallSat ρ rad F p.2}ᶜ ∪
              {p : X × X | BorelLE (g m p.1) (g j p.2)}))) := by
    ext ⟨x, y⟩
    change borelBallProj ρ rad F x = borelBallProj ρ rad F y ↔ _
    rw [borelBallProj_eq_iff_gen hρ hfin_ball hg_gen hdiam x y]
    simp [imp_iff_not_or]
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hm1 : MeasurableSet {p : X × X | g m p.1 ∈ borelBallSat ρ rad F p.1} :=
    measurableSet_mem_borelBallSat hρ hg_meas hg_gen rad hF measurable_fst
      ((hg_meas m).comp measurable_fst)
  have hm2 : MeasurableSet {p : X × X | g m p.1 ∈ borelBallSat ρ rad F p.2} :=
    measurableSet_mem_borelBallSat hρ hg_meas hg_gen rad hF measurable_snd
      ((hg_meas m).comp measurable_fst)
  have hm3 : MeasurableSet (⋂ j : ℕ, {p : X × X | g j p.1 ∈ borelBallSat ρ rad F p.1}ᶜ ∪
      {p : X × X | BorelLE (g m p.1) (g j p.1)}) :=
    MeasurableSet.iInter fun j ↦
      (measurableSet_mem_borelBallSat hρ hg_meas hg_gen rad hF measurable_fst
        ((hg_meas j).comp measurable_fst)).compl.union
        (((hg_meas m).comp measurable_fst).measurableSet_borelLE
          ((hg_meas j).comp measurable_fst))
  have hm4 : MeasurableSet (⋂ j : ℕ, {p : X × X | g j p.2 ∈ borelBallSat ρ rad F p.2}ᶜ ∪
      {p : X × X | BorelLE (g m p.1) (g j p.2)}) :=
    MeasurableSet.iInter fun j ↦
      (measurableSet_mem_borelBallSat hρ hg_meas hg_gen rad hF measurable_snd
        ((hg_meas j).comp measurable_snd)).compl.union
        (((hg_meas m).comp measurable_fst).measurableSet_borelLE
          ((hg_meas j).comp measurable_snd))
  exact hm1.inter (hm2.inter (hm3.inter hm4))

/-- **Boundary asymptotic dimension reduction**: if a Borel extended metric `ρ` on a standard Borel
space `X` has finite natural-radius balls and sequences `r R : ℕ → ℕ`, `F : ℕ → Setoid X`, and
`D : ℕ → ℕ` satisfy `t + 2 * r t ≤ R t`, `(F t).IsBorel`, `F t x y → ρ x y ≤ D t`, and
`MeetsAtMostClasses (F t) (rhoBall ρ x (R t)) (n + 2)` for every `t : ℕ` and `x : X`, then for
every `k : ℕ`, the persistent boundary intersection
`Zk = ⋂_{t ≥ k} {x : X | ∃ y ∈ rhoBall ρ x (2 * r t), ¬ F t x y}` has Borel asymptotic dimension
at most `n` (`HasBorelAsymptoticDimLe (fun u v : Zk ↦ ρ u.1 v.1) n`). -/
theorem IsBorelExtendedMetric.hasBorelAsymptoticDimLe_inter_rhoBoundary.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    {n : ℕ}
    (r R : ℕ → ℕ) (F : ℕ → Setoid X) (D : ℕ → ℕ)
    (hR_bound : ∀ t : ℕ, t + 2 * r t ≤ R t)
    (hF_borel : ∀ t : ℕ, (F t).IsBorel)
    (hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞))
    (hF_ply : ∀ (t : ℕ) (x : X),
      MeetsAtMostClasses (F t) (rhoBall ρ x ((R t : ℕ) : ℝ≥0∞)) (n + 1 + 1))
    (k : ℕ) :
    let Zk : Set X :=
      ⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : X | ∃ y ∈ rhoBall ρ x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}
    HasBorelAsymptoticDimLe (fun u v : Zk ↦ ρ u.val v.val) n := by
  intro Zk
  by_cases hne : Nonempty Zk
  · have : Nonempty X := ⟨hne.some.val⟩
    refine hasBorelAsymptoticDimLe_iff_nat.mpr fun L ↦ ?_
    let t : ℕ := max k L
    let π_t : X → X := borelBallProj ρ (2 * r t) (F t)
    let E'_L : Setoid Zk := (Setoid.ker π_t).comap (Subtype.val : Zk → X)
    have hE'_borel : E'_L.IsBorel :=
      (isBorel_ker_borelBallProj hρ hfin_ball (hF_borel t) (hF_diam t)).subtype Zk
    refine ⟨E'_L, hE'_borel, D t + 4 * r t, ?_, fun x₀ ↦ ?_⟩
    · intro u v (huv : π_t u.val = π_t v.val)
      have hmu : π_t u.val ∈ borelBallSat ρ (2 * r t) (F t) u.val :=
        borelMin_mem (nonempty_borelBallSat hρ (2 * r t) (F t) u.val)
          (finite_borelBallSat hρ hfin_ball (hF_diam t) u.val)
      have hmv : π_t u.val ∈ borelBallSat ρ (2 * r t) (F t) v.val := by
        rw [huv]
        exact borelMin_mem (nonempty_borelBallSat hρ (2 * r t) (F t) v.val)
          (finite_borelBallSat hρ hfin_ball (hF_diam t) v.val)
      obtain ⟨y₁, hy₁_ball, hy₁_rel⟩ := hmu
      obtain ⟨y₂, hy₂_ball, hy₂_rel⟩ := hmv
      have hy₁₂ : ρ y₁ y₂ ≤ (D t : ℝ≥0∞) :=
        hF_diam t ((F t).trans hy₁_rel ((F t).symm hy₂_rel))
      have hy₂v : ρ y₂ v.val ≤ ((2 * r t : ℕ) : ℝ≥0∞) := by
        rw [hρ.comm y₂ v.val]
        exact mem_rhoBall_iff.mp hy₂_ball
      have hsum : ((2 * r t : ℕ) : ℝ≥0∞) + ((D t : ℝ≥0∞) + ((2 * r t : ℕ) : ℝ≥0∞)) =
          ((D t + 4 * r t : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_add, ← Nat.cast_add]
        congr 1
        omega
      calc ρ u.val v.val ≤ ρ u.val y₁ + ρ y₁ v.val := hρ.triangle u.val y₁ v.val
        _ ≤ ρ u.val y₁ + (ρ y₁ y₂ + ρ y₂ v.val) := add_le_add_right (hρ.triangle y₁ y₂ v.val) _
        _ ≤ ((2 * r t : ℕ) : ℝ≥0∞) + ((D t : ℝ≥0∞) + ((2 * r t : ℕ) : ℝ≥0∞)) :=
          add_le_add (mem_rhoBall_iff.mp hy₁_ball) (add_le_add hy₁₂ hy₂v)
        _ = ((D t + 4 * r t : ℕ) : ℝ≥0∞) := hsum
    · let B_R : Set X := rhoBall ρ x₀.val ((R t : ℕ) : ℝ≥0∞)
      let K : Set (Set X) := classesMeeting (F t) B_R
      obtain ⟨hK_fin, hK_card⟩ := meetsAtMostClasses_iff_finite_and_ncard_le.mp (hF_ply t x₀.val)
      have hC_ne : ∀ C ∈ K, C.Nonempty := by
        rintro _ ⟨y, _, rfl⟩
        exact ⟨y, (F t).refl y⟩
      have hC_fin : ∀ C ∈ K, C.Finite := by
        rintro _ ⟨y, _, rfl⟩
        exact (hfin_ball (D t) y).subset fun w hyw ↦ mem_rhoBall_iff.mpr (hF_diam t hyw)
      let μ : Set X → X := borelMin
      have hμ_mem : ∀ C ∈ K, μ C ∈ C :=
        fun C hC ↦ borelMin_mem (hC_ne C hC) (hC_fin C hC)
      have hμ_le : ∀ C ∈ K, ∀ w ∈ C, BorelLE (μ C) w :=
        fun C hC _ hw ↦ borelLE_borelMin (hC_ne C hC) (hC_fin C hC) hw
      have hμ_inj : Set.InjOn μ K := by
        rintro _ ⟨y₁, _, rfl⟩ _ ⟨y₂, _, rfl⟩ heq
        have hm₁ : F t y₁ (μ {w : X | F t y₁ w}) :=
          hμ_mem {w : X | F t y₁ w} (mem_classesMeeting_iff.mpr ⟨y₁, ‹_›, rfl⟩)
        have hm₂ : F t y₂ (μ {w : X | F t y₂ w}) :=
          hμ_mem {w : X | F t y₂ w} (mem_classesMeeting_iff.mpr ⟨y₂, ‹_›, rfl⟩)
        rw [heq] at hm₁
        exact (equivClass_eq_iff (F t).iseqv).mpr ((F t).trans hm₁ ((F t).symm hm₂))
      let M : Set X := μ '' K
      have hx₀_BR : x₀.val ∈ B_R := self_mem_rhoBall (hρ.self x₀.val) ((R t : ℕ) : ℝ≥0∞)
      have hM_ne : M.Nonempty :=
        ⟨μ {w : X | F t x₀.val w}, ⟨{w : X | F t x₀.val w},
          mem_classesMeeting_iff.mpr ⟨x₀.val, hx₀_BR, rfl⟩, rfl⟩⟩
      have hM_fin : M.Finite := hK_fin.image μ
      have hM_card : M.ncard ≤ n + 1 + 1 := (Set.ncard_image_le hK_fin).trans hK_card
      obtain ⟨m_max, hm_max_mem, hm_max_ge⟩ := exists_mem_forall_borelLE_ge hM_ne hM_fin
      let M' : Set X := M \ {m_max}
      have hM'_fin : M'.Finite := hM_fin.sdiff
      have hM'_card : M'.ncard ≤ n + 1 := by
        have hins : insert m_max M' = M :=
          Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hm_max_mem)
        have hnotMem : m_max ∉ M' := fun h ↦ h.2 rfl
        have hcard_ins : (insert m_max M').ncard = M'.ncard + 1 :=
          Set.ncard_insert_of_notMem hnotMem hM'_fin
        rw [hins] at hcard_ins
        omega
      have hπ_mem_M' : ∀ z ∈ rhoBall (fun a b : Zk ↦ ρ a.val b.val) x₀
          (L : ℝ≥0∞), π_t z.val ∈ M' := by
        intro z hz
        have hz_le : ρ x₀.val z.val ≤ (L : ℝ≥0∞) := mem_rhoBall_iff.mp hz
        have hLt_R : L + 2 * r t ≤ R t := by
          have hLt : L ≤ t := le_max_right k L
          have hRb := hR_bound t
          omega
        have hsub_ball : rhoBall ρ z.val ((2 * r t : ℕ) : ℝ≥0∞) ⊆ B_R := by
          intro y hy
          rw [mem_rhoBall_iff]
          calc ρ x₀.val y ≤ ρ x₀.val z.val + ρ z.val y := hρ.triangle x₀.val z.val y
            _ ≤ (L : ℝ≥0∞) + ((2 * r t : ℕ) : ℝ≥0∞) := add_le_add hz_le (mem_rhoBall_iff.mp hy)
            _ = ((L + 2 * r t : ℕ) : ℝ≥0∞) := (Nat.cast_add L (2 * r t)).symm
            _ ≤ ((R t : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hLt_R
        have hπ_le_class : ∀ y ∈ rhoBall ρ z.val ((2 * r t : ℕ) : ℝ≥0∞),
            BorelLE (π_t z.val) (μ {w : X | F t y w}) := by
          intro y hy
          have hCK : {w : X | F t y w} ∈ K :=
            mem_classesMeeting_iff.mpr ⟨y, hsub_ball hy, rfl⟩
          have hμ_in_sat : μ {w : X | F t y w} ∈ borelBallSat ρ (2 * r t) (F t) z.val :=
            ⟨y, hy, hμ_mem {w : X | F t y w} hCK⟩
          exact borelLE_borelMin (nonempty_borelBallSat hρ (2 * r t) (F t) z.val)
            (finite_borelBallSat hρ hfin_ball (hF_diam t) z.val) hμ_in_sat
        have hπ_in_M : π_t z.val ∈ M := by
          have hπ_sat : π_t z.val ∈ borelBallSat ρ (2 * r t) (F t) z.val :=
            borelMin_mem (nonempty_borelBallSat hρ (2 * r t) (F t) z.val)
              (finite_borelBallSat hρ hfin_ball (hF_diam t) z.val)
          obtain ⟨y₀, hy₀_ball, hy₀_rel⟩ := hπ_sat
          have hC₀K : {w : X | F t y₀ w} ∈ K :=
            mem_classesMeeting_iff.mpr ⟨y₀, hsub_ball hy₀_ball, rfl⟩
          have h_eq_μ : π_t z.val = μ {w : X | F t y₀ w} :=
            borelLE_antisymm (hπ_le_class y₀ hy₀_ball) (hμ_le {w : X | F t y₀ w} hC₀K _ hy₀_rel)
          exact ⟨{w : X | F t y₀ w}, hC₀K, h_eq_μ.symm⟩
        have hπ_ne_max : π_t z.val ≠ m_max := by
          intro heq_max
          have hkt : k ≤ t := le_max_left k L
          have hz_bdry : ∃ y ∈ rhoBall ρ z.val ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t z.val y := by
            have hz_mem := z.property
            simp only [Zk, mem_iInter, mem_ofPred_eq] at hz_mem
            exact hz_mem t hkt
          obtain ⟨y_diff, hy_diff_ball, hnotF⟩ := hz_bdry
          have hz_self_ball : z.val ∈ rhoBall ρ z.val ((2 * r t : ℕ) : ℝ≥0∞) :=
            self_mem_rhoBall (hρ.self z.val) ((2 * r t : ℕ) : ℝ≥0∞)
          have hC₁K : {w : X | F t z.val w} ∈ K :=
            mem_classesMeeting_iff.mpr ⟨z.val, hsub_ball hz_self_ball, rfl⟩
          have hC₂K : {w : X | F t y_diff w} ∈ K :=
            mem_classesMeeting_iff.mpr ⟨y_diff, hsub_ball hy_diff_ball, rfl⟩
          have hμ₁_eq : μ {w : X | F t z.val w} = m_max :=
            borelLE_antisymm
              (hm_max_ge _ ⟨{w : X | F t z.val w}, hC₁K, rfl⟩)
              (heq_max ▸ hπ_le_class z.val hz_self_ball)
          have hμ₂_eq : μ {w : X | F t y_diff w} = m_max :=
            borelLE_antisymm
              (hm_max_ge _ ⟨{w : X | F t y_diff w}, hC₂K, rfl⟩)
              (heq_max ▸ hπ_le_class y_diff hy_diff_ball)
          have hC_eq : {w : X | F t z.val w} = {w : X | F t y_diff w} :=
            hμ_inj hC₁K hC₂K (hμ₁_eq.trans hμ₂_eq.symm)
          exact hnotF ((equivClass_eq_iff (F t).iseqv).mp hC_eq)
        exact ⟨hπ_in_M, hπ_ne_max⟩
      let φ : X → Set Zk := fun m ↦ {w : Zk | m = π_t w.val}
      have hφM'_fin : (φ '' M').Finite := hM'_fin.image φ
      have hsub_cls :
          classesMeeting E'_L (rhoBall (fun a b : Zk ↦ ρ a.val b.val) x₀ (L : ℝ≥0∞)) ⊆ φ '' M' := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨π_t z.val, hπ_mem_M' z hz, rfl⟩
      refine meetsAtMostClasses_iff_finite_and_ncard_le.mpr ⟨hφM'_fin.subset hsub_cls, ?_⟩
      exact (Set.ncard_le_ncard hsub_cls hφM'_fin).trans
        ((Set.ncard_image_le hM'_fin).trans hM'_card)
  · have hEmpty : IsEmpty Zk := not_nonempty_iff.mp hne
    refine hasBorelAsymptoticDimLe_iff_nat.mpr fun _ ↦ ⟨⊥, ?_, 0, fun u _ _ ↦ hEmpty.elim u,
      fun u ↦ hEmpty.elim u⟩
    rw [Setoid.isBorel_iff]
    have hemp : {p : Zk × Zk | (⊥ : Setoid Zk) p.1 p.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ hEmpty.elim p.1
    exact hemp ▸ MeasurableSet.empty

end BoundaryDimensionReduction

section WitnessesOnInt

private lemma isBorelExtendedMetric_pathEDist_intStepGraph :
    IsBorelExtendedMetric intStepGraph.pathEDist :=
  (SimpleGraph.isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree
    isBorelGraph_intStepGraph hasBoundedDegree_intStepGraph).isBorelExtendedMetric

private lemma finite_rhoBall_pathEDist_intStepGraph (k : ℕ) (x : ℤ) :
    (rhoBall intStepGraph.pathEDist x (k : ℝ≥0∞)).Finite := by
  refine (hasBoundedDegree_intStepGraph.finite_edist_le_nat k x).subset fun y hy ↦ ?_
  rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply] at hy
  exact ENat.toENNReal_le.mp hy

private lemma natAbs_sub_le_walk_length_intStepGraph {u w : ℤ}
    (p : intStepGraph.Walk u w) : (u - w).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hadj' : (a - b).natAbs = 1 := intStepGraph_adj.mp hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma edist_intStepGraph_eq_natAbs (x y : ℤ) :
    intStepGraph.edist x y = ((x - y).natAbs : ℕ∞) := by
  apply le_antisymm
  · suffices ∀ (d : ℕ) (z : ℤ), (z - y).natAbs = d → intStepGraph.edist z y ≤ d from
      this (x - y).natAbs x rfl
    intro d
    induction d with
    | zero =>
      intro z hz
      have hzy : z = y := by omega
      subst hzy
      simp
    | succ d ih =>
      intro z hz
      let z' : ℤ := if z ≤ y then z + 1 else z - 1
      have hadj : intStepGraph.Adj z z' := by
        dsimp only [z']
        split_ifs
        · rw [intStepGraph_adj]
          omega
        · rw [intStepGraph_adj]
          omega
      have hz' : (z' - y).natAbs = d := by
        dsimp only [z']
        split_ifs
        · omega
        · omega
      calc intStepGraph.edist z y ≤ intStepGraph.edist z z' + intStepGraph.edist z' y :=
            intStepGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) :=
            add_le_add (intStepGraph.edist_eq_one_iff_adj.mpr hadj).le (ih z' hz')
        _ = ((d + 1 : ℕ) : ℕ∞) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm]
  · cases hed : intStepGraph.edist x y with
    | top => exact le_top
    | coe n =>
      obtain ⟨p, rfl⟩ := intStepGraph.exists_walk_of_edist_eq_coe hed
      exact ENat.natCast_le_natCast.mpr (natAbs_sub_le_walk_length_intStepGraph p)

/-- Concrete positive witness on `ℤ`: restricting `intStepGraph.pathEDist` to `{0, 1} : Set ℤ`
yields a Borel extended metric with finite natural-radius balls. -/
theorem isBorelExtendedMetric_subtype_pair_intStepGraph :
    IsBorelExtendedMetric
      (fun u v : ({0, 1} : Set ℤ) ↦ intStepGraph.pathEDist u.val v.val) ∧
    ∀ (k : ℕ) (u : ({0, 1} : Set ℤ)),
      (rhoBall (fun a b : ({0, 1} : Set ℤ) ↦ intStepGraph.pathEDist a.val b.val)
        u (k : ℝ≥0∞)).Finite :=
  ⟨isBorelExtendedMetric_pathEDist_intStepGraph.subtype ({0, 1} : Set ℤ),
    IsBorelExtendedMetric.finite_rhoBall_subtype finite_rhoBall_pathEDist_intStepGraph
      ({0, 1} : Set ℤ)⟩

/-- Scale-`t` Euclidean-block equivalence relation on `ℤ` identifying integers with the same
quotient upon Euclidean division by `2 * (t : ℤ) + 5`. -/
def intBoundaryScaleSetoid (t : ℕ) : Setoid ℤ :=
  Setoid.comap (fun z : ℤ ↦ z / (2 * (t : ℤ) + 5)) ⊥

/-- Unfolding identity for `Descriptive.intBoundaryScaleSetoid`. -/
lemma intBoundaryScaleSetoid_def (t : ℕ) :
    intBoundaryScaleSetoid t = Setoid.comap (fun z : ℤ ↦ z / (2 * (t : ℤ) + 5)) ⊥ := rfl

/-- Relational characterization for `Descriptive.intBoundaryScaleSetoid`. -/
@[simp]
lemma intBoundaryScaleSetoid_rel {t : ℕ} {x y : ℤ} :
    intBoundaryScaleSetoid t x y ↔ x / (2 * (t : ℤ) + 5) = y / (2 * (t : ℤ) + 5) := Iff.rfl

/-- Concrete positive and sharpness witness on `ℤ`: although `intStepGraph` does not have Borel
asymptotic dimension `0` (`¬ intStepGraph.HasBorelAsymptoticDimLe 0`), for every `k : ℕ` the
persistent `2`-boundary intersection `Zk` of `intBoundaryScaleSetoid` contains both `0` and `-1`
and `IsBorelExtendedMetric.hasBorelAsymptoticDimLe_inter_rhoBoundary` reduces its Borel asymptotic
dimension from `1` to `0`. -/
theorem hasBorelAsymptoticDimLe_zero_intStepBoundary (k : ℕ) :
    let Zk : Set ℤ :=
      ⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : ℤ | ∃ y ∈ rhoBall intStepGraph.pathEDist x ((2 * 1 : ℕ) : ℝ≥0∞),
          ¬ intBoundaryScaleSetoid t x y}
    (0 : ℤ) ∈ Zk ∧ (-1 : ℤ) ∈ Zk ∧
      HasBorelAsymptoticDimLe (fun u v : Zk ↦ intStepGraph.pathEDist u.val v.val) 0 ∧
      ¬ intStepGraph.HasBorelAsymptoticDimLe 0 := by
  intro Zk
  have h0_not_m1 : ∀ t : ℕ, ¬ intBoundaryScaleSetoid t 0 (-1) := by
    intro t
    rw [intBoundaryScaleSetoid_rel]
    have hL : (0 : ℤ) < 2 * (t : ℤ) + 5 := by omega
    have hdiv0 : (0 : ℤ) / (2 * (t : ℤ) + 5) = 0 := Int.zero_ediv _
    have hdiv1 : (-1 : ℤ) / (2 * (t : ℤ) + 5) = -1 := by
      have heq : (-1 : ℤ) = (2 * (t : ℤ) + 4) + (-1) * (2 * (t : ℤ) + 5) := by ring
      rw [heq, Int.add_mul_ediv_right _ _ hL.ne']
      have hsmall : (2 * (t : ℤ) + 4) / (2 * (t : ℤ) + 5) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega
  have h0_mem : (0 : ℤ) ∈ Zk := by
    simp only [Zk, mem_iInter, mem_ofPred_eq]
    refine fun t _ ↦ ⟨-1, ?_, h0_not_m1 t⟩
    rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply, edist_intStepGraph_eq_natAbs]
    norm_num
  have hm1_mem : (-1 : ℤ) ∈ Zk := by
    simp only [Zk, mem_iInter, mem_ofPred_eq]
    refine fun t _ ↦ ⟨0, ?_, fun h ↦ h0_not_m1 t ((intBoundaryScaleSetoid t).symm h)⟩
    rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply, edist_intStepGraph_eq_natAbs]
    norm_num
  refine ⟨h0_mem, hm1_mem, ?_, not_hasBorelAsymptoticDimLe_zero_intStepGraph⟩
  refine isBorelExtendedMetric_pathEDist_intStepGraph.hasBorelAsymptoticDimLe_inter_rhoBoundary
    finite_rhoBall_pathEDist_intStepGraph (fun _ ↦ 1) (fun t ↦ t + 2) intBoundaryScaleSetoid
    (fun t ↦ 2 * t + 4) (fun t ↦ le_rfl) (fun _ ↦ MeasurableSet.of_discrete)
    (fun t x y hxy ↦ ?_) (fun t x ↦ ?_) k
  · rw [SimpleGraph.pathEDist_apply, edist_intStepGraph_eq_natAbs, ENat.toENNReal_coe, Nat.cast_le]
    let L : ℤ := 2 * (t : ℤ) + 5
    have hL : 0 < L := by omega
    have hdiv : x / L = y / L := intBoundaryScaleSetoid_rel.mp hxy
    have hx := Int.ediv_mul_add_emod x L
    rw [hdiv] at hx
    have hy := Int.ediv_mul_add_emod y L
    have hx0 := Int.emod_nonneg x hL.ne'
    have hx1 := Int.emod_lt_of_pos x hL
    have hy0 := Int.emod_nonneg y hL.ne'
    have hy1 := Int.emod_lt_of_pos y hL
    have hLdef : L = 2 * (t : ℤ) + 5 := rfl
    omega
  · rw [meetsAtMostClasses_iff_finite_and_ncard_le]
    let L : ℤ := 2 * (t : ℤ) + 5
    let q₀ : ℤ := (x - ((t + 2 : ℕ) : ℤ)) / L
    let P : Set (Set ℤ) :=
      {{z : ℤ | intBoundaryScaleSetoid t (q₀ * L) z},
       {z : ℤ | intBoundaryScaleSetoid t ((q₀ + 1) * L) z}}
    have hP_fin : P.Finite := (finite_singleton _).insert _
    have hsub :
        classesMeeting (intBoundaryScaleSetoid t)
          (rhoBall intStepGraph.pathEDist x ((t + 2 : ℕ) : ℝ≥0∞)) ⊆ P := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply, edist_intStepGraph_eq_natAbs,
        ENat.toENNReal_coe, Nat.cast_le] at hy
      have hL : 0 < L := by omega
      have hq₀ : q₀ * L + (x - ((t + 2 : ℕ) : ℤ)) % L = x - ((t + 2 : ℕ) : ℤ) :=
        Int.ediv_mul_add_emod (x - ((t + 2 : ℕ) : ℤ)) L
      have hr₀0 := Int.emod_nonneg (x - ((t + 2 : ℕ) : ℤ)) hL.ne'
      have hr₀1 := Int.emod_lt_of_pos (x - ((t + 2 : ℕ) : ℤ)) hL
      have hqy := Int.ediv_mul_add_emod y L
      have hry0 := Int.emod_nonneg y hL.ne'
      have hry1 := Int.emod_lt_of_pos y hL
      have hy_lo : x - ((t + 2 : ℕ) : ℤ) ≤ y := by omega
      have hy_hi : y ≤ x + ((t + 2 : ℕ) : ℤ) := by omega
      have hge_q : q₀ ≤ y / L := by
        by_contra! hlt
        have h1 : y / L + 1 ≤ q₀ := by omega
        have h2 : (y / L + 1) * L ≤ q₀ * L := mul_le_mul_of_nonneg_right h1 hL.le
        linarith
      have hlt_q : y / L < q₀ + 2 := by
        by_contra! hge
        have h2 : (q₀ + 2) * L ≤ y / L * L := mul_le_mul_of_nonneg_right hge hL.le
        have hLdef : L = 2 * (t : ℤ) + 5 := rfl
        have hcast : ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 := Nat.cast_add t 2
        linarith
      have hdiv : y / L = q₀ ∨ y / L = q₀ + 1 := by omega
      rcases hdiv with hq | hq
      · refine mem_insert_iff.mpr
          (Or.inl ((equivClass_eq_iff (intBoundaryScaleSetoid t).iseqv).mpr ?_))
        rw [intBoundaryScaleSetoid_rel, hq, Int.mul_ediv_cancel q₀ hL.ne']
      · refine mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          ((equivClass_eq_iff (intBoundaryScaleSetoid t).iseqv).mpr ?_)))
        rw [intBoundaryScaleSetoid_rel, hq, Int.mul_ediv_cancel (q₀ + 1) hL.ne']
    exact ⟨hP_fin.subset hsub,
      (Set.ncard_le_ncard hsub hP_fin).trans ((Set.ncard_insert_le _ _).trans (by simp))⟩

end WitnessesOnInt

end Descriptive
