module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Unmarked and Marked Spatial Shifts on Giry Measures

This module develops spatial translations `MeasureTheory.Measure.shift` and
`MeasureTheory.Measure.markedShift` on `Measure G` and `Measure (G × E)` for measurable additive
groups `G` and mark spaces `E`, establishing their algebraic, pushforward, product, and
Lebesgue-integration identities together with Giry measurability and cover-truncated joint
measurability.

## Main declarations

- `MeasureTheory.Measure.measurable_indicator_cover_map`: cover-truncated Giry measurability of
  pushforward kernels `a ↦ ((φ a).restrict W).map (ψ a)`.
- `MeasureTheory.Measure.shift`, `MeasureTheory.Measure.shift_def`,
  `MeasureTheory.Measure.shift_apply`, `MeasureTheory.Measure.shift_apply_image`,
  `MeasureTheory.Measure.lintegral_shift`, `MeasureTheory.Measure.measurable_shift`,
  `MeasureTheory.Measure.measurable_shift_finiteMeasure`,
  `MeasureTheory.Measure.measurable_indicator_forall_lt_top_shift`: unmarked spatial translation
  on `Measure G` moving an atom at `x` to `0`, and its Giry measurability properties.
- `MeasureTheory.Measure.markedShift`, `MeasureTheory.Measure.markedShift_def`,
  `MeasureTheory.Measure.markedShift_apply`, `MeasureTheory.Measure.lintegral_markedShift`,
  `MeasureTheory.Measure.markedShift_prod`, `MeasureTheory.Measure.measurable_markedShift`,
  `MeasureTheory.Measure.measurable_indicator_forall_lt_top_markedShift`: marked spatial
  translation on `Measure (G × E)` acting on the spatial coordinate while preserving marks.
- `MeasureTheory.Measure.instSigmaFiniteCoeNNRealSMul`: sigma-finiteness of `ℝ≥0`-scaled measures.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

private lemma tsum_setLIntegral_inter_eq {X : Type*} [MeasurableSpace X]
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    {W : Set X} (hW : MeasurableSet W) (μ : Measure X) (g : X → ℝ≥0∞) :
    (∑' n, ∫⁻ x in disjointed F n ∩ W, g x ∂μ) = ∫⁻ x in W, g x ∂μ := by
  have hinter : ⋃ n, disjointed F n ∩ W = W := by
    rw [← iUnion_inter, (iUnion_disjointed (f := F)).trans hcover, univ_inter]
  rw [← lintegral_iUnion (fun n ↦ (MeasurableSet.disjointed hF n).inter hW)
    (fun _ _ hmn ↦ ((disjoint_disjointed F hmn).inter_left _).inter_right _), hinter]

/-- Cover-truncated Giry measurability of parametrized restricted pushforward kernels
`a ↦ ((φ a).restrict W).map (ψ a)` when `ψ` agrees with a jointly measurable map `ψ_trunc` on the
event where `φ a` is finite along a countable measurable cover `F`. -/
theorem measurable_indicator_cover_map {α X Y : Type*}
    [MeasurableSpace α] [MeasurableSpace X] [MeasurableSpace Y]
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    {W : Set X} (hW : MeasurableSet W) {φ : α → Measure X} (hφ : Measurable φ)
    {ψ ψ_trunc : α → X → Y} (hψ_meas : Measurable (Function.uncurry ψ_trunc))
    (hψ_eq : ∀ a x, (∀ n, φ a (F n) < ∞) → ψ_trunc a x = ψ a x) :
    Measurable fun a : α ↦
      {a : α | ∀ n, φ a (F n) < ∞}.indicator (fun a ↦ ((φ a).restrict W).map (ψ a)) a := by
  let S : Set α := {a | ∀ n, φ a (F n) < ∞}
  have hSm : MeasurableSet S := by
    have heq : S = ⋂ n, {a : α | φ a (F n) < ∞} := by ext; simp [S]
    exact heq ▸ MeasurableSet.iInter fun n ↦
      measurableSet_lt ((measurable_coe (hF n)).comp hφ) measurable_const
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  let gA : α × X × Measure X → ℝ≥0∞ :=
    (A.indicator 1) ∘ fun q : α × X × Measure X ↦ ψ_trunc q.1 q.2.1
  have hgA : Measurable gA := (measurable_one.indicator hA).comp
    (hψ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  let fn (n : ℕ) (a : α) : ℝ≥0∞ :=
    {q : α × Measure X | q.2 (disjointed F n ∩ W) < ∞}.indicator
      (fun q ↦ ∫⁻ x in disjointed F n ∩ W, gA (q.1, x, q.2) ∂q.2) (a, φ a)
  have hfn (n : ℕ) : Measurable (fn n) :=
    (measurable_indicator_lt_top_setLIntegral_param
      ((MeasurableSet.disjointed hF n).inter hW) hgA).comp (measurable_id.prodMk hφ)
  have heq : (fun a : α ↦ (S.indicator (fun a ↦ ((φ a).restrict W).map (ψ a)) a) A) =
      S.indicator (fun a ↦ ∑' n, fn n a) := by
    ext a; by_cases ha : a ∈ S
    · have ha' : ∀ n, φ a (F n) < ∞ := ha
      have hmap_m : Measurable (ψ a) := (funext fun x ↦ (hψ_eq a x ha').symm) ▸
        hψ_meas.comp (measurable_const.prodMk measurable_id)
      rw [show (S.indicator (fun a ↦ ((φ a).restrict W).map (ψ a)) a) A =
          (((φ a).restrict W).map (ψ a)) A by rw [indicator_of_mem ha],
        indicator_of_mem ha, map_apply hmap_m hA, ← lintegral_indicator_one (hmap_m hA)]
      have hterm (n : ℕ) : fn n a = ∫⁻ x in disjointed F n ∩ W, A.indicator 1 (ψ a x) ∂φ a := by
        dsimp only [fn, gA, Function.comp_apply]
        rw [indicator_of_mem
          ((measure_mono (inter_subset_left.trans (disjointed_subset F n))).trans_lt (ha' n))]
        exact lintegral_congr fun x ↦ by rw [hψ_eq a x ha']
      simp_rw [hterm]; rw [tsum_setLIntegral_inter_eq hF hcover hW]
      exact lintegral_congr fun x ↦ by
        by_cases hx : ψ a x ∈ A
        · have hx' : x ∈ ψ a ⁻¹' A := hx; rw [indicator_of_mem hx', indicator_of_mem hx]; rfl
        · have hx' : x ∉ ψ a ⁻¹' A := hx; rw [indicator_of_notMem hx', indicator_of_notMem hx]
    · rw [show (S.indicator (fun a ↦ ((φ a).restrict W).map (ψ a)) a) A = 0 by
        rw [indicator_of_notMem ha]; rfl, indicator_of_notMem ha]
  rw [heq]; exact (Measurable.tsum hfn).indicator hSm

section UnmarkedShift

variable {G : Type*} [MeasurableSpace G]

section Sub

variable [Sub G]

/-- Spatial translation `μ.shift x` of a measure `μ` on `G` by `x : G`, defined as the pushforward
`μ.map (fun y ↦ y - x)` so that a point mass at `x` moves to `0`. -/
def shift (x : G) (μ : Measure G) : Measure G := μ.map (fun y ↦ y - x)

/-- Defining equation for `MeasureTheory.Measure.shift`. -/
theorem shift_def (x : G) (μ : Measure G) : μ.shift x = μ.map (fun y ↦ y - x) := (rfl)

/-- Translating the zero measure yields the zero measure. -/
@[simp, grind =]
theorem shift_zero_measure (x : G) : (0 : Measure G).shift x = 0 := by simp [shift_def]

end Sub

section SubNegMonoid

variable [SubNegMonoid G]

/-- Right-translation-invariant measures are fixed points of `Measure.shift`. -/
@[simp]
theorem shift_eq_self_of_isAddRightInvariant (x : G) (μ : Measure G) [μ.IsAddRightInvariant] :
    μ.shift x = μ := map_sub_right_eq_self μ x

end SubNegMonoid

section SubNegZeroMonoid

variable [SubNegZeroMonoid G]

/-- Translating a measure by `0` leaves it unchanged. -/
@[simp, grind =]
theorem shift_zero (μ : Measure G) : μ.shift 0 = μ := by
  have hid : (fun y : G ↦ y - (0 : G)) = id := funext sub_zero
  rw [shift_def, hid, Measure.map_id]

end SubNegZeroMonoid

section AddGroup

variable [AddGroup G] [MeasurableAdd G]

/-- Translating a Dirac mass at `y` by `x` moves it to `y - x`. -/
@[simp, grind =]
theorem shift_dirac (x y : G) : (Measure.dirac y).shift x = Measure.dirac (y - x) :=
  Measure.map_dirac' (measurable_sub_const' x) y

/-- Spatial translation is additive in the measure argument. -/
@[simp]
theorem shift_add_measure (x : G) (μ ν : Measure G) :
    (μ + ν).shift x = μ.shift x + ν.shift x := Measure.map_add μ ν (measurable_sub_const' x)

/-- Spatial translation commutes with `ℝ≥0∞`-scalar multiplication. -/
@[simp]
theorem shift_smul (x : G) (c : ℝ≥0∞) (μ : Measure G) : (c • μ).shift x = c • μ.shift x :=
  Measure.map_smul c (measurable_sub_const' x).aemeasurable

/-- Spatial translation commutes with `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem shift_smul_nnreal (x : G) (c : ℝ≥0) (μ : Measure G) : (c • μ).shift x = c • μ.shift x :=
  shift_smul x (c : ℝ≥0∞) μ

/-- Shifting by `x` and then by `-x` recovers the original measure. -/
@[simp]
theorem shift_shift_neg (x : G) (μ : Measure G) : (μ.shift x).shift (-x) = μ := by
  rw [shift_def, shift_def, Measure.map_map (measurable_sub_const' _) (measurable_sub_const' _)]
  have hcomp : ((fun y : G ↦ y - -x) ∘ fun y : G ↦ y - x) = id := by ext y; simp [sub_eq_add_neg]
  rw [hcomp, Measure.map_id]

/-- Shifting by `-x` and then by `x` recovers the original measure. -/
@[simp]
theorem shift_neg_shift (x : G) (μ : Measure G) : (μ.shift (-x)).shift x = μ := by
  simpa using shift_shift_neg (-x) μ

/-- Set evaluation of `μ.shift x` on any subset `A : Set G`. -/
theorem shift_apply (x : G) (μ : Measure G) (A : Set G) :
    (μ.shift x) A = μ ((fun y ↦ y - x) ⁻¹' A) := (MeasurableEquiv.subRight x).map_apply A

/-- Set evaluation of `μ.shift x` as the measure of the right-translate `(· + x) '' A`. -/
theorem shift_apply_image (x : G) (μ : Measure G) (A : Set G) :
    (μ.shift x) A = μ ((· + x) '' A) := by
  rw [shift_apply]; congr 1; ext y
  exact ⟨fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩, fun ⟨z, hz, hzx⟩ ↦ by
    change z + x = y at hzx; simpa [← hzx, add_sub_cancel_right] using hz⟩

/-- Lebesgue integration against `μ.shift x` substitutes `y ↦ y - x`. -/
theorem lintegral_shift (x : G) (μ : Measure G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂μ.shift x = ∫⁻ y, f (y - x) ∂μ := lintegral_map hf (measurable_sub_const' x)

/-- Giry measurability of spatial shift `Measure.shift x` for any fixed `x : G`. -/
@[fun_prop]
theorem measurable_shift (x : G) : Measurable (Measure.shift x : Measure G → Measure G) :=
  Measure.measurable_map _ (measurable_sub_const' x)

end AddGroup

section AddCommGroup

variable [AddCommGroup G] [MeasurableAdd G]

/-- On an abelian measurable group, spatial shifts compose additively. -/
@[simp, grind =]
theorem shift_shift (x y : G) (μ : Measure G) : (μ.shift x).shift y = μ.shift (x + y) := by
  rw [shift_def, shift_def, Measure.map_map (measurable_sub_const' y) (measurable_sub_const' x),
    shift_def]
  exact congrArg (μ.map ·) (funext fun z ↦ sub_sub z x y)

end AddCommGroup

section JointMeasurability

variable [AddGroup G] [MeasurableSub₂ G]

/-- Joint Giry measurability of finite-measure spatial translation. -/
theorem measurable_shift_finiteMeasure :
    Measurable fun p : G × FiniteMeasure G ↦ (p.2 : Measure G).shift p.1 :=
  (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
    (f := fun (x y : G) ↦ y - x) (measurable_snd.sub measurable_fst)).comp measurable_swap

/-- Indicator-truncated joint Giry measurability of `(x, μ) ↦ μ.shift x` along any countable
measurable cover `E : ℕ → Set G` of `G`. -/
theorem measurable_indicator_forall_lt_top_shift {E : ℕ → Set G}
    (hE : ∀ n, MeasurableSet (E n)) (hcover : ⋃ n, E n = univ) :
    Measurable fun p : G × Measure G ↦
      {q : G × Measure G | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2.shift q.1) p := by
  simpa only [Measure.restrict_univ, shift_def] using
    measurable_indicator_cover_map hE hcover MeasurableSet.univ (φ := Prod.snd) measurable_snd
      (ψ := fun (p : G × Measure G) y ↦ y - p.1) (ψ_trunc := fun p y ↦ y - p.1)
      (measurable_snd.sub (measurable_fst.comp measurable_fst)) (fun _ _ _ ↦ rfl)

end JointMeasurability

end UnmarkedShift

section MarkedShift

variable {G E : Type*} [MeasurableSpace G] [MeasurableSpace E]

section Sub

variable [Sub G]

/-- Marked spatial translation `μ.markedShift x` of a measure `μ` on `G × E` by `x : G`,
translating the spatial coordinate via `y ↦ y - x` and preserving the mark in `E`. -/
def markedShift (x : G) (μ : Measure (G × E)) : Measure (G × E) := μ.map (fun p ↦ (p.1 - x, p.2))

/-- Defining equation for `MeasureTheory.Measure.markedShift`. -/
theorem markedShift_def (x : G) (μ : Measure (G × E)) :
    μ.markedShift x = μ.map (fun p ↦ (p.1 - x, p.2)) := (rfl)

/-- Translating the zero marked measure yields the zero marked measure. -/
@[simp, grind =]
theorem markedShift_zero_measure (x : G) : (0 : Measure (G × E)).markedShift x = 0 := by
  simp [markedShift_def]

end Sub

section SubNegZeroMonoid

variable [SubNegZeroMonoid G]

/-- Translating a marked measure by `0` leaves it unchanged. -/
@[simp, grind =]
theorem markedShift_zero (μ : Measure (G × E)) : μ.markedShift 0 = μ := by
  have hid : (fun p : G × E ↦ (p.1 - (0 : G), p.2)) = id :=
    funext fun ⟨y, _⟩ ↦ Prod.ext (sub_zero y) rfl
  rw [markedShift_def, hid, Measure.map_id]

end SubNegZeroMonoid

section AddGroup

variable [AddGroup G] [MeasurableAdd G]

private lemma measurable_markedShift_fun (x : G) : Measurable fun p : G × E ↦ (p.1 - x, p.2) :=
  ((measurable_sub_const' x).comp measurable_fst).prodMk measurable_snd

/-- Translating a marked Dirac mass at `(y, m)` by `x` moves it to `(y - x, m)`. -/
@[simp, grind =]
theorem markedShift_dirac (x y : G) (m : E) :
    (Measure.dirac (y, m)).markedShift x = Measure.dirac (y - x, m) :=
  Measure.map_dirac' (measurable_markedShift_fun x) (y, m)

/-- Marked spatial translation is additive in the measure argument. -/
@[simp]
theorem markedShift_add_measure (x : G) (μ ν : Measure (G × E)) :
    (μ + ν).markedShift x = μ.markedShift x + ν.markedShift x :=
  Measure.map_add μ ν (measurable_markedShift_fun x)

/-- Marked spatial translation commutes with `ℝ≥0∞`-scalar multiplication. -/
@[simp]
theorem markedShift_smul (x : G) (c : ℝ≥0∞) (μ : Measure (G × E)) :
    (c • μ).markedShift x = c • μ.markedShift x :=
  Measure.map_smul c (measurable_markedShift_fun x).aemeasurable

/-- Marked spatial translation commutes with `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem markedShift_smul_nnreal (x : G) (c : ℝ≥0) (μ : Measure (G × E)) :
    (c • μ).markedShift x = c • μ.markedShift x := markedShift_smul x (c : ℝ≥0∞) μ

/-- Applying `markedShift x` followed by `markedShift (-x)` recovers the original measure. -/
@[simp]
theorem markedShift_markedShift_neg (x : G) (μ : Measure (G × E)) :
    (μ.markedShift x).markedShift (-x) = μ := by
  rw [markedShift_def, markedShift_def,
    Measure.map_map (measurable_markedShift_fun _) (measurable_markedShift_fun _)]
  have hcomp : ((fun p : G × E ↦ (p.1 - -x, p.2)) ∘ fun p : G × E ↦ (p.1 - x, p.2)) = id := by
    ext ⟨y, m⟩ <;> simp [sub_eq_add_neg]
  rw [hcomp, Measure.map_id]

/-- Applying `markedShift (-x)` followed by `markedShift x` recovers the original measure. -/
@[simp]
theorem markedShift_neg_markedShift (x : G) (μ : Measure (G × E)) :
    (μ.markedShift (-x)).markedShift x = μ := by simpa using markedShift_markedShift_neg (-x) μ

/-- Set evaluation of `μ.markedShift x` on any subset `A : Set (G × E)`. -/
theorem markedShift_apply (x : G) (μ : Measure (G × E)) (A : Set (G × E)) :
    (μ.markedShift x) A = μ ((fun p : G × E ↦ (p.1 - x, p.2)) ⁻¹' A) :=
  ((MeasurableEquiv.subRight x).prodCongr (MeasurableEquiv.refl E)).map_apply A

/-- Lebesgue integration against `μ.markedShift x`. -/
theorem lintegral_markedShift (x : G) (μ : Measure (G × E)) {f : G × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂μ.markedShift x = ∫⁻ p, f (p.1 - x, p.2) ∂μ :=
  lintegral_map hf (measurable_markedShift_fun x)

/-- Spatial projection commutes with `Measure.markedShift` and `Measure.shift`. -/
@[simp]
theorem map_fst_markedShift (x : G) (μ : Measure (G × E)) :
    (μ.markedShift x).map Prod.fst = (μ.map Prod.fst).shift x := by
  rw [markedShift_def, shift_def, Measure.map_map measurable_fst (measurable_markedShift_fun x),
    Measure.map_map (measurable_sub_const' x) measurable_fst]; rfl

/-- Marked spatial translation preserves the mark marginal `μ.map Prod.snd`. -/
@[simp]
theorem map_snd_markedShift (x : G) (μ : Measure (G × E)) :
    (μ.markedShift x).map Prod.snd = μ.map Prod.snd := by
  rw [markedShift_def, Measure.map_map measurable_snd (measurable_markedShift_fun x)]; rfl

/-- Marked spatial translation of a product measure `Λ.prod ν` shifts only the spatial factor. -/
@[simp]
theorem markedShift_prod (x : G) (Λ : Measure G) (ν : Measure E) [SFinite ν] :
    (Λ.prod ν).markedShift x = (Λ.shift x).prod ν := by
  have hprod := (Measure.map_prod_map Λ ν (measurable_sub_const' x) measurable_id).symm
  rw [Measure.map_id] at hprod; exact hprod

/-- Giry measurability of `Measure.markedShift x` for any fixed `x : G`. -/
@[fun_prop]
theorem measurable_markedShift (x : G) :
    Measurable (Measure.markedShift x : Measure (G × E) → Measure (G × E)) :=
  Measure.measurable_map _ (measurable_markedShift_fun x)

end AddGroup

section AddCommGroup

variable [AddCommGroup G] [MeasurableAdd G]

/-- On an abelian measurable group, marked spatial shifts compose additively. -/
@[simp, grind =]
theorem markedShift_markedShift (x y : G) (μ : Measure (G × E)) :
    (μ.markedShift x).markedShift y = μ.markedShift (x + y) := by
  rw [markedShift_def, markedShift_def,
    Measure.map_map (measurable_markedShift_fun y) (measurable_markedShift_fun x), markedShift_def]
  exact congrArg (μ.map ·) (funext fun ⟨z, _⟩ ↦ Prod.ext (sub_sub z x y) rfl)

end AddCommGroup

section JointMeasurability

variable [AddGroup G] [MeasurableSub₂ G]

/-- Indicator-truncated joint Giry measurability of `(x, μ) ↦ μ.markedShift x` along a countable
measurable spatial cover `F : ℕ → Set G`. -/
theorem measurable_indicator_forall_lt_top_markedShift {F : ℕ → Set G}
    (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ) :
    Measurable fun p : G × Measure (G × E) ↦
      {q : G × Measure (G × E) | ∀ n, q.2 (F n ×ˢ univ) < ∞}.indicator
        (fun q ↦ q.2.markedShift q.1) p := by
  have hCcov : (⋃ n, F n ×ˢ (univ : Set E)) = univ := by
    ext ⟨y, _⟩; simpa using mem_iUnion.mp (hcover ▸ mem_univ y)
  have hm : Measurable (Function.uncurry fun (p : G × Measure (G × E)) (z : G × E) ↦
      (z.1 - p.1, z.2)) :=
    ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)
  simpa only [Measure.restrict_univ, markedShift_def] using
    measurable_indicator_cover_map (fun n ↦ (hF n).prod MeasurableSet.univ) hCcov
      MeasurableSet.univ (φ := Prod.snd) measurable_snd
      (ψ := fun (p : G × Measure (G × E)) (z : G × E) ↦ (z.1 - p.1, z.2))
      (ψ_trunc := fun p z ↦ (z.1 - p.1, z.2)) hm (fun _ _ _ ↦ rfl)

end JointMeasurability

end MarkedShift

/-- Scaling a sigma-finite measure by a coerced `ℝ≥0` scalar preserves sigma-finiteness. -/
instance instSigmaFiniteCoeNNRealSMul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] (c : ℝ≥0) : SigmaFinite ((c : ℝ≥0∞) • μ) := by
  have heq : (c : ℝ≥0∞) • μ = c • μ := rfl
  exact heq ▸ (inferInstance : SigmaFinite (c • μ))

end MeasureTheory.Measure
