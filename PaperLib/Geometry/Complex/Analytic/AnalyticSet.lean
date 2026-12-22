module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Complex-Analytic Sets, Pure-Dimensional Subsets, and Chart Hausdorff Nullity

A subset `s` of a complex normed space `E` is *complex-analytic at* `x ∈ E`
(`PaperLib.Geometry.Complex.Analytic.ComplexAnalyticAt s x`) if on some `W ∈ 𝓝 x` it agrees inside
`W` with the common zero locus of finitely many holomorphic scalar functions `f₁, …, fₘ : E → ℂ`.
Testing all ambient points defines global (`IsComplexAnalyticSet`) and relative
(`IsComplexAnalyticSetIn`) complex-analytic sets, extended to charted spaces via
`MComplexAnalyticAt`, `IsMComplexAnalyticSet`, and `IsMComplexAnalyticSetIn`. Pure `k`-dimensional
complex-analytic sets are defined via density of `complexAnalyticRegLocus`
(`IsPureDimComplexAnalyticSetIn`, `IsPureDimComplexAnalyticSet`), and intrinsic chart `d`-Hausdorff
nullity (`IsChartHausdorffNull`) supports atlas reduction, `C¹` dimension-drop bounds,
finite-rank product nullity, holomorphic zero-locus `2k`-Hausdorff vanishing, and the connected
submanifold intersection dichotomy.

## Main declarations

All declarations below are in `namespace PaperLib.Geometry.Complex.Analytic`:

* `ComplexAnalyticAt`, `IsComplexAnalyticSet`, `IsComplexAnalyticSetIn`,
  `MComplexAnalyticAt`, `IsMComplexAnalyticSet`, `IsMComplexAnalyticSetIn`
* `complexAnalyticRegLocus`, `IsPureDimComplexAnalyticSetIn`, `IsPureDimComplexAnalyticSet`,
  `IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn`
* `IsChartHausdorffNull`, `isChartHausdorffNull_iff_forall_mem_atlas`,
  `ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt`, `hausdorffMeasure_prod_eq_zero`,
  `AnalyticOnNhd.hausdorffMeasure_setOf_eq_zero`,
  `IsMAnalyticSubmanifold.subset_or_closure_sdiff_and_isChartHausdorffNull`

## References

* E. M. Chirka (1989), *Complex Analytic Sets*, Kluwer Academic Publishers
  (ISBN `978-0-7923-0234-6`, DOI: `10.1007/978-94-009-2366-9`).
* R. C. Gunning and H. Rossi (2009), *Analytic Functions of Several Complex Variables*, AMS Chelsea
  Publishing (DOI: `10.1090/chel/368`).
* P. Mattila (1995), *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University
  Press (DOI: `10.1017/CBO9780511623813`).
-/

public section

open Filter Function IsManifold MeasureTheory Measure Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Geometry.Complex.Analytic

/-! ### Normed-space complex-analytic sets, openness, and lattice permanence -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset `s ⊆ E` is *complex-analytic at* `x ∈ E` if on some `W ∈ 𝓝 x` it agrees inside `W`
with the common zero locus of finitely many scalar functions `f₁, …, fₘ : E → ℂ` complex-analytic
on `W`. -/
def ComplexAnalyticAt (s : Set E) (x : E) : Prop :=
  ∃ W ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℂ),
    (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W

theorem complexAnalyticAt_def {s : Set E} {x : E} :
    ComplexAnalyticAt s x ↔ ∃ W ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W := Iff.rfl

/-- A subset `s ⊆ E` is a *global complex-analytic set* if it is complex-analytic at every point. -/
def IsComplexAnalyticSet (s : Set E) : Prop := ∀ x, ComplexAnalyticAt s x

@[grind =] theorem isComplexAnalyticSet_iff {s : Set E} :
    IsComplexAnalyticSet s ↔ ∀ x, ComplexAnalyticAt s x := Iff.rfl

/-- Every global complex-analytic set is complex-analytic at each point of `E`. -/
theorem IsComplexAnalyticSet.complexAnalyticAt {s : Set E} (hs : IsComplexAnalyticSet s) (x : E) :
    ComplexAnalyticAt s x := hs x

/-- A subset `s ⊆ E` is a *complex-analytic subset of `U ⊆ E`* if `s ⊆ U` and `s` is
complex-analytic at every point `x ∈ U`. -/
def IsComplexAnalyticSetIn (s U : Set E) : Prop := s ⊆ U ∧ ∀ x ∈ U, ComplexAnalyticAt s x

@[grind =] theorem isComplexAnalyticSetIn_iff {s U : Set E} :
    IsComplexAnalyticSetIn s U ↔ s ⊆ U ∧ ∀ x ∈ U, ComplexAnalyticAt s x := Iff.rfl

theorem isComplexAnalyticSetIn_univ_iff {s : Set E} :
    IsComplexAnalyticSetIn s univ ↔ IsComplexAnalyticSet s :=
  ⟨fun h x ↦ h.2 x trivial, fun h ↦ ⟨subset_univ s, fun x _ ↦ h x⟩⟩

/-- Shrinking invariance: a local holomorphic presentation refines inside any `V ∈ 𝓝 x`. -/
theorem ComplexAnalyticAt.exists_subset {s V : Set E} {x : E} (hs : ComplexAnalyticAt s x)
    (hV : V ∈ 𝓝 x) : ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∃ (m : ℕ) (f : Fin m → E → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W := by
  obtain ⟨W, hW, m, f, hf, hst⟩ := hs
  exact ⟨W ∩ V, inter_mem hW hV, inter_subset_right, m, f,
    fun i ↦ (hf i).mono inter_subset_left, by rw [← inter_assoc, hst, inter_assoc]⟩

/-- Open-neighborhood presentation: `ComplexAnalyticAt s x` is witnessed on an open set `W`. -/
theorem ComplexAnalyticAt.exists_isOpen {s : Set E} {x : E} (hs : ComplexAnalyticAt s x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ (m : ℕ) (f : Fin m → E → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W := by
  obtain ⟨W, hW, m, f, hf, hst⟩ := hs
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, m, f,
    fun i ↦ (hf i).mono interior_subset, ?_⟩
  rw [← inter_eq_self_of_subset_right interior_subset, ← inter_assoc, hst, inter_assoc]

/-- Germ characterization via functions `AnalyticAt ℂ (f i) x`. -/
theorem complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero {s : Set E} {x : E} :
    ComplexAnalyticAt s x ↔ ∃ (m : ℕ) (f : Fin m → E → ℂ), (∀ i, AnalyticAt ℂ (f i) x) ∧
      s =ᶠ[𝓝 x] {y | ∀ i, f i y = 0} := by
  refine ⟨fun ⟨W, hW, m, f, hf, hst⟩ ↦ ⟨m, f, fun i ↦ hf i x (mem_of_mem_nhds hW), ?_⟩, ?_⟩
  · filter_upwards [hW] with y hyW
    have hy := Set.ext_iff.1 hst y; simp only [mem_inter_iff, hyW, and_true] at hy ⊢; exact hy
  · rintro ⟨m, f, hf, hseq⟩
    choose V hV hfV using fun i ↦ (hf i).exists_mem_nhds_analyticOnNhd
    refine ⟨(⋂ i, V i) ∩ {y | y ∈ s ↔ ∀ i, f i y = 0},
      inter_mem (iInter_mem.2 hV) (eventuallyEqSet_iff.1 hseq), m, f,
      fun i ↦ (hfV i).mono ((iInter_subset V i).trans' inter_subset_left), ?_⟩
    ext y; simp only [mem_inter_iff, mem_ofPred_eq]; tauto

/-- Local complex-analyticity at `x` depends only on the set germ of `s` at `x`. -/
theorem ComplexAnalyticAt.congr {s s' : Set E} {x : E} (hs : ComplexAnalyticAt s x)
    (h : s =ᶠ[𝓝 x] s') : ComplexAnalyticAt s' x := by
  obtain ⟨m, f, hf, hsf⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  exact complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2 ⟨m, f, hf, h.symm.trans hsf⟩

/-- Germ-equivalent subsets of `E` have the same complex-analyticity at `x`. -/
theorem complexAnalyticAt_congr {s s' : Set E} {x : E} (h : s =ᶠ[𝓝 x] s') :
    ComplexAnalyticAt s x ↔ ComplexAnalyticAt s' x :=
  ⟨fun hs ↦ hs.congr h, fun hs ↦ hs.congr h.symm⟩

/-- Complex-analyticity at `x ∈ E` propagates to a neighborhood of `x`. -/
theorem ComplexAnalyticAt.eventually {s : Set E} {x : E} (hs : ComplexAnalyticAt s x) :
    ∀ᶠ z in 𝓝 x, ComplexAnalyticAt s z := by
  obtain ⟨W, hW, hxW, m, f, hf, hst⟩ := hs.exists_isOpen
  filter_upwards [hW.mem_nhds hxW] with z hz using ⟨W, hW.mem_nhds hz, m, f, hf, hst⟩

/-- The locus of points at which `s ⊆ E` is complex-analytic is open in `E`. -/
theorem isOpen_setOf_complexAnalyticAt {s : Set E} : IsOpen {x : E | ComplexAnalyticAt s x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

/-- The zero locus of a scalar function complex-analytic at `x` is complex-analytic at `x`. -/
theorem AnalyticAt.complexAnalyticAt_setOf_eq_zero {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    ComplexAnalyticAt {y | f y = 0} x := by
  obtain ⟨W, hW, hfW⟩ := hf.exists_mem_nhds_analyticOnNhd
  exact ⟨W, hW, 1, fun _ ↦ f, fun _ ↦ hfW, by simp⟩

/-- The zero locus of an entire holomorphic function on `E` is a global complex-analytic set. -/
theorem AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero {f : E → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    IsComplexAnalyticSet {x | f x = 0} :=
  fun x ↦ AnalyticAt.complexAnalyticAt_setOf_eq_zero (hf x (mem_univ x))

@[simp] theorem complexAnalyticAt_empty {x : E} : ComplexAnalyticAt (∅ : Set E) x := by
  simpa using AnalyticAt.complexAnalyticAt_setOf_eq_zero (analyticAt_const (v := (1 : ℂ)))

@[simp] theorem complexAnalyticAt_univ {x : E} : ComplexAnalyticAt (univ : Set E) x :=
  ⟨univ, univ_mem, 0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- The empty subset of `E` is a global complex-analytic set. -/
theorem isComplexAnalyticSet_empty : IsComplexAnalyticSet (∅ : Set E) :=
  isComplexAnalyticSet_iff.2 fun _ ↦ complexAnalyticAt_empty

/-- The whole space `E` is a global complex-analytic set. -/
theorem isComplexAnalyticSet_univ : IsComplexAnalyticSet (univ : Set E) :=
  isComplexAnalyticSet_iff.2 fun _ ↦ complexAnalyticAt_univ

/-- Finite unions preserve `ComplexAnalyticAt`, witnessed by pairwise equation products. -/
theorem ComplexAnalyticAt.union {s s' : Set E} {x : E} (hs : ComplexAnalyticAt s x)
    (hs' : ComplexAnalyticAt s' x) : ComplexAnalyticAt (s ∪ s') x := by
  obtain ⟨m₁, f₁, hf₁, hst₁⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  obtain ⟨m₂, f₂, hf₂, hst₂⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs'
  refine complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨m₁ * m₂, fun k y ↦ f₁ (finProdFinEquiv.symm k).1 y * f₂ (finProdFinEquiv.symm k).2 y,
      fun k ↦ (hf₁ _).mul (hf₂ _), (hst₁.union hst₂).trans (EventuallyEqSet.of_eq ?_)⟩
  ext y; simp only [mem_union, mem_ofPred_eq]
  refine ⟨fun hy k ↦ hy.elim (fun h₁ ↦ by simp [h₁]) (fun h₂ ↦ by simp [h₂]), fun hprod ↦ ?_⟩
  by_contra! hnot; obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot
  have h0 := hprod (finProdFinEquiv (i, j)); rw [Equiv.symm_apply_apply] at h0
  exact mul_ne_zero hi hj h0

/-- Finite intersections preserve `ComplexAnalyticAt`, concatenating local holomorphic systems. -/
theorem ComplexAnalyticAt.inter {s s' : Set E} {x : E} (hs : ComplexAnalyticAt s x)
    (hs' : ComplexAnalyticAt s' x) : ComplexAnalyticAt (s ∩ s') x := by
  obtain ⟨m₁, f₁, hf₁, hst₁⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  obtain ⟨m₂, f₂, hf₂, hst₂⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs'
  refine complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨m₁ + m₂, fun k ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm k), fun k ↦ ?_,
      (hst₁.inter hst₂).trans (EventuallyEqSet.of_eq ?_)⟩
  · rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp [hf₁, hf₂]
  · ext y; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h₁, h₂⟩ k ↦ ?_, fun hk ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp [h₁, h₂]
    · simpa using hk (finSumFinEquiv (Sum.inl i))
    · simpa using hk (finSumFinEquiv (Sum.inr j))

/-- Finite set-indexed unions preserve `ComplexAnalyticAt`. -/
theorem ComplexAnalyticAt.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, ComplexAnalyticAt (s i) x) : ComplexAnalyticAt (⋃ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => exact biUnion_insert _ _ _ ▸
      (hs _ (mem_insert _ _)).union (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- Finite set-indexed intersections preserve `ComplexAnalyticAt`. -/
theorem ComplexAnalyticAt.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, ComplexAnalyticAt (s i) x) : ComplexAnalyticAt (⋂ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => exact biInter_insert _ _ _ ▸
      (hs _ (mem_insert _ _)).inter (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- Finite indexed unions preserve `ComplexAnalyticAt`. -/
theorem ComplexAnalyticAt.iUnion {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, ComplexAnalyticAt (s i) x) : ComplexAnalyticAt (⋃ i, s i) x := by
  simpa using ComplexAnalyticAt.biUnion finite_univ fun i _ ↦ hs i

/-- Finite indexed intersections preserve `ComplexAnalyticAt`. -/
theorem ComplexAnalyticAt.iInter {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, ComplexAnalyticAt (s i) x) : ComplexAnalyticAt (⋂ i, s i) x := by
  simpa using ComplexAnalyticAt.biInter finite_univ fun i _ ↦ hs i

/-- Finite unions preserve global complex-analyticity in `E`. -/
protected theorem IsComplexAnalyticSet.union {s s' : Set E} (hs : IsComplexAnalyticSet s)
    (hs' : IsComplexAnalyticSet s') : IsComplexAnalyticSet (s ∪ s') := fun x ↦ (hs x).union (hs' x)

/-- Finite intersections preserve global complex-analyticity in `E`. -/
protected theorem IsComplexAnalyticSet.inter {s s' : Set E} (hs : IsComplexAnalyticSet s)
    (hs' : IsComplexAnalyticSet s') : IsComplexAnalyticSet (s ∩ s') := fun x ↦ (hs x).inter (hs' x)

/-- Finite set-indexed unions preserve global complex-analyticity in `E`. -/
protected theorem IsComplexAnalyticSet.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite)
    {s : ι → Set E} (hs : ∀ i ∈ I, IsComplexAnalyticSet (s i)) :
    IsComplexAnalyticSet (⋃ i ∈ I, s i) := fun x ↦ .biUnion hI fun i hi ↦ hs i hi x

/-- Finite set-indexed intersections preserve global complex-analyticity in `E`. -/
protected theorem IsComplexAnalyticSet.biInter {ι : Type*} {I : Set ι} (hI : I.Finite)
    {s : ι → Set E} (hs : ∀ i ∈ I, IsComplexAnalyticSet (s i)) :
    IsComplexAnalyticSet (⋂ i ∈ I, s i) := fun x ↦ .biInter hI fun i hi ↦ hs i hi x

/-- The empty set is complex-analytic in any `U ⊆ E`. -/
theorem isComplexAnalyticSetIn_empty (U : Set E) : IsComplexAnalyticSetIn (∅ : Set E) U :=
  ⟨empty_subset U, fun _ _ ↦ complexAnalyticAt_empty⟩

/-- Every open set `U ⊆ E` is complex-analytic in itself. -/
theorem isComplexAnalyticSetIn_self {U : Set E} (hU : IsOpen U) : IsComplexAnalyticSetIn U U := by
  refine ⟨Subset.rfl, fun x hxU ↦ complexAnalyticAt_univ.congr ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hyU using by simp [hyU]

/-- Finite unions preserve complex-analyticity in `U ⊆ E`. -/
theorem IsComplexAnalyticSetIn.union {s s' U : Set E} (hs : IsComplexAnalyticSetIn s U)
    (hs' : IsComplexAnalyticSetIn s' U) : IsComplexAnalyticSetIn (s ∪ s') U :=
  ⟨union_subset hs.1 hs'.1, fun x hxU ↦ (hs.2 x hxU).union (hs'.2 x hxU)⟩

/-- Finite intersections preserve complex-analyticity in `U ⊆ E`. -/
theorem IsComplexAnalyticSetIn.inter {s s' U : Set E} (hs : IsComplexAnalyticSetIn s U)
    (hs' : IsComplexAnalyticSetIn s' U) : IsComplexAnalyticSetIn (s ∩ s') U :=
  ⟨hs.1.trans' inter_subset_left, fun x hxU ↦ (hs.2 x hxU).inter (hs'.2 x hxU)⟩

/-- Restricting a complex-analytic subset of `U ⊆ E` to an open set `V` gives one in `U ∩ V`. -/
theorem IsComplexAnalyticSetIn.inter_open {s U V : Set E} (hs : IsComplexAnalyticSetIn s U)
    (hV : IsOpen V) : IsComplexAnalyticSetIn (s ∩ V) (U ∩ V) := by
  refine ⟨inter_subset_inter_left V hs.1, fun x ⟨hxU, hxV⟩ ↦ (hs.2 x hxU).congr ?_⟩
  filter_upwards [hV.mem_nhds hxV] with y hyV using by simp [hyV]

/-- Real-analytic presentation: every subset `s ⊆ E` complex-analytic at `x` is locally cut out on
some `W ∈ 𝓝 x` by finitely many real-analytic functions `g₁, …, g₂ₘ : E → ℝ`. -/
theorem ComplexAnalyticAt.exists_real_analyticOnNhd_eq_zero {s : Set E} {x : E}
    (hs : ComplexAnalyticAt s x) : ∃ W ∈ 𝓝 x, ∃ (r : ℕ) (g : Fin r → E → ℝ),
      (∀ i, AnalyticOnNhd ℝ (g i) W) ∧ s ∩ W = {y | ∀ i, g i y = 0} ∩ W := by
  obtain ⟨W, hW, m, f, hf, hst⟩ := hs
  let g (k : Fin (2 * m)) : E → ℝ :=
    if (finProdFinEquiv.symm k).1 = 0 then ⇑Complex.reCLM ∘ f (finProdFinEquiv.symm k).2
    else ⇑Complex.imCLM ∘ f (finProdFinEquiv.symm k).2
  refine ⟨W, hW, 2 * m, g, fun k ↦ ?_, ?_⟩
  · dsimp only [g]; split_ifs
    · exact fun y hy ↦ (Complex.reCLM.analyticAt _).comp ((hf _ y hy).restrictScalars (𝕜 := ℝ))
    · exact fun y hy ↦ (Complex.imCLM.analyticAt _).comp ((hf _ y hy).restrictScalars (𝕜 := ℝ))
  · rw [hst]; congr 1; ext y
    simp only [mem_ofPred_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im, forall_and]
    refine ⟨fun ⟨hre, him⟩ k ↦ ?_, fun hk ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · dsimp only [g]; split_ifs
      · exact hre _
      · exact him _
    · have h0 := hk (finProdFinEquiv (0, i)); dsimp only [g] at h0
      rw [Equiv.symm_apply_apply] at h0; simpa using h0
    · have h1 := hk (finProdFinEquiv (1, i)); dsimp only [g] at h1
      rw [Equiv.symm_apply_apply] at h1; simpa using h1

/-- Every global complex-analytic subset of `E` is locally cut out around every point `x ∈ E` by
finitely many real-analytic scalar equations. -/
theorem IsComplexAnalyticSet.forall_exists_real_analyticOnNhd_eq_zero {s : Set E}
    (hs : IsComplexAnalyticSet s) (x : E) : ∃ W ∈ 𝓝 x, ∃ (r : ℕ) (g : Fin r → E → ℝ),
      (∀ i, AnalyticOnNhd ℝ (g i) W) ∧ s ∩ W = {y | ∀ i, g i y = 0} ∩ W :=
  (hs x).exists_real_analyticOnNhd_eq_zero

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Preimage functoriality under maps complex-analytic at `x`. -/
theorem ComplexAnalyticAt.preimage {s : Set F} {g : E → F} {x : E}
    (hs : ComplexAnalyticAt s (g x)) (hg : AnalyticAt ℂ g x) : ComplexAnalyticAt (g ⁻¹' s) x := by
  obtain ⟨m, f, hf, hsf⟩ := complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  exact complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨m, fun i ↦ f i ∘ g, fun i ↦ (hf i).comp hg, hg.continuousAt.tendsto.eventually hsf⟩

/-- Preimage functoriality on neighborhoods `W ∈ 𝓝 x`. -/
theorem ComplexAnalyticAt.preimage_of_analyticOnNhd {s : Set F} {g : E → F} {W : Set E} {x : E}
    (hs : ComplexAnalyticAt s (g x)) (hW : W ∈ 𝓝 x) (hg : AnalyticOnNhd ℂ g W) :
    ComplexAnalyticAt (g ⁻¹' s) x := hs.preimage (hg x (mem_of_mem_nhds hW))

/-- Global preimage functoriality under entire holomorphic maps `g : E → F`. -/
protected theorem IsComplexAnalyticSet.preimage {s : Set F} (hs : IsComplexAnalyticSet s)
    {g : E → F} (hg : AnalyticOnNhd ℂ g univ) : IsComplexAnalyticSet (g ⁻¹' s) :=
  fun x ↦ (hs (g x)).preimage (hg x (mem_univ x))

/-- Cartesian products preserve local complex-analyticity. -/
theorem ComplexAnalyticAt.prod {s₁ : Set E} {s₂ : Set F} {x₁ : E} {x₂ : F}
    (hs₁ : ComplexAnalyticAt s₁ x₁) (hs₂ : ComplexAnalyticAt s₂ x₂) :
    ComplexAnalyticAt (s₁ ×ˢ s₂) (x₁, x₂) :=
  (hs₁.preimage analyticAt_fst).inter (hs₂.preimage analyticAt_snd)

/-- Cartesian products preserve global complex-analyticity. -/
protected theorem IsComplexAnalyticSet.prod {s₁ : Set E} {s₂ : Set F}
    (hs₁ : IsComplexAnalyticSet s₁) (hs₂ : IsComplexAnalyticSet s₂) :
    IsComplexAnalyticSet (s₁ ×ˢ s₂) := fun p ↦ (hs₁ p.1).prod (hs₂ p.2)

end NormedSpace

/-! ### Manifold complex-analytic sets, chart independence, closedness, and functoriality -/

section Manifold

/-- A subset `s ⊆ M` is *manifold complex-analytic at* `x ∈ M` if
`(extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s` is complex-analytic at `extChartAt 𝓘(ℂ, E) x x ∈ E`. -/
def MComplexAnalyticAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (s : Set M) (x : M) : Prop :=
  ComplexAnalyticAt ((extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s) (extChartAt 𝓘(ℂ, E) x x)

/-- A subset `s ⊆ M` is a *global manifold complex-analytic set* if it is manifold complex-analytic
at every point `x ∈ M`. -/
def IsMComplexAnalyticSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (s : Set M) : Prop :=
  ∀ x, MComplexAnalyticAt E s x

/-- A subset `s ⊆ M` is a *complex-analytic subset of `U ⊆ M`* if `s ⊆ U` and `s` is manifold
complex-analytic at every point `x ∈ U`. -/
def IsMComplexAnalyticSetIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (s U : Set M) : Prop :=
  s ⊆ U ∧ ∀ x ∈ U, MComplexAnalyticAt E s x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[simp, grind =] theorem mComplexAnalyticAt_model_iff {s : Set E} {x : E} :
    MComplexAnalyticAt E s x ↔ ComplexAnalyticAt s x := by simp [MComplexAnalyticAt]

theorem isMComplexAnalyticSet_model_iff {s : Set E} :
    IsMComplexAnalyticSet E s ↔ IsComplexAnalyticSet s := by
  simp [IsMComplexAnalyticSet, isComplexAnalyticSet_iff]

theorem isMComplexAnalyticSetIn_model_iff {s U : Set E} :
    IsMComplexAnalyticSetIn E s U ↔ IsComplexAnalyticSetIn s U := by
  simp [IsMComplexAnalyticSetIn, isComplexAnalyticSetIn_iff]

section Charted
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem mComplexAnalyticAt_def {s : Set M} {x : M} : MComplexAnalyticAt E s x ↔
    ComplexAnalyticAt ((extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s) (extChartAt 𝓘(ℂ, E) x x) := Iff.rfl

@[grind =] theorem isMComplexAnalyticSet_iff {s : Set M} :
    IsMComplexAnalyticSet E s ↔ ∀ x, MComplexAnalyticAt E s x := Iff.rfl

/-- Every global manifold complex-analytic set is manifold complex-analytic at each point. -/
theorem IsMComplexAnalyticSet.mComplexAnalyticAt {s : Set M} (hs : IsMComplexAnalyticSet E s)
    (x : M) : MComplexAnalyticAt E s x := hs x

@[grind =] theorem isMComplexAnalyticSetIn_iff {s U : Set M} :
    IsMComplexAnalyticSetIn E s U ↔ s ⊆ U ∧ ∀ x ∈ U, MComplexAnalyticAt E s x := Iff.rfl

theorem isMComplexAnalyticSetIn_univ_iff {s : Set M} :
    IsMComplexAnalyticSetIn E s univ ↔ IsMComplexAnalyticSet E s :=
  ⟨fun h x ↦ h.2 x trivial, fun h ↦ ⟨subset_univ s, fun x _ ↦ h x⟩⟩

/-- Manifold complex-analyticity at `x ∈ M` depends only on the set germ of `s` at `x`. -/
theorem MComplexAnalyticAt.congr {s t : Set M} {x : M} (hs : MComplexAnalyticAt E s x)
    (hst : s =ᶠ[𝓝 x] t) : MComplexAnalyticAt E t x := by
  have hlim : Tendsto (extChartAt 𝓘(ℂ, E) x).symm (𝓝 (extChartAt 𝓘(ℂ, E) x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℂ, E)) x).tendsto
  exact (mComplexAnalyticAt_def.1 hs).congr (hlim.eventually hst)

theorem mComplexAnalyticAt_congr {s t : Set M} {x : M} (hst : s =ᶠ[𝓝 x] t) :
    MComplexAnalyticAt E s x ↔ MComplexAnalyticAt E t x :=
  ⟨fun hs ↦ hs.congr hst, fun ht ↦ ht.congr hst.symm⟩

@[simp] theorem mComplexAnalyticAt_empty {x : M} : MComplexAnalyticAt E (∅ : Set M) x := by
  simp [mComplexAnalyticAt_def]

@[simp] theorem mComplexAnalyticAt_univ {x : M} : MComplexAnalyticAt E (univ : Set M) x := by
  simp [mComplexAnalyticAt_def]

/-- The empty subset of `M` is a global manifold complex-analytic set. -/
theorem isMComplexAnalyticSet_empty : IsMComplexAnalyticSet E (∅ : Set M) :=
  isMComplexAnalyticSet_iff.2 fun _ ↦ mComplexAnalyticAt_empty

/-- The whole charted space `M` is a global manifold complex-analytic set. -/
theorem isMComplexAnalyticSet_univ : IsMComplexAnalyticSet E (univ : Set M) :=
  isMComplexAnalyticSet_iff.2 fun _ ↦ mComplexAnalyticAt_univ

/-- The empty subset is complex-analytic in any `U ⊆ M`. -/
theorem isMComplexAnalyticSetIn_empty (U : Set M) : IsMComplexAnalyticSetIn E (∅ : Set M) U :=
  ⟨empty_subset U, fun _ _ ↦ mComplexAnalyticAt_empty⟩

/-- Every open set `U ⊆ M` is complex-analytic in itself. -/
theorem isMComplexAnalyticSetIn_self {U : Set M} (hU : IsOpen U) :
    IsMComplexAnalyticSetIn E U U := by
  refine ⟨Subset.rfl, fun x hxU ↦ mComplexAnalyticAt_univ.congr ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hyU using by simp [hyU]

/-- Every complex-analytic subset `s` of `U ⊆ M` is relatively closed in `U`. -/
theorem IsMComplexAnalyticSetIn.closure_inter_eq {s U : Set M}
    (hs : IsMComplexAnalyticSetIn E s U) : closure s ∩ U = s := by
  refine Subset.antisymm (fun x ⟨hxcl, hxU⟩ ↦ ?_) (subset_inter subset_closure hs.1)
  by_contra hxs; obtain ⟨W, hW, m, f, hf, hst⟩ := mComplexAnalyticAt_def.1 (hs.2 x hxU)
  set c := extChartAt 𝓘(ℂ, E) x; have hcxW : c x ∈ W := mem_of_mem_nhds hW
  have hne : ∃ i, f i (c x) ≠ 0 := by
    by_contra! hall; have hmem : c x ∈ c.symm ⁻¹' s ∩ W := hst ▸ ⟨hall, hcxW⟩
    exact hxs (by simpa only [c, mem_preimage, extChartAt_to_inv] using hmem.1)
  obtain ⟨i, hfi⟩ := hne
  have hnhds : c.source ∩ c ⁻¹' (W ∩ {y | f i y ≠ 0}) ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x)
      ((continuousAt_extChartAt (I := 𝓘(ℂ, E)) x).preimage_mem_nhds
        (inter_mem hW ((hf i (c x) hcxW).continuousAt.eventually_ne hfi)))
  obtain ⟨y, ⟨hysrc, hyW, hyf⟩, hys⟩ := mem_closure_iff_nhds.1 hxcl _ hnhds
  exact hyf ((hst ▸ ⟨by simpa only [mem_preimage, c.left_inv hysrc] using hys, hyW⟩ :
    c y ∈ {z | ∀ j, f j z = 0} ∩ W).1 i)

/-- Relative closedness characterization on `M`: `s` is a complex-analytic subset of `U` iff
`closure s ∩ U = s` and `s` is manifold complex-analytic at every point `x ∈ s`. -/
theorem isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem {s U : Set M} :
    IsMComplexAnalyticSetIn E s U ↔ closure s ∩ U = s ∧ ∀ x ∈ s, MComplexAnalyticAt E s x := by
  refine ⟨fun hs ↦ ⟨hs.closure_inter_eq, fun x hxs ↦ hs.2 x (hs.1 hxs)⟩, fun ⟨hcl, hs⟩ ↦ ?_⟩
  refine ⟨hcl ▸ inter_subset_right, fun x hxU ↦ ?_⟩
  by_cases hxs : x ∈ s
  · exact hs x hxs
  · refine mComplexAnalyticAt_empty.congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hxs (hcl ▸ ⟨h, hxU⟩)] with y hy
    exact ⟨False.elim, fun hys ↦ hy (subset_closure hys)⟩

/-- If `s` is a complex-analytic subset of an open set `U ⊆ M`, then `U \ s` is open in `M`. -/
theorem IsMComplexAnalyticSetIn.isOpen_sdiff {s U : Set M} (hs : IsMComplexAnalyticSetIn E s U)
    (hU : IsOpen U) : IsOpen (U \ s) := by
  have heq : U \ s = U \ closure s := Set.ext fun x ↦
    ⟨fun ⟨hxU, hxs⟩ ↦ ⟨hxU, fun hxcl ↦ hxs (hs.closure_inter_eq ▸ ⟨hxcl, hxU⟩)⟩,
     fun ⟨hxU, hxcl⟩ ↦ ⟨hxU, fun hxs ↦ hxcl (subset_closure hxs)⟩⟩
  exact heq ▸ hU.sdiff isClosed_closure

/-- Every global manifold complex-analytic set `s ⊆ M` is closed in `M`. -/
theorem IsMComplexAnalyticSet.isClosed {s : Set M} (hs : IsMComplexAnalyticSet E s) :
    IsClosed s := by
  rw [← closure_eq_iff_isClosed]
  simpa using (isMComplexAnalyticSetIn_univ_iff.2 hs).closure_inter_eq

theorem isMComplexAnalyticSet_iff_isClosed_and_forall_mem {s : Set M} :
    IsMComplexAnalyticSet E s ↔ IsClosed s ∧ ∀ x ∈ s, MComplexAnalyticAt E s x := by
  rw [← isMComplexAnalyticSetIn_univ_iff,
    isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem, inter_univ,
    closure_eq_iff_isClosed]

/-- Finite unions preserve `MComplexAnalyticAt`. -/
theorem MComplexAnalyticAt.union {s t : Set M} {x : M} (hs : MComplexAnalyticAt E s x)
    (ht : MComplexAnalyticAt E t x) : MComplexAnalyticAt E (s ∪ t) x :=
  mComplexAnalyticAt_def.2 <| by
    simpa only [preimage_union] using
      (mComplexAnalyticAt_def.1 hs).union (mComplexAnalyticAt_def.1 ht)

/-- Finite intersections preserve `MComplexAnalyticAt`. -/
theorem MComplexAnalyticAt.inter {s t : Set M} {x : M} (hs : MComplexAnalyticAt E s x)
    (ht : MComplexAnalyticAt E t x) : MComplexAnalyticAt E (s ∩ t) x :=
  mComplexAnalyticAt_def.2 <| by
    simpa only [preimage_inter] using
      (mComplexAnalyticAt_def.1 hs).inter (mComplexAnalyticAt_def.1 ht)

/-- Finite set-indexed unions preserve `MComplexAnalyticAt`. -/
protected theorem MComplexAnalyticAt.biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} {x : M} (hs : ∀ i ∈ J, MComplexAnalyticAt E (s i) x) :
    MComplexAnalyticAt E (⋃ i ∈ J, s i) x := by
  simp only [mComplexAnalyticAt_def, preimage_iUnion₂] at hs ⊢; exact .biUnion hJ hs

/-- Finite set-indexed intersections preserve `MComplexAnalyticAt`. -/
protected theorem MComplexAnalyticAt.biInter {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} {x : M} (hs : ∀ i ∈ J, MComplexAnalyticAt E (s i) x) :
    MComplexAnalyticAt E (⋂ i ∈ J, s i) x := by
  simp only [mComplexAnalyticAt_def, preimage_iInter₂] at hs ⊢; exact .biInter hJ hs

/-- Finite unions preserve global manifold complex-analyticity. -/
protected theorem IsMComplexAnalyticSet.union {s t : Set M} (hs : IsMComplexAnalyticSet E s)
    (ht : IsMComplexAnalyticSet E t) : IsMComplexAnalyticSet E (s ∪ t) :=
  fun x ↦ (hs x).union (ht x)

/-- Finite intersections preserve global manifold complex-analyticity. -/
protected theorem IsMComplexAnalyticSet.inter {s t : Set M} (hs : IsMComplexAnalyticSet E s)
    (ht : IsMComplexAnalyticSet E t) : IsMComplexAnalyticSet E (s ∩ t) :=
  fun x ↦ (hs x).inter (ht x)

/-- Finite set-indexed unions preserve global manifold complex-analyticity. -/
protected theorem IsMComplexAnalyticSet.biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} (hs : ∀ i ∈ J, IsMComplexAnalyticSet E (s i)) :
    IsMComplexAnalyticSet E (⋃ i ∈ J, s i) := fun x ↦ .biUnion hJ fun i hi ↦ hs i hi x

/-- Finite set-indexed intersections preserve global manifold complex-analyticity. -/
protected theorem IsMComplexAnalyticSet.biInter {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} (hs : ∀ i ∈ J, IsMComplexAnalyticSet E (s i)) :
    IsMComplexAnalyticSet E (⋂ i ∈ J, s i) := fun x ↦ .biInter hJ fun i hi ↦ hs i hi x

/-- Locally finite unions preserve global manifold complex-analyticity. -/
theorem LocallyFinite.isMComplexAnalyticSet_iUnion {ι : Type*} {s : ι → Set M}
    (hfin : LocallyFinite s) (hs : ∀ i, IsMComplexAnalyticSet E (s i)) :
    IsMComplexAnalyticSet E (⋃ i, s i) := by
  intro x; obtain ⟨V, hV, hI⟩ := hfin x
  refine (MComplexAnalyticAt.biUnion hI fun i _ ↦ hs i x).congr ?_
  filter_upwards [hV] with y hy; simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hy⟩, hyi⟩⟩

/-- Finite unions preserve complex-analyticity in `U ⊆ M`. -/
theorem IsMComplexAnalyticSetIn.union {s t U : Set M} (hs : IsMComplexAnalyticSetIn E s U)
    (ht : IsMComplexAnalyticSetIn E t U) : IsMComplexAnalyticSetIn E (s ∪ t) U :=
  ⟨union_subset hs.1 ht.1, fun x hxU ↦ (hs.2 x hxU).union (ht.2 x hxU)⟩

/-- Finite intersections preserve complex-analyticity in `U ⊆ M`. -/
theorem IsMComplexAnalyticSetIn.inter {s t U : Set M} (hs : IsMComplexAnalyticSetIn E s U)
    (ht : IsMComplexAnalyticSetIn E t U) : IsMComplexAnalyticSetIn E (s ∩ t) U :=
  ⟨hs.1.trans' inter_subset_left, fun x hxU ↦ (hs.2 x hxU).inter (ht.2 x hxU)⟩

/-- Restricting a complex-analytic subset of `U ⊆ M` to an open set `V ⊆ M` gives one in `U ∩ V`. -/
theorem IsMComplexAnalyticSetIn.inter_open {s U V : Set M} (hs : IsMComplexAnalyticSetIn E s U)
    (hV : IsOpen V) : IsMComplexAnalyticSetIn E (s ∩ V) (U ∩ V) := by
  refine ⟨inter_subset_inter_left V hs.1, fun x ⟨hxU, hxV⟩ ↦ (hs.2 x hxU).congr ?_⟩
  filter_upwards [hV.mem_nhds hxV] with y hyV using by simp [hyV]

private theorem complexAnalyticAt_preimage_symm_iff_of_mem_maximalAtlas {s : Set M} {x : M}
    (ψ ψ' : OpenPartialHomeomorph M E)
    (hψ : ψ ∈ maximalAtlas 𝓘(ℂ, E) ω M) (hψ' : ψ' ∈ maximalAtlas 𝓘(ℂ, E) ω M)
    (hx : x ∈ ψ.source) (hx' : x ∈ ψ'.source) :
    ComplexAnalyticAt (ψ.symm ⁻¹' s) (ψ x) ↔ ComplexAnalyticAt (ψ'.symm ⁻¹' s) (ψ' x) := by
  have transfer : ∀ (a b : OpenPartialHomeomorph M E),
      a ∈ maximalAtlas 𝓘(ℂ, E) ω M → b ∈ maximalAtlas 𝓘(ℂ, E) ω M →
      x ∈ a.source → x ∈ b.source →
      ComplexAnalyticAt ((b.extend 𝓘(ℂ, E)).symm ⁻¹' s) (b.extend 𝓘(ℂ, E) x) →
      ComplexAnalyticAt ((a.extend 𝓘(ℂ, E)).symm ⁻¹' s) (a.extend 𝓘(ℂ, E) x) := by
    intro a b ha hb hxa hxb hs
    let c := (𝓘(ℂ, E)).extendCoordChange a b
    have hmem : a.extend 𝓘(ℂ, E) x ∈ c.source := by
      rw [← a.extend_image_source_inter (I := 𝓘(ℂ, E)) b]; exact mem_image_of_mem _ ⟨hxa, hxb⟩
    have hc : c (a.extend 𝓘(ℂ, E) x) = b.extend 𝓘(ℂ, E) x := by
      simp only [c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
        (a.extend 𝓘(ℂ, E)).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hxa)]
    refine ((hc.symm ▸ hs).preimage_of_analyticOnNhd
      ((𝓘(ℂ, E)).isOpen_extendCoordChange_source.mem_nhds hmem)
      ((𝓘(ℂ, E)).analyticOnNhd_extendCoordChange ha hb)).congr ?_
    filter_upwards [(𝓘(ℂ, E)).isOpen_extendCoordChange_source.mem_nhds hmem] with y hy
    simp only [mem_preimage, c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
    exact (congrArg (· ∈ s) ((b.extend 𝓘(ℂ, E)).left_inv hy.2)).to_iff
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp] using
    Iff.intro (transfer ψ' ψ hψ' hψ hx' hx) (transfer ψ ψ' hψ hψ' hx hx')

section AnalyticManifold
variable [IsManifold 𝓘(ℂ, E) ω M]

/-- On a complex `C^ω` manifold, manifold complex-analyticity at `x` can be tested in any chart
`ψ ∈ maximalAtlas 𝓘(ℂ, E) ω M` containing `x`. -/
theorem mComplexAnalyticAt_iff_of_mem_maximalAtlas {s : Set M} {x : M}
    {ψ : OpenPartialHomeomorph M E} (hψ : ψ ∈ maximalAtlas 𝓘(ℂ, E) ω M) (hx : x ∈ ψ.source) :
    MComplexAnalyticAt E s x ↔ ComplexAnalyticAt (ψ.symm ⁻¹' s) (ψ x) :=
  complexAnalyticAt_preimage_symm_iff_of_mem_maximalAtlas (chartAt E x) ψ
    (chart_mem_maximalAtlas x) hψ (mem_chart_source E x) hx

/-- On a complex `C^ω` manifold, manifold complex-analyticity at `x` can be tested in any chart
`ψ ∈ atlas E M` containing `x`. -/
theorem mComplexAnalyticAt_iff_of_mem_atlas {s : Set M} {x : M}
    {ψ : OpenPartialHomeomorph M E} (hψ : ψ ∈ atlas E M) (hx : x ∈ ψ.source) :
    MComplexAnalyticAt E s x ↔ ComplexAnalyticAt (ψ.symm ⁻¹' s) (ψ x) :=
  mComplexAnalyticAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hψ) hx

/-- On a complex `C^ω` manifold, `MComplexAnalyticAt` propagates to a neighborhood of `x`. -/
theorem MComplexAnalyticAt.eventually {s : Set M} {x : M} (hs : MComplexAnalyticAt E s x) :
    ∀ᶠ z in 𝓝 x, MComplexAnalyticAt E s z := by
  have hW : ∀ᶠ y in 𝓝 (chartAt E x x), ComplexAnalyticAt ((chartAt E x).symm ⁻¹' s) y := by
    simpa [mComplexAnalyticAt_def] using (mComplexAnalyticAt_def.1 hs).eventually
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    ((chartAt E x).continuousAt (mem_chart_source E x)).eventually hW] with z hz hzw
  exact (mComplexAnalyticAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz).2 hzw

/-- On a complex `C^ω` manifold, the locus where `s ⊆ M` is manifold complex-analytic is open. -/
theorem isOpen_setOf_mComplexAnalyticAt {s : Set M} :
    IsOpen {x : M | MComplexAnalyticAt E s x} := isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually
end AnalyticManifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']

/-- Preimages under maps `C^ω` at `x` preserve `MComplexAnalyticAt`. -/
theorem MComplexAnalyticAt.preimage {s : Set M} {g : M' → M} {x : M'}
    (hs : MComplexAnalyticAt E s (g x)) (hg : ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, E) ω g x) :
    MComplexAnalyticAt E' (g ⁻¹' s) x := by
  let c := writtenInExtChartAt 𝓘(ℂ, E') 𝓘(ℂ, E) x g
  have hcx : c (extChartAt 𝓘(ℂ, E') x x) = extChartAt 𝓘(ℂ, E) (g x) (g x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hp := (hcx.symm ▸ mComplexAnalyticAt_def.1 hs).preimage hg.analyticAt_writtenInExtChartAt
  apply mComplexAnalyticAt_def.2; refine hp.congr ?_
  have hinv : Tendsto (extChartAt 𝓘(ℂ, E') x).symm (𝓝 (extChartAt 𝓘(ℂ, E') x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℂ, E')) x).tendsto
  filter_upwards [(hg.continuousAt.tendsto.comp hinv)
    (extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) (g x))] with y hy
  have hgy : g ((extChartAt 𝓘(ℂ, E') x).symm y) ∈ (extChartAt 𝓘(ℂ, E) (g x)).source := hy
  simp only [mem_preimage, c, extChartAt_symm_writtenInExtChartAt hgy]

/-- Preimages under holomorphic (`C^ω`) maps preserve global manifold complex-analytic sets. -/
protected theorem IsMComplexAnalyticSet.preimage {s : Set M} (hs : IsMComplexAnalyticSet E s)
    {g : M' → M} (hg : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ω g) : IsMComplexAnalyticSet E' (g ⁻¹' s) :=
  fun x ↦ (hs (g x)).preimage (hg x)

/-- Relative holomorphic pullback of complex-analytic subsets. -/
theorem IsMComplexAnalyticSetIn.preimage {s U : Set M} (hs : IsMComplexAnalyticSetIn E s U)
    {g : M' → M} {U' : Set M'} (hU' : IsOpen U') (hg : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, E) ω g U')
    (hmaps : MapsTo g U' U) : IsMComplexAnalyticSetIn E' (U' ∩ g ⁻¹' s) U' := by
  refine ⟨inter_subset_left, fun x hxU' ↦ ?_⟩
  refine ((hs.2 (g x) (hmaps hxU')).preimage (hg.contMDiffAt (hU'.mem_nhds hxU'))).congr ?_
  filter_upwards [hU'.mem_nhds hxU'] with y hyU' using by simp [hyU']

/-- Zero loci of globally `C^ω` scalar functions are global manifold complex-analytic sets. -/
theorem ContMDiff.isMComplexAnalyticSet_setOf_eq_zero {f : M → ℂ}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) : IsMComplexAnalyticSet E {y | f y = 0} :=
  fun x ↦ (mComplexAnalyticAt_model_iff.2
    (AnalyticAt.complexAnalyticAt_setOf_eq_zero analyticAt_id)).preimage (hf x)
end Charted

/-- Every subset complex-analytic in `U ⊆ E` is relatively closed in `U`. -/
theorem IsComplexAnalyticSetIn.closure_inter_eq {s U : Set E} (hs : IsComplexAnalyticSetIn s U) :
    closure s ∩ U = s := (isMComplexAnalyticSetIn_model_iff.2 hs).closure_inter_eq

theorem isComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem {s U : Set E} :
    IsComplexAnalyticSetIn s U ↔ closure s ∩ U = s ∧ ∀ x ∈ s, ComplexAnalyticAt s x := by
  simpa [isMComplexAnalyticSetIn_model_iff] using
    isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem (E := E) (s := s) (U := U)

/-- If `s` is complex-analytic in an open set `U ⊆ E`, then `U \ s` is open in `E`. -/
theorem IsComplexAnalyticSetIn.isOpen_sdiff {s U : Set E} (hs : IsComplexAnalyticSetIn s U)
    (hU : IsOpen U) : IsOpen (U \ s) := (isMComplexAnalyticSetIn_model_iff.2 hs).isOpen_sdiff hU

/-- Every global complex-analytic subset of `E` is closed in `E`. -/
theorem IsComplexAnalyticSet.isClosed {s : Set E} (hs : IsComplexAnalyticSet s) : IsClosed s :=
  (isMComplexAnalyticSet_model_iff.2 hs).isClosed

theorem isComplexAnalyticSet_iff_isClosed_and_forall_mem {s : Set E} :
    IsComplexAnalyticSet s ↔ IsClosed s ∧ ∀ x ∈ s, ComplexAnalyticAt s x := by
  simpa [isMComplexAnalyticSet_model_iff] using
    isMComplexAnalyticSet_iff_isClosed_and_forall_mem (E := E) (s := s)

/-- Locally finite unions preserve global complex-analyticity in `E`. -/
theorem LocallyFinite.isComplexAnalyticSet_iUnion {ι : Type*} {s : ι → Set E}
    (hfin : LocallyFinite s) (hs : ∀ i, IsComplexAnalyticSet (s i)) :
    IsComplexAnalyticSet (⋃ i, s i) :=
  isMComplexAnalyticSet_model_iff.1 <|
    LocallyFinite.isMComplexAnalyticSet_iUnion hfin fun i ↦ isMComplexAnalyticSet_model_iff.2 (hs i)

end Manifold

/-! ### Complex-analytic submanifolds and pure-dimensional subsets -/

section PureDim

/-- The *`k`-dimensional regular locus* `Regₖ(s, U)` of `s ⊆ U ⊆ M` consists of the points `x ∈ s`
admitting an open neighborhood `W ⊆ U` in `M` on which `s ∩ W` is a `k`-dimensional
complex-analytic submanifold. -/
def complexAnalyticRegLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (e : E ≃L[ℂ] Fin n → ℂ) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) (s U : Set M) : Set M :=
  {x ∈ s | ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsMAnalyticSubmanifold 𝓘(ℂ, E) e k (s ∩ W)}

/-- A subset `s` is a *pure `k`-dimensional complex-analytic subset of `U ⊆ M`* if `s` is a
complex-analytic subset of `U` and its `k`-dimensional regular locus is dense in `s`. -/
def IsPureDimComplexAnalyticSetIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (e : E ≃L[ℂ] Fin n → ℂ) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) (s U : Set M) : Prop :=
  IsMComplexAnalyticSetIn E s U ∧ s ⊆ closure (complexAnalyticRegLocus e k s U)

/-- A subset `s ⊆ M` is a *global pure `k`-dimensional complex-analytic set* if it is a pure
`k`-dimensional complex-analytic subset of `univ`. -/
def IsPureDimComplexAnalyticSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (e : E ≃L[ℂ] Fin n → ℂ) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) (s : Set M) : Prop := IsPureDimComplexAnalyticSetIn e k s univ

/-- Every `k`-dimensional complex-analytic submanifold `S ⊆ ℂⁿ` is complex-analytic at each point
`x ∈ S`. -/
theorem IsAnalyticSubmanifold.complexAnalyticAt {n k : ℕ} {S : Set (Fin n → ℂ)} {x : Fin n → ℂ}
    (hS : IsAnalyticSubmanifold k S) (hx : x ∈ S) : ComplexAnalyticAt S x := by
  obtain ⟨c, hxc, hc⟩ := hS.exists_isAnalyticChart x hx
  refine ⟨c.source, c.open_source.mem_nhds hxc, n,
    fun i ↦ if k ≤ i.val then fun y ↦ c y i else fun _ ↦ 0, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact fun y hy ↦ ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n ↦ ℂ) i).analyticAt (c y)).comp (hc.analyticOnNhd y hy)
    · exact analyticOnNhd_const
  · ext y; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hyS, hys⟩ ↦ ⟨fun i ↦ ?_, hys⟩, fun ⟨hzero, hys⟩ ↦ ⟨(hc.mem_iff hys).2
      fun i hi ↦ by simpa [hi] using hzero i, hys⟩⟩
    split_ifs with hi
    · exact (hc.mem_iff hys).1 hyS i hi
    · rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n n' k : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem complexAnalyticRegLocus_def (e : E ≃L[ℂ] Fin n → ℂ) (k : ℕ) (s U : Set M) :
    complexAnalyticRegLocus e k s U =
      {x ∈ s | ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsMAnalyticSubmanifold 𝓘(ℂ, E) e k (s ∩ W)} := by
  ext x; rfl

@[grind =] theorem mem_complexAnalyticRegLocus_iff {e : E ≃L[ℂ] Fin n → ℂ} {s U : Set M}
    {x : M} : x ∈ complexAnalyticRegLocus e k s U ↔
      x ∈ s ∧ ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsMAnalyticSubmanifold 𝓘(ℂ, E) e k (s ∩ W) := Iff.rfl

@[simp, grind =] theorem isPureDimComplexAnalyticSetIn_iff {e : E ≃L[ℂ] Fin n → ℂ} {s U : Set M} :
    IsPureDimComplexAnalyticSetIn e k s U ↔
      IsMComplexAnalyticSetIn E s U ∧ s ⊆ closure (complexAnalyticRegLocus e k s U) := Iff.rfl

theorem isPureDimComplexAnalyticSet_def {e : E ≃L[ℂ] Fin n → ℂ} {s : Set M} :
    IsPureDimComplexAnalyticSet e k s ↔ IsPureDimComplexAnalyticSetIn e k s univ := Iff.rfl

/-- The `k`-dimensional regular locus of `s` in `U` is contained in `s`. -/
theorem complexAnalyticRegLocus_subset (e : E ≃L[ℂ] Fin n → ℂ) (k : ℕ) (s U : Set M) :
    complexAnalyticRegLocus e k s U ⊆ s := fun _ hx ↦ hx.1

/-- Every `k`-dimensional complex-analytic submanifold `s ⊆ M` is manifold complex-analytic at
every point `x ∈ s`. -/
theorem IsMAnalyticSubmanifold.mComplexAnalyticAt {e : E ≃L[ℂ] Fin n → ℂ} {s : Set M} {x : M}
    (hs : IsMAnalyticSubmanifold 𝓘(ℂ, E) e k s) (hx : x ∈ s) : MComplexAnalyticAt E s x := by
  have hximg : e (extChartAt 𝓘(ℂ, E) x x) ∈
      (e ∘ extChartAt 𝓘(ℂ, E) x) '' (s ∩ (extChartAt 𝓘(ℂ, E) x).source) :=
    ⟨x, ⟨hx, mem_extChartAt_source x⟩, rfl⟩
  have hsub := (IsAnalyticSubmanifold.complexAnalyticAt (hs.image_extChartAt hx) hximg).preimage
    (e.analyticAt (extChartAt 𝓘(ℂ, E) x x))
  refine mComplexAnalyticAt_def.2 (hsub.congr ?_)
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) x] with y hy
  simp only [mem_preimage, mem_image, comp_apply, e.injective.eq_iff]
  refine ⟨?_, fun hys ↦ ⟨(extChartAt 𝓘(ℂ, E) x).symm y,
    ⟨hys, (extChartAt 𝓘(ℂ, E) x).map_target hy⟩, (extChartAt 𝓘(ℂ, E) x).right_inv hy⟩⟩
  rintro ⟨z, ⟨hzs, hzsrc⟩, rfl⟩; simpa only [(extChartAt 𝓘(ℂ, E) x).left_inv hzsrc] using hzs

/-- Every `k`-dimensional complex-analytic submanifold `s` in an open set `U ⊆ M` satisfying
`closure s ∩ U = s` is a pure `k`-dimensional complex-analytic subset of `U`. -/
theorem IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn {e : E ≃L[ℂ] Fin n → ℂ} {s U : Set M}
    (hs : IsMAnalyticSubmanifold 𝓘(ℂ, E) e k s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hcl : closure s ∩ U = s) : IsPureDimComplexAnalyticSetIn e k s U :=
  ⟨isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem.2
    ⟨hcl, fun _ hx ↦ IsMAnalyticSubmanifold.mComplexAnalyticAt hs hx⟩,
    fun _ hx ↦ subset_closure ⟨hx, U, hU, hsU hx, Subset.rfl, by rwa [inter_eq_left.2 hsU]⟩⟩

/-- Every closed `k`-dimensional complex-analytic submanifold of `M` is pure `k`-dimensional. -/
theorem IsMAnalyticSubmanifold.isPureDimComplexAnalyticSet {e : E ≃L[ℂ] Fin n → ℂ} {s : Set M}
    (hs : IsMAnalyticSubmanifold 𝓘(ℂ, E) e k s) (hcl : IsClosed s) :
    IsPureDimComplexAnalyticSet e k s :=
  IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn hs isOpen_univ (subset_univ s)
    (by rw [inter_univ, hcl.closure_eq])

/-- The empty set is a pure `k`-dimensional complex-analytic subset of any `U ⊆ M`. -/
theorem isPureDimComplexAnalyticSetIn_empty (e : E ≃L[ℂ] Fin n → ℂ) (k : ℕ) (U : Set M) :
    IsPureDimComplexAnalyticSetIn e k (∅ : Set M) U :=
  ⟨isMComplexAnalyticSetIn_empty U, empty_subset _⟩

/-- The `k`-dimensional regular locus is independent of `e : E ≃L[ℂ] Fin n → ℂ`. -/
theorem complexAnalyticRegLocus_eq_of_continuousLinearEquiv (e : E ≃L[ℂ] Fin n → ℂ)
    (e' : E ≃L[ℂ] Fin n' → ℂ) (k : ℕ) (s U : Set M) :
    complexAnalyticRegLocus e k s U = complexAnalyticRegLocus e' k s U := by
  ext x; simp only [mem_complexAnalyticRegLocus_iff,
    isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e e']

/-- Pure `k`-dimensionality in `U` is invariant under changing `e : E ≃L[ℂ] Fin n → ℂ`. -/
theorem IsPureDimComplexAnalyticSetIn.of_continuousLinearEquiv {e : E ≃L[ℂ] Fin n → ℂ}
    {s U : Set M} (hs : IsPureDimComplexAnalyticSetIn e k s U) (e' : E ≃L[ℂ] Fin n' → ℂ) :
    IsPureDimComplexAnalyticSetIn e' k s U :=
  ⟨hs.1, complexAnalyticRegLocus_eq_of_continuousLinearEquiv e e' k s U ▸ hs.2⟩

/-- Global pure `k`-dimensionality is invariant under changing `e : E ≃L[ℂ] Fin n → ℂ`. -/
theorem IsPureDimComplexAnalyticSet.of_continuousLinearEquiv {e : E ≃L[ℂ] Fin n → ℂ} {s : Set M}
    (hs : IsPureDimComplexAnalyticSet e k s) (e' : E ≃L[ℂ] Fin n' → ℂ) :
    IsPureDimComplexAnalyticSet e' k s :=
  IsPureDimComplexAnalyticSetIn.of_continuousLinearEquiv hs e'

/-- Restricting a pure `k`-dimensional complex-analytic subset of `U` to an open set `V ⊆ M` yields
a pure `k`-dimensional complex-analytic subset of `U ∩ V`. -/
theorem IsPureDimComplexAnalyticSetIn.inter_open {e : E ≃L[ℂ] Fin n → ℂ} {s U V : Set M}
    (hs : IsPureDimComplexAnalyticSetIn e k s U) (hV : IsOpen V) :
    IsPureDimComplexAnalyticSetIn e k (s ∩ V) (U ∩ V) := by
  refine ⟨hs.1.inter_open hV, fun x ⟨hxs, hxV⟩ ↦ ?_⟩
  have hclV : x ∈ closure (complexAnalyticRegLocus e k s U ∩ V) :=
    _root_.mem_closure_iff.2 fun O hO hxO ↦ by
      obtain ⟨y, ⟨hyO, hyV⟩, hyR⟩ :=
        _root_.mem_closure_iff.1 (hs.2 hxs) (O ∩ V) (hO.inter hV) ⟨hxO, hxV⟩
      exact ⟨y, hyO, hyR, hyV⟩
  refine closure_mono ?_ hclV; rintro y ⟨⟨hys, W, hW, hyW, hWU, hsW⟩, hyV⟩
  refine ⟨⟨hys, hyV⟩, W ∩ V, hW.inter hV, ⟨hyW, hyV⟩, inter_subset_inter_left V hWU, ?_⟩
  have heq : (s ∩ V) ∩ (W ∩ V) = (s ∩ W) ∩ V := by ext z; simp only [mem_inter_iff]; tauto
  exact heq ▸ hsW.inter hV ⟨y, ⟨hys, hyW⟩, hyV⟩

/-- Smooth-locus persistence across relative closures: if `U' ⊆ U` and `closure A ∩ U' = A`, then
`complexAnalyticRegLocus e k A U' ⊆ complexAnalyticRegLocus e k (closure A ∩ U) U`. -/
theorem complexAnalyticRegLocus_subset_closure_inter {e : E ≃L[ℂ] Fin n → ℂ} {A U' U : Set M}
    (hU'U : U' ⊆ U) (hcl : closure A ∩ U' = A) :
    complexAnalyticRegLocus e k A U' ⊆ complexAnalyticRegLocus e k (closure A ∩ U) U := by
  rintro x ⟨hxA, W, hW, hxW, hWU', hAW⟩
  refine ⟨⟨subset_closure hxA, hU'U (hWU' hxW)⟩, W, hW, hxW, hWU'.trans hU'U, ?_⟩
  have heq : (closure A ∩ U) ∩ W = A ∩ W := calc
    (closure A ∩ U) ∩ W = closure A ∩ (U ∩ W) := inter_assoc _ _ _
    _ = closure A ∩ W := by rw [inter_eq_right.2 (hWU'.trans hU'U)]
    _ = (closure A ∩ U') ∩ W := by rw [inter_assoc, inter_eq_right.2 hWU']
    _ = A ∩ W := by rw [hcl]
  rwa [heq]

end PureDim

/-! ### Intrinsic chart Hausdorff nullity, product bounds, and intersection dichotomy -/

section HausdorffAndDichotomy

/-- A subset `s ⊆ M` of a space charted on a normed space `E` is *chart `d`-Hausdorff null* if for
every `x ∈ M`, `(chartAt E x) '' (s ∩ (chartAt E x).source)` has `d`-dimensional Borel Hausdorff
measure zero in `E`. -/
def IsChartHausdorffNull (E : Type*) [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (d : ℝ) (s : Set M) : Prop :=
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  ∀ x : M, μH[d] ((chartAt E x) '' (s ∩ (chartAt E x).source)) = 0

/-- Unfolding `IsChartHausdorffNull` with any Borel measurable space structure on `E`. -/
theorem isChartHausdorffNull_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {d : ℝ} {s : Set M} : IsChartHausdorffNull E d s ↔
      ∀ x : M, μH[d] ((chartAt E x) '' (s ∩ (chartAt E x).source)) = 0 := by borelize E; rfl

/-- On the model space `M = E`, `IsChartHausdorffNull E d s` coincides with `μH[d] s = 0`. -/
@[simp, grind =] theorem isChartHausdorffNull_model_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {d : ℝ} {s : Set E} :
    IsChartHausdorffNull E d s ↔ μH[d] s = 0 := by
  rw [isChartHausdorffNull_def]; simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_source,
    inter_univ, OpenPartialHomeomorph.refl_apply, id_eq, image_id']
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

section ChartHausdorffBasic

variable {E : Type*} [NormedAddCommGroup E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {d : ℝ}

/-- Chart `d`-Hausdorff nullity is hereditary under taking subsets. -/
theorem IsChartHausdorffNull.mono {s t : Set M} (hst : s ⊆ t) (ht : IsChartHausdorffNull E d t) :
    IsChartHausdorffNull E d s := by
  borelize E; rw [isChartHausdorffNull_def] at ht ⊢
  exact fun x ↦ measure_mono_null (image_mono (inter_subset_inter_left _ hst)) (ht x)

@[simp] theorem isChartHausdorffNull_empty : IsChartHausdorffNull E d (∅ : Set M) := by
  borelize E; simp [isChartHausdorffNull_def]

/-- Finite unions preserve chart `d`-Hausdorff nullity. -/
theorem IsChartHausdorffNull.union {s t : Set M} (hs : IsChartHausdorffNull E d s)
    (ht : IsChartHausdorffNull E d t) : IsChartHausdorffNull E d (s ∪ t) := by
  borelize E; rw [isChartHausdorffNull_def] at hs ht ⊢
  intro x; rw [union_inter_distrib_right, image_union]; exact measure_union_null (hs x) (ht x)

/-- Countable unions preserve chart `d`-Hausdorff nullity. -/
theorem isChartHausdorffNull_iUnion {ι : Sort*} [Countable ι] {s : ι → Set M}
    (hs : ∀ i, IsChartHausdorffNull E d (s i)) : IsChartHausdorffNull E d (⋃ i, s i) := by
  borelize E; simp_rw [isChartHausdorffNull_def] at hs ⊢
  intro x; rw [iUnion_inter, image_iUnion]; exact measure_iUnion_null fun i ↦ hs i x

@[simp] theorem isChartHausdorffNull_zero_iff {s : Set M} : IsChartHausdorffNull E 0 s ↔ s = ∅ := by
  borelize E
  refine ⟨fun hs ↦ eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_,
    fun h ↦ h ▸ isChartHausdorffNull_empty⟩
  have h0 := (isChartHausdorffNull_def.1 hs) x
  exact not_le_of_gt zero_lt_one (h0 ▸ one_le_hausdorffMeasure_zero_of_nonempty
    (⟨chartAt E x x, x, ⟨hx, mem_chart_source E x⟩, rfl⟩ :
      ((chartAt E x) '' (s ∩ (chartAt E x).source)).Nonempty))

/-- On a second-countable charted space, chart `d`-Hausdorff nullity is local on `s`. -/
theorem isChartHausdorffNull_of_forall_exists_nhds [SecondCountableTopology M] {s : Set M}
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsChartHausdorffNull E d (s ∩ U)) :
    IsChartHausdorffNull E d s := by
  have hopen (p : s) : ∃ V, IsOpen V ∧ p.val ∈ V ∧ IsChartHausdorffNull E d (s ∩ V) := by
    obtain ⟨U, hU, hnull⟩ := hloc p.val p.property; obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hpV, hnull.mono (inter_subset_inter_right s hVU)⟩
  choose V hVo hpV hVnull using hopen
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have := hcc.to_subtype
  refine (isChartHausdorffNull_iUnion fun p : c ↦ hVnull p.val).mono fun y hys ↦ ?_
  have hyU : y ∈ ⋃ p : s, V p := mem_iUnion.2 ⟨⟨y, hys⟩, hpV ⟨y, hys⟩⟩
  rw [← hcov] at hyU; obtain ⟨p, hpc, hyp⟩ := mem_iUnion₂.1 hyU
  exact mem_iUnion.2 ⟨⟨p, hpc⟩, hys, hyp⟩
end ChartHausdorffBasic

private theorem hausdorffMeasure_image_eq_zero_of_mem_maximalAtlas {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {d : ℝ} (hd : 0 ≤ d) {s : Set M} {ψ : OpenPartialHomeomorph M E}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ, E) 1 M)
    (hcov_null : ∀ p : ψ.source, ∃ φ ∈ maximalAtlas 𝓘(ℝ, E) 1 M,
      p.val ∈ φ.source ∧ μH[d] (φ '' (s ∩ φ.source)) = 0) : μH[d] (ψ '' (s ∩ ψ.source)) = 0 := by
  choose φ hφ hpφ hφnull using hcov_null
  let pt (z : ψ.target) : ψ.source := ⟨ψ.symm z.val, ψ.map_target z.property⟩
  let T (z : ψ.target) : Set E := ψ.target ∩ ψ.symm ⁻¹' (φ (pt z)).source
  have hTo (z : ψ.target) : IsOpen (T z) :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (φ (pt z)).open_source
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable T hTo
  have hsub : ψ '' (s ∩ ψ.source) ⊆ ⋃ z ∈ c, ψ '' (s ∩ ψ.source) ∩ T z := by
    rintro w ⟨p, ⟨hps, hpψ⟩, rfl⟩
    have hmem : ψ p ∈ ⋃ z : ψ.target, T z := by
      refine mem_iUnion.2 ⟨⟨ψ p, ψ.map_source hpψ⟩, ?_⟩
      exact ⟨ψ.map_source hpψ, hpφ (pt ⟨ψ p, ψ.map_source hpψ⟩)⟩
    rw [← hcov] at hmem; obtain ⟨z, hzc, hwz⟩ := mem_iUnion₂.1 hmem
    apply mem_biUnion hzc; exact ⟨⟨p, ⟨hps, hpψ⟩, rfl⟩, hwz⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hcc).2 fun z _ ↦ ?_)
  let α := φ (pt z); let c_trans := (𝓘(ℝ, E)).extendCoordChange α ψ
  have hcdiff : DifferentiableOn ℝ c_trans c_trans.source :=
    ((𝓘(ℝ, E)).contDiffOn_extendCoordChange (hφ (pt z)) hψ).differentiableOn one_ne_zero
  have himg_sub : ψ '' (s ∩ ψ.source) ∩ T z ⊆
      c_trans '' (α '' (s ∩ α.source) ∩ c_trans.source) := by
    rintro w ⟨⟨p, ⟨hps, hpψ⟩, rfl⟩, _, hpα⟩
    have hpα' : p ∈ α.source := by simpa [α, pt, ψ.left_inv hpψ] using hpα
    have hαp_src : α p ∈ c_trans.source := by
      change α.extend 𝓘(ℝ, E) p ∈ c_trans.source
      rw [← α.extend_image_source_inter (I := 𝓘(ℝ, E)) ψ]; exact mem_image_of_mem _ ⟨hpα', hpψ⟩
    exact ⟨α p, ⟨⟨p, ⟨hps, hpα'⟩, rfl⟩, hαp_src⟩,
      by simp [c_trans, ModelWithCorners.extendCoordChange, α.left_inv hpα']⟩
  exact measure_mono_null himg_sub ((hcdiff.mono inter_subset_right).hausdorffMeasure_image_eq_zero
    hd (measure_mono_null inter_subset_left (hφnull (pt z))))

theorem isChartHausdorffNull_iff_forall_mem_maximalAtlas {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℝ} (hd : 0 ≤ d) {s : Set M} : IsChartHausdorffNull E d s ↔
      ∀ ψ ∈ maximalAtlas 𝓘(ℝ, E) 1 M, μH[d] (ψ '' (s ∩ ψ.source)) = 0 := by
  rw [isChartHausdorffNull_def]
  refine ⟨fun hs ψ hψ ↦ hausdorffMeasure_image_eq_zero_of_mem_maximalAtlas hd hψ
    fun p ↦ ⟨chartAt E p.val, chart_mem_maximalAtlas p.val, mem_chart_source E p.val, hs p.val⟩,
    fun h x ↦ h (chartAt E x) (chart_mem_maximalAtlas x)⟩

/-- **Atlas reduction for chart Hausdorff nullity.** On a finite-dimensional real `C¹` manifold
with `d ≥ 0`, `s ⊆ M` is chart `d`-Hausdorff null iff every `ψ ∈ atlas E M` satisfies
`μH[d] (ψ '' (s ∩ ψ.source)) = 0`. -/
theorem isChartHausdorffNull_iff_forall_mem_atlas {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℝ} (hd : 0 ≤ d) {s : Set M} :
    IsChartHausdorffNull E d s ↔ ∀ ψ ∈ atlas E M, μH[d] (ψ '' (s ∩ ψ.source)) = 0 := by
  refine ⟨fun hs ψ hψ ↦ (isChartHausdorffNull_iff_forall_mem_maximalAtlas hd).1 hs ψ
    (IsManifold.subset_maximalAtlas hψ), fun h ↦ ?_⟩
  rw [isChartHausdorffNull_def]
  exact fun x ↦ hausdorffMeasure_image_eq_zero_of_mem_maximalAtlas hd (chart_mem_maximalAtlas x)
    fun p ↦ ⟨chartAt E p.val, chart_mem_maximalAtlas p.val, mem_chart_source E p.val,
      h (chartAt E p.val) (chart_mem_atlas E p.val)⟩

/-- **`C¹` image of a Hausdorff-null set.** If `Z ⊆ V ⊆ F` satisfies `μH[d] Z = 0` (`d ≥ 0`) and
`Φ : F → M` is `C¹` on `V`, then `Φ '' Z` is chart `d`-Hausdorff null in `M`. -/
theorem ContMDiffOn.isChartHausdorffNull_image_of_hausdorffMeasure_eq_zero
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {V Z : Set F} {Φ : F → M} {d : ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 Φ V) (hZV : Z ⊆ V) (hd : 0 ≤ d) (hZ : μH[d] Z = 0) :
    IsChartHausdorffNull E d (Φ '' Z) := by
  borelize E; rw [isChartHausdorffNull_def]; intro x
  let φ := chartAt E x; let Vx := V ∩ Φ ⁻¹' φ.source
  have hcomp : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) x ∘ Φ) Vx :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp (hΦ.mono inter_subset_left) fun _ h ↦ h.2
  have hcd : ContDiffOn ℝ 1 (φ ∘ Φ) Vx := by
    simpa only [contMDiffOn_iff_contDiffOn, extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, id_comp] using hcomp
  have himg : φ '' ((Φ '' Z) ∩ φ.source) ⊆ (φ ∘ Φ) '' (Z ∩ Vx) := by
    rintro w ⟨_, ⟨⟨u, huZ, rfl⟩, huφ⟩, rfl⟩; exact ⟨u, ⟨huZ, hZV huZ, huφ⟩, rfl⟩
  exact measure_mono_null himg (((hcd.differentiableOn one_ne_zero).mono inter_subset_right)
    |>.hausdorffMeasure_image_eq_zero hd (measure_mono_null inter_subset_left hZ))

/-- **Dimension-drop `C¹` image bound.** If `F` is a finite-dimensional real normed space with
`(Module.finrank ℝ F : ℝ) < d` and `Φ : F → M` is `C¹` on `V ⊆ F`, then `Φ '' V` is chart
`d`-Hausdorff null in `M`. -/
theorem ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] {V : Set F} {Φ : F → M} {d : ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 Φ V) (hd : (Module.finrank ℝ F : ℝ) < d) :
    IsChartHausdorffNull E d (Φ '' V) := by
  borelize F
  exact ContMDiffOn.isChartHausdorffNull_image_of_hausdorffMeasure_eq_zero hΦ Subset.rfl
    ((Nat.cast_nonneg _).trans hd.le) (by simp [Real.hausdorffMeasure_of_finrank_lt hd])

private theorem hausdorffMeasure_prod_Icc_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} (hd : 0 ≤ d) {K : Set X} (hK : μH[d] K = 0)
    {L : ℝ} (hL : 0 < L) : μH[d + 1] (K ×ˢ Icc (-L) L) = 0 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hKe : K = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦
      not_le_of_gt zero_lt_one (hK ▸ one_le_hausdorffMeasure_zero_of_nonempty ⟨x, hx⟩)
    simp [hKe]
  have hcover_step (n : ℕ) : ∃ (ι : Type _) (_ : Countable ι) (u : ι → Set (X × ℝ)),
      (∀ i, ediam (u i) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ))) ∧ K ×ˢ Icc (-L) L ⊆ ⋃ i, u i ∧
      (∑' i, ediam (u i) ^ (d + 1)) ≤ ENNReal.ofReal (2 * L + 1) * (2 / (n + 1 : ℝ≥0∞)) := by
    set δ : ℝ := 1 / (n + 1 : ℝ); have hδ : 0 < δ := Nat.one_div_pos_of_nat
    have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    set ε : ℝ≥0∞ := 1 / (n + 1 : ℝ≥0∞); have hε : 0 < ε := by simp [ε]
    have hinf :
        (⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ j, t j) (_ : ∀ j, ediam (t j) ≤ ENNReal.ofReal (δ / 2)),
          ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ d) < ε := by
      refine lt_of_le_of_lt ?_ (hK ▸ hε); rw [hausdorffMeasure_apply]
      exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ j, t j)
        (_ : ∀ j, ediam (t j) ≤ r), ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ d)
        (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ))
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hinf; obtain ⟨hKcov, ht⟩ := iInf_lt_iff.1 ht
    obtain ⟨htdiam, htsum⟩ := iInf_lt_iff.1 ht
    obtain ⟨η, hη0, hηsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
    let pad (j : ℕ) : ℝ := min (δ / 2) ((η j : ℝ) ^ d⁻¹)
    have hpad_pos (j : ℕ) : 0 < pad j :=
      lt_min (half_pos hδ) (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hη0 j)) _)
    let s (j : ℕ) : ℝ := max (ediam (t j)).toReal (pad j)
    have hs_pos (j : ℕ) : 0 < s j := (hpad_pos j).trans_le (le_max_right _ _)
    have hfin_j (j : ℕ) : ediam (t j) ≠ ⊤ := ((htdiam j).trans_lt ENNReal.ofReal_lt_top).ne
    have hs_le (j : ℕ) : s j ≤ δ / 2 :=
      max_le (ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le (htdiam j)) (min_le_left _ _)
    have hdiam_le_s (j : ℕ) : ediam (t j) ≤ ENNReal.ofReal (s j) :=
      (ENNReal.ofReal_toReal (hfin_j j)).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hs_rpow (j : ℕ) :
        ENNReal.ofReal (s j) ^ d ≤ (⨆ _ : (t j).Nonempty, ediam (t j) ^ d) + (η j : ℝ≥0∞) := by
      rcases le_total (ediam (t j)).toReal (pad j) with hle | hle
      · rw [show s j = pad j from max_eq_right hle]; refine le_trans ?_ le_add_self
        calc ENNReal.ofReal (pad j) ^ d ≤ ENNReal.ofReal ((η j : ℝ) ^ d⁻¹) ^ d :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hd_pos.le
          _ = ENNReal.ofReal (((η j : ℝ) ^ d⁻¹) ^ d) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le
          _ = (η j : ℝ≥0∞) := by
              rw [← Real.rpow_mul (NNReal.coe_nonneg _), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one,
                ENNReal.ofReal_coe_nnreal]
      · rw [show s j = (ediam (t j)).toReal from max_eq_left hle, ENNReal.ofReal_toReal (hfin_j j)]
        have hpos_ed : 0 < ediam (t j) := by
          by_contra! h0
          linarith [hpad_pos j, show (ediam (t j)).toReal = 0 by simp [nonpos_iff_eq_zero.1 h0]]
        obtain ⟨x, hx, -⟩ := ediam_pos_iff.1 hpos_ed; rw [ciSup_pos ⟨x, hx⟩]; exact le_self_add
    let N (j : ℕ) : ℕ := ⌊(2 * L) / s j⌋₊ + 1
    let u (idx : Σ j : ℕ, Fin (N j)) : Set (X × ℝ) :=
      t idx.1 ×ˢ Icc (-L + idx.2.val * s idx.1) (-L + (idx.2.val + 1 : ℝ) * s idx.1)
    have hu_diam (idx : Σ j : ℕ, Fin (N j)) : ediam (u idx) ≤ ENNReal.ofReal (s idx.1) := by
      rcases idx with ⟨j, k⟩
      refine ediam_le fun ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ ↦ max_le
        ((edist_le_ediam_of_mem hp₁.1 hp₂.1).trans (hdiam_le_s j)) ?_
      refine (edist_le_ediam_of_mem hp₁.2 hp₂.2).trans ?_
      rw [Real.ediam_Icc]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    refine ⟨Σ j : ℕ, Fin (N j), inferInstance, u,
      fun idx ↦ (hu_diam idx).trans (ENNReal.ofReal_le_ofReal ((hs_le idx.1).trans (by linarith))),
      ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hxK, hyL⟩; obtain ⟨j, hxj⟩ := mem_iUnion.1 (hKcov hxK)
      let k₀ : ℕ := ⌊(y + L) / s j⌋₊
      have hk₀_lt : k₀ < N j := Nat.lt_succ_of_le (Nat.floor_mono
        ((div_le_div_iff_of_pos_right (hs_pos j)).2 (by linarith [hyL.2])))
      refine mem_iUnion.2 ⟨⟨j, ⟨k₀, hk₀_lt⟩⟩, hxj, ?_, ?_⟩
      · have hfl : (k₀ : ℝ) * s j ≤ y + L := (le_div_iff₀ (hs_pos j)).1
          (Nat.floor_le (div_nonneg (by linarith [hyL.1]) (hs_pos j).le))
        change -L + (k₀ : ℝ) * s j ≤ y; linarith
      · have hfl : y + L < ((k₀ : ℝ) + 1) * s j :=
          (div_lt_iff₀ (hs_pos j)).1 (Nat.lt_floor_add_one ((y + L) / s j))
        change y ≤ -L + ((k₀ : ℝ) + 1) * s j; linarith
    · rw [_root_.tsum_sigma']
      have hinner (j : ℕ) : (∑' k : Fin (N j), ediam (u ⟨j, k⟩) ^ (d + 1)) ≤
          ENNReal.ofReal (2 * L + 1) * ENNReal.ofReal (s j) ^ d := by
        rw [tsum_fintype]
        calc (∑ k : Fin (N j), ediam (u ⟨j, k⟩) ^ (d + 1))
            ≤ ∑ _k : Fin (N j), ENNReal.ofReal (s j) ^ (d + 1) :=
              Finset.sum_le_sum fun k _ ↦ ENNReal.rpow_le_rpow (hu_diam ⟨j, k⟩) (by linarith)
          _ = ((N j : ℝ≥0∞) * ENNReal.ofReal (s j)) * ENNReal.ofReal (s j) ^ d := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hs0 : ENNReal.ofReal (s j) ≠ 0 := (ENNReal.ofReal_pos.2 (hs_pos j)).ne'
              rw [ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top, ENNReal.rpow_one,
                mul_comm (ENNReal.ofReal (s j) ^ d), mul_assoc]
          _ ≤ ENNReal.ofReal (2 * L + 1) * ENNReal.ofReal (s j) ^ d := by
              gcongr
              have hfl_le : (⌊2 * L / s j⌋₊ : ℝ) ≤ 2 * L / s j :=
                Nat.floor_le (div_nonneg (mul_nonneg zero_le_two hL.le) (hs_pos j).le)
              have hN_le : (N j : ℝ) ≤ 2 * L / s j + 1 := by dsimp only [N]; push_cast; linarith
              have hNs : (N j : ℝ) * s j ≤ 2 * L + 1 := by
                have h1 := mul_le_mul_of_nonneg_right hN_le (hs_pos j).le
                rw [add_mul, div_mul_cancel₀ _ (hs_pos j).ne', one_mul] at h1; linarith [hs_le j]
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              exact ENNReal.ofReal_le_ofReal hNs
      calc (∑' j : ℕ, ∑' k : Fin (N j), ediam (u ⟨j, k⟩) ^ (d + 1))
          ≤ ∑' j : ℕ, ENNReal.ofReal (2 * L + 1) * ENNReal.ofReal (s j) ^ d :=
            _root_.tsum_le_tsum hinner
        _ = ENNReal.ofReal (2 * L + 1) * ∑' j : ℕ, ENNReal.ofReal (s j) ^ d := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (2 * L + 1) *
              ((∑' j : ℕ, ⨆ _ : (t j).Nonempty, ediam (t j) ^ d) + ∑' j : ℕ, (η j : ℝ≥0∞)) := by
            rw [← _root_.tsum_add]; gcongr with j; exact hs_rpow j
        _ ≤ ENNReal.ofReal (2 * L + 1) * (ε + ε) := by gcongr
        _ = ENNReal.ofReal (2 * L + 1) * (2 / (n + 1 : ℝ≥0∞)) := by
            congr 1; simp [ε, div_eq_mul_inv, two_mul]
  choose ι hι u hu_diam hu_cov hu_sum using hcover_step
  have : ∀ n, Countable (ι n) := hι
  have hr0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim0 :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * L + 1) * (2 / (n + 1 : ℝ≥0∞))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 2 / (n + 1 : ℝ≥0∞)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using ENNReal.Tendsto.const_mul hinv (Or.inr ENNReal.ofReal_ne_top)
  refine nonpos_iff_eq_zero.1 <| (hausdorffMeasure_le_liminf_tsum (d + 1) _ _ hr0 u
    (Eventually.of_forall hu_diam) (Eventually.of_forall hu_cov)).trans <|
    (liminf_le_liminf (Eventually.of_forall hu_sum)).trans_eq hlim0.liminf_eq

private theorem hausdorffMeasure_prod_real_univ_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} (hd : 0 ≤ d) {K : Set X} (hK : μH[d] K = 0) :
    μH[d + 1] (K ×ˢ (univ : Set ℝ)) = 0 := by
  have hcov : K ×ˢ (univ : Set ℝ) ⊆ ⋃ R : ℕ, K ×ˢ Icc (-(R + 1 : ℝ)) (R + 1) := by
    rintro ⟨x, y⟩ ⟨hx, -⟩; obtain ⟨R, hR⟩ := exists_nat_ge |y|
    exact mem_iUnion.2 ⟨R, hx, (abs_le.1 (hR.trans (by linarith))).1,
      (abs_le.1 (hR.trans (by linarith))).2⟩
  exact measure_mono_null hcov (measure_iUnion_null fun _ ↦
    hausdorffMeasure_prod_Icc_eq_zero hd hK (by positivity))

private theorem hausdorffMeasure_prod_fin_univ_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∀ (m : ℕ) {d : ℝ}, 0 ≤ d → ∀ {K : Set X}, μH[d] K = 0 →
      μH[d + (m : ℝ)] (K ×ˢ (univ : Set (Fin m → ℝ))) = 0
  | 0, d, hd, K, hK => by
      have hiso : Isometry (fun x : X ↦ (x, (0 : Fin 0 → ℝ))) := fun _ _ ↦ by simp [Prod.edist_eq]
      have hsub : K ×ˢ (univ : Set (Fin 0 → ℝ)) ⊆ (fun x : X ↦ (x, (0 : Fin 0 → ℝ))) '' K := by
        rintro ⟨x, _⟩ ⟨hx, -⟩; exact ⟨x, hx, Prod.ext rfl (Subsingleton.elim _ _)⟩
      simpa using measure_mono_null hsub ((hiso.hausdorffMeasure_image (Or.inl hd) K).trans hK)
  | m + 1, d, hd, K, hK => by
      have ih := hausdorffMeasure_prod_fin_univ_eq_zero m hd hK
      have hstep := hausdorffMeasure_prod_real_univ_eq_zero (by positivity : 0 ≤ d + (m : ℝ)) ih
      let Φ : (X × (Fin m → ℝ)) × ℝ → X × (Fin (m + 1) → ℝ) := fun ⟨⟨x, v⟩, t⟩ ↦ (x, Fin.snoc v t)
      have hlip : LipschitzWith 1 Φ := LipschitzWith.mk_one fun ⟨⟨x₁, v₁⟩, t₁⟩ ⟨⟨x₂, v₂⟩, t₂⟩ ↦ by
        simp only [Φ, Prod.dist_eq, max_assoc]
        refine max_le (le_max_left _ _) ((dist_pi_le_iff (by positivity)).2 fun i ↦ ?_)
        refine i.lastCases ?_ fun j ↦ ?_
        · simp only [Fin.snoc_last]; exact (le_max_right _ _).trans (le_max_right _ _)
        · simpa using ((dist_le_pi_dist v₁ v₂ j).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hsub : K ×ˢ (univ : Set (Fin (m + 1) → ℝ)) ⊆
          Φ '' ((K ×ˢ (univ : Set (Fin m → ℝ))) ×ˢ (univ : Set ℝ)) := fun ⟨x, w⟩ ⟨hx, _⟩ ↦
        ⟨((x, Fin.init w), w (Fin.last m)), ⟨⟨hx, trivial⟩, trivial⟩,
          Prod.ext rfl (Fin.snoc_init_self w)⟩
      rw [show d + ((m + 1 : ℕ) : ℝ) = d + (m : ℝ) + 1 by push_cast; ring]
      refine measure_mono_null hsub ?_
      simpa [hstep] using hlip.hausdorffMeasure_image_le (by positivity : 0 ≤ d + (m : ℝ) + 1)
        ((K ×ˢ (univ : Set (Fin m → ℝ))) ×ˢ (univ : Set ℝ))

/-- **Product Hausdorff nullity bound.** If `F₁` is a metric Borel space (in particular any real
normed space), `F₂` is a finite-dimensional real normed space, `0 ≤ d`, and `K ⊆ F₁` satisfies
`μH[d] K = 0`, then `μH[d + (Module.finrank ℝ F₂ : ℝ)] (K ×ˢ T) = 0` in `F₁ × F₂` for every subset
`T ⊆ F₂`. -/
theorem hausdorffMeasure_prod_eq_zero {F₁ F₂ : Type*} [MetricSpace F₁] [MeasurableSpace F₁]
    [BorelSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂] {d : ℝ} (hd : 0 ≤ d) {K : Set F₁} (hK : μH[d] K = 0)
    (T : Set F₂) : μH[d + (Module.finrank ℝ F₂ : ℝ)] (K ×ˢ T) = 0 := by
  let m := Module.finrank ℝ F₂
  let e₂ : (Fin m → ℝ) ≃L[ℝ] F₂ :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).symm
  let C : ℝ≥0 := ‖(e₂ : (Fin m → ℝ) →L[ℝ] F₂)‖₊
  have hC : LipschitzWith C e₂ := e₂.lipschitzWith
  let Ψ : F₁ × (Fin m → ℝ) → F₁ × F₂ := Prod.map id e₂
  have hlip : LipschitzWith (max 1 C) Ψ := LipschitzWith.of_dist_le_mul fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    simp only [Ψ, Prod.map_apply, id_eq, Prod.dist_eq, NNReal.coe_max, NNReal.coe_one]
    refine max_le ?_ ((hC.dist_le_mul y₁ y₂).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg (by positivity)))
    calc dist x₁ x₂ = 1 * dist x₁ x₂ := (one_mul _).symm
      _ ≤ max (1 : ℝ) C * max (dist x₁ x₂) (dist y₁ y₂) :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg (by positivity)
  have hsub : K ×ˢ T ⊆ Ψ '' (K ×ˢ (univ : Set (Fin m → ℝ))) := fun ⟨x, y⟩ ⟨hx, _⟩ ↦
    ⟨(x, e₂.symm y), ⟨hx, trivial⟩, Prod.ext rfl (e₂.apply_symm_apply y)⟩
  refine measure_mono_null hsub ?_
  have hbase := hausdorffMeasure_prod_fin_univ_eq_zero m hd hK
  simpa [m, hbase] using hlip.hausdorffMeasure_image_le (by positivity : 0 ≤ d + (m : ℝ))
    (K ×ˢ (univ : Set (Fin m → ℝ)))

/-- **Dense complement of a nontrivial holomorphic zero locus.** If `V ⊆ ℂᵏ` is open and
preconnected and `f : (Fin k → ℂ) → ℂ` is complex-analytic on `V` with `f z₀ ≠ 0` at some `z₀ ∈ V`,
then `V \ {z ∈ V | f z = 0}` is dense in `V`. -/
theorem AnalyticOnNhd.subset_closure_sdiff_setOf_eq_zero {k : ℕ} {V : Set (Fin k → ℂ)}
    {f : (Fin k → ℂ) → ℂ} (hV : IsOpen V) (hVconn : IsPreconnected V) (hf : AnalyticOnNhd ℂ f V)
    (hne : ∃ z₀ ∈ V, f z₀ ≠ 0) : V ⊆ closure (V \ {z ∈ V | f z = 0}) := by
  intro x hxV; by_contra hxcl; obtain ⟨z₀, hz₀V, hfz₀⟩ := hne
  have hfeq : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hV.mem_nhds hxV, isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hyV hycl
    by_contra hfy; exact hycl (subset_closure ⟨hyV, fun hyZ ↦ hfy hyZ.2⟩)
  exact hfz₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVconn hxV hfeq hz₀V)

private theorem volume_ball_setOf_eq_zero_complex {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball c r)) {w₀ : ℂ} (hw₀ : w₀ ∈ ball c r)
    (hgw₀ : g w₀ ≠ 0) : volume {w ∈ ball c r | g w = 0} = 0 := by
  have hcov : {w ∈ ball c r | g w = 0} ⊆
      ⋃ m : ℕ, {w ∈ closedBall c (r * (m / (m + 1 : ℝ))) | g w = 0} := by
    rintro w ⟨hw, hgw⟩; rw [mem_ball] at hw
    have hratio : dist w c / r < 1 := (div_lt_one hr).2 hw
    obtain ⟨m, hm⟩ := exists_nat_gt (dist w c / r / (1 - dist w c / r))
    have hm' : dist w c / r < (m : ℝ) / (m + 1 : ℝ) := by
      have hstep := (div_lt_iff₀ (sub_pos.2 hratio)).1 hm
      rw [lt_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)]; linarith
    exact mem_iUnion.2 ⟨m, by rw [mem_closedBall, mul_comm]; exact ((div_lt_iff₀ hr).1 hm').le, hgw⟩
  refine (Countable.mono hcov (countable_iUnion fun m ↦
    (hg.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball c r).isPreconnected hw₀ hgw₀
      (isCompact_closedBall c _) fun w hw ↦ ?_).countable)).measure_zero volume
  exact mem_ball.2 ((mem_closedBall.1 hw).trans_lt (mul_lt_of_lt_one_right hr
    ((div_lt_one (by positivity)).2 (by linarith))))

/-- **Lebesgue zero-locus vanishing in `ℂᵏ`.** For any connected open set `V ⊆ Fin k → ℂ` and
holomorphic `f : (Fin k → ℂ) → ℂ` not identically zero on `V`, `volume {z ∈ V | f z = 0} = 0`. -/
theorem AnalyticOnNhd.volume_setOf_eq_zero :
    ∀ {k : ℕ} {V : Set (Fin k → ℂ)} {f : (Fin k → ℂ) → ℂ},
      IsOpen V → IsPreconnected V → AnalyticOnNhd ℂ f V → (∃ z₀ ∈ V, f z₀ ≠ 0) →
      volume {z ∈ V | f z = 0} = 0
  | 0, V, f, _, _, _, ⟨z₀, _, hfz₀⟩ => by
      have hempty : {z ∈ V | f z = 0} = ∅ := eq_empty_iff_forall_notMem.2 fun z ⟨_, hfz⟩ ↦
        hfz₀ (Subsingleton.elim z₀ z ▸ hfz); rw [hempty, measure_empty]
  | k + 1, V, f, hV, hVconn, hf, hne => by
      have hdall := AnalyticOnNhd.subset_closure_sdiff_setOf_eq_zero hV hVconn hf hne
      choose! rad hrad_pos hball_sub using fun x (hx : x ∈ V) ↦ Metric.isOpen_iff.1 hV x hx
      obtain ⟨c_set, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun x : V ↦ ball x.val (rad x.val)) (fun _ ↦ isOpen_ball)
      have hZsub : {z ∈ V | f z = 0} ⊆
          ⋃ x ∈ c_set, {z ∈ ball x.val (rad x.val) | f z = 0} := fun z ⟨hzV, hfz⟩ ↦ by
        have hmem : z ∈ ⋃ x : V, ball x.val (rad x.val) :=
          mem_iUnion.2 ⟨⟨z, hzV⟩, mem_ball_self (hrad_pos z hzV)⟩
        rw [← hcov] at hmem; obtain ⟨x, hxc, hzx⟩ := mem_iUnion₂.1 hmem
        exact mem_biUnion hxc ⟨hzx, hfz⟩
      refine measure_mono_null hZsub ((measure_biUnion_null_iff hcc).2 fun x _ ↦ ?_)
      set c := x.val; set r := rad c
      have hr : 0 < r := hrad_pos c x.property; have hsubV : ball c r ⊆ V := hball_sub c x.property
      obtain ⟨p₀, hp₀_ball, _, hp₀_ne⟩ :=
        _root_.mem_closure_iff.1 (hdall x.property) _ isOpen_ball (mem_ball_self hr)
      have hp₀_nz : f p₀ ≠ 0 := fun h0 ↦ hp₀_ne ⟨hsubV hp₀_ball, h0⟩
      let Δ : Set ℂ := ball (c 0) r; let P : Set (Fin k → ℂ) := ball (Fin.tail c) r
      let e_pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0
      have hpres := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0
      let L_head : ℂ →L[ℂ] Fin (k + 1) → ℂ :=
        ContinuousLinearMap.single (R := ℂ) (φ := fun _ : Fin (k + 1) ↦ ℂ) 0
      let L_tail : (Fin k → ℂ) →L[ℂ] Fin (k + 1) → ℂ :=
        ContinuousLinearMap.pi fun i ↦ Fin.cases (0 : (Fin k → ℂ) →L[ℂ] ℂ)
          (fun j ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j) i
      have hcons_eq (w : ℂ) (z' : Fin k → ℂ) : Fin.cons w z' = L_head w + L_tail z' := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L_head, L_tail]
      have hcons_mem {w : ℂ} {z' : Fin k → ℂ} (hw : w ∈ Δ) (hz' : z' ∈ P) :
          Fin.cons w z' ∈ ball c r := by
        rw [mem_ball, dist_pi_lt_iff hr]; exact fun i ↦ Fin.cases (by simpa [Δ] using hw)
          (fun j ↦ by simpa [Fin.tail] using (dist_pi_lt_iff hr).1 (mem_ball.1 hz') j) i
      have hw₀ : p₀ 0 ∈ Δ := by simpa [Δ] using (dist_pi_lt_iff hr).1 (mem_ball.1 hp₀_ball) 0
      have hz'₀ : Fin.tail p₀ ∈ P := by
        rw [mem_ball, dist_pi_lt_iff hr]
        exact fun j ↦ by simpa [Fin.tail] using (dist_pi_lt_iff hr).1 (mem_ball.1 hp₀_ball) j.succ
      have hslice_tail : AnalyticOnNhd ℂ (fun z' ↦ f (Fin.cons (p₀ 0) z')) P := fun z' hz' ↦ by
        simp_rw [hcons_eq]; exact (hf _ (hsubV (hcons_eq (p₀ 0) z' ▸ hcons_mem hw₀ hz'))).comp
          (analyticAt_const.add (L_tail.analyticAt z'))
      have hP₀_null : volume {z' ∈ P | f (Fin.cons (p₀ 0) z') = 0} = 0 :=
        AnalyticOnNhd.volume_setOf_eq_zero isOpen_ball (convex_ball _ r).isPreconnected
          hslice_tail ⟨Fin.tail p₀, hz'₀, by rwa [Fin.cons_self_tail p₀]⟩
      let S_prod : Set (ℂ × (Fin k → ℂ)) := {q ∈ Δ ×ˢ P | f (Fin.cons q.1 q.2) = 0}
      have hS_meas : MeasurableSet S_prod := by
        have hcont : ContinuousOn (fun q : ℂ × (Fin k → ℂ) ↦ f (Fin.cons q.1 q.2)) (Δ ×ˢ P) := by
          refine hf.continuousOn.comp ?_ fun q hq ↦ hsubV (hcons_mem hq.1 hq.2)
          simp_rw [hcons_eq]; exact ((L_head.continuous.comp continuous_fst).add
            (L_tail.continuous.comp continuous_snd)).continuousOn
        have hcl_rel : S_prod = (Δ ×ˢ P) ∩ closure S_prod := by
          refine Subset.antisymm (fun q hq ↦ ⟨hq.1, subset_closure hq⟩) ?_
          rintro q ⟨hqU, hqcl⟩; refine ⟨hqU, ?_⟩; by_contra hne0
          have hnhds :=
            (hcont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hqU)).eventually
              (isClosed_singleton.isOpen_compl.mem_nhds hne0)
          obtain ⟨q', hq'nz, hq'S⟩ := mem_closure_iff_nhds.1 hqcl _ hnhds; exact hq'nz hq'S.2
        exact hcl_rel ▸ (isOpen_ball.prod isOpen_ball).measurableSet.inter
          isClosed_closure.measurableSet
      have hprod_zero : volume S_prod = 0 := by
        rw [show (volume : Measure (ℂ × (Fin k → ℂ))) = volume.prod volume from rfl,
          Measure.prod_apply_symm hS_meas,
          lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)]
        filter_upwards [compl_mem_ae_iff.2 hP₀_null] with z' hz'
        by_cases hz'P : z' ∈ P
        · have hslice_w : AnalyticOnNhd ℂ (fun w ↦ f (Fin.cons w z')) Δ := fun w hw ↦ by
            simp_rw [hcons_eq]; exact (hf _ (hsubV (hcons_eq w z' ▸ hcons_mem hw hz'P))).comp
              ((L_head.analyticAt w).add analyticAt_const)
          rw [show (fun w ↦ (w, z')) ⁻¹' S_prod = {w ∈ Δ | f (Fin.cons w z') = 0} by
            ext w; simp [S_prod, hz'P]]
          exact volume_ball_setOf_eq_zero_complex hr hslice_w hw₀ fun h0 ↦ hz' ⟨hz'P, h0⟩
        · simp [show (fun w ↦ (w, z')) ⁻¹' S_prod = ∅ by ext w; simp [S_prod, hz'P]]
      have hpre : {z ∈ ball c r | f z = 0} ⊆ e_pi ⁻¹' S_prod := fun z ⟨hzb, hfz⟩ ↦
        ⟨⟨by simpa [e_pi, Δ] using (dist_pi_lt_iff hr).1 (mem_ball.1 hzb) 0, by
          rw [mem_ball, dist_pi_lt_iff hr]; exact fun j ↦ by
            simpa [e_pi, Fin.removeNth_zero, Fin.tail] using
              (dist_pi_lt_iff hr).1 (mem_ball.1 hzb) j.succ⟩,
          by simpa [e_pi, Fin.removeNth_zero, Fin.cons_self_tail] using hfz⟩
      exact measure_mono_null hpre
        ((hpres.measure_preimage hS_meas.nullMeasurableSet).trans hprod_zero)

/-- **Holomorphic zero-locus `2k`-Hausdorff vanishing in `ℂᵏ`.** For any connected open set
`V ⊆ Fin k → ℂ` and holomorphic `f : (Fin k → ℂ) → ℂ` not identically zero on `V`, the zero locus
`{z ∈ V | f z = 0}` has `(2 * k)`-dimensional Hausdorff measure zero. -/
theorem AnalyticOnNhd.hausdorffMeasure_setOf_eq_zero {k : ℕ} {V : Set (Fin k → ℂ)}
    {f : (Fin k → ℂ) → ℂ} (hV : IsOpen V) (hVconn : IsPreconnected V) (hf : AnalyticOnNhd ℂ f V)
    (hne : ∃ z₀ ∈ V, f z₀ ≠ 0) : μH[2 * (k : ℝ)] {z ∈ V | f z = 0} = 0 := by
  have hvol := AnalyticOnNhd.volume_setOf_eq_zero hV hVconn hf hne
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfin : (Module.finrank ℝ (Fin k → ℂ) : ℝ) = 2 * (k : ℝ) := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfinC,
      smul_eq_mul, mul_comm]; push_cast; rfl
  exact hfin ▸ Measure.absolutelyContinuous_isAddHaarMeasure
    (μH[(Module.finrank ℝ (Fin k → ℂ) : ℝ)]) (volume : Measure (Fin k → ℂ)) hvol

/-- **Connected submanifold intersection dichotomy.** On a second-countable complex `C^ω` manifold
`M` modeled on `E` with `e : E ≃L[ℂ] Fin n → ℂ`, if `S ⊆ M` is a preconnected `k`-dimensional
complex-analytic submanifold and `B ⊆ M` is a global manifold complex-analytic set, then either
`S ⊆ B`, or `closure (S \ B) = closure S` and `S ∩ B` is chart `2k`-Hausdorff null in `M`. -/
theorem IsMAnalyticSubmanifold.subset_or_closure_sdiff_and_isChartHausdorffNull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n k : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {S B : Set M}
    (hS : IsMAnalyticSubmanifold 𝓘(ℂ, E) e k S) (hSconn : IsPreconnected S)
    (hB : IsMComplexAnalyticSet E B) :
    S ⊆ B ∨ (closure (S \ B) = closure S ∧ IsChartHausdorffNull E (2 * (k : ℝ)) (S ∩ B)) := by
  borelize E; have : FiniteDimensional ℂ E := e.symm.toLinearEquiv.finiteDimensional
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 (m := ω) (by simp) ‹IsManifold 𝓘(ℂ, E) ω M›
  have hlocal (p : M) (hpS : p ∈ S) :
      ∃ (Op : Set M) (u₀ : Fin k → ℂ) (r : ℝ) (α : (Fin k → ℂ) → M)
        (m : ℕ) (g : Fin m → (Fin k → ℂ) → ℂ),
        IsOpen Op ∧ p ∈ Op ∧ 0 < r ∧ α u₀ = p ∧
        ContMDiffOn 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, E) 1 α (ball u₀ r) ∧
        MapsTo α (ball u₀ r) (S ∩ Op) ∧ SurjOn α (ball u₀ r) (S ∩ Op) ∧
        (∀ i, AnalyticOnNhd ℂ (g i) (ball u₀ r)) ∧
        (∀ u ∈ ball u₀ r, α u ∈ B ↔ ∀ i, g i u = 0) := by
    set C := (chartAt E p).extendTrans 𝓘(ℂ, E) e.toHomeomorph
    have hpC : p ∈ C.source := by simp [C]
    have hC_coe : ⇑C = e ∘ extChartAt 𝓘(ℂ, E) p := by ext y; simp [C, extChartAt]
    have hS_coord : IsAnalyticSubmanifold k (C '' (S ∩ C.source)) := by
      simpa [hC_coe, C, extChartAt] using hS.image_extChartAt hpS
    obtain ⟨χ, hpχ, hχ⟩ := hS_coord.exists_isAnalyticChart (C p) ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have hBC : ComplexAnalyticAt (C.symm ⁻¹' B) (C p) := by
      have hpB : ComplexAnalyticAt ((extChartAt 𝓘(ℂ, E) p).symm ⁻¹' B) (e.symm (C p)) := by
        simpa [hC_coe] using mComplexAnalyticAt_def.1 (hB p)
      exact (show C.symm ⁻¹' B = e.symm ⁻¹' ((extChartAt 𝓘(ℂ, E) p).symm ⁻¹' B) by
        ext z; simp [C, extChartAt]) ▸ hpB.preimage (e.symm.analyticAt (C p))
    obtain ⟨W₁, hW₁o, hpW₁, m, f, hf, hBW₁⟩ := hBC.exists_isOpen
    let W₀ := W₁ ∩ C.target ∩ χ.source; have hpW₀ : C p ∈ W₀ := ⟨⟨hpW₁, C.map_source hpC⟩, hpχ⟩
    have hW₀o : IsOpen W₀ := (hW₁o.inter C.open_target).inter χ.open_source
    let u₀ : Fin k → ℂ := firstCoords ℂ n k (χ (C p))
    let Ψ : (Fin k → ℂ) → Fin n → ℂ := fun u ↦ χ.symm (firstCoords ℂ k n u)
    have hΨu₀ : Ψ u₀ = C p := hχ.symm_firstCoords_firstCoords_apply hpχ ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have hUparam_nhds : (firstCoords ℂ k n ⁻¹' χ.target) ∩ (Ψ ⁻¹' W₀) ∈ 𝓝 u₀ := by
      have h1 : firstCoords ℂ k n ⁻¹' χ.target ∈ 𝓝 u₀ :=
        (firstCoords ℂ k n).continuous.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds <| by
          rw [hχ.firstCoords_firstCoords_apply hpχ ⟨p, ⟨hpS, hpC⟩, rfl⟩]; exact χ.map_source hpχ)
      have hΨan : AnalyticAt ℂ Ψ u₀ := hχ.analyticAt_symm_firstCoords hpχ ⟨p, ⟨hpS, hpC⟩, rfl⟩
      exact inter_mem h1 (hΨan.continuousAt.preimage_mem_nhds (hW₀o.mem_nhds (hΨu₀ ▸ hpW₀)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hUparam_nhds
    let D := ball u₀ r; let π_k : (Fin n → ℂ) → Fin k → ℂ := fun y ↦ firstCoords ℂ n k (χ y)
    let V_coord := W₀ ∩ π_k ⁻¹' D; let Op := C.source ∩ C ⁻¹' V_coord
    have hV_coord : IsOpen V_coord :=
      (ContinuousOn.comp (firstCoords ℂ n k).continuous.continuousOn
        (χ.continuousOn.mono inter_subset_right) (mapsTo_univ _ _)).isOpen_inter_preimage
        hW₀o isOpen_ball
    have hOp : IsOpen Op := C.continuousOn.isOpen_inter_preimage C.open_source hV_coord
    let α : (Fin k → ℂ) → M := fun u ↦ C.symm (Ψ u)
    have hΨ_an : AnalyticOnNhd ℂ Ψ D := fun u hu ↦
      (hχ.analyticOnNhd_symm _ (hball hu).1).comp ((firstCoords ℂ k n).analyticAt u)
    have hα_smooth : ContMDiffOn 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, E) 1 α D := by
      have hE_an : AnalyticOnNhd ℝ (fun u ↦ e.symm (Ψ u)) D := fun u hu ↦
        ((e.symm.analyticAt (Ψ u)).comp (hΨ_an u hu)).restrictScalars (𝕜 := ℝ)
      have hE_mdiff : ContMDiffOn 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, E) 1 (fun u ↦ e.symm (Ψ u)) D :=
        ((hE_an.contDiffOn isOpen_ball.uniqueDiffOn).of_le le_top).contMDiffOn
      refine ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).comp hE_mdiff fun u hu ↦ ?_).congr
        fun u _ ↦ by simp [α, C, extChartAt]
      simpa [C, extChartAt] using (hball hu).2.1.2
    have hα_maps : MapsTo α D (S ∩ Op) := fun u hu ↦ by
      have hu_t : firstCoords ℂ k n u ∈ χ.target := (hball hu).1
      have hΨW₀ : Ψ u ∈ W₀ := (hball hu).2
      obtain ⟨q, ⟨hqS, hqC⟩, hqeq⟩ : Ψ u ∈ C '' (S ∩ C.source) :=
        (hχ.mem_iff hΨW₀.2).2 fun i hi ↦ by
          dsimp only [Ψ]; rw [χ.right_inv hu_t]; exact firstCoords_apply_of_le u hi
      have hαq : α u = q := by dsimp only [α]; rw [← hqeq, C.left_inv hqC]
      refine ⟨hαq ▸ hqS, C.map_target hΨW₀.1.2, ?_⟩
      change C (C.symm (Ψ u)) ∈ V_coord; rw [C.right_inv hΨW₀.1.2]; refine ⟨hΨW₀, ?_⟩
      change firstCoords ℂ n k (χ (Ψ u)) ∈ D
      simpa only [Ψ, χ.right_inv hu_t, firstCoords_firstCoords_of_le hS.le u] using hu
    have hα_surj : SurjOn α D (S ∩ Op) := fun q ⟨hqS, hqC, hqW₀, hqD⟩ ↦ ⟨π_k (C q), hqD, by
      dsimp only [α, Ψ, π_k]
      rw [hχ.symm_firstCoords_firstCoords_apply hqW₀.2 ⟨q, ⟨hqS, hqC⟩, rfl⟩, C.left_inv hqC]⟩
    refine ⟨Op, u₀, r, α, m, fun i u ↦ f i (Ψ u), hOp, ⟨hpC, hpW₀, mem_ball_self hr⟩, hr,
      by simp [α, hΨu₀, C.left_inv hpC], hα_smooth, hα_maps, hα_surj,
      fun i u hu ↦ (hf i (Ψ u) (hball hu).2.1.1).comp (hΨ_an u hu), fun u hu ↦ ?_⟩
    have hΨW₁ : Ψ u ∈ W₁ := (hball hu).2.1.1
    simpa only [α, mem_inter_iff, mem_preimage, mem_ofPred_eq, hΨW₁, and_true] using
      Set.ext_iff.1 hBW₁ (Ψ u)
  let V_sub : Set S := {x : S | ∃ O : Set M, IsOpen O ∧ x.val ∈ O ∧ S ∩ O ⊆ B}
  have hVo : IsOpen V_sub := isOpen_iff_forall_mem_open.2 fun x ⟨O, hO, hxO, hSOB⟩ ↦
    ⟨Subtype.val ⁻¹' O, fun _ hyO ↦ ⟨O, hO, hyO, hSOB⟩, isOpen_induced hO, hxO⟩
  have hVc : IsClosed V_sub := by
    rw [← closure_subset_iff_isClosed]; intro x hxcl
    obtain ⟨Op, u₀, r, α, m, g, hOp, hxp, _, _, hα_smooth, hα_maps, hα_surj, hg, hαB⟩ :=
      hlocal x.val x.property
    obtain ⟨y, hyOp, O_y, hOy, hyOy, hSOy⟩ :=
      _root_.mem_closure_iff.1 hxcl (Subtype.val ⁻¹' Op) (isOpen_induced hOp) hxp
    obtain ⟨u₁, hu₁D, hαu₁⟩ := hα_surj ⟨y.property, hyOp⟩
    have hD' : ball u₀ r ∩ α ⁻¹' O_y ∈ 𝓝 u₁ :=
      inter_mem (isOpen_ball.mem_nhds hu₁D)
        ((hα_smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hu₁D)).preimage_mem_nhds
          (hOy.mem_nhds (hαu₁ ▸ hyOy)))
    have hg_zero (i : Fin m) : EqOn (g i) 0 (ball u₀ r) :=
      (hg i).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball u₀ r).isPreconnected hu₁D
        (by filter_upwards [hD'] with u ⟨huD, huOy⟩ using
          (hαB u huD).1 (hSOy ⟨(hα_maps huD).1, huOy⟩) i)
    exact ⟨Op, hOp, hxp, fun q hq ↦ by
      obtain ⟨u, huD, rfl⟩ := hα_surj hq; exact (hαB u huD).2 fun i ↦ hg_zero i huD⟩
  by_cases hSB : S ⊆ B
  · exact Or.inl hSB
  · right
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hSconn
    have hVempty : V_sub = ∅ := (isClopen_iff.1 ⟨hVc, hVo⟩).resolve_right fun huniv ↦ hSB
      fun p hpS ↦ let ⟨_, _, hpO, hSOB⟩ : (⟨p, hpS⟩ : S) ∈ V_sub := huniv ▸ mem_univ _
        hSOB ⟨hpS, hpO⟩
    have hpt (p : M) (hpS : p ∈ S) : p ∈ closure (S \ B) ∧
        ∃ Op ∈ 𝓝 p, IsChartHausdorffNull E (2 * (k : ℝ)) ((S ∩ B) ∩ Op) := by
      obtain ⟨Op, u₀, r, α, m, g, hOp, hxp, hr, hαu₀, hα_smooth, hα_maps, hα_surj, hg, hαB⟩ :=
        hlocal p hpS
      have hnot_sub : ¬ S ∩ Op ⊆ B := fun hsub ↦ by
        have hpV : (⟨p, hpS⟩ : S) ∈ V_sub := ⟨Op, hOp, hxp, hsub⟩; rw [hVempty] at hpV; exact hpV
      have hex_nz : ∃ (i₀ : Fin m) (u₁ : Fin k → ℂ), u₁ ∈ ball u₀ r ∧ g i₀ u₁ ≠ 0 := by
        by_contra! hall; exact hnot_sub fun q hq ↦ by
          obtain ⟨u, huD, rfl⟩ := hα_surj hq; exact (hαB u huD).2 fun i ↦ hall i u huD
      obtain ⟨i₀, u₁, hu₁D, hgi₀⟩ := hex_nz
      have hdense_D := AnalyticOnNhd.subset_closure_sdiff_setOf_eq_zero isOpen_ball
        (convex_ball u₀ r).isPreconnected (hg i₀) ⟨u₁, hu₁D, hgi₀⟩
      have hnull_D := AnalyticOnNhd.hausdorffMeasure_setOf_eq_zero isOpen_ball
        (convex_ball u₀ r).isPreconnected (hg i₀) ⟨u₁, hu₁D, hgi₀⟩
      refine ⟨?_, Op, hOp.mem_nhds hxp, ?_⟩
      · rw [_root_.mem_closure_iff]; intro W hW hpW
        have hW' : ball u₀ r ∩ α ⁻¹' W ∈ 𝓝 u₀ := inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
          ((hα_smooth.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self hr))).preimage_mem_nhds
            (hW.mem_nhds (hαu₀ ▸ hpW)))
        obtain ⟨u, huW', huD, hunz⟩ := mem_closure_iff_nhds.1 (hdense_D (mem_ball_self hr)) _ hW'
        exact ⟨α u, huW'.2, (hα_maps huD).1, fun hBα ↦ hunz ⟨huD, (hαB u huD).1 hBα i₀⟩⟩
      · have hsub_img : (S ∩ B) ∩ Op ⊆ α '' {u ∈ ball u₀ r | g i₀ u = 0} := by
          rintro q ⟨⟨hqS, hqB⟩, hqOp⟩; obtain ⟨u, huD, rfl⟩ := hα_surj ⟨hqS, hqOp⟩
          exact ⟨u, ⟨huD, (hαB u huD).1 hqB i₀⟩, rfl⟩
        exact (ContMDiffOn.isChartHausdorffNull_image_of_hausdorffMeasure_eq_zero hα_smooth
          (Z := {u ∈ ball u₀ r | g i₀ u = 0}) (fun _ hu ↦ hu.1)
          (by positivity) hnull_D).mono hsub_img
    refine ⟨Subset.antisymm (closure_mono sdiff_subset)
      (closure_minimal (fun p hpS ↦ (hpt p hpS).1) isClosed_closure),
      isChartHausdorffNull_of_forall_exists_nhds fun p hpSB ↦ (hpt p hpSB.1).2⟩

end HausdorffAndDichotomy

end PaperLib.Geometry.Complex.Analytic
