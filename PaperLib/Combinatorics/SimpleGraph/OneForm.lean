module

public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Graph $1$-Forms, Discrete Exterior Differentials, and Edge $L^p$ Norms

This module develops graph $1$-forms, discrete exterior differentials, edgewise magnitudes, and
counting-measure edge $L^p$ norms on arbitrary and locally finite simple graphs `SimpleGraph V`
with vertex type `V : Type u`, proved under standard Lean axioms:

1. **Graph $1$-forms and finitely supported $1$-forms**: `SimpleGraph.oneFormSubmodule` defines
   the real submodule $A^1(G)$ of skew-symmetric functions $\alpha : V \to V \to \mathbb{R}$
   vanishing on non-adjacent vertex pairs, and `SimpleGraph.finSuppOneFormSubmodule` defines the
   submodule $A^1_0(G)$ of finitely supported graph $1$-forms.
2. **Discrete exterior differential**: `SimpleGraph.graphDiff` assigns to each vertex function
   $f : V \to \mathbb{R}$ the $1$-form $df(x, y) = f(y) - f(x)$ on adjacent pairs $\{x, y\}$ and
   $0$ otherwise, establishing skew-symmetry, membership in $A^1(G)$, and membership in $A^1_0(G)$
   when $G$ is locally finite and $f$ has finite support.
3. **Edgewise magnitude and edge $L^p$ norms**: `SimpleGraph.oneFormEdgeAbs` defines the symmetric
   undirected edge magnitude $|\alpha(\{x, y\})| = (|\alpha(x, y)| + |\alpha(y, x)|) / 2$ on
   `G.edgeSet`, and `SimpleGraph.oneFormLpNorm` defines $\|\alpha\|_p$ via `MeasureTheory.lpNorm`
   with respect to counting measure on `G.edgeSet`, establishing finite-sum evaluation for $p > 0$
   and the boundary-perimeter identity $\|d\mathbf{1}_A\|_1 = |\partial_E^G A|$ for finite vertex
   sets $A \subseteq V$ in locally finite graphs.

## Main declarations

- `SimpleGraph.oneFormSubmodule`, `SimpleGraph.oneFormSubmodule_def`,
  `SimpleGraph.mem_oneFormSubmodule`, `SimpleGraph.finSuppOneFormSubmodule`,
  `SimpleGraph.finSuppOneFormSubmodule_def`, `SimpleGraph.mem_finSuppOneFormSubmodule`.
- `SimpleGraph.graphDiff`, `SimpleGraph.graphDiff_def`, `SimpleGraph.graphDiff_eq_ite`,
  `SimpleGraph.graphDiff_of_adj`, `SimpleGraph.graphDiff_of_not_adj`, `SimpleGraph.graphDiff_skew`,
  `SimpleGraph.graphDiff_mem_oneFormSubmodule`,
  `SimpleGraph.graphDiff_mem_finSuppOneFormSubmodule`.
- `SimpleGraph.oneFormEdgeAbs`, `SimpleGraph.oneFormEdgeAbs_def`,
  `SimpleGraph.oneFormEdgeAbs_nonneg`, `SimpleGraph.oneFormEdgeAbs_mk_of_skew`,
  `SimpleGraph.oneFormEdgeAbs_graphDiff_mk`,
  `SimpleGraph.support_oneFormEdgeAbs_finite_of_mem_finSuppOneFormSubmodule`.
- `SimpleGraph.oneFormLpNorm`, `SimpleGraph.oneFormLpNorm_def`, `SimpleGraph.oneFormLpNorm_zero`,
  `SimpleGraph.oneFormLpNorm_nonneg`,
  `SimpleGraph.oneFormLpNorm_eq_sum_rpow_of_support_subset`,
  `SimpleGraph.oneFormLpNorm_one_graphDiff_indicator_eq_ncard_edgeBoundarySet`.

## References

* Yongjie Shi, Chengjie Yu, *Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev
  inequality on integer lattices*, arXiv:2511.00393 (2025) (source licensed under CC BY 4.0).
-/

universe u

public section

namespace SimpleGraph

open scoped ENNReal

section CountLpHelpers

private lemma eq_finset_sum_singleton_indicator {α : Type*} {s : Finset α} (f : α → ℝ)
    (hf : f.support ⊆ ↑s) :
    f = ∑ x ∈ s, ({x} : Set α).indicator (fun _ ↦ f x) := by
  classical
  ext y; rw [Finset.sum_apply]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single y (fun x _ hxy ↦
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm) _)
      (fun hy' ↦ False.elim (hy' hy))]
    simp
  · rw [Finset.sum_eq_zero]
    · exact Function.notMem_support.mp fun hfy ↦ hy (hf hfy)
    · intro x hx
      have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
      exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy) _

private lemma memLp_count_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} {f : α → ℝ} (hf : f.support.Finite) :
    MeasureTheory.MemLp f p MeasureTheory.Measure.count := by
  classical
  rw [eq_finset_sum_singleton_indicator f (s := hf.toFinset) (by simp)]
  refine Finset.induction_on hf.toFinset MeasureTheory.MemLp.zero fun x s hxs ih ↦ ?_
  rw [Finset.sum_insert hxs]
  refine (MeasureTheory.memLp_indicator_const p (measurableSet_singleton x).nullMeasurableSet
    (f x) (Or.inr (by rw [MeasureTheory.Measure.count_singleton]; exact ENNReal.one_ne_top))).add ih

private lemma integrable_count_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → ℝ} (hf : f.support.Finite) :
    MeasureTheory.Integrable f MeasureTheory.Measure.count :=
  MeasureTheory.memLp_one_iff_integrable.mp (memLp_count_of_support_finite hf)

private lemma integral_count_eq_sum_of_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset α} {f : α → ℝ} (hf : f.support ⊆ ↑s) :
    ∫ x, f x ∂MeasureTheory.Measure.count = ∑ x ∈ s, f x := by
  have hint : MeasureTheory.IntegrableOn f s MeasureTheory.Measure.count :=
    (integrable_count_of_support_finite (s.finite_toSet.subset hf)).integrableOn
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ Function.notMem_support.mp fun hfx ↦ hx (hf hfx)),
    MeasureTheory.setIntegral_finset s hint]
  simp

private lemma lpNorm_count_eq_sum_rpow_of_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ} (hp : 0 < p) {s : Finset α} {f : α → ℝ}
    (hf : f.support ⊆ ↑s) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count =
      (∑ x ∈ s, |f x| ^ p) ^ (1 / p) := by
  have haesm : MeasureTheory.AEStronglyMeasurable f MeasureTheory.Measure.count :=
    (memLp_count_of_support_finite (p := 1) (s.finite_toSet.subset hf)).aestronglyMeasurable
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp.le, ← one_div]
  congr 1
  have hsupp : (fun x ↦ ‖f x‖ ^ p).support ⊆ ↑s := fun x hx ↦
    hf (Function.mem_support.mpr fun hfx ↦ hx (by simp [hfx, Real.zero_rpow hp.ne']))
  simpa only [Real.norm_eq_abs] using integral_count_eq_sum_of_support_subset hsupp

private lemma lpNorm_one_indicator_one_count {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : Set α} (hA : A.Finite) :
    MeasureTheory.lpNorm (A.indicator (1 : α → ℝ)) 1 MeasureTheory.Measure.count =
      (A.ncard : ℝ) := by
  have hsupp : (A.indicator (1 : α → ℝ)).support ⊆ ↑hA.toFinset := fun x hx ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hxA; exact hx (Set.indicator_of_notMem hxA _)
  have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  rw [h1, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsupp,
    Set.ncard_eq_toFinset_card A hA]
  simp only [div_one, Real.rpow_one]
  calc
    ∑ x ∈ hA.toFinset, |A.indicator (1 : α → ℝ) x|
      = ∑ _x ∈ hA.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
          rw [Set.indicator_of_mem (hA.mem_toFinset.mp hx)]; simp
    _ = (hA.toFinset.card : ℝ) := by simp

end CountLpHelpers

section OneForms

variable {V : Type u} (G : SimpleGraph V)

/-- The real vector space $A^1(G)$ of graph $1$-forms on $G$: skew-symmetric functions
$\alpha : V \to V \to \mathbb{R}$ vanishing on non-adjacent vertex pairs. -/
@[expose]
def oneFormSubmodule : Submodule ℝ (V → V → ℝ) where
  carrier := {α | (∀ x y, α y x = -α x y) ∧ (∀ x y, ¬ G.Adj x y → α x y = 0)}
  add_mem' {α β} hα hβ :=
    ⟨fun x y ↦ by simp only [Pi.add_apply, hα.1 x y, hβ.1 x y]; ring,
      fun x y h ↦ by simp [hα.2 x y h, hβ.2 x y h]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  smul_mem' c {α} hα :=
    ⟨fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hα.1 x y]; ring,
      fun x y h ↦ by simp [hα.2 x y h]⟩

/-- Definitional expansion of `SimpleGraph.oneFormSubmodule`. -/
theorem oneFormSubmodule_def :
    (G.oneFormSubmodule : Set (V → V → ℝ)) =
      {α | (∀ x y, α y x = -α x y) ∧ (∀ x y, ¬ G.Adj x y → α x y = 0)} := rfl

/-- Membership characterization for `SimpleGraph.oneFormSubmodule`. -/
@[simp, grind =]
theorem mem_oneFormSubmodule {α : V → V → ℝ} :
    α ∈ G.oneFormSubmodule ↔
      (∀ x y, α y x = -α x y) ∧ (∀ x y, ¬ G.Adj x y → α x y = 0) := Iff.rfl

/-- The real vector space $A^1_0(G)$ of finitely supported graph $1$-forms on $G$. -/
@[expose]
def finSuppOneFormSubmodule : Submodule ℝ (V → V → ℝ) where
  carrier := {α | α ∈ G.oneFormSubmodule ∧ (Function.support (Function.uncurry α)).Finite}
  add_mem' {α β} hα hβ := by
    refine ⟨G.oneFormSubmodule.add_mem hα.1 hβ.1, (hα.2.union hβ.2).subset ?_⟩
    exact Function.support_add (Function.uncurry α) (Function.uncurry β)
  zero_mem' := ⟨G.oneFormSubmodule.zero_mem, by
    have hunc : Function.uncurry (0 : V → V → ℝ) = 0 := rfl
    simp [hunc]⟩
  smul_mem' c {α} hα :=
    ⟨G.oneFormSubmodule.smul_mem c hα.1,
      hα.2.subset (Function.support_const_smul_subset c (Function.uncurry α))⟩

/-- Definitional expansion of `SimpleGraph.finSuppOneFormSubmodule`. -/
theorem finSuppOneFormSubmodule_def :
    (G.finSuppOneFormSubmodule : Set (V → V → ℝ)) =
      {α | α ∈ G.oneFormSubmodule ∧ (Function.support (Function.uncurry α)).Finite} := rfl

/-- Membership characterization for `SimpleGraph.finSuppOneFormSubmodule`. -/
@[simp, grind =]
theorem mem_finSuppOneFormSubmodule {α : V → V → ℝ} :
    α ∈ G.finSuppOneFormSubmodule ↔
      α ∈ G.oneFormSubmodule ∧ (Function.support (Function.uncurry α)).Finite := Iff.rfl

/-- Discrete exterior differential $df(x, y) = f(y) - f(x)$ for $\{x, y\} \in E(G)$ and $0$
otherwise. -/
@[expose]
noncomputable def graphDiff (f : V → ℝ) (x y : V) : ℝ :=
  @ite ℝ (G.Adj x y) (Classical.propDecidable _) (f y - f x) 0

/-- Definitional expansion of `SimpleGraph.graphDiff`. -/
theorem graphDiff_def (f : V → ℝ) (x y : V) :
    G.graphDiff f x y = @ite ℝ (G.Adj x y) (Classical.propDecidable _) (f y - f x) 0 := rfl

/-- When adjacency is decidable, `G.graphDiff f x y` equals `if G.Adj x y then f y - f x else 0`. -/
theorem graphDiff_eq_ite [DecidableRel G.Adj] (f : V → ℝ) (x y : V) :
    G.graphDiff f x y = if G.Adj x y then f y - f x else 0 := by
  by_cases h : G.Adj x y <;> simp [graphDiff_def, h]

/-- On adjacent vertices $x \sim y$, `G.graphDiff f x y = f y - f x`. -/
@[simp]
theorem graphDiff_of_adj (f : V → ℝ) {x y : V} (h : G.Adj x y) :
    G.graphDiff f x y = f y - f x := by simp [graphDiff_def, h]

/-- On non-adjacent vertices, `G.graphDiff f x y = 0`. -/
@[simp]
theorem graphDiff_of_not_adj (f : V → ℝ) {x y : V} (h : ¬ G.Adj x y) :
    G.graphDiff f x y = 0 := by simp [graphDiff_def, h]

/-- Skew-symmetry $df(y, x) = -df(x, y)$ of `SimpleGraph.graphDiff`. -/
theorem graphDiff_skew (f : V → ℝ) (x y : V) :
    G.graphDiff f y x = -G.graphDiff f x y := by
  by_cases h : G.Adj x y
  · rw [G.graphDiff_of_adj f h, G.graphDiff_of_adj f h.symm]; ring
  · rw [G.graphDiff_of_not_adj f h, G.graphDiff_of_not_adj f (fun hyx ↦ h hyx.symm), neg_zero]

/-- For every $f : V \to \mathbb{R}$, `G.graphDiff f` belongs to $A^1(G)$. -/
theorem graphDiff_mem_oneFormSubmodule (f : V → ℝ) :
    G.graphDiff f ∈ G.oneFormSubmodule :=
  ⟨G.graphDiff_skew f, fun _ _ h ↦ G.graphDiff_of_not_adj f h⟩

/-- On a locally finite graph $G$, if $f : V \to \mathbb{R}$ has finite support, then
`G.graphDiff f` belongs to $A^1_0(G)$. -/
theorem graphDiff_mem_finSuppOneFormSubmodule [G.LocallyFinite] {f : V → ℝ}
    (hf : f.support.Finite) :
    G.graphDiff f ∈ G.finSuppOneFormSubmodule := by
  refine ⟨G.graphDiff_mem_oneFormSubmodule f, ?_⟩
  have hfin₁ : (⋃ x ∈ f.support, ({x} : Set V) ×ˢ G.neighborSet x).Finite :=
    hf.biUnion fun x _ ↦ (Set.finite_singleton x).prod (Set.toFinite (G.neighborSet x))
  have hfin₂ : (⋃ y ∈ f.support, G.neighborSet y ×ˢ ({y} : Set V)).Finite :=
    hf.biUnion fun y _ ↦ (Set.toFinite (G.neighborSet y)).prod (Set.finite_singleton y)
  refine (hfin₁.union hfin₂).subset ?_
  rintro ⟨x, y⟩ hxy
  rw [Function.mem_support, Function.uncurry_apply_pair] at hxy
  by_cases hadj : G.Adj x y
  · rw [G.graphDiff_of_adj f hadj, sub_ne_zero] at hxy
    by_cases hfx : f x = 0
    · exact Or.inr (Set.mem_biUnion (Function.mem_support.mpr fun hfy ↦ hxy (hfy.trans hfx.symm))
        ⟨hadj.symm, rfl⟩)
    · exact Or.inl (Set.mem_biUnion (Function.mem_support.mpr hfx) ⟨rfl, hadj⟩)
  · exact False.elim (hxy (G.graphDiff_of_not_adj f hadj))

/-- Edgewise magnitude of $\alpha : V \to V \to \mathbb{R}$ on an undirected edge $e \in E(G)$,
defined symmetrically by $(|\alpha(x, y)| + |\alpha(y, x)|) / 2$. -/
@[expose]
noncomputable def oneFormEdgeAbs (α : V → V → ℝ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (|α x y| + |α y x|) / 2, fun x y ↦ by ring⟩ e.val

/-- Definitional expansion of `SimpleGraph.oneFormEdgeAbs`. -/
theorem oneFormEdgeAbs_def (α : V → V → ℝ) (e : G.edgeSet) :
    G.oneFormEdgeAbs α e =
      Sym2.lift ⟨fun x y ↦ (|α x y| + |α y x|) / 2, fun x y ↦ by ring⟩ e.val := rfl

/-- Nonnegativity of `SimpleGraph.oneFormEdgeAbs`. -/
theorem oneFormEdgeAbs_nonneg (α : V → V → ℝ) (e : G.edgeSet) :
    0 ≤ G.oneFormEdgeAbs α e := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun x y _ ↦ ?_) e he
  rw [oneFormEdgeAbs_def, Sym2.lift_mk]
  positivity

/-- For any skew-symmetric $\alpha$ and $\{x, y\} \in E(G)$, `oneFormEdgeAbs` evaluates to
$|\alpha(x, y)|$. -/
theorem oneFormEdgeAbs_mk_of_skew {α : V → V → ℝ} (hskew : ∀ x y, α y x = -α x y)
    {x y : V} (h : s(x, y) ∈ G.edgeSet) :
    G.oneFormEdgeAbs α ⟨s(x, y), h⟩ = |α x y| := by
  rw [oneFormEdgeAbs_def]; simp only [Sym2.lift_mk, hskew x y, abs_neg]; ring

/-- On an edge $\{x, y\} \in E(G)$, `oneFormEdgeAbs` of `G.graphDiff f` equals $|f(y) - f(x)|$. -/
@[simp, grind =]
theorem oneFormEdgeAbs_graphDiff_mk (f : V → ℝ) {x y : V} (h : s(x, y) ∈ G.edgeSet) :
    G.oneFormEdgeAbs (G.graphDiff f) ⟨s(x, y), h⟩ = |f y - f x| := by
  rw [G.oneFormEdgeAbs_mk_of_skew (G.graphDiff_skew f) h,
    G.graphDiff_of_adj f (G.mem_edgeSet.mp h)]

/-- For any finitely supported graph $1$-form $\alpha \in A^1_0(G)$, its edgewise magnitude
`G.oneFormEdgeAbs α` has finite support in `G.edgeSet`. -/
theorem support_oneFormEdgeAbs_finite_of_mem_finSuppOneFormSubmodule {α : V → V → ℝ}
    (hα : α ∈ G.finSuppOneFormSubmodule) :
    (G.oneFormEdgeAbs α).support.Finite := by
  have hfin : ((Function.support (Function.uncurry α)).image
      (fun p : V × V ↦ s(p.1, p.2))).Finite :=
    hα.2.image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨e, he⟩ hne
  induction e using Sym2.ind with
  | _ x y =>
    rw [Function.mem_support, oneFormEdgeAbs_def, Sym2.lift_mk] at hne
    simp only [Set.mem_preimage, Set.mem_image, Function.mem_support,
      Function.uncurry_apply_pair, Prod.exists]
    by_cases hxy : α x y = 0
    · have hyx : α y x ≠ 0 := fun hyx ↦ hne (by simp [hxy, hyx])
      exact ⟨y, x, hyx, Sym2.eq_swap⟩
    · exact ⟨x, y, hxy, rfl⟩

/-- Edge $L^p$ norm $\|\alpha\|_p = (\sum_{e \in E(G)} |\alpha(e)|^p)^{1/p}$ of a bivariate
function $\alpha : V \to V \to \mathbb{R}$ on $G$, defined via `MeasureTheory.lpNorm` with respect
to counting measure on `(⊤ : MeasurableSpace ↥G.edgeSet)`. -/
@[expose]
noncomputable def oneFormLpNorm (p : ℝ) (α : V → V → ℝ) : ℝ :=
  @MeasureTheory.lpNorm ↥G.edgeSet ℝ ⊤ _ (G.oneFormEdgeAbs α) (ENNReal.ofReal p)
    (@MeasureTheory.Measure.count ↥G.edgeSet ⊤)

/-- Definitional expansion of `SimpleGraph.oneFormLpNorm`. -/
theorem oneFormLpNorm_def (p : ℝ) (α : V → V → ℝ) :
    G.oneFormLpNorm p α =
      @MeasureTheory.lpNorm ↥G.edgeSet ℝ ⊤ _ (G.oneFormEdgeAbs α) (ENNReal.ofReal p)
        (@MeasureTheory.Measure.count ↥G.edgeSet ⊤) := rfl

/-- The edge $L^p$ norm of the zero $1$-form vanishes. -/
@[simp]
theorem oneFormLpNorm_zero (p : ℝ) :
    G.oneFormLpNorm p 0 = 0 := by
  let _ : MeasurableSpace ↥G.edgeSet := ⊤
  have hzero : G.oneFormEdgeAbs 0 = 0 := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => simp [oneFormEdgeAbs_def]
  rw [oneFormLpNorm_def, hzero, MeasureTheory.lpNorm_zero]

/-- Nonnegativity of `SimpleGraph.oneFormLpNorm`. -/
theorem oneFormLpNorm_nonneg (p : ℝ) (α : V → V → ℝ) :
    0 ≤ G.oneFormLpNorm p α := by
  rw [oneFormLpNorm_def]
  exact MeasureTheory.lpNorm_nonneg

/-- Finite-sum evaluation of `SimpleGraph.oneFormLpNorm` for $p > 0$ when `G.oneFormEdgeAbs α` is
supported in $s : \mathrm{Finset}\,G.\mathrm{edgeSet}$. -/
theorem oneFormLpNorm_eq_sum_rpow_of_support_subset {p : ℝ} (hp : 0 < p)
    {s : Finset ↥G.edgeSet} {α : V → V → ℝ} (hα : (G.oneFormEdgeAbs α).support ⊆ ↑s) :
    G.oneFormLpNorm p α = (∑ e ∈ s, G.oneFormEdgeAbs α e ^ p) ^ (1 / p) := by
  let _ : MeasurableSpace ↥G.edgeSet := ⊤
  rw [oneFormLpNorm_def, lpNorm_count_eq_sum_rpow_of_support_subset hp hα]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [abs_of_nonneg (G.oneFormEdgeAbs_nonneg α e)]

/-- On any locally finite simple graph $G$, the $L^1$ norm $\|d\mathbf{1}_A\|_1$ of the discrete
exterior differential of the indicator of a finite vertex set $A \subseteq V$ equals the
edge-boundary cardinality $|\partial_E^G A|$. -/
theorem oneFormLpNorm_one_graphDiff_indicator_eq_ncard_edgeBoundarySet [G.LocallyFinite]
    {A : Set V} (hA : A.Finite) :
    G.oneFormLpNorm 1 (G.graphDiff (A.indicator (1 : V → ℝ))) =
      ((G.edgeBoundarySet A).ncard : ℝ) := by
  let _ : MeasurableSpace ↥G.edgeSet := ⊤
  let B : Set ↥G.edgeSet := {e : ↥G.edgeSet | (e : Sym2 V) ∈ G.edgeBoundarySet A}
  have hBfin : B.Finite :=
    (G.finite_edgeBoundarySet_of_finite hA).preimage Subtype.val_injective.injOn
  have heq : G.oneFormEdgeAbs (G.graphDiff (A.indicator (1 : V → ℝ))) =
      B.indicator (1 : ↥G.edgeSet → ℝ) := by
    ext ⟨e, he⟩; refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hmemB : (⟨s(u, v), huv⟩ : ↥G.edgeSet) ∈ B ↔
        (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
      simp only [B, Set.mem_ofPred_eq, mem_edgeBoundarySet_mk, G.mem_edgeSet.mp huv, true_and]
    rw [G.oneFormEdgeAbs_graphDiff_mk _ huv]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · have hnot : (⟨s(u, v), huv⟩ : ↥G.edgeSet) ∉ B := by simp [hmemB, hu, hv]
      simp [hu, hv, hnot]
    · simp [hu, hv, hmemB.mpr (Or.inl ⟨hu, hv⟩)]
    · simp [hu, hv, hmemB.mpr (Or.inr ⟨hv, hu⟩)]
    · have hnot : (⟨s(u, v), huv⟩ : ↥G.edgeSet) ∉ B := by simp [hmemB, hu, hv]
      simp [hu, hv, hnot]
  have himg : Subtype.val '' B = G.edgeBoundarySet A := by
    ext e; exact ⟨by rintro ⟨⟨_, _⟩, hB, rfl⟩; exact hB, fun hbd ↦ ⟨⟨e, hbd.1⟩, hbd, rfl⟩⟩
  rw [oneFormLpNorm_def, heq, ENNReal.ofReal_one,
    lpNorm_one_indicator_one_count hBfin,
    ← Set.ncard_image_of_injective B Subtype.val_injective, himg]

end OneForms

end SimpleGraph

end
