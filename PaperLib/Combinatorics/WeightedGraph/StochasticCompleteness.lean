/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Criticality
public import PaperLib.Combinatorics.WeightedGraph.DomainHeatKernel
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resolvent, Weak Omori–Yau, and Degree Criteria for Stochastic Completeness

This module establishes the resolvent, eigenfunction, and weak Omori–Yau maximum principle
characterizations of stochastic completeness on general locally finite weighted graphs $(X, b, m)$
without countability assumptions on $X$, derives sufficient criteria via bounded normalized vertex
degree and superharmonic Liouville properties, and proves stochastic completeness for the canonical
half-line `WeightedGraph.pathWeight` alongside finite-time explosion for an explosive half-line
weight on $\mathbb{N}$.

## Main declarations

- **Weak Omori–Yau maximum principle**: `WeightedGraph.HasWeakOmoriYau`,
  `WeightedGraph.not_hasWeakOmoriYau_iff`, `WeightedGraph.hasWeakOmoriYau_iff_sSup`.
- **Resolvent and weak Omori–Yau characterizations**:
  `WeightedGraph.isStochasticallyComplete_iff_forall_subsolution_eq_zero`,
  `WeightedGraph.isStochasticallyComplete_iff_exists_eigenfunction_eq_zero`,
  `WeightedGraph.isStochasticallyComplete_iff_forall_eigenfunction_eq_zero`,
  `WeightedGraph.isStochasticallyComplete_iff_hasWeakOmoriYau`,
  `WeightedGraph.isStochasticallyComplete_tfae`.
- **Sufficient criteria**:
  `WeightedGraph.isStochasticallyComplete_of_bdd_normWeightedDegree`,
  `WeightedGraph.isStochasticallyComplete_of_forall_superharmonic_const`.
- **Half-line benchmarks on $\mathbb{N}$**:
  `WeightedGraph.isLocallyFiniteWeight_pathWeight`,
  `WeightedGraph.connected_supportGraph_pathWeight`,
  `WeightedGraph.isStochasticallyComplete_pathWeight`,
  `WeightedGraph.natExplosiveWeight`, `WeightedGraph.isGraphWeight_natExplosiveWeight`,
  `WeightedGraph.isLocallyFiniteWeight_natExplosiveWeight`,
  `WeightedGraph.connected_supportGraph_natExplosiveWeight`,
  `WeightedGraph.not_isStochasticallyComplete_natExplosiveWeight`.

## References

- M. Keller and D. Lenz, *Dirichlet forms and stochastic completeness of graphs and subgraphs*,
  J. Reine Angew. Math. 666 (2012), 189–223.
- R. K. Wojciechowski, *Stochastic completeness of graphs*, Ph.D. thesis, CUNY, 2008.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
* Andrea Adriani, Alberto G. Setti, *The $ L^1 $-Liouville property on graphs*, arXiv:2305.01300
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace WeightedGraph
/-! ### 1. Weak Omori–Yau Maximum Principle -/

section WeakOmoriYau

variable {X : Type*}

/-- A weighted graph $(X, b, m)$ satisfies the **weak Omori–Yau maximum principle** if for every
function $f : X \to \mathbb{R}$ bounded above, every threshold $\gamma$ with
$\{x \in X : f(x) > \gamma\}$ nonempty, and every $\varepsilon > 0$, there exists $x \in X$ with
$f(x) > \gamma$ and $(\Delta_{b, m} f)(x) > -\varepsilon$. -/
@[expose] def HasWeakOmoriYau (b : X → X → ℝ) (m : X → ℝ) : Prop :=
  ∀ f : X → ℝ, BddAbove (Set.range f) →
    ∀ γ : ℝ, (∃ x, γ < f x) → ∀ ε : ℝ, 0 < ε →
      ∃ x, γ < f x ∧ -ε < weightedFormalLaplacian b m f x

lemma hasWeakOmoriYau_def (b : X → X → ℝ) (m : X → ℝ) :
    HasWeakOmoriYau b m = ∀ f : X → ℝ, BddAbove (Set.range f) →
      ∀ γ : ℝ, (∃ x, γ < f x) → ∀ ε : ℝ, 0 < ε →
        ∃ x, γ < f x ∧ -ε < weightedFormalLaplacian b m f x :=
  rfl

@[simp, grind =]
lemma hasWeakOmoriYau_iff (b : X → X → ℝ) (m : X → ℝ) :
    HasWeakOmoriYau b m ↔ ∀ f : X → ℝ, BddAbove (Set.range f) →
      ∀ γ : ℝ, (∃ x, γ < f x) → ∀ ε : ℝ, 0 < ε →
        ∃ x, γ < f x ∧ -ε < weightedFormalLaplacian b m f x :=
  Iff.rfl

/-- Negated characterization of `HasWeakOmoriYau` via a bounded-above barrier function with strictly
negative Laplacian on a nonempty superlevel set $\{x : f(x) > \gamma\}$. -/
theorem not_hasWeakOmoriYau_iff (b : X → X → ℝ) (m : X → ℝ) :
    ¬ HasWeakOmoriYau b m ↔
      ∃ f : X → ℝ, BddAbove (Set.range f) ∧
        ∃ γ : ℝ, (∃ x, γ < f x) ∧ ∃ ε > 0,
          ∀ x, γ < f x → weightedFormalLaplacian b m f x ≤ -ε := by
  rw [hasWeakOmoriYau_iff]; push Not; rfl

/-- Supremum formulation of `HasWeakOmoriYau` on a nonempty vertex set $X$: for every bounded-above
$f : X \to \mathbb{R}$ and every $\gamma < \sup_{x \in X} f(x)$, whenever
$\{(\Delta_{b, m} f)(x) : f(x) > \gamma\}$ is bounded above, its supremum is nonnegative. -/
theorem hasWeakOmoriYau_iff_sSup [Nonempty X] (b : X → X → ℝ) (m : X → ℝ) :
    HasWeakOmoriYau b m ↔
      ∀ f : X → ℝ, BddAbove (Set.range f) → ∀ γ : ℝ, γ < (⨆ x, f x) →
        BddAbove (weightedFormalLaplacian b m f '' {x | γ < f x}) →
          0 ≤ sSup (weightedFormalLaplacian b m f '' {x | γ < f x}) := by
  rw [hasWeakOmoriYau_iff]
  constructor
  · intro hOY f hf γ hγ hbdd
    obtain ⟨x₀, hx₀⟩ := (lt_ciSup_iff hf).mp hγ
    by_contra hneg
    push Not at hneg
    obtain ⟨x, hx, hlap⟩ := hOY f hf γ ⟨x₀, hx₀⟩
      (-sSup (weightedFormalLaplacian b m f '' {x | γ < f x})) (neg_pos.mpr hneg)
    rw [neg_neg] at hlap
    exact hlap.not_ge (le_csSup hbdd ⟨x, hx, rfl⟩)
  · intro hsup f hf γ hγ ε hε
    let A : Set ℝ := weightedFormalLaplacian b m f '' {x | γ < f x}
    by_cases hbdd : BddAbove A
    · have h0 : 0 ≤ sSup A := hsup f hf γ ((lt_ciSup_iff hf).mpr hγ) hbdd
      obtain ⟨x₀, hx₀⟩ := hγ
      have hne : A.Nonempty := ⟨weightedFormalLaplacian b m f x₀, x₀, hx₀, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxlap⟩ := exists_lt_of_lt_csSup hne (by linarith : -ε < sSup A)
      exact ⟨x, hx, hxlap⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxlap⟩ := not_bddAbove_iff.mp hbdd (-ε)
      exact ⟨x, hx, hxlap⟩

end WeakOmoriYau

/-! ### 2. Resolvent Survival Deficit and Characterizations of Stochastic Completeness -/

section Characterizations

variable {X : Type*} {b : X → X → ℝ}

private noncomputable def uFin (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (t : ℝ) (x : X) : ℝ :=
  ∑ y ∈ S, dirichletHeatKernel b m S t x y * m y

private noncomputable def uGlob (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∑' y, minimalHeatKernel b m t x y * m y

private lemma summable_minimalHeatKernel_mul_right (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Summable (fun y ↦ minimalHeatKernel b m t x y * m y) :=
  (summable_mul_minimalHeatKernel hb hm ht x).congr fun _ ↦ mul_comm _ _

private lemma continuous_exp_neg_mul (α : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (-α * t)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun T : ℝ ↦ Real.exp (-α * T)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).mpr tendsto_id)

private lemma uFin_nonneg (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) {t : ℝ} (ht : 0 ≤ t) (x : X) : 0 ≤ uFin b m S t x :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (dirichletHeatKernel_nonneg hb hm S ht x y) (hm y).le

private lemma uFin_le_one (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) {t : ℝ} (ht : 0 ≤ t) (x : X) : uFin b m S t x ≤ 1 := by
  simpa only [uFin, mul_comm] using sum_dirichletHeatKernel_le_one hb hm S ht x

private lemma uFin_of_notMem (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (t : ℝ)
    {x : X} (hx : x ∉ S) : uFin b m S t x = 0 :=
  Finset.sum_eq_zero fun y _ ↦ by
    rw [dirichletHeatKernel_of_notMem_left b m t hx y, zero_mul]

private lemma uFin_zero_of_mem (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) {x : X} (hx : x ∈ S) : uFin b m S 0 x = 1 := by
  classical
  dsimp only [uFin]
  have hterm : ∀ y ∈ S, dirichletHeatKernel b m S 0 x y * m y =
      if y = x then 1 else 0 := fun y _ ↦ by
    rw [dirichletHeatKernel_zero b hm]
    by_cases hyx : y = x
    · subst hyx; simp [hx, inv_mul_cancel₀ (hm y).ne']
    · simp [Ne.symm hyx, hyx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma uFin_mono (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    uFin b m S₁ t x ≤ uFin b m S₂ t x := by
  classical
  exact (Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_right (dirichletHeatKernel_mono hb hm hsub ht x y) (hm y).le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
      mul_nonneg (dirichletHeatKernel_nonneg hb hm S₂ ht x y) (hm y).le)

private lemma continuousOn_uFin (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) (x : X) :
    ContinuousOn (fun t ↦ uFin b m S t x) (Set.Ici 0) :=
  continuousOn_finsetSum S fun y _ ↦
    (continuousOn_dirichletHeatKernel hb hm S x y).mul continuousOn_const

private lemma antitoneOn_uFin (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) (x : X) :
    AntitoneOn (fun t ↦ uFin b m S t x) (Set.Ici 0) := by
  classical
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      ((continuousOn_uFin hb hm S x).mono fun r hr ↦ hs.trans hr.1)
      (f' := fun r ↦ -∑ y ∈ S, (∑ z ∈ (hfin y).toFinset with z ∉ S, b y z) *
        dirichletHeatKernel b m S r x y) ?_ ?_
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
    · intro r _
      exact (hasDerivAt_sum_dirichletHeatKernel_mul hb hfin hm S r x).hasDerivWithinAt
    · intro r hr; rw [interior_Icc] at hr; rw [neg_nonpos]
      exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Finset.sum_nonneg fun z _ ↦ hb.nonneg y z)
        (dirichletHeatKernel_nonneg hb hm S (hs.trans hr.1.le) x y)

private lemma hasDerivAt_uFin_weightedFormalLaplacian (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) (t : ℝ)
    {x : X} (hx : x ∈ S) :
    HasDerivAt (fun s ↦ uFin b m S s x) (-weightedFormalLaplacian b m (uFin b m S t) x) t := by
  have hterm : ∀ y ∈ S, HasDerivAt (fun s ↦ dirichletHeatKernel b m S s x y * m y)
      ((-weightedFormalLaplacian b m (fun z ↦ dirichletHeatKernel b m S t z y) x) * m y) t := by
    intro y _
    have hd := (hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm y hx t).mul_const (m y)
    have hfun : (fun s ↦ dirichletHeatKernel b m S s y x * m y) =
        fun s ↦ dirichletHeatKernel b m S s x y * m y := by
      ext s; rw [dirichletHeatKernel_symm hb m S s y x]
    have harg : dirichletHeatKernel b m S t y = fun z ↦ dirichletHeatKernel b m S t z y := by
      ext z; exact dirichletHeatKernel_symm hb m S t y z
    rwa [hfun, harg] at hd
  have hsum : HasDerivAt (fun s ↦ uFin b m S s x)
      (∑ y ∈ S,
        (-weightedFormalLaplacian b m (fun z ↦ dirichletHeatKernel b m S t z y) x) * m y) t := by
    simpa only [uFin, Finset.sum_fn] using HasDerivAt.sum hterm
  refine hsum.congr_deriv ?_
  have hu_eq : uFin b m S t = fun z ↦ ∑ y ∈ S, dirichletHeatKernel b m S t z y * m y := rfl
  rw [hu_eq, weightedFormalLaplacian_sum hb hfin m S, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsmul : (fun z ↦ dirichletHeatKernel b m S t z y * m y) =
      m y • fun z ↦ dirichletHeatKernel b m S t z y := by
    ext z; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsmul, weightedFormalLaplacian_smul]; ring

private lemma uFin_le_uGlob (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    uFin b m S t x ≤ uGlob b m t x := by
  calc ∑ y ∈ S, dirichletHeatKernel b m S t x y * m y
      ≤ ∑ y ∈ S, minimalHeatKernel b m t x y * m y :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
          (dirichletHeatKernel_le_minimalHeatKernel hb hm S ht x y) (hm y).le
    _ ≤ uGlob b m t x :=
        (summable_minimalHeatKernel_mul_right hb hm ht x).sum_le_tsum S fun y _ ↦
          mul_nonneg (minimalHeatKernel_nonneg hb hm ht x y) (hm y).le

private lemma exists_uFin_ge_uGlob_sub (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    ∃ S : Finset X, uGlob b m t x - δ ≤ uFin b m S t x := by
  classical
  obtain ⟨K, hK_approx⟩ :=
    (Metric.tendsto_atTop.mp (summable_minimalHeatKernel_mul_right hb hm ht x).hasSum)
      (δ / 2) (half_pos hδ)
  have hK_le : uGlob b m t x - δ / 2 ≤ ∑ y ∈ K, minimalHeatKernel b m t x y * m y := by
    have hd := hK_approx K le_rfl
    rw [Real.dist_eq, abs_lt] at hd; dsimp only [uGlob]; linarith [hd.1]
  by_cases hKne : K.Nonempty
  · let M : ℝ := ∑ y ∈ K, m y
    have hM : 0 < M := Finset.sum_pos (fun y _ ↦ hm y) hKne
    let ε : ℝ := (δ / 2) / M
    have hpt : ∀ y : K, ∃ S : Finset X,
        minimalHeatKernel b m t x y.val - ε ≤ dirichletHeatKernel b m S t x y.val := fun y ↦ by
      rw [minimalHeatKernel_def]
      have hne_set :
          (Set.range fun S : Finset X ↦ dirichletHeatKernel b m S t x y.val).Nonempty :=
        ⟨_, ∅, rfl⟩
      obtain ⟨_, ⟨S, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup hne_set (sub_lt_self _ (div_pos (half_pos hδ) hM))
      exact ⟨S, hr.le⟩
    choose S_y hS_y using hpt
    let Sbig : Finset X := K ∪ K.attach.biUnion S_y
    have hSbig_pt : ∀ y ∈ K,
        minimalHeatKernel b m t x y - ε ≤ dirichletHeatKernel b m Sbig t x y := fun y hy ↦
      (hS_y ⟨y, hy⟩).trans (dirichletHeatKernel_mono hb hm
        ((Finset.subset_biUnion_of_mem S_y (Finset.mem_attach K ⟨y, hy⟩)).trans
          Finset.subset_union_right) ht x y)
    refine ⟨Sbig, ?_⟩
    calc uGlob b m t x - δ = (uGlob b m t x - δ / 2) - ε * M := by
          rw [div_mul_cancel₀ _ hM.ne']; ring
      _ ≤ (∑ y ∈ K, minimalHeatKernel b m t x y * m y) - ∑ y ∈ K, ε * m y := by
          rw [← Finset.mul_sum]; linarith
      _ = ∑ y ∈ K, (minimalHeatKernel b m t x y - ε) * m y := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ y ∈ K, dirichletHeatKernel b m Sbig t x y * m y :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (hSbig_pt y hy) (hm y).le
      _ ≤ uFin b m Sbig t x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ ↦
            mul_nonneg (dirichletHeatKernel_nonneg hb hm Sbig ht x y) (hm y).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.sum_empty] at hK_le
    exact ⟨∅, by linarith [uFin_nonneg hb hm ∅ ht x]⟩

private lemma uGlob_nonneg (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : 0 ≤ uGlob b m t x :=
  (uFin_nonneg hb hm ∅ ht x).trans (uFin_le_uGlob hb hm ∅ ht x)

private lemma uGlob_le_one (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : uGlob b m t x ≤ 1 := by
  simpa only [uGlob, mul_comm] using tsum_mul_minimalHeatKernel_le_one hb hm ht x

private lemma antitoneOn_uGlob (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (x : X) :
    AntitoneOn (fun t ↦ uGlob b m t x) (Set.Ici 0) := by
  intro s hs t ht hst
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨S, hS⟩ := exists_uFin_ge_uGlob_sub hb hm ht hδ x
  linarith [antitoneOn_uFin hb hfin hm S x hs ht hst, uFin_le_uGlob hb hm S hs x]

private lemma integrableOn_exp_neg_mul {α : ℝ} (hα : 0 < α) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi c) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) c

private lemma mul_integral_exp_neg_mul_zero {α : ℝ} (hα : 0 < α) :
    α * (∫ t : ℝ in Set.Ioi 0, Real.exp (-α * t)) = 1 := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0, mul_zero, Real.exp_zero]; field_simp [hα.ne']

private lemma integrableOn_exp_mul_uFin (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {α : ℝ} (hα : 0 < α) (S : Finset X) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * uFin b m S t x) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_mul hα 0).mono'
    (((continuous_exp_neg_mul α).continuousOn.mul
      ((continuousOn_uFin hb hm S x).mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (uFin_nonneg hb hm S ht.le x))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (uFin_le_one hb hm S ht.le x)

private lemma integrableOn_exp_mul_uGlob (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * uGlob b m t x) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_mul hα 0).mono'
    ((continuous_exp_neg_mul α).aestronglyMeasurable.mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        ((antitoneOn_uGlob hb hfin hm x).mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (uGlob_nonneg hb hm ht.le x))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (uGlob_le_one hb hm ht.le x)

private noncomputable def wFin (b : X → X → ℝ) (m : X → ℝ) (α : ℝ) (S : Finset X) (x : X) : ℝ :=
  α * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * uFin b m S t x

private noncomputable def hFin (b : X → X → ℝ) (m : X → ℝ) (α : ℝ) (S : Finset X) (x : X) : ℝ :=
  1 - wFin b m α S x

private noncomputable def wGlob (b : X → X → ℝ) (m : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  α * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * uGlob b m t x

private noncomputable def hGlob (b : X → X → ℝ) (m : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  1 - wGlob b m α x

private lemma hFin_of_notMem (b : X → X → ℝ) (m : X → ℝ) (α : ℝ) (S : Finset X)
    {x : X} (hx : x ∉ S) : hFin b m α S x = 1 := by
  dsimp only [hFin, wFin]
  have heq : Set.EqOn (fun t ↦ Real.exp (-α * t) * uFin b m S t x) (fun _ ↦ 0) (Set.Ioi 0) :=
    fun t _ ↦ by dsimp only; rw [uFin_of_notMem b m S t hx, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero, mul_zero, sub_zero]

private lemma hGlob_nonneg (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α) (x : X) : 0 ≤ hGlob b m α x := by
  dsimp only [hGlob, wGlob]
  have hmul := mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrableOn_exp_mul_uGlob hb hfin hm hα x)
      (integrableOn_exp_neg_mul hα 0) measurableSet_Ioi fun t ht ↦
      mul_le_of_le_one_right (Real.exp_pos _).le (uGlob_le_one hb hm ht.le x)) hα.le
  rw [mul_integral_exp_neg_mul_zero hα] at hmul; linarith

private lemma hGlob_le_one (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {α : ℝ} (hα : 0 < α) (x : X) : hGlob b m α x ≤ 1 := by
  dsimp only [hGlob, wGlob]
  exact sub_le_self 1 (mul_nonneg hα.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (uGlob_nonneg hb hm ht.le x)))

private lemma exp_mul_weightedFormalLaplacian_uFin_eqOn (hfin : IsLocallyFiniteWeight b)
    (m : X → ℝ) (α : ℝ) (S : Finset X) (x : X) :
    Set.EqOn (fun t ↦ Real.exp (-α * t) * weightedFormalLaplacian b m (uFin b m S t) x)
      (fun t ↦ (m x)⁻¹ * ∑ z ∈ (hfin x).toFinset,
        b x z * (Real.exp (-α * t) * uFin b m S t x - Real.exp (-α * t) * uFin b m S t z))
      (Set.Ioi 0) := by
  intro t _; dsimp only
  rw [weightedFormalLaplacian_eq_sum_toFinset hfin, mul_left_comm, Finset.mul_sum]
  exact congrArg ((m x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma integrableOn_exp_mul_weightedFormalLaplacian_uFin (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α)
    (S : Finset X) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * weightedFormalLaplacian b m (uFin b m S t) x)
      (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrable_finsetSum (hfin x).toFinset fun z _ ↦
      ((integrableOn_exp_mul_uFin hb hm hα S x).sub
        (integrableOn_exp_mul_uFin hb hm hα S z)).const_mul (b x z)).const_mul (m x)⁻¹)
    (exp_mul_weightedFormalLaplacian_uFin_eqOn hfin m α S x).symm measurableSet_Ioi

private lemma weightedFormalLaplacian_wFin_eq (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α)
    (S : Finset X) (x : X) :
    weightedFormalLaplacian b m (wFin b m α S) x =
      α * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-α * t) * weightedFormalLaplacian b m (uFin b m S t) x := by
  let S₀ : Finset X := (hfin x).toFinset
  rw [weightedFormalLaplacian_eq_sum_toFinset hfin,
    setIntegral_congr_fun measurableSet_Ioi
      (exp_mul_weightedFormalLaplacian_uFin_eqOn hfin m α S x),
    integral_const_mul, integral_finsetSum S₀]
  · have hsum_eq : (∑ z ∈ S₀, b x z * (wFin b m α S x - wFin b m α S z)) =
        α * ∑ z ∈ S₀, ∫ t in Set.Ioi (0 : ℝ),
          b x z * (Real.exp (-α * t) * uFin b m S t x - Real.exp (-α * t) * uFin b m S t z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [integral_const_mul, integral_sub (integrableOn_exp_mul_uFin hb hm hα S x)
        (integrableOn_exp_mul_uFin hb hm hα S z)]
      dsimp only [wFin]; ring
    rw [hsum_eq]; ring
  · intro z _
    exact ((integrableOn_exp_mul_uFin hb hm hα S x).sub
      (integrableOn_exp_mul_uFin hb hm hα S z)).const_mul (b x z)

private lemma weightedFormalLaplacian_hFin_add_mul_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α)
    (S : Finset X) {x : X} (hx : x ∈ S) :
    weightedFormalLaplacian b m (hFin b m α S) x + α * hFin b m α S x = 0 := by
  have hh_sub : hFin b m α S = (fun _ ↦ 1) - wFin b m α S := rfl
  rw [hh_sub, weightedFormalLaplacian_sub hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
    weightedFormalLaplacian_const, zero_sub, weightedFormalLaplacian_wFin_eq hb hfin hm hα S x]
  let F : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * uFin b m S t x
  let g : ℝ → ℝ := fun t ↦
    (-α * Real.exp (-α * t)) * uFin b m S t x +
      Real.exp (-α * t) * (-weightedFormalLaplacian b m (uFin b m S t) x)
  have hlap_int := integrableOn_exp_mul_weightedFormalLaplacian_uFin hb hfin hm hα S x
  have hg_eq : g = fun t ↦ (-α) * (Real.exp (-α * t) * uFin b m S t x) -
      Real.exp (-α * t) * weightedFormalLaplacian b m (uFin b m S t) x := by
    ext t; dsimp only [g]; ring
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    hg_eq ▸ ((integrableOn_exp_mul_uFin hb hm hα S x).const_mul (-α)).sub hlap_int
  have hFTC : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, g t = F T - 1 := by
    intro T hT
    have hF0 : F 0 = 1 := by
      dsimp only [F]; rw [mul_zero, Real.exp_zero, one_mul, uFin_zero_of_mem b hm S hx]
    rw [← hF0]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      ((((continuous_exp_neg_mul α).continuousOn).mul (continuousOn_uFin hb hm S x)).mono
        fun _ ht ↦ ht.1)
      (fun t _ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hg_int.mono_set Set.Ioc_subset_Ioi_self))
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    exact hexp_d.mul (hasDerivAt_uFin_weightedFormalLaplacian hb hfin hm S t hx)
  have hFT : Tendsto F atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_exp_neg_mul_atTop hα)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
          exact mul_nonneg (Real.exp_pos _).le (uFin_nonneg hb hm S hT x))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
          exact mul_le_of_le_one_right (Real.exp_pos _).le (uFin_le_one hb hm S hT x))
  have hRHS : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g t) atTop (nhds (-1)) := by
    refine (show Tendsto (fun T : ℝ ↦ F T - 1) atTop (nhds (-1)) by
      simpa only [zero_sub] using hFT.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact (hFTC T hT).symm
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), g t = -1 :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id) hRHS
  rw [hg_eq, integral_sub ((integrableOn_exp_mul_uFin hb hm hα S x).const_mul (-α)) hlap_int,
    integral_const_mul] at hint_val
  dsimp only [wFin, Pi.sub_apply] at hint_val ⊢
  linarith [congrArg (α * ·) hint_val]

private lemma exists_seq_tendsto_wFin (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (V₀ : Finset X) :
    ∃ S_seq : ℕ → Finset X, (∀ n, V₀ ⊆ S_seq n) ∧
      ∀ z ∈ V₀, ∀ α : ℝ, 0 < α →
        Tendsto (fun n ↦ wFin b m α (S_seq n) z) atTop (nhds (wGlob b m α z)) := by
  classical
  have happrox : ∀ (z : V₀) (q : ℚ) (n : ℕ), ∃ S : Finset X,
      0 ≤ (q : ℝ) → uGlob b m q z.val - 1 / ((n : ℝ) + 1) ≤ uFin b m S q z.val := fun z q n ↦ by
    by_cases hq : 0 ≤ (q : ℝ)
    · obtain ⟨S, hS⟩ := exists_uFin_ge_uGlob_sub hb hm hq
        (δ := 1 / ((n : ℝ) + 1)) (by positivity) z.val
      exact ⟨S, fun _ ↦ hS⟩
    · exact ⟨∅, fun hq' ↦ False.elim (hq hq')⟩
  choose S_pt hS_pt using happrox
  let enumQ : ℕ → ℚ := fun n ↦ (Encodable.decode₂ ℚ n).getD 0
  have henumQ_surj : Function.Surjective enumQ := fun q ↦ ⟨Encodable.encode q, by simp [enumQ]⟩
  let S_seq : ℕ → Finset X := fun n ↦
    V₀ ∪ (Finset.range (n + 1)).biUnion fun i ↦
      (Finset.range (n + 1)).biUnion fun k ↦ V₀.attach.biUnion fun z ↦ S_pt z (enumQ i) k
  refine ⟨S_seq, fun _ ↦ Finset.subset_union_left, fun z hzV α hα ↦ ?_⟩
  have hconv_rat : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      Tendsto (fun n ↦ uFin b m (S_seq n) q z) atTop (nhds (uGlob b m q z)) := fun q hq0 ↦ by
    obtain ⟨i₀, hi₀⟩ := henumQ_surj q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ uGlob b m q z - 1 / ((n : ℝ) + 1))
      (h := fun _ ↦ uGlob b m q z) ?_ tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n ↦ uFin_le_uGlob hb hm (S_seq n) hq0 z)
    · simpa only [sub_zero] using
        (tendsto_const_nhds (x := uGlob b m q z)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Filter.eventually_atTop.mpr ⟨i₀, fun n hn ↦ ?_⟩
      have hsub_pt : S_pt ⟨z, hzV⟩ q n ⊆ S_seq n := fun w hw ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
            Finset.mem_biUnion.mpr ⟨⟨z, hzV⟩, Finset.mem_attach _ _, hi₀ ▸ hw⟩⟩⟩)
      exact (hS_pt ⟨z, hzV⟩ q n hq0).trans (uFin_mono hb hm hsub_pt hq0 z)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨qδ, hqδ_pos, hqδ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (3 * α) by positivity)
  let δ : ℝ := (qδ : ℝ)
  have hδ_pos : 0 < δ := hqδ_pos
  have hαδ_lt : α * δ < ε / 3 := by
    have hmul := (lt_div_iff₀ (show (0 : ℝ) < 3 * α by positivity)).mp hqδ_lt
    dsimp only [δ]; linarith
  have hexp_K : Tendsto (fun k : ℕ ↦ Real.exp (-α * ((k : ℝ) * δ))) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop hα).comp
      ((tendsto_const_mul_atTop_of_pos hδ_pos).mpr tendsto_natCast_atTop_atTop |>.congr fun k ↦
        mul_comm δ (k : ℝ))
  obtain ⟨K, hK_dist⟩ := (Metric.tendsto_atTop.mp hexp_K) (ε / 3) (by positivity)
  let T : ℝ := (K : ℝ) * δ
  have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg K) hδ_pos.le
  have hexpT_lt : Real.exp (-α * T) < ε / 3 := by
    have hk := hK_dist K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hk; exact hk
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * δ
  have ha_rat : ∀ k : ℕ, a k = (((k : ℚ) * qδ : ℚ) : ℝ) := fun k ↦ by simp [a, δ]
  have hsum_tend : Tendsto
      (fun n ↦ ∑ k ∈ Finset.range K, (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z))
      atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range K, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    let qk : ℚ := ((k + 1 : ℕ) : ℚ) * qδ
    have hqk_eq : a (k + 1) = (qk : ℝ) := ha_rat (k + 1)
    rw [hqk_eq]
    simpa only [sub_self] using (tendsto_const_nhds (x := uGlob b m qk z)).sub
      (hconv_rat qk (hqk_eq ▸ mul_nonneg (Nat.cast_nonneg _) hδ_pos.le))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε / (3 * (α * δ))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let d : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * (uGlob b m t z - uFin b m (S_seq n) t z)
  have hd_eq : d = fun t ↦
      Real.exp (-α * t) * uGlob b m t z - Real.exp (-α * t) * uFin b m (S_seq n) t z := by
    ext t; dsimp only [d]; ring
  have hd_int : IntegrableOn d (Set.Ioi 0) := hd_eq ▸
    (integrableOn_exp_mul_uGlob hb hfin hm hα z).sub
      (integrableOn_exp_mul_uFin hb hm hα (S_seq n) z)
  have hw_le : wFin b m α (S_seq n) z ≤ wGlob b m α z :=
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (integrableOn_exp_mul_uFin hb hm hα (S_seq n) z)
        (integrableOn_exp_mul_uGlob hb hfin hm hα z) measurableSet_Ioi fun t ht ↦
        mul_le_mul_of_nonneg_left (uFin_le_uGlob hb hm (S_seq n) ht.le z) (Real.exp_pos _).le)
      hα.le
  have hw_diff : wGlob b m α z - wFin b m α (S_seq n) z = α * ∫ t in Set.Ioi (0 : ℝ), d t := by
    dsimp only [wGlob, wFin]
    rw [hd_eq, integral_sub (integrableOn_exp_mul_uGlob hb hfin hm hα z)
      (integrableOn_exp_mul_uFin hb hm hα (S_seq n) z)]; ring
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw_le), hw_diff]
  have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), d t =
      (∫ t in Set.Ioc (0 : ℝ) T, d t) + ∫ t in Set.Ioi T, d t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT_nn]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ ht1 ht2 ↦ ht1.2.not_gt ht2)
      measurableSet_Ioi (hd_int.mono_set Set.Ioc_subset_Ioi_self)
      (hd_int.mono_set (Set.Ioi_subset_Ioi hT_nn))
  have htail : α * (∫ t in Set.Ioi T, d t) < ε / 3 := by
    have hmul := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hd_int.mono_set (Set.Ioi_subset_Ioi hT_nn))
        (integrableOn_exp_neg_mul hα T) measurableSet_Ioi fun t ht ↦
        mul_le_of_le_one_right (Real.exp_pos _).le
          (by linarith [uGlob_le_one hb hm (lt_of_le_of_lt hT_nn ht).le z,
            uFin_nonneg hb hm (S_seq n) (lt_of_le_of_lt hT_nn ht).le z])) hα.le
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) T] at hmul
    have hval : α * (-Real.exp (-α * T) / -α) = Real.exp (-α * T) := by field_simp [hα.ne']
    linarith
  have hhead : ∫ t in Set.Ioc (0 : ℝ) T, d t ≤
      δ + δ * ∑ k ∈ Finset.range K,
        (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by
    have ha0 : a 0 = 0 := by simp [a]
    have haK : a K = T := rfl
    rw [← intervalIntegral.integral_of_le hT_nn, ← ha0, ← haK,
      ← intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ_pos.le)).mpr
          (hd_int.mono_set fun _ ht ↦
            lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le) ht.1)]
    have hstep_le : ∀ k ∈ Finset.range K, (∫ t in a k..a (k + 1), d t) ≤
        δ * (uGlob b m (a k) z - uGlob b m (a (k + 1)) z) +
          δ * (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by
      intro k _
      have hak_le : a k ≤ a (k + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ_pos.le
      have hak_nn : 0 ≤ a k := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      let Ck : ℝ := (uGlob b m (a k) z - uGlob b m (a (k + 1)) z) +
        (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z)
      calc ∫ t in a k..a (k + 1), d t
          = ∫ t in Set.Ioc (a k) (a (k + 1)), d t := intervalIntegral.integral_of_le hak_le
        _ ≤ ∫ t in Set.Ioc (a k) (a (k + 1)), Ck := by
            refine setIntegral_mono_on (hd_int.mono_set fun _ ht ↦ lt_of_le_of_lt hak_nn ht.1)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
            have ht0 : 0 < t := lt_of_le_of_lt hak_nn ht.1
            have hexp1 : Real.exp (-α * t) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)
            have hu1 := antitoneOn_uGlob hb hfin hm z hak_nn ht0.le ht.1.le
            have hu2 := antitoneOn_uFin hb hfin hm (S_seq n) z ht0.le (hak_nn.trans hak_le) ht.2
            have h1 := mul_le_mul_of_nonneg_right hexp1
              (sub_nonneg.mpr (uFin_le_uGlob hb hm (S_seq n) ht0.le z))
            dsimp only [d, Ck] at h1 ⊢; linarith
        _ = (a (k + 1) - a k) * Ck := by
            rw [← intervalIntegral.integral_of_le hak_le, intervalIntegral.integral_const,
              smul_eq_mul]
        _ = δ * (uGlob b m (a k) z - uGlob b m (a (k + 1)) z) +
              δ * (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by
            dsimp only [a, Ck]; push_cast; ring
    calc ∑ k ∈ Finset.range K, ∫ t in a k..a (k + 1), d t
        ≤ δ * (∑ k ∈ Finset.range K, (uGlob b m (a k) z - uGlob b m (a (k + 1)) z)) +
            δ * ∑ k ∈ Finset.range K,
              (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by
          refine (Finset.sum_le_sum hstep_le).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ δ * 1 + δ * ∑ k ∈ Finset.range K,
            (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by
          gcongr
          rw [Finset.sum_range_sub' (fun k ↦ uGlob b m (a k) z) K, ha0, haK]
          linarith [uGlob_le_one hb hm (le_rfl : (0 : ℝ) ≤ 0) z,
            uGlob_nonneg hb hm hT_nn z]
      _ = δ + δ * ∑ k ∈ Finset.range K,
            (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z) := by ring
  have hmid : α * δ * (∑ k ∈ Finset.range K,
      (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z)) < ε / 3 := by
    have hdN := hN n hn
    rw [Real.dist_eq, sub_zero] at hdN
    calc α * δ * ∑ k ∈ Finset.range K,
            (uGlob b m (a (k + 1)) z - uFin b m (S_seq n) (a (k + 1)) z)
        < α * δ * (ε / (3 * (α * δ))) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) hdN) (mul_pos hα hδ_pos)
      _ = ε / 3 := by field_simp [(mul_pos hα hδ_pos).ne']
  rw [hsplit_int, mul_add]
  linarith [mul_le_mul_of_nonneg_left hhead hα.le]

private lemma weightedFormalLaplacian_hGlob_add_mul_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α)
    (x : X) : weightedFormalLaplacian b m (hGlob b m α) x + α * hGlob b m α x = 0 := by
  classical
  let V₀ : Finset X := insert x (hfin x).toFinset
  obtain ⟨S_seq, hV₀_sub, hw_tend⟩ := exists_seq_tendsto_wFin hb hfin hm V₀
  have hh_tend : ∀ z ∈ V₀, Tendsto (fun n ↦ hFin b m α (S_seq n) z) atTop
      (nhds (hGlob b m α z)) := fun z hz ↦
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hw_tend z hz α hα)
  have hxV : x ∈ V₀ := Finset.mem_insert_self x _
  have hLHS : Tendsto
      (fun n ↦
        weightedFormalLaplacian b m (hFin b m α (S_seq n)) x + α * hFin b m α (S_seq n) x)
      atTop (nhds (weightedFormalLaplacian b m (hGlob b m α) x + α * hGlob b m α x)) := by
    simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    exact ((tendsto_finsetSum _ fun z hz ↦
      ((hh_tend x hxV).sub (hh_tend z (Finset.mem_insert_of_mem hz))).const_mul (b x z)).const_mul
        (m x)⁻¹).add ((hh_tend x hxV).const_mul α)
  have heq : (fun n ↦
        weightedFormalLaplacian b m (hFin b m α (S_seq n)) x + α * hFin b m α (S_seq n) x) =
      fun _ ↦ 0 := funext fun n ↦
    weightedFormalLaplacian_hFin_add_mul_eq_zero hb hfin hm hα (S_seq n) (hV₀_sub n hxV)
  exact tendsto_nhds_unique hLHS (heq ▸ tendsto_const_nhds)

private lemma le_mul_hGlob_of_subsolution (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α M : ℝ} (hα : 0 < α)
    {v : X → ℝ} (hvM : ∀ y, v y ≤ M)
    (hsub : ∀ y, weightedFormalLaplacian b m v y + α * v y ≤ 0) (x : X) :
    v x ≤ M * hGlob b m α x := by
  obtain ⟨S_seq, hV₀_sub, hw_tend⟩ := exists_seq_tendsto_wFin hb hfin hm {x}
  have hfin_le : ∀ n, v x ≤ M * hFin b m α (S_seq n) x := fun n ↦ by
    have hcomp := le_of_weightedFormalLaplacian_add_smul_le_on hb hfin hm (S := S_seq n) hα
      (u := v) (v := M • hFin b m α (S_seq n))
      (fun y hy ↦ by
        rw [weightedFormalLaplacian_smul, Pi.smul_apply, smul_eq_mul]
        have heq := congrArg (M * ·)
          (weightedFormalLaplacian_hFin_add_mul_eq_zero hb hfin hm hα (S_seq n) hy)
        linarith [hsub y, heq])
      (fun _ _ z hz _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, hFin_of_notMem b m α (S_seq n) hz, mul_one]; exact hvM z)
      x (hV₀_sub n (Finset.mem_singleton_self x))
    simpa only [Pi.smul_apply, smul_eq_mul] using hcomp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hw_tend x (Finset.mem_singleton_self x) α hα)).const_mul M) hfin_le

private lemma hGlob_eq_zero_iff (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α) (x : X) :
    hGlob b m α x = 0 ↔ ∀ t : ℝ, 0 < t → uGlob b m t x = 1 := by
  constructor
  · intro hh t₀ ht₀
    refine le_antisymm (uGlob_le_one hb hm ht₀.le x) ?_
    by_contra hlt; push Not at hlt
    let η : ℝ := 1 - uGlob b m t₀ x
    have hη : 0 < η := sub_pos.mpr hlt
    let f : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * (1 - uGlob b m t x)
    have hf_eq : f = fun t ↦ Real.exp (-α * t) - Real.exp (-α * t) * uGlob b m t x := by
      ext t; dsimp only [f]; ring
    have hf_int : IntegrableOn f (Set.Ioi 0) :=
      hf_eq ▸ (integrableOn_exp_neg_mul hα 0).sub (integrableOn_exp_mul_uGlob hb hfin hm hα x)
    have hh_eq : hGlob b m α x = α * ∫ t in Set.Ioi (0 : ℝ), f t := by
      rw [hf_eq, integral_sub (integrableOn_exp_neg_mul hα 0)
        (integrableOn_exp_mul_uGlob hb hfin hm hα x), mul_sub,
        mul_integral_exp_neg_mul_zero hα]; rfl
    have hmono_set : (∫ t in Set.Ioi t₀, f t) ≤ ∫ t in Set.Ioi (0 : ℝ), f t :=
      setIntegral_mono_set hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (uGlob_le_one hb hm ht.le x)))
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi ht₀.le))
    have hlow : η * (∫ t in Set.Ioi t₀, Real.exp (-α * t)) ≤ ∫ t in Set.Ioi t₀, f t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((integrableOn_exp_neg_mul hα t₀).const_mul η)
        (hf_int.mono_set (Set.Ioi_subset_Ioi ht₀.le)) measurableSet_Ioi fun t ht ↦ ?_
      have hu := antitoneOn_uGlob hb hfin hm x ht₀.le (ht₀.trans ht).le ht.le
      dsimp only [f, η]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hpos_int : 0 < α * (η * ∫ t in Set.Ioi t₀, Real.exp (-α * t)) := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) t₀]
      have hval : α * (η * (-Real.exp (-α * t₀) / -α)) = η * Real.exp (-α * t₀) := by
        field_simp [hα.ne']
      rw [hval]; exact mul_pos hη (Real.exp_pos _)
    linarith [hh_eq ▸ mul_le_mul_of_nonneg_left (hlow.trans hmono_set) hα.le]
  · intro hu1
    dsimp only [hGlob, wGlob]
    have heq : Set.EqOn (fun t ↦ Real.exp (-α * t) * uGlob b m t x)
        (fun t ↦ Real.exp (-α * t)) (Set.Ioi 0) := fun t ht ↦ by dsimp only; rw [hu1 t ht, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, mul_integral_exp_neg_mul_zero hα, sub_self]

private lemma isStochasticallyComplete_of_eigenfunction_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {α : ℝ} (hα : 0 < α)
    (heig : ∀ v : X → ℝ, (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
      (∀ x, weightedFormalLaplacian b m v x + α * v x = 0) → ∀ x, v x = 0) :
    IsStochasticallyComplete b m := by
  rw [isStochasticallyComplete_iff_pos b hm]
  intro x t ht
  exact (hGlob_eq_zero_iff hb hfin hm hα x).mp
    (heig (hGlob b m α) (hGlob_nonneg hb hfin hm hα)
      ⟨1, by rintro _ ⟨y, rfl⟩; exact hGlob_le_one hb hm hα y⟩
      (weightedFormalLaplacian_hGlob_add_mul_eq_zero hb hfin hm hα) x) t ht

/-- **Subsolution characterization of stochastic completeness**: $(X, b, m)$ is stochastically
complete if and only if for every $\alpha > 0$, every bounded nonnegative function
$v : X \to [0, \infty)$ satisfying $(\Delta_{b, m} v)(x) + \alpha v(x) \le 0$ vanishes
identically. -/
theorem isStochasticallyComplete_iff_forall_subsolution_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m ↔
      ∀ α : ℝ, 0 < α → ∀ v : X → ℝ,
        (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
          (∀ x, weightedFormalLaplacian b m v x + α * v x ≤ 0) → ∀ x, v x = 0 := by
  constructor
  · intro hsc α hα v hv0 ⟨M, hM⟩ hsub x
    rw [isStochasticallyComplete_iff_pos b hm] at hsc
    have hle := le_mul_hGlob_of_subsolution hb hfin hm hα (fun y ↦ hM ⟨y, rfl⟩) hsub x
    have hh0 : hGlob b m α x = 0 := (hGlob_eq_zero_iff hb hfin hm hα x).mpr (hsc x)
    linarith [hv0 x, hh0 ▸ hle]
  · intro hsub_zero
    exact isStochasticallyComplete_of_eigenfunction_eq_zero hb hfin hm zero_lt_one
      fun v hv0 hvb heq ↦ hsub_zero 1 zero_lt_one v hv0 hvb fun x ↦ (heq x).le

/-- **Existential eigenfunction characterization of stochastic completeness**: $(X, b, m)$ is
stochastically complete if and only if there exists $\alpha > 0$ such that every bounded
nonnegative solution $v : X \to [0, \infty)$ of $(\Delta_{b, m} v)(x) + \alpha v(x) = 0$ vanishes
identically. -/
theorem isStochasticallyComplete_iff_exists_eigenfunction_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m ↔
      ∃ α : ℝ, 0 < α ∧ ∀ v : X → ℝ,
        (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
          (∀ x, weightedFormalLaplacian b m v x + α * v x = 0) → ∀ x, v x = 0 := by
  constructor
  · intro hsc
    have hsub := (isStochasticallyComplete_iff_forall_subsolution_eq_zero hb hfin hm).mp hsc
    exact ⟨1, zero_lt_one, fun v hv0 hvb heq ↦ hsub 1 zero_lt_one v hv0 hvb fun x ↦ (heq x).le⟩
  · rintro ⟨α, hα, heig⟩
    exact isStochasticallyComplete_of_eigenfunction_eq_zero hb hfin hm hα heig

/-- **Unit-shift eigenfunction characterization of stochastic completeness**: $(X, b, m)$ is
stochastically complete if and only if every bounded nonnegative solution $v : X \to [0, \infty)$ of
$(\Delta_{b, m} v)(x) + v(x) = 0$ vanishes identically. -/
theorem isStochasticallyComplete_iff_forall_eigenfunction_eq_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m ↔
      ∀ v : X → ℝ, (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
        (∀ x, weightedFormalLaplacian b m v x + v x = 0) → ∀ x, v x = 0 := by
  constructor
  · intro hsc v hv0 hvb heq
    have hsub := (isStochasticallyComplete_iff_forall_subsolution_eq_zero hb hfin hm).mp hsc
    exact hsub 1 zero_lt_one v hv0 hvb fun x ↦ by rw [one_mul]; exact (heq x).le
  · intro heig1
    exact isStochasticallyComplete_of_eigenfunction_eq_zero hb hfin hm zero_lt_one
      fun v hv0 hvb heq ↦ heig1 v hv0 hvb fun x ↦ by simpa using heq x

/-- **Weak Omori–Yau characterization of stochastic completeness**: $(X, b, m)$ is stochastically
complete if and only if it satisfies `HasWeakOmoriYau b m`. -/
theorem isStochasticallyComplete_iff_hasWeakOmoriYau (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m ↔ HasWeakOmoriYau b m := by
  constructor
  · intro hsc
    have hsub := (isStochasticallyComplete_iff_forall_subsolution_eq_zero hb hfin hm).mp hsc
    by_contra hnot
    obtain ⟨f, ⟨M, hM⟩, γ, ⟨x₀, hx₀⟩, ε, hε, hlap_le⟩ :=
      (not_hasWeakOmoriYau_iff b m).mp hnot
    have hMγ : 0 < M - γ := by linarith [hM ⟨x₀, rfl⟩]
    let v : X → ℝ := fun y ↦ max (f y - γ) 0
    let α : ℝ := ε / (M - γ)
    have hα : 0 < α := div_pos hε hMγ
    have hv_zero := hsub α hα v (fun y ↦ le_max_right _ _)
      ⟨M - γ, by rintro _ ⟨y, rfl⟩; exact max_le (by linarith [hM ⟨y, rfl⟩]) hMγ.le⟩
      (fun y ↦ by
        rcases le_or_gt (f y) γ with hfy | hfy
        · rw [show v y = 0 from max_eq_right (by linarith), mul_zero, add_zero]
          exact weightedFormalLaplacian_max_sub_zero_nonpos hb hfin (hm y) hfy
        · have hlap_v : weightedFormalLaplacian b m v y ≤ -ε :=
            (weightedFormalLaplacian_max_sub_zero_le hb hfin (hm y) hfy).trans (hlap_le y hfy)
          have hαv : α * v y ≤ ε := by
            rw [show v y = f y - γ from max_eq_left (by linarith)]
            exact (mul_le_mul_of_nonneg_left (by linarith [hM ⟨y, rfl⟩]) hα.le).trans_eq
              (div_mul_cancel₀ ε hMγ.ne')
          linarith)
      x₀
    have hx₀_pos : 0 < v x₀ := lt_max_of_lt_left (sub_pos.mpr hx₀)
    linarith
  · intro hOY
    rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm]
    intro v hv0 hv_bdd heq
    by_contra hnot_zero; push Not at hnot_zero
    obtain ⟨x₁, hx₁_ne⟩ := hnot_zero
    have hneX : Nonempty X := ⟨x₁⟩
    let vStar : ℝ := ⨆ x, v x
    have hvStar_pos : 0 < vStar :=
      lt_of_lt_of_le (lt_of_le_of_ne (hv0 x₁) hx₁_ne.symm) (le_ciSup hv_bdd x₁)
    obtain ⟨x₂, hx₂⟩ := (lt_ciSup_iff hv_bdd).mp (half_lt_self hvStar_pos)
    obtain ⟨x, hx_gt, hlap_gt⟩ :=
      hOY v hv_bdd (vStar / 2) ⟨x₂, hx₂⟩ (vStar / 2) (half_pos hvStar_pos)
    linarith [heq x]

/-- **Resolvent and weak Omori–Yau equivalences for stochastic completeness**
. -/
theorem isStochasticallyComplete_tfae (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    List.TFAE
      [IsStochasticallyComplete b m,
        ∀ α : ℝ, 0 < α → ∀ v : X → ℝ,
          (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
            (∀ x, weightedFormalLaplacian b m v x + α * v x ≤ 0) → ∀ x, v x = 0,
        ∃ α : ℝ, 0 < α ∧ ∀ v : X → ℝ,
          (∀ x, 0 ≤ v x) → BddAbove (Set.range v) →
            (∀ x, weightedFormalLaplacian b m v x + α * v x = 0) → ∀ x, v x = 0,
        HasWeakOmoriYau b m] := by
  refine List.tfae_of_forall (b := IsStochasticallyComplete b m) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isStochasticallyComplete_iff_forall_subsolution_eq_zero hb hfin hm).symm
  · exact (isStochasticallyComplete_iff_exists_eigenfunction_eq_zero hb hfin hm).symm
  · exact (isStochasticallyComplete_iff_hasWeakOmoriYau hb hfin hm).symm

end Characterizations

/-! ### 3. Sufficient Criteria and Half-Line Benchmarks on $\mathbb{N}$ -/

section CriteriaAndBenchmarks

variable {X : Type*} {b : X → X → ℝ}

/-- **Bounded-degree stochastic completeness criterion**: if the measure-normalized vertex degree
$\mathrm{Deg}_{b, m}(x)$ is uniformly bounded above on $X$, then $(X, b, m)$ is stochastically
complete. -/
theorem isStochasticallyComplete_of_bdd_normWeightedDegree (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hdeg : ∃ M : ℝ, ∀ x, normWeightedDegree b m x ≤ M) :
    IsStochasticallyComplete b m := by
  obtain ⟨M₀, hM₀⟩ := hdeg
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hdegM : ∀ x, normWeightedDegree b m x ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm]
  intro v hv0 hv_bdd heq
  by_contra hnot; push Not at hnot
  obtain ⟨x₁, hx₁_ne⟩ := hnot
  have hneX : Nonempty X := ⟨x₁⟩
  let vStar : ℝ := ⨆ x, v x
  have hvStar_pos : 0 < vStar :=
    lt_of_lt_of_le (lt_of_le_of_ne (hv0 x₁) hx₁_ne.symm) (le_ciSup hv_bdd x₁)
  let ε : ℝ := vStar / (2 * (M + 1))
  have hε_pos : 0 < ε := div_pos hvStar_pos (by positivity)
  obtain ⟨x, hx_gt⟩ := (lt_ciSup_iff hv_bdd).mp (by linarith : vStar - ε < vStar)
  have hvx_le : v x ≤ vStar := le_ciSup hv_bdd x
  have hlap_ge : -normWeightedDegree b m x * (vStar - v x) ≤ weightedFormalLaplacian b m v x := by
    rw [weightedFormalLaplacian_eq_sum_toFinset hfin, normWeightedDegree_eq_sum_toFinset hfin]
    have hsum_ge : -(∑ y ∈ (hfin x).toFinset, b x y * (vStar - v x)) ≤
        ∑ y ∈ (hfin x).toFinset, b x y * (v x - v y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [le_ciSup hv_bdd y]) (hb.nonneg x y)
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (hm x).le))
    rw [← Finset.sum_mul, div_eq_inv_mul]; ring
  have hvx_bound : v x ≤ M * ε :=
    calc v x = -weightedFormalLaplacian b m v x := by linarith [heq x]
      _ ≤ normWeightedDegree b m x * (vStar - v x) := by linarith
      _ ≤ M * (vStar - v x) := mul_le_mul_of_nonneg_right (hdegM x) (by linarith)
      _ ≤ M * ε := mul_le_mul_of_nonneg_left (by linarith) hM0
  have hprod : (M + 1) * ε = vStar / 2 := by
    dsimp only [ε]; field_simp [show M + 1 ≠ 0 by positivity]
  linarith

/-- **Superharmonic Liouville criterion for stochastic completeness**: if every nonnegative
superharmonic function $u : X \to [0, \infty)$ ($\Delta_{b, m} u \ge 0$) is constant, then
$(X, b, m)$ is stochastically complete. -/
theorem isStochasticallyComplete_of_forall_superharmonic_const (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hliouv : ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ weightedFormalLaplacian b m u x) →
      ∀ x y, u x = u y) :
    IsStochasticallyComplete b m := by
  rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm]
  intro v hv0 ⟨M, hM⟩ heq x
  let u : X → ℝ := (fun _ ↦ M) - v
  have hu0 : ∀ y, 0 ≤ u y := fun y ↦ sub_nonneg.mpr (hM ⟨y, rfl⟩)
  have hu_sup : ∀ y, 0 ≤ weightedFormalLaplacian b m u y := fun y ↦ by
    dsimp only [u]
    rw [weightedFormalLaplacian_sub hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
      weightedFormalLaplacian_const, zero_sub]
    linarith [heq y, hv0 y]
  have hconst_v : v = fun _ ↦ v x := funext fun y ↦ by
    have huy := hliouv u hu0 hu_sup y x
    dsimp only [u, Pi.sub_apply] at huy; linarith
  have hlap0 : weightedFormalLaplacian b m v x = 0 := by
    rw [hconst_v, weightedFormalLaplacian_const]
  linarith [heq x]

private lemma mem_natNeighborFinset {i j : ℕ} (h : j = i + 1 ∨ i = j + 1) :
    j ∈ ({i - 1, i + 1} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma isGraphWeight_of_natNearestNeighbor {w : ℕ → ℕ → ℝ}
    (hnn : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hzero : ∀ i j, ¬ (j = i + 1 ∨ i = j + 1) → w i j = 0) : IsGraphWeight w := by
  rw [isGraphWeight_iff]
  refine ⟨hnn, hsym, fun i ↦ hzero i i (by omega), fun i ↦ ?_⟩
  refine summable_of_ne_finset_zero (s := {i - 1, i + 1}) fun j hj ↦ ?_
  exact hzero i j fun hadj ↦ hj (mem_natNeighborFinset hadj)

private lemma isLocallyFiniteWeight_of_natNearestNeighbor {w : ℕ → ℕ → ℝ}
    (hw : ∀ i j, ¬ (j = i + 1 ∨ i = j + 1) → w i j = 0) : IsLocallyFiniteWeight w := by
  rw [isLocallyFiniteWeight_iff]
  intro i
  refine Set.Finite.subset (Finset.finite_toSet ({i - 1, i + 1} : Finset ℕ)) fun j hj ↦ ?_
  rw [Set.mem_ofPred_eq] at hj
  by_contra hnot
  exact hj (hw i j fun hadj ↦ hnot (mem_natNeighborFinset hadj))

private lemma connected_of_natSuccAdj {w : ℕ → ℕ → ℝ} (hw : IsGraphWeight w)
    (hpos : ∀ k : ℕ, 0 < w k (k + 1)) : (supportGraph w hw).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun n ↦ ?_⟩
  induction n with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ k ih => exact ih.trans ((supportGraph_adj w hw k (k + 1)).mpr (hpos k)).reachable

/-- The canonical unweighted half-line weight `pathWeight` on $\mathbb{N}$ is locally finite. -/
theorem isLocallyFiniteWeight_pathWeight : IsLocallyFiniteWeight pathWeight :=
  isLocallyFiniteWeight_of_natNearestNeighbor fun i j h ↦ by
    rw [pathWeight_def]
    exact ite_eq_right_iff.mpr fun hadj ↦ False.elim (h (by omega))

/-- The combinatorial support graph of `pathWeight` on $\mathbb{N}$ is connected. -/
theorem connected_supportGraph_pathWeight :
    (supportGraph pathWeight isGraphWeight_pathWeight).Connected :=
  connected_of_natSuccAdj isGraphWeight_pathWeight fun k ↦ by
    rw [pathWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    exact zero_lt_one

/-- The canonical unweighted half-line $(\mathbb{N}, \mathrm{pathWeight}, 1)$ is stochastically
complete. -/
theorem isStochasticallyComplete_pathWeight :
    IsStochasticallyComplete pathWeight (fun _ ↦ 1) := by
  refine isStochasticallyComplete_of_bdd_normWeightedDegree isGraphWeight_pathWeight
    isLocallyFiniteWeight_pathWeight (fun _ ↦ zero_lt_one) ⟨2, fun i ↦ ?_⟩
  rw [normWeightedDegree_apply, div_one,
    weightedDegree_eq_sum_of_subset (S := {i - 1, i + 1}) fun j hj ↦ by
      rw [pathWeight_def] at hj
      by_contra hnot
      exact hj (ite_eq_right_iff.mpr fun hadj ↦
        False.elim (hnot (mem_natNeighborFinset (by omega))))]
  calc ∑ j ∈ ({i - 1, i + 1} : Finset ℕ), pathWeight i j
      ≤ ∑ _j ∈ ({i - 1, i + 1} : Finset ℕ), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by rw [pathWeight_def]; split_ifs <;> norm_num
    _ = (({i - 1, i + 1} : Finset ℕ).card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast (Finset.card_insert_le (i - 1) {i + 1}).trans (by simp)

/-- Rapidly growing nearest-neighbor half-line graph weight on $\mathbb{N}$ with
$b(i, j) = 4^{\min(i, j) + 1}$ for $|i - j| = 1$ and $0$ otherwise, exhibiting finite-time
explosion under unit vertex measure $m \equiv 1$. -/
@[expose] def natExplosiveWeight (i j : ℕ) : ℝ :=
  if j = i + 1 ∨ i = j + 1 then (4 : ℝ) ^ (min i j + 1) else 0

lemma natExplosiveWeight_def (i j : ℕ) :
    natExplosiveWeight i j = if j = i + 1 ∨ i = j + 1 then (4 : ℝ) ^ (min i j + 1) else 0 :=
  rfl

@[simp, grind =]
lemma natExplosiveWeight_apply (i j : ℕ) :
    natExplosiveWeight i j = if j = i + 1 ∨ i = j + 1 then (4 : ℝ) ^ (min i j + 1) else 0 :=
  rfl

/-- `natExplosiveWeight` is a valid locally summable graph weight on $\mathbb{N}$. -/
theorem isGraphWeight_natExplosiveWeight : IsGraphWeight natExplosiveWeight :=
  isGraphWeight_of_natNearestNeighbor
    (fun i j ↦ by rw [natExplosiveWeight_def]; split_ifs <;> positivity)
    (fun i j ↦ by simp only [natExplosiveWeight_def, min_comm i j, or_comm])
    (fun i j h ↦ by rw [natExplosiveWeight_def]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h)

/-- `natExplosiveWeight` is locally finite on $\mathbb{N}$. -/
theorem isLocallyFiniteWeight_natExplosiveWeight : IsLocallyFiniteWeight natExplosiveWeight :=
  isLocallyFiniteWeight_of_natNearestNeighbor fun i j h ↦ by
    rw [natExplosiveWeight_def]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- The combinatorial support graph of `natExplosiveWeight` on $\mathbb{N}$ is connected. -/
theorem connected_supportGraph_natExplosiveWeight :
    (supportGraph natExplosiveWeight isGraphWeight_natExplosiveWeight).Connected :=
  connected_of_natSuccAdj isGraphWeight_natExplosiveWeight fun k ↦ by
    rw [natExplosiveWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]; positivity

/-- The explosive half-line $(\mathbb{N}, \mathrm{natExplosiveWeight}, 1)$ is **not**
stochastically complete. -/
theorem not_isStochasticallyComplete_natExplosiveWeight :
    ¬ IsStochasticallyComplete natExplosiveWeight (fun _ ↦ 1) := by
  rw [isStochasticallyComplete_iff_hasWeakOmoriYau isGraphWeight_natExplosiveWeight
    isLocallyFiniteWeight_natExplosiveWeight (fun _ ↦ zero_lt_one), not_hasWeakOmoriYau_iff]
  let f : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) / (4 : ℝ) ^ (k + 1)
  have hf_step : ∀ n : ℕ, f (n + 1) - f n = ((n : ℝ) + 1) / (4 : ℝ) ^ (n + 1) := fun n ↦ by
    simp [f, Finset.sum_range_succ]
  have hlin_le_pow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ r ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
      rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) (r + 1)]; linarith
  have hgeom_sum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc f n ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦
            (div_le_div_of_nonneg_right (hlin_le_pow k) (by positivity)).trans_eq
              (by rw [← div_pow]; norm_num)
      _ = 1 - (1 / 2 : ℝ) ^ n := hgeom_sum n
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
  have hf_lap : ∀ n : ℕ, weightedFormalLaplacian natExplosiveWeight (fun _ ↦ 1) f n = -1 := by
    intro n
    cases n with
    | zero =>
      rw [weightedFormalLaplacian_eq_sum_of_subset (S := {1}) (fun _ ↦ 1) f fun j hj ↦ by
        rw [natExplosiveWeight_def] at hj; simp only [Finset.mem_singleton]
        by_contra hne
        exact hj (ite_eq_right_iff.mpr fun hadj ↦ False.elim (hne (by omega)))]
      rw [Finset.sum_singleton, inv_one, one_mul, natExplosiveWeight_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
      have hf01 : f 0 - f 1 = -(1 / 4) := by linarith [hf_step 0]
      rw [hf01]; norm_num
    | succ r =>
      rw [weightedFormalLaplacian_eq_sum_of_subset (S := {r, r + 2}) (fun _ ↦ 1) f fun j hj ↦ by
        rw [natExplosiveWeight_def] at hj
        by_contra hne
        exact hj (ite_eq_right_iff.mpr fun hadj ↦
          False.elim (hne (by simpa using mem_natNeighborFinset hadj)))]
      rw [Finset.sum_pair (by omega : r ≠ r + 2), inv_one, one_mul]
      have hb_left : natExplosiveWeight (r + 1) r = (4 : ℝ) ^ (r + 1) := by
        rw [natExplosiveWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]
        congr 1; omega
      have hb_right : natExplosiveWeight (r + 1) (r + 2) = (4 : ℝ) ^ (r + 2) := by
        rw [natExplosiveWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
        congr 1; omega
      have hs : f (r + 2) - f (r + 1) = ((r : ℝ) + 2) / (4 : ℝ) ^ (r + 2) := by
        convert hf_step (r + 1) using 2; push_cast; ring
      have hd_right : f (r + 1) - f (r + 2) = -(((r : ℝ) + 2) / (4 : ℝ) ^ (r + 2)) := by linarith
      rw [hb_left, hb_right, hf_step r, hd_right, mul_div_cancel₀ _ (by positivity),
        mul_neg, mul_div_cancel₀ _ (by positivity)]; ring
  refine ⟨f, hf_bdd, 0, ⟨1, ?_⟩, 1, zero_lt_one, fun n _ ↦ by rw [hf_lap n]⟩
  simp [f]

end CriteriaAndBenchmarks

end WeightedGraph
