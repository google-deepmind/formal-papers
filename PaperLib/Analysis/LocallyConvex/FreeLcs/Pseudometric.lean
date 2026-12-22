module

public import PaperLib.Analysis.LocallyConvex.FreeLcs.Basic
public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Arens--Eells Seminorms, Kantorovich--Rubinstein Duality, and the Tkachenko--Uspenskij Embedding

This module develops the pseudometric duality theory of the free locally convex space
`FreeLocallyConvexSpace X` ($L(X)$) and the free abelian topological group
`FreeAbelianTopologicalGroup X` ($A(X)$):

1. **Pseudometrics and the Arens--Eells seminorm**: `FreeLocallyConvexSpace.IsPseudoMetric`,
   `FreeLocallyConvexSpace.IsContinuousPseudoMetric`,
   `PaperLib.TopologicalSpace.ContinuousPseudometric`, and `arensEellsSeminorm d hd` on
   `zeroSubspace X` ($L_0(X)$), defined as the infimum of $\sum |c_i| d(x_i, y_i)$ over
   representations $v = \sum c_i (\mathrm{of}\,x_i - \mathrm{of}\,y_i)$.
2. **Kantorovich--Rubinstein duality**: Hahn--Banach duality identifying
   `arensEellsSeminorm d hd v` with the supremum of $|\langle v, f \rangle|$ over all
   $d$-nonexpansive functions $f : X \to \mathbb{R}$, and evaluating
   `arensEellsSeminorm d hd (of x - of y) = d x y`.
3. **Transportation integrality and $A_0(X)$**: `arensEellsInt d hd` on
   `FreeAbelianTopologicalGroup.zeroAddSubgroup X` ($A_0(X)$) via integer representations,
   equality `arensEellsInt_eq_arensEellsSeminorm` proved via Birkhoff's doubly-stochastic
   polytope theorem and geometric Hahn--Banach separation, the scaling identity
   $\overline{d}(nt) = |n|\overline{d}(t)$, and the support lower bound.
4. **Seminorm generation of $L_0(X)$**: continuity of `arensEellsSeminorm d` for every
   continuous pseudometric `d` and `withSeminorms_arensEellsSeminorm`.
5. **Tkachenko--Uspenskij embedding**: `isEmbedding_toFreeLcs`, proving that the canonical map
   `toFreeLcs X : FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace X` is a topological
   embedding for every topological space `X` via Birkhoff--Kakutani invariant pseudometrics on
   $A(X)$ and integrality on $A_0(X)$.

## Main declarations

- `FreeLocallyConvexSpace.IsPseudoMetric`, `FreeLocallyConvexSpace.IsContinuousPseudoMetric`,
  `FreeLocallyConvexSpace.IsContinuousPseudoMetric.toContinuousPseudometric`,
  `PaperLib.TopologicalSpace.ContinuousPseudometric.isContinuousPseudoMetric`
- `FreeLocallyConvexSpace.arensEellsSeminorm`,
  `FreeLocallyConvexSpace.arensEellsSeminorm_of_sub_of`,
  `FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz`,
  `FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz_at`
- `FreeLocallyConvexSpace.arensEellsInt`,
  `FreeLocallyConvexSpace.arensEellsInt_eq_arensEellsSeminorm`,
  `FreeLocallyConvexSpace.arensEellsInt_zsmul`, `FreeLocallyConvexSpace.arensEellsInt_of_sub_of`,
  `FreeLocallyConvexSpace.le_arensEellsInt_of_mem_support`
- `FreeLocallyConvexSpace.continuous_arensEellsSeminorm`,
  `FreeLocallyConvexSpace.withSeminorms_arensEellsSeminorm`
- `FreeLocallyConvexSpace.isEmbedding_toFreeLcs`

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open Filter Set Topology
open scoped NNReal Pointwise

/-! ### Pseudometrics and continuous pseudometrics -/

namespace FreeLocallyConvexSpace

/-- A real-valued binary function `d : X → X → ℝ` is a **pseudometric** if it is nonnegative,
vanishes on the diagonal, is symmetric, and satisfies the triangle inequality. -/
@[mk_iff]
structure IsPseudoMetric {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Nonnegativity of `d`. -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- Vanishing of `d` on the diagonal. -/
  self : ∀ x, d x x = 0
  /-- Symmetry of `d`. -/
  symm : ∀ x y, d x y = d y x
  /-- Triangle inequality for `d`. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace IsPseudoMetric

/-- The distance function of a `PseudoMetricSpace` is a pseudometric. -/
theorem dist {X : Type*} [PseudoMetricSpace X] : IsPseudoMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_self, dist_comm, dist_triangle⟩

/-- Pulling back a pseudometric along any function yields a pseudometric. -/
theorem comp {X Y : Type*} {d : X → X → ℝ} (hd : IsPseudoMetric d) (f : Y → X) :
    IsPseudoMetric fun y₁ y₂ ↦ d (f y₁) (f y₂) :=
  ⟨fun y₁ y₂ ↦ hd.nonneg (f y₁) (f y₂), fun y ↦ hd.self (f y),
    fun y₁ y₂ ↦ hd.symm (f y₁) (f y₂), fun y₁ y₂ y₃ ↦ hd.triangle (f y₁) (f y₂) (f y₃)⟩

/-- Pointwise sum of two pseudometrics is a pseudometric. -/
theorem add {X : Type*} {d₁ d₂ : X → X → ℝ} (h₁ : IsPseudoMetric d₁) (h₂ : IsPseudoMetric d₂) :
    IsPseudoMetric fun x y ↦ d₁ x y + d₂ x y :=
  ⟨fun x y ↦ add_nonneg (h₁.nonneg x y) (h₂.nonneg x y),
    fun x ↦ by rw [h₁.self, h₂.self, add_zero],
    fun x y ↦ by rw [h₁.symm, h₂.symm],
    fun x y z ↦ by linarith [h₁.triangle x y z, h₂.triangle x y z]⟩

/-- Finite sum of pseudometrics is a pseudometric. -/
theorem finsetSum {ι X : Type*} (s : Finset ι) {d : ι → X → X → ℝ}
    (hd : ∀ i ∈ s, IsPseudoMetric (d i)) : IsPseudoMetric fun x y ↦ ∑ i ∈ s, d i x y :=
  ⟨fun x y ↦ Finset.sum_nonneg fun i hi ↦ (hd i hi).nonneg x y,
    fun x ↦ Finset.sum_eq_zero fun i hi ↦ (hd i hi).self x,
    fun x y ↦ Finset.sum_congr rfl fun i hi ↦ (hd i hi).symm x y,
    fun x y z ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i hi ↦
      (hd i hi).triangle x y z⟩

/-- The square root `√d` of a pseudometric `d` is a pseudometric. -/
theorem sqrt {X : Type*} {d : X → X → ℝ} (hd : IsPseudoMetric d) :
    IsPseudoMetric fun x y ↦ Real.sqrt (d x y) where
  nonneg _ _ := Real.sqrt_nonneg _
  self x := by rw [hd.self, Real.sqrt_zero]
  symm x y := by rw [hd.symm]
  triangle x y z := by
    have h1 : Real.sqrt (d x z) ≤ Real.sqrt (d x y + d y z) :=
      Real.sqrt_le_sqrt (hd.triangle x y z)
    have h2 : Real.sqrt (d x y + d y z) ≤ Real.sqrt (d x y) + Real.sqrt (d y z) := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      calc d x y + d y z = Real.sqrt (d x y) ^ 2 + Real.sqrt (d y z) ^ 2 := by
            rw [Real.sq_sqrt (hd.nonneg x y), Real.sq_sqrt (hd.nonneg y z)]
        _ ≤ (Real.sqrt (d x y) + Real.sqrt (d y z)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (d x y), Real.sqrt_nonneg (d y z)]
    exact h1.trans h2

/-- Reverse triangle inequality `|d x z - d y z| ≤ d x y`. -/
theorem abs_sub_le_left {X : Type*} {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y z : X) :
    |d x z - d y z| ≤ d x y :=
  abs_sub_le_iff.mpr ⟨by linarith [hd.triangle x y z], by linarith [hd.triangle y x z, hd.symm x y]⟩

end IsPseudoMetric

/-- A **continuous pseudometric** on a topological space `X` is a pseudometric
`d : X → X → ℝ` that is jointly continuous on `X × X`. -/
@[mk_iff]
structure IsContinuousPseudoMetric {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) : Prop
    extends IsPseudoMetric d where
  /-- Joint continuity of `d` on `X × X`. -/
  continuous : Continuous fun p : X × X ↦ d p.1 p.2

namespace IsContinuousPseudoMetric

/-- The distance function of a `PseudoMetricSpace` is a continuous pseudometric. -/
theorem dist {X : Type*} [PseudoMetricSpace X] : IsContinuousPseudoMetric (dist : X → X → ℝ) where
  toIsPseudoMetric := IsPseudoMetric.dist
  continuous := continuous_dist

/-- Pulling back a continuous pseudometric along a continuous map yields a continuous
pseudometric. -/
theorem comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {d : X → X → ℝ}
    (hd : IsContinuousPseudoMetric d) (f : C(Y, X)) :
    IsContinuousPseudoMetric fun y₁ y₂ ↦ d (f y₁) (f y₂) where
  toIsPseudoMetric := hd.toIsPseudoMetric.comp f
  continuous := hd.continuous.comp (f.continuous.prodMap f.continuous)

/-- Finite sum of continuous pseudometrics is a continuous pseudometric. -/
theorem finsetSum {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {d : ι → X → X → ℝ}
    (hd : ∀ i ∈ s, IsContinuousPseudoMetric (d i)) :
    IsContinuousPseudoMetric fun x y ↦ ∑ i ∈ s, d i x y where
  toIsPseudoMetric := IsPseudoMetric.finsetSum s fun i hi ↦ (hd i hi).toIsPseudoMetric
  continuous := continuous_finsetSum s fun i hi ↦ (hd i hi).continuous

/-- The square root `√d` of a continuous pseudometric `d` is a continuous pseudometric. -/
theorem sqrt {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsContinuousPseudoMetric d) :
    IsContinuousPseudoMetric fun x y ↦ Real.sqrt (d x y) where
  toIsPseudoMetric := hd.toIsPseudoMetric.sqrt
  continuous := Real.continuous_sqrt.comp hd.continuous

/-- Bundle a `FreeLocallyConvexSpace.IsContinuousPseudoMetric d` into a
`PaperLib.TopologicalSpace.ContinuousPseudometric X`. -/
@[expose] def toContinuousPseudometric {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsContinuousPseudoMetric d) : PaperLib.TopologicalSpace.ContinuousPseudometric X where
  dist := d; dist_self := hd.self; dist_comm := hd.symm; dist_triangle := hd.triangle
  continuous_dist := hd.continuous

/-- The underlying distance function of `hd.toContinuousPseudometric` is `d`. -/
@[simp]
theorem toContinuousPseudometric_dist {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsContinuousPseudoMetric d) (x y : X) :
    hd.toContinuousPseudometric.dist x y = d x y := rfl

/-- Applying `hd.toContinuousPseudometric` to `(x, y)` evaluates to `d x y`. -/
theorem toContinuousPseudometric_apply {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsContinuousPseudoMetric d) (x y : X) :
    hd.toContinuousPseudometric x y = d x y := rfl

end IsContinuousPseudoMetric

end FreeLocallyConvexSpace

namespace PaperLib.TopologicalSpace.ContinuousPseudometric

/-- View a `PaperLib.TopologicalSpace.ContinuousPseudometric X` as satisfying
`FreeLocallyConvexSpace.IsContinuousPseudoMetric ψ.dist`. -/
theorem isContinuousPseudoMetric {X : Type*} [TopologicalSpace X]
    (ψ : ContinuousPseudometric X) :
    FreeLocallyConvexSpace.IsContinuousPseudoMetric ψ.dist where
  nonneg := ψ.dist_nonneg; self := ψ.dist_self; symm := ψ.dist_comm
  triangle := ψ.dist_triangle; continuous := ψ.continuous_dist

end PaperLib.TopologicalSpace.ContinuousPseudometric

namespace FreeLocallyConvexSpace

/-! ### Arens--Eells seminorm on `zeroSubspace X` -/

section ArensEellsSeminorm

private def reprCost {X : Type u} (d : X → X → ℝ) (l : List (ℝ × X × X)) : ℝ :=
  (l.map fun t ↦ |t.1| * d t.2.1 t.2.2).sum

private lemma reprCost_nonneg {X : Type u} {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (l : List (ℝ × X × X)) : 0 ≤ reprCost d l := by
  unfold reprCost
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mul_nonneg (abs_nonneg t.1) (hd.nonneg t.2.1 t.2.2)

private lemma reprCost_cons {X : Type u} (d : X → X → ℝ) (a : ℝ × X × X)
    (l : List (ℝ × X × X)) :
    reprCost d (a :: l) = |a.1| * d a.2.1 a.2.2 + reprCost d l := rfl

private lemma reprCost_append {X : Type u} (d : X → X → ℝ) (l₁ l₂ : List (ℝ × X × X)) :
    reprCost d (l₁ ++ l₂) = reprCost d l₁ + reprCost d l₂ := by
  simp [reprCost, List.map_append, List.sum_append]

private lemma reprCost_neg {X : Type u} (d : X → X → ℝ) (l : List (ℝ × X × X)) :
    reprCost d (l.map fun t ↦ (-t.1, t.2)) = reprCost d l := by
  simp [reprCost, List.map_map, Function.comp_def, abs_neg]

private lemma reprCost_smul {X : Type u} (d : X → X → ℝ) (c : ℝ) (l : List (ℝ × X × X)) :
    reprCost d (l.map fun t ↦ (c * t.1, t.2)) = |c| * reprCost d l := by
  induction l with
  | nil => simp [reprCost]
  | cons a t ih =>
    simp [reprCost_cons, abs_mul] at ih ⊢
    linarith

private lemma reprCost_le_smul_of_le {X : Type u} {d₁ d₂ : X → X → ℝ} {C : ℝ≥0}
    (hC : ∀ x y, d₁ x y ≤ (C : ℝ) * d₂ x y) (l : List (ℝ × X × X)) :
    reprCost d₁ l ≤ (C : ℝ) * reprCost d₂ l := by
  induction l with
  | nil => simp [reprCost]
  | cons a t ih =>
    simp only [reprCost_cons, mul_add] at ih ⊢
    refine add_le_add ?_ ih
    rw [← mul_assoc, mul_comm (C : ℝ) |a.1|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC a.2.1 a.2.2) (abs_nonneg a.1)

variable {X : Type u} [TopologicalSpace X]

private def evalRepr (l : List (ℝ × X × X)) : zeroSubspace X :=
  (l.map fun t ↦ t.1 • ⟨of t.2.1 - of t.2.2, of_sub_of_mem_zeroSubspace t.2.1 t.2.2⟩).sum

private lemma evalRepr_nil : evalRepr (X := X) [] = 0 := rfl

private lemma evalRepr_cons (a : ℝ × X × X) (l : List (ℝ × X × X)) :
    evalRepr (a :: l) =
      a.1 • ⟨of a.2.1 - of a.2.2, of_sub_of_mem_zeroSubspace a.2.1 a.2.2⟩ + evalRepr l := rfl

private lemma evalRepr_append (l₁ l₂ : List (ℝ × X × X)) :
    evalRepr (l₁ ++ l₂) = evalRepr l₁ + evalRepr l₂ := by
  simp [evalRepr, List.map_append, List.sum_append]

private lemma evalRepr_neg (l : List (ℝ × X × X)) :
    evalRepr (l.map fun t ↦ (-t.1, t.2)) = -evalRepr l := by
  induction l with
  | nil => simp [evalRepr]
  | cons a t ih =>
    rw [List.map_cons, evalRepr_cons, evalRepr_cons, ih, neg_smul]
    abel

private lemma evalRepr_smul (c : ℝ) (l : List (ℝ × X × X)) :
    evalRepr (l.map fun t ↦ (c * t.1, t.2)) = c • evalRepr l := by
  induction l with
  | nil => simp [evalRepr]
  | cons a t ih =>
    rw [List.map_cons, evalRepr_cons, evalRepr_cons, ih, smul_add, mul_smul]

private lemma exists_evalRepr_finset_sum (S : Finset X) (c : X → ℝ) (x₀ : X) :
    ∃ l : List (ℝ × X × X),
      (evalRepr l : FreeLocallyConvexSpace X) = ∑ x ∈ S, c x • (of x - of x₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [evalRepr]⟩
  | @insert a s ha ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(c a, a, x₀) :: l, ?_⟩
    rw [evalRepr_cons, Finset.sum_insert ha]
    push_cast
    rw [hl]

private lemma exists_evalRepr_eq (v : zeroSubspace X) :
    ∃ l : List (ℝ × X × X), evalRepr l = v := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    obtain ⟨l, hl⟩ := exists_evalRepr_finset_sum
      (toFinsupp (v : FreeLocallyConvexSpace X)).support
      (fun x ↦ toFinsupp (v : FreeLocallyConvexSpace X) x) x₀
    exact ⟨l, Subtype.ext (hl.trans (zeroSubspace_coe_eq_sum_sub v x₀).symm)⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨[], Subsingleton.elim _ _⟩

private lemma bddBelow_reprCost {d : X → X → ℝ} (hd : IsPseudoMetric d) (v : zeroSubspace X) :
    BddBelow (reprCost d '' { l : List (ℝ × X × X) | evalRepr l = v }) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, _, rfl⟩
  exact reprCost_nonneg hd l

private lemma reprCost_set_nonempty (d : X → X → ℝ) (v : zeroSubspace X) :
    (reprCost d '' { l : List (ℝ × X × X) | evalRepr l = v }).Nonempty :=
  let ⟨l, hl⟩ := exists_evalRepr_eq v
  ⟨reprCost d l, Set.mem_image_of_mem _ hl⟩

private def arensEellsVal (d : X → X → ℝ) (v : zeroSubspace X) : ℝ :=
  sInf (reprCost d '' { l : List (ℝ × X × X) | evalRepr l = v })

private lemma arensEellsVal_zero {d : X → X → ℝ} (hd : IsPseudoMetric d) :
    arensEellsVal d (0 : zeroSubspace X) = 0 := by
  refine le_antisymm
    (csInf_le (bddBelow_reprCost hd 0) ⟨[], evalRepr_nil, by simp [reprCost]⟩)
    (le_csInf (reprCost_set_nonempty d 0) ?_)
  rintro _ ⟨l, _, rfl⟩
  exact reprCost_nonneg hd l

private lemma arensEellsVal_add_le {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (u v : zeroSubspace X) :
    arensEellsVal d (u + v) ≤ arensEellsVal d u + arensEellsVal d v := by
  have h1 : ∀ r₂ ∈ reprCost d '' { l | evalRepr l = v },
      arensEellsVal d (u + v) - r₂ ≤ arensEellsVal d u := by
    rintro _ ⟨l₂, hl₂, rfl⟩
    refine le_csInf (reprCost_set_nonempty d u) ?_
    rintro _ ⟨l₁, hl₁, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl₁ hl₂
    have hle : arensEellsVal d (u + v) ≤ reprCost d (l₁ ++ l₂) :=
      csInf_le (bddBelow_reprCost hd (u + v))
        (Set.mem_image_of_mem _ (by simp only [Set.mem_ofPred_eq]; rw [evalRepr_append, hl₁, hl₂]))
    rw [reprCost_append] at hle
    linarith
  have h2 : arensEellsVal d (u + v) - arensEellsVal d u ≤ arensEellsVal d v := by
    refine le_csInf (reprCost_set_nonempty d v) fun r₂ hr₂ ↦ ?_
    linarith [h1 r₂ hr₂]
  linarith

private lemma arensEellsVal_neg_le {d : X → X → ℝ} (hd : IsPseudoMetric d) (v : zeroSubspace X) :
    arensEellsVal d (-v) ≤ arensEellsVal d v := by
  refine le_csInf (reprCost_set_nonempty d v) ?_
  rintro _ ⟨l, hl, rfl⟩
  simp only [Set.mem_ofPred_eq] at hl
  rw [← reprCost_neg d l]
  exact csInf_le (bddBelow_reprCost hd (-v))
    (Set.mem_image_of_mem _ (by simp only [Set.mem_ofPred_eq]; rw [evalRepr_neg, hl]))

private lemma arensEellsVal_smul_le {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (c : ℝ) (v : zeroSubspace X) :
    arensEellsVal d (c • v) ≤ |c| * arensEellsVal d v := by
  by_cases hc : c = 0
  · subst hc; simp [arensEellsVal_zero hd]
  · have hpos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hpos]
    refine le_csInf (reprCost_set_nonempty d v) ?_
    rintro _ ⟨l, hl, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl
    have hle : arensEellsVal d (c • v) ≤ reprCost d (l.map fun t ↦ (c * t.1, t.2)) :=
      csInf_le (bddBelow_reprCost hd (c • v))
        (Set.mem_image_of_mem _ (by simp only [Set.mem_ofPred_eq]; rw [evalRepr_smul, hl]))
    rw [reprCost_smul] at hle
    exact (div_le_iff₀' hpos).mpr hle

/-- The **Arens--Eells seminorm** $\overline{d}$ on the augmentation hyperplane
`zeroSubspace X`, defined for a pseudometric `d : X → X → ℝ` as the infimum of
$\sum_i |c_i| d(x_i, y_i)$ over all finite real representations
$v = \sum_i c_i (\mathrm{of}\,x_i - \mathrm{of}\,y_i)$. -/
def arensEellsSeminorm (d : X → X → ℝ) (hd : IsPseudoMetric d) : Seminorm ℝ (zeroSubspace X) where
  toFun := arensEellsVal d
  map_zero' := arensEellsVal_zero hd
  add_le' := arensEellsVal_add_le hd
  neg' v := le_antisymm (arensEellsVal_neg_le hd v) (by simpa using arensEellsVal_neg_le hd (-v))
  smul' c v := by
    by_cases hc : c = 0
    · subst hc; simp [arensEellsVal_zero hd]
    · refine le_antisymm (arensEellsVal_smul_le hd c v) ?_
      have hrev := arensEellsVal_smul_le hd c⁻¹ (c • v)
      rw [inv_smul_smul₀ hc, abs_inv] at hrev
      have hpos : 0 < |c| := abs_pos.mpr hc
      calc |c| * arensEellsVal d v
          ≤ |c| * (|c|⁻¹ * arensEellsVal d (c • v)) := mul_le_mul_of_nonneg_left hrev hpos.le
        _ = arensEellsVal d (c • v) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma arensEellsSeminorm_le_reprCost {d : X → X → ℝ} (hd : IsPseudoMetric d)
    {l : List (ℝ × X × X)} {v : zeroSubspace X} (hl : evalRepr l = v) :
    arensEellsSeminorm d hd v ≤ reprCost d l :=
  csInf_le (bddBelow_reprCost hd v) (Set.mem_image_of_mem _ hl)

/-- Upper bound `arensEellsSeminorm d hd (of x - of y) ≤ d x y`. -/
theorem arensEellsSeminorm_of_sub_of_le {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    arensEellsSeminorm d hd ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ ≤ d x y := by
  have hrep : evalRepr [(1, x, y)] = ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ := by
    simp [evalRepr]
  simpa [reprCost] using arensEellsSeminorm_le_reprCost hd hrep

private lemma evalFun_evalRepr (f : X → ℝ) (l : List (ℝ × X × X)) :
    evalFun f (evalRepr l : FreeLocallyConvexSpace X) =
      (l.map fun t ↦ t.1 * (f t.2.1 - f t.2.2)).sum := by
  induction l with
  | nil => simp [evalRepr]
  | cons a t ih =>
    rw [evalRepr_cons, List.map_cons, List.sum_cons]
    push_cast
    rw [map_add, map_smul, map_sub, evalFun_of, evalFun_of, smul_eq_mul, ih]

private lemma list_abs_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_sum_abs_mul_le {X : Type u} {d f_diff : X → X → ℝ}
    (hf : ∀ x y, |f_diff x y| ≤ d x y) (l : List (ℝ × X × X)) :
    (l.map fun t ↦ |t.1 * f_diff t.2.1 t.2.2|).sum ≤ reprCost d l := by
  induction l with
  | nil => simp [reprCost]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, reprCost_cons]
    exact add_le_add
      (by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hf a.2.1 a.2.2) (abs_nonneg a.1))
      ih

/-- **Weak Kantorovich--Rubinstein inequality**: every `d`-nonexpansive function `f : X → ℝ`
satisfies `|evalFun f v.1| ≤ arensEellsSeminorm d hd v`. -/
theorem abs_evalFun_le_arensEellsSeminorm {d : X → X → ℝ} (hd : IsPseudoMetric d)
    {f : X → ℝ} (hf : ∀ x y, |f x - f y| ≤ d x y) (v : zeroSubspace X) :
    |evalFun f (v : FreeLocallyConvexSpace X)| ≤ arensEellsSeminorm d hd v := by
  change |evalFun f (v : FreeLocallyConvexSpace X)| ≤ arensEellsVal d v
  refine le_csInf (reprCost_set_nonempty d v) ?_
  rintro _ ⟨l, hl, rfl⟩
  simp only [Set.mem_ofPred_eq] at hl
  rw [← hl, evalFun_evalRepr]
  calc |(l.map fun t ↦ t.1 * (f t.2.1 - f t.2.2)).sum|
      ≤ ((l.map fun t ↦ t.1 * (f t.2.1 - f t.2.2)).map abs).sum := list_abs_sum_le _
    _ = (l.map fun t ↦ |t.1 * (f t.2.1 - f t.2.2)|).sum := by rw [List.map_map]; rfl
    _ ≤ reprCost d l := list_sum_abs_mul_le hf l

/-- Evaluation of the Arens--Eells seminorm on a generator difference:
`arensEellsSeminorm d hd (of x - of y) = d x y`. -/
@[simp, grind =]
theorem arensEellsSeminorm_of_sub_of {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    arensEellsSeminorm d hd ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ = d x y := by
  refine le_antisymm (arensEellsSeminorm_of_sub_of_le hd x y) ?_
  have hlip : ∀ a b : X, |d x a - d x b| ≤ d a b := fun a b ↦ by
    rw [hd.symm x a, hd.symm x b]
    exact hd.abs_sub_le_left a b x
  have h := abs_evalFun_le_arensEellsSeminorm hd hlip ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩
  simpa [map_sub, evalFun_of, hd.self, abs_of_nonneg (hd.nonneg x y)] using h

/-- **Pointed Kantorovich--Rubinstein duality**: for any basepoint `x₀ : X` and
`v : zeroSubspace X`, `arensEellsSeminorm d hd v` equals the supremum of `|evalFun f v.1|` over
all `d`-nonexpansive functions `f : X → ℝ` vanishing at `x₀`. -/
theorem arensEellsSeminorm_eq_sSup_lipschitz_at {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (x₀ : X) (v : zeroSubspace X) :
    arensEellsSeminorm d hd v =
      sSup { r : ℝ | ∃ f : X → ℝ, f x₀ = 0 ∧ (∀ x y, |f x - f y| ≤ d x y) ∧
        |evalFun f (v : FreeLocallyConvexSpace X)| = r } := by
  let S : Set ℝ := { r : ℝ | ∃ f : X → ℝ, f x₀ = 0 ∧ (∀ x y, |f x - f y| ≤ d x y) ∧
    |evalFun f (v : FreeLocallyConvexSpace X)| = r }
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, rfl, fun _ _ ↦ by simpa using hd.nonneg _ _,
    by simp [evalFun_eq_sum]⟩
  have hS_bdd : BddAbove S := ⟨arensEellsSeminorm d hd v, by
    rintro _ ⟨f, _, hf, rfl⟩
    exact abs_evalFun_le_arensEellsSeminorm hd hf v⟩
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · let p := arensEellsSeminorm d hd
    let _ : SeminormedAddCommGroup (zeroSubspace X) := p.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (zeroSubspace X) :=
      { norm_smul_le := fun c u ↦ (map_smul_eq_mul p c u).le }
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ v
    let f : X → ℝ := fun x ↦ g ⟨of x - of x₀, of_sub_of_mem_zeroSubspace x x₀⟩
    have hf_zero : f x₀ = 0 := by
      have h0 : (⟨of x₀ - of x₀, of_sub_of_mem_zeroSubspace x₀ x₀⟩ : zeroSubspace X) = 0 :=
        Subtype.ext (sub_self _)
      simp only [f, h0, map_zero]
    have hf_lip : ∀ x y, |f x - f y| ≤ d x y := fun x y ↦ by
      have hdiff : f x - f y = g ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ := by
        rw [← map_sub]; congr 1; ext; simp [sub_sub_sub_cancel_right]
      rw [hdiff]
      calc |g ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩|
          ≤ ‖g‖ * ‖(⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ : zeroSubspace X)‖ :=
            g.le_opNorm _
        _ ≤ 1 * p ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ :=
            mul_le_mul_of_nonneg_right hg_norm (apply_nonneg p _)
        _ = d x y := by rw [one_mul, arensEellsSeminorm_of_sub_of]
    have hgv : evalFun f (v : FreeLocallyConvexSpace X) = p v := by
      have hsum : v = ∑ x ∈ (toFinsupp (v : FreeLocallyConvexSpace X)).support,
          (toFinsupp (v : FreeLocallyConvexSpace X) x) •
            ⟨of x - of x₀, of_sub_of_mem_zeroSubspace x x₀⟩ := by
        apply Subtype.ext; simpa using zeroSubspace_coe_eq_sum_sub v x₀
      have hg_eq : g v = evalFun f (v : FreeLocallyConvexSpace X) := by
        conv_lhs => rw [hsum]
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [evalFun_eq_sum]
        simp [f]
      exact hg_eq.symm.trans hg_val
    refine le_csSup hS_bdd ⟨f, hf_zero, hf_lip, ?_⟩
    rw [hgv, abs_of_nonneg (apply_nonneg p v)]
  · rintro _ ⟨f, _, hf, rfl⟩
    exact abs_evalFun_le_arensEellsSeminorm hd hf v

/-- **Kantorovich--Rubinstein duality**: for any pseudometric `d : X → X → ℝ` and
`v : zeroSubspace X`, `arensEellsSeminorm d hd v` equals the supremum of `|evalFun f v.1|` over
all `d`-nonexpansive functions `f : X → ℝ`. -/
theorem arensEellsSeminorm_eq_sSup_lipschitz {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (v : zeroSubspace X) :
    arensEellsSeminorm d hd v =
      sSup { r : ℝ | ∃ f : X → ℝ, (∀ x y, |f x - f y| ≤ d x y) ∧
        |evalFun f (v : FreeLocallyConvexSpace X)| = r } := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let S : Set ℝ := { r : ℝ | ∃ f : X → ℝ, (∀ x y, |f x - f y| ≤ d x y) ∧
      |evalFun f (v : FreeLocallyConvexSpace X)| = r }
    have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hd.nonneg _ _,
      by simp [evalFun_eq_sum]⟩
    have hS_bdd : BddAbove S := ⟨arensEellsSeminorm d hd v, by
      rintro _ ⟨f, hf, rfl⟩
      exact abs_evalFun_le_arensEellsSeminorm hd hf v⟩
    refine le_antisymm ?_ (csSup_le hS_ne ?_)
    · rw [arensEellsSeminorm_eq_sSup_lipschitz_at hd x₀ v]
      refine csSup_le ⟨0, fun _ ↦ 0, rfl, fun _ _ ↦ by simpa using hd.nonneg _ _,
        by simp [evalFun_eq_sum]⟩ ?_
      rintro r ⟨f, _, hf, rfl⟩
      exact le_csSup hS_bdd ⟨f, hf, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact abs_evalFun_le_arensEellsSeminorm hd hf v
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp [map_zero]

/-- Monotonicity of `arensEellsSeminorm` under pointwise scalar domination `d₁ ≤ C • d₂`. -/
theorem arensEellsSeminorm_le_smul_of_le {d₁ d₂ : X → X → ℝ} (h₁ : IsPseudoMetric d₁)
    (h₂ : IsPseudoMetric d₂) {C : ℝ≥0} (hC : ∀ x y, d₁ x y ≤ (C : ℝ) * d₂ x y) :
    arensEellsSeminorm d₁ h₁ ≤ C • arensEellsSeminorm d₂ h₂ := by
  intro v
  change arensEellsVal d₁ v ≤ (C : ℝ) * arensEellsVal d₂ v
  by_cases hC0 : C = 0
  · subst hC0
    have hzero : ∀ x y, d₁ x y = 0 := fun x y ↦ le_antisymm (by simpa using hC x y) (h₁.nonneg x y)
    have hv : arensEellsVal d₁ v ≤ 0 := by
      obtain ⟨l, hl⟩ := exists_evalRepr_eq v
      have hcost : reprCost d₁ l = 0 := by simp [reprCost, hzero]
      exact hcost ▸ csInf_le (bddBelow_reprCost h₁ v) (Set.mem_image_of_mem _ hl)
    simpa using hv
  · have hpos : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
    rw [← div_le_iff₀' hpos]
    refine le_csInf (reprCost_set_nonempty d₂ v) ?_
    rintro _ ⟨l, hl, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl
    have hle : arensEellsVal d₁ v ≤ reprCost d₁ l :=
      csInf_le (bddBelow_reprCost h₁ v) (Set.mem_image_of_mem _ hl)
    exact (div_le_iff₀' hpos).mpr (hle.trans (reprCost_le_smul_of_le hC l))

end ArensEellsSeminorm

/-! ### Integer representations on `A_0(X)` and transportation integrality -/

section TransportationIntegrality

private def costIntRepr {X : Type u} (d : X → X → ℝ) (l : List (ℤ × X × X)) : ℝ :=
  (l.map fun t ↦ |(t.1 : ℝ)| * d t.2.1 t.2.2).sum

private lemma costIntRepr_nonneg {X : Type u} {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (l : List (ℤ × X × X)) : 0 ≤ costIntRepr d l := by
  unfold costIntRepr
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mul_nonneg (abs_nonneg (t.1 : ℝ)) (hd.nonneg t.2.1 t.2.2)

private lemma flatMap_replicate_length {X : Type u} (L : List X) (g : X → ℕ) :
    (L.flatMap fun x ↦ List.replicate (g x) x).length = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.length_append, List.length_replicate, ih]

private lemma list_sum_eq_fin_sum {X : Type u} {A : Type*} [AddCommMonoid A] (l : List X)
    (g : X → A) : (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, ih]

private lemma sum_finRange_map {A : Type*} [AddCommMonoid A] (M : ℕ) (f : Fin M → A) :
    ((List.finRange M).map f).sum = ∑ i : Fin M, f i := by
  rw [list_sum_eq_fin_sum]
  exact Fintype.sum_equiv (finCongr List.length_finRange) _ _ fun i ↦ by simp

private lemma finset_sum_toList {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

variable {X : Type u} [TopologicalSpace X]

private def evalIntRepr (l : List (ℤ × X × X)) : FreeAbelianTopologicalGroup.zeroAddSubgroup X :=
  (l.map fun t ↦ t.1 •
    ⟨FreeAbelianTopologicalGroup.of t.2.1 - FreeAbelianTopologicalGroup.of t.2.2,
      FreeAbelianTopologicalGroup.of_sub_of_mem_zeroAddSubgroup t.2.1 t.2.2⟩).sum

private lemma evalIntRepr_nil : evalIntRepr (X := X) [] = 0 := rfl

private lemma evalIntRepr_cons (a : ℤ × X × X) (l : List (ℤ × X × X)) :
    evalIntRepr (a :: l) =
      a.1 • ⟨FreeAbelianTopologicalGroup.of a.2.1 - FreeAbelianTopologicalGroup.of a.2.2,
        FreeAbelianTopologicalGroup.of_sub_of_mem_zeroAddSubgroup a.2.1 a.2.2⟩ +
      evalIntRepr l := rfl

private lemma exists_evalIntRepr_finset_sum (S : Finset X) (c : X → ℤ) (x₀ : X) :
    ∃ l : List (ℤ × X × X),
      (evalIntRepr l : FreeAbelianTopologicalGroup X) =
        ∑ x ∈ S, c x • (FreeAbelianTopologicalGroup.of x - FreeAbelianTopologicalGroup.of x₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [evalIntRepr]⟩
  | @insert a s ha ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(c a, a, x₀) :: l, ?_⟩
    rw [evalIntRepr_cons, Finset.sum_insert ha]
    push_cast
    rw [hl]

private lemma exists_evalIntRepr_eq (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    ∃ l : List (ℤ × X × X), evalIntRepr l = t := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    obtain ⟨l, hl⟩ := exists_evalIntRepr_finset_sum
      (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val).support
      (fun x ↦ FreeAddCommGroup.coeff x (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val)) x₀
    exact ⟨l, Subtype.ext
      (hl.trans (FreeAbelianTopologicalGroup.zeroAddSubgroup_coe_eq_sum_sub t x₀).symm)⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Unique (FreeAbelianTopologicalGroup X) := inferInstance
    exact ⟨[], Subsingleton.elim _ _⟩

private lemma bddBelow_costIntRepr {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    BddBelow (costIntRepr d '' { l : List (ℤ × X × X) | evalIntRepr l = t }) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, _, rfl⟩
  exact costIntRepr_nonneg hd l

private lemma costIntRepr_set_nonempty (d : X → X → ℝ)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    (costIntRepr d '' { l : List (ℤ × X × X) | evalIntRepr l = t }).Nonempty :=
  let ⟨l, hl⟩ := exists_evalIntRepr_eq t
  ⟨costIntRepr d l, Set.mem_image_of_mem _ hl⟩

/-- The integer **Arens--Eells seminorm** $\overline{d}$ on the augmentation subgroup
`FreeAbelianTopologicalGroup.zeroAddSubgroup X` ($A_0(X)$), defined as the infimum of
$\sum_i |c_i| d(x_i, y_i)$ over all finite integer representations
$t = \sum_i c_i (\mathrm{of}\,x_i - \mathrm{of}\,y_i)$ with $c_i \in \mathbb{Z}$. -/
def arensEellsInt (d : X → X → ℝ) (_hd : IsPseudoMetric d)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) : ℝ :=
  sInf (costIntRepr d '' { l : List (ℤ × X × X) | evalIntRepr l = t })

private lemma toFreeLcsZero_evalIntRepr (l : List (ℤ × X × X)) :
    toFreeLcsZero X (evalIntRepr l) = evalRepr (l.map fun t ↦ ((t.1 : ℝ), t.2)) := by
  induction l with
  | nil => simp [evalIntRepr, evalRepr]
  | cons a t ih =>
    rw [evalIntRepr_cons, map_add, map_zsmul, ih, List.map_cons, evalRepr_cons]
    congr 1
    ext
    simp [Int.cast_smul_eq_zsmul ℝ]

private lemma arensEellsSeminorm_toFreeLcsZero_le_arensEellsInt {d : X → X → ℝ}
    (hd : IsPseudoMetric d) (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    arensEellsSeminorm d hd (toFreeLcsZero X t) ≤ arensEellsInt d hd t := by
  refine le_csInf (costIntRepr_set_nonempty d t) ?_
  rintro _ ⟨l, hl, rfl⟩
  simp only [Set.mem_ofPred_eq] at hl
  have hcost : reprCost d (l.map fun u ↦ ((u.1 : ℝ), u.2)) = costIntRepr d l := by
    simp [reprCost, costIntRepr, List.map_map, Function.comp_def]
  rw [← hcost]
  exact arensEellsSeminorm_le_reprCost hd (hl ▸ (toFreeLcsZero_evalIntRepr l).symm)

private lemma replicate_map_sum (n : ℕ) (x : X) :
    ((List.replicate n x).map FreeAbelianTopologicalGroup.of).sum =
      (n : ℤ) • FreeAbelianTopologicalGroup.of x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_succ, add_zsmul,
      one_zsmul, add_comm]

private lemma flatMap_replicate_sum (L : List X) (g : X → ℕ) :
    ((L.flatMap fun x ↦ List.replicate (g x) x).map FreeAbelianTopologicalGroup.of).sum =
      (L.map fun x ↦ (g x : ℤ) • FreeAbelianTopologicalGroup.of x).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma exists_balanced_list_repr (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    ∃ (M : ℕ) (p q : Fin M → X), (t : FreeAbelianTopologicalGroup X) =
      ∑ i : Fin M,
        (FreeAbelianTopologicalGroup.of (p i) - FreeAbelianTopologicalGroup.of (q i)) := by
  classical
  let a := FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val
  let S := a.support
  let c : X → ℤ := fun x ↦ FreeAddCommGroup.coeff x a
  let lp := S.toList.flatMap fun x ↦ List.replicate (c x).toNat x
  let lq := S.toList.flatMap fun x ↦ List.replicate (-c x).toNat x
  have hsum0 : ∑ x ∈ S, c x = 0 := FreeAbelianTopologicalGroup.zeroAddSubgroup_sum_coeff_eq_zero t
  have hdiff : ∑ x ∈ S, ((c x).toNat : ℤ) - ∑ x ∈ S, ((-c x).toNat : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ x ∈ S, (((c x).toNat : ℤ) - ((-c x).toNat : ℤ))
        = ∑ x ∈ S, c x := Finset.sum_congr rfl fun x _ ↦ by omega
      _ = 0 := hsum0
  have hnat : ∑ x ∈ S, (c x).toNat = ∑ x ∈ S, (-c x).toNat := by
    have hz : (∑ x ∈ S, ((c x).toNat : ℤ)) = ∑ x ∈ S, ((-c x).toNat : ℤ) := sub_eq_zero.mp hdiff
    exact_mod_cast hz
  have hlen : lp.length = lq.length := by
    rw [flatMap_replicate_length, flatMap_replicate_length, finset_sum_toList, finset_sum_toList]
    exact hnat
  refine ⟨lp.length, fun i ↦ lp[i], fun i ↦ lq[i.cast hlen], ?_⟩
  rw [Finset.sum_sub_distrib, ← list_sum_eq_fin_sum lp FreeAbelianTopologicalGroup.of]
  have hqsum : ∑ i : Fin lp.length, FreeAbelianTopologicalGroup.of lq[i.cast hlen] =
      ∑ j : Fin lq.length, FreeAbelianTopologicalGroup.of lq[j] :=
    Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ ↦ rfl
  rw [hqsum, ← list_sum_eq_fin_sum lq FreeAbelianTopologicalGroup.of, flatMap_replicate_sum,
    flatMap_replicate_sum, finset_sum_toList, finset_sum_toList, ← Finset.sum_sub_distrib]
  apply FreeAbelianTopologicalGroup.toFreeAbelianGroup.injective
  rw [map_sum]
  change a = _
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of a]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sub, map_zsmul, map_zsmul, FreeAbelianTopologicalGroup.toFreeAbelianGroup_of,
    sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  congr 1
  simp only [c]
  omega

private lemma birkhoff_dual_potential {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M → ℝ)
    {μ : ℝ} (hmin : ∀ σ : Equiv.Perm (Fin M), μ ≤ ∑ i : Fin M, c i (σ i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : Fin M → ℝ, (∀ i j, u i - v j ≤ c i j) ∧ μ - ε < ∑ i, u i - ∑ j, v j := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let Φ : (Fin M × Fin M → ℝ) →L[ℝ] (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) :=
    { toFun := fun w ↦
        ((fun i ↦ ∑ j, w (i, j), fun j ↦ ∑ i, w (i, j)), ∑ e : Fin M × Fin M, w e * c e.1 e.2)
      map_add' := fun x y ↦ Prod.ext
        (Prod.ext (funext fun i ↦ by simp [Finset.sum_add_distrib])
          (funext fun j ↦ by simp [Finset.sum_add_distrib]))
        (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun r x ↦ Prod.ext
        (Prod.ext (funext fun i ↦ by simp [Finset.mul_sum])
          (funext fun j ↦ by simp [Finset.mul_sum]))
        (by simp [Finset.mul_sum, mul_assoc])
      cont := by fun_prop }
  have hΦ_apply : ∀ w, Φ w =
      ((fun i ↦ ∑ j, w (i, j), fun j ↦ ∑ i, w (i, j)),
        ∑ e : Fin M × Fin M, w e * c e.1 e.2) := fun _ ↦ rfl
  let K : Set (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) :=
    Φ '' { w : Fin M × Fin M → ℝ | ∀ e, 0 ≤ w e }
  have hK_conv : Convex ℝ K := by
    have hcone : Convex ℝ { w : Fin M × Fin M → ℝ | ∀ e, 0 ≤ w e } := by
      have heq : { w : Fin M × Fin M → ℝ | ∀ e, 0 ≤ w e } = Set.univ.pi fun _ ↦ Set.Ici 0 := by
        ext w; simp [Pi.le_def]
      rw [heq]; exact convex_pi fun _ _ ↦ convex_Ici 0
    exact hcone.linear_image Φ.toLinearMap
  have hK_closed : IsClosed K := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    let sumR : (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) →L[ℝ] ℝ :=
      { toFun := fun z ↦ ∑ i : Fin M, z.1.1 i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum]
        cont := by fun_prop }
    let R : ℝ := max 0 (sumR z) + 1
    have hR_pos : 0 < R := by linarith [le_max_left (0 : ℝ) (sumR z)]
    have hz_lt : sumR z < R := by linarith [le_max_right (0 : ℝ) (sumR z)]
    let B : Set (Fin M × Fin M → ℝ) := { w | (∀ e, 0 ≤ w e) ∧ ∑ e, w e ≤ R }
    have hB_eq : B = (⋂ e, (fun w : Fin M × Fin M → ℝ ↦ w e) ⁻¹' Set.Ici 0) ∩
        { w | ∑ e, w e ≤ R } := by ext w; simp [B]
    have hB_closed : IsClosed B := by
      rw [hB_eq]
      exact (isClosed_iInter fun e ↦ isClosed_Ici.preimage (continuous_apply e)).inter
        (isClosed_le (continuous_finsetSum _ fun e _ ↦ continuous_apply e) continuous_const)
    have hB_bdd : Bornology.IsBounded B :=
      (Metric.isBounded_iff_subset_closedBall (0 : Fin M × Fin M → ℝ)).mpr ⟨R, fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro e; rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 e)]
        exact (Finset.single_le_sum (fun e' _ ↦ hw.1 e') (Finset.mem_univ e)).trans hw.2⟩
    have hFB_closed : IsClosed (Φ '' B) :=
      ((Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd).image Φ.continuous).isClosed
    have hz_cl : z ∈ closure (Φ '' B) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hU' : U ∩ sumR ⁻¹' Set.Iio R ∈ 𝓝 z :=
        Filter.inter_mem hU ((isOpen_Iio.preimage sumR.continuous).mem_nhds hz_lt)
      obtain ⟨y, hyU', hyK⟩ := mem_closure_iff_nhds.mp hz _ hU'
      rcases hyK with ⟨w, hw0, rfl⟩
      have hsum_w : ∑ e : Fin M × Fin M, w e < R := by
        have heq : ∑ e : Fin M × Fin M, w e = sumR (Φ w) := by
          simp [sumR, hΦ_apply, Fintype.sum_prod_type]
        rw [heq]; exact hyU'.2
      exact ⟨Φ w, hyU'.1, Set.mem_image_of_mem _ ⟨hw0, hsum_w.le⟩⟩
    rw [hFB_closed.closure_eq] at hz_cl
    rcases hz_cl with ⟨w, hwB, rfl⟩
    exact Set.mem_image_of_mem _ hwB.1
  let ones : Fin M → ℝ := fun _ ↦ 1
  let Pε : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ := ((ones, ones), μ - ε)
  have hP_not : Pε ∉ K := by
    rintro ⟨w, hw0, hw_eq⟩
    let A : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ w (i, j)
    have hA_ds : A ∈ doublyStochastic ℝ (Fin M) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ hw0 (i, j), fun i ↦ ?_, fun j ↦ ?_⟩
      · exact congrFun (congrArg (fun p : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ ↦ p.1.1) hw_eq) i
      · exact congrFun (congrArg (fun p : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ ↦ p.1.2) hw_eq) j
    obtain ⟨α, hα0, hα1, hA_sum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA_ds
    have hcost : μ - ε = ∑ i, ∑ j, A i j * c i j := by
      have hcost' := congrArg (fun p : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ ↦ p.2) hw_eq
      simpa [hΦ_apply, Pε, A, Fintype.sum_prod_type] using hcost'.symm
    have hperm : ∀ σ : Equiv.Perm (Fin M),
        ∑ i, ∑ j, σ.permMatrix ℝ i j * c i j = ∑ i, c i (σ i) := fun σ ↦
      Finset.sum_congr rfl fun i _ ↦ by simp
    have hge : μ ≤ ∑ i, ∑ j, A i j * c i j := by
      rw [← hA_sum]
      calc μ = ∑ σ : Equiv.Perm (Fin M), α σ * μ := by rw [← Finset.sum_mul, hα1, one_mul]
        _ ≤ ∑ σ : Equiv.Perm (Fin M), α σ * ∑ i, c i (σ i) :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hmin σ) (hα0 σ)
        _ = ∑ i, ∑ j, (∑ σ, α σ • σ.permMatrix ℝ) i j * c i j := by
            simp_rw [← hperm, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    linarith
  obtain ⟨L, α, hLP, hLK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hP_not
  have hL0 : L Pε < 0 := by
    have h0K : (0 : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) ∈ K := ⟨0, fun _ ↦ le_rfl, map_zero Φ⟩
    linarith [hLK 0 h0K, map_zero L]
  have hK_nonneg : ∀ z ∈ K, 0 ≤ L z := fun z hz ↦ by
    by_contra! hneg
    let t : ℝ := (|α| + 1) / (-L z)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have htz : t • z ∈ K := by
      rcases hz with ⟨w, hw0, rfl⟩
      exact ⟨t • w, fun e ↦ mul_nonneg ht_pos.le (hw0 e), by rw [map_smul]⟩
    have hval : L (t • z) = -(|α| + 1) := by
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div]
      have hne : L z ≠ 0 := hneg.ne
      field_simp [hne]
    linarith [hLK _ htz, neg_abs_le α]
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin M) ↦ ∑ i, c i (σ i)) Finset.univ_nonempty
  let z₀ : ((Fin M → ℝ) × (Fin M → ℝ)) × ℝ := Φ (fun e ↦ if e.2 = σ₀ e.1 then 1 else 0)
  have hz₀_mem : z₀ ∈ K := ⟨_, fun e ↦ by split_ifs <;> norm_num, rfl⟩
  have hz₀_eq : z₀ = ((ones, ones), ∑ i, c i (σ₀ i)) := by
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) ?_
    · dsimp only [z₀]; rw [hΦ_apply]; simp [ones]
    · dsimp only [z₀]; rw [hΦ_apply]; dsimp only
      rw [Finset.sum_eq_single (σ₀.symm j) (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hb (σ₀.injective (by simpa using h.symm)))) (by simp)]
      simp [ones, σ₀.apply_symm_apply]
    · dsimp only [z₀]; rw [hΦ_apply]; simp [Fintype.sum_prod_type]
  let γ : ℝ := L ((0, 0), 1)
  have hγ_pos : 0 < γ := by
    have hdiff : L z₀ - L Pε = (∑ i, c i (σ₀ i) - (μ - ε)) * γ := by
      have hsub : z₀ - Pε = (∑ i, c i (σ₀ i) - (μ - ε)) • ((0, 0), (1 : ℝ)) := by
        rw [hz₀_eq]
        refine Prod.ext (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)) ?_ <;>
          simp [Pε, ones]
      rw [← map_sub, hsub, map_smul, smul_eq_mul]
    have hpos_lhs : 0 < L z₀ - L Pε := sub_pos.mpr (hLP.trans (hLK z₀ hz₀_mem))
    have hpos_coef : 0 < ∑ i, c i (σ₀ i) - (μ - ε) := by linarith [hmin σ₀]
    nlinarith
  let a : Fin M → ℝ := fun i ↦ L ((Pi.single i 1, 0), 0)
  let b : Fin M → ℝ := fun j ↦ L ((0, Pi.single j 1), 0)
  have hL_decomp : ∀ (r s : Fin M → ℝ) (cost : ℝ),
      L ((r, s), cost) = ∑ i, r i * a i + ∑ j, s j * b j + cost * γ := fun r s cost ↦ by
    have heq : ((r, s), cost) =
        (∑ i, r i • ((Pi.single i (1 : ℝ), (0 : Fin M → ℝ)), (0 : ℝ))) +
        (∑ j, s j • (((0 : Fin M → ℝ), Pi.single j (1 : ℝ)), (0 : ℝ))) +
        cost • (((0 : Fin M → ℝ), (0 : Fin M → ℝ)), (1 : ℝ)) := by
      refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) ?_
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [heq]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, a, b, γ]
  refine ⟨fun i ↦ -a i / γ, fun j ↦ b j / γ, fun i j ↦ ?_, ?_⟩
  · have he : Φ (Pi.single (i, j) 1) ∈ K :=
      ⟨_, fun e ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, rfl⟩
    have hval := hK_nonneg _ he
    have hΦ_eq : Φ (Pi.single (i, j) 1) = ((Pi.single i 1, Pi.single j 1), c i j) := by
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) ?_
      · rw [hΦ_apply]; dsimp only
        rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
        simp [Pi.single_apply]
      · rw [hΦ_apply]; dsimp only
        rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
        simp [Pi.single_apply]
      · rw [hΦ_apply]; dsimp only
        rw [Finset.sum_eq_single (i, j) (fun e _ he ↦ by simp [he]) (by simp)]
        simp
    rw [hΦ_eq, hL_decomp] at hval
    have ha : ∑ k, (Pi.single i (1 : ℝ) : Fin M → ℝ) k * a k = a i := by
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    have hb : ∑ k, (Pi.single j (1 : ℝ) : Fin M → ℝ) k * b k = b j := by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    rw [ha, hb] at hval
    rw [div_sub_div_same, div_le_iff₀ hγ_pos]
    linarith
  · rw [hL_decomp] at hL0
    have ha : ∑ i, (-a i / γ) = -(∑ i, a i) / γ := by
      simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]
    have hb : ∑ j, b j / γ = (∑ j, b j) / γ := (Finset.sum_div _ _ _).symm
    rw [ha, hb, ← sub_div, lt_div_iff₀ hγ_pos]
    simp only [ones, one_mul] at hL0
    linarith

/-- **Integrality of the transportation problem**: for every `t : zeroAddSubgroup X` ($A_0(X)$),
the integer Arens--Eells seminorm `arensEellsInt d hd t` coincides with the real Arens--Eells
seminorm `arensEellsSeminorm d hd (toFreeLcsZero X t)`. -/
theorem arensEellsInt_eq_arensEellsSeminorm {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    arensEellsInt d hd t = arensEellsSeminorm d hd (toFreeLcsZero X t) := by
  refine le_antisymm ?_ (arensEellsSeminorm_toFreeLcsZero_le_arensEellsInt hd t)
  obtain ⟨M, p, q, ht⟩ := exists_balanced_list_repr t
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have ht0 : t = 0 := Subtype.ext (by simpa using ht)
    subst ht0
    have h0 : arensEellsInt d hd 0 = 0 := by
      refine le_antisymm
        (csInf_le (bddBelow_costIntRepr hd 0) ⟨[], evalIntRepr_nil, by simp [costIntRepr]⟩)
        (le_csInf (costIntRepr_set_nonempty d 0) ?_)
      rintro _ ⟨l, _, rfl⟩
      exact costIntRepr_nonneg hd l
    rw [h0, map_zero, map_zero]
  · obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image Finset.univ
      (fun σ : Equiv.Perm (Fin M) ↦ ∑ i : Fin M, d (p i) (q (σ i))) Finset.univ_nonempty
    let μ : ℝ := ∑ i : Fin M, d (p i) (q (σ₀ i))
    have hle_μ : arensEellsInt d hd t ≤ μ := by
      let l : List (ℤ × X × X) := (List.finRange M).map fun i ↦ ((1 : ℤ), p i, q (σ₀ i))
      have hl_eval : evalIntRepr l = t := by
        apply Subtype.ext
        rw [ht]
        have hsum_l : (evalIntRepr l : FreeAbelianTopologicalGroup X) =
            ∑ i : Fin M, (FreeAbelianTopologicalGroup.of (p i) -
              FreeAbelianTopologicalGroup.of (q (σ₀ i))) := by
          have hlmap : ∀ L : List (Fin M),
              (evalIntRepr (L.map fun i ↦ ((1 : ℤ), p i, q (σ₀ i))) :
                FreeAbelianTopologicalGroup X) =
              (L.map fun i ↦ FreeAbelianTopologicalGroup.of (p i) -
                FreeAbelianTopologicalGroup.of (q (σ₀ i))).sum := fun L ↦ by
            induction L with
            | nil => simp [evalIntRepr]
            | cons a rest ih =>
              rw [List.map_cons, evalIntRepr_cons]
              push_cast
              rw [one_zsmul, ih, List.map_cons, List.sum_cons]
          rw [hlmap (List.finRange M)]
          exact sum_finRange_map M fun i ↦
            FreeAbelianTopologicalGroup.of (p i) - FreeAbelianTopologicalGroup.of (q (σ₀ i))
        rw [hsum_l, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        congr 1
        exact Equiv.sum_comp σ₀ fun j ↦ FreeAbelianTopologicalGroup.of (q j)
      have hcost : costIntRepr d l = μ := by
        simp only [costIntRepr, l, List.map_map, Function.comp_def, Int.cast_one, abs_one,
          one_mul]
        exact sum_finRange_map M fun i ↦ d (p i) (q (σ₀ i))
      exact hcost ▸ csInf_le (bddBelow_costIntRepr hd t) (Set.mem_image_of_mem _ hl_eval)
    refine hle_μ.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨u, v, huv, _⟩ := birkhoff_dual_potential hM (fun i j ↦ d (p i) (q j)) (μ := μ)
      (fun σ ↦ hσ₀ σ (Finset.mem_univ _)) hε
    let f : X → ℝ := fun x ↦ Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      fun i ↦ u i - d (p i) x
    have hf_lip : ∀ x y, |f x - f y| ≤ d x y := fun x y ↦ by
      have hxy : ∀ a b, f a ≤ f b + d a b := fun a b ↦ by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hle_b : u i - d (p i) b ≤ f b :=
          Finset.le_sup' (fun j ↦ u j - d (p j) b) (Finset.mem_univ i)
        linarith [hd.triangle (p i) a b]
      exact abs_sub_le_iff.mpr ⟨by linarith [hxy x y], by linarith [hxy y x, hd.symm x y]⟩
    have hu_le : ∀ i, u i ≤ f (p i) := fun i ↦ by
      simpa [hd.self] using Finset.le_sup' (fun j ↦ u j - d (p j) (p i)) (Finset.mem_univ i)
    have hf_le_v : ∀ j, f (q j) ≤ v j := fun j ↦
      Finset.sup'_le _ _ fun i _ ↦ by linarith [huv i j]
    have heval : μ - ε ≤ evalFun f (toFreeLcsZero X t : FreeLocallyConvexSpace X) := by
      have ht_lcs : (toFreeLcsZero X t : FreeLocallyConvexSpace X) =
          ∑ i : Fin M, (of (p i) - of (q i)) := by
        rw [toFreeLcsZero_coe, ht, map_sum]
        simp only [map_sub, toFreeLcs_of]
      rw [ht_lcs, map_sum]
      simp only [map_sub, evalFun_of, Finset.sum_sub_distrib]
      have h1 : ∑ i, u i ≤ ∑ i, f (p i) := Finset.sum_le_sum fun i _ ↦ hu_le i
      have h2 : ∑ j, f (q j) ≤ ∑ j, v j := Finset.sum_le_sum fun j _ ↦ hf_le_v j
      linarith
    have hbd := abs_evalFun_le_arensEellsSeminorm hd hf_lip (toFreeLcsZero X t)
    linarith [le_abs_self (evalFun f (toFreeLcsZero X t : FreeLocallyConvexSpace X))]

/-- Scaling homogeneity on $A_0(X)$: for every `n : ℤ` and `t : zeroAddSubgroup X`,
`arensEellsInt d hd (n • t) = |(n : ℝ)| * arensEellsInt d hd t`. -/
theorem arensEellsInt_zsmul {d : X → X → ℝ} (hd : IsPseudoMetric d) (n : ℤ)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    arensEellsInt d hd (n • t) = |(n : ℝ)| * arensEellsInt d hd t := by
  rw [arensEellsInt_eq_arensEellsSeminorm, arensEellsInt_eq_arensEellsSeminorm,
    map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, map_smul_eq_mul, Real.norm_eq_abs]

/-- Evaluation of `arensEellsInt` on a generator difference `of x - of y`. -/
@[simp, grind =]
theorem arensEellsInt_of_sub_of {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    arensEellsInt d hd ⟨FreeAbelianTopologicalGroup.of x - FreeAbelianTopologicalGroup.of y,
      FreeAbelianTopologicalGroup.of_sub_of_mem_zeroAddSubgroup x y⟩ = d x y := by
  rw [arensEellsInt_eq_arensEellsSeminorm]
  convert arensEellsSeminorm_of_sub_of hd x y
  simp [toFreeLcsZero_coe, toFreeLcs_of]

/-- Support lower bound: if `x₀` lies in the support of `t : zeroAddSubgroup X` and every point
`y ≠ x₀` has `r ≤ d x₀ y` (`0 ≤ r`), then `r ≤ arensEellsInt d hd t`. -/
theorem le_arensEellsInt_of_mem_support {d : X → X → ℝ} (hd : IsPseudoMetric d)
    {t : FreeAbelianTopologicalGroup.zeroAddSubgroup X} {x₀ : X}
    (hx₀ : x₀ ∈ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val).support)
    {r : ℝ} (hr : 0 ≤ r) (hsep : ∀ y, y ≠ x₀ → r ≤ d x₀ y) :
    r ≤ arensEellsInt d hd t := by
  classical
  rw [arensEellsInt_eq_arensEellsSeminorm]
  let f : X → ℝ := fun x ↦ if x = x₀ then r else 0
  have hlip : ∀ x y, |f x - f y| ≤ d x y := fun x y ↦ by
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀
    · simp [f, hx, hy, hd.nonneg]
    · simp only [f, hx, ↓reduceIte, hy, sub_zero, abs_of_nonneg hr]
      simpa [hx] using hsep y hy
    · simp only [f, hx, ↓reduceIte, hy, zero_sub, abs_neg, abs_of_nonneg hr]
      simpa [hy, hd.symm x₀ x] using hsep x hx
    · simp [f, hx, hy, hd.nonneg]
  have hval : evalFun f (toFreeLcsZero X t : FreeLocallyConvexSpace X) =
      (FreeAddCommGroup.coeff x₀
          (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ) * r := by
    rw [evalFun_eq_sum, toFreeLcsZero_coe]
    have hx₀_supp : x₀ ∈ (toFinsupp (toFreeLcs X t.val)).support := by
      rw [Finsupp.mem_support_iff, toFreeLcs_coeff, Int.cast_ne_zero]
      exact (FreeAddCommGroup.mem_support_iff x₀ _).mp hx₀
    rw [Finset.sum_eq_single x₀]
    · simp [f, toFreeLcs_coeff]
    · intro y _ hy; simp [f, hy]
    · intro hnot; exact absurd hx₀_supp hnot
  have hcoeff_ne :
      FreeAddCommGroup.coeff x₀ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) ≠ 0 :=
    (FreeAddCommGroup.mem_support_iff x₀ _).mp hx₀
  have h1 : (1 : ℝ) ≤
      |(FreeAddCommGroup.coeff x₀ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hcoeff_ne
  calc r = 1 * r := (one_mul r).symm
    _ ≤ |(FreeAddCommGroup.coeff x₀ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)| *
          r := mul_le_mul_of_nonneg_right h1 hr
    _ = |evalFun f (toFreeLcsZero X t : FreeLocallyConvexSpace X)| := by
        rw [hval, abs_mul, abs_of_nonneg hr]
    _ ≤ arensEellsSeminorm d hd (toFreeLcsZero X t) :=
        abs_evalFun_le_arensEellsSeminorm hd hlip (toFreeLcsZero X t)

end TransportationIntegrality

/-! ### Generating seminorms of `zeroSubspace X` -/

section TopologyOfZeroSubspace

variable {X : Type u} [TopologicalSpace X]

/-- For every continuous pseudometric `d` on `X`, `arensEellsSeminorm d hd` is continuous on
`zeroSubspace X`. -/
theorem continuous_arensEellsSeminorm {d : X → X → ℝ} (hd : IsContinuousPseudoMetric d) :
    Continuous (arensEellsSeminorm d hd.toIsPseudoMetric) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let q : Seminorm ℝ (FreeLocallyConvexSpace X) :=
      (arensEellsSeminorm d hd.toIsPseudoMetric).comp (projZeroSubspace x₀).toLinearMap +
        (normSeminorm ℝ ℝ).comp (augmentation X).toLinearMap
    have hq_cont : Continuous q := by
      refine continuous_seminorm_of_continuous_sub q fun x₁ ↦ ?_
      have hq_val : ∀ x : X, q (of x - of x₁) = d x x₁ := fun x ↦ by
        have haug : augmentation X (of x - of x₁) = 0 := by simp
        have hproj : projZeroSubspace x₀ (of x - of x₁) =
            ⟨of x - of x₁, of_sub_of_mem_zeroSubspace x x₁⟩ := by
          ext; simp
        simp [q, hproj]
      simp_rw [hq_val]
      have hcont : Continuous fun x : X ↦ d x x₁ :=
        hd.continuous.comp (continuous_id.prodMk continuous_const)
      simpa [hd.self x₁] using hcont.tendsto x₁
    have hcomp : (arensEellsSeminorm d hd.toIsPseudoMetric : zeroSubspace X → ℝ) =
        fun v ↦ q v.val := funext fun v ↦ by
      simp [q, mem_zeroSubspace_iff.mp v.property]
    rw [hcomp]
    exact hq_cont.comp continuous_subtypeVal
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Subsingleton (zeroSubspace X) := inferInstance
    exact continuous_of_discreteTopology

/-- Every continuous seminorm on `zeroSubspace X` is dominated by `arensEellsSeminorm d` for the
continuous pseudometric `d x y := q (of x - of y)`. -/
theorem seminorm_le_arensEellsSeminorm_of_continuous (q : Seminorm ℝ (zeroSubspace X))
    (hq : Continuous q) :
    ∃ d : PaperLib.TopologicalSpace.ContinuousPseudometric X,
      q ≤ arensEellsSeminorm d.dist d.isContinuousPseudoMetric.toIsPseudoMetric := by
  let dFun : X → X → ℝ := fun x y ↦ q ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩
  have hd_pm : IsPseudoMetric dFun :=
    { nonneg := fun _ _ ↦ apply_nonneg q _
      self := fun x ↦ by
        have h0 : (⟨of x - of x, of_sub_of_mem_zeroSubspace x x⟩ : zeroSubspace X) = 0 :=
          Subtype.ext (sub_self _)
        change q ⟨of x - of x, of_sub_of_mem_zeroSubspace x x⟩ = 0
        rw [h0, map_zero]
      symm := fun x y ↦ by
        have hneg : (⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ : zeroSubspace X) =
            -⟨of y - of x, of_sub_of_mem_zeroSubspace y x⟩ :=
          Subtype.ext (neg_sub (of y) (of x)).symm
        change q ⟨of x - of y, _⟩ = q ⟨of y - of x, _⟩
        rw [hneg, map_neg_eq_map]
      triangle := fun x y z ↦ by
        have hadd : (⟨of x - of z, of_sub_of_mem_zeroSubspace x z⟩ : zeroSubspace X) =
            ⟨of x - of y, of_sub_of_mem_zeroSubspace x y⟩ +
              ⟨of y - of z, of_sub_of_mem_zeroSubspace y z⟩ :=
          Subtype.ext (by change of x - of z = (of x - of y) + (of y - of z); abel)
        change q ⟨of x - of z, _⟩ ≤ q ⟨of x - of y, _⟩ + q ⟨of y - of z, _⟩
        rw [hadd]
        exact map_add_le_add q _ _ }
  have hd_cont : Continuous fun p : X × X ↦ dFun p.1 p.2 := by
    refine hq.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_of.comp continuous_fst).sub (continuous_of.comp continuous_snd)
  let hd : IsContinuousPseudoMetric dFun := ⟨hd_pm, hd_cont⟩
  let d : PaperLib.TopologicalSpace.ContinuousPseudometric X := hd.toContinuousPseudometric
  have hle_list : ∀ l : List (ℝ × X × X), q (evalRepr l) ≤ reprCost dFun l := fun l ↦ by
    induction l with
    | nil => simp [evalRepr, reprCost]
    | cons a t ih =>
      rw [evalRepr_cons, reprCost_cons]
      calc q (a.1 • ⟨of a.2.1 - of a.2.2, of_sub_of_mem_zeroSubspace a.2.1 a.2.2⟩ + evalRepr t)
          ≤ q (a.1 • ⟨of a.2.1 - of a.2.2, of_sub_of_mem_zeroSubspace a.2.1 a.2.2⟩) +
              q (evalRepr t) := map_add_le_add q _ _
        _ = |a.1| * dFun a.2.1 a.2.2 + q (evalRepr t) := by
            rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ ≤ |a.1| * dFun a.2.1 a.2.2 + reprCost dFun t := add_le_add_right ih _
  refine ⟨d, fun v ↦ ?_⟩
  change q v ≤ arensEellsVal dFun v
  refine le_csInf (reprCost_set_nonempty dFun v) ?_
  rintro _ ⟨l, hl, rfl⟩
  simp only [Set.mem_ofPred_eq] at hl
  exact hl ▸ hle_list l

/-- The topology of `zeroSubspace X` ($L_0(X)$) is generated by the family of all Arens--Eells
seminorms `arensEellsSeminorm d.dist` indexed by
`d : PaperLib.TopologicalSpace.ContinuousPseudometric X`. -/
theorem withSeminorms_arensEellsSeminorm :
    WithSeminorms (fun d : PaperLib.TopologicalSpace.ContinuousPseudometric X ↦
      arensEellsSeminorm d.dist d.isContinuousPseudoMetric.toIsPseudoMetric) := by
  let p : SeminormFamily ℝ (zeroSubspace X)
      (PaperLib.TopologicalSpace.ContinuousPseudometric X) :=
    fun d ↦ arensEellsSeminorm d.dist d.isContinuousPseudoMetric.toIsPseudoMetric
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun d ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_arensEellsSeminorm d.isContinuousPseudoMetric).tendsto' 0 0 (map_zero _)
  · obtain ⟨q, hq_cont, hqU⟩ :=
      (PolynormableSpace.hasBasis_zero_ball ℝ (zeroSubspace X)).mem_iff.mp hU
    obtain ⟨d, hqd⟩ := seminorm_le_arensEellsSeminorm_of_continuous q hq_cont
    refine Filter.mem_of_superset (Filter.mem_iInf_of_mem d
      ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
        ((p d).ball_zero_eq_preimage_ball (r := 1)).symm.subset⟩) ?_
    refine Subset.trans (fun x hx ↦ ?_) hqU
    rw [Seminorm.mem_ball_zero] at hx ⊢
    exact (hqd x).trans_lt hx

end TopologyOfZeroSubspace

/-! ### Tkachenko--Uspenskij embedding `A(X) ↪ L(X)` -/

section TkachenkoUspenskij

private lemma exists_nhds_zero_symm_three {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {W : Set G} (hW : W ∈ 𝓝 (0 : G)) :
    ∃ V ∈ 𝓝 (0 : G), -V = V ∧ V + V + V ⊆ W := by
  have hcont : ContinuousAt (fun p : G × G × G ↦ p.1 + p.2.1 + p.2.2) (0, 0, 0) :=
    by fun_prop
  have hmem : (fun p : G × G × G ↦ p.1 + p.2.1 + p.2.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0, 0)) :=
    hcont.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hmem
  rcases hmem with ⟨A, hA, B, hB, hAB⟩
  rw [Filter.mem_prod_iff] at hB
  rcases hB with ⟨C, hC, D, hD, hCD⟩
  let V₁ := A ∩ C ∩ D
  let V := V₁ ∩ -V₁
  have hV₁ : V₁ ∈ 𝓝 (0 : G) := Filter.inter_mem (Filter.inter_mem hA hC) hD
  refine ⟨V, Filter.inter_mem hV₁ (neg_mem_nhds_zero G hV₁), by ext x; simp [V, and_comm], ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  exact hAB (Set.mk_mem_prod hx.1.1.1 (hCD (Set.mk_mem_prod hy.1.1.2 hz.1.2)))

private lemma isPseudoMetric_birkhoff_add {G : Type*} [AddCommGroup G]
    (V : ℕ → Set G) (hV0 : ∀ n, (0 : G) ∈ V n)
    (hVsymm : ∀ n, -V n = V n) :
    let Vm : ℕ → Set (Multiplicative G) := fun n ↦ Multiplicative.toAdd ⁻¹' V n
    let m := PseudoMetricSpace.ofPreNNDist (TopologicalGroup.birkhoffKakutaniPreNNDist Vm)
      (TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ hV0 n)
      (TopologicalGroup.birkhoffKakutaniPreNNDist_comm fun n ↦ by
        ext x; exact (Set.ext_iff.mp (hVsymm n) (Multiplicative.toAdd x)))
    let ρ : G → G → ℝ :=
      fun a b ↦ @dist _ m.toDist (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
    IsPseudoMetric ρ ∧ (∀ a b c, ρ (a + c) (b + c) = ρ a b) := by
  intro Vm m ρ
  let _ : PseudoMetricSpace (Multiplicative G) := m
  refine ⟨⟨fun _ _ ↦ dist_nonneg, fun _ ↦ dist_self _, fun _ _ ↦ dist_comm _ _,
    fun _ _ _ ↦ dist_triangle _ _ _⟩, fun a b c ↦ ?_⟩
  have hinv := TopologicalGroup.isRightInvariantDist_ofPreNNDist
    (TopologicalGroup.birkhoffKakutaniPreNNDist Vm)
    (TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ hV0 n)
    (TopologicalGroup.birkhoffKakutaniPreNNDist_comm fun n ↦ by
      ext x; exact (Set.ext_iff.mp (hVsymm n) (Multiplicative.toAdd x)))
    (TopologicalGroup.birkhoffKakutaniPreNNDist_mul_right Vm)
  exact hinv (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) (Multiplicative.ofAdd c)

private lemma birkhoff_add_zsmul_le {G : Type*} [AddCommGroup G] {ρ : G → G → ℝ}
    (hρ : IsPseudoMetric ρ) (hinv : ∀ a b c, ρ (a + c) (b + c) = ρ a b)
    (z : ℤ) (u : G) : ρ (z • u) 0 ≤ |(z : ℝ)| * ρ u 0 := by
  have hneg : ∀ w, ρ (-w) 0 = ρ w 0 := fun w ↦ by
    calc ρ (-w) 0 = ρ (-w + w) (0 + w) := (hinv (-w) 0 w).symm
      _ = ρ 0 w := by simp
      _ = ρ w 0 := hρ.symm 0 w
  have hnat : ∀ n : ℕ, ∀ w, ρ ((n : ℤ) • w) 0 ≤ (n : ℝ) * ρ w 0 := fun n w ↦ by
    induction n with
    | zero => simp [hρ.self]
    | succ k ih =>
      rw [Nat.cast_succ, add_zsmul, one_zsmul]; push_cast; rw [add_mul, one_mul]
      calc ρ ((k : ℤ) • w + w) 0 ≤ ρ ((k : ℤ) • w + w) (0 + w) + ρ (0 + w) 0 :=
            hρ.triangle _ _ _
        _ = ρ ((k : ℤ) • w) 0 + ρ w 0 := by rw [hinv ((k : ℤ) • w) 0 w, zero_add]
        _ ≤ (k : ℝ) * ρ w 0 + ρ w 0 := add_le_add ih le_rfl
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hnat z.natAbs u
  · rw [hz, neg_smul, hneg, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact hnat z.natAbs u

private lemma birkhoff_add_rho_le_arensEellsInt {X : Type u} [TopologicalSpace X]
    {ρ : FreeAbelianTopologicalGroup X → FreeAbelianTopologicalGroup X → ℝ}
    (hρ : IsPseudoMetric ρ) (hinv : ∀ a b c, ρ (a + c) (b + c) = ρ a b)
    (d : X → X → ℝ) (hd_eq : ∀ x y, d x y = ρ (FreeAbelianTopologicalGroup.of x)
      (FreeAbelianTopologicalGroup.of y))
    (hd : IsPseudoMetric d) (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    ρ t.val 0 ≤ arensEellsInt d hd t := by
  have hlist : ∀ l : List (ℤ × X × X),
      ρ (evalIntRepr l : FreeAbelianTopologicalGroup X) 0 ≤ costIntRepr d l := fun l ↦ by
    induction l with
    | nil => simp [evalIntRepr, costIntRepr, hρ.self]
    | cons a rest ih =>
      rw [evalIntRepr_cons, costIntRepr, List.map_cons, List.sum_cons]; push_cast
      set u := FreeAbelianTopologicalGroup.of a.2.1 - FreeAbelianTopologicalGroup.of a.2.2
      have hu : ρ u 0 = d a.2.1 a.2.2 := by
        have hsub : u + FreeAbelianTopologicalGroup.of a.2.2 =
            FreeAbelianTopologicalGroup.of a.2.1 := sub_add_cancel _ _
        have h0 : (0 : FreeAbelianTopologicalGroup X) + FreeAbelianTopologicalGroup.of a.2.2 =
            FreeAbelianTopologicalGroup.of a.2.2 := zero_add _
        rw [hd_eq, ← hinv u 0 (FreeAbelianTopologicalGroup.of a.2.2), hsub, h0]
      calc ρ (a.1 • u + (evalIntRepr rest : FreeAbelianTopologicalGroup X)) 0
          ≤ ρ (a.1 • u + (evalIntRepr rest : FreeAbelianTopologicalGroup X))
              (evalIntRepr rest : FreeAbelianTopologicalGroup X) +
              ρ (evalIntRepr rest : FreeAbelianTopologicalGroup X) 0 := hρ.triangle _ _ _
        _ = ρ (a.1 • u) 0 + ρ (evalIntRepr rest : FreeAbelianTopologicalGroup X) 0 := by
            rw [← hinv (a.1 • u) 0 (evalIntRepr rest : FreeAbelianTopologicalGroup X), zero_add]
        _ ≤ |(a.1 : ℝ)| * d a.2.1 a.2.2 + costIntRepr d rest := by
            rw [← hu]; exact add_le_add (birkhoff_add_zsmul_le hρ hinv a.1 u) ih
  refine le_csInf (costIntRepr_set_nonempty d t) ?_
  rintro _ ⟨l, hl, rfl⟩
  simp only [Set.mem_ofPred_eq] at hl
  exact hl ▸ hlist l

/-- **Tkachenko--Uspenskij theorem**: for every topological space `X`, the canonical continuous
additive homomorphism `toFreeLcs X : FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace X` is
a topological embedding. -/
theorem isEmbedding_toFreeLcs (X : Type u) [TopologicalSpace X] :
    IsEmbedding (toFreeLcs X) := by
  classical
  refine ⟨?_, toFreeLcs_injective⟩
  rw [isInducing_iff_nhds]
  intro a₀
  refine le_antisymm (map_le_iff_le_comap.mp (toFreeLcs X).continuous.continuousAt) ?_
  intro U hU
  have hU₀ : (fun x ↦ a₀ + x) ⁻¹' U ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  let U₀ := ((fun x ↦ a₀ + x) ⁻¹' U ∩ FreeAbelianTopologicalGroup.zeroAddSubgroup X) ∩
    (-((fun x ↦ a₀ + x) ⁻¹' U ∩ FreeAbelianTopologicalGroup.zeroAddSubgroup X))
  have hU₀_mem : ((fun x ↦ a₀ + x) ⁻¹' U ∩ FreeAbelianTopologicalGroup.zeroAddSubgroup X) ∈
      𝓝 (0 : FreeAbelianTopologicalGroup X) :=
    Filter.inter_mem hU₀ (FreeAbelianTopologicalGroup.isOpen_zeroAddSubgroup.mem_nhds (zero_mem _))
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) :=
    Filter.inter_mem hU₀_mem (neg_mem_nhds_zero _ hU₀_mem)
  have hU₀_symm : -U₀ = U₀ := by ext x; simp [U₀, and_comm]
  let step : Set (FreeAbelianTopologicalGroup X) → Set (FreeAbelianTopologicalGroup X) :=
    fun W ↦ if h : W ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) then
      Classical.choose (exists_nhds_zero_symm_three h) else Set.univ
  have hstep : ∀ W (hW : W ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X)),
      step W ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) ∧ -step W = step W ∧
        step W + step W + step W ⊆ W := fun W hW ↦ by
    have hstep_eq : step W = Classical.choose (exists_nhds_zero_symm_three hW) := by
      dsimp only [step]; split_ifs; rfl
    rw [hstep_eq]
    exact Classical.choose_spec (exists_nhds_zero_symm_three hW)
  let V : ℕ → Set (FreeAbelianTopologicalGroup X) := Nat.rec U₀ fun _ prev ↦ step prev
  have hV_spec : ∀ n, V n ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) ∧ -V n = V n ∧
      V (n + 1) + V (n + 1) + V (n + 1) ⊆ V n := by
    intro n
    induction n with
    | zero => exact ⟨hU₀_nhds, hU₀_symm, (hstep U₀ hU₀_nhds).2.2⟩
    | succ k ih =>
      have hk := hstep (V k) ih.1
      exact ⟨hk.1, hk.2.1, (hstep (V (k + 1)) hk.1).2.2⟩
  have hV0 : ∀ n, (0 : FreeAbelianTopologicalGroup X) ∈ V n :=
    fun n ↦ mem_of_mem_nhds (hV_spec n).1
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n x hx ↦ by
    have hmem : x + (0 : FreeAbelianTopologicalGroup X) + 0 ∈
        V (n + 1) + V (n + 1) + V (n + 1) :=
      Set.add_mem_add (Set.add_mem_add hx (hV0 (n + 1))) (hV0 (n + 1))
    rw [add_zero, add_zero] at hmem
    exact (hV_spec n).2.2 hmem
  let Vm : ℕ → Set (Multiplicative (FreeAbelianTopologicalGroup X)) :=
    fun n ↦ Multiplicative.toAdd ⁻¹' V n
  let m := PseudoMetricSpace.ofPreNNDist (TopologicalGroup.birkhoffKakutaniPreNNDist Vm)
    (TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ hV0 n)
    (TopologicalGroup.birkhoffKakutaniPreNNDist_comm fun n ↦ by
      ext x; exact (Set.ext_iff.mp (hV_spec n).2.1 (Multiplicative.toAdd x)))
  let ρ : FreeAbelianTopologicalGroup X → FreeAbelianTopologicalGroup X → ℝ :=
    fun a b ↦ @dist _ m.toDist (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  obtain ⟨hρ_pm, hρ_inv⟩ := isPseudoMetric_birkhoff_add V hV0 fun n ↦ (hV_spec n).2.1
  have hρ_cont : IsContinuousPseudoMetric ρ := by
    refine ⟨hρ_pm, continuous_iff_continuousAt.mpr fun ⟨a, b⟩ ↦ ?_⟩
    rw [ContinuousAt, Metric.tendsto_nhds, nhds_prod_eq]
    intro ε hε
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε zero_lt_two) (by norm_num : (1 / 2 : ℝ) < 1)
    have hV_open_a : (fun x ↦ x - a) ⁻¹' V (n + 1) ∈ 𝓝 a :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using (hV_spec (n + 1)).1)
    have hV_open_b : (fun y ↦ y - b) ⁻¹' V (n + 1) ∈ 𝓝 b :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using (hV_spec (n + 1)).1)
    filter_upwards [Filter.prod_mem_prod hV_open_a hV_open_b] with ⟨x, y⟩ ⟨hx, hy⟩
    have h_small : ∀ u v, v - u ∈ V (n + 1) → ρ u v ≤ (1 / 2 : ℝ) ^ (n + 1) := fun u v huv ↦ by
      refine (PseudoMetricSpace.dist_ofPreNNDist_le _ _ _ _ _).trans ?_
      change ((TopologicalGroup.birkhoffKakutaniPreNNDist Vm (Multiplicative.ofAdd u)
        (Multiplicative.ofAdd v) : ℝ≥0) : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1)
      have hpow : (1 / 2 : ℝ) ^ (n + 1) = (((1 / 2 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ) := by norm_num
      rw [hpow, NNReal.coe_le_coe, TopologicalGroup.birkhoffKakutaniPreNNDist_def]
      split_ifs with hex
      · have hle : n + 1 ≤ Nat.find hex := by
          by_contra! hlt
          have hmem : v - u ∈ V (Nat.find hex) :=
            hV_anti ((Nat.le_of_lt_succ hlt).trans (Nat.le_succ n)) huv
          exact Nat.find_spec hex (by simpa [Vm, sub_eq_add_neg] using hmem)
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      · positivity
    have hax : ρ a x ≤ (1 / 2 : ℝ) ^ (n + 1) := h_small a x hx
    have hby : ρ b y ≤ (1 / 2 : ℝ) ^ (n + 1) := h_small b y hy
    have htri : |ρ x y - ρ a b| ≤ ρ a x + ρ b y := by
      have h1 : ρ x y - ρ a b ≤ ρ a x + ρ b y := by
        linarith [hρ_pm.triangle x a y, hρ_pm.triangle a b y, hρ_pm.symm x a, hρ_pm.symm b y]
      have h2 : ρ a b - ρ x y ≤ ρ a x + ρ b y := by
        linarith [hρ_pm.triangle a x b, hρ_pm.triangle x y b, hρ_pm.symm y b]
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    rw [Real.dist_eq]
    have hpow_lt : (1 / 2 : ℝ) ^ (n + 1) < ε / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans_lt hn
    calc |ρ x y - ρ a b| ≤ ρ a x + ρ b y := htri
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) := add_le_add hax hby
      _ < ε / 2 + ε / 2 := add_lt_add hpow_lt hpow_lt
      _ = ε := add_halves ε
  have hρ_ball : ∀ a, ρ a 0 < 1 / 2 → a ∈ U₀ := fun a ha ↦ by
    have h2 := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist
      (TopologicalGroup.birkhoffKakutaniPreNNDist Vm)
      (TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ hV0 n)
      (TopologicalGroup.birkhoffKakutaniPreNNDist_comm fun n ↦ by
        ext x; exact (Set.ext_iff.mp (hV_spec n).2.1 (Multiplicative.toAdd x)))
      (TopologicalGroup.birkhoffKakutaniPreNNDist_four_point_le (fun _ _ hmn ↦ hV_anti hmn)
        fun n p ⟨q, ⟨x, hx, y, hy, hxy⟩, z, hz, hqz⟩ ↦ by
          change Multiplicative.toAdd p ∈ V n
          rw [← hqz, ← hxy]
          exact (hV_spec n).2.2 (Set.add_mem_add (Set.add_mem_add hx hy) hz))
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd a)
    have hlt1 : (TopologicalGroup.birkhoffKakutaniPreNNDist Vm (Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd a) : ℝ) < 1 := by
      have hcomm : @dist _ m.toDist (Multiplicative.ofAdd 0) (Multiplicative.ofAdd a) = ρ a 0 :=
        hρ_pm.symm 0 a
      linarith
    by_contra hnot
    have hnot' : Multiplicative.ofAdd a * (Multiplicative.ofAdd 0)⁻¹ ∉ Vm 0 := by
      simpa [Vm, V] using hnot
    have hex : ∃ n, Multiplicative.ofAdd a * (Multiplicative.ofAdd 0)⁻¹ ∉ Vm n := ⟨0, hnot'⟩
    have hval1 : (TopologicalGroup.birkhoffKakutaniPreNNDist Vm (Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd a) : ℝ) = 1 := by
      rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def, dite_eq_left_of_eq_true (eq_true hex),
        (Nat.find_eq_zero hex).mpr hnot']
      norm_num
    linarith
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let d : X → X → ℝ := fun x y ↦ ρ (FreeAbelianTopologicalGroup.of x)
      (FreeAbelianTopologicalGroup.of y)
    have hd_cont : IsContinuousPseudoMetric d :=
      hρ_cont.comp ⟨FreeAbelianTopologicalGroup.of, FreeAbelianTopologicalGroup.continuous_of⟩
    let W₀ : Set (FreeLocallyConvexSpace X) :=
      { w | |augmentation X w| < 1 / 2 } ∩
        { w | arensEellsSeminorm d hd_cont.toIsPseudoMetric (projZeroSubspace x₀ w) < 1 / 2 }
    have hW₀_nhds : W₀ ∈ 𝓝 (0 : FreeLocallyConvexSpace X) := by
      refine Filter.inter_mem ?_ ?_
      · exact ((isOpen_Iio.preimage ((augmentation X).continuous.abs)).mem_nhds (by simp))
      · have hcont_ae : Continuous fun w : FreeLocallyConvexSpace X ↦
            arensEellsSeminorm d hd_cont.toIsPseudoMetric (projZeroSubspace x₀ w) :=
          (continuous_arensEellsSeminorm hd_cont).comp (projZeroSubspace x₀).continuous
        exact (isOpen_Iio.preimage hcont_ae).mem_nhds (by simp)
    let W : Set (FreeLocallyConvexSpace X) := (fun y ↦ y - toFreeLcs X a₀) ⁻¹' W₀
    have hW_nhds : W ∈ 𝓝 (toFreeLcs X a₀) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW₀_nhds)
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hW_nhds) fun b hb ↦ ?_
    change toFreeLcs X b - toFreeLcs X a₀ ∈ W₀ at hb
    rw [← map_sub] at hb
    set z := b - a₀
    have haug_int : FreeAbelianTopologicalGroup.augmentation X z = 0 := by
      have hlt : |(FreeAbelianTopologicalGroup.augmentation X z : ℝ)| < 1 / 2 := by
        simpa [augmentation_toFreeLcs] using hb.1
      have h1 : (FreeAbelianTopologicalGroup.augmentation X z : ℝ) < 1 :=
        (le_abs_self _).trans_lt (hlt.trans (by norm_num))
      have h2 : (-1 : ℝ) < (FreeAbelianTopologicalGroup.augmentation X z : ℝ) := by
        linarith [neg_le_abs (FreeAbelianTopologicalGroup.augmentation X z : ℝ)]
      have h1z : FreeAbelianTopologicalGroup.augmentation X z < 1 := by exact_mod_cast h1
      have h2z : (-1 : ℤ) < FreeAbelianTopologicalGroup.augmentation X z := by exact_mod_cast h2
      omega
    have hz_mem : z ∈ FreeAbelianTopologicalGroup.zeroAddSubgroup X :=
      FreeAbelianTopologicalGroup.mem_zeroAddSubgroup_iff.mpr haug_int
    let z' : FreeAbelianTopologicalGroup.zeroAddSubgroup X := ⟨z, hz_mem⟩
    have hproj_eq : projZeroSubspace x₀ (toFreeLcs X z) = toFreeLcsZero X z' := by
      ext
      simp [toFreeLcsZero_coe, augmentation_toFreeLcs, haug_int]
      rfl
    have hae_lt : arensEellsInt d hd_cont.toIsPseudoMetric z' < 1 / 2 := by
      rw [arensEellsInt_eq_arensEellsSeminorm, ← hproj_eq]
      exact hb.2
    have hρ_lt : ρ z 0 < 1 / 2 :=
      (birkhoff_add_rho_le_arensEellsInt hρ_pm hρ_inv d (fun _ _ ↦ rfl)
        hd_cont.toIsPseudoMetric z').trans_lt hae_lt
    have hz_U₀ : z ∈ U₀ := hρ_ball z hρ_lt
    have hz_pre : a₀ + z ∈ U := hz_U₀.1.1
    simpa [z] using hz_pre
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Subsingleton (FreeAbelianTopologicalGroup X) := inferInstance
    refine Filter.mem_of_superset (Filter.preimage_mem_comap Filter.univ_mem) fun b _ ↦ ?_
    rw [Subsingleton.elim b a₀]
    exact mem_of_mem_nhds hU

end TkachenkoUspenskij

end FreeLocallyConvexSpace
