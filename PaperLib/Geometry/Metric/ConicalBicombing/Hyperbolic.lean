module

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic

/-!
# $W$-Hyperbolic Spaces, Canonical Models, and Obstructions

This module defines Kohlenbach's $W$-hyperbolic spaces (`Metric.WHyperbolicSpace`) as symmetric
(reversible) conical geodesic bicombings on pseudometric spaces, provides the textbook four-axiom
constructor (`Metric.WHyperbolicSpace.ofAxioms`) on metric spaces, proves the uniform
heterogeneous convex combination bound (`Metric.ConicalBicombing.dist_conical_hetero` and
`Metric.WHyperbolicSpace.dist_conical_hetero`), constructs canonical models on real seminormed
spaces, Busemann spaces, $\mathrm{CAT}(0)$ metric spaces, and convex subsets, and exhibits
nontrivial positive and negative witnesses (`ℝ`, `EuclideanSpace ℝ (Fin 2)`, and `AddCircle T`).

For convexity of subsets with respect to a `WHyperbolicSpace`, use `W.toConicalBicombing.IsConvex`
directly rather than duplicating the convexity predicate.

## Main declarations

- `Metric.ConicalBicombing.dist_conical_hetero`: heterogeneous parameter distance bound for
  arbitrary conical geodesic bicombings.
- `Metric.WHyperbolicSpace`, `Metric.WHyperbolicSpace.ofAxioms`,
  `Metric.WHyperbolicSpace.dist_le_convex_comb`, `Metric.WHyperbolicSpace.dist_conical_hetero`:
  $W$-hyperbolic space structure, four-axiom constructor, `(W1)` distance convexity, and
  heterogeneous convex combination inequality.
- `Metric.WHyperbolicSpace.ofNormedSpace`, `Metric.WHyperbolicSpace.ofBusemannSpace`,
  `Metric.WHyperbolicSpace.ofCATZeroSpace`, `Metric.WHyperbolicSpace.subtype`: canonical
  $W$-hyperbolic models on real seminormed spaces, Busemann spaces, $\mathrm{CAT}(0)$ metric
  spaces, and `W.toConicalBicombing`-convex subsets.
- `Metric.exists_wHyperbolicSpace_real`, `Metric.exists_wHyperbolicSpace_euclidean_two`,
  `Metric.isConvex_Icc_zero_one_wHyperbolicSpace_real`,
  `Metric.not_isConvex_pair_zero_two_wHyperbolicSpace_real`: positive and convex-subset witnesses on
  nontrivial Euclidean carriers.
- `AddCircle.isEmpty_conicalBicombing`, `AddCircle.isEmpty_wHyperbolicSpace`: obstruction showing
  that flat circles `AddCircle T` ($T \ne 0$) admit neither a conical geodesic bicombing nor a
  $W$-hyperbolic structure despite being uniform Busemann NPC spaces.

## References

* Horaţiu Cheval, Laurenţiu Leuştean, *Linear rates of asymptotic regularity for Halpern-type
  iterations*, arXiv:2303.05406 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Set

namespace Metric

/-! ### 1. Heterogeneous Convex Combination Bound for Conical Bicombings -/

namespace ConicalBicombing

/-- Uniform heterogeneous convex combination inequality for an arbitrary conical geodesic bicombing:
for all `x y z w : X` and `s, t ∈ [0, 1]`,
`dist (σ x z s) (σ y w t) ≤ (1 - s) * dist x y + s * dist z w + |s - t| * dist y w`. -/
theorem dist_conical_hetero {X : Type*} [PseudoMetricSpace X] (σ : ConicalBicombing X)
    {x y z w : X} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x z s) (σ y w t) ≤ (1 - s) * dist x y + s * dist z w + |s - t| * dist y w :=
  (dist_triangle (σ x z s) (σ y w s) (σ y w t)).trans
    (add_le_add (σ.dist_conical hs) (σ.dist_apply_eq hs ht).le)

end ConicalBicombing

/-! ### 2. $W$-Hyperbolic Spaces and Axiomatic Constructor -/

/-- A *$W$-hyperbolic space* on a pseudometric space `X` is a conical geodesic bicombing
`toConicalBicombing` satisfying the symmetry (reversibility) axiom `W x y t = W y x (1 - t)` for
all `x, y : X` and `t ∈ [0, 1]`. -/
structure WHyperbolicSpace (X : Type*) [PseudoMetricSpace X] extends ConicalBicombing X where
  /-- Symmetry (reversibility) condition along `[0, 1]`. -/
  apply_symm' : ∀ {x y : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → toFun x y t = toFun y x (1 - t)

namespace WHyperbolicSpace

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- Interpret a `WHyperbolicSpace X` directly as its underlying convex combination map
`X → X → ℝ → X`. -/
instance instDFunLike : DFunLike (WHyperbolicSpace X) X (fun _ ↦ X → ℝ → X) where
  coe W := W.toConicalBicombing
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

@[ext] theorem ext {W₁ W₂ : WHyperbolicSpace X} (h : ∀ x y t, W₁ x y t = W₂ x y t) :
    W₁ = W₂ := DFunLike.ext _ _ fun x ↦ funext₂ (h x)

@[simp] theorem coe_mk (σ : ConicalBicombing X) (hsymm) :
    ((⟨σ, hsymm⟩ : WHyperbolicSpace X) : X → X → ℝ → X) = σ := rfl

/-- Pointwise agreement between coercion through `toConicalBicombing` and direct evaluation of
`W : WHyperbolicSpace X`. -/
theorem toConicalBicombing_apply (W : WHyperbolicSpace X) (x y : X) (t : ℝ) :
    W.toConicalBicombing x y t = W x y t := rfl

@[simp, grind =] theorem apply_zero (W : WHyperbolicSpace X) (x y : X) :
    W x y 0 = x := W.apply_zero' x y

@[simp, grind =] theorem apply_one (W : WHyperbolicSpace X) (x y : X) :
    W x y 1 = y := W.apply_one' x y

/-- Symmetry (reversibility) of a $W$-hyperbolic convex combination: `W x y t = W y x (1 - t)` for
`t ∈ [0, 1]`. -/
theorem apply_symm (W : WHyperbolicSpace X) {x y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    W x y t = W y x (1 - t) := W.apply_symm' ht

/-- Constant-speed minimizing geodesic property along `[0, 1]`. -/
theorem dist_apply_eq (W : WHyperbolicSpace X) {x y : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W x y s) (W x y t) = |s - t| * dist x y := W.dist_apply_eq' hs ht

/-- Conical distance convexity inequality along geodesic segments. -/
theorem dist_conical (W : WHyperbolicSpace X) {x y x' y' : X} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W x y t) (W x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := W.dist_conical' ht

/-- Distance from the initial endpoint along a $W$-hyperbolic segment. -/
theorem dist_source_apply (W : WHyperbolicSpace X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist x (W x y t) = t * dist x y :=
  W.toConicalBicombing.dist_source_apply x y ht

/-- Distance to the terminal endpoint along a $W$-hyperbolic segment. -/
theorem dist_apply_target (W : WHyperbolicSpace X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (W x y t) y = (1 - t) * dist x y :=
  W.toConicalBicombing.dist_apply_target x y ht

/-- Convexity of distance from an arbitrary basepoint `z` along `W x y t` for `t ∈ [0, 1]`. -/
theorem dist_le_convex_comb (W : WHyperbolicSpace X) {z x y : X} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (W x y t) ≤ (1 - t) * dist z x + t * dist z y := by
  have hzz : dist z (W z z t) = 0 := by simpa using W.dist_source_apply z z ht
  linarith [dist_triangle z (W z z t) (W x y t),
    W.dist_conical (x := z) (y := z) (x' := x) (y' := y) ht]

/-- Uniform heterogeneous convex combination inequality for a $W$-hyperbolic space: for all
`x y z w : X` and `s, t ∈ [0, 1]`,
`dist (W x z s) (W y w t) ≤ (1 - s) * dist x y + s * dist z w + |s - t| * dist y w`. -/
theorem dist_conical_hetero (W : WHyperbolicSpace X) {x y z w : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W x z s) (W y w t) ≤ (1 - s) * dist x y + s * dist z w + |s - t| * dist y w :=
  W.toConicalBicombing.dist_conical_hetero hs ht

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]

@[simp, grind =] theorem apply_self (W : WHyperbolicSpace X) (x : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W x x t = x :=
  W.toConicalBicombing.apply_self x ht

/-- Textbook constructor for a `WHyperbolicSpace` on a metric space `X` from a map
`toFun : X → X → ℝ → X` satisfying the four axioms: distance convexity, constant-speed geodesic
parametrisation, symmetry on `[0, 1]`, and conical four-point distance convexity. -/
@[expose] def ofAxioms (toFun : X → X → ℝ → X)
    (hW1 : ∀ {z x y : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      dist z (toFun x y t) ≤ (1 - t) * dist z x + t * dist z y)
    (hW2 : ∀ {x y : X} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (toFun x y s) (toFun x y t) = |s - t| * dist x y)
    (hW3 : ∀ {x y : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → toFun x y t = toFun y x (1 - t))
    (hW4 : ∀ {x y z w : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      dist (toFun x z t) (toFun y w t) ≤ (1 - t) * dist x y + t * dist z w) :
    WHyperbolicSpace X where
  toFun := toFun
  apply_zero' x y := by
    have h := hW1 (z := x) (x := x) (y := y) (left_mem_Icc.2 zero_le_one)
    simp only [sub_zero, one_mul, dist_self, zero_mul, add_zero] at h
    exact (dist_eq_zero.1 (le_antisymm h dist_nonneg)).symm
  apply_one' x y := by
    have h := hW1 (z := y) (x := x) (y := y) (right_mem_Icc.2 zero_le_one)
    simp only [sub_self, zero_mul, one_mul, dist_self, zero_add] at h
    exact (dist_eq_zero.1 (le_antisymm h dist_nonneg)).symm
  dist_apply_eq' hs ht := hW2 hs ht
  dist_conical' ht := hW4 ht
  apply_symm' ht := hW3 ht

@[simp, grind =] theorem ofAxioms_apply (toFun : X → X → ℝ → X)
    (hW1 : ∀ {z x y : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      dist z (toFun x y t) ≤ (1 - t) * dist z x + t * dist z y)
    (hW2 : ∀ {x y : X} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (toFun x y s) (toFun x y t) = |s - t| * dist x y)
    (hW3 : ∀ {x y : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → toFun x y t = toFun y x (1 - t))
    (hW4 : ∀ {x y z w : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      dist (toFun x z t) (toFun y w t) ≤ (1 - t) * dist x y + t * dist z w)
    (x y : X) (t : ℝ) :
    ofAxioms toFun hW1 hW2 hW3 hW4 x y t = toFun x y t := rfl

end Metric

/-! ### 3. Canonical $W$-Hyperbolic Models -/

section Models

/-- The canonical affine $W$-hyperbolic structure `(x, y, t) ↦ (1 - t) • x + t • y` on a real
seminormed space. -/
@[expose] def ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    WHyperbolicSpace E where
  toConicalBicombing := ConicalBicombing.ofNormedSpace E
  apply_symm' {x y t} _ := by
    change (ConicalBicombing.ofNormedSpace E) x y t =
      (ConicalBicombing.ofNormedSpace E) y x (1 - t)
    rw [ConicalBicombing.ofNormedSpace_apply, ConicalBicombing.ofNormedSpace_apply,
      sub_sub_cancel, add_comm]

@[simp, grind =] theorem ofNormedSpace_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (t : ℝ) :
    ofNormedSpace E x y t = (1 - t) • x + t • y := rfl

/-- The canonical $W$-hyperbolic structure on a Busemann space `X`. -/
@[expose] def ofBusemannSpace (X : Type*) [MetricSpace X] [IsBusemannSpace X] :
    WHyperbolicSpace X where
  toConicalBicombing := ConicalBicombing.ofBusemannSpace X
  apply_symm' {x y _} ht :=
    ((ConicalBicombing.ofBusemannSpace X).isGeodesicSegment x y).eqOn_of_isBusemannSpace
      ((ConicalBicombing.ofBusemannSpace X).isGeodesicSegment y x).reverse ht

/-- The canonical $W$-hyperbolic structure on a $\mathrm{CAT}(0)$ metric space `X`. -/
@[expose] def ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    WHyperbolicSpace X where
  toConicalBicombing := ConicalBicombing.ofCATZeroSpace X
  apply_symm' {x y _} ht :=
    ((ConicalBicombing.ofCATZeroSpace X).isGeodesicSegment x y).eqOn
      ((ConicalBicombing.ofCATZeroSpace X).isGeodesicSegment y x).reverse ht

@[simp, grind =] theorem ofCATZeroSpace_apply {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (x y : X) (t : ℝ) :
    ofCATZeroSpace X x y t = TauCeti.catZeroGeodesic x y t := rfl

/-- Restriction of a $W$-hyperbolic structure `W` on `X` to any `W.toConicalBicombing`-convex
subset `C ⊆ X`, clamping parameters outside `[0, 1]` to the initial point `x`. -/
@[expose] def subtype {X : Type*} [PseudoMetricSpace X] (W : WHyperbolicSpace X)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C) : WHyperbolicSpace C where
  toFun x y t := if ht : t ∈ Icc
      (0 : ℝ) 1 then ⟨W x.val y.val t, hC x.property y.property ht⟩ else x
  apply_zero' x y := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [dite_eq_left h0]
    exact Subtype.ext (W.apply_zero x.val y.val)
  apply_one' x y := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [dite_eq_left h1]
    exact Subtype.ext (W.apply_one x.val y.val)
  dist_apply_eq' {x y s t} hs ht := by
    rw [dite_eq_left hs, dite_eq_left ht, Subtype.dist_eq, Subtype.dist_eq]
    exact W.dist_apply_eq hs ht
  dist_conical' {x y x' y' t} ht := by
    rw [dite_eq_left ht, dite_eq_left ht, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    exact W.dist_conical ht
  apply_symm' {x y t} ht := by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    rw [dite_eq_left ht, dite_eq_left ht']
    exact Subtype.ext (W.apply_symm ht)

/-- Definitional formula for `WHyperbolicSpace.subtype`. -/
theorem subtype_apply {X : Type*} [PseudoMetricSpace X] (W : WHyperbolicSpace X)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C) (x y : C) (t : ℝ) :
    W.subtype hC x y t =
      if ht : t ∈ Icc (0 : ℝ) 1 then ⟨W x.val y.val t, hC x.property y.property ht⟩ else x := rfl

@[simp, grind =] theorem subtype_coe_apply_mem {X : Type*} [PseudoMetricSpace X]
    (W : WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (x y : C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((W.subtype hC x y t : C) : X) = W x.val y.val t := by
  rw [W.subtype_apply hC x y t, dite_eq_left ht]

@[simp, grind =] theorem subtype_apply_of_notMem {X : Type*} [PseudoMetricSpace X]
    (W : WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (x y : C) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    W.subtype hC x y t = x := by
  rw [W.subtype_apply hC x y t, dite_eq_right ht]

end Models

end WHyperbolicSpace

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Non-vacuity witness on `[Nontrivial ℝ]`: `ℝ` admits a $W$-hyperbolic structure. -/
theorem exists_wHyperbolicSpace_real : Nonempty (WHyperbolicSpace ℝ) :=
  ⟨WHyperbolicSpace.ofNormedSpace ℝ⟩

/-- Non-vacuity witness on `[Nontrivial (EuclideanSpace ℝ (Fin 2))]`: the Euclidean plane admits
a $W$-hyperbolic structure via `ofCATZeroSpace`. -/
theorem exists_wHyperbolicSpace_euclidean_two :
    Nonempty (WHyperbolicSpace (EuclideanSpace ℝ (Fin 2))) :=
  ⟨WHyperbolicSpace.ofCATZeroSpace (EuclideanSpace ℝ (Fin 2))⟩

/-- Positive witness: `[0, 1]` is `(WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing`-convex. -/
theorem isConvex_Icc_zero_one_wHyperbolicSpace_real :
    (WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing.IsConvex (Icc (0 : ℝ) 1) := by
  intro x hx y hy t ht
  rw [(WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing_apply,
    WHyperbolicSpace.ofNormedSpace_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩

/-- Negative sharpness witness: `{0, 2} ⊆ ℝ` is not
`(WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing`-convex. -/
theorem not_isConvex_pair_zero_two_wHyperbolicSpace_real :
    ¬ (WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing.IsConvex ({0, 2} : Set ℝ) := by
  intro h
  have hmem := h (by simp : (0 : ℝ) ∈ ({0, 2} : Set ℝ)) (by simp : (2 : ℝ) ∈ ({0, 2} : Set ℝ))
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  rw [(WHyperbolicSpace.ofNormedSpace ℝ).toConicalBicombing_apply,
    WHyperbolicSpace.ofNormedSpace_apply] at hmem
  norm_num at hmem

private lemma addCircle_dist_coe_eq_abs_of_le {T : ℝ} (hT : T ≠ 0) {a b : ℝ}
    (h : |a - b| ≤ |T| / 2) : dist (a : AddCircle T) (b : AddCircle T) = |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_coe_eq_abs_iff T hT]
  exact h

private lemma addCircle_eq_coe_avg_of_lt {T : ℝ} (hT : T ≠ 0) {a b : ℝ}
    (hab : |a - b| < |T| / 2) {m : AddCircle T}
    (hm : m ∈ midpointSet (a : AddCircle T) (b : AddCircle T)) :
    m = (((a + b) / 2 : ℝ) : AddCircle T) := by
  obtain ⟨c, rfl, hca⟩ := AddCircle.exists_rep_sub_eq_dist a m
  have hmid := mem_midpointSet_iff.1 hm
  have hd_ab := addCircle_dist_coe_eq_abs_of_le hT hab.le
  have h1 : |c - a| = |a - b| / 2 := by rw [hca, hmid.dist_left, hd_ab]
  have hcb_le : |c - b| ≤ |T| / 2 := by
    have htri : |c - b| ≤ |c - a| + |a - b| := by
      simpa [sub_add_sub_cancel] using abs_add_le (c - a) (a - b)
    by_contra! hgt
    set n : ℤ := round (T⁻¹ * (c - b))
    have h2 : |c - b - n * T| = |a - b| / 2 := by
      rw [← (by rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] :
        dist (c : AddCircle T) (b : AddCircle T) = |c - b - n * T|), hmid.dist_right, hd_ab]
    rcases eq_or_ne n 0 with hn0 | hn0
    · simp only [hn0, Int.cast_zero, zero_mul, sub_zero] at h2
      linarith
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hnt : |T| ≤ |(n : ℝ) * T| := by rw [abs_mul]; nlinarith [abs_pos.2 hT]
      linarith [show |(n : ℝ) * T| - |c - b| ≤ |c - b - n * T| by
        simpa only [abs_sub_comm ((n : ℝ) * T) (c - b)] using
          abs_sub_abs_le_abs_sub ((n : ℝ) * T) (c - b)]
  have h2 : |c - b| = |a - b| / 2 := by
    rw [← addCircle_dist_coe_eq_abs_of_le hT hcb_le, hmid.dist_right, hd_ab]
  rw [show c = (a + b) / 2 by
    have hsq : (c - a) ^ 2 = (c - b) ^ 2 := by rw [← sq_abs (c - a), ← sq_abs (c - b), h1, h2]
    rcases eq_or_ne a b with rfl | hab'
    · linarith [show c - a = 0 by simpa using h1]
    · have hmul : (a - b) * (2 * c - a - b) = 0 := by linarith
      linarith [(mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hab')]]

/-- Negative obstruction witness: no flat circle `AddCircle T` ($T \ne 0$) admits a conical
geodesic bicombing, even though `AddCircle T` is a geodesic uniform locally Busemann NPC space
(and `AddCircle (2 * Real.pi)` is nontrivial). -/
theorem _root_.AddCircle.isEmpty_conicalBicombing {T : ℝ} (hT : T ≠ 0) :
    IsEmpty (ConicalBicombing (AddCircle T)) := ⟨fun σ ↦ by
  have hTpos : 0 < |T| := abs_pos.2 hT
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let y : AddCircle T := (↑(T / 2) : AddCircle T)
  let x₁ : AddCircle T := (↑(-T / 8) : AddCircle T)
  let x₂ : AddCircle T := (↑(T / 8) : AddCircle T)
  have hy_neg : y = (↑(-T / 2) : AddCircle T) := by
    dsimp only [y]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp; ring⟩
  have h1y_lt : |-T / 8 - -T / 2| < |T| / 2 := by
    rw [show -T / 8 - -T / 2 = 3 / 8 * T by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
    linarith
  have h2y_lt : |T / 8 - T / 2| < |T| / 2 := by
    rw [show T / 8 - T / 2 = -(3 / 8) * T by ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
    linarith
  have hm₁ : σ x₁ y (1 / 2) = (↑(-5 * T / 16) : AddCircle T) := by
    have hmid :
        σ x₁ y (1 / 2) ∈ midpointSet (↑(-T / 8) : AddCircle T) (↑(-T / 2) : AddCircle T) := by
      rw [mem_midpointSet_iff]
      simpa only [x₁, ← hy_neg] using (σ.isGeodesicSegment x₁ y).isMetricMidpoint_apply_half
    exact (addCircle_eq_coe_avg_of_lt hT h1y_lt hmid).trans (by congr 1; ring)
  have hm₂ : σ x₂ y (1 / 2) = (↑(5 * T / 16) : AddCircle T) := by
    have hmid :
        σ x₂ y (1 / 2) ∈ midpointSet (↑(T / 8) : AddCircle T) (↑(T / 2) : AddCircle T) :=
      mem_midpointSet_iff.2 (σ.isGeodesicSegment x₂ y).isMetricMidpoint_apply_half
    exact (addCircle_eq_coe_avg_of_lt hT h2y_lt hmid).trans (by congr 1; ring)
  have h5_eq : (↑(5 * T / 16) : AddCircle T) = (↑(-11 * T / 16) : AddCircle T) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp; ring⟩
  have hdist_m : dist (σ x₁ y (1 / 2)) (σ x₂ y (1 / 2)) = 3 * |T| / 8 := by
    rw [hm₁, hm₂, h5_eq, addCircle_dist_coe_eq_abs_of_le hT]
    · rw [show -5 * T / 16 - -11 * T / 16 = 3 / 8 * T by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
      ring
    · rw [show -5 * T / 16 - -11 * T / 16 = 3 / 8 * T by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
      linarith
  have hdist_x : dist x₁ x₂ = |T| / 4 := by
    dsimp only [x₁, x₂]
    rw [addCircle_dist_coe_eq_abs_of_le hT]
    · rw [show -T / 8 - T / 8 = -(1 / 4) * T by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      ring
    · rw [show -T / 8 - T / 8 = -(1 / 4) * T by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
  have hcon := σ.dist_conical (x := x₁) (y := y) (x' := x₂) (y' := y) hhalf
  rw [hdist_m, hdist_x, dist_self y, mul_zero, add_zero] at hcon
  linarith⟩

/-- Negative obstruction witness: no flat circle `AddCircle T` ($T \ne 0$) admits a
$W$-hyperbolic structure. -/
theorem _root_.AddCircle.isEmpty_wHyperbolicSpace {T : ℝ} (hT : T ≠ 0) :
    IsEmpty (WHyperbolicSpace (AddCircle T)) :=
  ⟨fun W ↦ (AddCircle.isEmpty_conicalBicombing hT).false W.toConicalBicombing⟩

end Witnesses

end Metric
