module

public import PaperLib.Logic.ManyValued.McNaughton
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

import PaperLib.Algebra.MVAlgebra.Completeness
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Rational Triangulations, Kuhn Cube Complex, and Homogeneous Simplex Determinants

Constructs rational affine forms and rational H-polyhedra inside `[0, 1]^n`, proves rationality of
extreme points and existence of rational intrinsic-interior points, establishes the Kuhn
`{0, 1}^n` triangulation of `McNaughton.unitCube n`, produces finite pure rational simplicial
subdivisions compatible with finite arrangements of rational polyhedra and satisfying the
full-subcomplex property on arbitrary unions, and defines primitive homogeneous integer coordinates
and simplex determinants.

## Main declarations

- `McNaughton.RatAffineForm`, `McNaughton.ratToRealVec`, `McNaughton.ratPolyhedronOfForms`,
  `McNaughton.ratPolyhedron`, `McNaughton.exists_rat_extremePoints_of_ratPolyhedron`,
  `McNaughton.exists_rat_mem_intrinsicInterior_of_ratPolyhedron`: rational affine forms, rational
  H-polyhedra, and rational extreme and intrinsic-interior points.
- `Geometry.SimplicialComplex.kuhnComplex`, `Geometry.SimplicialComplex.finite_faces_kuhnComplex`,
  `Geometry.SimplicialComplex.space_kuhnComplex`,
  `Geometry.SimplicialComplex.exists_subset_card_eq_succ_of_mem_kuhnComplex`: Kuhn `{0, 1}^n`
  triangulation of `[0, 1]^n` and facet cardinality `n + 1`.
- `McNaughton.exists_rat_subdivision_of_polyhedra`,
  `McNaughton.exists_full_rat_subdivision_of_union`: rational arrangement and centroidal full
  subdivisions.
- `McNaughton.homogRaw`, `McNaughton.homogGcd`, `McNaughton.homogVec`, `McNaughton.eq_homogVec`,
  `McNaughton.simplexDet`, `McNaughton.simplexDet_eq_natAbs_det`,
  `McNaughton.simplexDet_pos_of_affineIndependent`: primitive homogeneous integer vectors and
  simplex determinants.

## References

* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

/-! ### Part 1: Rational Affine Forms, Rational Points, and Polyhedral Interiors -/

namespace McNaughton

section RatAffineForms

/-- An $n$-variable rational-coefficient affine linear form $q_0 + \sum_{i=0}^{n-1} q_i x_i$. -/
@[ext]
structure RatAffineForm (n : ℕ) : Type where
  /-- Constant rational offset $q_0 \in \mathbb{Q}$. -/
  const : ℚ
  /-- Rational coefficient vector $q : \mathrm{Fin}\,n \to \mathbb{Q}$. -/
  coeffs : Fin n → ℚ

namespace RatAffineForm

variable {n : ℕ}

/-- Decidable equality on `RatAffineForm n`. -/
instance instDecidableEq : DecidableEq (RatAffineForm n) :=
  fun h₁ h₂ ↦ decidable_of_iff (h₁.const = h₂.const ∧ h₁.coeffs = h₂.coeffs)
    ⟨fun ⟨hc, hcf⟩ ↦ RatAffineForm.ext hc hcf, fun h ↦ ⟨congrArg const h, congrArg coeffs h⟩⟩

/-- Constant rational affine form $x \mapsto c$. -/
def constForm (c : ℚ) : RatAffineForm n := ⟨c, 0⟩

/-- Coordinate projection rational affine form $x \mapsto x_i$. -/
def varForm (i : Fin n) : RatAffineForm n := ⟨0, Pi.single i 1⟩

/-- Pointwise negation of a rational affine form. -/
def neg (g : RatAffineForm n) : RatAffineForm n := ⟨-g.const, -g.coeffs⟩

/-- Pointwise difference of two rational affine forms. -/
def sub (g₁ g₂ : RatAffineForm n) : RatAffineForm n := ⟨g₁.const - g₂.const, g₁.coeffs - g₂.coeffs⟩

/-- Embed an `IntAffineForm n` as a `RatAffineForm n`. -/
def ofInt (h : IntAffineForm n) : RatAffineForm n := ⟨(h.const : ℚ), fun i ↦ (h.coeffs i : ℚ)⟩

@[simp, grind =] theorem ofInt_const (h : IntAffineForm n) : (ofInt h).const = (h.const : ℚ) := rfl

@[simp, grind =] theorem ofInt_coeffs (h : IntAffineForm n) (i : Fin n) :
    (ofInt h).coeffs i = (h.coeffs i : ℚ) := rfl

/-- `RatAffineForm n` is nontrivial, witnessed by `constForm 0` and `constForm 1`. -/
instance instNontrivial : Nontrivial (RatAffineForm n) :=
  ⟨⟨constForm 0, constForm 1, fun h ↦ zero_ne_one (congrArg const h)⟩⟩

/-- Rational evaluation $g_{\mathbb{Q}}(x) = q_0 + \sum_{i=0}^{n-1} q_i x_i$ on `Fin n → ℚ`. -/
def evalRat (g : RatAffineForm n) (x : Fin n → ℚ) : ℚ := g.const + ∑ i : Fin n, g.coeffs i * x i

/-- Definitional unfolding of `RatAffineForm.evalRat`. -/
theorem evalRat_def (g : RatAffineForm n) (x : Fin n → ℚ) :
    g.evalRat x = g.const + ∑ i : Fin n, g.coeffs i * x i := rfl

/-- Real evaluation $g_{\mathbb{R}}(x) = q_0 + \sum_{i=0}^{n-1} q_i x_i$ on `Fin n → ℝ`. -/
def evalReal (g : RatAffineForm n) (x : Fin n → ℝ) : ℝ :=
  (g.const : ℝ) + ∑ i : Fin n, (g.coeffs i : ℝ) * x i

/-- Definitional unfolding of `RatAffineForm.evalReal`. -/
theorem evalReal_def (g : RatAffineForm n) (x : Fin n → ℝ) :
    g.evalReal x = (g.const : ℝ) + ∑ i : Fin n, (g.coeffs i : ℝ) * x i := rfl

@[simp, grind =] theorem evalReal_constForm (c : ℚ) (x : Fin n → ℝ) :
    (constForm c : RatAffineForm n).evalReal x = (c : ℝ) := by simp [evalReal_def, constForm]

@[simp, grind =] theorem evalReal_varForm (i : Fin n) (x : Fin n → ℝ) :
    (varForm i).evalReal x = x i := by
  simp only [evalReal_def, varForm, Rat.cast_zero, zero_add, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

@[simp, grind =] theorem evalReal_neg (g : RatAffineForm n) (x : Fin n → ℝ) :
    g.neg.evalReal x = -g.evalReal x := by
  simp [evalReal_def, neg, Finset.sum_neg_distrib]; ring

@[simp, grind =] theorem evalReal_sub (g₁ g₂ : RatAffineForm n) (x : Fin n → ℝ) :
    (g₁.sub g₂).evalReal x = g₁.evalReal x - g₂.evalReal x := by
  simp [evalReal_def, sub, sub_mul, Finset.sum_sub_distrib]; ring

@[simp, grind =] theorem ofInt_evalReal (h : IntAffineForm n) (x : Fin n → ℝ) :
    (ofInt h).evalReal x = h.evalReal x := by simp [evalReal_def, IntAffineForm.evalReal_def]

/-- Real evaluation of any rational affine form is continuous on `Fin n → ℝ`. -/
@[fun_prop] theorem continuous_evalReal (g : RatAffineForm n) : Continuous g.evalReal :=
  continuous_const.add (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _))

/-- Real evaluation preserves affine combinations `a • x + b • y` when `a + b = 1`. -/
theorem evalReal_affine_combination (g : RatAffineForm n) (x y : Fin n → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    g.evalReal (a • x + b • y) = a * g.evalReal x + b * g.evalReal y := by
  simp only [evalReal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i : Fin n, (g.coeffs i : ℝ) * (a * x i + b * y i) =
      a * ∑ i, (g.coeffs i : ℝ) * x i + b * ∑ i, (g.coeffs i : ℝ) * y i by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  linear_combination -(g.const : ℝ) * hab

/-- Real evaluation `evalReal` packaged as a `ContinuousAffineMap`. -/
def toContAffineMap (g : RatAffineForm n) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (Fin n → ℝ) (g.const : ℝ) +
    (∑ i : Fin n, (g.coeffs i : ℝ) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)).toContinuousAffineMap

/-- Definitional unfolding of `RatAffineForm.toContAffineMap`. -/
theorem toContAffineMap_def (g : RatAffineForm n) :
    g.toContAffineMap = ContinuousAffineMap.const ℝ (Fin n → ℝ) (g.const : ℝ) +
      (∑ i : Fin n, (g.coeffs i : ℝ) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)).toContinuousAffineMap :=
  rfl

/-- Applying `g.toContAffineMap` evaluates `g.evalReal`. -/
@[simp, grind =] theorem toContAffineMap_apply (g : RatAffineForm n) (x : Fin n → ℝ) :
    g.toContAffineMap x = g.evalReal x := by simp [toContAffineMap_def, evalReal_def]

end RatAffineForm

end RatAffineForms

section RatToRealAndPolyhedra

/-- Embed a rational vector `q : Fin n → ℚ` into `Fin n → ℝ` coordinatewise. -/
def ratToRealVec {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (q i : ℝ)

/-- Definitional unfolding of `ratToRealVec`. -/
theorem ratToRealVec_def {n : ℕ} (q : Fin n → ℚ) : ratToRealVec q = fun i ↦ (q i : ℝ) := rfl

@[simp, grind =] theorem ratToRealVec_apply {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ratToRealVec q i = (q i : ℝ) := rfl

/-- The canonical embedding `ratToRealVec : (Fin n → ℚ) → (Fin n → ℝ)` is injective. -/
theorem ratToRealVec_injective (n : ℕ) : Function.Injective (ratToRealVec (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Rat.cast_injective (congrFun h i)

@[simp, grind =] theorem evalReal_ratToRealVec {n : ℕ} (g : RatAffineForm n) (q : Fin n → ℚ) :
    g.evalReal (ratToRealVec q) = (g.evalRat q : ℝ) := by
  simp [RatAffineForm.evalReal_def, RatAffineForm.evalRat_def]

/-- Centroids of nonempty finite sets of rational points lie in `Set.range ratToRealVec`. -/
theorem centroid_ratToRealVec_mem_range {n : ℕ} {s : Finset (Fin n → ℝ)} (hne : s.Nonempty)
    (hs : ∀ v ∈ s, v ∈ Set.range (ratToRealVec (n := n))) :
    s.centroid ℝ id ∈ Set.range (ratToRealVec (n := n)) := by
  classical
  choose q hq using fun v : s ↦ hs v.val v.property
  refine ⟨(s.card : ℚ)⁻¹ • ∑ v : s, q v, ?_⟩
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hne)]
  ext i; simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ratToRealVec_apply, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]
  rw [← Finset.sum_coe_sort s fun v ↦ ((s.card : ℝ)⁻¹ * v i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← hq v, ratToRealVec_apply]

/-- The rational half-space polyhedron `{x : Fin n → ℝ | ∀ g ∈ S, g.evalReal x ≤ 0}`. -/
def ratPolyhedronOfForms {n : ℕ} (S : Finset (RatAffineForm n)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ g ∈ S, g.evalReal x ≤ 0}

/-- Definitional unfolding of `ratPolyhedronOfForms`. -/
theorem ratPolyhedronOfForms_def {n : ℕ} (S : Finset (RatAffineForm n)) :
    ratPolyhedronOfForms S = {x : Fin n → ℝ | ∀ g ∈ S, g.evalReal x ≤ 0} := rfl

@[simp, grind =] theorem mem_ratPolyhedronOfForms_iff {n : ℕ} {S : Finset (RatAffineForm n)}
    {x : Fin n → ℝ} : x ∈ ratPolyhedronOfForms S ↔ ∀ g ∈ S, g.evalReal x ≤ 0 := Iff.rfl

/-- Every `ratPolyhedronOfForms S` is closed in `Fin n → ℝ`. -/
theorem isClosed_ratPolyhedronOfForms {n : ℕ} (S : Finset (RatAffineForm n)) :
    IsClosed (ratPolyhedronOfForms S) := by
  rw [show ratPolyhedronOfForms S = ⋂ g ∈ S, {x : Fin n → ℝ | g.evalReal x ≤ 0} by ext; simp]
  exact isClosed_biInter fun g _ ↦ isClosed_le g.continuous_evalReal continuous_const

/-- Every `ratPolyhedronOfForms S` is convex over `ℝ`. -/
theorem convex_ratPolyhedronOfForms {n : ℕ} (S : Finset (RatAffineForm n)) :
    Convex ℝ (ratPolyhedronOfForms S) := fun x hx y hy a b ha hb hab g hg ↦ by
  rw [g.evalReal_affine_combination x y hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx g hg))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy g hg))

/-- The finite set of `2 * n` rational affine forms cutting out `unitCube n`. -/
def unitCubeForms (n : ℕ) : Finset (RatAffineForm n) :=
  (Finset.univ.image fun i : Fin n ↦ (RatAffineForm.varForm i).neg) ∪
    (Finset.univ.image fun i : Fin n ↦ (RatAffineForm.varForm i).sub (RatAffineForm.constForm 1))

/-- Membership in `ratPolyhedronOfForms (unitCubeForms n)` equals membership in `unitCube n`. -/
@[simp, grind =] theorem ratPolyhedronOfForms_unitCubeForms (n : ℕ) :
    ratPolyhedronOfForms (unitCubeForms n) = unitCube n := by
  ext x; simp only [mem_ratPolyhedronOfForms_iff, unitCubeForms, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, mem_unitCube_iff]
  refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h g hg ↦ ?_⟩
  · have := h _ (Or.inl ⟨i, rfl⟩); simp only [RatAffineForm.evalReal_neg,
      RatAffineForm.evalReal_varForm] at this; linarith
  · have := h _ (Or.inr ⟨i, rfl⟩); simp only [RatAffineForm.evalReal_sub,
      RatAffineForm.evalReal_varForm, RatAffineForm.evalReal_constForm, Rat.cast_one] at this
    linarith
  · rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [(h i).1, (h i).2]

/-- The rational convex polyhedron `{x ∈ unitCube n | ∀ g ∈ S, g.evalReal x ≤ 0}`. -/
def ratPolyhedron (n : ℕ) (S : Finset (RatAffineForm n)) : Set (Fin n → ℝ) :=
  {x ∈ unitCube n | ∀ g ∈ S, g.evalReal x ≤ 0}

/-- Definitional unfolding of `ratPolyhedron`. -/
theorem ratPolyhedron_def (n : ℕ) (S : Finset (RatAffineForm n)) :
    ratPolyhedron n S = {x ∈ unitCube n | ∀ g ∈ S, g.evalReal x ≤ 0} := rfl

@[simp, grind =] theorem mem_ratPolyhedron_iff {n : ℕ} {S : Finset (RatAffineForm n)}
    {x : Fin n → ℝ} :
    x ∈ ratPolyhedron n S ↔ x ∈ unitCube n ∧ ∀ g ∈ S, g.evalReal x ≤ 0 := Iff.rfl

/-- `ratPolyhedron n S` coincides with `ratPolyhedronOfForms (S ∪ unitCubeForms n)`. -/
theorem ratPolyhedron_eq_ratPolyhedronOfForms (n : ℕ) (S : Finset (RatAffineForm n)) :
    ratPolyhedron n S = ratPolyhedronOfForms (S ∪ unitCubeForms n) := by
  ext x; simp only [mem_ratPolyhedron_iff, mem_ratPolyhedronOfForms_iff, Finset.mem_union]
  exact ⟨fun ⟨hx, hS⟩ g hg ↦ hg.elim (hS g) ((ratPolyhedronOfForms_unitCubeForms n ▸ hx) g),
    fun h ↦ ⟨ratPolyhedronOfForms_unitCubeForms n ▸ fun g hg ↦ h g (Or.inr hg),
      fun g hg ↦ h g (Or.inl hg)⟩⟩

/-- Every `ratPolyhedron n S` is compact in `Fin n → ℝ`. -/
theorem isCompact_ratPolyhedron (n : ℕ) (S : Finset (RatAffineForm n)) :
    IsCompact (ratPolyhedron n S) :=
  (ratPolyhedron_eq_ratPolyhedronOfForms n S).symm ▸
    (isCompact_unitCube n).of_isClosed_subset (isClosed_ratPolyhedronOfForms _)
      fun _ hx ↦ (ratPolyhedron_eq_ratPolyhedronOfForms n S ▸ hx).1

/-- Every `ratPolyhedron n S` is convex over `ℝ`. -/
theorem convex_ratPolyhedron (n : ℕ) (S : Finset (RatAffineForm n)) :
    Convex ℝ (ratPolyhedron n S) :=
  (ratPolyhedron_eq_ratPolyhedronOfForms n S).symm ▸ convex_ratPolyhedronOfForms _

private lemma clear_denoms_ratAffineForm {n : ℕ} (g : RatAffineForm n) :
    ∃ (D : ℤ) (a₀ : ℤ) (a : Fin n → ℤ),
      0 < D ∧ (a₀ : ℚ) = (D : ℚ) * g.const ∧ ∀ i : Fin n, (a i : ℚ) = (D : ℚ) * g.coeffs i := by
  let D : ℤ := (g.const.den : ℤ) * ∏ i : Fin n, (g.coeffs i).den
  refine ⟨D, g.const.num * ∏ i : Fin n, (g.coeffs i).den,
    fun i ↦ (g.coeffs i).num * ((g.const.den : ℤ) * ∏ j ∈ Finset.univ.erase i, (g.coeffs j).den),
    mul_pos (Nat.cast_pos.mpr g.const.pos)
      (by exact_mod_cast Finset.prod_pos fun i _ ↦ (g.coeffs i).pos), ?_, fun i ↦ ?_⟩
  · simp only [D]; push_cast; rw [← Rat.mul_den_eq_num g.const]; ring
  · have hprod : (∏ j : Fin n, ((g.coeffs j).den : ℚ)) = ((g.coeffs i).den : ℚ) *
        ∏ j ∈ Finset.univ.erase i, ((g.coeffs j).den : ℚ) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ((g.coeffs j).den : ℚ)) (Finset.mem_univ i)).symm
    simp only [D]; push_cast; rw [hprod, ← Rat.mul_den_eq_num (g.coeffs i)]; ring

private def dualFunOfRatForms {n : ℕ} (S : Finset (RatAffineForm n)) :
    S → Module.Dual ℝ (Fin n → ℝ) :=
  fun g ↦ ∑ i : Fin n, (-(g.val.coeffs i : ℝ)) • LinearMap.proj (R := ℝ) i

/-- **Rationality and finiteness of extreme points** for any polyhedron `ratPolyhedronOfForms S`. -/
theorem exists_rat_extremePoints_of_ratPolyhedronOfForms {n : ℕ}
    (S : Finset (RatAffineForm n)) :
    (ratPolyhedronOfForms S).extremePoints ℝ ⊆ Set.range (ratToRealVec (n := n)) ∧
      ((ratPolyhedronOfForms S).extremePoints ℝ).Finite := by
  classical
  have hpoly : ratPolyhedronOfForms S = TauCeti.polyhedron (dualFunOfRatForms S)
      (fun g ↦ (g.val.const : ℝ)) := by
    ext x; simp only [mem_ratPolyhedronOfForms_iff, TauCeti.mem_polyhedron, Subtype.forall,
      dualFunOfRatForms, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, neg_mul, Finset.sum_neg_distrib, RatAffineForm.evalReal_def]
    exact forall₂_congr fun g _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hchar : ∀ {x : Fin n → ℝ}, x ∈ (ratPolyhedronOfForms S).extremePoints ℝ →
      x ∈ ratPolyhedronOfForms S ∧ ∀ w : Fin n → ℝ,
        (∀ g ∈ S, g.evalReal x = 0 → ∑ i : Fin n, (g.coeffs i : ℝ) * w i = 0) → w = 0 := by
    intro x hx; rw [hpoly, TauCeti.mem_extremePoints_polyhedron_iff] at hx
    refine ⟨hpoly.symm ▸ hx.1, fun w hw ↦ hx.2 w fun g hg ↦ ?_⟩
    rw [TauCeti.mem_activeSet] at hg
    simp only [dualFunOfRatForms, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, neg_mul, Finset.sum_neg_distrib] at hg ⊢
    linarith [hw g.val g.property (by simp only [RatAffineForm.evalReal_def]; linarith)]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨_, hx_ker⟩ := hchar hx
    let rowOf (g : RatAffineForm n) : Fin (n + 1) → ℤ :=
      let h := clear_denoms_ratAffineForm g
      Fin.cons h.choose_spec.choose h.choose_spec.choose_spec.choose
    have hrow_eval (g : RatAffineForm n) (y : Fin n → ℝ) : ∃ D : ℤ, 0 < D ∧
        ∑ j : Fin (n + 1), (rowOf g j : ℝ) * (@Fin.cons n (fun _ ↦ ℝ) 1 y j) =
          (D : ℝ) * g.evalReal y := by
      let h := clear_denoms_ratAffineForm g
      obtain ⟨hD, ha₀, ha⟩ := h.choose_spec.choose_spec.choose_spec
      refine ⟨h.choose, hD, ?_⟩; rw [Fin.sum_univ_succ]
      simp only [rowOf, Fin.cons_zero, Fin.cons_succ, mul_one, RatAffineForm.evalReal_def]
      have ha₀' : (h.choose_spec.choose : ℝ) = (h.choose : ℝ) * (g.const : ℝ) := by
        exact_mod_cast ha₀
      have ha' (i : Fin n) :
          (h.choose_spec.choose_spec.choose i : ℝ) = (h.choose : ℝ) * (g.coeffs i : ℝ) := by
        exact_mod_cast ha i
      simp_rw [ha₀', ha', mul_assoc, ← Finset.mul_sum, mul_add]
    let eqs := (S.filter fun g ↦ g.evalReal x = 0).toList.map rowOf
    have hx_sol : ∃ y : Fin (n + 1) → ℝ, 0 < y 0 ∧ (∀ r ∈ eqs, ∑ j, r j • y j = 0) ∧
        (∀ b ∈ ([] : List (Fin (n + 1) → ℤ)), 0 ≤ ∑ j, b j • y j) ∧
        (∀ d ∈ ([] : List (Fin (n + 1) → ℤ)), 0 < ∑ j, d j • y j) := by
      refine ⟨Fin.cons 1 x, by simp, fun r hr ↦ ?_, by simp, by simp⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr; obtain ⟨D, -, hDeq⟩ := hrow_eval g x
      simpa [zsmul_eq_mul, (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2] using hDeq
    obtain ⟨q, hq0, hq_eq, -, -⟩ :=
      Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup eqs [] [] hx_sol
    let qTail : Fin n → ℚ := fun i ↦ q i.succ
    refine ⟨qTail, sub_eq_zero.mp (hx_ker (ratToRealVec qTail - x) fun g hg hg0 ↦ ?_)⟩
    have hq_gR : ∑ j : Fin (n + 1), (rowOf g j : ℝ) * (q j : ℝ) = 0 := by
      exact_mod_cast hq_eq (rowOf g) (List.mem_map_of_mem
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hg, hg0⟩)))
    obtain ⟨D, hD, hD_eq⟩ := hrow_eval g (ratToRealVec qTail)
    simp_rw [show ∀ j : Fin (n + 1), (q j : ℝ) = @Fin.cons n (fun _ ↦ ℝ) 1 (ratToRealVec qTail) j
      from fun j ↦ by cases j using Fin.cases <;> simp [hq0, qTail]] at hq_gR
    rw [hD_eq] at hq_gR
    have hg_q := (mul_eq_zero.mp hq_gR).resolve_left (Int.cast_ne_zero.mpr hD.ne')
    simp only [RatAffineForm.evalReal_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      at hg_q hg0 ⊢; linarith
  · let actMap : (ratPolyhedronOfForms S).extremePoints ℝ → S.powerset := fun x ↦
      ⟨S.filter (fun g ↦ g.evalReal x.val = 0), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    exact Finite.of_injective actMap fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <|
      (hchar x.property).2 (x.val - y.val) fun g hg hxg ↦ by
        have hmem : g ∈ (actMap y).val := by rw [← hxy]; exact Finset.mem_filter.mpr ⟨hg, hxg⟩
        have hyg : g.evalReal y.val = 0 := (Finset.mem_filter.mp hmem).2
        simp only [RatAffineForm.evalReal_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          at hxg hyg ⊢; linarith

/-- **Rationality and finiteness of extreme points** of `ratPolyhedron n S`. -/
theorem exists_rat_extremePoints_of_ratPolyhedron {n : ℕ} (S : Finset (RatAffineForm n)) :
    (ratPolyhedron n S).extremePoints ℝ ⊆ Set.range (ratToRealVec (n := n)) ∧
      ((ratPolyhedron n S).extremePoints ℝ).Finite :=
  (ratPolyhedron_eq_ratPolyhedronOfForms n S).symm ▸
    exists_rat_extremePoints_of_ratPolyhedronOfForms _

/-- Every nonempty compact polyhedron cut out by finitely many `RatAffineForm n` constraints
contains a rational point in its intrinsic interior (the centroid of its extreme points). -/
theorem exists_rat_mem_intrinsicInterior_of_ratPolyhedronOfForms {n : ℕ}
    {S : Finset (RatAffineForm n)} (hcomp : IsCompact (ratPolyhedronOfForms S))
    (hne : (ratPolyhedronOfForms S).Nonempty) :
    ∃ q : Fin n → ℚ, ratToRealVec q ∈ intrinsicInterior ℝ (ratPolyhedronOfForms S) := by
  classical
  obtain ⟨hsub, hfin⟩ := exists_rat_extremePoints_of_ratPolyhedronOfForms S
  have hconv := convex_ratPolyhedronOfForms S
  have hhull_eq : convexHull ℝ ((ratPolyhedronOfForms S).extremePoints ℝ) =
      ratPolyhedronOfForms S := by
    have hcl := closure_convexHull_extremePoints hcomp hconv
    rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hcl
  let V : Finset (Fin n → ℝ) := hfin.toFinset
  have hV_coe : (V : Set (Fin n → ℝ)) =
      (ratPolyhedronOfForms S).extremePoints ℝ := hfin.coe_toFinset
  have hV_ne : V.Nonempty := by
    rw [← Finset.coe_nonempty, hV_coe]; by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, convexHull_empty] at hhull_eq
    exact hne.ne_empty hhull_eq.symm
  have hV_sub : (V : Set (Fin n → ℝ)) ⊆ ratPolyhedronOfForms S := hV_coe ▸ extremePoints_subset
  obtain ⟨q, hqc⟩ := centroid_ratToRealVec_mem_range hV_ne fun v hv ↦ hsub (hV_coe ▸ hv)
  refine ⟨q, hqc ▸ ?_⟩
  let g : S → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun a ↦ a.val.toContAffineMap
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g (by
    ext x
    exact ⟨fun hx ↦ ⟨subset_affineSpan ℝ _ hx, fun a ↦ by simpa [g] using hx a.val a.property⟩,
      fun ⟨_, hx⟩ a ha ↦ by simpa [g] using hx ⟨a, ha⟩⟩)]
  refine ⟨convexHull_min hV_sub hconv (V.centroid_mem_convexHull hV_ne), fun a ⟨p, hpP, _⟩ ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀_lt⟩ : ∃ v ∈ V, g a v < 0 := by
    by_contra hall; push Not at hall
    have hz : ∀ y ∈ convexHull ℝ (V : Set (Fin n → ℝ)), g a y = 0 := fun y hy ↦
      Set.mem_singleton_iff.mp (convexHull_min (fun v hv ↦
        le_antisymm (by simpa [g] using hV_sub hv a.val a.property) (hall v hv))
        ((convex_singleton (0 : ℝ)).affine_preimage (g a).toAffineMap) hy)
    rw [hV_coe, hhull_eq] at hz; linarith [hz p hpP]
  have hsum_pos : 0 < ∑ v ∈ V, -(g a v) := Finset.sum_pos' (fun v hv ↦ neg_nonneg.mpr
    (by simpa [g] using hV_sub hv a.val a.property)) ⟨v₀, hv₀, neg_pos.mpr hv₀_lt⟩
  rw [Finset.sum_neg_distrib] at hsum_pos
  have hwt := Finset.sum_centroidWeights_eq_one_of_nonempty ℝ V hV_ne
  have hc_eval : g a (V.centroid ℝ id) = (V.card : ℝ)⁻¹ * ∑ v ∈ V, g a v := by
    change (g a).toAffineMap (V.affineCombination ℝ id (V.centroidWeights ℝ)) = _
    rw [Finset.map_affineCombination _ _ _ hwt,
      Finset.affineCombination_eq_linear_combination _ _ _ hwt]
    simp [Finset.centroidWeights_apply, ← Finset.mul_sum]
  rw [hc_eval]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hV_ne.card_pos)) (by linarith)

/-- Every nonempty `ratPolyhedron n S` contains a rational point in its intrinsic interior. -/
theorem exists_rat_mem_intrinsicInterior_of_ratPolyhedron {n : ℕ}
    {S : Finset (RatAffineForm n)} (hne : (ratPolyhedron n S).Nonempty) :
    ∃ q : Fin n → ℚ, ratToRealVec q ∈ intrinsicInterior ℝ (ratPolyhedron n S) := by
  rw [ratPolyhedron_eq_ratPolyhedronOfForms] at hne ⊢
  exact exists_rat_mem_intrinsicInterior_of_ratPolyhedronOfForms
    (ratPolyhedron_eq_ratPolyhedronOfForms n S ▸ isCompact_ratPolyhedron n S) hne

end RatToRealAndPolyhedra

end McNaughton

/-! ### Part 2: Kuhn Triangulation of the Unit Cube -/

namespace Geometry.SimplicialComplex

section KuhnCube

private lemma exists_max_of_chain {α : Type*} [Preorder α] {s : Finset α} (hs : s.Nonempty)
    (hch : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u) : ∃ m ∈ s, ∀ v ∈ s, v ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmt⟩ := ih ht fun u hu v hv ↦
        hch u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      rcases hch a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hm) with ham | hma
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun v hv ↦
          (Finset.mem_insert.mp hv).elim (fun e ↦ e ▸ ham) (hmt v)⟩
      · exact ⟨a, Finset.mem_insert_self a t, fun v hv ↦
          (Finset.mem_insert.mp hv).elim (fun e ↦ e ▸ le_rfl) fun h ↦ (hmt v h).trans hma⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht
      exact ⟨a, Finset.mem_singleton_self a, fun v hv ↦ by rw [Finset.mem_singleton.mp hv]⟩

private lemma exists_min_of_chain {α : Type*} [Preorder α] {s : Finset α} (hs : s.Nonempty)
    (hch : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u) : ∃ m ∈ s, ∀ v ∈ s, m ≤ v :=
  exists_max_of_chain (α := αᵒᵈ) hs fun u hu v hv ↦ (hch u hu v hv).symm

private lemma kuhnChain_affineIndependent {n : ℕ} {s : Finset (Fin n → ℝ)}
    (hs01 : ∀ v ∈ s, ∀ i : Fin n, v i = 0 ∨ v i = 1)
    (hs_ch : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u) : AffineIndependent ℝ ((↑) : s → Fin n → ℝ) := by
  classical
  rw [affineIndependent_iff]
  suffices h : ∀ (k : ℕ) (u : Finset s), u.card = k → ∀ (w : s → ℝ),
      (∑ x ∈ u, w x = 0) → (∑ x ∈ u, w x • (x : Fin n → ℝ) = 0) → ∀ x ∈ u, w x = 0 from
    fun u w hw hsum ↦ h u.card u rfl w hw hsum
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  rintro u rfl w hw hsum x hx
  have hch_u : ∀ a ∈ u, ∀ b ∈ u, (a : Fin n → ℝ) ≤ b ∨ (b : Fin n → ℝ) ≤ a :=
    fun a _ b _ ↦ hs_ch a.val a.property b.val b.property
  obtain ⟨m, hm, hm_max⟩ := exists_max_of_chain ⟨x, hx⟩ hch_u
  by_cases hu_er : (u.erase m).Nonempty
  · obtain ⟨m₂, hm₂, hm₂_max⟩ := exists_max_of_chain hu_er fun a ha b hb ↦
      hch_u a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hm₂_lt : (m₂ : Fin n → ℝ) < m := lt_of_le_of_ne (hm_max m₂ (Finset.mem_of_mem_erase hm₂))
      (fun h ↦ (Finset.ne_of_mem_erase hm₂) (Subtype.ext h))
    obtain ⟨i, hi_lt⟩ : ∃ i : Fin n, m₂.val i < m.val i := by
      by_contra hnot; push Not at hnot; exact hm₂_lt.not_ge fun j ↦ hnot j
    have hm_i : m.val i = 1 := (hs01 m.val m.property i).resolve_left fun h0 ↦ by
      rcases hs01 m₂.val m₂.property i with h | h <;> linarith
    have hy_i : ∀ y ∈ u.erase m, y.val i = 0 := fun y hy ↦ by
      have hm₂_i : m₂.val i = 0 := (hs01 m₂.val m₂.property i).resolve_right fun h1 ↦ by linarith
      have hle := hm₂_max y hy i; rcases hs01 y.val y.property i with h0 | h1 <;> [exact h0;
          linarith]
    have hsum_i : w m = 0 := by
      have h0 := congrFun hsum i
      rw [← Finset.add_sum_erase u (fun y ↦ w y • (y : Fin n → ℝ)) hm] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hm_i, mul_one,
        Finset.sum_apply] at h0
      rw [Finset.sum_eq_zero fun y hy ↦ by rw [hy_i y hy, mul_zero], add_zero] at h0; exact h0
    rcases eq_or_ne x m with rfl | hxm
    · exact hsum_i
    · exact ih _ (Finset.card_erase_lt_of_mem hm) (u.erase m) rfl w
        (by rw [← Finset.add_sum_erase u w hm, hsum_i, zero_add] at hw; exact hw)
        (by rw [← Finset.add_sum_erase u (fun y ↦ w y • (y : Fin n → ℝ)) hm, hsum_i, zero_smul,
          zero_add] at hsum; exact hsum) x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
  · have hsing : u.erase m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu_er
    have hxm : x = m := by
      by_contra hne; exact Finset.notMem_empty x (hsing ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
    rw [← Finset.add_sum_erase u w hm, hsing, Finset.sum_empty, add_zero] at hw; rwa [hxm]

private noncomputable def kuhnThresh {n : ℕ} (x : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  fun i ↦ if c ≤ x i then 1 else 0

private noncomputable def kuhnCanonSet {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {kuhnThresh x 1} ∪ {u | ∃ i : Fin n, 0 < x i ∧ x i < 1 ∧ u = kuhnThresh x (x i)}

private lemma kuhnChain_eq_canonSet {n : ℕ} {s : Finset (Fin n → ℝ)} (hs_ne : s.Nonempty)
    (hs01 : ∀ v ∈ s, ∀ i : Fin n, v i = 0 ∨ v i = 1)
    (hs_ch : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u) {α : (Fin n → ℝ) → ℝ}
    (hpos : ∀ u ∈ s, 0 < α u) (hsum : ∑ u ∈ s, α u = 1) {x : Fin n → ℝ}
    (hx : ∑ u ∈ s, α u • u = x) : (s : Set (Fin n → ℝ)) = kuhnCanonSet x := by
  classical
  obtain ⟨u₀, hu₀, hu₀_min⟩ := exists_min_of_chain hs_ne hs_ch
  have hx_val (j : Fin n) : x j = ∑ u ∈ s.filter (fun u ↦ u j = 1), α u := by
    rw [← hx, Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u hu ↦ by rcases hs01 u hu j with h | h <;> simp [h]
  have hsum_le (A B : Finset (Fin n → ℝ)) (hAB : A ⊆ B) (hBs : B ⊆ s) :
      ∑ v ∈ A, α v ≤ ∑ v ∈ B, α v :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun v hv _ ↦ (hpos v (hBs hv)).le
  have hthresh_eq (u : Fin n → ℝ) (hu : u ∈ s) :
      u = kuhnThresh x (∑ v ∈ s.filter (fun v ↦ u ≤ v), α v) := by
    ext j; simp only [kuhnThresh]; rw [hx_val j]
    rcases hs01 u hu j with huj0 | huj1
    · have hsub : s.filter (fun v ↦ v j = 1) ⊆ (s.filter (fun v ↦ u ≤ v)).erase u := fun v hv ↦ by
        obtain ⟨hvs, hvj⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by linarith [heq ▸ hvj],
          Finset.mem_filter.mpr ⟨hvs, (hs_ch u hu v hvs).resolve_right fun h ↦ by linarith [h j]⟩⟩
      have hle := hsum_le _ _ hsub ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      have hlt : ∑ v ∈ s.filter (fun v ↦ v j = 1), α v <
          ∑ v ∈ s.filter (fun v ↦ u ≤ v), α v := by
        linarith [Finset.add_sum_erase (s.filter fun v ↦ u ≤ v) α
          (Finset.mem_filter.mpr ⟨hu, le_rfl⟩), hpos u hu]
      simp [huj0, not_le.mpr hlt]
    · have hsub : s.filter (fun v ↦ u ≤ v) ⊆ s.filter (fun v ↦ v j = 1) := fun v hv ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          (hs01 v (Finset.mem_filter.mp hv).1 j).resolve_left
            fun h0 ↦ by linarith [(Finset.mem_filter.mp hv).2 j]⟩
      simp [huj1, hsum_le _ _ hsub (Finset.filter_subset _ _)]
  have hu₀_eq : u₀ = kuhnThresh x 1 := by
    have h1 := hthresh_eq u₀ hu₀
    rwa [Finset.filter_eq_self.mpr (fun v hv ↦ hu₀_min v hv), hsum] at h1
  ext u; refine ⟨fun hu ↦ ?_, ?_⟩
  · by_cases hlt : (s.filter fun v ↦ v < u).Nonempty
    · obtain ⟨vp, hvp, hvp_max⟩ := exists_max_of_chain hlt fun a ha b hb ↦
        hs_ch a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      obtain ⟨hvp_s, hvp_lt⟩ := Finset.mem_filter.mp hvp
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, vp i₀ < u i₀ := by
        by_contra hnot; push Not at hnot; exact hvp_lt.not_ge fun j ↦ hnot j
      have hvpi₀ : vp i₀ = 0 := (hs01 vp hvp_s i₀).resolve_right fun h1 ↦ by
        rcases hs01 u hu i₀ with h0' | h1' <;> linarith
      have hui₀ : u i₀ = 1 := (hs01 u hu i₀).resolve_left fun h0 ↦ by linarith
      have hxi₀ : x i₀ = ∑ v ∈ s.filter (fun v ↦ u ≤ v), α v := by
        rw [hx_val i₀]; congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hvs, hvi₀⟩ ↦ ⟨hvs, (hs_ch u hu v hvs).elim id fun hvu ↦
          (eq_or_lt_of_le hvu).elim (fun h ↦ h.ge) fun hvlt ↦ False.elim (by
            linarith [hvp_max v (Finset.mem_filter.mpr ⟨hvs, hvlt⟩) i₀])⟩,
          fun ⟨hvs, huv⟩ ↦ ⟨hvs, (hs01 v hvs i₀).resolve_left fun h0 ↦ by linarith [huv i₀]⟩⟩
      have hx0 : 0 < x i₀ := by
        rw [hxi₀]; have hle := hsum_le {u} (s.filter fun v ↦ u ≤ v)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hu, le_rfl⟩))
          (Finset.filter_subset _ _); simp only [Finset.sum_singleton] at hle; linarith [hpos u hu]
      have hx1 : x i₀ < 1 := by
        rw [hxi₀, ← hsum]
        have hsub : s.filter (fun v ↦ u ≤ v) ⊆ s.erase vp := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hvp_lt.not_ge (heq ▸ (Finset.mem_filter.mp hv).2),
            (Finset.mem_filter.mp hv).1⟩
        linarith [hsum_le _ _ hsub (Finset.erase_subset _ _),
          Finset.add_sum_erase s α hvp_s, hpos vp hvp_s]
      exact Or.inr ⟨i₀, hx0, hx1, by rw [hxi₀]; exact hthresh_eq u hu⟩
    · exact Or.inl ((le_antisymm ((hs_ch u hu u₀ hu₀).elim id fun h ↦
        le_of_eq (by_contra fun hne ↦ hlt ⟨u₀, Finset.mem_filter.mpr
          ⟨hu₀, lt_of_le_of_ne h (Ne.symm hne)⟩⟩)) (hu₀_min u hu)).trans hu₀_eq)
  · rintro (rfl | ⟨i, hx0, _, rfl⟩); · exact hu₀_eq ▸ hu₀
    have hAi : (s.filter fun v ↦ v i = 1).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hx_val i, hemp, Finset.sum_empty] at hx0; exact lt_irrefl 0 hx0
    obtain ⟨ui, hui, hui_min⟩ := exists_min_of_chain hAi fun a ha b hb ↦
      hs_ch a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    obtain ⟨hui_s, _⟩ := Finset.mem_filter.mp hui
    have hxi : x i = ∑ v ∈ s.filter (fun v ↦ ui ≤ v), α v := by
      rw [hx_val i]; congr 1; ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hvs, hvi⟩ ↦ ⟨hvs, hui_min v (Finset.mem_filter.mpr ⟨hvs, hvi⟩)⟩,
        fun ⟨hvs, huv⟩ ↦ ⟨hvs, (hs01 v hvs i).resolve_left fun h0 ↦ by linarith [huv i]⟩⟩
    rw [hxi, ← hthresh_eq ui hui_s]; exact hui_s

/-- The **Kuhn triangulation** of `McNaughton.unitCube n`, whose faces are nonempty chains of
`{0, 1}`-vectors in `Fin n → ℝ`. -/
def kuhnComplex (n : ℕ) : SimplicialComplex ℝ (Fin n → ℝ) where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, ∀ i : Fin n, v i = 0 ∨ v i = 1) ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦
    ⟨ht, fun v hv ↦ hs.2.1 v (hts hv), fun u hu v hv ↦ hs.2.2 u (hts hu) v (hts hv)⟩⟩
  indep := by exact fun hs ↦ kuhnChain_affineIndependent hs.2.1 hs.2.2
  inter_subset_convexHull := by
    classical
    intro s t hs ht x ⟨hxs, hxt⟩
    obtain ⟨α, hα0, hα1, hxα⟩ := Finset.mem_convexHull'.mp hxs
    obtain ⟨β, hβ0, hβ1, hxβ⟩ := Finset.mem_convexHull'.mp hxt
    let s' := s.filter fun u ↦ 0 < α u; let t' := t.filter fun v ↦ 0 < β v
    have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
    have ht'_sub : t' ⊆ t := Finset.filter_subset _ _
    have hs'_sum : ∑ u ∈ s', α u = 1 := (Finset.sum_subset hs'_sub fun u hus hu' ↦
      le_antisymm (not_lt.mp fun hp ↦ hu' (Finset.mem_filter.mpr ⟨hus, hp⟩)) (hα0 u hus)).trans hα1
    have ht'_sum : ∑ v ∈ t', β v = 1 := (Finset.sum_subset ht'_sub fun v hvt hv' ↦
      le_antisymm (not_lt.mp fun hp ↦ hv' (Finset.mem_filter.mpr ⟨hvt, hp⟩)) (hβ0 v hvt)).trans hβ1
    have hs'_vec : ∑ u ∈ s', α u • u = x := (Finset.sum_subset hs'_sub fun u hus hu' ↦ by
      rw [le_antisymm (not_lt.mp fun hp ↦ hu' (Finset.mem_filter.mpr ⟨hus, hp⟩)) (hα0 u hus),
        zero_smul]).trans hxα
    have ht'_vec : ∑ v ∈ t', β v • v = x := (Finset.sum_subset ht'_sub fun v hvt hv' ↦ by
      rw [le_antisymm (not_lt.mp fun hp ↦ hv' (Finset.mem_filter.mpr ⟨hvt, hp⟩)) (hβ0 v hvt),
        zero_smul]).trans hxβ
    have hset : (s' : Set (Fin n → ℝ)) = (t' : Set (Fin n → ℝ)) :=
      (kuhnChain_eq_canonSet (Finset.nonempty_of_sum_ne_zero (hs'_sum ▸ one_ne_zero))
        (fun v hv ↦ hs.2.1 v (hs'_sub hv)) (fun u hu v hv ↦ hs.2.2 u (hs'_sub hu) v (hs'_sub hv))
        (fun u hu ↦ (Finset.mem_filter.mp hu).2) hs'_sum hs'_vec).trans
        (kuhnChain_eq_canonSet (Finset.nonempty_of_sum_ne_zero (ht'_sum ▸ one_ne_zero))
          (fun v hv ↦ ht.2.1 v (ht'_sub hv)) (fun u hu v hv ↦ ht.2.2 u (ht'_sub hu) v (ht'_sub hv))
          (fun v hv ↦ (Finset.mem_filter.mp hv).2) ht'_sum ht'_vec).symm
    refine convexHull_mono (Set.subset_inter (Finset.coe_subset.mpr hs'_sub)
      (hset ▸ Finset.coe_subset.mpr ht'_sub)) ?_
    rw [← hs'_vec]
    exact (convex_convexHull ℝ _).sum_mem (fun u hu ↦ (Finset.mem_filter.mp hu).2.le) hs'_sum
      fun u hu ↦ subset_convexHull ℝ _ hu

/-- Membership characterization for faces of `kuhnComplex n`. -/
@[simp, grind =] theorem mem_kuhnComplex_faces {n : ℕ} {s : Finset (Fin n → ℝ)} :
    s ∈ (kuhnComplex n).faces ↔
      s.Nonempty ∧ (∀ v ∈ s, ∀ i : Fin n, v i = 0 ∨ v i = 1) ∧ ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u :=
  Iff.rfl

/-- The vertices of `kuhnComplex n` are precisely the `{0, 1}`-vectors in `Fin n → ℝ`. -/
theorem vertices_kuhnComplex (n : ℕ) :
    (kuhnComplex n).vertices = {v : Fin n → ℝ | ∀ i : Fin n, v i = 0 ∨ v i = 1} := by
  ext v; simp [mem_vertices, mem_kuhnComplex_faces]

/-- Every vertex of `kuhnComplex n` lies in `Set.range McNaughton.ratToRealVec`. -/
theorem vertices_kuhnComplex_subset_range_ratToRealVec (n : ℕ) :
    (kuhnComplex n).vertices ⊆ Set.range (McNaughton.ratToRealVec (n := n)) := by
  classical
  intro v hv; rw [vertices_kuhnComplex] at hv
  refine ⟨fun i ↦ if v i = 1 then 1 else 0, funext fun i ↦ ?_⟩
  rcases hv i with h | h <;> simp [McNaughton.ratToRealVec_apply, h]

/-- The faces of `kuhnComplex n` form a finite set. -/
theorem finite_faces_kuhnComplex (n : ℕ) : (kuhnComplex n).faces.Finite := by
  have hverts_fin : {v : Fin n → ℝ | ∀ i : Fin n, v i = 0 ∨ v i = 1}.Finite := by
    let f : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
    refine (Set.finite_range f).subset fun v hv ↦ ⟨fun i ↦ decide (v i = 1), funext fun i ↦ ?_⟩
    rcases hv i with h | h <;> simp [f, h]
  exact (hverts_fin.finite_subsets.preimage Finset.coe_injective.injOn).subset fun s hs v hv ↦
    hs.2.1 v hv

private lemma sum_Ici_sub {m : ℕ} (vals : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    (∑ k : Fin m, if (a : ℕ) ≤ (k : ℕ) then vals k.castSucc - vals k.succ else 0) =
      vals a - vals (Fin.last m) := by
  induction m with
  | zero => rw [Fin.eq_zero a]; simp
  | succ m ih =>
    cases a using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, sub_self]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ m + 1 ≤ (k : ℕ) by omega]
    | cast a' =>
      rw [Fin.sum_univ_castSucc]
      have hle_m : (a'.castSucc : ℕ) ≤ (Fin.last m : ℕ) := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact Fin.is_le a'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_m h]
      have hcongr : (∑ k : Fin m, if (a'.castSucc : ℕ) ≤ (k.castSucc : ℕ) then
          vals k.castSucc.castSucc - vals k.castSucc.succ else 0) =
          ∑ k : Fin m,
            if (a' : ℕ) ≤ (k : ℕ) then vals k.castSucc.castSucc - vals k.succ.castSucc else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.val_castSucc, Fin.castSucc_succ]
      rw [hcongr, ih (fun i ↦ vals i.castSucc) a', Fin.succ_last]; ring

private lemma kuhn_unitCube_weights {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ McNaughton.unitCube n) :
    ∃ (v : Fin (n + 1) → Fin n → ℝ) (w : Fin (n + 1) → ℝ),
      (Finset.univ.image v ∈ (kuhnComplex n).faces) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∑ k, w k • v k = x) ∧ (∀ k, 0 < w k → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ v k = kuhnThresh x c) := by
  classical
  cases n with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ⟨⟨0, by simp⟩, fun _ _ i ↦ i.elim0,
      fun _ _ _ _ ↦ Or.inl fun i ↦ i.elim0⟩, fun _ ↦ zero_le_one, by simp,
      by ext i; exact i.elim0, fun _ _ ↦ ⟨1, zero_lt_one, le_rfl, funext fun i ↦ i.elim0⟩⟩
  | succ m =>
    let π := Tuple.sortDesc x; have hanti : Antitone (x ∘ π) := Tuple.antitone_sortDesc x
    let vals : Fin (m + 3) → ℝ := Fin.cons 1 (Fin.snoc (α := fun _ ↦ ℝ) (x ∘ π) 0)
    have hvals0 : vals 0 = 1 := Fin.cons_zero 1 _
    have hvals_mid (r : Fin (m + 1)) : vals r.succ.castSucc = x (π r) := by
      simp [vals, Fin.cons_succ, Fin.snoc_castSucc]
    have hvals_last : vals (Fin.last (m + 2)) = 0 := by
      rw [← Fin.succ_last]; simp [vals, Fin.snoc_last]
    have hvals_anti : Antitone vals := by
      rw [← monotone_toDual_comp_iff, Fin.monotone_iff_le_succ]; intro k
      change vals k.succ ≤ vals k.castSucc
      cases k using Fin.cases with
      | zero =>
        rw [show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc from rfl, hvals_mid,
          Fin.castSucc_zero, hvals0]; exact (hx _).2
      | succ r =>
        cases r using Fin.lastCases with
        | last =>
          rw [Fin.succ_last]; change vals (Fin.last (m + 2)) ≤ vals (Fin.last m).succ.castSucc
          rw [hvals_last, hvals_mid]; exact (hx _).1
        | cast r' =>
          change vals r'.succ.succ.castSucc ≤ vals r'.castSucc.succ.castSucc
          rw [hvals_mid, hvals_mid]; exact hanti (Fin.castSucc_le_succ r')
    let v : Fin (m + 2) → Fin (m + 1) → ℝ :=
      fun k j ↦ if (π.symm j : ℕ) < (k : ℕ) then 1 else 0
    let w : Fin (m + 2) → ℝ := fun k ↦ vals k.castSucc - vals k.succ
    refine ⟨v, w, ⟨⟨v 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
        fun u hu i ↦ by obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu; dsimp [v]; split_ifs <;> simp,
        fun a ha b hb ↦ by
          obtain ⟨ka, -, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨kb, -, rfl⟩ := Finset.mem_image.mp hb
          rcases le_total (ka : ℕ) (kb : ℕ) with h | h
          · exact Or.inl fun i ↦ by
              dsimp [v]; split_ifs <;> [exact le_rfl; omega; exact zero_le_one; exact le_rfl]
          · exact Or.inr fun i ↦ by
              dsimp [v]; split_ifs <;> [exact le_rfl; omega; exact zero_le_one; exact le_rfl]⟩,
      fun k ↦ sub_nonneg.mpr (hvals_anti (Fin.castSucc_le_succ k)), ?_, ?_, ?_⟩
    · have htel := sum_Ici_sub vals 0
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte] at htel
      rw [htel, hvals0, hvals_last, sub_zero]
    · ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_ite, mul_one, mul_zero]
      let r := π.symm j
      have hcongr : (∑ k : Fin (m + 2), if (r : ℕ) < (k : ℕ) then w k else 0) =
          ∑ k : Fin (m + 2),
            if (r.succ.castSucc : ℕ) ≤ (k : ℕ) then vals k.castSucc - vals k.succ else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [if_congr (show (r : ℕ) < (k : ℕ) ↔ (r.succ.castSucc : ℕ) ≤ (k : ℕ) from by
            rw [Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff]) rfl rfl]
      rw [hcongr, sum_Ici_sub vals r.succ.castSucc, hvals_mid r, hvals_last, sub_zero]; simp [r]
    · intro k hwk; cases k using Fin.cases with
      | zero =>
        refine ⟨1, zero_lt_one, le_rfl, ?_⟩
        have hlt1 : vals (0 : Fin (m + 1)).succ.castSucc < 1 := by
          have : w 0 = vals 0 - vals (0 : Fin (m + 1)).succ.castSucc := rfl
          rw [hvals0] at this; linarith
        rw [hvals_mid] at hlt1
        ext j; simp only [v, kuhnThresh, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        have hnot : ¬ (1 : ℝ) ≤ x j := by
          linarith [show x j ≤ x (π 0) from by simpa using hanti (Fin.zero_le (π.symm j))]
        simp [hnot]
      | succ r =>
        let c := x (π r)
        have hwk' : vals r.succ.succ < c := by
          have : w r.succ = vals r.succ.castSucc - vals r.succ.succ := rfl
          rw [hvals_mid r] at this; linarith
        have hv_ge : 0 ≤ vals r.succ.succ := by
          cases r using Fin.lastCases with
          | last => change 0 ≤ vals (Fin.last (m + 2)); rw [hvals_last]
          | cast r' => change 0 ≤ vals r'.succ.succ.castSucc; rw [hvals_mid]; exact (hx _).1
        refine ⟨c, lt_of_le_of_lt hv_ge hwk', (hx _).2, ?_⟩
        ext j; simp only [v, kuhnThresh]
        by_cases hlt : (π.symm j : ℕ) < (r.succ : ℕ)
        · have hle : c ≤ x j := by
            have hle' : π.symm j ≤ r := Fin.le_def.mpr (by rw [Fin.val_succ] at hlt; omega)
            simpa [c] using hanti hle'
          simp only [hlt, hle, ↓reduceIte]
        · have hge : (r.succ : ℕ) ≤ (π.symm j : ℕ) := Nat.le_of_not_lt hlt
          have hr_lt : (r : ℕ) + 1 < m + 1 := by
            have := (π.symm j).isLt; simp only [Fin.val_succ] at hge; omega
          obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (show r ≠ Fin.last m from fun h ↦ by subst h; simp at hr_lt)
          change vals r'.succ.succ.castSucc < c at hwk'; rw [hvals_mid] at hwk'
          have hxj_le : x j ≤ x (π r'.succ) := by
            have hle' : r'.succ ≤ π.symm j := Fin.le_def.mpr (by
              rw [Fin.val_succ]; rw [Fin.val_succ, Fin.val_castSucc] at hge; omega)
            simpa using hanti hle'
          have hnot : ¬ c ≤ x j := by linarith
          simp only [hlt, hnot, ↓reduceIte]

/-- The underlying space of `kuhnComplex n` equals `McNaughton.unitCube n`. -/
theorem space_kuhnComplex (n : ℕ) : (kuhnComplex n).space = McNaughton.unitCube n := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · refine Set.iUnion₂_subset fun s hs ↦ convexHull_min (fun v hv i ↦ ?_)
      (McNaughton.convex_unitCube n)
    rcases hs.2.1 v hv i with h | h <;> simp [h]
  · obtain ⟨v, w, hs_face, hw_nn, hw_sum, hsum_v, -⟩ := kuhn_unitCube_weights hx
    refine mem_space_iff.mpr ⟨Finset.univ.image v, hs_face, ?_⟩
    rw [← hsum_v]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hw_nn k) hw_sum fun k _ ↦
      subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

end KuhnCube

/-! ### Part 3: Purity, Rational Arrangement, and Centroidal Subdivision -/

section PurityAndArrangement

private lemma exists_mem_open_diff_affineSubspaces {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (L : List (AffineSubspace ℝ (Fin n → ℝ)))
    (hL : ∀ A ∈ L, A ≠ ⊤) : ∃ x ∈ U, ∀ A ∈ L, x ∉ A := by
  suffices h : ∀ (L : List (AffineSubspace ℝ (Fin n → ℝ))), (∀ A ∈ L, A ≠ ⊤) →
      (U ∩ ⋂ A ∈ L, (A : Set (Fin n → ℝ))ᶜ).Nonempty ∧
        IsOpen (U ∩ ⋂ A ∈ L, (A : Set (Fin n → ℝ))ᶜ) by
    obtain ⟨⟨x, hxU, hxL⟩, _⟩ := h L hL
    exact ⟨x, hxU, fun A hAL hxA ↦ (Set.mem_iInter₂.mp hxL A hAL) hxA⟩
  intro L hL; induction L with
  | nil => simpa using ⟨hU_ne, hU_open⟩
  | cons A L ih =>
    obtain ⟨⟨x₀, hx₀⟩, hopen⟩ := ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB)
    have h_ne' : ((U ∩ ⋂ B ∈ L, (B : Set (Fin n → ℝ))ᶜ) ∩ (A : Set (Fin n → ℝ))ᶜ).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hL A List.mem_cons_self (top_unique ((hopen.affineSpan_eq_top ⟨x₀, hx₀⟩) ▸
        affineSpan_le.mpr fun y hy ↦ by_contra fun hyA ↦ Set.notMem_empty y (hemp ▸ ⟨hy, hyA⟩)))
    have heq : (U ∩ ⋂ B ∈ A :: L, (B : Set (Fin n → ℝ))ᶜ) =
        (U ∩ ⋂ B ∈ L, (B : Set (Fin n → ℝ))ᶜ) ∩ (A : Set (Fin n → ℝ))ᶜ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, List.mem_cons,
        forall_eq_or_imp]; tauto
    rw [heq]; exact ⟨h_ne', hopen.inter A.isClosed_of_finiteDimensional.isOpen_compl⟩

/-- Any finite simplicial complex in `Fin n → ℝ` with underlying space `McNaughton.unitCube n` is
pure of dimension `n`: every face extends to a face of cardinality `n + 1`. -/
theorem exists_subset_card_eq_succ_of_space_eq_unitCube {n : ℕ}
    {K : SimplicialComplex ℝ (Fin n → ℝ)} (hK_fin : K.faces.Finite)
    (hK_space : K.space = McNaughton.unitCube n) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) :
    ∃ σ ∈ K.faces, τ ⊆ σ ∧ σ.card = n + 1 := by
  classical
  have : Nonempty τ := (K.nonempty_of_mem_faces hτ).coe_sort
  let c : Fin n → ℝ := τ.centroid ℝ id
  have hc_int_r : c ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range ((↑) : τ → Fin n → ℝ))) := by
    have h := (K.indep hτ).centroid_mem_intrinsicInterior_convexHull
    rwa [Finset.centroid_univ] at h
  have hc_int : c ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))) := by
    simpa [Subtype.range_coe] using hc_int_r
  let bad := hK_fin.toFinset.filter fun σ ↦ ¬ τ ⊆ σ
  have hbad_not : ∀ σ ∈ bad, c ∉ convexHull ℝ (σ : Set (Fin n → ℝ)) := fun σ hσ hcσ ↦ by
    have hinter : c ∈ convexHull ℝ ((τ ∩ σ : Finset _) : Set (Fin n → ℝ)) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hτ (hK_fin.mem_toFinset.mp (Finset.mem_filter.mp hσ).1)
        ⟨intrinsicInterior_subset hc_int, hcσ⟩
    have huniv := (K.indep hτ).eq_univ_of_mem_intrinsicInterior_convexHull hc_int_r
      (s := {v : τ | v.val ∈ σ}) (by convert hinter using 2; ext v; simp [and_comm])
    exact (Finset.mem_filter.mp hσ).2 fun v hv ↦
      (show (⟨v, hv⟩ : τ) ∈ {v : τ | v.val ∈ σ} from huniv ▸ Set.mem_univ _)
  obtain ⟨r, hr_pos, hr_disj⟩ : ∃ r > 0, ∀ σ ∈ bad,
      ∀ x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)), r ≤ dist x c := by
    by_cases hne : bad.Nonempty
    · have hσ_r : ∀ σ : bad, ∃ r > 0,
          ∀ x ∈ convexHull ℝ (σ.val : Set (Fin n → ℝ)), r ≤ dist x c := fun ⟨σ, hσ⟩ ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
          (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.isOpen_compl c (hbad_not σ hσ)
        exact ⟨r, hr, fun x hx ↦ not_lt.mp fun hlt ↦
          hball (Metric.mem_ball.mpr (dist_comm c x ▸ hlt)) hx⟩
      choose ρ hρ_pos hρ_le using hσ_r; let R := Finset.univ.image ρ
      have hRne : R.Nonempty := ⟨ρ ⟨hne.choose, hne.choose_spec⟩, by simp [R]⟩
      obtain ⟨s₀, -, hs₀⟩ := Finset.mem_image.mp (R.min'_mem hRne)
      exact ⟨R.min' hRne, hs₀ ▸ hρ_pos s₀, fun σ hσ x hx ↦
        (R.min'_le _ (Finset.mem_image_of_mem ρ (Finset.mem_univ ⟨σ, hσ⟩))).trans
          (hρ_le ⟨σ, hσ⟩ x hx)⟩
    · exact ⟨1, one_pos, fun σ hσ ↦ False.elim (hne ⟨σ, hσ⟩)⟩
  have hint_cube : interior (McNaughton.unitCube n) =
      {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i ∧ x i < 1} := by
    rw [McNaughton.unitCube_def, show {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1} =
        Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_imp_iff],
      interior_pi_set Set.finite_univ]; ext x; simp [interior_Icc]
  have hU_ne : (Metric.ball c r ∩ interior (McNaughton.unitCube n)).Nonempty := by
    have hc_cube := hK_space ▸ K.convexHull_subset_space hτ (intrinsicInterior_subset hc_int)
    let m : Fin n → ℝ := fun _ ↦ 1 / 2; let t : ℝ := min (1 / 2) (r / (2 * (dist m c + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    refine ⟨(1 - t) • c + t • m, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • c + t • m - c = t • (m - c) by module,
        norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      calc t * dist m c ≤ (r / (2 * (dist m c + 1))) * dist m c :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
        _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [dist_nonneg (x := m) (y := c)]
    · rw [hint_cube]; intro i; have hci := (McNaughton.mem_unitCube_iff.mp hc_cube) i
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]; exact ⟨by nlinarith, by nlinarith⟩
  let spanFn : Finset (Fin n → ℝ) → AffineSubspace ℝ (Fin n → ℝ) :=
    fun σ ↦ affineSpan ℝ (σ : Set (Fin n → ℝ))
  let L := (hK_fin.toFinset.filter fun σ ↦ σ.card ≤ n).toList.map spanFn
  have hL : ∀ A ∈ L, A ≠ ⊤ := fun A hA htop ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hA
    have hσ_mem := Finset.mem_filter.mp (Finset.mem_toList.mp hσ)
    have hσ_ne := K.nonempty_of_mem_faces (hK_fin.mem_toFinset.mp hσ_mem.1)
    have hdir : Module.finrank ℝ (spanFn σ).direction < n := by
      dsimp only [spanFn]; rw [direction_affineSpan]
      have hle := finrank_vectorSpan_image_finset_le ℝ (id : (Fin n → ℝ) → (Fin n → ℝ)) σ
        (Nat.sub_add_cancel hσ_ne.card_pos).symm
      rw [Finset.coe_image, Set.image_id] at hle
      have hle_n : σ.card ≤ n := hσ_mem.2; have hpos : 0 < σ.card := hσ_ne.card_pos; omega
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hdir
    exact lt_irrefl n hdir
  obtain ⟨x, ⟨hx_ball, hx_int⟩, hx_notL⟩ :=
    exists_mem_open_diff_affineSubspaces (Metric.isOpen_ball.inter isOpen_interior) hU_ne L hL
  obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp (hK_space ▸ interior_subset hx_int)
  have hτ_sub : τ ⊆ σ := by
    by_contra hnot; exact (not_le_of_gt (Metric.mem_ball.mp hx_ball))
      (hr_disj σ (Finset.mem_filter.mpr ⟨hK_fin.mem_toFinset.mpr hσ, hnot⟩) x hxσ)
  have hnot_le : ¬ σ.card ≤ n := fun hle ↦ hx_notL (spanFn σ) (List.mem_map_of_mem
    (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hK_fin.mem_toFinset.mpr hσ, hle⟩)))
    (convexHull_subset_affineSpan _ hxσ)
  have hσ_le : σ.card ≤ n + 1 := by
    have h := (K.indep hσ).card_le_finrank_succ; rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq
      (Module.finrank_fin_fun ℝ)) 1)
  exact ⟨σ, hσ, hτ_sub, by omega⟩

/-- Every face of `kuhnComplex n` extends to a face of cardinality `n + 1`. -/
theorem exists_subset_card_eq_succ_of_mem_kuhnComplex {n : ℕ} {τ : Finset (Fin n → ℝ)}
    (hτ : τ ∈ (kuhnComplex n).faces) :
    ∃ σ ∈ (kuhnComplex n).faces, τ ⊆ σ ∧ σ.card = n + 1 :=
  exists_subset_card_eq_succ_of_space_eq_unitCube
    (finite_faces_kuhnComplex n) (space_kuhnComplex n) hτ

/-- Every maximal face (facet) of `kuhnComplex n` has cardinality `n + 1`. -/
theorem card_eq_succ_of_mem_facets_kuhnComplex {n : ℕ} {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ (kuhnComplex n).facets) : σ.card = n + 1 := by
  obtain ⟨τ, hτ, hστ, hcard⟩ := exists_subset_card_eq_succ_of_mem_kuhnComplex hσ.1
  rw [hσ.2 hτ hστ]; exact hcard

end PurityAndArrangement

end Geometry.SimplicialComplex

namespace McNaughton

section ArrangementAndBarycentric

private def ratSignCell {n : ℕ} {κ : Type*} (g : κ → RatAffineForm n) (τ : κ → SignType) :
    Set (Fin n → ℝ) := {x | ∀ i, SignType.sign ((g i).evalReal x) = τ i ∨ (g i).evalReal x = 0}

private def ratOpenSignCell {n : ℕ} {κ : Type*} (g : κ → RatAffineForm n) (τ : κ → SignType) :
    Set (Fin n → ℝ) := {x | ∀ i, SignType.sign ((g i).evalReal x) = τ i}

private def signCellForms {n : ℕ} {κ : Type*} [Fintype κ] (g : κ → RatAffineForm n)
    (τ : κ → SignType) : Finset (RatAffineForm n) :=
  (Finset.univ.filter fun i : κ ↦ τ i = 0 ∨ τ i = -1).image g ∪
    (Finset.univ.filter fun i : κ ↦ τ i = 0 ∨ τ i = 1).image (fun i ↦ (g i).neg)

private lemma ratPolyhedronOfForms_signCellForms {n : ℕ} {κ : Type*} [Fintype κ]
    (g : κ → RatAffineForm n) (τ : κ → SignType) :
    ratPolyhedronOfForms (signCellForms g τ) = ratSignCell g τ := by
  ext x; simp only [mem_ratPolyhedronOfForms_iff, signCellForms, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ratSignCell, Set.mem_ofPred_eq]
  refine ⟨fun h i ↦ ?_, fun h f hf ↦ ?_⟩
  · rcases hτ : τ i with _ | _ | _
    · have hle := h _ (Or.inl ⟨i, Or.inl hτ, rfl⟩); have hge := h _ (Or.inr ⟨i, Or.inl hτ, rfl⟩)
      rw [RatAffineForm.evalReal_neg] at hge; exact Or.inr (le_antisymm hle (by linarith))
    · exact (lt_or_eq_of_le (h _ (Or.inl ⟨i, Or.inr hτ, rfl⟩))).elim
        (fun h ↦ Or.inl (sign_eq_neg_one_iff.mpr h)) Or.inr
    · have hge := h _ (Or.inr ⟨i, Or.inr hτ, rfl⟩); rw [RatAffineForm.evalReal_neg] at hge
      exact (lt_or_eq_of_le (by linarith : 0 ≤ (g i).evalReal x)).elim
        (fun h ↦ Or.inl (sign_eq_one_iff.mpr h)) (fun h ↦ Or.inr h.symm)
  · rcases hf with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (h i).elim (fun hsi ↦ hi.elim (fun h0 ↦ (sign_eq_zero_iff.mp (hsi.trans h0)).le)
        (fun h1 ↦ (sign_eq_neg_one_iff.mp (hsi.trans h1)).le)) le_of_eq
    · rw [RatAffineForm.evalReal_neg]
      exact (h i).elim (fun hsi ↦ hi.elim (fun h0 ↦ neg_nonpos.mpr
        (sign_eq_zero_iff.mp (hsi.trans h0)).ge)
        (fun h1 ↦ neg_nonpos.mpr (sign_eq_one_iff.mp (hsi.trans h1)).le)) (fun h0 ↦ by simp [h0])

private lemma intrinsicInterior_ratPolyhedronOfForms_signCellForms {n : ℕ} {κ : Type*} [Fintype κ]
    (g : κ → RatAffineForm n) (τ : κ → SignType) (hne : (ratOpenSignCell g τ).Nonempty) :
    intrinsicInterior ℝ (ratPolyhedronOfForms (signCellForms g τ)) = ratOpenSignCell g τ := by
  let allF : signCellForms g τ → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun f ↦ f.val.toContAffineMap
  have hP_all : ratPolyhedronOfForms (signCellForms g τ) =
      {x | x ∈ affineSpan ℝ (ratPolyhedronOfForms (signCellForms g τ)) ∧
        ∀ f, allF f x ≤ 0} := by
    ext x
    exact ⟨fun hx ↦ ⟨subset_affineSpan ℝ _ hx, fun f ↦ by simpa [allF] using hx f.val f.property⟩,
      fun ⟨_, hx⟩ f hf ↦ by simpa [allF] using hx ⟨f, hf⟩⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀P : p₀ ∈ ratPolyhedronOfForms (signCellForms g τ) := by
    rw [ratPolyhedronOfForms_signCellForms]; exact fun i ↦ Or.inl (hp₀ i)
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_forall_lt allF hP_all]
  refine ⟨fun ⟨hxP, hx_lt⟩ i ↦ ?_, fun hxτ ↦ ⟨?_, ?_⟩⟩
  · rw [ratPolyhedronOfForms_signCellForms] at hxP
    rcases hτ : τ i with _ | _ | _
    · rw [(hxP i).elim (fun hsi ↦ sign_eq_zero_iff.mp (hsi.trans hτ)) id, sign_zero]; rfl
    · have hmem : g i ∈ signCellForms g τ := Finset.mem_union_left _
        (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hτ⟩))
      have hlt := hx_lt ⟨g i, hmem⟩ ⟨p₀, hp₀P, by
        simpa [allF] using sign_eq_neg_one_iff.mp ((hp₀ i).trans hτ)⟩
      rw [sign_eq_neg_one_iff.mpr (by simpa [allF] using hlt)]; rfl
    · have hmem : (g i).neg ∈ signCellForms g τ := Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hτ⟩))
      have hlt := hx_lt ⟨(g i).neg, hmem⟩ ⟨p₀, hp₀P, by
        simpa [allF] using sign_eq_one_iff.mp ((hp₀ i).trans hτ)⟩
      simp only [allF, RatAffineForm.toContAffineMap_apply, RatAffineForm.evalReal_neg,
        neg_lt_zero] at hlt
      rw [sign_eq_one_iff.mpr hlt]; rfl
  · rw [ratPolyhedronOfForms_signCellForms]; exact fun i ↦ Or.inl (hxτ i)
  · rintro ⟨f, hf⟩ ⟨p, hpP, hfp⟩
    rw [ratPolyhedronOfForms_signCellForms] at hpP
    simp only [signCellForms, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hf
    rcases hf with ⟨i, hτi, rfl⟩ | ⟨i, hτi, rfl⟩
    · have hne0 : τ i ≠ 0 := fun h0 ↦ by
        have hp0 : (g i).evalReal p = 0 :=
          (hpP i).elim (fun hsi ↦ sign_eq_zero_iff.mp (hsi.trans h0)) id
        simp [allF, hp0] at hfp
      simpa [allF] using sign_eq_neg_one_iff.mp ((hxτ i).trans (hτi.resolve_left hne0))
    · have hne0 : τ i ≠ 0 := fun h0 ↦ by
        have hp0 : (g i).evalReal p = 0 :=
          (hpP i).elim (fun hsi ↦ sign_eq_zero_iff.mp (hsi.trans h0)) id
        simp [allF, hp0] at hfp
      simpa [allF] using sign_eq_one_iff.mp ((hxτ i).trans (hτi.resolve_left hne0))

/-- **Rational arrangement subdivision**: for any finite family of polyhedra
`PolyhedronOfForms (S j)` inside `unitCube n`, there exists a finite rational simplicial complex `K`
with `K.space = unitCube n`, rational vertices, every face extending to an `(n + 1)`-face, and
every simplex contained in each `PolyhedronOfForms (S j)` that its open simplex meets. -/
theorem exists_rat_subdivision_of_polyhedra {n : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Finset (IntAffineForm n)) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin n → ℝ), K.faces.Finite ∧ K.space = unitCube n ∧
      K.vertices ⊆ Set.range (ratToRealVec (n := n)) ∧
      (∀ τ ∈ K.faces, ∃ σ ∈ K.faces, τ ⊆ σ ∧ σ.card = n + 1) ∧
      (∀ s ∈ K.faces, ∀ j : ι, (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩
        PolyhedronOfForms (S j)).Nonempty →
        convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ PolyhedronOfForms (S j)) := by
  classical
  let _ := Fintype.ofFinite ι
  let cubeForms₀ : Finset (IntAffineForm n) :=
    (Finset.univ.image fun i : Fin n ↦ ⟨0, -Pi.single i 1⟩) ∪
      (Finset.univ.image fun i : Fin n ↦ ⟨-1, Pi.single i 1⟩)
  let forms : Finset (IntAffineForm n) := Finset.univ.biUnion S ∪ cubeForms₀
  let g : forms → RatAffineForm n := fun f ↦ RatAffineForm.ofInt f.val
  let f₀ (i : Fin n) : forms := ⟨⟨0, -Pi.single i 1⟩,
    Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  let f₁ (i : Fin n) : forms := ⟨⟨-1, Pi.single i 1⟩,
    Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have hf₀ (i : Fin n) (x : Fin n → ℝ) : (g (f₀ i)).evalReal x = -x i := by
    simp only [g, f₀, RatAffineForm.ofInt_evalReal, IntAffineForm.evalReal_def, Int.cast_zero,
      zero_add, Pi.neg_apply, Int.cast_neg, Pi.single_apply, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
      (fun h' ↦ (h' (Finset.mem_univ i)).elim)]; simp
  have hf₁ (i : Fin n) (x : Fin n → ℝ) : (g (f₁ i)).evalReal x = x i - 1 := by
    simp only [g, f₁, RatAffineForm.ofInt_evalReal, IntAffineForm.evalReal_def, Int.cast_neg,
      Int.cast_one, Pi.single_apply]
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
      (fun h' ↦ (h' (Finset.mem_univ i)).elim)]; simp; ring
  have hcube_mem (x : Fin n → ℝ) :
      x ∈ unitCube n ↔ ∀ i : Fin n, (g (f₀ i)).evalReal x ≤ 0 ∧ (g (f₁ i)).evalReal x ≤ 0 := by
    simp_rw [mem_unitCube_iff, hf₀, hf₁]
    exact forall_congr' fun i ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let J := {τ : forms → SignType // (unitCube n ∩ ratOpenSignCell g τ).Nonempty}
  have : Finite J := Subtype.finite
  let P : J → Set (Fin n → ℝ) := fun q ↦ ratPolyhedronOfForms (signCellForms g q.val)
  have hP_eq (q : J) : P q = ratSignCell g q.val := ratPolyhedronOfForms_signCellForms g q.val
  have hP_sub (q : J) : P q ⊆ unitCube n := fun x hx ↦ (hcube_mem x).mpr fun i ↦ by
    obtain ⟨p₀, hp₀_c, hp₀_τ⟩ := q.property; rw [hP_eq q] at hx
    have hle_of (k : forms) (hp : (g k).evalReal p₀ ≤ 0) : (g k).evalReal x ≤ 0 :=
      (hx k).elim (fun hsi ↦ by
        rcases hτ : q.val k with _ | _ | _
        · exact (sign_eq_zero_iff.mp (hsi.trans hτ)).le
        · exact (sign_eq_neg_one_iff.mp (hsi.trans hτ)).le
        · exact absurd (sign_eq_one_iff.mp ((hp₀_τ k).trans hτ)) (not_lt.mpr hp)) le_of_eq
    exact ⟨hle_of (f₀ i) ((hcube_mem p₀).mp hp₀_c i).1,
      hle_of (f₁ i) ((hcube_mem p₀).mp hp₀_c i).2⟩
  have hPc (q : J) : IsCompact (P q) :=
    (isCompact_unitCube n).of_isClosed_subset (isClosed_ratPolyhedronOfForms _) (hP_sub q)
  have hPv (q : J) : Convex ℝ (P q) := convex_ratPolyhedronOfForms _
  have hPne (q : J) : (P q).Nonempty := by
    obtain ⟨z, -, hz⟩ := q.property; exact ⟨z, (hP_eq q).symm ▸ fun i ↦ Or.inl (hz i)⟩
  choose r_pt hr_pt using fun q : J ↦
    exists_rat_mem_intrinsicInterior_of_ratPolyhedronOfForms (hPc q) (hPne q)
  have hri (q : J) : intrinsicInterior ℝ (P q) = ratOpenSignCell g q.val :=
    intrinsicInterior_ratPolyhedronOfForms_signCellForms g q.val ⟨q.property.choose,
        q.property.choose_spec.2⟩
  have hcell : ∀ ⦃x : Fin n → ℝ⦄ ⦃τ : forms → SignType⦄, x ∈ unitCube n → x ∈ ratSignCell g τ →
      ∃ q : J, x ∈ intrinsicInterior ℝ (P q) ∧ P q ⊆ ratSignCell g τ := fun x τ hx hxτ ↦ by
    let q : J := ⟨fun i ↦ SignType.sign ((g i).evalReal x), x, hx, fun _ ↦ rfl⟩
    exact ⟨q, (hri q).symm ▸ fun _ ↦ rfl, by
      rw [hP_eq q]; exact fun y hy i ↦ (hy i).elim
        (fun h ↦ (hxτ i).elim (fun h' ↦ Or.inl (h.trans h')) (fun h0 ↦ Or.inr
          (sign_eq_zero_iff.mp (h.trans (by dsimp [q]; rw [h0, sign_zero]))))) Or.inr⟩
  have hdisj : Pairwise fun q₁ q₂ : J ↦
      Disjoint (intrinsicInterior ℝ (P q₁)) (intrinsicInterior ℝ (P q₂)) := fun q₁ q₂ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_; rw [hri] at hx₁ hx₂
    exact Subtype.ext (funext fun i ↦ (hx₁ i).symm.trans (hx₂ i))
  obtain ⟨K, hKs, hKP, hKf, -⟩ := Geometry.SimplicialComplex.exists_subdivision P hPc hPv
    (fun q ↦ ratToRealVec (r_pt q)) hr_pt (locallyFinite_of_finite P) hdisj
    fun q ↦ TauCeti.intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior q
      (hPc q).isClosed fun x hx ↦ by
        obtain ⟨q', hq', hsub⟩ := hcell (hP_sub q hx) ((hP_eq q).symm ▸ hx)
        exact ⟨q', hq', (hP_eq q).symm ▸ hsub⟩
  have hK_fin : K.faces.Finite := (Set.finite_iUnion fun q : J ↦ (hKP q).2).subset fun s hs ↦ by
    obtain ⟨q, -, hsq⟩ := hKf s hs
    exact Set.mem_iUnion.mpr ⟨q, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsq⟩⟩
  have hK_space : K.space = unitCube n := by
    rw [hKs]; ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨q, hxq⟩; exact hP_sub q hxq
    · intro hx; obtain ⟨q, hxq, -⟩ := hcell hx (fun _ ↦ Or.inl rfl)
      exact ⟨q, intrinsicInterior_subset hxq⟩
  have hK_rat : K.vertices ⊆ Set.range (ratToRealVec (n := n)) := fun v hv ↦ by
    obtain ⟨q, hqv, -⟩ := hKf {v} hv; rw [Finset.mem_singleton] at hqv; exact ⟨r_pt q, hqv⟩
  refine ⟨K, hK_fin, hK_space, hK_rat, fun τ hτ ↦
    Geometry.SimplicialComplex.exists_subset_card_eq_succ_of_space_eq_unitCube hK_fin hK_space hτ,
    fun s hs j ⟨x, hxs, hxP⟩ y hy ↦ ?_⟩
  obtain ⟨q, -, hsq⟩ := hKf s hs
  have hs_cell : convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ ratSignCell g q.val :=
    (ratPolyhedronOfForms_signCellForms g q.val) ▸ convexHull_min hsq (hPv q)
  refine ⟨hK_space ▸ K.convexHull_subset_space hs hy, fun f hf ↦ ?_⟩
  let fi : forms := ⟨f, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hf⟩)⟩
  have hsign_const : (∀ z ∈ convexHull ℝ (s : Set (Fin n → ℝ)), 0 ≤ (g fi).evalReal z) ∨
      ∀ z ∈ convexHull ℝ (s : Set (Fin n → ℝ)), (g fi).evalReal z ≤ 0 := by
    have hall (z : Fin n → ℝ) (hz : z ∈ convexHull ℝ (s : Set (Fin n → ℝ))) := hs_cell hz fi
    rcases hq : q.val fi with _ | _ | _
    · exact Or.inr fun z hz ↦
        (hall z hz).elim (fun h ↦ (sign_eq_zero_iff.mp (h.trans hq)).le) le_of_eq
    · exact Or.inr fun z hz ↦
        (hall z hz).elim (fun h ↦ (sign_eq_neg_one_iff.mp (h.trans hq)).le) le_of_eq
    · exact Or.inl fun z hz ↦
        (hall z hz).elim (fun h ↦ (sign_eq_one_iff.mp (h.trans hq)).le) ge_of_eq
  rcases hsign_const with hnn | hle
  · have hx_le : (g fi).evalReal x ≤ 0 := by simpa [g, fi] using hxP.2 f hf
    have hy_0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := (g fi).toContAffineMap.toAffineMap) (fun z hz ↦ by simpa using hnn z hz) hxs
      (by simpa using le_antisymm hx_le (hnn x (intrinsicInterior_subset hxs))) hy
    simpa [g, fi] using hy_0.le
  · simpa [g, fi] using hle y hy

private lemma subset_convexHull_of_intrinsicInterior_subset {n : ℕ} {t s : Finset (Fin n → ℝ)}
    (ht : t.Nonempty) (hsub : intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin n → ℝ))) ⊆
      intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) :
    convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) := by
  obtain ⟨c, hc⟩ := (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr ht)).intrinsicInterior
    (convex_convexHull ℝ _)
  have hconv_t : Convex ℝ (convexHull ℝ (t : Set (Fin n → ℝ))) := convex_convexHull ℝ _
  intro y hy
  have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) • c + (1 - 1 / ((k : ℝ) + 2)) • y)
      Filter.atTop (nhds ((0 : ℝ) • c + ((1 : ℝ) - 0) • y)) :=
    (h0.smul_const c).add ((tendsto_const_nhds (x := (1 : ℝ)).sub h0).smul_const y)
  simp only [zero_smul, zero_add, sub_zero, one_smul] at htend
  exact (s.finite_toSet.isCompact_convexHull ℝ).isClosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k ↦ intrinsicInterior_subset (hsub
      (hconv_t.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hc (subset_intrinsicClosure hy)
        ⟨1 / ((k : ℝ) + 2), 1 - 1 / ((k : ℝ) + 2), by positivity, sub_pos.mpr
          (by rw [div_lt_one (by positivity)]; linarith), add_sub_cancel _ _, rfl⟩)))

/-- **Centroidal full rational subdivision**: refining `exists_rat_subdivision_of_polyhedra` via
`Geometry.SimplicialComplex.exists_subdivision_centroid_mem` yields a finite rational complex `L` on
`unitCube n` compatible with every `PolyhedronOfForms (S j)` and satisfying the full-subcomplex
property for every union `P = ⋃ j ∈ J, PolyhedronOfForms (S j)`. -/
theorem exists_full_rat_subdivision_of_union {n : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Finset (IntAffineForm n)) :
    ∃ L : Geometry.SimplicialComplex ℝ (Fin n → ℝ), L.faces.Finite ∧ L.space = unitCube n ∧
      L.vertices ⊆ Set.range (ratToRealVec (n := n)) ∧
      (∀ τ ∈ L.faces, ∃ σ ∈ L.faces, τ ⊆ σ ∧ σ.card = n + 1) ∧
      (∀ s ∈ L.faces, ∀ j : ι, (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩
        PolyhedronOfForms (S j)).Nonempty →
        convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ PolyhedronOfForms (S j)) ∧
      (∀ J : Set ι, let P : Set (Fin n → ℝ) := ⋃ j ∈ J, PolyhedronOfForms (S j)
        (∀ t ∈ L.faces, convexHull ℝ ((t : Set (Fin n → ℝ)) ∩ P) ⊆ P) ∧
        (∀ x ∈ P, ∃ t ∈ L.faces,
          x ∈ convexHull ℝ (t : Set (Fin n → ℝ)) ∧ convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ P)) := by
  classical
  obtain ⟨K, hK_fin, hK_space, hK_rat, -, hK_compat⟩ := exists_rat_subdivision_of_polyhedra S
  let _ : Fintype K.faces := hK_fin.fintype
  obtain ⟨L, hL_space, -, hL_cent, hL_lf⟩ :=
    Geometry.SimplicialComplex.exists_subdivision_centroid_mem K (locallyFinite_of_finite _)
  have hL_fin : L.faces.Finite := by
    have hres := Geometry.SimplicialComplex.finite_faces_restrict hL_lf (isCompact_unitCube n)
    rwa [Geometry.SimplicialComplex.restrict_eq_self_of_space_subset
      (hL_space ▸ hK_space ▸ Set.Subset.rfl)] at hres
  have hL_space_cube : L.space = unitCube n := hL_space.trans hK_space
  have hL_rat : L.vertices ⊆ Set.range (ratToRealVec (n := n)) := fun v hv ↦ by
    obtain ⟨s, hs, hcs, -⟩ := hL_cent {v} hv; rw [Finset.mem_singleton] at hcs; rw [← hcs]
    exact centroid_ratToRealVec_mem_range (K.nonempty_of_mem_faces hs) fun u hu ↦
      hK_rat (K.down_closed hs (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u))
  have hL_compat : ∀ t ∈ L.faces, ∀ j : ι, (intrinsicInterior ℝ (convexHull ℝ
      (t : Set (Fin n → ℝ))) ∩ PolyhedronOfForms (S j)).Nonempty →
      convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ PolyhedronOfForms (S j) := fun t ht j ⟨x, hxt, hxP⟩ ↦ by
    obtain ⟨s, hs, -, hts⟩ := hL_cent t ht
    exact (subset_convexHull_of_intrinsicInterior_subset (L.nonempty_of_mem_faces ht) hts).trans
      (hK_compat s hs j ⟨x, hts hxt, hxP⟩)
  refine ⟨L, hL_fin, hL_space_cube, hL_rat, fun τ hτ ↦
    Geometry.SimplicialComplex.exists_subset_card_eq_succ_of_space_eq_unitCube
      hL_fin hL_space_cube hτ, hL_compat, fun J ↦ ?_⟩
  dsimp only; let P : Set (Fin n → ℝ) := ⋃ j ∈ J, PolyhedronOfForms (S j)
  refine ⟨fun t ht ↦ ?_, fun x hxP ↦ ?_⟩
  · let tP : Finset (Fin n → ℝ) := t.filter fun v ↦ v ∈ P
    rw [show (t : Set (Fin n → ℝ)) ∩ P = (tP : Set (Fin n → ℝ)) from by ext v; simp [tP]]
    by_cases hne : tP.Nonempty
    · obtain ⟨s, hs, hcs_mem, hts_int⟩ :=
        hL_cent tP (L.down_closed ht (Finset.filter_subset _ _) hne)
      obtain ⟨j, hj, hcs_j⟩ := Set.mem_iUnion₂.mp (Finset.mem_filter.mp hcs_mem).2
      have hcs_int :
          s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) := by
        rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
        have : Nonempty s := (K.nonempty_of_mem_faces hs).coe_sort
        exact (K.indep hs).centroid_mem_intrinsicInterior_convexHull
      exact (subset_convexHull_of_intrinsicInterior_subset hne hts_int).trans
        ((hK_compat s hs j ⟨s.centroid ℝ id, hcs_int, hcs_j⟩).trans
          (Set.subset_biUnion_of_mem (u := fun j ↦ PolyhedronOfForms (S j)) hj))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxP
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
      (hL_space_cube.symm ▸ (PolyhedronOfForms.subset_unitCube (S j) hxj))
    exact ⟨t, ht, intrinsicInterior_subset hxt, (hL_compat t ht j ⟨x, hxt, hxj⟩).trans
      (Set.subset_biUnion_of_mem (u := fun j ↦ PolyhedronOfForms (S j)) hj)⟩

end ArrangementAndBarycentric

/-! ### Part 4: Farey Stellar Unimodularization and Integer-Affine Interpolation -/

section HomogVecAndDet

/-- Unreduced homogeneous integer vector `(L * q_0, ..., L * q_{n-1}, L)` with common denominator
`L = ∏ i, (q i).den`. -/
def homogRaw {n : ℕ} (q : Fin n → ℚ) : Fin (n + 1) → ℤ :=
  Fin.snoc (fun i : Fin n ↦ (q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den))
    (↑(∏ i : Fin n, (q i).den))

/-- Greatest common divisor of the absolute values of `homogRaw q`. -/
def homogGcd {n : ℕ} (q : Fin n → ℚ) : ℕ :=
  Finset.univ.gcd fun k : Fin (n + 1) ↦ (homogRaw q k).natAbs

/-- Primitive homogeneous integer vector `(d * q_0, ..., d * q_{n-1}, d)` of `q : Fin n → ℚ` with
`d = homogVec q (Fin.last n) > 0` and overall GCD `1`. -/
def homogVec {n : ℕ} (q : Fin n → ℚ) : Fin (n + 1) → ℤ :=
  fun k ↦ homogRaw q k / (homogGcd q : ℤ)

private lemma mul_homogVec_eq {n : ℕ} (q : Fin n → ℚ) :
    0 < homogGcd q ∧ ∀ k : Fin (n + 1), (homogGcd q : ℤ) * homogVec q k = homogRaw q k := by
  have hL_pos : 0 < ∏ i : Fin n, (q i).den := Finset.prod_pos fun i _ ↦ (q i).pos
  have hg_dvd : homogGcd q ∣ ∏ i : Fin n, (q i).den := by
    have h := Finset.gcd_dvd (f := fun k ↦ (homogRaw q k).natAbs) (Finset.mem_univ (Fin.last n))
    simpa [homogGcd, homogRaw] using h
  refine ⟨Nat.pos_of_dvd_of_pos hg_dvd hL_pos, fun k ↦ Int.mul_ediv_cancel'
    (Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun k ↦ (homogRaw q k).natAbs) (Finset.mem_univ k)))⟩

/-- Homogeneous denominator `homogVec q (Fin.last n)` is strictly positive. -/
theorem homogVec_last_pos {n : ℕ} (q : Fin n → ℚ) : 0 < homogVec q (Fin.last n) := by
  obtain ⟨_, hmul⟩ := mul_homogVec_eq q
  have hlast := hmul (Fin.last n); simp only [homogRaw, Fin.snoc_last] at hlast
  exact pos_of_mul_pos_right
    (hlast ▸ Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (q i).pos)) (by positivity)

/-- Homogeneous quotient `(homogVec q i.castSucc : ℚ) / homogVec q (Fin.last n) = q i`. -/
theorem homogVec_castSucc_div {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    (homogVec q i.castSucc : ℚ) / (homogVec q (Fin.last n) : ℚ) = q i := by
  obtain ⟨hg_pos, hmul⟩ := mul_homogVec_eq q
  have hg_ne : (homogGcd q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hi : (homogGcd q : ℚ) * (homogVec q i.castSucc : ℚ) =
      ((q i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (hmul i.castSucc)
    simpa [homogRaw, Fin.snoc_castSucc] using h
  have hl : (homogGcd q : ℚ) * (homogVec q (Fin.last n) : ℚ) =
      ((q i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (hmul (Fin.last n))
    simp only [homogRaw, Fin.snoc_last, Int.cast_mul, Int.cast_natCast] at h; rw [h]; push_cast
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ ((q j).den : ℚ)) (Finset.mem_univ i)).symm
  rw [div_eq_iff (Int.cast_ne_zero.mpr (homogVec_last_pos q).ne')]
  exact mul_left_cancel₀ hg_ne (calc
    (homogGcd q : ℚ) * (homogVec q i.castSucc : ℚ) =
        ((q i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := hi
    _ = q i * (((q i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ)) := by
        rw [← mul_assoc, Rat.mul_den_eq_num]
    _ = (homogGcd q : ℚ) * (q i * (homogVec q (Fin.last n) : ℚ)) := by rw [← hl]; ring)

/-- The entries of `homogVec q` are globally coprime (`gcd = 1`). -/
theorem gcd_homogVec_eq_one {n : ℕ} (q : Fin n → ℚ) :
    Finset.univ.gcd (fun k : Fin (n + 1) ↦ (homogVec q k).natAbs) = 1 := by
  obtain ⟨hg_pos, hmul⟩ := mul_homogVec_eq q
  have hmul_abs : ∀ k, homogGcd q * (homogVec q k).natAbs = (homogRaw q k).natAbs :=
    fun k ↦ by rw [← Int.natAbs_natCast (homogGcd q), ← Int.natAbs_mul, hmul k]
  have hgcd : homogGcd q * Finset.univ.gcd (fun k ↦ (homogVec q k).natAbs) = homogGcd q * 1 := by
    rw [← normalize_eq (homogGcd q), ← Finset.gcd_mul_left]; simp_rw [hmul_abs]; simp [homogGcd]
  exact Nat.eq_of_mul_eq_mul_left hg_pos hgcd

/-- **Uniqueness of `homogVec`**: any primitive integer vector with positive last coordinate and
the same rational quotients equals `homogVec q`. -/
theorem eq_homogVec {n : ℕ} {q : Fin n → ℚ} {w : Fin (n + 1) → ℤ}
    (hw_pos : 0 < w (Fin.last n))
    (hw_div : ∀ i : Fin n, (w i.castSucc : ℚ) / (w (Fin.last n) : ℚ) = q i)
    (hw_gcd : Finset.univ.gcd (fun k : Fin (n + 1) ↦ (w k).natAbs) = 1) : w = homogVec q := by
  let d₁ := w (Fin.last n); let d₂ := homogVec q (Fin.last n)
  have hd₁ : 0 < d₁ := hw_pos; have hd₂ : 0 < d₂ := homogVec_last_pos q
  have hrel (k : Fin (n + 1)) : d₂ * w k = d₁ * homogVec q k := by
    cases k using Fin.lastCases with
    | last => ring
    | cast i =>
      exact Int.cast_injective (α := ℚ) (by
        have h1 := hw_div i; have h2 := homogVec_castSucc_div q i
        rw [div_eq_iff (Int.cast_ne_zero.mpr hd₁.ne')] at h1
        rw [div_eq_iff (Int.cast_ne_zero.mpr hd₂.ne')] at h2
        push_cast; linear_combination (d₂ : ℚ) * h1 - (d₁ : ℚ) * h2)
  have hgm (a : ℕ) (f : Fin (n + 1) → ℕ) :
      a * Finset.univ.gcd f = Finset.univ.gcd (fun k ↦ a * f k) := by
    simp [Finset.gcd_mul_left]
  have hnat : d₂.natAbs * 1 = d₁.natAbs * 1 := calc
    d₂.natAbs * 1 = d₂.natAbs * Finset.univ.gcd (fun k ↦ (w k).natAbs) := by rw [hw_gcd]
    _ = Finset.univ.gcd (fun k ↦ d₂.natAbs * (w k).natAbs) := hgm _ _
    _ = Finset.univ.gcd (fun k ↦ d₁.natAbs * (homogVec q k).natAbs) :=
        Finset.gcd_congr rfl fun k _ ↦ by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hrel k]
    _ = d₁.natAbs * Finset.univ.gcd (fun k ↦ (homogVec q k).natAbs) := (hgm _ _).symm
    _ = d₁.natAbs * 1 := by rw [gcd_homogVec_eq_one q]
  have hd_eq : d₂ = d₁ := by
    have ha : d₂.natAbs = d₁.natAbs := by simpa using hnat
    omega
  ext k; have hk := hrel k; rw [hd_eq] at hk; exact mul_left_cancel₀ hd₁.ne' hk

/-- Homogeneous integer determinant `|det (homogVec (v i))|` of a rational `(n + 1)`-simplex,
totalized to `0` if `s.card ≠ n + 1` or if any vertex is non-rational. -/
noncomputable def simplexDet {n : ℕ} (s : Finset (Fin n → ℝ)) : ℕ := by
  classical
  exact if h : s.card = n + 1 ∧ ∀ v ∈ s, v ∈ Set.range (ratToRealVec (n := n)) then
    let e : Fin (n + 1) ≃ s := (s.equivFin.trans (finCongr h.1)).symm
    (Matrix.of fun i j ↦ homogVec (h.2 (e i).val (e i).property).choose j).det.natAbs
  else 0

/-- For an injective rational vertex family `v : Fin (n + 1) → Fin n → ℚ`, `simplexDet` equals
`|(Matrix.of fun i j ↦ homogVec (v i) j).det|`. -/
theorem simplexDet_eq_natAbs_det {n : ℕ} {v : Fin (n + 1) → Fin n → ℚ}
    (hv : Function.Injective v) :
    simplexDet (Finset.univ.image (ratToRealVec ∘ v)) =
      (Matrix.of fun i j ↦ homogVec (v i) j).det.natAbs := by
  classical
  let s := Finset.univ.image (ratToRealVec ∘ v)
  have hinj : Function.Injective (ratToRealVec ∘ v) := (ratToRealVec_injective n).comp hv
  have hcond : s.card = n + 1 ∧ ∀ u ∈ s, u ∈ Set.range (ratToRealVec (n := n)) :=
    ⟨by simp [s, Finset.card_image_of_injective _ hinj], fun u hu ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu; exact ⟨v i, rfl⟩⟩
  change simplexDet s = _; simp only [simplexDet]; split_ifs
  let e : Fin (n + 1) ≃ s := (s.equivFin.trans (finCongr hcond.1)).symm
  let f : Fin (n + 1) ≃ s := Equiv.ofBijective
    (fun i ↦ ⟨ratToRealVec (v i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hu; ⟨i, Subtype.ext hi⟩⟩
  let π : Equiv.Perm (Fin (n + 1)) := e.trans f.symm
  have hq : ∀ i, (hcond.2 (e i).val (e i).property).choose = v (π i) := fun i ↦ by
    apply ratToRealVec_injective n; rw [(hcond.2 (e i).val (e i).property).choose_spec]
    exact congrArg Subtype.val (f.apply_symm_apply (e i)).symm
  have hM : (Matrix.of fun i j ↦ homogVec ((hcond.2 (e i).val (e i).property).choose) j) =
      (Matrix.of fun i j ↦ homogVec (v i) j).submatrix π id := by ext i j; simp [hq i]
  rw [hM, Matrix.det_permute, Int.natAbs_mul]
  rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]

/-- Any rational `(n + 1)`-simplex with affine-independent vertices has `0 < simplexDet s`. -/
theorem simplexDet_pos_of_affineIndependent {n : ℕ} {s : Finset (Fin n → ℝ)}
    (hcard : s.card = n + 1) (hrat : ∀ v ∈ s, v ∈ Set.range (ratToRealVec (n := n)))
    (hind : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) : 0 < simplexDet s := by
  classical
  have hcond : s.card = n + 1 ∧ ∀ v ∈ s, v ∈ Set.range (ratToRealVec (n := n)) := ⟨hcard, hrat⟩
  simp only [simplexDet]; split_ifs
  let e : Fin (n + 1) ≃ s := (s.equivFin.trans (finCongr hcond.1)).symm
  let q : Fin (n + 1) → Fin n → ℚ := fun i ↦ (hcond.2 (e i).val (e i).property).choose
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ homogVec (q i) j
  refine Int.natAbs_pos.mpr fun hdet ↦ ?_
  let MR := (Int.castRingHom ℝ).mapMatrix M
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by rw [Matrix.det_transpose, ← RingHom.map_det (Int.castRingHom ℝ), hdet, map_zero] :
      MR.transpose.det = 0)
  let d : Fin (n + 1) → ℝ := fun i ↦ (homogVec (q i) (Fin.last n) : ℝ)
  have hd_pos (i : Fin (n + 1)) : 0 < d i := Int.cast_pos.mpr (homogVec_last_pos (q i))
  let w : Fin (n + 1) → ℝ := fun i ↦ c i * d i
  have hw_sum : ∑ i : Fin (n + 1), w i = 0 := by
    simpa [Matrix.mulVec, dotProduct, MR, M, w, d, mul_comm] using congrFun hMc (Fin.last n)
  have hw_vec : ∑ i : Fin (n + 1), w i • (e i : Fin n → ℝ) = 0 := by
    ext j; have hj := congrFun hMc j.castSucc
    simp only [Matrix.mulVec, dotProduct, MR, M, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, d]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hj
    have hdiv : (homogVec (q i) j.castSucc : ℝ) =
        (homogVec (q i) (Fin.last n) : ℝ) * (q i j : ℝ) := by
      have hq' := congrArg (Rat.cast (K := ℝ)) (homogVec_castSucc_div (q i) j)
      push_cast at hq'; rw [div_eq_iff (hd_pos i).ne'] at hq'; linear_combination hq'
    rw [← (hcond.2 (e i).val (e i).property).choose_spec, ratToRealVec_apply]
    change c i * (homogVec (q i) (Fin.last n) : ℝ) * (q i j : ℝ) = _
    rw [mul_assoc, ← hdiv, mul_comm]
  have hzero := (affineIndependent_iff.mp (hind.comp_embedding e.toEmbedding))
    Finset.univ w (by simpa using hw_sum) (by simpa using hw_vec)
  apply hc0; ext i
  exact (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right (hd_pos i).ne'

end HomogVecAndDet

end McNaughton
