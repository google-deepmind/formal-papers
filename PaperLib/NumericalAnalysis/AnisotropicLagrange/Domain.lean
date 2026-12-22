module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Rectangular Domains, Partial Derivatives, and Bochner Energy Norms

Planar domain geometry, coordinate partial derivative calculus, piecewise-`C^1` cell extensions,
and Bochner set-integral `L^2`, `H^1`, `L^\infty`, and singularly perturbed `ε`-energy norms on
`ℝ × ℝ` for anisotropic Lagrange finite element methods.

## Main declarations
- `FiniteElement.AnisotropicLagrange.unitSquareOpen`, `unitSquareClosed`, `unitSquareBoundary`,
  `rectSet`, `openRectSet`, `toEuc2`, `ofEuc2`, `measurePreserving_toEuc2`,
  `measurePreserving_ofEuc2`, `preimage_ofEuc2_openRectSet`, `preimage_ofEuc2_unitSquareOpen`
- `FiniteElement.AnisotropicLagrange.partialDerivX`, `partialDerivY`, `iteratedPartialDeriv`,
  `grad2D`, `laplacian2D`, `div2D`, `convectionTerm`, `HasC1ExtensionOn`,
  `contDiff_iteratedPartialDeriv`, `iteratedPartialDeriv_comp_swap`,
  `iteratedPartialDeriv_sepProd`
- `FiniteElement.AnisotropicLagrange.l2InnerOn`, `l2NormSqOn`, `l2NormOn`, `linfNormOn`,
  `gradInnerOn`, `h1SeminormSqOn`, `h1SeminormOn`, `energyNormSqOn`, `energyNormOn`
- `FiniteElement.AnisotropicLagrange.setIntegral_rectSet_eq_iterated`,
  `setIntegral_rectSet_eq_iterated_swap`, `abs_l2InnerOn_le`, `abs_gradInnerOn_le`,
  `l2NormOn_add_le`, `h1SeminormOn_add_le`, `energyNormOn_add_le`

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff

namespace FiniteElement.AnisotropicLagrange

/-! ### 1. Planar Domains, Rectangles, and `EuclideanSpace ℝ (Fin 2)` Bridge -/

section PlanarDomains

/-- Open unit square `(0, 1) × (0, 1)` in `ℝ × ℝ`. -/
def unitSquareOpen : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

theorem unitSquareOpen_def : unitSquareOpen = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := rfl

/-- Closed unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def unitSquareClosed : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem unitSquareClosed_def : unitSquareClosed = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

/-- Boundary `∂(0, 1)² = [0, 1]² \ (0, 1)²` of the planar unit square. -/
def unitSquareBoundary : Set (ℝ × ℝ) := unitSquareClosed \ unitSquareOpen

theorem unitSquareBoundary_def : unitSquareBoundary = unitSquareClosed \ unitSquareOpen := rfl

/-- Axis-aligned closed rectangle `[ax, bx] × [ay, by_]` in `ℝ × ℝ`. -/
def rectSet (ax bx ay by_ : ℝ) : Set (ℝ × ℝ) := Set.Icc ax bx ×ˢ Set.Icc ay by_

/-- Axis-aligned open rectangle `(ax, bx) × (ay, by_)` in `ℝ × ℝ`. -/
def openRectSet (ax bx ay by_ : ℝ) : Set (ℝ × ℝ) := Set.Ioo ax bx ×ˢ Set.Ioo ay by_

@[simp, grind =] theorem mem_unitSquareOpen_iff {p : ℝ × ℝ} :
    p ∈ unitSquareOpen ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  simp only [unitSquareOpen_def, Set.mem_prod, Set.mem_Ioo, and_assoc]

@[simp, grind =] theorem mem_unitSquareClosed_iff {p : ℝ × ℝ} :
    p ∈ unitSquareClosed ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [unitSquareClosed_def, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] theorem mem_unitSquareBoundary_iff {p : ℝ × ℝ} :
    p ∈ unitSquareBoundary ↔ p ∈ unitSquareClosed ∧ p ∉ unitSquareOpen := Iff.rfl

@[simp, grind =] theorem mem_rectSet_iff {ax bx ay by_ : ℝ} {p : ℝ × ℝ} :
    p ∈ rectSet ax bx ay by_ ↔ ax ≤ p.1 ∧ p.1 ≤ bx ∧ ay ≤ p.2 ∧ p.2 ≤ by_ := by
  simp only [rectSet, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] theorem mem_openRectSet_iff {ax bx ay by_ : ℝ} {p : ℝ × ℝ} :
    p ∈ openRectSet ax bx ay by_ ↔ ax < p.1 ∧ p.1 < bx ∧ ay < p.2 ∧ p.2 < by_ := by
  simp only [openRectSet, Set.mem_prod, Set.mem_Ioo, and_assoc]

/-- Characterization of `unitSquareBoundary` as the union of the four sides of `[0, 1]²`. -/
theorem mem_unitSquareBoundary_iff_sides {p : ℝ × ℝ} :
    p ∈ unitSquareBoundary ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  rw [mem_unitSquareBoundary_iff, mem_unitSquareClosed_iff, mem_unitSquareOpen_iff]
  refine and_congr_right fun ⟨hx0, hx1, hy0, hy1⟩ ↦ ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra! hne
    exact hnot ⟨lt_of_le_of_ne hx0 hne.1.symm, lt_of_le_of_ne hx1 hne.2.1,
      lt_of_le_of_ne hy0 hne.2.2.1.symm, lt_of_le_of_ne hy1 hne.2.2.2⟩
  · rintro (h | h | h | h) ⟨h1, h2, h3, h4⟩ <;> linarith

theorem mk_zero_left_mem_unitSquareBoundary {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((0 : ℝ), y) ∈ unitSquareBoundary :=
  mem_unitSquareBoundary_iff_sides.mpr ⟨⟨le_rfl, zero_le_one, hy0, hy1⟩, Or.inl rfl⟩

theorem mk_one_left_mem_unitSquareBoundary {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 : ℝ), y) ∈ unitSquareBoundary :=
  mem_unitSquareBoundary_iff_sides.mpr ⟨⟨zero_le_one, le_rfl, hy0, hy1⟩, Or.inr (Or.inl rfl)⟩

theorem mk_zero_right_mem_unitSquareBoundary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x, (0 : ℝ)) ∈ unitSquareBoundary :=
  mem_unitSquareBoundary_iff_sides.mpr ⟨⟨hx0, hx1, le_rfl, zero_le_one⟩,
    Or.inr (Or.inr (Or.inl rfl))⟩

theorem mk_one_right_mem_unitSquareBoundary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x, (1 : ℝ)) ∈ unitSquareBoundary :=
  mem_unitSquareBoundary_iff_sides.mpr ⟨⟨hx0, hx1, zero_le_one, le_rfl⟩,
    Or.inr (Or.inr (Or.inr rfl))⟩

theorem center_mem_unitSquareOpen : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquareOpen := by
  rw [mem_unitSquareOpen_iff]; norm_num

theorem center_mem_unitSquareClosed : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquareClosed := by
  rw [mem_unitSquareClosed_iff]; norm_num

theorem origin_mem_unitSquareBoundary : ((0 : ℝ), (0 : ℝ)) ∈ unitSquareBoundary :=
  mk_zero_left_mem_unitSquareBoundary le_rfl zero_le_one

theorem unitSquareOpen_subset_unitSquareClosed : unitSquareOpen ⊆ unitSquareClosed :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

@[simp, grind =] theorem rectSet_zero_one : rectSet 0 1 0 1 = unitSquareClosed := rfl

section RectProps
variable (ax bx ay by_ : ℝ)
theorem rectSet_def : rectSet ax bx ay by_ = Set.Icc ax bx ×ˢ Set.Icc ay by_ := rfl

theorem openRectSet_def : openRectSet ax bx ay by_ = Set.Ioo ax bx ×ˢ Set.Ioo ay by_ := rfl

@[simp] theorem preimage_swap_rectSet :
    Prod.swap ⁻¹' rectSet ax bx ay by_ = rectSet ay by_ ax bx := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_rectSet_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩

theorem isOpen_openRectSet : IsOpen (openRectSet ax bx ay by_) := isOpen_Ioo.prod isOpen_Ioo

theorem isCompact_rectSet : IsCompact (rectSet ax bx ay by_) := isCompact_Icc.prod isCompact_Icc

theorem measurableSet_rectSet : MeasurableSet (rectSet ax bx ay by_) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem measurableSet_openRectSet : MeasurableSet (openRectSet ax bx ay by_) :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Almost-everywhere equality between closed and open planar rectangles. -/
theorem rectSet_ae_eq_openRectSet : rectSet ax bx ay by_ =ᵐ[volume] openRectSet ax bx ay by_ := by
  rw [rectSet_def, openRectSet_def, Measure.volume_eq_prod]
  exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
end RectProps

theorem isOpen_unitSquareOpen : IsOpen unitSquareOpen := isOpen_Ioo.prod isOpen_Ioo

theorem isCompact_unitSquareClosed : IsCompact unitSquareClosed := isCompact_Icc.prod isCompact_Icc

theorem measurableSet_unitSquareOpen : MeasurableSet unitSquareOpen :=
  measurableSet_openRectSet 0 1 0 1

theorem measurableSet_unitSquareClosed : MeasurableSet unitSquareClosed :=
  measurableSet_rectSet 0 1 0 1

/-- Closure of `openRectSet ax bx ay by_` equals `rectSet ax bx ay by_` (`ax < bx`, `ay < by_`). -/
theorem closure_openRectSet {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_) :
    closure (openRectSet ax bx ay by_) = rectSet ax bx ay by_ := by
  rw [openRectSet_def, closure_prod_eq, closure_Ioo hax.ne, closure_Ioo hay.ne, rectSet_def]

@[simp] theorem closure_unitSquareOpen : closure unitSquareOpen = unitSquareClosed :=
  closure_openRectSet zero_lt_one zero_lt_one

@[simp] theorem interior_unitSquareClosed : interior unitSquareClosed = unitSquareOpen := by
  rw [unitSquareClosed_def, interior_prod_eq, interior_Icc, unitSquareOpen_def]

@[simp] theorem frontier_unitSquareOpen : frontier unitSquareOpen = unitSquareBoundary := by
  rw [frontier, closure_unitSquareOpen, isOpen_unitSquareOpen.interior_eq, unitSquareBoundary_def]

theorem unitSquareOpen_ae_eq_unitSquareClosed : unitSquareOpen =ᵐ[volume] unitSquareClosed :=
  (rectSet_ae_eq_openRectSet 0 1 0 1).symm

/-- Almost-everywhere disjointness of two rectangles separated horizontally by `bx₁ ≤ ax₂`. -/
theorem aeDisjoint_rectSet_of_right_le_left {ax₁ bx₁ ay₁ by₁ ax₂ bx₂ ay₂ by₂ : ℝ} (h : bx₁ ≤ ax₂) :
    AEDisjoint volume (rectSet ax₁ bx₁ ay₁ by₁) (rectSet ax₂ bx₂ ay₂ by₂) := by
  have hsub : rectSet ax₁ bx₁ ay₁ by₁ ∩ rectSet ax₂ bx₂ ay₂ by₂ ⊆ ({bx₁} : Set ℝ) ×ˢ Set.univ := by
    rintro ⟨x, y⟩ ⟨h₁, h₂⟩; rw [mem_rectSet_iff] at h₁ h₂
    exact ⟨Set.mem_singleton_iff.mpr (by linarith), Set.mem_univ y⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Real-valued area `volume.real (rectSet ax bx ay by_) = (bx - ax) * (by_ - ay)`. -/
theorem volume_real_rectSet {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_) :
    volume.real (rectSet ax bx ay by_) = (bx - ax) * (by_ - ay) := by
  rw [Measure.real, rectSet_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hax),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hay))]

/-- Coordinate embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
def toEuc2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

theorem toEuc2_def (p : ℝ × ℝ) : toEuc2 p = WithLp.toLp 2 ![p.1, p.2] := rfl

/-- Coordinate extraction `EuclideanSpace ℝ (Fin 2) → ℝ × ℝ`. -/
def ofEuc2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

theorem ofEuc2_def (x : EuclideanSpace ℝ (Fin 2)) : ofEuc2 x = (x 0, x 1) := rfl

@[simp, grind =] theorem toEuc2_apply_zero (p : ℝ × ℝ) : toEuc2 p 0 = p.1 := rfl

@[simp, grind =] theorem toEuc2_apply_one (p : ℝ × ℝ) : toEuc2 p 1 = p.2 := rfl

@[simp, grind =] theorem ofEuc2_toEuc2 (p : ℝ × ℝ) : ofEuc2 (toEuc2 p) = p := rfl

@[simp, grind =] theorem toEuc2_ofEuc2 (x : EuclideanSpace ℝ (Fin 2)) : toEuc2 (ofEuc2 x) = x := by
  ext i; fin_cases i <;> rfl

theorem continuous_toEuc2 : Continuous toEuc2 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd])

theorem continuous_ofEuc2 : Continuous ofEuc2 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)

/-- Measure-preserving property of `ofEuc2` between Lebesgue measures. -/
theorem measurePreserving_ofEuc2 : MeasurePreserving ofEuc2 volume volume := by
  have hEq : (ofEuc2 : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp := rfl
  rw [hEq]; exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Measure-preserving property of `toEuc2` between Lebesgue measures. -/
theorem measurePreserving_toEuc2 : MeasurePreserving toEuc2 volume volume :=
  measurePreserving_ofEuc2.symm
    { toEquiv := ⟨ofEuc2, toEuc2, toEuc2_ofEuc2, ofEuc2_toEuc2⟩
      measurable_toFun := continuous_ofEuc2.measurable
      measurable_invFun := continuous_toEuc2.measurable }

/-- Preimage of `openRectSet ax bx ay by_` under `ofEuc2` equals `openBox ![ax, ay] ![bx, by_]`. -/
theorem preimage_ofEuc2_openRectSet (ax bx ay by_ : ℝ) :
    ofEuc2 ⁻¹' openRectSet ax bx ay by_ =
      (FiniteElement.openBox ![ax, ay] ![bx, by_] : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp [ofEuc2_def, Fin.forall_fin_two, and_assoc]

theorem preimage_ofEuc2_unitSquareOpen :
    ofEuc2 ⁻¹' unitSquareOpen =
      (FiniteElement.openBox ![(0 : ℝ), 0] ![(1 : ℝ), 1] : Set (EuclideanSpace ℝ (Fin 2))) :=
  preimage_ofEuc2_openRectSet 0 1 0 1
end PlanarDomains

/-! ### 2. Two-Dimensional Partial Derivatives and `HasC1ExtensionOn` -/

section PartialDerivatives

/-- First-coordinate partial derivative `∂_x u(p) = (d/ds) u(s, p.2)|_{s = p.1}`. -/
def partialDerivX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s ↦ u (s, p.2)) p.1

/-- Second-coordinate partial derivative `∂_y u(p) = (d/dt) u(p.1, t)|_{t = p.2}`. -/
def partialDerivY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ u (p.1, t)) p.2

/-- Mixed iterated coordinate partial derivative `∂_x^i ∂_y^j u(p)`. -/
def iteratedPartialDeriv (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv i (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) p.2) p.1

/-- Planar gradient `∇u(p) = (∂_x u(p), ∂_y u(p))`. -/
def grad2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (partialDerivX u p, partialDerivY u p)

/-- Planar Laplacian `Δu(p) = ∂_x^2 u(p) + ∂_y^2 u(p)`. -/
def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedPartialDeriv 2 0 u p + iteratedPartialDeriv 0 2 u p

/-- Planar divergence `∇ · F(p) = ∂_x F_1(p) + ∂_y F_2(p)` of a vector field `F : ℝ × ℝ → ℝ × ℝ`. -/
def div2D (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  partialDerivX (fun q ↦ (F q).1) p + partialDerivY (fun q ↦ (F q).2) p

/-- First-order planar advection term `(b · ∇u)(p) = b_1(p) ∂_x u(p) + b_2(p) ∂_y u(p)`. -/
def convectionTerm (b : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (b p).1 * partialDerivX u p + (b p).2 * partialDerivY u p

section DifferentialAlgebra
variable (i j : ℕ) (b F : ℝ × ℝ → ℝ × ℝ) (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
theorem partialDerivX_def : partialDerivX u p = deriv (fun s ↦ u (s, p.2)) p.1 := rfl

theorem partialDerivY_def : partialDerivY u p = deriv (fun t ↦ u (p.1, t)) p.2 := rfl

theorem iteratedPartialDeriv_def : iteratedPartialDeriv i j u p =
    iteratedDeriv i (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) p.2) p.1 := rfl

theorem grad2D_def : grad2D u p = (partialDerivX u p, partialDerivY u p) := rfl

theorem laplacian2D_def :
    laplacian2D u p = iteratedPartialDeriv 2 0 u p + iteratedPartialDeriv 0 2 u p := rfl

theorem div2D_def :
    div2D F p = partialDerivX (fun q ↦ (F q).1) p + partialDerivY (fun q ↦ (F q).2) p := rfl

theorem convectionTerm_def :
    convectionTerm b u p = (b p).1 * partialDerivX u p + (b p).2 * partialDerivY u p := rfl

@[simp, grind =] theorem iteratedPartialDeriv_zero_zero : iteratedPartialDeriv 0 0 u p = u p := rfl

@[simp, grind =] theorem iteratedPartialDeriv_one_zero :
    iteratedPartialDeriv 1 0 u p = partialDerivX u p := by
  simp [iteratedPartialDeriv_def, partialDerivX_def]

@[simp, grind =] theorem iteratedPartialDeriv_zero_one :
    iteratedPartialDeriv 0 1 u p = partialDerivY u p := by
  simp [iteratedPartialDeriv_def, partialDerivY_def]

theorem iteratedPartialDeriv_succ_left :
    iteratedPartialDeriv (i + 1) j u p = partialDerivX (iteratedPartialDeriv i j u) p := by
  rw [iteratedPartialDeriv_def, iteratedDeriv_succ, partialDerivX_def]; rfl

theorem iteratedPartialDeriv_zero_succ :
    iteratedPartialDeriv 0 (j + 1) u p = partialDerivY (iteratedPartialDeriv 0 j u) p := by
  rw [iteratedPartialDeriv_def, iteratedDeriv_zero, iteratedDeriv_succ, partialDerivY_def]; rfl

@[simp] theorem partialDerivX_zero : partialDerivX 0 p = 0 := by simp [partialDerivX_def]

@[simp] theorem partialDerivY_zero : partialDerivY 0 p = 0 := by simp [partialDerivY_def]

@[simp] theorem partialDerivX_neg : partialDerivX (-u) p = -partialDerivX u p := deriv.neg

@[simp] theorem partialDerivY_neg : partialDerivY (-u) p = -partialDerivY u p := deriv.neg

@[simp] theorem partialDerivX_const_mul :
    partialDerivX (fun q ↦ c * u q) p = c * partialDerivX u p := deriv_const_mul_field c

@[simp] theorem partialDerivY_const_mul :
    partialDerivY (fun q ↦ c * u q) p = c * partialDerivY u p := deriv_const_mul_field c

@[simp] theorem partialDerivX_comp_swap :
    partialDerivX (u ∘ Prod.swap) p = partialDerivY u p.swap := rfl

@[simp] theorem partialDerivY_comp_swap :
    partialDerivY (u ∘ Prod.swap) p = partialDerivX u p.swap := rfl

@[simp] theorem grad2D_zero : grad2D 0 p = 0 := by simp [grad2D_def]

@[simp] theorem grad2D_neg : grad2D (-u) p = -grad2D u p := by simp [grad2D_def]

@[simp] theorem grad2D_const_mul : grad2D (fun q ↦ c * u q) p = c • grad2D u p := by
  simp [grad2D_def]

@[simp] theorem grad2D_comp_swap : grad2D (u ∘ Prod.swap) p = (grad2D u p.swap).swap := rfl

theorem laplacian2D_eq_partialDeriv :
    laplacian2D u p = partialDerivX (partialDerivX u) p + partialDerivY (partialDerivY u) p := by
  rw [laplacian2D_def, iteratedPartialDeriv_succ_left 1 0, iteratedPartialDeriv_zero_succ 1,
    funext (iteratedPartialDeriv_one_zero u), funext (iteratedPartialDeriv_zero_one u)]

@[simp] theorem laplacian2D_zero : laplacian2D 0 p = 0 := by
  have hx : partialDerivX 0 = 0 := funext partialDerivX_zero
  have hy : partialDerivY 0 = 0 := funext partialDerivY_zero
  simp [laplacian2D_eq_partialDeriv, hx, hy]

@[simp] theorem laplacian2D_neg : laplacian2D (-u) p = -laplacian2D u p := by
  have hx : partialDerivX (-u) = -partialDerivX u := funext (partialDerivX_neg u)
  have hy : partialDerivY (-u) = -partialDerivY u := funext (partialDerivY_neg u)
  rw [laplacian2D_eq_partialDeriv, laplacian2D_eq_partialDeriv, hx, hy, partialDerivX_neg,
    partialDerivY_neg, neg_add]

@[simp] theorem laplacian2D_const_mul :
    laplacian2D (fun q ↦ c * u q) p = c * laplacian2D u p := by
  rw [laplacian2D_eq_partialDeriv, laplacian2D_eq_partialDeriv,
    funext (partialDerivX_const_mul c u), funext (partialDerivY_const_mul c u),
    partialDerivX_const_mul, partialDerivY_const_mul, mul_add]

@[simp] theorem laplacian2D_comp_swap : laplacian2D (u ∘ Prod.swap) p = laplacian2D u p.swap := by
  rw [laplacian2D_eq_partialDeriv, laplacian2D_eq_partialDeriv]; exact add_comm _ _

@[simp] theorem div2D_zero : div2D 0 p = 0 := by
  change partialDerivX 0 p + partialDerivY 0 p = 0; simp

@[simp] theorem div2D_neg : div2D (-F) p = -div2D F p := by
  change partialDerivX (-(fun q ↦ (F q).1)) p + partialDerivY (-(fun q ↦ (F q).2)) p = -div2D F p
  rw [partialDerivX_neg, partialDerivY_neg, div2D_def, neg_add]

@[simp] theorem div2D_const_mul : div2D (fun q ↦ c • F q) p = c * div2D F p := by
  simp [div2D_def, mul_add]

@[simp] theorem div2D_comp_swap : div2D (fun q ↦ (F q.swap).swap) p = div2D F p.swap := by
  change partialDerivX ((fun q ↦ (F q).2) ∘ Prod.swap) p +
    partialDerivY ((fun q ↦ (F q).1) ∘ Prod.swap) p = div2D F p.swap
  rw [partialDerivX_comp_swap, partialDerivY_comp_swap, div2D_def, add_comm]

@[simp] theorem convectionTerm_zero_left : convectionTerm 0 u p = 0 := by simp [convectionTerm_def]

@[simp] theorem convectionTerm_zero_right : convectionTerm b 0 p = 0 := by simp [convectionTerm_def]

@[simp] theorem convectionTerm_neg_left : convectionTerm (-b) u p = -convectionTerm b u p := by
  simp only [convectionTerm_def, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] theorem convectionTerm_neg_right : convectionTerm b (-u) p = -convectionTerm b u p := by
  rw [convectionTerm_def, partialDerivX_neg, partialDerivY_neg, convectionTerm_def]; ring

@[simp] theorem convectionTerm_const_mul :
    convectionTerm b (fun q ↦ c * u q) p = c * convectionTerm b u p := by
  rw [convectionTerm_def, convectionTerm_def, partialDerivX_const_mul, partialDerivY_const_mul]
  ring

@[simp] theorem convectionTerm_comp_swap :
    convectionTerm (fun q ↦ (b q.swap).swap) (u ∘ Prod.swap) p = convectionTerm b u p.swap := by
  simp only [convectionTerm_def, Prod.fst_swap, Prod.snd_swap, partialDerivX_comp_swap,
    partialDerivY_comp_swap]; ring
end DifferentialAlgebra

section SliceLeibniz
variable {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
theorem partialDerivX_add (hu : DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1) :
    partialDerivX (u + v) p = partialDerivX u p + partialDerivX v p := deriv_add hu hv

theorem partialDerivY_add (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialDerivY (u + v) p = partialDerivY u p + partialDerivY v p := deriv_add hu hv

theorem partialDerivX_sub (hu : DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1) :
    partialDerivX (u - v) p = partialDerivX u p - partialDerivX v p := deriv_sub hu hv

theorem partialDerivY_sub (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialDerivY (u - v) p = partialDerivY u p - partialDerivY v p := deriv_sub hu hv

theorem partialDerivX_mul (hu : DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1) :
    partialDerivX (u * v) p = partialDerivX u p * v p + u p * partialDerivX v p := deriv_mul hu hv

theorem partialDerivY_mul (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialDerivY (u * v) p = partialDerivY u p * v p + u p * partialDerivY v p := deriv_mul hu hv
end SliceLeibniz

private lemma partialDerivX_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    partialDerivX u p = fderiv ℝ u p (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma partialDerivY_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    partialDerivY u p = fderiv ℝ u p (0, 1) := by
  have h2 : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : ℝ), 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.2 h2).deriv

private lemma contDiff_fderiv_dir {m : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u) (w : ℝ × ℝ) :
    ContDiff ℝ (m : WithTop ℕ∞) (fun p ↦ fderiv ℝ u p w) :=
  hu.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast) |>.clm_apply contDiff_const

/-- Smoothness propagation `u ∈ C^{m+1} ⟹ ∂_x u ∈ C^m`. -/
theorem contDiff_partialDerivX {m : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialDerivX u) := by
  rw [show partialDerivX u = fun p ↦ fderiv ℝ u p (1, 0) from
    funext fun p ↦ partialDerivX_eq_fderiv (hu.differentiable (by norm_cast) p)]
  exact contDiff_fderiv_dir hu (1, 0)

/-- Smoothness propagation `u ∈ C^{m+1} ⟹ ∂_y u ∈ C^m`. -/
theorem contDiff_partialDerivY {m : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialDerivY u) := by
  rw [show partialDerivY u = fun p ↦ fderiv ℝ u p (0, 1) from
    funext fun p ↦ partialDerivY_eq_fderiv (hu.differentiable (by norm_cast) p)]
  exact contDiff_fderiv_dir hu (0, 1)

private lemma contDiff_iteratedPartialDeriv_zero_left {m j : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + j : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedPartialDeriv 0 j u) := by
  induction j generalizing m with
  | zero => change ContDiff ℝ (m : WithTop ℕ∞) u; simpa only [Nat.add_zero] using hu
  | succ j ih =>
    rw [funext (iteratedPartialDeriv_zero_succ j u)]
    exact contDiff_partialDerivY (ih ((by congr 1; omega :
      ((m + (j + 1) : ℕ) : WithTop ℕ∞) = (((m + 1) + j : ℕ) : WithTop ℕ∞)) ▸ hu))

private lemma contDiff_iteratedPartialDeriv_zero_right {m i : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + i : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedPartialDeriv i 0 u) := by
  induction i generalizing m with
  | zero => change ContDiff ℝ (m : WithTop ℕ∞) u; simpa only [Nat.add_zero] using hu
  | succ i ih =>
    rw [funext (iteratedPartialDeriv_succ_left i 0 u)]
    exact contDiff_partialDerivX (ih ((by congr 1; omega :
      ((m + (i + 1) : ℕ) : WithTop ℕ∞) = (((m + 1) + i : ℕ) : WithTop ℕ∞)) ▸ hu))

/-- Smoothness propagation `u ∈ C^{m + (i + j)} ⟹ ∂_x^i ∂_y^j u ∈ C^m`. -/
theorem contDiff_iteratedPartialDeriv {m i j : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + (i + j) : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedPartialDeriv i j u) := by
  have hcast : ((m + (i + j) : ℕ) : WithTop ℕ∞) = (((m + i) + j : ℕ) : WithTop ℕ∞) := by
    congr 1; omega
  exact contDiff_iteratedPartialDeriv_zero_right
    (contDiff_iteratedPartialDeriv_zero_left (hcast ▸ hu))

private lemma fderiv_dir_apply {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v)
    (w d : ℝ × ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ v q w) p d = fderiv ℝ (fderiv ℝ v) p d w := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := ((1 : ℕ) : WithTop ℕ∞)) (by norm_cast)).differentiable (by norm_cast) p
  exact (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hfd.hasFDerivAt).fderiv ▸ rfl)

private lemma partialDerivX_partialDerivY_comm {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v) (p : ℝ × ℝ) :
    partialDerivX (partialDerivY v) p = partialDerivY (partialDerivX v) p := by
  have hv1 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) v := hv
  have hd : Differentiable ℝ v := hv.differentiable (by norm_cast)
  rw [partialDerivX_eq_fderiv ((contDiff_partialDerivY hv1).differentiable (by norm_cast) p),
    partialDerivY_eq_fderiv ((contDiff_partialDerivX hv1).differentiable (by norm_cast) p),
    show partialDerivY v = fun q ↦ fderiv ℝ v q (0, 1) from
      funext fun q ↦ partialDerivY_eq_fderiv (hd q),
    show partialDerivX v = fun q ↦ fderiv ℝ v q (1, 0) from
      funext fun q ↦ partialDerivX_eq_fderiv (hd q),
    fderiv_dir_apply hv (0, 1) (1, 0) p, fderiv_dir_apply hv (1, 0) (0, 1) p]
  exact (hv.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq (1, 0) (0, 1)

private lemma partialDerivX_iteratedPartialDeriv_zero {j : ℕ} {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((1 + j : ℕ) : WithTop ℕ∞) v) :
    partialDerivX (iteratedPartialDeriv 0 j v) = iteratedPartialDeriv 0 j (partialDerivX v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hw2 := contDiff_iteratedPartialDeriv_zero_left ((by congr 1; omega :
      ((1 + (j + 1) : ℕ) : WithTop ℕ∞) = ((2 + j : ℕ) : WithTop ℕ∞)) ▸ hv)
    ext p; rw [funext (iteratedPartialDeriv_zero_succ j v), partialDerivX_partialDerivY_comm hw2 p,
      ih (hv.of_le (by norm_cast; omega)), funext (iteratedPartialDeriv_zero_succ j _)]

private lemma iteratedPartialDeriv_comm_order {i j : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) u) :
    iteratedPartialDeriv i j u = iteratedPartialDeriv 0 j (iteratedPartialDeriv i 0 u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hw := contDiff_iteratedPartialDeriv_zero_right ((by congr 1; omega :
      (((i + 1) + j : ℕ) : WithTop ℕ∞) = (((1 + j) + i : ℕ) : WithTop ℕ∞)) ▸ hu)
    rw [funext (iteratedPartialDeriv_succ_left i j u), ih (hu.of_le (by norm_cast; omega)),
      partialDerivX_iteratedPartialDeriv_zero hw, funext (iteratedPartialDeriv_succ_left i 0 u)]

/-- Schwarz symmetry under coordinate swap: `∂_x^i ∂_y^j (u ∘ swap)(p) = ∂_x^j ∂_y^i u(p.swap)`. -/
theorem iteratedPartialDeriv_comp_swap {i j : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    iteratedPartialDeriv i j (u ∘ Prod.swap) p = iteratedPartialDeriv j i u p.swap := by
  have hswap : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) (u ∘ Prod.swap) :=
    hu.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  rw [iteratedPartialDeriv_comm_order hswap]; rfl

private lemma iteratedDeriv_const_mul_field (k : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    iteratedDeriv k (fun t ↦ c * g t) = fun t ↦ c * iteratedDeriv k g t := by
  induction k with
  | zero => rfl
  | succ k ih => ext t; rw [iteratedDeriv_succ, ih, deriv_const_mul_field, iteratedDeriv_succ]

/-- Separable product identity `∂_x^i ∂_y^j (f(x) g(y)) = f^{(i)}(x) g^{(j)}(y)`. -/
theorem iteratedPartialDeriv_sepProd (i j : ℕ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialDeriv i j (fun q ↦ f q.1 * g q.2) p =
      iteratedDeriv i f p.1 * iteratedDeriv j g p.2 := by
  rw [iteratedPartialDeriv_def]
  have hinner : (fun s ↦ iteratedDeriv j (fun t ↦ f s * g t) p.2) =
      fun s ↦ iteratedDeriv j g p.2 * f s := by
    ext s; rw [congrFun (iteratedDeriv_const_mul_field j (f s) g) p.2, mul_comm]
  rw [hinner, congrFun (iteratedDeriv_const_mul_field i (iteratedDeriv j g p.2) f) p.1, mul_comm]

/-- Existence of a global `C^1(ℝ × ℝ)` extension agreeing with `u` on `s`. -/
def HasC1ExtensionOn (s : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧ Set.EqOn u g s

theorem hasC1ExtensionOn_iff {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    HasC1ExtensionOn s u ↔ ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧ Set.EqOn u g s := Iff.rfl
section C1ExtensionClosure
variable {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
theorem HasC1ExtensionOn.of_contDiff (hu : ContDiff ℝ 1 u) : HasC1ExtensionOn s u :=
  ⟨u, hu, Set.eqOn_refl u s⟩

theorem HasC1ExtensionOn.add (hu : HasC1ExtensionOn s u) (hv : HasC1ExtensionOn s v) :
    HasC1ExtensionOn s (u + v) := by
  rcases hu with ⟨g₁, hg₁, h₁⟩; rcases hv with ⟨g₂, hg₂, h₂⟩
  exact ⟨g₁ + g₂, hg₁.add hg₂, fun _ hp ↦ congrArg₂ (· + ·) (h₁ hp) (h₂ hp)⟩

theorem HasC1ExtensionOn.sub (hu : HasC1ExtensionOn s u) (hv : HasC1ExtensionOn s v) :
    HasC1ExtensionOn s (u - v) := by
  rcases hu with ⟨g₁, hg₁, h₁⟩; rcases hv with ⟨g₂, hg₂, h₂⟩
  exact ⟨g₁ - g₂, hg₁.sub hg₂, fun _ hp ↦ congrArg₂ (· - ·) (h₁ hp) (h₂ hp)⟩

theorem HasC1ExtensionOn.neg (hu : HasC1ExtensionOn s u) : HasC1ExtensionOn s (-u) := by
  rcases hu with ⟨g, hg, h⟩; exact ⟨-g, hg.neg, fun _ hp ↦ congrArg Neg.neg (h hp)⟩

theorem HasC1ExtensionOn.const_mul (c : ℝ) (hu : HasC1ExtensionOn s u) :
    HasC1ExtensionOn s (fun p ↦ c * u p) := by
  rcases hu with ⟨g, hg, h⟩
  exact ⟨fun p ↦ c * g p, contDiff_const.mul hg, fun _ hp ↦ congrArg (c * ·) (h hp)⟩

theorem HasC1ExtensionOn.mul (hu : HasC1ExtensionOn s u) (hv : HasC1ExtensionOn s v) :
    HasC1ExtensionOn s (u * v) := by
  rcases hu with ⟨g₁, hg₁, h₁⟩; rcases hv with ⟨g₂, hg₂, h₂⟩
  exact ⟨g₁ * g₂, hg₁.mul hg₂, fun _ hp ↦ congrArg₂ (· * ·) (h₁ hp) (h₂ hp)⟩

theorem HasC1ExtensionOn.comp_swap (hu : HasC1ExtensionOn s u) :
    HasC1ExtensionOn (Prod.swap ⁻¹' s) (u ∘ Prod.swap) := by
  rcases hu with ⟨g, hg, h⟩
  exact ⟨g ∘ Prod.swap, hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff, fun _ hp ↦ h hp⟩
end C1ExtensionClosure
/-- Interior agreement of `partialDerivX u` and `partialDerivX g` on `openRectSet ax bx ay by_`. -/
theorem partialDerivX_eq_of_hasC1ExtensionOn {ax bx ay by_ : ℝ} {u g : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn u g (rectSet ax bx ay by_)) {p : ℝ × ℝ} (hp : p ∈ openRectSet ax bx ay by_) :
    partialDerivX u p = partialDerivX g p := by
  rw [mem_openRectSet_iff] at hp; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2.1] with s hs
  exact hEq (mem_rectSet_iff.mpr ⟨hs.1.le, hs.2.le, hp.2.2.1.le, hp.2.2.2.le⟩)

/-- Interior agreement of `partialDerivY u` and `partialDerivY g` on `openRectSet ax bx ay by_`. -/
theorem partialDerivY_eq_of_hasC1ExtensionOn {ax bx ay by_ : ℝ} {u g : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn u g (rectSet ax bx ay by_)) {p : ℝ × ℝ} (hp : p ∈ openRectSet ax bx ay by_) :
    partialDerivY u p = partialDerivY g p := by
  rw [mem_openRectSet_iff] at hp; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hp.2.2.1 hp.2.2.2] with t ht
  exact hEq (mem_rectSet_iff.mpr ⟨hp.1.le, hp.2.1.le, ht.1.le, ht.2.le⟩)
end PartialDerivatives

/-! ### 3. Bochner Set-Integral Norms and Fubini / Minkowski Calculus -/

section BochnerNorms

/-- Planar `L^2(D)` inner product `∫ p in D, u p * v p`. -/
def l2InnerOn (D : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) : ℝ := ∫ p in D, u p * v p

/-- Squared planar `L^2(D)` norm `∫ p in D, (u p)^2`. -/
def l2NormSqOn (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ := ∫ p in D, u p ^ 2

/-- Planar `L^2(D)` norm `√(l2NormSqOn D u)`. -/
def l2NormOn (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ := Real.sqrt (l2NormSqOn D u)

/-- Pointwise supremum norm `sup_{p ∈ D} |u(p)|` on `D`. -/
def linfNormOn (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ := sSup ((fun p ↦ |u p|) '' D)

/-- Planar `H^1(D)` gradient inner product `(∂_x u, ∂_x v)_{L^2(D)} + (∂_y u, ∂_y v)_{L^2(D)}`. -/
def gradInnerOn (D : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) : ℝ :=
  l2InnerOn D (partialDerivX u) (partialDerivX v) + l2InnerOn D (partialDerivY u) (partialDerivY v)

/-- Squared planar `H^1(D)` seminorm `‖∂_x u‖_{L^2(D)}^2 + ‖∂_y u‖_{L^2(D)}^2`. -/
def h1SeminormSqOn (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  l2NormSqOn D (partialDerivX u) + l2NormSqOn D (partialDerivY u)

/-- Planar `H^1(D)` seminorm `√(h1SeminormSqOn D u)`. -/
def h1SeminormOn (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ := Real.sqrt (h1SeminormSqOn D u)

/-- Squared singularly perturbed `ε`-energy norm `ε |u|_{H^1(D)}^2 + ‖u‖_{L^2(D)}^2`. -/
def energyNormSqOn (ε : ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  ε * h1SeminormSqOn D u + l2NormSqOn D u

/-- Singularly perturbed `ε`-energy norm `√(ε |u|_{H^1(D)}^2 + ‖u‖_{L^2(D)}^2)`. -/
def energyNormOn (ε : ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (energyNormSqOn ε D u)

/-- Unit-square `L^2((0, 1)²)` inner product. -/
def l2Inner (u v : ℝ × ℝ → ℝ) : ℝ := l2InnerOn unitSquareOpen u v

/-- Unit-square squared `L^2((0, 1)²)` norm. -/
def l2NormSq (u : ℝ × ℝ → ℝ) : ℝ := l2NormSqOn unitSquareOpen u

/-- Unit-square `L^2((0, 1)²)` norm. -/
def l2Norm (u : ℝ × ℝ → ℝ) : ℝ := l2NormOn unitSquareOpen u

/-- Uniform supremum norm `sup_{p ∈ [0, 1]²} |u(p)|` on `unitSquareClosed`. -/
def linfNorm (u : ℝ × ℝ → ℝ) : ℝ := linfNormOn unitSquareClosed u

/-- Unit-square `H^1((0, 1)²)` gradient inner product. -/
def gradInner (u v : ℝ × ℝ → ℝ) : ℝ := gradInnerOn unitSquareOpen u v

/-- Unit-square squared `H^1((0, 1)²)` seminorm. -/
def h1SeminormSq (u : ℝ × ℝ → ℝ) : ℝ := h1SeminormSqOn unitSquareOpen u

/-- Unit-square `H^1((0, 1)²)` seminorm. -/
def h1Seminorm (u : ℝ × ℝ → ℝ) : ℝ := h1SeminormOn unitSquareOpen u

/-- Unit-square squared `ε`-energy norm on `(0, 1)²`. -/
def energyNormSq (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ := energyNormSqOn ε unitSquareOpen u

/-- Unit-square `ε`-energy norm on `(0, 1)²`. -/
def energyNorm (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ := energyNormOn ε unitSquareOpen u

section NormAlgebra
variable (ε : ℝ) (D : Set (ℝ × ℝ)) (c : ℝ) (u v : ℝ × ℝ → ℝ)
theorem l2InnerOn_def : l2InnerOn D u v = ∫ p in D, u p * v p := rfl

theorem l2NormSqOn_def : l2NormSqOn D u = ∫ p in D, u p ^ 2 := rfl

theorem l2NormOn_def : l2NormOn D u = Real.sqrt (l2NormSqOn D u) := rfl

theorem linfNormOn_def : linfNormOn D u = sSup ((fun p ↦ |u p|) '' D) := rfl

theorem gradInnerOn_def : gradInnerOn D u v = l2InnerOn D (partialDerivX u) (partialDerivX v) +
    l2InnerOn D (partialDerivY u) (partialDerivY v) := rfl

theorem h1SeminormSqOn_def :
    h1SeminormSqOn D u = l2NormSqOn D (partialDerivX u) + l2NormSqOn D (partialDerivY u) := rfl

theorem h1SeminormOn_def : h1SeminormOn D u = Real.sqrt (h1SeminormSqOn D u) := rfl

theorem energyNormSqOn_def : energyNormSqOn ε D u = ε * h1SeminormSqOn D u + l2NormSqOn D u := rfl

theorem energyNormOn_def : energyNormOn ε D u = Real.sqrt (energyNormSqOn ε D u) := rfl

theorem l2Inner_def : l2Inner u v = l2InnerOn unitSquareOpen u v := rfl

theorem l2NormSq_def : l2NormSq u = l2NormSqOn unitSquareOpen u := rfl

theorem l2Norm_def : l2Norm u = l2NormOn unitSquareOpen u := rfl

theorem linfNorm_def : linfNorm u = linfNormOn unitSquareClosed u := rfl

theorem gradInner_def : gradInner u v = gradInnerOn unitSquareOpen u v := rfl

theorem h1SeminormSq_def : h1SeminormSq u = h1SeminormSqOn unitSquareOpen u := rfl

theorem h1Seminorm_def : h1Seminorm u = h1SeminormOn unitSquareOpen u := rfl

theorem energyNormSq_def : energyNormSq ε u = energyNormSqOn ε unitSquareOpen u := rfl

theorem energyNorm_def : energyNorm ε u = energyNormOn ε unitSquareOpen u := rfl

theorem l2NormSqOn_nonneg : 0 ≤ l2NormSqOn D u := integral_nonneg fun p ↦ sq_nonneg (u p)

theorem l2NormOn_nonneg : 0 ≤ l2NormOn D u := Real.sqrt_nonneg _

@[simp] theorem sq_l2NormOn : l2NormOn D u ^ 2 = l2NormSqOn D u :=
  Real.sq_sqrt (l2NormSqOn_nonneg D u)

theorem h1SeminormSqOn_nonneg : 0 ≤ h1SeminormSqOn D u :=
  add_nonneg (l2NormSqOn_nonneg _ _) (l2NormSqOn_nonneg _ _)

theorem h1SeminormOn_nonneg : 0 ≤ h1SeminormOn D u := Real.sqrt_nonneg _

@[simp] theorem sq_h1SeminormOn : h1SeminormOn D u ^ 2 = h1SeminormSqOn D u :=
  Real.sq_sqrt (h1SeminormSqOn_nonneg D u)

theorem energyNormOn_nonneg : 0 ≤ energyNormOn ε D u := Real.sqrt_nonneg _

theorem l2InnerOn_comm : l2InnerOn D u v = l2InnerOn D v u := by simp only [l2InnerOn_def, mul_comm]

theorem l2InnerOn_self : l2InnerOn D u u = l2NormSqOn D u := by
  simp only [l2InnerOn_def, l2NormSqOn_def, sq]

@[simp] theorem l2InnerOn_zero_left : l2InnerOn D 0 v = 0 := by simp [l2InnerOn_def]

@[simp] theorem l2InnerOn_zero_right : l2InnerOn D u 0 = 0 := by simp [l2InnerOn_def]

@[simp] theorem l2NormSqOn_zero : l2NormSqOn D 0 = 0 := by simp [l2NormSqOn_def]

@[simp] theorem l2NormOn_zero : l2NormOn D 0 = 0 := by simp [l2NormOn_def]

@[simp] theorem gradInnerOn_zero_left : gradInnerOn D 0 v = 0 := by
  have hx : partialDerivX 0 = 0 := funext partialDerivX_zero
  have hy : partialDerivY 0 = 0 := funext partialDerivY_zero
  simp [gradInnerOn_def, hx, hy]

@[simp] theorem gradInnerOn_zero_right : gradInnerOn D u 0 = 0 := by
  have hx : partialDerivX 0 = 0 := funext partialDerivX_zero
  have hy : partialDerivY 0 = 0 := funext partialDerivY_zero
  simp [gradInnerOn_def, hx, hy]

@[simp] theorem h1SeminormSqOn_zero : h1SeminormSqOn D 0 = 0 := by
  have hx : partialDerivX 0 = 0 := funext partialDerivX_zero
  have hy : partialDerivY 0 = 0 := funext partialDerivY_zero
  simp [h1SeminormSqOn_def, hx, hy]

@[simp] theorem h1SeminormOn_zero : h1SeminormOn D 0 = 0 := by simp [h1SeminormOn_def]

@[simp] theorem energyNormSqOn_zero : energyNormSqOn ε D 0 = 0 := by simp [energyNormSqOn_def]

@[simp] theorem energyNormOn_zero : energyNormOn ε D 0 = 0 := by simp [energyNormOn_def]

@[simp] theorem linfNormOn_zero : linfNormOn D 0 = 0 := by
  by_cases hne : D.Nonempty
  · simp [linfNormOn_def, Set.Nonempty.image_const hne]
  · simp [linfNormOn_def, Set.not_nonempty_iff_eq_empty.mp hne]

@[simp] theorem l2NormSqOn_neg : l2NormSqOn D (-u) = l2NormSqOn D u := by simp [l2NormSqOn_def]

@[simp] theorem l2NormOn_neg : l2NormOn D (-u) = l2NormOn D u := by simp [l2NormOn_def]

@[simp] theorem h1SeminormSqOn_neg : h1SeminormSqOn D (-u) = h1SeminormSqOn D u := by
  have hx : partialDerivX (-u) = -partialDerivX u := funext (partialDerivX_neg u)
  have hy : partialDerivY (-u) = -partialDerivY u := funext (partialDerivY_neg u)
  simp [h1SeminormSqOn_def, hx, hy]

@[simp] theorem h1SeminormOn_neg : h1SeminormOn D (-u) = h1SeminormOn D u := by
  simp [h1SeminormOn_def]

@[simp] theorem energyNormSqOn_neg : energyNormSqOn ε D (-u) = energyNormSqOn ε D u := by
  simp [energyNormSqOn_def]

@[simp] theorem energyNormOn_neg : energyNormOn ε D (-u) = energyNormOn ε D u := by
  simp [energyNormOn_def]

@[simp] theorem linfNormOn_neg : linfNormOn D (-u) = linfNormOn D u := by simp [linfNormOn_def]

theorem l2NormSqOn_sub_comm : l2NormSqOn D (u - v) = l2NormSqOn D (v - u) := by
  rw [← l2NormSqOn_neg, neg_sub]

theorem l2NormOn_sub_comm : l2NormOn D (u - v) = l2NormOn D (v - u) := by
  rw [← l2NormOn_neg, neg_sub]

theorem h1SeminormSqOn_sub_comm : h1SeminormSqOn D (u - v) = h1SeminormSqOn D (v - u) := by
  rw [← h1SeminormSqOn_neg, neg_sub]

theorem h1SeminormOn_sub_comm : h1SeminormOn D (u - v) = h1SeminormOn D (v - u) := by
  rw [← h1SeminormOn_neg, neg_sub]

theorem energyNormSqOn_sub_comm : energyNormSqOn ε D (u - v) = energyNormSqOn ε D (v - u) := by
  rw [← energyNormSqOn_neg, neg_sub]

theorem energyNormOn_sub_comm : energyNormOn ε D (u - v) = energyNormOn ε D (v - u) := by
  rw [← energyNormOn_neg, neg_sub]

@[simp] theorem l2InnerOn_const_mul_left :
    l2InnerOn D (fun p ↦ c * u p) v = c * l2InnerOn D u v := by
  simp only [l2InnerOn_def, mul_assoc, integral_const_mul]

@[simp] theorem l2InnerOn_const_mul_right :
    l2InnerOn D u (fun p ↦ c * v p) = c * l2InnerOn D u v := by
  rw [l2InnerOn_comm, l2InnerOn_const_mul_left, l2InnerOn_comm]

@[simp] theorem l2NormSqOn_const_mul : l2NormSqOn D (fun p ↦ c * u p) = c ^ 2 * l2NormSqOn D u := by
  simp only [l2NormSqOn_def, mul_pow, integral_const_mul]

@[simp] theorem l2NormOn_const_mul : l2NormOn D (fun p ↦ c * u p) = |c| * l2NormOn D u := by
  rw [l2NormOn_def, l2NormSqOn_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    l2NormOn_def]

@[simp] theorem h1SeminormSqOn_const_mul :
    h1SeminormSqOn D (fun p ↦ c * u p) = c ^ 2 * h1SeminormSqOn D u := by
  rw [h1SeminormSqOn_def, funext (partialDerivX_const_mul c u),
    funext (partialDerivY_const_mul c u), l2NormSqOn_const_mul, l2NormSqOn_const_mul, ← mul_add,
    h1SeminormSqOn_def]

@[simp] theorem h1SeminormOn_const_mul :
    h1SeminormOn D (fun p ↦ c * u p) = |c| * h1SeminormOn D u := by
  rw [h1SeminormOn_def, h1SeminormSqOn_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    h1SeminormOn_def]

@[simp] theorem energyNormSqOn_const_mul :
    energyNormSqOn ε D (fun p ↦ c * u p) = c ^ 2 * energyNormSqOn ε D u := by
  rw [energyNormSqOn_def, h1SeminormSqOn_const_mul, l2NormSqOn_const_mul, energyNormSqOn_def]; ring

@[simp] theorem energyNormOn_const_mul :
    energyNormOn ε D (fun p ↦ c * u p) = |c| * energyNormOn ε D u := by
  rw [energyNormOn_def, energyNormSqOn_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    energyNormOn_def]

theorem l2InnerOn_comp_swap :
    l2InnerOn (Prod.swap ⁻¹' D) (u ∘ Prod.swap) (v ∘ Prod.swap) = l2InnerOn D u v :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding (fun p ↦ u p * v p) D

theorem l2NormSqOn_comp_swap : l2NormSqOn (Prod.swap ⁻¹' D) (u ∘ Prod.swap) = l2NormSqOn D u := by
  rw [← l2InnerOn_self, l2InnerOn_comp_swap, l2InnerOn_self]

theorem h1SeminormSqOn_comp_swap :
    h1SeminormSqOn (Prod.swap ⁻¹' D) (u ∘ Prod.swap) = h1SeminormSqOn D u := by
  rw [h1SeminormSqOn_def, h1SeminormSqOn_def, ← l2NormSqOn_comp_swap D (partialDerivX u),
    ← l2NormSqOn_comp_swap D (partialDerivY u), add_comm]; rfl

theorem energyNormSqOn_comp_swap :
    energyNormSqOn ε (Prod.swap ⁻¹' D) (u ∘ Prod.swap) = energyNormSqOn ε D u := by
  rw [energyNormSqOn_def, h1SeminormSqOn_comp_swap, l2NormSqOn_comp_swap, energyNormSqOn_def]
end NormAlgebra

theorem l2InnerOn_congr {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {u u' v v' : ℝ × ℝ → ℝ}
    (hu : Set.EqOn u u' D) (hv : Set.EqOn v v' D) : l2InnerOn D u v = l2InnerOn D u' v' :=
  setIntegral_congr_fun hD fun _ hp ↦ congrArg₂ (· * ·) (hu hp) (hv hp)

theorem l2NormSqOn_congr {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {u u' : ℝ × ℝ → ℝ}
    (hu : Set.EqOn u u' D) : l2NormSqOn D u = l2NormSqOn D u' :=
  setIntegral_congr_fun hD fun _ hp ↦ congrArg (· ^ 2) (hu hp)

theorem l2InnerOn_congr_set {D₁ D₂ : Set (ℝ × ℝ)} (hD : D₁ =ᵐ[volume] D₂)
    (u v : ℝ × ℝ → ℝ) : l2InnerOn D₁ u v = l2InnerOn D₂ u v := setIntegral_congr_set hD

theorem l2NormSqOn_congr_set {D₁ D₂ : Set (ℝ × ℝ)} (hD : D₁ =ᵐ[volume] D₂)
    (u : ℝ × ℝ → ℝ) : l2NormSqOn D₁ u = l2NormSqOn D₂ u := setIntegral_congr_set hD

section UnionSplitting
variable (ε : ℝ) {D₁ D₂ : Set (ℝ × ℝ)} (hd : AEDisjoint volume D₁ D₂) (hD₂ : MeasurableSet D₂)
  {u v : ℝ × ℝ → ℝ}
include hd hD₂
/-- Additivity of `l2InnerOn` across `AEDisjoint` unions. -/
theorem l2InnerOn_union_aeDisjoint (h₁ : IntegrableOn (fun p ↦ u p * v p) D₁)
    (h₂ : IntegrableOn (fun p ↦ u p * v p) D₂) :
    l2InnerOn (D₁ ∪ D₂) u v = l2InnerOn D₁ u v + l2InnerOn D₂ u v :=
  setIntegral_union₀ hd hD₂.nullMeasurableSet h₁ h₂

/-- Additivity of `l2NormSqOn` across `AEDisjoint` unions. -/
theorem l2NormSqOn_union_aeDisjoint (h₁ : IntegrableOn (fun p ↦ u p ^ 2) D₁)
    (h₂ : IntegrableOn (fun p ↦ u p ^ 2) D₂) :
    l2NormSqOn (D₁ ∪ D₂) u = l2NormSqOn D₁ u + l2NormSqOn D₂ u :=
  setIntegral_union₀ hd hD₂.nullMeasurableSet h₁ h₂

/-- Additivity of `h1SeminormSqOn` across `AEDisjoint` unions. -/
theorem h1SeminormSqOn_union_aeDisjoint (hx₁ : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D₁)
    (hx₂ : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D₂)
    (hy₁ : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D₁)
    (hy₂ : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D₂) :
    h1SeminormSqOn (D₁ ∪ D₂) u = h1SeminormSqOn D₁ u + h1SeminormSqOn D₂ u := by
  rw [h1SeminormSqOn_def, l2NormSqOn_union_aeDisjoint hd hD₂ hx₁ hx₂,
    l2NormSqOn_union_aeDisjoint hd hD₂ hy₁ hy₂, h1SeminormSqOn_def, h1SeminormSqOn_def]; ring

/-- Additivity of `energyNormSqOn` across `AEDisjoint` unions. -/
theorem energyNormSqOn_union_aeDisjoint (hu₁ : IntegrableOn (fun p ↦ u p ^ 2) D₁)
    (hu₂ : IntegrableOn (fun p ↦ u p ^ 2) D₂)
    (hx₁ : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D₁)
    (hx₂ : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D₂)
    (hy₁ : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D₁)
    (hy₂ : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D₂) :
    energyNormSqOn ε (D₁ ∪ D₂) u = energyNormSqOn ε D₁ u + energyNormSqOn ε D₂ u := by
  rw [energyNormSqOn_def, h1SeminormSqOn_union_aeDisjoint hd hD₂ hx₁ hx₂ hy₁ hy₂,
    l2NormSqOn_union_aeDisjoint hd hD₂ hu₁ hu₂, energyNormSqOn_def, energyNormSqOn_def]; ring
end UnionSplitting

private lemma setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Set.Icc a b, g x) = ∫ x in a..b, g x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Fubini bridge expressing a set integral over `rectSet ax bx ay by_` (`ax ≤ bx`, `ay ≤ by_`)
  as an iterated `x`-outer, `y`-inner interval integral. -/
theorem setIntegral_rectSet_eq_iterated {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (rectSet ax bx ay by_)) :
    (∫ p in rectSet ax bx ay by_, f p) = ∫ x in ax..bx, ∫ y in ay..by_, f (x, y) := by
  have hf' : IntegrableOn f (Set.Icc ax bx ×ˢ Set.Icc ay by_) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod, ← rectSet_def]
  rw [rectSet_def, Measure.volume_eq_prod, setIntegral_prod f hf',
    setIntegral_Icc_eq_intervalIntegral hax]
  congr 1; ext x; exact setIntegral_Icc_eq_intervalIntegral hay (fun y ↦ f (x, y))

/-- Fubini bridge expressing a set integral over `rectSet ax bx ay by_` (`ax ≤ bx`, `ay ≤ by_`)
  as an iterated `y`-outer, `x`-inner interval integral. -/
theorem setIntegral_rectSet_eq_iterated_swap {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (rectSet ax bx ay by_)) :
    (∫ p in rectSet ax bx ay by_, f p) = ∫ y in ay..by_, ∫ x in ax..bx, f (x, y) := by
  let e := MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)
  have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))
  have hg : IntegrableOn (f ∘ Prod.swap) (rectSet ay by_ ax bx) := by
    rw [← preimage_swap_rectSet]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  have heq := hmp.setIntegral_preimage_emb e.measurableEmbedding f (rectSet ax bx ay by_)
  rw [Measure.volume_eq_prod, ← heq, ← Measure.volume_eq_prod, preimage_swap_rectSet]
  exact setIntegral_rectSet_eq_iterated hay hax hg

/-- Pointwise `L^\infty` bound on `l2NormSqOn (rectSet ax bx ay by_) u`. -/
theorem l2NormSqOn_rectSet_le_of_forall_abs_le {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_)
    {u : ℝ × ℝ → ℝ} {M : ℝ} (hu : ∀ p ∈ rectSet ax bx ay by_, |u p| ≤ M) :
    l2NormSqOn (rectSet ax bx ay by_) u ≤ (bx - ax) * (by_ - ay) * M ^ 2 := by
  by_cases hint : IntegrableOn (fun p ↦ u p ^ 2) (rectSet ax bx ay by_)
  · have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ M ^ 2) (rectSet ax bx ay by_) :=
      continuousOn_const.integrableOn_compact (isCompact_rectSet ax bx ay by_)
    have hle := setIntegral_mono_on hint hconst (measurableSet_rectSet ax bx ay by_) fun p hp ↦ by
      rw [← sq_abs (u p)]; exact sq_le_sq' (by linarith [abs_nonneg (u p), hu p hp]) (hu p hp)
    simpa [l2NormSqOn_def, volume_real_rectSet hax hay, smul_eq_mul] using hle
  · rw [l2NormSqOn_def, integral_undef hint]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hay)) (sq_nonneg M)

private lemma linfNormOn_nonneg (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : 0 ≤ linfNormOn D u :=
  Real.sSup_nonneg fun _ hx ↦ by rcases hx with ⟨p, _, rfl⟩; exact abs_nonneg (u p)

theorem abs_le_linfNormOn {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun q ↦ |u q|) '' D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    |u p| ≤ linfNormOn D u := le_csSup hbdd ⟨p, hp, rfl⟩

theorem linfNormOn_le_of_forall_le {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p ∈ D, |u p| ≤ M) : linfNormOn D u ≤ M := by
  by_cases hne : D.Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hu p hp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, linfNormOn_def, Set.image_empty, Real.sSup_empty]
    exact hM

/-- Uniform boundedness of `|u|` on `unitSquareOpen` for any function continuous on
  `unitSquareClosed`. -/
theorem exists_bound_on_unitSquareOpen_of_continuousOn {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u unitSquareClosed) : ∃ M ≥ 0, ∀ p ∈ unitSquareOpen, |u p| ≤ M :=
  ⟨linfNorm u, linfNormOn_nonneg unitSquareClosed u, fun _ hp ↦
    abs_le_linfNormOn (isCompact_unitSquareClosed.image_of_continuousOn hu.norm).bddAbove
      (unitSquareOpen_subset_unitSquareClosed hp)⟩

private lemma r2_cauchy_schwarz {a b c d : ℝ} (hab : 0 ≤ a * c + b * d) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hab]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])

private lemma r2_minkowski {a₁ a₂ b₁ b₂ x y : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ a₁ + a₂) (hy : y ≤ b₁ + b₂) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) +
    Real.sqrt (a₂ ^ 2 + b₂ ^ 2))]
  refine Real.sqrt_le_sqrt ?_
  have hcs := r2_cauchy_schwarz (a := a₁) (b := b₁) (c := a₂) (d := b₂) (by positivity)
  nlinarith [sq_le_sq' (by linarith) hx, sq_le_sq' (by linarith) hy,
    Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + b₁ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ a₂ ^ 2 + b₂ ^ 2)]

private lemma integral_sq_linear_comb {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} (t : ℝ)
    (hu : IntegrableOn (fun p ↦ u p ^ 2) D) (hv : IntegrableOn (fun p ↦ v p ^ 2) D)
    (huv : IntegrableOn (fun p ↦ u p * v p) D) :
    (∫ p in D, (t * u p + v p) ^ 2) =
      t ^ 2 * l2NormSqOn D u + 2 * t * l2InnerOn D u v + l2NormSqOn D v := by
  have h1 : IntegrableOn (fun p ↦ t ^ 2 * u p ^ 2) D := hu.const_mul (t ^ 2)
  have h2 : IntegrableOn (fun p ↦ 2 * t * (u p * v p)) D := huv.const_mul (2 * t)
  have hadd1 := integral_add (μ := volume.restrict D) (h1.add h2) hv
  have hadd2 := integral_add (μ := volume.restrict D) h1 h2
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have hEq : (∫ p in D, (t * u p + v p) ^ 2) =
      ∫ p in D, (t ^ 2 * u p ^ 2 + 2 * t * (u p * v p)) + v p ^ 2 := by congr 1; ext p; ring
  rw [hEq, hadd1, hadd2, integral_const_mul, integral_const_mul]; rfl
section NormInequalities
variable {ε : ℝ} {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
/-- Cauchy–Schwarz inequality `|l2InnerOn D u v| ≤ l2NormOn D u * l2NormOn D v`. -/
theorem abs_l2InnerOn_le (hu : IntegrableOn (fun p ↦ u p ^ 2) D)
    (hv : IntegrableOn (fun p ↦ v p ^ 2) D) :
    |l2InnerOn D u v| ≤ l2NormOn D u * l2NormOn D v := by
  by_cases huv : IntegrableOn (fun p ↦ u p * v p) D
  · have hd := discrim_le_zero (a := l2NormSqOn D u) (b := 2 * l2InnerOn D u v)
      (c := l2NormSqOn D v) fun t ↦ by
        rw [show l2NormSqOn D u * (t * t) + 2 * l2InnerOn D u v * t + l2NormSqOn D v =
          t ^ 2 * l2NormSqOn D u + 2 * t * l2InnerOn D u v + l2NormSqOn D v by ring,
          ← integral_sq_linear_comb t hu hv huv]
        exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [discrim] at hd
    rw [l2NormOn_def, l2NormOn_def, ← Real.sqrt_mul (l2NormSqOn_nonneg D u), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [l2InnerOn_def, integral_undef huv, abs_zero]
    exact mul_nonneg (l2NormOn_nonneg D u) (l2NormOn_nonneg D v)

/-- Cauchy–Schwarz inequality `|gradInnerOn D u v| ≤ h1SeminormOn D u * h1SeminormOn D v`. -/
theorem abs_gradInnerOn_le (hux : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D)
    (huy : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D)
    (hvx : IntegrableOn (fun p ↦ partialDerivX v p ^ 2) D)
    (hvy : IntegrableOn (fun p ↦ partialDerivY v p ^ 2) D) :
    |gradInnerOn D u v| ≤ h1SeminormOn D u * h1SeminormOn D v := by
  refine ((abs_add_le _ _).trans
    (add_le_add (abs_l2InnerOn_le hux hvx) (abs_l2InnerOn_le huy hvy))).trans ?_
  simpa only [sq_l2NormOn, ← h1SeminormSqOn_def, ← h1SeminormOn_def] using
    r2_cauchy_schwarz (a := l2NormOn D (partialDerivX u)) (b := l2NormOn D (partialDerivY u))
      (c := l2NormOn D (partialDerivX v)) (d := l2NormOn D (partialDerivY v))
      (add_nonneg (mul_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))
        (mul_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)))

/-- Minkowski triangle inequality for `l2NormOn D`. -/
theorem l2NormOn_add_le (hu : IntegrableOn (fun p ↦ u p ^ 2) D)
    (hv : IntegrableOn (fun p ↦ v p ^ 2) D) :
    l2NormOn D (u + v) ≤ l2NormOn D u + l2NormOn D v := by
  by_cases hsum : IntegrableOn (fun p ↦ (u p + v p) ^ 2) D
  · have huv : IntegrableOn (fun p ↦ u p * v p) D := by
      rw [show (fun p ↦ u p * v p) =
        fun p ↦ (1 / 2 : ℝ) * (((u p + v p) ^ 2 - u p ^ 2) - v p ^ 2) by ext p; ring]
      exact ((hsum.sub hu).sub hv).const_mul (1 / 2 : ℝ)
    have hval : l2NormSqOn D (u + v) =
        l2NormSqOn D u + 2 * l2InnerOn D u v + l2NormSqOn D v := by
      change (∫ p in D, (u p + v p) ^ 2) = _
      simpa only [one_mul, one_pow, mul_one] using integral_sq_linear_comb 1 hu hv huv
    have hcs := (le_abs_self (l2InnerOn D u v)).trans (abs_l2InnerOn_le hu hv)
    rw [← Real.sqrt_sq (add_nonneg (l2NormOn_nonneg D u) (l2NormOn_nonneg D v)), l2NormOn_def]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_l2NormOn D u, sq_l2NormOn D v])
  · rw [l2NormOn_def, l2NormSqOn_def,
      show (fun p ↦ (u + v) p ^ 2) = (fun p ↦ (u p + v p) ^ 2) from rfl,
      integral_undef hsum, Real.sqrt_zero]
    exact add_nonneg (l2NormOn_nonneg D u) (l2NormOn_nonneg D v)

/-- Minkowski triangle inequality for `h1SeminormOn D`. -/
theorem h1SeminormOn_add_le (hux : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D)
    (huy : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D)
    (hvx : IntegrableOn (fun p ↦ partialDerivX v p ^ 2) D)
    (hvy : IntegrableOn (fun p ↦ partialDerivY v p ^ 2) D)
    (hdx : ∀ᵐ p ∂volume.restrict D,
      DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1)
    (hdy : ∀ᵐ p ∂volume.restrict D,
      DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2 ∧ DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    h1SeminormOn D (u + v) ≤ h1SeminormOn D u + h1SeminormOn D v := by
  have hx_eq : l2NormOn D (partialDerivX (u + v)) =
      l2NormOn D (partialDerivX u + partialDerivX v) :=
    congrArg Real.sqrt
      (integral_congr_ae (hdx.mono fun _ hp ↦ by simp [partialDerivX_add hp.1 hp.2]))
  have hy_eq : l2NormOn D (partialDerivY (u + v)) =
      l2NormOn D (partialDerivY u + partialDerivY v) :=
    congrArg Real.sqrt
      (integral_congr_ae (hdy.mono fun _ hp ↦ by simp [partialDerivY_add hp.1 hp.2]))
  simpa only [sq_l2NormOn, ← h1SeminormSqOn_def, ← h1SeminormOn_def] using
    r2_minkowski (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)
      (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)
      (hx_eq.trans_le (l2NormOn_add_le hux hvx)) (hy_eq.trans_le (l2NormOn_add_le huy hvy))

/-- Minkowski triangle inequality for `energyNormOn ε D` (`0 ≤ ε`). -/
theorem energyNormOn_add_le (hε : 0 ≤ ε)
    (hu : IntegrableOn (fun p ↦ u p ^ 2) D) (hv : IntegrableOn (fun p ↦ v p ^ 2) D)
    (hux : IntegrableOn (fun p ↦ partialDerivX u p ^ 2) D)
    (huy : IntegrableOn (fun p ↦ partialDerivY u p ^ 2) D)
    (hvx : IntegrableOn (fun p ↦ partialDerivX v p ^ 2) D)
    (hvy : IntegrableOn (fun p ↦ partialDerivY v p ^ 2) D)
    (hdx : ∀ᵐ p ∂volume.restrict D,
      DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1)
    (hdy : ∀ᵐ p ∂volume.restrict D,
      DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2 ∧ DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    energyNormOn ε D (u + v) ≤ energyNormOn ε D u + energyNormOn ε D v := by
  have hh1 : Real.sqrt ε * h1SeminormOn D (u + v) ≤
      Real.sqrt ε * h1SeminormOn D u + Real.sqrt ε * h1SeminormOn D v := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h1SeminormOn_add_le hux huy hvx hvy hdx hdy)
      (Real.sqrt_nonneg ε)
  simpa only [mul_pow, Real.sq_sqrt hε, sq_h1SeminormOn, sq_l2NormOn,
    ← energyNormSqOn_def, ← energyNormOn_def] using
    r2_minkowski (mul_nonneg (Real.sqrt_nonneg ε) (h1SeminormOn_nonneg D u))
      (mul_nonneg (Real.sqrt_nonneg ε) (h1SeminormOn_nonneg D v))
      (l2NormOn_nonneg D u) (l2NormOn_nonneg D v)
      (mul_nonneg (Real.sqrt_nonneg ε) (h1SeminormOn_nonneg D (u + v)))
      (l2NormOn_nonneg D (u + v)) hh1 (l2NormOn_add_le hu hv)
end NormInequalities

section EnergyDomination
variable {ε : ℝ} (hε : 0 ≤ ε) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ)
include hε
theorem l2NormOn_le_energyNormOn : l2NormOn D u ≤ energyNormOn ε D u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hε (h1SeminormSqOn_nonneg D u)))

theorem sqrt_eps_mul_h1SeminormOn_le_energyNormOn :
    Real.sqrt ε * h1SeminormOn D u ≤ energyNormOn ε D u := by
  rw [h1SeminormOn_def, ← Real.sqrt_mul hε, energyNormOn_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (l2NormSqOn_nonneg D u))

theorem sqrt_eps_mul_l2NormOn_partialDerivX_le_energyNormOn :
    Real.sqrt ε * l2NormOn D (partialDerivX u) ≤ energyNormOn ε D u :=
  (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (l2NormSqOn_nonneg D (partialDerivY u))))
    (Real.sqrt_nonneg ε)).trans (sqrt_eps_mul_h1SeminormOn_le_energyNormOn hε D u)

theorem sqrt_eps_mul_l2NormOn_partialDerivY_le_energyNormOn :
    Real.sqrt ε * l2NormOn D (partialDerivY u) ≤ energyNormOn ε D u :=
  (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (l2NormSqOn_nonneg D (partialDerivX u))))
    (Real.sqrt_nonneg ε)).trans (sqrt_eps_mul_h1SeminormOn_le_energyNormOn hε D u)
end EnergyDomination

/-! ### 4. Concrete Positive Witness on `unitSquareOpen` -/

/-- Concrete positive witness: `Prod.fst` admits a `C^1` extension on `unitSquareClosed` and has
  strictly positive `L^2`, `H^1`, and `ε`-energy norms on `unitSquareOpen` (`0 ≤ ε`). -/
theorem prod_fst_pos_energy_witness {ε : ℝ} (hε : 0 ≤ ε) :
    HasC1ExtensionOn unitSquareClosed Prod.fst ∧
      l2NormSq Prod.fst = 1 / 3 ∧ h1SeminormSq Prod.fst = 1 ∧ 0 < energyNorm ε Prod.fst := by
  have hl2 : l2NormSq Prod.fst = 1 / 3 := by
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ 2) unitSquareClosed :=
      (continuous_fst.pow 2).continuousOn.integrableOn_compact isCompact_unitSquareClosed
    rw [l2NormSq_def, l2NormSqOn_congr_set unitSquareOpen_ae_eq_unitSquareClosed,
      ← rectSet_zero_one, l2NormSqOn_def, setIntegral_rectSet_eq_iterated zero_le_one
      zero_le_one hint]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
      fun t _ ↦ by convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  have hh1 : h1SeminormSq Prod.fst = 1 := by
    rw [h1SeminormSq_def, h1SeminormSqOn_def,
      show partialDerivX Prod.fst = fun _ ↦ 1 from funext fun p ↦ deriv_id p.1,
      show partialDerivY Prod.fst = 0 from funext fun p ↦ deriv_const p.2 p.1,
      l2NormSqOn_zero, add_zero, l2NormSqOn_congr_set unitSquareOpen_ae_eq_unitSquareClosed,
      ← rectSet_zero_one, l2NormSqOn_def]
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_rectSet zero_le_one zero_le_one]; norm_num
  refine ⟨HasC1ExtensionOn.of_contDiff contDiff_fst, hl2, hh1, ?_⟩
  rw [energyNorm_def, energyNormOn_def, energyNormSqOn_def, ← h1SeminormSq_def, ← l2NormSq_def,
    hh1, hl2, Real.sqrt_pos]; linarith
end BochnerNorms
end FiniteElement.AnisotropicLagrange
end
