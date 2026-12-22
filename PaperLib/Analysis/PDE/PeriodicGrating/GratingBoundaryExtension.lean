module

public import PaperLib.Analysis.PDE.PeriodicGrating.GratingTopTrace
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multi-Cell Quasi-Periodic Grating Extension and Shear-Flattened Boundary Regularity

Establishes the bounded `ℂ`-linear multi-cell `α`-quasi-periodic Sobolev extension
`PaperLib.PeriodicGrating.gratingExtendedL` from `Ω_h = (0, Λ) ×_f h` to `(mΛ, nΛ) ×_f h`
(`m < n`), the canonical shear diffeomorphism flattening `{y = f(x)}` to `{s = 0}` with its
shear matrix `PaperLib.PeriodicGrating.gratingShearMatrix`, global uniform ellipticity and
Lipschitz bounds under global derivative bounds (with `Λ`-periodic corollaries), and
shear-flattened `W^{2,2}` boundary regularity over arbitrary collar boxes
`PaperLib.PeriodicGrating.gratingShearBox` (`mΛ < a`, `b < nΛ`), plus five-cell / three-cell
specializations at `(m, n) = (-2, 3)` and `(a, b) = (-Λ, 2Λ)`. Proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.PeriodicGrating.gratingExtendedCell`, `PaperLib.PeriodicGrating.gratingFlatDomain`,
  `PaperLib.PeriodicGrating.gratingShearBox` (with `Opens` bundles and five-cell/three-cell
  specializations `gratingFiveCell`, `gratingFiveFlatDomain`, `gratingThreeCellShearBox`).
- `PaperLib.PeriodicGrating.gratingShearFwd`, `PaperLib.PeriodicGrating.gratingShearInv`,
  `PaperLib.PeriodicGrating.gratingShearMatrix`,
  `PaperLib.PeriodicGrating.uniformlyEllipticOn_gratingShearMatrix_of_deriv_le`,
  `PaperLib.PeriodicGrating.lipschitzWith_matrixBilinearForm_gratingShearMatrix_of_deriv_le`
  (and `Λ`-periodic corollaries).
- `PaperLib.PeriodicGrating.gratingExtendedL`, `PaperLib.PeriodicGrating.gratingFiveExtendedL`,
  `PaperLib.PeriodicGrating.exists_wkp2_shear_of_quasiPeriodicGratingH1`,
  `PaperLib.PeriodicGrating.exists_wkp2_shear_fiveCell_of_quasiPeriodicGratingH1`.

## References

- G. Bao, D. C. Dobson, and J. A. Cox, *Mathematical studies in rigorous grating theory*,
  J. Opt. Soc. Am. A **12** (1995), no. 5, 1029, DOI `10.1364/josaa.12.001029`.
- J. Elschner and G. Schmidt, *Diffraction in periodic structures and optimal design of binary
  gratings. Part I: direct problems and gradient formulas*, Math. Methods Appl. Sci. **21**
  (1998), no. 14, 1297–1342,
  DOI `10.1002/(sici)1099-1476(19980925)21:14<1297::aid-mma997>3.0.co;2-c`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Grundlehren der mathematischen Wissenschaften, Springer, 2001, ISBN `9783540411604`,
  DOI `10.1007/978-3-642-61798-0`.
* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PeriodicGrating

open _root_.PeriodicGrating
open Bornology Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma continuous_coord_gbe (j : Fin 2) : Continuous (fun p : E₂ ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma isOpen_coord_Ioo (j : Fin 2) (a b : ℝ) : IsOpen {p : E₂ | a < p j ∧ p j < b} :=
  (isOpen_lt continuous_const (continuous_coord_gbe j)).inter
    (isOpen_lt (continuous_coord_gbe j) continuous_const)

private lemma isOpen_stripBetween {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (a b : ℝ) : IsOpen {p : E₂ | a < p 0 ∧ p 0 < b ∧ g₁ (p 0) < p 1 ∧ p 1 < g₂ (p 0)} := by
  convert (isOpen_coord_Ioo 0 a b).inter ((isOpen_lt (h₁.comp (continuous_coord_gbe 0))
    (continuous_coord_gbe 1)).inter (isOpen_lt (continuous_coord_gbe 1)
    (h₂.comp (continuous_coord_gbe 0)))) using 1
  ext p; simp [and_assoc]

private lemma periodic_intCast_gbe {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) (k : ℤ)
    (x : ℝ) : f (x + (k : ℝ) * Λ) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf_per, ih]
  | pred k ih =>
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ = (x - Λ) + ((-(k : ℤ) : ℤ) : ℝ) * Λ by
        push_cast; ring, ih (x - Λ)]
      simpa [sub_add_cancel] using (hf_per (x - Λ)).symm

private lemma deriv_periodic_gbe {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) :
    (deriv f).Periodic Λ := fun x ↦ by
  have h1 : deriv (fun t ↦ f (t + Λ)) x = deriv f (x + Λ) := by rw [← deriv_comp_add_const f Λ x]
  rw [show (fun t ↦ f (t + Λ)) = f from funext hf_per] at h1; exact h1.symm

private lemma exists_periodic_shift_mem_Icc {Λ : ℝ} (hΛ : 0 < Λ) (x : ℝ) :
    ∃ k : ℤ, x - (k : ℝ) * Λ ∈ Icc 0 Λ :=
  ⟨Int.floor (x / Λ), sub_nonneg.mpr ((le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ))),
    by have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ)); linarith⟩

private lemma exists_global_abs_bound_of_periodic {g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hg : Continuous g) (hg_per : g.Periodic Λ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, |g x| ≤ D := by
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Λ) hg.continuousOn
  refine ⟨max D₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  obtain ⟨k, hx'⟩ := exists_periodic_shift_mem_Icc hΛ x
  rw [show g x = g (x - (k : ℝ) * Λ) from by
    rw [← periodic_intCast_gbe hg_per k (x - (k : ℝ) * Λ), sub_add_cancel]]
  exact (by simpa [Real.norm_eq_abs] using hD₀ _ hx' : |g (x - (k : ℝ) * Λ)| ≤ D₀).trans
    (le_max_left _ _)

private lemma isBounded_box_gbe (x₁ x₂ y₁ y₂ : ℝ) :
    IsBounded {p : E₂ | x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂} := by
  refine isBounded_iff_forall_norm_le.mpr ⟨max |x₁| |x₂| + max |y₁| |y₂| + 1, fun p hp ↦ ?_⟩
  have hp0 : |p 0| ≤ max |x₁| |x₂| := abs_le.mpr ⟨by linarith [neg_abs_le x₁, le_max_left |x₁| |x₂|,
    hp.1], by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hp.2.1]⟩
  have hp1 : |p 1| ≤ max |y₁| |y₂| := abs_le.mpr ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|,
    hp.2.2.1], by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hp.2.2.2]⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (p 0), ← sq_abs (p 1)]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), le_max_left |x₁| |x₂|, le_max_left |y₁| |y₂|]

/-! ### 1. Domains, Gap, Shear Map, and Shear Elliptic Matrix -/

/-- Multi-cell extended grating domain `{(x, y) ∈ ℝ² : mΛ < x < nΛ, f(x) < y < h}`. -/
def gratingExtendedCell (f : ℝ → ℝ) (Λ h : ℝ) (m n : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (m : ℝ) * Λ < p 0 ∧ p 0 < (n : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < h}
/-- Unapplied definitional equality for `gratingExtendedCell`. -/
theorem gratingExtendedCell_def (f : ℝ → ℝ) (Λ h : ℝ) (m n : ℤ) :
    gratingExtendedCell f Λ h m n = {p : EuclideanSpace ℝ (Fin 2) |
      (m : ℝ) * Λ < p 0 ∧ p 0 < (n : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < h} := by rfl
/-- Membership characterization for `gratingExtendedCell`. -/
@[grind =] theorem mem_gratingExtendedCell_iff {f : ℝ → ℝ} {Λ h : ℝ} {m n : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} : p ∈ gratingExtendedCell f Λ h m n ↔
      (m : ℝ) * Λ < p 0 ∧ p 0 < (n : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < h := by rfl
/-- The extended grating cell `gratingExtendedCell f Λ h m n` is open when `f` is continuous. -/
theorem isOpen_gratingExtendedCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    IsOpen (gratingExtendedCell f Λ h m n) :=
  isOpen_stripBetween hf continuous_const ((m : ℝ) * Λ) ((n : ℝ) * Λ)

/-- Bundled `Opens` carrier for `gratingExtendedCell f Λ h m n`. -/
def gratingExtendedCellOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingExtendedCell f Λ h m n, isOpen_gratingExtendedCell hf Λ h m n⟩
/-- Unapplied definitional equality for `gratingExtendedCellOpens`. -/
theorem gratingExtendedCellOpens_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    gratingExtendedCellOpens hf Λ h m n =
      ⟨gratingExtendedCell f Λ h m n, isOpen_gratingExtendedCell hf Λ h m n⟩ := by rfl
@[simp, grind =] theorem coe_gratingExtendedCellOpens {f : ℝ → ℝ} (hf : Continuous f)
    (Λ h : ℝ) (m n : ℤ) :
    (gratingExtendedCellOpens hf Λ h m n : Set (EuclideanSpace ℝ (Fin 2))) =
      gratingExtendedCell f Λ h m n := by rfl
@[simp, grind =] theorem mem_gratingExtendedCellOpens_iff {f : ℝ → ℝ} (hf : Continuous f)
    (Λ h : ℝ) (m n : ℤ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingExtendedCellOpens hf Λ h m n ↔ p ∈ gratingExtendedCell f Λ h m n := by rfl

/-- Shear-flattened grating domain `{(x, s) ∈ ℝ² : mΛ < x < nΛ, 0 < s < h - f(x)}`. -/
def gratingFlatDomain (f : ℝ → ℝ) (Λ h : ℝ) (m n : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ 0 < q 1 ∧ q 1 < h - f (q 0)}
/-- Unapplied definitional equality for `gratingFlatDomain`. -/
theorem gratingFlatDomain_def (f : ℝ → ℝ) (Λ h : ℝ) (m n : ℤ) :
    gratingFlatDomain f Λ h m n = {q : EuclideanSpace ℝ (Fin 2) |
      (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ 0 < q 1 ∧ q 1 < h - f (q 0)} := by rfl
/-- Membership characterization for `gratingFlatDomain`. -/
@[grind =] theorem mem_gratingFlatDomain_iff {f : ℝ → ℝ} {Λ h : ℝ} {m n : ℤ}
    {q : EuclideanSpace ℝ (Fin 2)} : q ∈ gratingFlatDomain f Λ h m n ↔
      (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ 0 < q 1 ∧ q 1 < h - f (q 0) := by rfl
/-- The flattened grating domain `gratingFlatDomain f Λ h m n` is open when `f` is continuous. -/
theorem isOpen_gratingFlatDomain {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    IsOpen (gratingFlatDomain f Λ h m n) :=
  isOpen_stripBetween continuous_const (continuous_const.sub hf) ((m : ℝ) * Λ) ((n : ℝ) * Λ)

/-- Bundled `Opens` carrier for `gratingFlatDomain f Λ h m n`. -/
def gratingFlatDomainOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingFlatDomain f Λ h m n, isOpen_gratingFlatDomain hf Λ h m n⟩
/-- Unapplied definitional equality for `gratingFlatDomainOpens`. -/
theorem gratingFlatDomainOpens_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) :
    gratingFlatDomainOpens hf Λ h m n =
      ⟨gratingFlatDomain f Λ h m n, isOpen_gratingFlatDomain hf Λ h m n⟩ := by rfl
@[simp, grind =] theorem coe_gratingFlatDomainOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    (m n : ℤ) :
    (gratingFlatDomainOpens hf Λ h m n : Set (EuclideanSpace ℝ (Fin 2))) =
      gratingFlatDomain f Λ h m n := by rfl
@[simp, grind =] theorem mem_gratingFlatDomainOpens_iff {f : ℝ → ℝ} (hf : Continuous f)
    (Λ h : ℝ) (m n : ℤ) {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gratingFlatDomainOpens hf Λ h m n ↔ q ∈ gratingFlatDomain f Λ h m n := by rfl

/-- Rectangular collar box `(a, b) × (-s₀, s₀)` in shear coordinates. -/
def gratingShearBox (a b s₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | a < q 0 ∧ q 0 < b ∧ -s₀ < q 1 ∧ q 1 < s₀}
/-- Unapplied definitional equality for `gratingShearBox`. -/
theorem gratingShearBox_def (a b s₀ : ℝ) : gratingShearBox a b s₀ =
    {q : EuclideanSpace ℝ (Fin 2) | a < q 0 ∧ q 0 < b ∧ -s₀ < q 1 ∧ q 1 < s₀} := by rfl
/-- Membership characterization for `gratingShearBox`. -/
@[grind =] theorem mem_gratingShearBox_iff {a b s₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gratingShearBox a b s₀ ↔ a < q 0 ∧ q 0 < b ∧ -s₀ < q 1 ∧ q 1 < s₀ := by rfl
/-- The shear box `gratingShearBox a b s₀` is open. -/
theorem isOpen_gratingShearBox (a b s₀ : ℝ) : IsOpen (gratingShearBox a b s₀) := by
  convert (isOpen_coord_Ioo 0 a b).inter (isOpen_coord_Ioo 1 (-s₀) s₀) using 1
  ext q; simp [mem_gratingShearBox_iff, and_assoc]

/-- Bundled `Opens` carrier for `gratingShearBox a b s₀`. -/
def gratingShearBoxOpens (a b s₀ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingShearBox a b s₀, isOpen_gratingShearBox a b s₀⟩
/-- Unapplied definitional equality for `gratingShearBoxOpens`. -/
theorem gratingShearBoxOpens_def (a b s₀ : ℝ) : gratingShearBoxOpens a b s₀ =
    ⟨gratingShearBox a b s₀, isOpen_gratingShearBox a b s₀⟩ := by rfl
@[simp, grind =] theorem coe_gratingShearBoxOpens (a b s₀ : ℝ) :
    (gratingShearBoxOpens a b s₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      gratingShearBox a b s₀ := by rfl
@[simp, grind =] theorem mem_gratingShearBoxOpens_iff (a b s₀ : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gratingShearBoxOpens a b s₀ ↔ q ∈ gratingShearBox a b s₀ := by rfl

/-- Five-cell extended grating domain `{(x, y) ∈ ℝ² : -2Λ < x < 3Λ, f(x) < y < h}`. -/
abbrev gratingFiveCell (f : ℝ → ℝ) (Λ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gratingExtendedCell f Λ h (-2) 3

/-- Membership characterization for `gratingFiveCell`. -/
@[grind =] theorem mem_gratingFiveCell_iff {f : ℝ → ℝ} {Λ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingFiveCell f Λ h ↔ -2 * Λ < p 0 ∧ p 0 < 3 * Λ ∧ f (p 0) < p 1 ∧ p 1 < h := by
  simp only [gratingFiveCell, mem_gratingExtendedCell_iff, Int.cast_neg, Int.cast_ofNat]

/-- Bundled `Opens` carrier for `gratingFiveCell f Λ h`. -/
abbrev gratingFiveCellOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) := gratingExtendedCellOpens hf Λ h (-2) 3

/-- Five-cell shear-flattened domain `{(x, s) ∈ ℝ² : -2Λ < x < 3Λ, 0 < s < h - f(x)}`. -/
abbrev gratingFiveFlatDomain (f : ℝ → ℝ) (Λ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gratingFlatDomain f Λ h (-2) 3

/-- Membership characterization for `gratingFiveFlatDomain`. -/
@[grind =] theorem mem_gratingFiveFlatDomain_iff {f : ℝ → ℝ} {Λ h : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} : q ∈ gratingFiveFlatDomain f Λ h ↔
      -2 * Λ < q 0 ∧ q 0 < 3 * Λ ∧ 0 < q 1 ∧ q 1 < h - f (q 0) := by
  simp only [gratingFiveFlatDomain, mem_gratingFlatDomain_iff, Int.cast_neg, Int.cast_ofNat]

/-- Bundled `Opens` carrier for `gratingFiveFlatDomain f Λ h`. -/
abbrev gratingFiveFlatDomainOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) := gratingFlatDomainOpens hf Λ h (-2) 3

/-- Three-cell rectangular collar box `(-Λ, 2Λ) × (-s₀, s₀)` in shear coordinates. -/
abbrev gratingThreeCellShearBox (Λ s₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gratingShearBox (-Λ) (2 * Λ) s₀

/-- Membership characterization for `gratingThreeCellShearBox`. -/
@[grind =] theorem mem_gratingThreeCellShearBox_iff {Λ s₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gratingThreeCellShearBox Λ s₀ ↔ -Λ < q 0 ∧ q 0 < 2 * Λ ∧ -s₀ < q 1 ∧ q 1 < s₀ := by
  simp only [gratingThreeCellShearBox, mem_gratingShearBox_iff]

/-- Bundled `Opens` carrier for `gratingThreeCellShearBox Λ s₀`. -/
abbrev gratingThreeCellShearBoxOpens (Λ s₀ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  gratingShearBoxOpens (-Λ) (2 * Λ) s₀

/-- Forward shear diffeomorphism `(x, s) ↦ (x, s + f(x))` mapping flat coordinates to the
grating domain. -/
def gratingShearFwd (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0, q 1 + f (q 0)]
/-- Unapplied definitional equality for `gratingShearFwd`. -/
theorem gratingShearFwd_def (f : ℝ → ℝ) :
    gratingShearFwd f = fun q ↦ !₂[q 0, q 1 + f (q 0)] := by rfl
@[simp, grind =] theorem gratingShearFwd_apply (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    gratingShearFwd f q = !₂[q 0, q 1 + f (q 0)] := by rfl

/-- Inverse shear diffeomorphism `(x, y) ↦ (x, y - f(x))` flattening `{y = f(x)}` to `{s = 0}`. -/
def gratingShearInv (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, p 1 - f (p 0)]
/-- Unapplied definitional equality for `gratingShearInv`. -/
theorem gratingShearInv_def (f : ℝ → ℝ) :
    gratingShearInv f = fun p ↦ !₂[p 0, p 1 - f (p 0)] := by rfl
@[simp, grind =] theorem gratingShearInv_apply (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gratingShearInv f p = !₂[p 0, p 1 - f (p 0)] := by rfl

/-- Right inverse identity `gratingShearFwd f (gratingShearInv f p) = p`. -/
theorem gratingShearFwd_gratingShearInv (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gratingShearFwd f (gratingShearInv f p) = p := by
  ext i; fin_cases i <;> simp [gratingShearFwd, gratingShearInv]
/-- Left inverse identity `gratingShearInv f (gratingShearFwd f q) = q`. -/
theorem gratingShearInv_gratingShearFwd (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    gratingShearInv f (gratingShearFwd f q) = q := by
  ext i; fin_cases i <;> simp [gratingShearFwd, gratingShearInv]

/-- Shear elliptic coefficient matrix `A_f(x, s) = [[1, -f'(x)], [-f'(x), 1 + f'(x)^2]]`. -/
def gratingShearMatrix (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -deriv f (q 0); -deriv f (q 0), 1 + deriv f (q 0) ^ 2]
/-- Unapplied definitional equality for `gratingShearMatrix`. -/
theorem gratingShearMatrix_def (f : ℝ → ℝ) : gratingShearMatrix f =
    fun q ↦ !![1, -deriv f (q 0); -deriv f (q 0), 1 + deriv f (q 0) ^ 2] := by rfl
@[simp, grind =] theorem gratingShearMatrix_apply (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    gratingShearMatrix f q = !![1, -deriv f (q 0); -deriv f (q 0), 1 + deriv f (q 0) ^ 2] := by rfl

/-- Positive uniform vertical clearance `2 s₀ ≤ h - f(x)` for a continuous `Λ`-periodic profile
strictly below `h`. -/
theorem exists_gratingGap_pos {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : Continuous f)
    (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) : ∃ s₀ > 0, ∀ x, 2 * s₀ ≤ h - f x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, left_mem_Icc.mpr hΛ.le⟩ : (Icc 0 Λ).Nonempty)
    ((continuous_const (y := h)).sub hf).continuousOn
  refine ⟨(h - f x₀) / 2, div_pos (sub_pos.mpr (hfh x₀)) two_pos, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_periodic_shift_mem_Icc hΛ x
  rw [show f x = f (x - (k : ℝ) * Λ) from by
    rw [← periodic_intCast_gbe hf_per k (x - (k : ℝ) * Λ), sub_add_cancel]]
  linarith [show h - f x₀ ≤ h - f (x - (k : ℝ) * Λ) from hx₀ hk]

/-- Global uniform ellipticity on `ℝ²` for `gratingShearMatrix f` under a global derivative bound
`|deriv f x| ≤ D`. -/
theorem uniformlyEllipticOn_gratingShearMatrix_of_deriv_le {f : ℝ → ℝ} {D : ℝ}
    (hD_bd : ∀ x : ℝ, |deriv f x| ≤ D) :
    TauCeti.PDE.UniformlyEllipticOn Set.univ (gratingShearMatrix f)
      (2 * D ^ 2 + 2)⁻¹ (2 + 2 * D + D ^ 2) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hD_bd 0)
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds (inv_pos.mpr (by positivity))
    ((inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg D])).trans (by nlinarith [sq_nonneg D]))
    (fun {q} _ ξ ↦ ?_) (fun {q} _ η ξ ↦ ?_)
  · have hd_sq : deriv f (q 0) ^ 2 ≤ D ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hD_bd (q 0)) 2
    rw [Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [gratingShearMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change (2 * D ^ 2 + 2)⁻¹ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ _; rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ξ 0 - 2 * deriv f (q 0) * ξ 1), sq_nonneg (ξ 0 - deriv f (q 0) * ξ 1),
      sq_nonneg (ξ 1), mul_le_mul_of_nonneg_right hd_sq (sq_nonneg (ξ 1)),
      mul_le_mul_of_nonneg_right hd_sq (sq_nonneg (ξ 0 - deriv f (q 0) * ξ 1))]
  · have hsum : ∑ i : Fin 2, ∑ j : Fin 2, |gratingShearMatrix f q i j| ≤ 2 + 2 * D + D ^ 2 := by
      simp only [Fin.sum_univ_two, gratingShearMatrix_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hd := hD_bd (q 0)
      have hd2 : deriv f (q 0) ^ 2 ≤ D ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      linarith [(abs_one : |(1 : ℝ)| = 1), (by simpa [abs_neg] using hd : |-deriv f (q 0)| ≤ D),
        (abs_of_nonneg (by positivity) : |1 + deriv f (q 0) ^ 2| = 1 + deriv f (q 0) ^ 2)]
    simpa only [TauCeti.PDE.matrixBilinearForm_apply, Real.norm_eq_abs] using
      (TauCeti.PDE.matrixBilinearForm (gratingShearMatrix f q)).le_of_opNorm₂_le_of_le
        ((TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans hsum) le_rfl le_rfl

/-- The shear coefficient matrix `gratingShearMatrix f` is globally uniformly elliptic on `ℝ²`
when `f` is `C¹` and `Λ`-periodic. -/
theorem uniformlyEllipticOn_gratingShearMatrix {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 1 f) (hf_per : f.Periodic Λ) :
    ∃ lam Lam, TauCeti.PDE.UniformlyEllipticOn Set.univ (gratingShearMatrix f) lam Lam :=
  let ⟨_, _, hD_bd⟩ := exists_global_abs_bound_of_periodic hΛ (hf.continuous_deriv le_rfl)
    (deriv_periodic_gbe hf_per)
  ⟨_, _, uniformlyEllipticOn_gratingShearMatrix_of_deriv_le hD_bd⟩

/-- Global Lipschitz continuity on `ℝ²` for `q ↦ matrixBilinearForm (gratingShearMatrix f q)`
under global bounds on `deriv f` and `deriv (deriv f)`. -/
theorem lipschitzWith_matrixBilinearForm_gratingShearMatrix_of_deriv_le
    {f : ℝ → ℝ} {D₁ D₂ : ℝ} (hdf : Differentiable ℝ (deriv f))
    (hD₁_bd : ∀ x : ℝ, |deriv f x| ≤ D₁) (hD₂_bd : ∀ x : ℝ, |deriv (deriv f) x| ≤ D₂) :
    LipschitzWith ⟨2 * D₂ + 2 * D₁ * D₂, by
      have := (abs_nonneg _).trans (hD₁_bd 0); have := (abs_nonneg _).trans (hD₂_bd 0)
      positivity⟩
      (fun q ↦ TauCeti.PDE.matrixBilinearForm (gratingShearMatrix f q)) := by
  have hD₁ : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁_bd 0)
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂_bd 0)
  refine LipschitzWith.of_dist_le_mul fun q r ↦ ?_
  rw [dist_eq_norm, ← TauCeti.PDE.matrixBilinearForm_sub]
  refine (TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans ?_
  have hderiv_lip : |deriv f (q 0) - deriv f (r 0)| ≤ D₂ * dist q r := by
    have h := (lipschitzWith_of_nnNorm_deriv_le (C := ⟨D₂, hD₂⟩) hdf fun x ↦ by
      change (‖deriv (deriv f) x‖ : ℝ) ≤ D₂; rw [Real.norm_eq_abs]; exact hD₂_bd x
      ).dist_le_mul (q 0) (r 0)
    rw [Real.dist_eq, Real.dist_eq] at h; exact h.trans (mul_le_mul_of_nonneg_left
      (by rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (q - r) 0) hD₂)
  have hsq_lip : |deriv f (q 0) ^ 2 - deriv f (r 0) ^ 2| ≤ 2 * D₁ * D₂ * dist q r := by
    rw [show deriv f (q 0) ^ 2 - deriv f (r 0) ^ 2 = (deriv f (q 0) + deriv f (r 0)) *
      (deriv f (q 0) - deriv f (r 0)) by ring, abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hD₁_bd _) (hD₁_bd _))) hderiv_lip
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, gratingShearMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, zero_add,
    show -deriv f (q 0) - -deriv f (r 0) = -(deriv f (q 0) - deriv f (r 0)) by ring, abs_neg,
    add_sub_add_left_eq_sub]
  change _ ≤ (2 * D₂ + 2 * D₁ * D₂) * dist q r; linarith

/-- The bilinear-form map `q ↦ matrixBilinearForm (gratingShearMatrix f q)` is globally Lipschitz
on `ℝ²` when `f` is `C²` and `Λ`-periodic. -/
theorem lipschitzWith_matrixBilinearForm_gratingShearMatrix {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) : ∃ K : ℝ≥0,
    LipschitzWith K (fun q ↦ TauCeti.PDE.matrixBilinearForm (gratingShearMatrix f q)) := by
  have hdf_cd : ContDiff ℝ 1 (deriv f) := by
    rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from funext fun x ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨_, _, hD₁_bd⟩ := exists_global_abs_bound_of_periodic hΛ
    hdf_cd.continuous (deriv_periodic_gbe hf_per)
  obtain ⟨_, _, hD₂_bd⟩ := exists_global_abs_bound_of_periodic hΛ
    (hdf_cd.continuous_deriv le_rfl) (deriv_periodic_gbe (deriv_periodic_gbe hf_per))
  exact ⟨_, lipschitzWith_matrixBilinearForm_gratingShearMatrix_of_deriv_le
    (hdf_cd.differentiable one_ne_zero) hD₁_bd hD₂_bd⟩

/-! ### 2. Multi-Cell Quasi-Periodic Extension (`gratingExtendedL`) -/

private lemma isBounded_gratingExtendedCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    (m n : ℤ) : IsBounded (gratingExtendedCell f Λ h m n) := by
  by_cases hmn : (m : ℝ) * Λ ≤ (n : ℝ) * Λ
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc ((m : ℝ) * Λ) ((n : ℝ) * Λ)) hf.continuousOn
    refine (isBounded_box_gbe ((m : ℝ) * Λ) ((n : ℝ) * Λ) (-(M + |h|)) (M + |h|)).subset
      fun p hp ↦ ?_; rw [mem_gratingExtendedCell_iff] at hp
    have hfp : |f (p 0)| ≤ M := by simpa [Real.norm_eq_abs] using hM (p 0) ⟨hp.1.le, hp.2.1.le⟩
    exact ⟨hp.1.le, hp.2.1.le, by linarith [neg_le_of_abs_le hfp, abs_nonneg h],
      by linarith [le_abs_self h, (abs_nonneg (f (p 0))).trans hfp]⟩
  · rw [Set.eq_empty_of_forall_notMem (s := gratingExtendedCell f Λ h m n) fun p hp ↦
      hmn ((mem_gratingExtendedCell_iff.mp hp).1.trans (mem_gratingExtendedCell_iff.mp hp).2.1).le]
    exact isBounded_empty

private lemma exists_w1p_of_contDiff_extendedCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    (m n : ℤ) {w : E₂ → ℝ} (hw : ContDiff ℝ 1 w) :
    ∃ W : TauCeti.W1p volume (gratingExtendedCellOpens hf Λ h m n) 2,
      TauCeti.W1p.value W =ᵐ[volume.restrict (gratingExtendedCellOpens hf Λ h m n)] w ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (gratingExtendedCellOpens hf Λ h m n)] ∇ w :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := gratingExtendedCellOpens hf Λ h m n) (p := 2) isOpen_univ hw.contDiffOn
    (isBounded_gratingExtendedCell hf Λ h m n).isCompact_closure subset_closure (Set.subset_univ _)

private def ofContDiffExtendedCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ)
    {φ : E₂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    MagneticSchrodinger.ComplexW12 volume (gratingExtendedCellOpens hf Λ h m n) :=
  MagneticSchrodinger.ComplexW12.ofPair
    (exists_w1p_of_contDiff_extendedCell hf Λ h m n (Complex.reCLM.contDiff.comp hφ)).choose
    (exists_w1p_of_contDiff_extendedCell hf Λ h m n (Complex.imCLM.contDiff.comp hφ)).choose

private lemma toLp_ofContDiffExtendedCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ)
    {φ : E₂ → ℂ} (hφ : ContDiff ℝ 1 φ) : (MagneticSchrodinger.ComplexW12.toLp
      (ofContDiffExtendedCell hf Λ h m n hφ) : E₂ → ℂ)
      =ᵐ[volume.restrict (gratingExtendedCellOpens hf Λ h m n)] φ := by
  filter_upwards [MagneticSchrodinger.ComplexW12.toLp_apply_ae _,
    (exists_w1p_of_contDiff_extendedCell hf Λ h m n (Complex.reCLM.contDiff.comp hφ)).choose_spec.1,
    (exists_w1p_of_contDiff_extendedCell hf Λ h m n
      (Complex.imCLM.contDiff.comp hφ)).choose_spec.1] with p hp hrp hip
  rw [hp, MagneticSchrodinger.ComplexW12.rePart_apply, MagneticSchrodinger.ComplexW12.imPart_apply,
    ofContDiffExtendedCell, MagneticSchrodinger.ComplexW12.re_ofPair,
    MagneticSchrodinger.ComplexW12.im_ofPair, hrp, hip]
  simp [mul_comm Complex.I]

private lemma ofContDiffExtendedCell_add {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ)
    {φ₁ φ₂ : E₂ → ℂ} (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂)
    (h₁₂ : ContDiff ℝ 1 (φ₁ + φ₂)) : ofContDiffExtendedCell hf Λ h m n h₁₂ =
      ofContDiffExtendedCell hf Λ h m n h₁ + ofContDiffExtendedCell hf Λ h m n h₂ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_add]; apply Lp.ext
  filter_upwards [toLp_ofContDiffExtendedCell_ae hf Λ h m n h₁₂,
    toLp_ofContDiffExtendedCell_ae hf Λ h m n h₁, toLp_ofContDiffExtendedCell_ae hf Λ h m n h₂,
    Lp.coeFn_add (MagneticSchrodinger.ComplexW12.toLp (ofContDiffExtendedCell hf Λ h m n h₁))
      (MagneticSchrodinger.ComplexW12.toLp (ofContDiffExtendedCell hf Λ h m n h₂))] with
    p h12 ha hb hadd
  rw [h12, hadd, Pi.add_apply, Pi.add_apply, ha, hb]

private lemma ofContDiffExtendedCell_smul {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ)
    (c : ℂ) {φ : E₂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hcφ : ContDiff ℝ 1 (c • φ)) :
    ofContDiffExtendedCell hf Λ h m n hcφ = c • ofContDiffExtendedCell hf Λ h m n hφ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_smul]; apply Lp.ext
  filter_upwards [toLp_ofContDiffExtendedCell_ae hf Λ h m n hcφ,
    toLp_ofContDiffExtendedCell_ae hf Λ h m n hφ, Lp.coeFn_smul c
      (MagneticSchrodinger.ComplexW12.toLp (ofContDiffExtendedCell hf Λ h m n hφ))] with
    p hc hp hsm; simp [hc, hsm, hp]

private lemma measure_coord_eq_zero_gbe (j : Fin 2) (c : ℝ) : volume {p : E₂ | p j = c} = 0 := by
  let ker := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) j : E₂ →ₗ[ℝ] ℝ)
  have hne : ker ≠ ⊤ := fun h ↦ by
    have h0 : Elasticity.planarBasis j ∈ ker := h ▸ Submodule.mem_top
    change Elasticity.planarBasis j j = 0 at h0; simp [Elasticity.planarBasis_apply] at h0
  have hpre : (fun p ↦ p - c • Elasticity.planarBasis j) ⁻¹' (ker : Set E₂) = {p | p j = c} := by
    ext p; simp [LinearMap.mem_ker, ker, Elasticity.planarBasis_apply, sub_eq_zero]
  have hker : IsClosed (ker : Set E₂) := isClosed_eq (continuous_coord_gbe j) continuous_const
  rw [← hpre, (measurePreserving_sub_right volume
      (c • Elasticity.planarBasis j)).measure_preimage hker.measurableSet.nullMeasurableSet,
    Measure.addHaar_submodule volume ker hne]

private lemma quasiPeriodic_int_on_gbe {Λ α : ℝ} {S : Set E₂} {φ : E₂ → ℂ}
    (hS : ∀ (m : ℤ) (p : E₂), p ∈ S → !₂[p 0 + (m : ℝ) * Λ, p 1] ∈ S)
    (hqp : ∀ p ∈ S, φ !₂[p 0 + Λ, p 1] = Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p)
    (k : ℤ) {p : E₂} (hp : p ∈ S) : φ (p + !₂[(k : ℝ) * Λ, 0]) =
      Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) * φ p := by
  rw [show p + !₂[(k : ℝ) * Λ, 0] = !₂[p 0 + (k : ℝ) * Λ, p 1] from by ext i; fin_cases i <;> simp]
  induction k using Int.induction_on with
  | zero =>
      rw [show !₂[p 0 + ((0 : ℤ) : ℝ) * Λ, p 1] = p from by ext i; fin_cases i <;> simp]; simp
  | succ k ih =>
      let q : E₂ := !₂[p 0 + ((k : ℤ) : ℝ) * Λ, p 1]
      rw [show !₂[p 0 + (((k : ℤ) + 1 : ℤ) : ℝ) * Λ, p 1] = !₂[q 0 + Λ, q 1] from by
          ext i; fin_cases i <;> simp [q]; ring,
        hqp q (hS k p hp), ih, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  | pred k ih =>
      let q : E₂ := !₂[p 0 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ, p 1]
      have h1 := hqp q (hS (-(k : ℤ) - 1) p hp)
      rw [show !₂[q 0 + Λ, q 1] = !₂[p 0 + ((-(k : ℤ) : ℤ) : ℝ) * Λ, p 1] from by
          ext i; fin_cases i <;> simp [q]; ring, ih] at h1
      have h2 := congrArg (Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) * ·) h1
      simp only [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
        one_mul] at h2
      change φ q = _; rw [← h2]; congr 2; push_cast; ring

private lemma grad_re_im_sq_eq_planarGrad_sq {φ : E₂ → ℂ} {p : E₂} (hd : DifferentiableAt ℝ φ p) :
    ‖∇ (fun q ↦ (φ q).re) p‖ ^ 2 + ‖∇ (fun q ↦ (φ q).im) p‖ ^ 2 =
      ‖Elasticity.planarGrad φ p‖ ^ 2 := by
  have hc (ψ : E₂ → ℝ) (j : Fin 2) : ∇ ψ p j = fderiv ℝ ψ p (Elasticity.planarBasis j) := by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Elasticity.planarBasis_apply]
  have h_eq (j : Fin 2) : ∇ (fun q ↦ (φ q).re) p j ^ 2 + ∇ (fun q ↦ (φ q).im) p j ^ 2 =
      ‖Elasticity.planarPartial j φ p‖ ^ 2 := by
    rw [hc _ j, hc _ j, show (fun q ↦ (φ q).re) = Complex.reCLM ∘ φ from rfl,
      show (fun q ↦ (φ q).im) = Complex.imCLM ∘ φ from rfl, (Complex.reCLM.hasFDerivAt.comp p
        hd.hasFDerivAt).fderiv, (Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ← Elasticity.planarPartial_def, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, Elasticity.planarGrad_def, Elasticity.norm_sq_planarVecMk]
  linarith [h_eq 0, h_eq 1]

private lemma norm_sq_weakPlanarGrad_eq {Ω : Opens E₂}
    (w : MagneticSchrodinger.ComplexW12 volume Ω) :
    ‖TauCeti.W1p.gradient w.re‖ ^ 2 + ‖TauCeti.W1p.gradient w.im‖ ^ 2 =
      ∫ p in (Ω : Set E₂), ‖weakPlanarGrad w p‖ ^ 2 := by
  have hg (u : TauCeti.W1p volume Ω 2) := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable).1 (Lp.memLp (TauCeti.W1p.gradient u))
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_add (hg w.re) (hg w.im)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only
  rw [weakPlanarGrad_def, Elasticity.norm_sq_planarVecMk, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply,
    Complex.sq_norm, Complex.normSq_apply]; ring

private lemma complexW12_norm_sq_of_ae {Ω : Opens E₂} (hΩ : IsBounded (Ω : Set E₂))
    (w : MagneticSchrodinger.ComplexW12 volume Ω) {φ : E₂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hval_ae : (MagneticSchrodinger.ComplexW12.toLp w : E₂ → ℂ) =ᵐ[volume.restrict Ω] φ)
    (hgrad_sq : ‖TauCeti.W1p.gradient w.re‖ ^ 2 + ‖TauCeti.W1p.gradient w.im‖ ^ 2 =
      ∫ p in (Ω : Set E₂), ‖Elasticity.planarGrad φ p‖ ^ 2) :
    ‖w‖ ^ 2 = ∫ p in (Ω : Set E₂), (‖φ p‖ ^ 2 + ‖Elasticity.planarGrad φ p‖ ^ 2) := by
  have hi_val : IntegrableOn (fun p ↦ ‖φ p‖ ^ 2) (Ω : Set E₂) volume := ((hφ.continuous.norm.pow
    2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hi_grad : IntegrableOn (fun p ↦ ‖Elasticity.planarGrad φ p‖ ^ 2) (Ω : Set E₂) volume :=
    ((((((Complex.reCLM.contDiff.comp hφ).continuous_gradient one_ne_zero).norm.pow 2).add
      (((Complex.imCLM.contDiff.comp hφ).continuous_gradient one_ne_zero).norm.pow 2)).congr
        fun p ↦ grad_re_im_sq_eq_planarGrad_sq (hφ.differentiable one_ne_zero p)
      ).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hval : ‖MagneticSchrodinger.ComplexW12.toLp w‖ ^ 2 = ∫ p in (Ω : Set E₂), ‖φ p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hval_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  rw [MagneticSchrodinger.ComplexW12.norm_sq_eq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.im]
  linarith [MagneticSchrodinger.ComplexW12.norm_toLp_sq w, hval, hgrad_sq,
    integral_add hi_val hi_grad]

private def extStrip (f : ℝ → ℝ) (Λ h : ℝ) (k : ℤ) : Set E₂ :=
  {p | (k : ℝ) * Λ < p 0 ∧ p 0 < ((k + 1 : ℤ) : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < h}

private lemma isOpen_extStrip {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (k : ℤ) :
    IsOpen (extStrip f Λ h k) :=
  isOpen_stripBetween hf continuous_const ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ)

private lemma extStrip_subset {f : ℝ → ℝ} {Λ h : ℝ} {m n k : ℤ} (hk : k ∈ Finset.Ico m n) :
    extStrip f Λ h k ⊆ gratingExtendedCell f Λ h m n := fun p hp ↦ by
  simp only [Finset.mem_Ico] at hk
  have hk1 : (m : ℝ) ≤ k := by exact_mod_cast hk.1
  have hk2 : ((k + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
  by_cases hΛ : 0 < Λ
  · exact (mem_gratingExtendedCell_iff).mpr ⟨by nlinarith [hp.1], by nlinarith [hp.2.1], hp.2.2⟩
  · have : (k : ℝ) * Λ < ((k + 1 : ℤ) : ℝ) * Λ := hp.1.trans hp.2.1
    push_cast at this; exact False.elim (by nlinarith)

private lemma disjoint_extStrip {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) :
    Pairwise (Disjoint on extStrip f Λ h) := fun k₁ k₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro p hp₁ hp₂; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((k₁ + 1 : ℤ) : ℝ) * Λ ≤ (k₂ : ℝ) * Λ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)) hΛ.le; linarith [hp₁.2.1, hp₂.1]
  · have : ((k₂ + 1 : ℤ) : ℝ) * Λ ≤ (k₁ : ℝ) * Λ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : k₂ + 1 ≤ k₁)) hΛ.le; linarith [hp₂.2.1, hp₁.1]

private lemma gratingExtendedCell_diff_union_null {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (m n : ℤ) :
    volume (gratingExtendedCell f Λ h m n \ ⋃ k ∈ Finset.Ico m n, extStrip f Λ h k) = 0 := by
  refine measure_mono_null (fun p ⟨hp_ext, hp_nU⟩ ↦ ?_) ((MeasureTheory.measure_biUnion_null_iff
    (Finset.Ico (m + 1) n).countable_toSet).mpr fun k _ ↦ measure_coord_eq_zero_gbe 0 ((k : ℝ) * Λ))
  rw [mem_gratingExtendedCell_iff] at hp_ext; let k := Int.floor (p 0 / Λ)
  have h1 : (m : ℝ) < ((k + 1 : ℤ) : ℝ) := by
    push_cast; linarith [(lt_div_iff₀ hΛ).mpr hp_ext.1, Int.lt_floor_add_one (p 0 / Λ)]
  have h2 : (k : ℝ) < (n : ℝ) := by
    linarith [(div_lt_iff₀ hΛ).mpr hp_ext.2.1, Int.floor_le (p 0 / Λ)]
  rw [Int.cast_lt] at h1 h2
  have hp_eq : p 0 = (k : ℝ) * Λ := by
    by_contra hne; exact hp_nU (Set.mem_biUnion (Finset.mem_Ico.mpr (by omega))
      ⟨lt_of_le_of_ne ((le_div_iff₀ hΛ).mp (Int.floor_le (p 0 / Λ))) (Ne.symm hne),
        by simpa [Int.cast_add, Int.cast_one] using
          (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (p 0 / Λ)), hp_ext.2.2⟩)
  have hnem : k ≠ m := fun hkeq ↦ by rw [hkeq] at hp_eq; linarith [hp_ext.1]
  exact Set.mem_biUnion (Finset.mem_Ico.mpr (by omega)) hp_eq

private lemma norm_ofContDiffExtendedCell_le {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {m n : ℤ} (hm : m < n) (α : ℝ) (φ : E₂ → ℂ) (hφ : IsGratingSmoothCore f Λ α φ) :
    ‖ofContDiffExtendedCell hf Λ h m n ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))‖ ≤
      Real.sqrt ((n - m : ℤ) : ℝ) * ‖ofSmoothCoreGrating hf Λ h α hφ‖ := by
  obtain ⟨hφ_sm, hφ_qp, δ, hδ_pos, hφ_zero⟩ := isGratingSmoothCore_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
  set w_ext := ofContDiffExtendedCell hf Λ h m n hφ1; set w_cell := ofSmoothCoreGrating hf Λ h α hφ
  by_cases hΛ : Λ ≤ 0
  · suffices ‖w_ext‖ = 0 by rw [this]; positivity
    have hem : gratingExtendedCell f Λ h m n = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by
      rw [mem_gratingExtendedCell_iff] at hp
      linarith [hp.1, hp.2.1, mul_le_mul_of_nonpos_right (by exact_mod_cast hm.le : (m : ℝ) ≤ n) hΛ]
    rw [← sq_eq_zero_iff, MagneticSchrodinger.ComplexW12.norm_sq_eq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    simp [Lp.norm_def, coe_gratingExtendedCellOpens, hem]
  · push Not at hΛ; let D : E₂ → ℝ := fun p ↦ ‖φ p‖ ^ 2 + ‖Elasticity.planarGrad φ p‖ ^ 2
    have hD_cont : Continuous D := (hφ1.continuous.norm.pow 2).add (((((Complex.reCLM.contDiff.comp
      hφ1).continuous_gradient one_ne_zero).norm.pow 2).add (((Complex.imCLM.contDiff.comp
      hφ1).continuous_gradient one_ne_zero).norm.pow 2)).congr fun p ↦
        grad_re_im_sq_eq_planarGrad_sq (hφ1.differentiable one_ne_zero p))
    have hD_shift (k : ℤ) (p : E₂) : D (p + !₂[(k : ℝ) * Λ, 0]) = D p := by
      let a : E₂ := !₂[(k : ℝ) * Λ, 0]
      let c := Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ))
      have hc1 : ‖c‖ = 1 := by rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
      have hsh : (fun q ↦ φ (q + a)) = fun q ↦ c * φ q := funext fun q ↦
        quasiPeriodic_int_on_gbe (fun _ _ _ ↦ mem_univ _) (fun q _ ↦ hφ_qp q) k (mem_univ q)
      have h23 : Elasticity.planarGrad φ (p + a) = c • Elasticity.planarGrad φ p := by
        rw [← show Elasticity.planarGrad (fun q ↦ φ (q + a)) p = Elasticity.planarGrad φ (p + a)
          from by apply Elasticity.euclideanFinTwo_ext <;> simp [Elasticity.planarGrad_apply,
            Elasticity.planarPartial_def, fderiv_comp_add_right], hsh]
        apply Elasticity.euclideanFinTwo_ext <;>
          simp [Elasticity.planarGrad_apply, Elasticity.planarPartial_const_mul]
      dsimp only [D]; change ‖φ (p + a)‖ ^ 2 + ‖Elasticity.planarGrad φ (p + a)‖ ^ 2 = _
      rw [congrFun hsh p, norm_mul, hc1, one_mul, h23, norm_smul, hc1, one_mul]
    have hD_bot (p : E₂) (hp : p 1 ≤ f (p 0)) : D p = 0 := by
      have hev : φ =ᶠ[𝓝 p] 0 := eventually_of_mem ((isOpen_lt (continuous_coord_gbe 1)
        ((hf.comp (continuous_coord_gbe 0)).add (continuous_const (y := δ)))).mem_nhds
          (by change p 1 < f (p 0) + δ; linarith)) fun r hr ↦ hφ_zero r hr.le
      have hgr0 : Elasticity.planarGrad φ p = 0 := by apply Elasticity.euclideanFinTwo_ext <;>
        simp [Elasticity.planarGrad_apply, Elasticity.planarPartial_congr_nhds _ hev]
      dsimp [D]; rw [hev.eq_of_nhds, hgr0]; simp
    have hw_ext_sq : ‖w_ext‖ ^ 2 = ∫ p in gratingExtendedCell f Λ h m n, D p := by
      refine complexW12_norm_sq_of_ae (isBounded_gratingExtendedCell hf Λ h m n) w_ext hφ1
        (toLp_ofContDiffExtendedCell_ae hf Λ h m n hφ1) ?_
      have hgi (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ContDiff ℝ 1 (ℓ ∘ φ)) : ‖TauCeti.W1p.gradient
          (exists_w1p_of_contDiff_extendedCell hf Λ h m n hℓ).choose‖ ^ 2 =
          ∫ p in gratingExtendedCell f Λ h m n, ‖∇ (fun q ↦ ℓ (φ q)) p‖ ^ 2 := by
        rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          ← coe_gratingExtendedCellOpens hf Λ h m n]
        exact integral_congr_ae ((exists_w1p_of_contDiff_extendedCell hf Λ h m n
          hℓ).choose_spec.2.mono fun p hp ↦ by dsimp only; rw [hp]; rfl)
      have hip (ℓ : ℂ →L[ℝ] ℝ) : IntegrableOn (fun p ↦ ‖∇ (fun q ↦ ℓ (φ q)) p‖ ^ 2)
          (gratingExtendedCell f Λ h m n) volume := ((((ℓ.contDiff.comp hφ1).continuous_gradient
        one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact (isBounded_gratingExtendedCell
        hf Λ h m n).isCompact_closure).mono_set subset_closure
      rw [show w_ext.re = _ from MagneticSchrodinger.ComplexW12.re_ofPair _ _, show w_ext.im = _
        from MagneticSchrodinger.ComplexW12.im_ofPair _ _, hgi Complex.reCLM
        (Complex.reCLM.contDiff.comp hφ1), hgi Complex.imCLM (Complex.imCLM.contDiff.comp hφ1),
        ← integral_add (hip Complex.reCLM) (hip Complex.imCLM)]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ grad_re_im_sq_eq_planarGrad_sq
        (hφ1.differentiable one_ne_zero p))
    have hw_cell_sq : ‖w_cell‖ ^ 2 = ∫ p in gratingCell f Λ h, D p := by
      have hval := toLp_ofSmoothCoreGrating_ae hf Λ h α hφ; rw [gratingValL_apply] at hval
      have hgrad : ‖TauCeti.W1p.gradient w_cell.val.re‖ ^ 2 +
          ‖TauCeti.W1p.gradient w_cell.val.im‖ ^ 2 =
          ∫ p in (gratingCellOpens hf Λ h : Set E₂), ‖Elasticity.planarGrad φ p‖ ^ 2 := by
        rw [norm_sq_weakPlanarGrad_eq]; refine integral_congr_ae
          ((weakPlanarGrad_ofSmoothCoreGrating_ae hf Λ h α hφ).mono fun p hp ↦ by
            dsimp only; rw [show w_cell.val = (ofSmoothCoreGrating hf Λ h α hφ).val from rfl, hp])
      rw [show ‖w_cell‖ = ‖w_cell.val‖ from rfl, complexW12_norm_sq_of_ae (by
          rw [coe_gratingCellOpens]; exact isBounded_gratingCell hf Λ h) w_cell.val hφ1 hval hgrad,
        coe_gratingCellOpens]
    let S := Finset.Ico m n; let U := ⋃ k ∈ S, extStrip f Λ h k
    have hsplit_eq : ∫ p in gratingExtendedCell f Λ h m n, D p = ∑ k ∈ S,
        ∫ p in extStrip f Λ h k, D p := by
      have hU_sub : U ⊆ gratingExtendedCell f Λ h m n := Set.iUnion₂_subset fun _ ↦ extStrip_subset
      have hae : (gratingExtendedCell f Λ h m n : Set E₂) =ᵐ[volume] U := by
        change ∀ᵐ x ∂volume, x ∈ gratingExtendedCell f Λ h m n ↔ x ∈ U
        rw [ae_iff, show {a | ¬(a ∈ gratingExtendedCell f Λ h m n ↔ a ∈ U)} =
            gratingExtendedCell f Λ h m n \ U from by
          ext x; have := @hU_sub x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto]
        exact gratingExtendedCell_diff_union_null hΛ m n
      rw [MeasureTheory.setIntegral_congr_set hae]
      exact MeasureTheory.integral_biUnion_finset S (fun k _ ↦ (isOpen_extStrip hf Λ h
        k).measurableSet) (fun _ _ _ _ hne ↦ disjoint_extStrip hΛ hne) fun _ hk ↦
        ((hD_cont.continuousOn.integrableOn_compact (isBounded_gratingExtendedCell hf Λ h m n
          ).isCompact_closure).mono_set subset_closure).mono_set (extStrip_subset hk)
    have hstrip_le (k : ℤ) (_ : k ∈ S) :
        ∫ p in extStrip f Λ h k, D p ≤ ∫ p in gratingCell f Λ h, D p := by
      let a : E₂ := !₂[(k : ℝ) * Λ, 0]
      have hemb := (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding
      have hint_ind : Integrable ((gratingCell f Λ h).indicator D) volume :=
        (integrable_indicator_iff (isOpen_gratingCell hf Λ h).measurableSet).mpr
          ((hD_cont.continuousOn.integrableOn_compact
            (isBounded_gratingCell hf Λ h).isCompact_closure).mono_set subset_closure)
      rw [((measurePreserving_add_right volume a).setIntegral_preimage_emb hemb D _).symm]
      refine (setIntegral_congr_fun (hemb.measurable (isOpen_extStrip hf Λ h k).measurableSet)
          fun q hq ↦ ?_).trans_le ((setIntegral_le_integral hint_ind (Eventually.of_forall fun q ↦
            indicator_nonneg (fun _ _ ↦ by dsimp [D]; positivity) q)).trans_eq
          (integral_indicator (isOpen_gratingCell hf Λ h).measurableSet))
      change q + a ∈ extStrip f Λ h k at hq; rw [hD_shift k q]
      by_cases hqc : q ∈ gratingCell f Λ h
      · rw [indicator_of_mem hqc]
      · rw [indicator_of_notMem hqc, hD_bot q (by
          by_contra! hlt
          have h0 : (q + a) 0 = q 0 + (k : ℝ) * Λ := by simp [a]
          have h1 : (q + a) 1 = q 1 := by simp [a]
          exact hqc (mem_gratingCell_iff.mpr ⟨by linarith [hq.1, h0], by
            have := hq.2.1; rw [h0] at this; push_cast at this; linarith, hlt, by
            have := hq.2.2.2; rwa [h1] at this⟩))]
    have hcard : (S.card : ℝ) = ((n - m : ℤ) : ℝ) := by
      rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [mul_pow, Real.sq_sqrt (by
      exact_mod_cast (by omega : (0 : ℤ) ≤ n - m)), hw_ext_sq, hw_cell_sq, hsplit_eq]
    exact (Finset.sum_le_sum hstrip_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])

/-- Continuous multi-cell `α`-quasi-periodic Sobolev extension
`H^1_{qp}(Ω_h) →L[ℂ] W^{1,2}(Ω_{h,m,n}^{ext})`. -/
def gratingExtendedL {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) (α : ℝ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ]
      MagneticSchrodinger.ComplexW12 volume (gratingExtendedCellOpens hf Λ h m n) :=
  QuasiPeriodicGratingH1.extendOfSmoothCore hf Λ h α
    (fun φ hφ ↦ ofContDiffExtendedCell hf Λ h m n ((isGratingSmoothCore_iff.mp hφ).1.of_le
      (by simp))) (fun {φ₁ φ₂} _ _ _ ↦ ofContDiffExtendedCell_add hf Λ h m n _ _ _)
    (fun c {_} _ _ ↦ ofContDiffExtendedCell_smul hf Λ h m n c _ _)

private lemma gratingExtendedL_ofSmoothCoreGrating {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {m n : ℤ} (hm : m < n) (α : ℝ) {φ : E₂ → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    gratingExtendedL hf Λ h m n α (ofSmoothCoreGrating hf Λ h α hφ) =
      ofContDiffExtendedCell hf Λ h m n ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)) :=
  QuasiPeriodicGratingH1.extendOfSmoothCore_ofSmoothCoreGrating hf Λ h α _
    (fun {_ _} _ _ _ ↦ ofContDiffExtendedCell_add hf Λ h m n _ _ _)
    (fun c {_} _ _ ↦ ofContDiffExtendedCell_smul hf Λ h m n c _ _)
    ⟨Real.sqrt ((n - m : ℤ) : ℝ), fun ψ hψ ↦ norm_ofContDiffExtendedCell_le hf Λ h hm α ψ hψ⟩ hφ

/-- On the fundamental cell `gratingCell f Λ h`, `gratingExtendedL` agrees a.e. with `u.1`
whenever `m ≤ 0` and `1 ≤ n`. -/
theorem gratingExtendedL_toLp_ae_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {m n : ℤ} (hm : m ≤ 0) (hn : 1 ≤ n) (α : ℝ) (u : QuasiPeriodicGratingH1 hf Λ h α) :
    (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (gratingCell f Λ h)] MagneticSchrodinger.ComplexW12.toLp u.val := by
  have hcell_sub : gratingCell f Λ h ⊆ gratingExtendedCell f Λ h m n := fun p hp ↦ by
    rw [mem_gratingCell_iff] at hp; rw [mem_gratingExtendedCell_iff]
    by_cases hΛ : 0 < Λ
    · exact ⟨(mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) hΛ.le).trans_lt hp.1,
        hp.2.1.trans_le (le_mul_of_one_le_left hΛ.le (by exact_mod_cast hn)), hp.2.2⟩
    · exact False.elim (by linarith [hp.1, hp.2.1])
  have hmeas : volume.restrict (gratingCellOpens hf Λ h : Set E₂) ≤ (1 : ENNReal) • volume.restrict
      (gratingExtendedCellOpens hf Λ h m n : Set E₂) := by
    rw [one_smul, coe_gratingCellOpens, coe_gratingExtendedCellOpens]
    exact Measure.restrict_mono hcell_sub le_rfl
  let resL := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (c := 1) (by simp) hmeas
  have heq : resL (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u)) =
      gratingValL hf Λ h α u := QuasiPeriodicGratingH1.forall_of_smoothCore hf Λ h α (isClosed_eq
    (resL.continuous.comp (MagneticSchrodinger.ComplexW12.toLp.continuous.comp
      (gratingExtendedL hf Λ h m n α).continuous)) (gratingValL hf Λ h α).continuous)
    (fun φ hφ ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (by simp) hmeas _,
        ae_restrict_of_ae_restrict_of_subset (by simpa using hcell_sub)
          (toLp_ofContDiffExtendedCell_ae hf Λ h m n ((isGratingSmoothCore_iff.mp hφ).1.of_le
          (by simp))), toLp_ofSmoothCoreGrating_ae hf Λ h α hφ] with p hres hext hcore
      dsimp only [Function.comp_apply, resL]
      rw [hres, gratingExtendedL_ofSmoothCoreGrating hf Λ h (by omega) α hφ, hext, hcore]) u
  rw [← coe_gratingCellOpens hf Λ h]
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (by simp) hmeas _).symm.trans
    (EventuallyEq.of_eq ((congrArg (fun x : Lp ℂ 2 _ ↦ (x : E₂ → ℂ)) heq).trans
      (by rw [gratingValL_apply])))

/-- On each shifted cell `k ∈ Finset.Ico m n` (`m < n`), `gratingExtendedL` satisfies
`α`-quasi-periodicity a.e. on `gratingCell f Λ h`. -/
theorem gratingExtendedL_toLp_shift_ae {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hf_per : f.Periodic Λ) (hΛ : 0 < Λ) (h : ℝ) {m n : ℤ} (hm : m < n) (α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) {k : ℤ} (hk : k ∈ Finset.Ico m n) :
    (fun p ↦ (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ) (p + !₂[(k : ℝ) * Λ, 0]))
      =ᵐ[volume.restrict (gratingCell f Λ h)]
      fun p ↦ Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        MagneticSchrodinger.ComplexW12.toLp u.val p := by
  let a : E₂ := !₂[(k : ℝ) * Λ, 0]; let T : E₂ → E₂ := fun p ↦ p + a
  let S_k := T '' gratingCell f Λ h
  have hSk_sub : S_k ⊆ gratingExtendedCell f Λ h m n := by
    rintro _ ⟨p, hp, rfl⟩; rw [mem_gratingCell_iff] at hp; simp only [Finset.mem_Ico] at hk
    have hk1 : (m : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
    rw [mem_gratingExtendedCell_iff, show (T p) 0 = p 0 + (k : ℝ) * Λ by simp [T, a],
      show (T p) 1 = p 1 by simp [T, a], periodic_intCast_gbe hf_per]
    exact ⟨by nlinarith [hp.1], by nlinarith [hp.2.1], hp.2.2⟩
  have hmp : MeasurePreserving T (volume.restrict (gratingCellOpens hf Λ h : Set E₂))
      (volume.restrict S_k) := by
    rw [coe_gratingCellOpens]; have h1 := (measurePreserving_add_right volume a).restrict_preimage
      ((Homeomorph.addRight a).isOpenMap _ (isOpen_gratingCell hf Λ h)).measurableSet
    change MeasurePreserving T (volume.restrict ((fun x ↦ x + a) ⁻¹' S_k)) (volume.restrict S_k)
      at h1; rwa [Set.preimage_image_eq _ (add_left_injective a)] at h1
  have hmeas_le : volume.restrict S_k ≤ (1 : ENNReal) • volume.restrict
      (gratingExtendedCellOpens hf Λ h m n : Set E₂) := by
    rw [one_smul, coe_gratingExtendedCellOpens]; exact Measure.restrict_mono hSk_sub le_rfl
  let resL := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (c := 1) (by simp) hmeas_le
  let pullL := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hmp
  let c := Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ))
  have heq : pullL (resL (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u))) =
      c • gratingValL hf Λ h α u :=
    QuasiPeriodicGratingH1.forall_of_smoothCore hf Λ h α (isClosed_eq
      (pullL.continuous.comp (resL.continuous.comp (MagneticSchrodinger.ComplexW12.toLp.continuous
        |>.comp (gratingExtendedL hf Λ h m n α).continuous)))
      ((gratingValL hf Λ h α).continuous.const_smul c)) (fun φ hφ ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (resL (MagneticSchrodinger.ComplexW12.toLp
            (gratingExtendedL hf Λ h m n α (ofSmoothCoreGrating hf Λ h α hφ)))) hmp,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (by simp)
          hmeas_le _), hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset (by
            simpa [coe_gratingExtendedCellOpens] using hSk_sub) (toLp_ofContDiffExtendedCell_ae hf
            Λ h m n ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)))), Lp.coeFn_smul c
          (gratingValL hf Λ h α (ofSmoothCoreGrating hf Λ h α hφ)), toLp_ofSmoothCoreGrating_ae hf
          Λ h α hφ] with p hcomp hres hext hsm hcore
      dsimp only [Function.comp_apply, Pi.smul_apply, pullL, resL]
      rw [Lp.compMeasurePreservingₗᵢ_apply, hcomp, Function.comp_apply, hres,
        gratingExtendedL_ofSmoothCoreGrating hf Λ h hm α hφ, hext, hsm, Pi.smul_apply,
        smul_eq_mul, hcore]; exact quasiPeriodic_int_on_gbe (fun _ _ _ ↦ mem_univ _)
        (fun q _ ↦ (isGratingSmoothCore_iff.mp hφ).2.1 q) k (mem_univ p)) u
  rw [← coe_gratingCellOpens hf Λ h]
  filter_upwards [Lp.coeFn_compMeasurePreserving (resL (MagneticSchrodinger.ComplexW12.toLp
      (gratingExtendedL hf Λ h m n α u))) hmp, hmp.quasiMeasurePreserving.ae
      (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (by simp) hmeas_le _),
    Lp.coeFn_smul c (gratingValL hf Λ h α u)] with p hcomp hres hsm
  have hp_eq := congrFun (congrArg (fun x : Lp ℂ 2 _ ↦ (x : E₂ → ℂ)) heq) p
  dsimp only [pullL, resL] at hp_eq; rw [Lp.compMeasurePreservingₗᵢ_apply, hcomp,
    Function.comp_apply, hres] at hp_eq; rw [hp_eq, hsm, Pi.smul_apply, smul_eq_mul,
    gratingValL_apply]

/-- Any `α`-quasi-periodic field `U` on `gratingSlab f h` agreeing a.e. with `u.1` on
`gratingCell f Λ h` agrees a.e. with `gratingExtendedL ... u` on `gratingExtendedCell f Λ h m n`
(`m < n`). -/
theorem gratingExtendedL_toLp_ae_eq_of_quasiPeriodic {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) {h : ℝ} {m n : ℤ} (hm : m < n) (α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) {U : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hU_qp : ∀ p ∈ gratingSlab f h, U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (gratingExtendedCell f Λ h m n)] U := by
  have hU_qp_int := quasiPeriodic_int_on_gbe (α := α) (S := gratingSlab f h) (fun k p hp ↦ by
    rw [mem_gratingSlab_iff] at hp ⊢; simpa [periodic_intCast_gbe hf_per k (p 0)] using hp) hU_qp
  let S := Finset.Ico m n
  have hstrip_ae (k : ℤ) (hk : k ∈ S) : (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf
      Λ h m n α u) : E₂ → ℂ) =ᵐ[volume.restrict (extStrip f Λ h k)] U := by
    let a : E₂ := !₂[(k : ℝ) * Λ, 0]
    have hmp_inv : MeasurePreserving (fun q ↦ q - a) (volume.restrict (extStrip f Λ h k))
        (volume.restrict (gratingCell f Λ h)) := by
      have hpre : (fun q ↦ q - a) ⁻¹' gratingCell f Λ h = extStrip f Λ h k := by
        ext p; simp only [Set.mem_preimage, extStrip, Set.mem_ofPred_eq, mem_gratingCell_iff,
          show (p - a) 0 = p 0 - (k : ℝ) * Λ by simp [a], show (p - a) 1 = p 1 by simp [a],
          show f (p 0 - (k : ℝ) * Λ) = f (p 0) from by rw [← periodic_intCast_gbe hf_per k
            (p 0 - (k : ℝ) * Λ), sub_add_cancel]]
        exact ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨by linarith, by push_cast; linarith, hc, hd⟩,
          fun ⟨ha, hb, hc, hd⟩ ↦ ⟨by linarith, by push_cast at hb; linarith, hc, hd⟩⟩
      have h1 := (measurePreserving_sub_right volume a).restrict_preimage
        (isOpen_gratingCell hf Λ h).measurableSet; rwa [hpre] at h1
    have hae : (fun p ↦ (MagneticSchrodinger.ComplexW12.toLp (gratingExtendedL hf Λ h m n α u) :
        E₂ → ℂ) (p + a)) =ᵐ[volume.restrict (gratingCell f Λ h)] (fun p ↦ U (p + a)) := by
      filter_upwards [gratingExtendedL_toLp_shift_ae hf hf_per hΛ h hm α u hk, hU_eq,
        ae_restrict_mem (isOpen_gratingCell hf Λ h).measurableSet] with p h1 h2 hc
      rw [h1, ← h2, hU_qp_int k (mem_gratingSlab_iff.mpr (mem_gratingCell_iff.mp hc).2.2)]
    filter_upwards [hmp_inv.quasiMeasurePreserving.ae hae, ae_restrict_mem (isOpen_extStrip hf Λ h
      k).measurableSet] with q hq _; simpa [sub_add_cancel] using hq
  rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_gratingExtendedCell hf Λ h m n).measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (gratingExtendedCell_diff_union_null hΛ m n),
    (Filter.eventually_all_finset S).mpr fun k hk ↦ (ae_restrict_iff' (isOpen_extStrip hf Λ h
      k).measurableSet).mp (hstrip_ae k hk)] with p hp_n hp_s hp_e
  obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.mp (by by_contra h; exact hp_n ⟨hp_e, h⟩ :
    p ∈ ⋃ k ∈ S, extStrip f Λ h k); exact hp_s k hk hpk

/-- Continuous five-cell `α`-quasi-periodic Sobolev extension
`H^1_{qp}(Ω_h) →L[ℂ] W^{1,2}(Ω_h^{(5)})`. -/
def gratingFiveExtendedL {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ]
      MagneticSchrodinger.ComplexW12 volume (gratingFiveCellOpens hf Λ h) :=
  gratingExtendedL hf Λ h (-2) 3 α

/-- On the fundamental cell `gratingCell f Λ h`, `gratingFiveExtendedL` agrees a.e. with `u.1`. -/
theorem gratingFiveExtendedL_toLp_ae_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) :
    (MagneticSchrodinger.ComplexW12.toLp (gratingFiveExtendedL hf Λ h α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (gratingCell f Λ h)] MagneticSchrodinger.ComplexW12.toLp u.val :=
  gratingExtendedL_toLp_ae_gratingCell hf Λ h (by norm_num) (by norm_num) α u

/-- On each shifted cell `k ∈ [-2, 2]`, `gratingFiveExtendedL` satisfies `α`-quasi-periodicity
a.e. on `gratingCell f Λ h`. -/
theorem gratingFiveExtendedL_toLp_shift_ae {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hf_per : f.Periodic Λ) (hΛ : 0 < Λ) (h α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) {k : ℤ} (hk : k ∈ Finset.Icc (-2 : ℤ) 2) :
    (fun p ↦ (MagneticSchrodinger.ComplexW12.toLp (gratingFiveExtendedL hf Λ h α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ) (p + !₂[(k : ℝ) * Λ, 0]))
      =ᵐ[volume.restrict (gratingCell f Λ h)]
      fun p ↦ Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        MagneticSchrodinger.ComplexW12.toLp u.val p :=
  gratingExtendedL_toLp_shift_ae hf hf_per hΛ h (by norm_num) α u
    (Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hk; omega))

/-- Any `α`-quasi-periodic field `U` on `gratingSlab f h` agreeing a.e. with `u.1` on
`gratingCell f Λ h` agrees a.e. with `gratingFiveExtendedL ... u` on `gratingFiveCell f Λ h`. -/
theorem gratingFiveExtendedL_toLp_ae_eq_of_quasiPeriodic {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) (hf_per : f.Periodic Λ) {h : ℝ} (α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) {U : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hU_qp : ∀ p ∈ gratingSlab f h, U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    (MagneticSchrodinger.ComplexW12.toLp (gratingFiveExtendedL hf Λ h α u) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (gratingFiveCell f Λ h)] U :=
  gratingExtendedL_toLp_ae_eq_of_quasiPeriodic hf hΛ hf_per (by norm_num) α u hU_qp hU_eq

/-! ### 3. Shear-Flattened `W^{2,2}` Boundary Regularity -/

private lemma contDiff_gratingShear_aux {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (s : ℝ) : ContDiff ℝ n (fun q : E₂ ↦ !₂[q 0, q 1 + s * f (q 0)]) := by
  rw [show (fun q : E₂ ↦ !₂[q 0, q 1 + s * f (q 0)]) = fun q : E₂ ↦ (q 0) •
      Elasticity.planarBasis 0 + (q 1 + s * f (q 0)) • Elasticity.planarBasis 1 from funext
    fun q ↦ by ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]]
  have h0 : ContDiff ℝ n (fun q : E₂ ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    E₂ →L[ℝ] ℝ).contDiff.add (contDiff_const.mul (hf.comp h0))).smul contDiff_const)

private lemma contDiff_gratingShearFwd {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (gratingShearFwd f) := by
  simpa [gratingShearFwd_def] using contDiff_gratingShear_aux hf 1

private lemma contDiff_gratingShearInv {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (gratingShearInv f) := by
  simpa [gratingShearInv_def, sub_eq_add_neg] using contDiff_gratingShear_aux hf (-1)

private def gratingShearHomeomorph {f : ℝ → ℝ} (_ : Continuous f) : E₂ ≃ₜ E₂ where
  toFun := gratingShearFwd f; invFun := gratingShearInv f
  left_inv := gratingShearInv_gratingShearFwd f; right_inv := gratingShearFwd_gratingShearInv f
  continuous_toFun := by rw [gratingShearFwd_def]; fun_prop
  continuous_invFun := by rw [gratingShearInv_def]; fun_prop

private lemma measurePreserving_gratingShearFwd {f : ℝ → ℝ} (hf : Continuous f) :
    MeasurePreserving (gratingShearFwd f) volume volume := by
  let E : E₂ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving E volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 + f z.1)
  have hSm : Measurable S :=
    measurable_fst.prodMk (measurable_snd.add (hf.measurable.comp measurable_fst))
  have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    ⟨hSm, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply hSm hA, Measure.prod_apply (hSm hA), Measure.prod_apply hA]
      exact lintegral_congr fun x ↦ (measurePreserving_add_right volume (f x)).measure_preimage
        (measurable_prodMk_left hA).nullMeasurableSet⟩
  rw [show gratingShearFwd f = E.symm ∘ S ∘ E from funext fun q ↦ by ext i; fin_cases i <;> rfl]
  exact (he.symm E).comp (hS.comp he)

private lemma flatDomain_preimage_extendedCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    (m n : ℤ) : (gratingFlatDomainOpens hf Λ h m n : Set E₂) =
      gratingShearFwd f ⁻¹' (gratingExtendedCellOpens hf Λ h m n : Set E₂) := by
  ext q; simp only [coe_gratingFlatDomainOpens, coe_gratingExtendedCellOpens, Set.mem_preimage,
    mem_gratingFlatDomain_iff, mem_gratingExtendedCell_iff, gratingShearFwd_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, by linarith, by linarith⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨a, b, by linarith, by linarith⟩⟩

private lemma measurePreserving_gratingShearFwd_restrict {f : ℝ → ℝ} (hf : Continuous f)
    (Λ h : ℝ) (m n : ℤ) : MeasurePreserving (gratingShearFwd f)
      (volume.restrict (gratingFlatDomainOpens hf Λ h m n))
      (volume.restrict (gratingExtendedCellOpens hf Λ h m n)) := by
  have h1 := (measurePreserving_gratingShearFwd hf).restrict_preimage
    (gratingExtendedCellOpens hf Λ h m n).isOpen.measurableSet
  rwa [← flatDomain_preimage_extendedCell hf Λ h m n] at h1

private lemma hasFDerivAt_gratingShearFwd {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q : E₂) :
    HasFDerivAt (gratingShearFwd f) (ContinuousLinearMap.id ℝ E₂ + (deriv f (q 0) •
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ)).smulRight
        (Elasticity.planarBasis 1)) q := by
  rw [show gratingShearFwd f = fun r : E₂ ↦ r + (f (r 0)) • Elasticity.planarBasis 1 from funext
    fun r ↦ by ext i; fin_cases i <;> simp [gratingShearFwd_apply, Elasticity.planarBasis_apply]]
  exact (hasFDerivAt_id q).add (((hf.differentiable one_ne_zero (q 0)).hasDerivAt.comp_hasFDerivAt
    q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ).hasFDerivAt).smul_const _)

private lemma norm_fderiv_gratingShearFwd_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {D : ℝ}
    (hD : 0 ≤ D) (hD_bd : ∀ x : ℝ, |deriv f x| ≤ D) (q : E₂) :
    ‖fderiv ℝ (gratingShearFwd f) q‖ ≤ 1 + D := by
  rw [(hasFDerivAt_gratingShearFwd hf q).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have he1 : ‖Elasticity.planarBasis 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Elasticity.planarBasis_apply]
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_mul, he1, mul_one]
  nlinarith [hD_bd (q 0), abs_nonneg (v 0)]

private lemma adjoint_fderiv_gratingShearFwd_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q v : E₂) :
    (fderiv ℝ (gratingShearFwd f) q).adjoint v = !₂[v 0 + deriv f (q 0) * v 1, v 1] := by
  have hc (j : Fin 2) : ((fderiv ℝ (gratingShearFwd f) q).adjoint v) j =
      ⟪(fderiv ℝ (gratingShearFwd f) q).adjoint v, Elasticity.planarBasis j⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp [Elasticity.planarBasis_apply]
  ext i; fin_cases i <;>
    rw [hc _, ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_gratingShearFwd hf q).fderiv] <;>
    simp [Elasticity.planarBasis_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma matrixBilinearForm_gratingShearMatrix_adjoint {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (q g h : E₂) : TauCeti.PDE.matrixBilinearForm (gratingShearMatrix f q)
      ((fderiv ℝ (gratingShearFwd f) q).adjoint h)
      ((fderiv ℝ (gratingShearFwd f) q).adjoint g) = ⟪h, g⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, adjoint_fderiv_gratingShearFwd_apply hf q h,
    adjoint_fderiv_gratingShearFwd_apply hf q g, PiLp.inner_apply, Fin.sum_univ_two, dotProduct,
    Fin.sum_univ_two]
  simp only [gratingShearMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', RCLike.inner_apply, conj_trivial]; ring

private lemma gradient_eq_zero_of_notMem_tsupport_gbe {ψ : E₂ → ℝ} {p : E₂}
    (hp : p ∉ tsupport ψ) : ∇ ψ p = 0 := by
  rw [← (InnerProductSpace.toDual ℝ E₂).injective.eq_iff, map_zero, toDual_gradient,
    (notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]; simp

private lemma integral_fderiv_eq_zero_of_contDiff_of_hasCompactSupport {F : E₂ → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (v : E₂) : ∫ p : E₂, fderiv ℝ F p v = 0 := by
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hFc.isCompact.exists_contDiff_cutoff isOpen_univ (Set.subset_univ (tsupport F))
  let φ : 𝓓((⊤ : Opens E₂), ℝ) := ⟨χ, hχ, hχc, by simp⟩
  have hibp := ((TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
    ((hF.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
      (⊤ : Opens E₂).isOpen.measurableSet) (fun x _ ↦ hF.differentiable one_ne_zero x)
    ).hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [show ∫ x : E₂, lineDeriv ℝ (φ : E₂ → ℝ) x v • F x = 0 from integral_eq_zero_of_ae
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport F
        · have hev : (φ : E₂ → ℝ) =ᶠ[𝓝 x] 1 := mem_interior_iff_mem_nhds.mp (hχ1 hx)
          simp [((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).lineDeriv_eq_fderiv,
            hev.fderiv_eq]
        · simp [image_eq_zero_of_notMem_tsupport hx]),
    show ∫ x : E₂, (φ : E₂ → ℝ) x • fderiv ℝ F x v = ∫ x : E₂, fderiv ℝ F x v from
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport F
        · dsimp only; rw [show (φ : E₂ → ℝ) x = 1 from interior_subset (hχ1 hx), one_smul]
        · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq])] at hibp; linarith

private lemma ibp_contDiff_pde_extendedCell {f : ℝ → ℝ} {h κ : ℝ} {Ω_ext : Opens E₂}
    (hExt_slab : (Ω_ext : Set E₂) ⊆ gratingSlab f h) {U : E₂ → ℂ}
    (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h)) (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (ℓ : ℂ →L[ℝ] ℝ) {etaExt : E₂ → ℝ} (hη_cd : ContDiff ℝ 2 etaExt)
    (hη_cpt : HasCompactSupport etaExt) (hη_ts : tsupport etaExt ⊆ (Ω_ext : Set E₂)) :
    ∫ p in Ω_ext, ⟪∇ etaExt p, ∇ (fun q ↦ ℓ (U q)) p⟫_ℝ =
      ∫ p in Ω_ext, (κ ^ 2 * ℓ (U p)) * etaExt p := by
  let u_ell : E₂ → ℝ := fun p ↦ ℓ (U p)
  have hu_cd2 : ContDiffOn ℝ 2 u_ell Ω_ext :=
    (ℓ.contDiff.contDiffOn (s := Set.univ)).comp (hU_cd.mono hExt_slab) (fun _ _ ↦ Set.mem_univ _)
  have hfd_u : ContDiffOn ℝ 1 (fderiv ℝ u_ell) Ω_ext := (hu_cd2.fderivWithin
    Ω_ext.isOpen.uniqueDiffOn (by norm_num)).congr fun p hp ↦ (fderivWithin_of_isOpen Ω_ext.isOpen
      hp).symm
  let F : Fin 2 → E₂ → ℝ := fun j p ↦ etaExt p * fderiv ℝ u_ell p (Elasticity.planarBasis j)
  have hF_cd (j : Fin 2) : ContDiff ℝ 1 (F j) := by
    simpa [F, smul_eq_mul] using (hfd_u.clm_apply (contDiffOn_const
      (c := Elasticity.planarBasis j))).contDiff_smul_of_tsupport_subset Ω_ext.isOpen
      (hη_cd.of_le (by norm_num)).contDiffOn hη_ts
  have hF_cpt (j : Fin 2) : HasCompactSupport (F j) := HasCompactSupport.of_support_subset_isCompact
    hη_cpt.isCompact fun p hp ↦ subset_tsupport _ (fun h0 ↦ hp (by simp [F, h0]))
  let g₁ : E₂ → ℝ := fun p ↦ ⟪∇ etaExt p, ∇ u_ell p⟫_ℝ
  let g₂ : E₂ → ℝ := fun p ↦ (κ ^ 2 * u_ell p) * etaExt p
  have h_sum_eq (p : E₂) :
      (∑ j : Fin 2, fderiv ℝ (F j) p (Elasticity.planarBasis j)) = g₁ p - g₂ p := by
    by_cases hp : p ∈ (Ω_ext : Set E₂)
    · have hnhds := Ω_ext.isOpen.mem_nhds hp
      have hc (ψ : E₂ → ℝ) (j : Fin 2) : fderiv ℝ ψ p (Elasticity.planarBasis j) = ∇ ψ p j := by
        rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases j <;> simp [Elasticity.planarBasis_apply]
      have hfd_eq (j : Fin 2) : fderiv ℝ (F j) p (Elasticity.planarBasis j) = fderiv ℝ etaExt p
          (Elasticity.planarBasis j) * fderiv ℝ u_ell p (Elasticity.planarBasis j) +
            etaExt p * ℓ (Elasticity.planarPartial j (Elasticity.planarPartial j U) p) := by
        have hud := (((hfd_u.clm_apply (contDiffOn_const (c := Elasticity.planarBasis j))
          ).differentiableOn one_ne_zero p hp).differentiableAt hnhds).hasFDerivAt
        have hev : (fun q ↦ fderiv ℝ u_ell q (Elasticity.planarBasis j)) =ᶠ[𝓝 p]
            fun q ↦ ℓ (Elasticity.planarPartial j U q) := eventually_of_mem hnhds fun q hq ↦ by
          have hUq := ((hU_cd.mono hExt_slab).differentiableOn (by norm_num) q hq
            ).differentiableAt (Ω_ext.isOpen.mem_nhds hq)
          dsimp only; rw [show u_ell = ℓ ∘ U from rfl,
            (ℓ.hasFDerivAt.comp q hUq.hasFDerivAt).fderiv]; rfl
        have hUj := (((((hU_cd.mono hExt_slab).fderivWithin Ω_ext.isOpen.uniqueDiffOn
          (by norm_num)).congr fun q hq ↦ (fderivWithin_of_isOpen Ω_ext.isOpen hq).symm).clm_apply
          (contDiffOn_const (c := Elasticity.planarBasis j))).differentiableOn one_ne_zero p hp
          ).differentiableAt hnhds
        have hℓj : fderiv ℝ (fun q ↦ ℓ (Elasticity.planarPartial j U q)) p =
            ℓ.comp (fderiv ℝ (Elasticity.planarPartial j U) p) :=
          (ℓ.hasFDerivAt.comp p hUj.hasFDerivAt).fderiv
        rw [show F j = etaExt * fun x ↦ fderiv ℝ u_ell x (Elasticity.planarBasis j) from rfl,
          ((hη_cd.differentiable (by norm_num) p).hasFDerivAt.mul hud).fderiv, add_apply,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hev.fderiv_eq, hℓj,
          ContinuousLinearMap.comp_apply, ← Elasticity.planarPartial_def]; ring
      have hlap_sum : (∑ j : Fin 2, ℓ (Elasticity.planarPartial j
          (Elasticity.planarPartial j U) p)) = -(κ ^ 2 * u_ell p) := by
        rw [Fin.sum_univ_two, ← map_add, ← Elasticity.planarScalarLaplacian_def,
          eq_neg_of_add_eq_zero_left (hU_pde p (hExt_slab hp)), map_neg]
        change -ℓ ((κ ^ 2 : ℝ) • U p) = _; rw [ℓ.map_smul, smul_eq_mul]
      simp only [hfd_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hlap_sum, hc, g₁, g₂,
        PiLp.inner_apply, Fin.sum_univ_two, mul_comm, RCLike.inner_apply, conj_trivial]; ring
    · have h0 := notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hp (hη_ts hts)
      have hFj0 (j : Fin 2) : fderiv ℝ (F j) p = 0 := by
        rw [(by filter_upwards [h0] with q hq; simp [F, hq] : F j =ᶠ[𝓝 p] 0).fderiv_eq]; simp
      simp [hFj0, g₁, g₂, gradient_eq_zero_of_notMem_tsupport_gbe (fun hts ↦ hp (hη_ts hts)),
        h0.eq_of_nhds]
  have hg1_int : Integrable g₁ volume := by
    rw [show g₁ = (tsupport etaExt).indicator g₁ from funext fun p ↦ by
        by_cases hp : p ∈ tsupport etaExt
        · simp [hp]
        · simp [hp, g₁],
      integrable_indicator_iff (isClosed_tsupport etaExt).measurableSet]
    exact ((((hη_cd.of_le (by norm_num)).continuous_gradient one_ne_zero).continuousOn.inner
      ((InnerProductSpace.toDual ℝ E₂).symm.continuous.comp_continuousOn hfd_u.continuousOn)
      ).mono hη_ts).integrableOn_compact hη_cpt.isCompact
  have hg2_int : Integrable g₂ volume := by
    rw [show g₂ = (tsupport etaExt).indicator g₂ from funext fun p ↦ by
        by_cases hp : p ∈ tsupport etaExt <;> simp [hp, g₂, image_eq_zero_of_notMem_tsupport],
      integrable_indicator_iff (isClosed_tsupport etaExt).measurableSet]
    exact (((continuousOn_const.mul hu_cd2.continuousOn).mul
      hη_cd.continuous.continuousOn).mono hη_ts).integrableOn_compact hη_cpt.isCompact
  have hdiv0 : ∫ p : E₂, g₁ p - g₂ p = 0 := by
    rw [show (∫ p : E₂, g₁ p - g₂ p) = ∑ j : Fin 2, ∫ p : E₂, fderiv ℝ (F j) p
        (Elasticity.planarBasis j) from by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ ((hF_cd j).continuous_fderiv one_ne_zero
          |>.clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hF_cpt j).isCompact fun p hp ↦ by
            by_contra hnt
            exact hp (by simp [(notMem_tsupport_iff_eventuallyEq.mp hnt).fderiv_eq]))]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ (h_sum_eq p).symm)]
    exact Finset.sum_eq_zero fun j _ ↦
      integral_fderiv_eq_zero_of_contDiff_of_hasCompactSupport (hF_cd j) (hF_cpt j) _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by simp [
      gradient_eq_zero_of_notMem_tsupport_gbe (fun hts ↦ hp (hη_ts hts))],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by simp [
      image_eq_zero_of_notMem_tsupport (fun hts ↦ hp (hη_ts hts))]]
  linarith [integral_sub hg1_int hg2_int]

private abbrev extDom {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) : Opens E₂ :=
  gratingExtendedCellOpens hf Λ h m n

private abbrev flatDom {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) : Opens E₂ :=
  gratingFlatDomainOpens hf Λ h m n

private abbrev shearBoxDom {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (m n : ℤ) (a b s₀ : ℝ) :
    Opens E₂ := flatDom hf Λ h m n ⊓ gratingShearBoxOpens a b s₀

private lemma shear_energyForm_eq {f : ℝ → ℝ} {Λ h κ : ℝ} {m n : ℤ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) {U : E₂ → ℂ}
    (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h)) (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0) (ℓ : ℂ →L[ℝ] ℝ)
    {w : TauCeti.W1p volume (flatDom hf.continuous Λ h m n) 2}
    (hw_val : TauCeti.W1p.value w =ᵐ[volume.restrict (flatDom hf.continuous Λ h m n)]
      fun q ↦ ℓ (U (gratingShearFwd f q)))
    (hw_grad : TauCeti.W1p.gradient w =ᵐ[volume.restrict (flatDom hf.continuous Λ h m n)]
      fun q ↦ (fderiv ℝ (gratingShearFwd f) q).adjoint
        (∇ (fun p ↦ ℓ (U p)) (gratingShearFwd f q))) :
    ∀ v : TauCeti.W1p0 volume (flatDom hf.continuous Λ h m n) 2,
      TauCeti.PDE.energyFormH1 (gratingShearMatrix f) 0 0 w
        (v : TauCeti.W1p volume (flatDom hf.continuous Λ h m n) 2) =
      ∫ q in flatDom hf.continuous Λ h m n, ((κ ^ 2) • TauCeti.W1p.value w) q *
        TauCeti.W1p.value (v : TauCeti.W1p volume (flatDom hf.continuous Λ h m n) 2) q := by
  let Ω_ext := extDom hf.continuous Λ h m n; let Ω_flat := flatDom hf.continuous Λ h m n
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hUV := flatDomain_preimage_extendedCell hf.continuous Λ h m n
  obtain ⟨_, _, ha⟩ := uniformlyEllipticOn_gratingShearMatrix hΛ hf1 hf_per
  obtain ⟨_, hK⟩ := lipschitzWith_matrixBilinearForm_gratingShearMatrix hΛ hf hf_per
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_continuous (mu := volume)
    (fun q ↦ ha.opNorm_matrixBilinearForm_le (Set.mem_univ q)) hK.continuous Ω_flat
  let f_rhs : Lp ℝ 2 (volume.restrict (Ω_flat : Set E₂)) := (κ ^ 2) • TauCeti.W1p.value w
  have htest (φ : 𝓓(Ω_flat, ℝ)) : TauCeti.PDE.energyFormH1 (gratingShearMatrix f) 0 0 w
        (TauCeti.W1p.ofTestFunctionₗ volume Ω_flat 2 φ) = ∫ q in Ω_flat,
      f_rhs q * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω_flat 2 φ) q := by
    let etaExt : E₂ → ℝ := fun p ↦ (φ : E₂ → ℝ) (gratingShearInv f p)
    have hη_cd : ContDiff ℝ 2 etaExt :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_gratingShearInv hf)
    have hη_supp : Function.support etaExt ⊆ gratingShearFwd f '' tsupport (φ : E₂ → ℝ) :=
      fun p hp ↦ ⟨gratingShearInv f p, subset_tsupport _ hp, gratingShearFwd_gratingShearInv f p⟩
    have hK_cpt :=
      φ.hasCompactSupport.isCompact.image (gratingShearHomeomorph hf.continuous).continuous
    have hchain (q : E₂) : ∇ (φ : E₂ → ℝ) q = (fderiv ℝ (gratingShearFwd f) q).adjoint
        (∇ etaExt (gratingShearFwd f q)) := ext_inner_right ℝ fun v ↦ by
      have hfd : fderiv ℝ (φ : E₂ → ℝ) q =
          (fderiv ℝ etaExt (gratingShearFwd f q)).comp (fderiv ℝ (gratingShearFwd f) q) := by
        rw [show (φ : E₂ → ℝ) = etaExt ∘ gratingShearFwd f from
          funext fun r ↦ by dsimp [etaExt]; rw [gratingShearInv_gratingShearFwd]]
        exact ((hη_cd.differentiable (by norm_num) _).hasFDerivAt.comp q
          ((hasFDerivAt_gratingShearFwd hf1 q).differentiableAt.hasFDerivAt)).fderiv
      rw [inner_gradient_left, hfd, ContinuousLinearMap.comp_apply, ← inner_gradient_left,
        ContinuousLinearMap.adjoint_inner_left]
    have hpull (g : E₂ → ℝ) : ∫ q in Ω_flat, g (gratingShearFwd f q) = ∫ p in Ω_ext, g p := by
      rw [show (Ω_flat : Set E₂) = gratingShearFwd f ⁻¹' (Ω_ext : Set E₂) from hUV]
      exact (measurePreserving_gratingShearFwd hf.continuous).setIntegral_preimage_emb
        (gratingShearHomeomorph hf.continuous).toMeasurableEquiv.measurableEmbedding g _
    have hlhs : TauCeti.PDE.energyFormH1 (gratingShearMatrix f) 0 0 w (TauCeti.W1p.ofTestFunctionₗ
        volume Ω_flat 2 φ) = ∫ p in Ω_ext, ⟪∇ etaExt p, ∇ (fun q ↦ ℓ (U q)) p⟫_ℝ := by
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, ← hpull]; refine integral_congr_ae ?_
      filter_upwards [hw_grad, TauCeti.gradientTestFunctionLp_apply_ae 2 φ] with q hqg hφg
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hφg, hqg, hchain q,
        matrixBilinearForm_gratingShearMatrix_adjoint hf1 q]
    have hrhs : ∫ q in Ω_flat, f_rhs q * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume
        Ω_flat 2 φ) q = ∫ p in Ω_ext, (κ ^ 2 * ℓ (U p)) * etaExt p := by
      rw [← hpull (fun p ↦ (κ ^ 2 * ℓ (U p)) * etaExt p)]; refine integral_congr_ae ?_
      filter_upwards [hw_val, Lp.coeFn_smul (κ ^ 2) (TauCeti.W1p.value w),
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω_flat) (p := 2) φ] with q
        hqw hsm hφv
      rw [hsm, Pi.smul_apply, smul_eq_mul, hqw, hφv]
      dsimp only [etaExt]; rw [gratingShearInv_gratingShearFwd]
    rw [hlhs, hrhs, ibp_contDiff_pde_extendedCell (fun _ hp ↦ mem_gratingSlab_iff.mpr
      (mem_gratingExtendedCell_iff.mp hp).2.2) hU_cd hU_pde ℓ hη_cd
      (HasCompactSupport.of_support_subset_isCompact hK_cpt hη_supp) ((closure_minimal hη_supp
      hK_cpt.isClosed).trans (by
        rintro _ ⟨q, hq, rfl⟩; have hq' := φ.tsupport_subset hq; rw [hUV] at hq'; exact hq'))]
  intro v
  have hrhs_eq (z : TauCeti.W1p volume Ω_flat 2) : ⟪f_rhs, TauCeti.W1p.value z⟫_ℝ =
      ∫ q in Ω_flat, f_rhs q * TauCeti.W1p.value z q := (L2.inner_def _ _).trans
    (integral_congr_ae (Eventually.of_forall fun q ↦ Real.inner_apply _ _))
  have hs_closed : IsClosed {z : TauCeti.W1p volume Ω_flat 2 | TauCeti.PDE.energyFormH1
      (gratingShearMatrix f) 0 0 w z = ∫ q in Ω_flat, f_rhs q * TauCeti.W1p.value z q} := by
    rw [show {z : TauCeti.W1p volume Ω_flat 2 | TauCeti.PDE.energyFormH1 (gratingShearMatrix f)
        0 0 w z = ∫ q in Ω_flat, f_rhs q * TauCeti.W1p.value z q} = {z | TauCeti.PDE.energyFormH1L
        hcoeff w z = ⟪f_rhs, TauCeti.W1p.value z⟫_ℝ} from by
      ext z; simp only [Set.mem_ofPred_eq, TauCeti.PDE.energyFormH1L_apply, hrhs_eq]]
    exact isClosed_eq (TauCeti.PDE.energyFormH1L hcoeff w).continuous
      ((innerSL ℝ f_rhs).continuous.comp TauCeti.W1p.value.continuous)
  exact TauCeti.w1p0Submodule_subset_of_isClosed hs_closed htest v.property

private lemma shear_cutoff_mem_w1p0 {f : ℝ → ℝ} {Λ h s₀ α : ℝ} {m n : ℤ} (hm : m < n)
    (hf : ContDiff ℝ 1 f) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x)
    (u : QuasiPeriodicGratingH1 hf.continuous Λ h α) (ℓ : ℂ →L[ℝ] ℝ)
    (projW : MagneticSchrodinger.ComplexW12 volume (extDom hf.continuous Λ h m n) →L[ℝ]
      TauCeti.W1p volume (extDom hf.continuous Λ h m n) 2)
    (hprojW_ae : ∀ w, TauCeti.W1p.value (projW w) =ᵐ[volume.restrict (extDom hf.continuous Λ h m n)]
      fun p ↦ ℓ (MagneticSchrodinger.ComplexW12.toLp w p))
    (hΦ_loc : LocallyLipschitzOn (flatDom hf.continuous Λ h m n : Set E₂) (gratingShearFwd f))
    {D₁ : ℝ} (hΦ_bd : ∀ q ∈ (flatDom hf.continuous Λ h m n : Set E₂),
      ‖fderiv ℝ (gratingShearFwd f) q‖ ≤ 1 + D₁)
    {ψ : E₂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ {q : E₂ | (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ q 1 < 2 * s₀}) :
    ∃ v : TauCeti.W1p0 volume (flatDom hf.continuous Λ h m n) 2,
      TauCeti.W1p.value (v : TauCeti.W1p volume (flatDom hf.continuous Λ h m n) 2)
        =ᵐ[volume.restrict (flatDom hf.continuous Λ h m n)] fun q ↦ ψ q *
        TauCeti.W1p.value (TauCeti.W1p.compMeasurePreservingL (measurePreserving_gratingShearFwd
          hf.continuous) (flatDomain_preimage_extendedCell hf.continuous Λ h m n) hΦ_loc hΦ_bd
          (projW (gratingExtendedL hf.continuous Λ h m n α u))) q := by
  let Ω_ext := extDom hf.continuous Λ h m n; let Ω_flat := flatDom hf.continuous Λ h m n
  have hΦ_mp := measurePreserving_gratingShearFwd hf.continuous
  have hUV := flatDomain_preimage_extendedCell hf.continuous Λ h m n
  obtain ⟨M, hM, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  let T_ψ := (TauCeti.W1p.contDiffSMulL ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x)).comp
    (((TauCeti.W1p.compMeasurePreservingL hΦ_mp hUV hΦ_loc hΦ_bd).comp projW).comp
      ((gratingExtendedL hf.continuous Λ h m n α).restrictScalars ℝ))
  have hT_eq (v : QuasiPeriodicGratingH1 hf.continuous Λ h α) : T_ψ v = TauCeti.W1p.contDiffSMul ψ
      hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x) (TauCeti.W1p.compMeasurePreservingL hΦ_mp
      hUV hΦ_loc hΦ_bd (projW (gratingExtendedL hf.continuous Λ h m n α v))) :=
    TauCeti.W1p.contDiffSMulL_apply hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x) _
  have hmem : T_ψ u ∈ TauCeti.w1p0Submodule volume Ω_flat 2 := by
    refine QuasiPeriodicGratingH1.forall_of_smoothCore hf.continuous Λ h α
      ((TauCeti.w1p0Submodule volume Ω_flat 2).isClosed.preimage T_ψ.continuous) (fun φ hφ ↦ ?_) u
    obtain ⟨-, -, δ, hδ_pos, hφ_zero⟩ := isGratingSmoothCore_iff.mp hφ
    let wc := projW (gratingExtendedL hf.continuous Λ h m n α
      (ofSmoothCoreGrating hf.continuous Λ h α hφ))
    have h1 : TauCeti.W1p.value wc =ᵐ[volume.restrict Ω_ext] fun p ↦ ℓ (φ p) := by
      refine (hprojW_ae _).trans ?_
      rw [gratingExtendedL_ofSmoothCoreGrating hf.continuous Λ h hm α hφ]
      exact (toLp_ofContDiffExtendedCell_ae hf.continuous Λ h m n
        ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))).mono fun p hp ↦ by
          dsimp only; rw [hp]
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) (hcpt.isCompact.inter_right
        (isClosed_le (continuous_const (y := δ)) (continuous_coord_gbe 1))) (fun q ⟨hq1, hq2⟩ ↦
        (mem_gratingFlatDomain_iff).mpr ⟨(hts hq1).1, (hts hq1).2.1, hδ_pos.trans_le hq2,
          (hts hq1).2.2.trans_le (hhs₀ (q 0))⟩) ?_
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x)
        (TauCeti.W1p.compMeasurePreservingL hΦ_mp hUV hΦ_loc hΦ_bd wc),
      TauCeti.W1p.value_compMeasurePreservingL_ae hΦ_mp hUV hΦ_loc hΦ_bd wc,
      (measurePreserving_gratingShearFwd_restrict hf.continuous Λ h m n).quasiMeasurePreserving.ae
        h1] with q hmul hcmp hp1 hnK
    rw [show TauCeti.W1p.value (T_ψ (ofSmoothCoreGrating hf.continuous Λ h α hφ)) q =
        ψ q * ℓ (φ (gratingShearFwd f q)) by rw [hT_eq, hmul, smul_eq_mul, hcmp, hp1]]
    by_cases hqt : q ∈ tsupport ψ
    · have hlt : q 1 < δ := not_le.mp fun hle ↦ hnK ⟨hqt, hle⟩
      have hφ0 := hφ_zero (gratingShearFwd f q) (by simp [gratingShearFwd_apply]; linarith)
      simp only [gratingShearFwd_apply] at hφ0; simp [hφ0]
    · simp [image_eq_zero_of_notMem_tsupport hqt]
  exact ⟨⟨T_ψ u, hmem⟩, by
    change TauCeti.W1p.value (T_ψ u) =ᵐ[volume.restrict Ω_flat] _; rw [hT_eq]
    exact (TauCeti.W1p.value_contDiffSMul_ae (p := 2) hψ hM (fun x _ ↦ hψM x)
      (fun x _ ↦ hgradM x) _).mono fun q hq ↦ hq.trans (smul_eq_mul _ _)⟩

private lemma exists_wkp2_shear_component {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f)
    (hf_per : f.Periodic Λ) {m n : ℤ} (hm : m < n) {a b : ℝ} (ha : (m : ℝ) * Λ < a)
    (hb : b < (n : ℝ) * Λ) {s₀ : ℝ} (hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x) (α κ : ℝ)
    (u : QuasiPeriodicGratingH1 hf.continuous Λ h α) {U : E₂ → ℂ}
    (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h)) (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingSlab f h, U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p)
    (ℓ : ℂ →L[ℝ] ℝ)
    (projW : MagneticSchrodinger.ComplexW12 volume (extDom hf.continuous Λ h m n) →L[ℝ]
      TauCeti.W1p volume (extDom hf.continuous Λ h m n) 2)
    (hprojW_ae : ∀ w, TauCeti.W1p.value (projW w) =ᵐ[volume.restrict (extDom hf.continuous Λ h m n)]
      fun p ↦ ℓ (MagneticSchrodinger.ComplexW12.toLp w p)) :
    ∃ W : TauCeti.Wkp volume (shearBoxDom hf.continuous Λ h m n a b s₀) 2 2,
      (TauCeti.Wkp.value 2 W =ᵐ[volume.restrict (shearBoxDom hf.continuous Λ h m n a b s₀ : Set E₂)]
        fun q ↦ ℓ (U (gratingShearFwd f q))) ∧
      (∀ (ψ : E₂ → ℝ) (hψ : ContDiff ℝ ∞ ψ), HasCompactSupport ψ →
        tsupport ψ ⊆ gratingShearBox a b s₀ → ∀ {M : ℝ} (hM : 0 ≤ M)
          (hψM : ∀ x ∈ shearBoxDom hf.continuous Λ h m n a b s₀, |ψ x| ≤ M)
          (hgradM : ∀ x ∈ shearBoxDom hf.continuous Λ h m n a b s₀, ‖∇ ψ x‖ ≤ M),
          TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W) ∈
            TauCeti.w1p0Submodule volume (shearBoxDom hf.continuous Λ h m n a b s₀) 2) := by
  let Ω_ext := extDom hf.continuous Λ h m n; let Ω_flat := flatDom hf.continuous Λ h m n
  let V := gratingShearBoxOpens a b s₀
  let H : Opens E₂ := ⟨{q : E₂ | 0 < q 1}, isOpen_lt continuous_const (continuous_coord_gbe 1)⟩
  let U_loc : Opens E₂ := ⟨{q : E₂ | (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ q 1 < 2 * s₀}, by
    rw [show {q : E₂ | (m : ℝ) * Λ < q 0 ∧ q 0 < (n : ℝ) * Λ ∧ q 1 < 2 * s₀} = {q : E₂ | (m : ℝ) *
      Λ < q 0 ∧ q 0 < (n : ℝ) * Λ} ∩ {q : E₂ | q 1 < 2 * s₀} from by ext q; simp [and_assoc]]
    exact (isOpen_coord_Ioo 0 ((m : ℝ) * Λ) ((n : ℝ) * Λ)).inter
      (isOpen_lt (continuous_coord_gbe 1) continuous_const)⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨D₁, hD₁, hD₁_bd⟩ := exists_global_abs_bound_of_periodic hΛ (hf1.continuous_deriv le_rfl)
    (deriv_periodic_gbe hf_per)
  have hΦ_mp := measurePreserving_gratingShearFwd hf.continuous
  have hUV := flatDomain_preimage_extendedCell hf.continuous Λ h m n
  have hmp_res := measurePreserving_gratingShearFwd_restrict hf.continuous Λ h m n
  have hΦ_loc : LocallyLipschitzOn (Ω_flat : Set E₂) (gratingShearFwd f) :=
    (locallyLipschitzOn_univ.mp
      ((contDiff_gratingShearFwd hf1).contDiffOn.locallyLipschitzOn convex_univ)).locallyLipschitzOn
  have hΦ_bd : ∀ q ∈ (Ω_flat : Set E₂), ‖fderiv ℝ (gratingShearFwd f) q‖ ≤ 1 + D₁ :=
    fun q _ ↦ norm_fderiv_gratingShearFwd_le hf1 hD₁ hD₁_bd q
  let w_ext := projW (gratingExtendedL hf.continuous Λ h m n α u)
  let w := TauCeti.W1p.compMeasurePreservingL hΦ_mp hUV hΦ_loc hΦ_bd w_ext
  have hw_ext_val : TauCeti.W1p.value w_ext =ᵐ[volume.restrict Ω_ext] fun p ↦ ℓ (U p) :=
    (hprojW_ae _).trans ((gratingExtendedL_toLp_ae_eq_of_quasiPeriodic hf.continuous hΛ hf_per hm
      α u hU_qp hU_eq).mono fun p hp ↦ by dsimp only; rw [hp])
  have hw_val : TauCeti.W1p.value w =ᵐ[volume.restrict Ω_flat]
      fun q ↦ ℓ (U (gratingShearFwd f q)) :=
    (TauCeti.W1p.value_compMeasurePreservingL_ae hΦ_mp hUV hΦ_loc hΦ_bd w_ext).trans
      (hmp_res.quasiMeasurePreserving.ae hw_ext_val)
  have hw_ext_grad : TauCeti.W1p.gradient w_ext =ᵐ[volume.restrict Ω_ext] ∇ (fun p ↦ ℓ (U p)) := by
    have hu_cd1 : ContDiffOn ℝ 1 (fun p ↦ ℓ (U p)) Ω_ext := (ℓ.contDiff.contDiffOn (s := Set.univ)
      ).comp ((hU_cd.mono fun _ hp ↦ mem_gratingSlab_iff.mpr (mem_gratingExtendedCell_iff.mp
        hp).2.2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (fun _ _ ↦ Set.mem_univ _)
    filter_upwards [((TauCeti.W1p.hasWeakFDerivOn w_ext).congr_ae hw_ext_val).ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu_cd1)] with p hp
    exact ext_inner_right ℝ fun v ↦ by simpa [real_inner_comm] using DFunLike.congr_fun hp v
  have hw_grad : TauCeti.W1p.gradient w =ᵐ[volume.restrict Ω_flat] fun q ↦ (fderiv ℝ
      (gratingShearFwd f) q).adjoint (∇ (fun p ↦ ℓ (U p)) (gratingShearFwd f q)) :=
    (TauCeti.W1p.gradient_compMeasurePreservingL_ae hΦ_mp hUV hΦ_loc hΦ_bd w_ext).trans
      ((hmp_res.quasiMeasurePreserving.ae hw_ext_grad).mono fun q h2 ↦ congrArg _ h2)
  obtain ⟨_, _, ha_ell⟩ := uniformlyEllipticOn_gratingShearMatrix hΛ hf1 hf_per
  obtain ⟨_, hK⟩ := lipschitzWith_matrixBilinearForm_gratingShearMatrix hΛ hf hf_per
  have hcutoff_U : ∀ (ψ : E₂ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (U_loc : Set E₂) →
      ∃ v : TauCeti.W1p0 volume Ω_flat 2, TauCeti.W1p.value (v : TauCeti.W1p volume Ω_flat 2)
        =ᵐ[volume.restrict Ω_flat] fun q ↦ ψ q * TauCeti.W1p.value w q :=
    fun _ hψ hcpt hts ↦
      shear_cutoff_mem_w1p0 hm hf1 hhs₀ u ℓ projW hprojW_ae hΦ_loc hΦ_bd hψ hcpt hts
  have hν : Elasticity.planarBasis 1 ≠ (0 : E₂) := fun h0 ↦ by
    simpa [Elasticity.planarBasis_apply] using congrArg (fun v : E₂ ↦ v 1) h0
  have hH : ∀ q : E₂, q ∈ H ↔ (0 : ℝ) < ⟪q, Elasticity.planarBasis 1⟫_ℝ := fun q ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [H, Elasticity.planarBasis_apply]
  have hΩU : (Ω_flat : Set E₂) ∩ (U_loc : Set E₂) = (H : Set E₂) ∩ (U_loc : Set E₂) := by
    ext q; exact ⟨fun ⟨hq, hU⟩ ↦ ⟨(mem_gratingFlatDomain_iff.mp hq).2.2.1, hU⟩, fun ⟨hq1, hU⟩ ↦
      ⟨(mem_gratingFlatDomain_iff).mpr ⟨hU.1, hU.2.1, hq1, hU.2.2.trans_le (hhs₀ (q 0))⟩, hU⟩⟩
  have hV_cpt : IsCompact (closure (V : Set E₂)) :=
    ((isBounded_box_gbe a b (-s₀) s₀).subset fun q hq ↦ by
      have hq' := (mem_gratingShearBox_iff).mp hq
      exact ⟨hq'.1.le, hq'.2.1.le, hq'.2.2.1.le, hq'.2.2.2.le⟩).isCompact_closure
  have hVU : closure (V : Set E₂) ⊆ (U_loc : Set E₂) := (closure_minimal (fun q hq ↦ by
    rw [coe_gratingShearBoxOpens, mem_gratingShearBox_iff] at hq; exact ⟨⟨hq.1.le, hq.2.1.le⟩,
      ⟨hq.2.2.1.le, hq.2.2.2.le⟩⟩) ((isClosed_Icc (a := a) (b := b).preimage (continuous_coord_gbe
      0)).inter (isClosed_Icc (a := -s₀) (b := s₀).preimage (continuous_coord_gbe 1)))).trans
    fun q ⟨h0, h1⟩ ↦ ⟨ha.trans_le h0.1, h0.2.trans_lt hb, by linarith [h1.2, hs₀]⟩
  obtain ⟨W, hW_lo⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace
    (mu := volume) (Omega := Ω_flat) (H := H) (U := U_loc) (V := V) (a := gratingShearMatrix f)
    (b := 0) (c := 0) (f := (κ ^ 2) • TauCeti.W1p.value w) (u := w) hν hH hΩU
    (ha_ell.mono_set (Set.subset_univ _)) hK.lipschitzOnWith MemLp.zero MemLp.zero
    (shear_energyForm_eq hΛ hf hf_per hU_cd hU_pde ℓ hw_val hw_grad) hcutoff_U hV_cpt hVU
  refine ⟨W, ?_, fun ψ hψ hcpt hts {M} hM hψM hgradM ↦ ?_⟩
  · rw [← TauCeti.Wkp.value_lowerOrder_one, hW_lo]
    exact (TauCeti.W1p.value_restrictL_ae (inf_le_left : Ω_flat ⊓ V ≤ Ω_flat) w).trans
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hw_val)
  · obtain ⟨v, hv⟩ := hcutoff_U ψ hψ hcpt (hts.trans fun q hq ↦ by
      rw [mem_gratingShearBox_iff] at hq
      exact ⟨ha.trans hq.1, hq.2.1.trans hb, by linarith [hq.2.2.2]⟩)
    have hv0 : ∀ᵐ x ∂volume.restrict Ω_flat, x ∉ tsupport ψ → TauCeti.W1p.value
        (v : TauCeti.W1p volume Ω_flat 2) x = 0 := hv.mono fun x hx hnt ↦ by
      rw [hx]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hnt, zero_mul]
    have heq_w : TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W) =
        TauCeti.W1p.restrictL (inf_le_left : Ω_flat ⊓ V ≤ Ω_flat)
          (v : TauCeti.W1p volume Ω_flat 2) := TauCeti.W1p.ext_value <| Lp.ext <| by
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM
          (TauCeti.Wkp.lowerOrder 1 W), TauCeti.W1p.value_restrictL_ae
          (inf_le_left : Ω_flat ⊓ V ≤ Ω_flat) (v : TauCeti.W1p volume Ω_flat 2),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hv,
        TauCeti.W1p.value_restrictL_ae (inf_le_left : Ω_flat ⊓ V ≤ Ω_flat) w] with x h1 h2 h3 h4
      rw [h1]; simp only [hW_lo, h4, h2, h3, smul_eq_mul]
    exact heq_w ▸
      TauCeti.W1p.restrictL_mem_w1p0Submodule_of_isCompact (V :=
          V) hcpt.isCompact hts v.property hv0

/-- **Shear-flattened `W^{2,2}` boundary regularity.** Let `f` be a `C²` `Λ`-periodic profile
with uniform vertical clearance `2 * s₀ ≤ h - f(x)` (`s₀ > 0`, hence `f(x) < h`), let `m < n`
and `mΛ < a`, `b < nΛ`, and let `U` be a `C²` `α`-quasi-periodic Helmholtz solution on
`gratingSlab f h` agreeing a.e. on `gratingCell f Λ h` with `u ∈ H¹_{qp}(Ω_h)`. On
`gratingFlatDomainOpens hf.continuous Λ h m n ⊓ gratingShearBoxOpens a b s₀`, the real and
imaginary parts of `U ∘ gratingShearFwd f` belong to `W^{2,2}` and vanish on `{s = 0}` against
every smooth cutoff supported in `gratingShearBox a b s₀`. -/
theorem exists_wkp2_shear_of_quasiPeriodicGratingH1
    {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ)
    {m n : ℤ} (hm : m < n) {a b : ℝ} (ha : (m : ℝ) * Λ < a) (hb : b < (n : ℝ) * Λ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x)
    (α κ : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : EuclideanSpace ℝ (Fin 2) → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h))
    (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingSlab f h,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    ∃ W_re W_im : TauCeti.Wkp volume
        (gratingFlatDomainOpens hf.continuous Λ h m n ⊓ gratingShearBoxOpens a b s₀) 2 2,
      (TauCeti.Wkp.value 2 W_re =ᵐ[volume.restrict (gratingFlatDomainOpens hf.continuous Λ h m n ⊓
          gratingShearBoxOpens a b s₀ : Set (EuclideanSpace ℝ (Fin 2)))]
        fun q ↦ (U (gratingShearFwd f q)).re) ∧
      (TauCeti.Wkp.value 2 W_im =ᵐ[volume.restrict (gratingFlatDomainOpens hf.continuous Λ h m n ⊓
          gratingShearBoxOpens a b s₀ : Set (EuclideanSpace ℝ (Fin 2)))]
        fun q ↦ (U (gratingShearFwd f q)).im) ∧
      (∀ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiff ℝ ∞ ψ),
        HasCompactSupport ψ → tsupport ψ ⊆ gratingShearBox a b s₀ → ∀ {M : ℝ} (hM : 0 ≤ M)
          (hψM : ∀ x ∈ gratingFlatDomainOpens hf.continuous Λ h m n ⊓
              gratingShearBoxOpens a b s₀, |ψ x| ≤ M)
          (hgradM : ∀ x ∈ gratingFlatDomainOpens hf.continuous Λ h m n ⊓
              gratingShearBoxOpens a b s₀, ‖∇ ψ x‖ ≤ M),
          TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W_re) ∈
            TauCeti.w1p0Submodule volume (gratingFlatDomainOpens hf.continuous Λ h m n ⊓
              gratingShearBoxOpens a b s₀) 2 ∧
          TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W_im) ∈
            TauCeti.w1p0Submodule volume (gratingFlatDomainOpens hf.continuous Λ h m n ⊓
              gratingShearBoxOpens a b s₀) 2) := by
  obtain ⟨W_re, hW_re_val, hW_re_zero⟩ := exists_wkp2_shear_component hΛ hf hf_per hm ha hb hs₀ hhs₀
    α κ u hU_cd hU_pde hU_qp hU_eq Complex.reCLM MagneticSchrodinger.ComplexW12.rePart
    fun w ↦ (MagneticSchrodinger.ComplexW12.toLp_apply_ae w).mono fun p hp ↦ by
      simpa [Complex.reCLM_apply] using (congrArg Complex.re hp).symm
  obtain ⟨W_im, hW_im_val, hW_im_zero⟩ := exists_wkp2_shear_component hΛ hf hf_per hm ha hb hs₀ hhs₀
    α κ u hU_cd hU_pde hU_qp hU_eq Complex.imCLM MagneticSchrodinger.ComplexW12.imPart
    fun w ↦ (MagneticSchrodinger.ComplexW12.toLp_apply_ae w).mono fun p hp ↦ by
      simpa [Complex.imCLM_apply] using (congrArg Complex.im hp).symm
  exact ⟨W_re, W_im, hW_re_val, hW_im_val, fun ψ hψ hcpt hts {M} hM hψM hgradM ↦
    ⟨hW_re_zero ψ hψ hcpt hts hM hψM hgradM, hW_im_zero ψ hψ hcpt hts hM hψM hgradM⟩⟩

/-- **Five-cell / three-cell specialization of shear-flattened `W^{2,2}` boundary regularity** on
`gratingFiveFlatDomainOpens hf.continuous Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀`. -/
theorem exists_wkp2_shear_fiveCell_of_quasiPeriodicGratingH1
    {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x)
    (α κ : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : EuclideanSpace ℝ (Fin 2) → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h))
    (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingSlab f h,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    ∃ W_re W_im : TauCeti.Wkp volume
        (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀) 2 2,
      (TauCeti.Wkp.value 2 W_re =ᵐ[volume.restrict (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
          gratingThreeCellShearBoxOpens Λ s₀ : Set (EuclideanSpace ℝ (Fin 2)))]
        fun q ↦ (U (gratingShearFwd f q)).re) ∧
      (TauCeti.Wkp.value 2 W_im =ᵐ[volume.restrict (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
          gratingThreeCellShearBoxOpens Λ s₀ : Set (EuclideanSpace ℝ (Fin 2)))]
        fun q ↦ (U (gratingShearFwd f q)).im) ∧
      (∀ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiff ℝ ∞ ψ),
        HasCompactSupport ψ → tsupport ψ ⊆ gratingThreeCellShearBox Λ s₀ →
          ∀ {M : ℝ} (hM : 0 ≤ M)
            (hψM : ∀ x ∈ gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
                gratingThreeCellShearBoxOpens Λ s₀, |ψ x| ≤ M)
            (hgradM : ∀ x ∈ gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
                gratingThreeCellShearBoxOpens Λ s₀, ‖∇ ψ x‖ ≤ M),
            TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W_re) ∈
              TauCeti.w1p0Submodule volume (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
                gratingThreeCellShearBoxOpens Λ s₀) 2 ∧
            TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (TauCeti.Wkp.lowerOrder 1 W_im) ∈
              TauCeti.w1p0Submodule volume (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
                gratingThreeCellShearBoxOpens Λ s₀) 2) :=
  exists_wkp2_shear_of_quasiPeriodicGratingH1 hΛ hf hf_per
    (m := -2) (n := 3) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    hs₀ hhs₀ α κ u hU_cd hU_pde hU_qp hU_eq

end PaperLib.PeriodicGrating

end
