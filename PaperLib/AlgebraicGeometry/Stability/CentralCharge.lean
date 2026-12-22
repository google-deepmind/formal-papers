module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Semi-Closed Upper Half-Plane, Bridgeland Phases, Slicings, and Induced t-Structures

Bridgeland's theory of stability conditions on triangulated categories replaces rational slopes by
real phases in `ℍ = {z ∈ ℂ | 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)}` and replaces abelian filtrations by
slicings `P : Slicing C` whose unit intervals `P.sliceIoc φ₀ (φ₀ + 1)` recover hearts of bounded
`t`-structures.

## Main declarations

- `Complex.MemSemiClosedUpperHalfPlane`, `Complex.bridgelandPhase`, `Complex.mumfordCharge`:
  semi-closed upper half-plane `ℍ ⊆ ℂ`, normalized phase `arg(z) / π`, Mumford charge `-d + i r`,
  polar reconstruction, cross-product phase ordering, and phase see-saw equivalences.
- `CategoryTheory.Triangulated.HarderNarasimhanTower`, `CategoryTheory.Triangulated.Slicing`:
  Harder–Narasimhan towers, slicings, interval properties (`Slicing.sliceIoi`, `Slicing.sliceIic`,
  `Slicing.sliceIoc`), Hom-orthogonality, extremal phases (`Slicing.topPhase`, `Slicing.botPhase`),
  extended metric `Slicing.edist`, and phase translation `Slicing.translate`.
- `CategoryTheory.Triangulated.Slicing.tStructure`,
  `CategoryTheory.Triangulated.TStructure.slicingOfBounded`,
  `CategoryTheory.Triangulated.TStructure.boundedSlicing`: `t`-structure induced by a slicing and
  integral slicing induced by a bounded `t`-structure, witnessed on
  `DerivedCategory.Bounded AddCommGrpCat.{0}`.
-/

@[expose] public section

open scoped ENNReal

namespace Complex

/-! ### Semi-closed upper half-plane, Bridgeland phase, and Mumford central charge -/

/-- Bridgeland's semi-closed upper half-plane `ℍ = {z ∈ ℂ | 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)}`. -/
def MemSemiClosedUpperHalfPlane (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)

/-- Definitional expansion of `Complex.MemSemiClosedUpperHalfPlane`. -/
theorem memSemiClosedUpperHalfPlane_def (z : ℂ) :
    z.MemSemiClosedUpperHalfPlane = (0 < z.im ∨ (z.im = 0 ∧ z.re < 0)) := rfl

/-- Characterization of membership in `ℍ`. -/
@[simp, grind =] theorem memSemiClosedUpperHalfPlane_iff {z : ℂ} :
    z.MemSemiClosedUpperHalfPlane ↔ 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) := Iff.rfl

section UpperHalfPlane
variable {z w : ℂ}
/-- Every point of `ℍ` is nonzero. -/
theorem MemSemiClosedUpperHalfPlane.ne_zero (hz : z.MemSemiClosedUpperHalfPlane) : z ≠ 0 := by
  rintro rfl; simp at hz

/-- Every point of `ℍ` has strictly positive norm. -/
theorem MemSemiClosedUpperHalfPlane.norm_pos (hz : z.MemSemiClosedUpperHalfPlane) : 0 < ‖z‖ :=
  norm_pos_iff.mpr hz.ne_zero

/-- `ℍ` is closed under addition. -/
theorem MemSemiClosedUpperHalfPlane.add (hz : z.MemSemiClosedUpperHalfPlane)
    (hw : w.MemSemiClosedUpperHalfPlane) : (z + w).MemSemiClosedUpperHalfPlane := by
  rw [memSemiClosedUpperHalfPlane_iff, add_im, add_re]
  rcases hz with hz | ⟨hz0, hzr⟩ <;> rcases hw with hw | ⟨hw0, hwr⟩ <;>
    first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, by linarith⟩

/-- `ℍ` is closed under multiplication by positive real scalars. -/
theorem MemSemiClosedUpperHalfPlane.ofReal_mul {c : ℝ} (hc : 0 < c)
    (hz : z.MemSemiClosedUpperHalfPlane) : ((c : ℂ) * z).MemSemiClosedUpperHalfPlane := by
  rw [memSemiClosedUpperHalfPlane_iff, re_ofReal_mul, im_ofReal_mul]
  exact hz.elim (fun h ↦ Or.inl (mul_pos hc h))
    fun ⟨h0, hr⟩ ↦ Or.inr ⟨by simp [h0], mul_neg_of_pos_of_neg hc hr⟩
end UpperHalfPlane

/-- Positive witness: `Complex.I` lies in `ℍ`. -/
theorem memSemiClosedUpperHalfPlane_I : Complex.I.MemSemiClosedUpperHalfPlane := by simp

/-- Boundary positive witness: `-1` lies on the negative real ray of `ℍ`. -/
theorem memSemiClosedUpperHalfPlane_neg_one : (-1 : ℂ).MemSemiClosedUpperHalfPlane := by simp

/-- Negative witness: `0` does not belong to `ℍ`. -/
theorem not_memSemiClosedUpperHalfPlane_zero : ¬ (0 : ℂ).MemSemiClosedUpperHalfPlane := by simp

/-- Negative witness: `1` does not belong to `ℍ`. -/
theorem not_memSemiClosedUpperHalfPlane_one : ¬ (1 : ℂ).MemSemiClosedUpperHalfPlane := by simp

/-- The Bridgeland phase `φ(z) = arg(z) / π ∈ (-1, 1]` of a complex number `z`. -/
noncomputable def bridgelandPhase (z : ℂ) : ℝ := z.arg / Real.pi

/-- Definitional expansion of `Complex.bridgelandPhase`. -/
theorem bridgelandPhase_def (z : ℂ) : z.bridgelandPhase = z.arg / Real.pi := rfl

/-- Positive real scaling leaves the Bridgeland phase invariant. -/
theorem bridgelandPhase_ofReal_mul {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z).bridgelandPhase = z.bridgelandPhase := by
  rw [bridgelandPhase, bridgelandPhase, arg_ofReal_mul hc z]

/-- A complex number lies in `ℍ` if and only if its principal argument lies in `(0, π]`. -/
theorem memSemiClosedUpperHalfPlane_iff_arg_mem_Ioc {z : ℂ} :
    z.MemSemiClosedUpperHalfPlane ↔ z.arg ∈ Set.Ioc 0 Real.pi := by
  rw [Set.mem_Ioc, and_iff_left (arg_le_pi z), lt_iff_le_and_ne, ne_comm, arg_nonneg_iff,
    Ne, arg_eq_zero_iff, memSemiClosedUpperHalfPlane_iff]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.le, h.ne']

/-- A complex number lies in `ℍ` if and only if its Bridgeland phase lies in `(0, 1]`. -/
theorem memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc {z : ℂ} :
    z.MemSemiClosedUpperHalfPlane ↔ z.bridgelandPhase ∈ Set.Ioc 0 1 := by
  rw [memSemiClosedUpperHalfPlane_iff_arg_mem_Ioc, Set.mem_Ioc, Set.mem_Ioc, bridgelandPhase,
    div_pos_iff_of_pos_right Real.pi_pos, div_le_one Real.pi_pos]

/-- Polar reconstruction of any complex number from its norm and Bridgeland phase. -/
theorem norm_mul_exp_bridgelandPhase_mul_pi_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((z.bridgelandPhase * Real.pi : ℝ) * Complex.I) = z := by
  rw [bridgelandPhase, div_mul_cancel₀ _ Real.pi_ne_zero, norm_mul_exp_arg_mul_I]

/-- For `m > 0` and `φ ∈ (0, 1]`, `m * exp(φ * π * I)` has Bridgeland phase `φ`. -/
theorem bridgelandPhase_mul_exp_pi_mul_I {m φ : ℝ} (hm : 0 < m) (hφ : φ ∈ Set.Ioc 0 1) :
    ((m : ℂ) * Complex.exp ((φ * Real.pi : ℝ) * Complex.I)).bridgelandPhase = φ := by
  have hθ : φ * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [mul_pos hφ.1 Real.pi_pos, Real.pi_pos],
      by simpa using mul_le_mul_of_nonneg_right hφ.2 Real.pi_pos.le⟩
  rw [bridgelandPhase_ofReal_mul hm, bridgelandPhase, exp_mul_I, arg_cos_add_sin_mul_I hθ,
    mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- For `m > 0` and `φ ∈ (0, 1]`, `m * exp(φ * π * I)` lies in `ℍ`. -/
theorem memSemiClosedUpperHalfPlane_mul_exp_pi_mul_I {m φ : ℝ} (hm : 0 < m)
    (hφ : φ ∈ Set.Ioc 0 1) :
    ((m : ℂ) * Complex.exp ((φ * Real.pi : ℝ) * Complex.I)).MemSemiClosedUpperHalfPlane := by
  rwa [memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc,
    bridgelandPhase_mul_exp_pi_mul_I hm hφ]

private lemma cross_im_re_eq_norm_mul_sin_sub (z w : ℂ) :
    w.im * z.re - z.im * w.re = (‖z‖ * ‖w‖) * Real.sin (w.arg - z.arg) := by
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, ← norm_mul_cos_arg w, ← norm_mul_sin_arg w,
    Real.sin_sub]; ring

section PhaseOrder
variable {z w : ℂ} (hz : z.MemSemiClosedUpperHalfPlane) (hw : w.MemSemiClosedUpperHalfPlane)
include hz hw
/-- Weak phase ordering on `ℍ`: `φ(z) ≤ φ(w) ↔ Im(z) Re(w) ≤ Im(w) Re(z)`. -/
theorem bridgelandPhase_le_iff :
    z.bridgelandPhase ≤ w.bridgelandPhase ↔ z.im * w.re ≤ w.im * z.re := by
  have hza := memSemiClosedUpperHalfPlane_iff_arg_mem_Ioc.mp hz
  have hwa := memSemiClosedUpperHalfPlane_iff_arg_mem_Ioc.mp hw
  rw [bridgelandPhase, bridgelandPhase, div_le_div_iff_of_pos_right Real.pi_pos,
    ← sub_nonneg (a := w.im * z.re), cross_im_re_eq_norm_mul_sin_sub,
    mul_nonneg_iff_of_pos_left (mul_pos hz.norm_pos hw.norm_pos)]
  refine ⟨fun hle ↦ Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle)
      (by linarith [hza.1, hwa.2]), fun hsin ↦ ?_⟩
  by_contra hlt; push Not at hlt
  linarith [Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hlt) (by linarith [hwa.1, hza.2])]

/-- Strict phase ordering on `ℍ`: `φ(z) < φ(w) ↔ Im(z) Re(w) < Im(w) Re(z)`. -/
theorem bridgelandPhase_lt_iff :
    z.bridgelandPhase < w.bridgelandPhase ↔ z.im * w.re < w.im * z.re := by
  rw [← not_le, bridgelandPhase_le_iff hw hz, not_le]

/-- Phase equality on `ℍ`: `φ(z) = φ(w) ↔ Im(z) Re(w) = Im(w) Re(z)`. -/
theorem bridgelandPhase_eq_iff :
    z.bridgelandPhase = w.bridgelandPhase ↔ z.im * w.re = w.im * z.re := by
  rw [le_antisymm_iff, bridgelandPhase_le_iff hz hw, bridgelandPhase_le_iff hw hz,
    ← le_antisymm_iff]
end PhaseOrder

section PhaseSeeSaw
variable {z₁ z₃ : ℂ} (hz₁ : z₁.MemSemiClosedUpperHalfPlane) (hz₃ : z₃.MemSemiClosedUpperHalfPlane)
include hz₁ hz₃
/-- Weak left see-saw law on `ℍ`: `φ(z₁) ≤ φ(z₁ + z₃) ↔ φ(z₁) ≤ φ(z₃)`. -/
theorem bridgelandPhase_le_add_iff :
    z₁.bridgelandPhase ≤ (z₁ + z₃).bridgelandPhase ↔ z₁.bridgelandPhase ≤ z₃.bridgelandPhase := by
  rw [bridgelandPhase_le_iff hz₁ (hz₁.add hz₃), bridgelandPhase_le_iff hz₁ hz₃, add_re, add_im]
  constructor <;> intro <;> linarith

/-- Weak right see-saw law on `ℍ`: `φ(z₁ + z₃) ≤ φ(z₃) ↔ φ(z₁) ≤ φ(z₃)`. -/
theorem bridgelandPhase_add_le_iff :
    (z₁ + z₃).bridgelandPhase ≤ z₃.bridgelandPhase ↔ z₁.bridgelandPhase ≤ z₃.bridgelandPhase := by
  rw [bridgelandPhase_le_iff (hz₁.add hz₃) hz₃, bridgelandPhase_le_iff hz₁ hz₃, add_re, add_im]
  constructor <;> intro <;> linarith

/-- Strict left see-saw law on `ℍ`: `φ(z₁) < φ(z₁ + z₃) ↔ φ(z₁) < φ(z₃)`. -/
theorem bridgelandPhase_lt_add_iff :
    z₁.bridgelandPhase < (z₁ + z₃).bridgelandPhase ↔ z₁.bridgelandPhase < z₃.bridgelandPhase := by
  rw [← not_le, add_comm z₁ z₃, bridgelandPhase_add_le_iff hz₃ hz₁, not_le]

/-- Strict right see-saw law on `ℍ`: `φ(z₁ + z₃) < φ(z₃) ↔ φ(z₁) < φ(z₃)`. -/
theorem bridgelandPhase_add_lt_iff :
    (z₁ + z₃).bridgelandPhase < z₃.bridgelandPhase ↔ z₁.bridgelandPhase < z₃.bridgelandPhase := by
  rw [← not_le, add_comm z₁ z₃, bridgelandPhase_le_add_iff hz₃ hz₁, not_le]

/-- Equality left see-saw law on `ℍ`: `φ(z₁) = φ(z₁ + z₃) ↔ φ(z₁) = φ(z₃)`. -/
theorem bridgelandPhase_eq_add_iff :
    z₁.bridgelandPhase = (z₁ + z₃).bridgelandPhase ↔ z₁.bridgelandPhase = z₃.bridgelandPhase := by
  rw [le_antisymm_iff, bridgelandPhase_le_add_iff hz₁ hz₃, add_comm z₁ z₃,
    bridgelandPhase_add_le_iff hz₃ hz₁, ← le_antisymm_iff]

/-- Equality right see-saw law on `ℍ`: `φ(z₁ + z₃) = φ(z₃) ↔ φ(z₁) = φ(z₃)`. -/
theorem bridgelandPhase_add_eq_iff :
    (z₁ + z₃).bridgelandPhase = z₃.bridgelandPhase ↔ z₁.bridgelandPhase = z₃.bridgelandPhase := by
  rw [le_antisymm_iff, bridgelandPhase_add_le_iff hz₁ hz₃, add_comm z₁ z₃,
    bridgelandPhase_le_add_iff hz₃ hz₁, ← le_antisymm_iff]
end PhaseSeeSaw

/-- The canonical Mumford central charge `Z_Mum(r, d) = -d + i r ∈ ℂ` of `(r, d) ∈ ℕ × ℤ`. -/
def mumfordCharge (r : ℕ) (d : ℤ) : ℂ := -(d : ℂ) + (r : ℂ) * Complex.I

/-- Definitional expansion of `Complex.mumfordCharge`. -/
theorem mumfordCharge_def (r : ℕ) (d : ℤ) :
    mumfordCharge r d = -(d : ℂ) + (r : ℂ) * Complex.I := rfl

/-- The real part of the Mumford central charge `mumfordCharge r d` is `-d`. -/
@[simp, grind =] theorem mumfordCharge_re (r : ℕ) (d : ℤ) : (mumfordCharge r d).re = -d := by
  simp [mumfordCharge]

/-- The imaginary part of the Mumford central charge `mumfordCharge r d` is `r`. -/
@[simp, grind =] theorem mumfordCharge_im (r : ℕ) (d : ℤ) : (mumfordCharge r d).im = r := by
  simp [mumfordCharge]

/-- `mumfordCharge r d` lies in `ℍ` if and only if `0 < r`, or `r = 0` and `0 < d`. -/
theorem memSemiClosedUpperHalfPlane_mumfordCharge_iff {r : ℕ} {d : ℤ} :
    (mumfordCharge r d).MemSemiClosedUpperHalfPlane ↔ 0 < r ∨ (r = 0 ∧ 0 < d) := by simp

/-- Rank-zero objects of positive degree `d > 0` sit at maximal Bridgeland phase `1`. -/
theorem bridgelandPhase_mumfordCharge_zero {d : ℤ} (hd : 0 < d) :
    (mumfordCharge 0 d).bridgelandPhase = 1 := by
  rw [bridgelandPhase, arg_eq_pi_iff.mpr ⟨by simp [hd], by simp⟩, div_self Real.pi_ne_zero]

section MumfordOrder
variable {r₁ r₂ : ℕ} {d₁ d₂ : ℤ}
  (h₁ : (mumfordCharge r₁ d₁).MemSemiClosedUpperHalfPlane)
  (h₂ : (mumfordCharge r₂ d₂).MemSemiClosedUpperHalfPlane)
include h₁ h₂
/-- Weak Bridgeland phase comparison for Mumford charges reduces to `d₁ * r₂ ≤ d₂ * r₁`. -/
theorem bridgelandPhase_mumfordCharge_le_iff :
    (mumfordCharge r₁ d₁).bridgelandPhase ≤ (mumfordCharge r₂ d₂).bridgelandPhase ↔
      d₁ * (r₂ : ℤ) ≤ d₂ * (r₁ : ℤ) := by
  rw [bridgelandPhase_le_iff h₁ h₂, mumfordCharge_re, mumfordCharge_im, mumfordCharge_re,
    mumfordCharge_im, ← Int.cast_le (R := ℝ)]
  push_cast; constructor <;> intro <;> linarith

/-- Strict Bridgeland phase comparison for Mumford charges reduces to `d₁ * r₂ < d₂ * r₁`. -/
theorem bridgelandPhase_mumfordCharge_lt_iff :
    (mumfordCharge r₁ d₁).bridgelandPhase < (mumfordCharge r₂ d₂).bridgelandPhase ↔
      d₁ * (r₂ : ℤ) < d₂ * (r₁ : ℤ) := by
  rw [← not_le, bridgelandPhase_mumfordCharge_le_iff h₂ h₁, not_le]

/-- Equality of Bridgeland phases for Mumford charges reduces to `d₁ * r₂ = d₂ * r₁`. -/
theorem bridgelandPhase_mumfordCharge_eq_iff :
    (mumfordCharge r₁ d₁).bridgelandPhase = (mumfordCharge r₂ d₂).bridgelandPhase ↔
      d₁ * (r₂ : ℤ) = d₂ * (r₁ : ℤ) := by
  rw [le_antisymm_iff, bridgelandPhase_mumfordCharge_le_iff h₁ h₂,
    bridgelandPhase_mumfordCharge_le_iff h₂ h₁, ← le_antisymm_iff]
end MumfordOrder
end Complex

namespace CategoryTheory.Triangulated

open Category Limits Preadditive Pretriangulated ZeroObject

universe v u

section PretriangulatedSlicing
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Harder–Narasimhan triangle towers and Bridgeland slicings -/

/-- A Harder–Narasimhan triangle tower of `E : C` with respect to `slice : ℝ → ObjectProperty C`
is a finite filtration `0 ≅ obj 0 ⟶ obj 1 ⟶ ⋯ ⟶ obj length ≅ E` whose cones `grade i` are nonzero,
satisfy `slice (phase i) (grade i)`, and have strictly decreasing phases. -/
structure HarderNarasimhanTower (slice : ℝ → ObjectProperty C) (E : C) where
  /-- Number of nonzero semistable graded pieces in the tower. -/
  length : ℕ
  /-- Objects `E₀, E₁, …, E_length` forming the tower vertices. -/
  obj : Fin (length + 1) → C
  /-- Semistable graded pieces `A₀, …, A_{length - 1}`. -/
  grade : Fin length → C
  /-- Strictly decreasing real phases `φ₀ > ⋯ > φ_{length - 1}`. -/
  phase : Fin length → ℝ
  /-- The initial object `obj 0` is a zero object. -/
  isZero_zero : IsZero (obj 0)
  /-- Chosen isomorphism identifying `obj (Fin.last length)` with `E`. -/
  isoLast : obj (Fin.last length) ≅ E
  /-- The phases strictly decrease along `Fin length`. -/
  phase_strictAnti : StrictAnti phase
  /-- Each `grade i` belongs to `slice (phase i)`. -/
  grade_mem (i : Fin length) : slice (phase i) (grade i)
  /-- Each `grade i` is nonzero. -/
  not_isZero_grade (i : Fin length) : ¬ IsZero (grade i)
  /-- First morphism `obj i.castSucc ⟶ obj i.succ` of the `i`-th step triangle. -/
  mor₁ (i : Fin length) : obj i.castSucc ⟶ obj i.succ
  /-- Second morphism `obj i.succ ⟶ grade i` of the `i`-th step triangle. -/
  mor₂ (i : Fin length) : obj i.succ ⟶ grade i
  /-- Connecting morphism `grade i ⟶ (obj i.castSucc)⟦1⟧` of the `i`-th step triangle. -/
  mor₃ (i : Fin length) : grade i ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧
  /-- Each step `obj i.castSucc ⟶ obj i.succ ⟶ grade i ⟶ (obj i.castSucc)⟦1⟧` is distinguished. -/
  distinguished (i : Fin length) : Triangle.mk (mor₁ i) (mor₂ i) (mor₃ i) ∈ distTriang C

namespace HarderNarasimhanTower
private noncomputable def ofIsZero (slice : ℝ → ObjectProperty C) {E : C} (hE : IsZero E) :
    HarderNarasimhanTower slice E :=
  { length := 0, obj := fun _ ↦ 0, grade := Fin.elim0, phase := Fin.elim0,
    isZero_zero := Limits.isZero_zero C, isoLast := (Limits.isZero_zero C).iso hE,
    phase_strictAnti := fun i ↦ Fin.elim0 i, grade_mem := fun i ↦ Fin.elim0 i,
    not_isZero_grade := fun i ↦ Fin.elim0 i, mor₁ := fun i ↦ Fin.elim0 i,
    mor₂ := fun i ↦ Fin.elim0 i, mor₃ := fun i ↦ Fin.elim0 i,
    distinguished := fun i ↦ Fin.elim0 i }

private noncomputable def single {slice : ℝ → ObjectProperty C} {E : C} {φ : ℝ}
    (hφ : slice φ E) (hE : ¬ IsZero E) : HarderNarasimhanTower slice E :=
  { length := 1, obj := fun i ↦ if i.val = 0 then 0 else E, grade := fun _ ↦ E, phase := fun _ ↦ φ,
    isZero_zero := Limits.isZero_zero C, isoLast := Iso.refl E, grade_mem := fun _ ↦ hφ,
    phase_strictAnti := fun _ _ hij ↦ by omega, not_isZero_grade := fun _ ↦ hE, mor₁ := fun _ ↦ 0,
    mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E, mor₃ := fun _ ↦ 0,
    distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }

private def ofIso {slice : ℝ → ObjectProperty C} {E E' : C}
    (T : HarderNarasimhanTower slice E) (e : E ≅ E') : HarderNarasimhanTower slice E' :=
  { T with isoLast := T.isoLast ≪≫ e }

private def prefixTower {slice : ℝ → ObjectProperty C} {E : C}
    (T : HarderNarasimhanTower slice E) (k : ℕ) (hk : k ≤ T.length) :
    HarderNarasimhanTower slice (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) :=
  { length := k, obj := fun j ↦ T.obj (Fin.castLE (Nat.succ_le_succ hk) j),
    grade := fun j ↦ T.grade (Fin.castLE hk j), phase := fun j ↦ T.phase (Fin.castLE hk j),
    isZero_zero := T.isZero_zero, isoLast := Iso.refl _,
    phase_strictAnti := fun _ _ hij ↦ T.phase_strictAnti (Fin.mk_lt_mk.mpr hij),
    grade_mem := fun j ↦ T.grade_mem (Fin.castLE hk j),
    not_isZero_grade := fun j ↦ T.not_isZero_grade (Fin.castLE hk j),
    mor₁ := fun j ↦ T.mor₁ (Fin.castLE hk j), mor₂ := fun j ↦ T.mor₂ (Fin.castLE hk j),
    mor₃ := fun j ↦ T.mor₃ (Fin.castLE hk j),
    distinguished := fun j ↦ T.distinguished (Fin.castLE hk j) }

private noncomputable def snoc {slice : ℝ → ObjectProperty C} {E E' A : C}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ}
    (hψ : ∀ i : Fin T.length, ψ < T.phase i) (hA : slice ψ A) (hA0 : ¬ IsZero A)
    {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang C) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : C :=
    if hi : i.val ≤ T.length then T.obj ⟨i.val, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : C :=
    if hi : i.val < T.length then T.grade ⟨i.val, hi⟩ else A
  have hcast_lt {i : Fin (T.length + 1)} (hi : i.val < T.length) :
      objFn i.castSucc = T.obj (⟨i.val, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hsucc_lt {i : Fin (T.length + 1)} (hi : i.val < T.length) :
      objFn i.succ = T.obj (⟨i.val, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hcast_ge {i : Fin (T.length + 1)} (hi : ¬ i.val < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.isLt)).trans (congr_arg T.obj (Fin.ext (by dsimp; omega)))
  have hsucc_ge {i : Fin (T.length + 1)} (hi : ¬ i.val < T.length) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hgrade_lt {i : Fin (T.length + 1)} (hi : i.val < T.length) : gradeFn i =
    T.grade ⟨i.val, hi⟩ :=
    dite_eq_left hi
  have hgrade_ge {i : Fin (T.length + 1)} (hi : ¬ i.val < T.length) : gradeFn i = A :=
    dite_eq_right hi
  { length := T.length + 1, obj := objFn, grade := gradeFn,
    phase := fun i ↦ if hi : i.val < T.length then T.phase ⟨i.val, hi⟩ else ψ,
    isZero_zero := by simpa [objFn] using T.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length))),
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.val < T.length
      · have hi : i.val < T.length := Nat.lt_trans hij hj
        simpa [hi, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · have hi : i.val < T.length := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
        simpa [hi, hj] using hψ ⟨i.val, hi⟩,
    grade_mem := fun i ↦ by dsimp [gradeFn]; split_ifs with hi; exacts [T.grade_mem ⟨i.val, hi⟩,
      hA],
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [T.not_isZero_grade ⟨i.val, hi⟩, hA0],
    mor₁ := fun i ↦ if hi : i.val < T.length then
        eqToHom (hcast_lt hi) ≫ T.mor₁ ⟨i.val, hi⟩ ≫ eqToHom (hsucc_lt hi).symm
      else eqToHom (hcast_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hsucc_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.val < T.length then
        eqToHom (hsucc_lt hi) ≫ T.mor₂ ⟨i.val, hi⟩ ≫ eqToHom (hgrade_lt hi).symm
      else eqToHom (hsucc_ge hi) ≫ v ≫ eqToHom (hgrade_ge hi).symm,
    mor₃ := fun i ↦ if hi : i.val < T.length then
        eqToHom (hgrade_lt hi) ≫ T.mor₃ ⟨i.val, hi⟩ ≫ (eqToHom (hcast_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hgrade_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hcast_ge hi).symm)⟦(1 : ℤ)⟧',
    distinguished := fun i ↦ by
      by_cases hi : i.val < T.length
      · simp only [hi, ↓reduceDIte]
        exact isomorphic_distinguished _ (T.distinguished ⟨i.val, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hcast_lt hi)) (eqToIso (hsucc_lt hi))
            (eqToIso (hgrade_lt hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · simp only [hi, ↓reduceDIte]
        exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hcast_ge hi) ≪≫ T.isoLast) (eqToIso (hsucc_ge hi))
            (eqToIso (hgrade_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp)) }

private lemma isZero_of_length_eq_zero {slice : ℝ → ObjectProperty C} {E : C}
    (T : HarderNarasimhanTower slice E) (h0 : T.length = 0) : IsZero E :=
  ((Fin.ext h0 : Fin.last T.length = 0) ▸ T.isZero_zero).of_iso T.isoLast.symm
end HarderNarasimhanTower

variable (C) in
/-- A Bridgeland slicing `P` on a pretriangulated category `C` assigns to each `φ : ℝ` an
isomorphism-closed, zero-containing object property `P.slice φ` satisfying shift equivariance,
Hom-vanishing from strictly larger phases to smaller phases, and existence of Harder–Narasimhan
triangle towers for all objects. -/
@[ext]
structure Slicing where
  /-- Semistable objects of phase `φ` (together with zero objects). -/
  slice (φ : ℝ) : ObjectProperty C
  /-- Each `slice φ` is closed under isomorphisms. -/
  isClosedUnderIsomorphisms (φ : ℝ) : (slice φ).IsClosedUnderIsomorphisms := by infer_instance
  /-- Each `slice φ` contains zero objects. -/
  containsZero (φ : ℝ) : (slice φ).ContainsZero := by infer_instance
  /-- Shift equivariance: `X⟦n⟧ ∈ P(φ + n) ↔ X ∈ P(φ)`. -/
  slice_shift (n : ℤ) (φ : ℝ) (X : C) : slice (φ + n) (X⟦n⟧) ↔ slice φ X
  /-- Semistable orthogonality: morphisms from higher phase to strictly lower phase vanish. -/
  hom_eq_zero ⦃φ₁ φ₂ : ℝ⦄ (hφ : φ₂ < φ₁) ⦃X Y : C⦄
    (hX : slice φ₁ X) (hY : slice φ₂ Y) (f : X ⟶ Y) : f = 0
  /-- Every object `E : C` admits at least one Harder–Narasimhan triangle tower. -/
  exists_harderNarasimhan (E : C) : Nonempty (HarderNarasimhanTower slice E)

attribute [instance] Slicing.isClosedUnderIsomorphisms Slicing.containsZero

namespace HarderNarasimhanTower
private noncomputable def shift (P : Slicing C) {E : C}
    (T : HarderNarasimhanTower P.slice E) (n : ℤ) : HarderNarasimhanTower P.slice (E⟦n⟧) :=
  { length := T.length, obj := fun i ↦ (T.obj i)⟦n⟧, grade := fun i ↦ (T.grade i)⟦n⟧,
    phase := fun i ↦ T.phase i + n,
    isZero_zero := (CategoryTheory.shiftFunctor C n).map_isZero T.isZero_zero,
    isoLast := (CategoryTheory.shiftFunctor C n).mapIso T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
    grade_mem := fun i ↦ (P.slice_shift n (T.phase i) (T.grade i)).mpr (T.grade_mem i),
    not_isZero_grade := fun i hZ ↦
      T.not_isZero_grade i (((CategoryTheory.shiftFunctor C (-n)).map_isZero hZ).of_iso
        ((shiftEquiv C n).unitIso.app (T.grade i))),
    mor₁ := fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧',
    mor₂ := fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧',
    mor₃ := fun i ↦
      n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app (T.obj i.castSucc),
    distinguished := fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n }

private def translatePhase {slice : ℝ → ObjectProperty C} {E : C}
    (T : HarderNarasimhanTower slice E) (δ : ℝ) :
    HarderNarasimhanTower (fun φ ↦ slice (φ - δ)) E :=
  { length := T.length, obj := T.obj, grade := T.grade, phase := fun i ↦ T.phase i + δ,
    isZero_zero := T.isZero_zero, isoLast := T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
    grade_mem := fun i ↦ by simpa [add_sub_cancel_right] using T.grade_mem i,
    not_isZero_grade := T.not_isZero_grade, mor₁ := T.mor₁, mor₂ := T.mor₂, mor₃ := T.mor₃,
    distinguished := T.distinguished }
end HarderNarasimhanTower

namespace Slicing

/-! ### Phase-interval object properties and interval orthogonality -/

/-- Object property `P(> c)` of objects admitting a Harder–Narasimhan tower with phases `> c`. -/
def sliceIoi (P : Slicing C) (c : ℝ) : ObjectProperty C :=
  fun E ↦ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, c < T.phase i

/-- Definitional expansion of `Slicing.sliceIoi`. -/
theorem sliceIoi_def (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIoi c E = ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, c < T.phase i := rfl

/-- Characterization of membership in `P.sliceIoi c`. -/
theorem mem_sliceIoi_iff (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIoi c E ↔ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, c < T.phase i :=
  Iff.rfl

/-- Object property `P(≤ c)` of objects admitting a Harder–Narasimhan tower with phases `≤ c`. -/
def sliceIic (P : Slicing C) (c : ℝ) : ObjectProperty C :=
  fun E ↦ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i ≤ c

/-- Definitional expansion of `Slicing.sliceIic`. -/
theorem sliceIic_def (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIic c E = ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i ≤ c := rfl

/-- Characterization of membership in `P.sliceIic c`. -/
theorem mem_sliceIic_iff (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIic c E ↔ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i ≤ c :=
  Iff.rfl

/-- `P.sliceIoi c` is closed under isomorphisms. -/
instance (P : Slicing C) (c : ℝ) : (P.sliceIoi c).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨T, hT⟩ ↦ ⟨T.ofIso e, hT⟩⟩

/-- `P.sliceIoi c` contains zero objects. -/
instance (P : Slicing C) (c : ℝ) : (P.sliceIoi c).ContainsZero :=
  ⟨⟨0, Limits.isZero_zero C, HarderNarasimhanTower.ofIsZero P.slice (Limits.isZero_zero C),
    fun i ↦ Fin.elim0 i⟩⟩

/-- `P.sliceIic c` is closed under isomorphisms. -/
instance (P : Slicing C) (c : ℝ) : (P.sliceIic c).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨T, hT⟩ ↦ ⟨T.ofIso e, hT⟩⟩

/-- `P.sliceIic c` contains zero objects. -/
instance (P : Slicing C) (c : ℝ) : (P.sliceIic c).ContainsZero :=
  ⟨⟨0, Limits.isZero_zero C, HarderNarasimhanTower.ofIsZero P.slice (Limits.isZero_zero C),
    fun i ↦ Fin.elim0 i⟩⟩

/-- The half-open interval object property `P((a, b]) = P(> a) ⊓ P(≤ b)`. -/
def sliceIoc (P : Slicing C) (a b : ℝ) : ObjectProperty C := P.sliceIoi a ⊓ P.sliceIic b
  deriving ObjectProperty.IsClosedUnderIsomorphisms, ObjectProperty.ContainsZero

/-- Definitional expansion of `Slicing.sliceIoc`. -/
theorem sliceIoc_def (P : Slicing C) (a b : ℝ) : P.sliceIoc a b = P.sliceIoi a ⊓ P.sliceIic b := rfl

/-- Characterization of membership in `P.sliceIoc a b`. -/
@[simp, grind =] theorem mem_sliceIoc_iff (P : Slicing C) (a b : ℝ) (E : C) :
    P.sliceIoc a b E ↔ P.sliceIoi a E ∧ P.sliceIic b E := Iff.rfl

/-- Every slice `P.slice φ` with `c < φ` is contained in `P.sliceIoi c`. -/
theorem slice_le_sliceIoi (P : Slicing C) {c φ : ℝ} (h : c < φ) : P.slice φ ≤ P.sliceIoi c :=
  fun E hE ↦ by
    by_cases h0 : IsZero E
    exacts [(P.sliceIoi c).prop_of_isZero h0, ⟨HarderNarasimhanTower.single hE h0, fun _ ↦ h⟩]

/-- Every slice `P.slice φ` with `φ ≤ c` is contained in `P.sliceIic c`. -/
theorem slice_le_sliceIic (P : Slicing C) {φ c : ℝ} (h : φ ≤ c) : P.slice φ ≤ P.sliceIic c :=
  fun E hE ↦ by
    by_cases h0 : IsZero E
    exacts [(P.sliceIic c).prop_of_isZero h0, ⟨HarderNarasimhanTower.single hE h0, fun _ ↦ h⟩]

/-- `P.sliceIoi` is antitone in the lower phase threshold. -/
theorem sliceIoi_antitone (P : Slicing C) : Antitone P.sliceIoi :=
  fun _ _ hle _ ⟨T, hT⟩ ↦ ⟨T, fun i ↦ hle.trans_lt (hT i)⟩

/-- `P.sliceIic` is monotone in the upper phase threshold. -/
theorem sliceIic_monotone (P : Slicing C) : Monotone P.sliceIic :=
  fun _ _ hle _ ⟨T, hT⟩ ↦ ⟨T, fun i ↦ (hT i).trans hle⟩

/-- Shift equivariance of `P.sliceIoi`: `X⟦n⟧ ∈ P(> c + n) ↔ X ∈ P(> c)`. -/
theorem sliceIoi_shift_iff (P : Slicing C) (n : ℤ) (c : ℝ) (X : C) :
    P.sliceIoi (c + n) (X⟦n⟧) ↔ P.sliceIoi c X := by
  refine ⟨fun ⟨T, hT⟩ ↦ (P.sliceIoi c).prop_of_iso ((shiftEquiv C n).unitIso.symm.app X)
    ⟨T.shift P (-n), fun i ↦ ?_⟩, fun ⟨T, hT⟩ ↦ ⟨T.shift P n, fun i ↦ ?_⟩⟩
  · have hi := hT i; dsimp [HarderNarasimhanTower.shift]; push_cast; linarith
  · have hi := hT i; dsimp [HarderNarasimhanTower.shift]; linarith

/-- Shift equivariance of `P.sliceIic`: `X⟦n⟧ ∈ P(≤ c + n) ↔ X ∈ P(≤ c)`. -/
theorem sliceIic_shift_iff (P : Slicing C) (n : ℤ) (c : ℝ) (X : C) :
    P.sliceIic (c + n) (X⟦n⟧) ↔ P.sliceIic c X := by
  refine ⟨fun ⟨T, hT⟩ ↦ (P.sliceIic c).prop_of_iso ((shiftEquiv C n).unitIso.symm.app X)
    ⟨T.shift P (-n), fun i ↦ ?_⟩, fun ⟨T, hT⟩ ↦ ⟨T.shift P n, fun i ↦ ?_⟩⟩
  · have hi := hT i; dsimp [HarderNarasimhanTower.shift]; push_cast; linarith
  · have hi := hT i; dsimp [HarderNarasimhanTower.shift]; linarith

private lemma hom_eq_zero_of_slice_of_sliceIic (P : Slicing C) {φ d : ℝ} (hdφ : d < φ)
    {A Y : C} (hA : P.slice φ A) {TY : HarderNarasimhanTower P.slice Y}
    (hTY : ∀ j : Fin TY.length, TY.phase j ≤ d) (f : A ⟶ Y) : f = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ TY.length) (g : A ⟶ TY.obj ⟨k, Nat.lt_succ_of_le hk⟩), g = 0 by
    rw [← cancel_mono TY.isoLast.inv, zero_comp]; exact this TY.length le_rfl (f ≫ TY.isoLast.inv)
  intro k; induction k with
  | zero => intro hk g; exact TY.isZero_zero.eq_of_tgt g 0
  | succ k ih =>
    intro hk g
    obtain ⟨g', rfl⟩ := Triangle.coyoneda_exact₂ _ (TY.distinguished ⟨k, hk⟩) g
      (P.hom_eq_zero (lt_of_le_of_lt (hTY ⟨k, hk⟩) hdφ) hA (TY.grade_mem ⟨k, hk⟩) _)
    rw [ih (Nat.le_of_succ_le hk) g', zero_comp]

/-- Interval Hom-orthogonality: for `d ≤ c`, morphisms from `P(> c)` to `P(≤ d)` vanish. -/
theorem hom_eq_zero_of_sliceIoi_sliceIic (P : Slicing C) {c d : ℝ} (hdc : d ≤ c)
    {X Y : C} (hX : P.sliceIoi c X) (hY : P.sliceIic d Y) (f : X ⟶ Y) : f = 0 := by
  rcases hX with ⟨TX, hTX⟩; rcases hY with ⟨TY, hTY⟩
  suffices ∀ (k : ℕ) (hk : k ≤ TX.length) (g : TX.obj ⟨k, Nat.lt_succ_of_le hk⟩ ⟶ Y), g = 0 by
    rw [← cancel_epi TX.isoLast.hom, comp_zero]; exact this TX.length le_rfl (TX.isoLast.hom ≫ f)
  intro k; induction k with
  | zero => intro hk g; exact TX.isZero_zero.eq_of_src g 0
  | succ k ih =>
    intro hk g
    obtain ⟨g', rfl⟩ := Triangle.yoneda_exact₂ _ (TX.distinguished ⟨k, hk⟩) g
      (ih (Nat.le_of_succ_le hk) _)
    rw [hom_eq_zero_of_slice_of_sliceIic P (lt_of_le_of_lt hdc (hTX ⟨k, hk⟩))
      (TX.grade_mem ⟨k, hk⟩) hTY g', comp_zero]

/-! ### Uniqueness of extremal phases and the extended slicing metric -/

private lemma exists_nonzero_hom_from_first (P : Slicing C) {E : C}
    (T : HarderNarasimhanTower P.slice E) (hm : 0 < T.length) :
    ∃ g : T.obj ⟨1, Nat.succ_lt_succ hm⟩ ⟶ E, g ≠ 0 := by
  have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
  let e₀ : T.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ T.grade ⟨0, hm⟩ := asIso (T.mor₂ ⟨0, hm⟩)
  have hObj₁_mem := (P.slice (T.phase ⟨0, hm⟩)).prop_of_iso e₀.symm (T.grade_mem ⟨0, hm⟩)
  have hObj₁_nz : ¬ IsZero (T.obj ⟨1, Nat.succ_lt_succ hm⟩) :=
    fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)
  have hstep : ∀ (k : ℕ) (hkm : k ≤ T.length), 1 ≤ k →
      ∃ g : T.obj ⟨1, Nat.succ_lt_succ hm⟩ ⟶ T.obj ⟨k, Nat.lt_succ_of_le hkm⟩, g ≠ 0 := by
    intro k; induction k with
    | zero => intro hkm hk1; omega
    | succ k ih =>
      intro hkm hk1; rcases eq_or_lt_of_le hk1 with hkeq | hklt
      · obtain rfl : k = 0 := by omega
        exact ⟨𝟙 _, fun hid ↦ hObj₁_nz ((IsZero.iff_id_eq_zero _).mpr hid)⟩
      · have hk_ge : 1 ≤ k := by omega
        obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hkm) hk_ge
        let idx : Fin T.length := ⟨k, hkm⟩
        refine ⟨g ≫ T.mor₁ idx, fun hzero ↦ ?_⟩
        obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (T.distinguished idx))
          g hzero
        have hanti := T.phase_strictAnti (show (⟨0, hm⟩ : Fin T.length) < idx from hk_ge)
        have hu0 : u = 0 := P.hom_eq_zero (by push_cast; linarith) hObj₁_mem
          ((P.slice_shift (-1 : ℤ) (T.phase idx) (T.grade idx)).mpr (T.grade_mem idx)) u
        rw [hu0, zero_comp] at hu; exact hg hu
  obtain ⟨g, hg⟩ := hstep T.length le_rfl hm
  exact ⟨g ≫ T.isoLast.hom, fun hzero ↦ hg ((cancel_mono T.isoLast.hom).mp (by simpa using hzero))⟩

private lemma exists_nonzero_hom_to_last (P : Slicing C) {E : C}
    (T : HarderNarasimhanTower P.slice E) (hm : 0 < T.length) :
    ∃ p : E ⟶ T.grade ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩, p ≠ 0 := by
  let lastIdx : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
  have hsucc : T.obj (Fin.last T.length) = T.obj lastIdx.succ :=
    congr_arg T.obj (Fin.ext (by dsimp [lastIdx]; omega))
  have hmor₂_nz : T.mor₂ lastIdx ≠ 0 := fun hzero ↦ by
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ (T.distinguished lastIdx)
      (𝟙 (T.grade lastIdx)) (by dsimp; rw [hzero, zero_comp])
    let preT := (T.prefixTower (T.length - 1) (Nat.sub_le _ _)).shift P 1
    have hpre_mem : P.sliceIoi (T.phase lastIdx) ((T.obj lastIdx.castSucc)⟦(1 : ℤ)⟧) :=
      ⟨preT, fun i ↦ by
        have hanti := T.phase_strictAnti
          (show Fin.castLE (Nat.sub_le _ _) i < lastIdx from Fin.mk_lt_mk.mpr i.isLt)
        dsimp [preT, HarderNarasimhanTower.shift, HarderNarasimhanTower.prefixTower]
        push_cast; linarith⟩
    have hv0 := P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hpre_mem
      (P.slice_le_sliceIic le_rfl _ (T.grade_mem lastIdx)) v
    rw [hv0, comp_zero] at hv; exact T.not_isZero_grade lastIdx ((IsZero.iff_id_eq_zero _).mpr hv)
  exact ⟨T.isoLast.inv ≫ eqToHom hsucc ≫ T.mor₂ lastIdx, fun hp ↦
    hmor₂_nz ((cancel_epi (T.isoLast.inv ≫ eqToHom hsucc)).mp (by simpa [assoc] using hp))⟩

/-- A Harder–Narasimhan tower of `E` has positive length if and only if `¬ IsZero E`. -/
theorem tower_length_pos_iff (P : Slicing C) {E : C}
    (T : HarderNarasimhanTower P.slice E) : 0 < T.length ↔ ¬ IsZero E :=
  ⟨fun hm hE ↦ by
      obtain ⟨g, hg⟩ := exists_nonzero_hom_from_first P T hm; exact hg (hE.eq_of_tgt g 0),
    fun hE ↦ Nat.pos_of_ne_zero fun h0 ↦ hE (T.isZero_of_length_eq_zero h0)⟩

private lemma topPhase_le_of_towers (P : Slicing C) {E : C}
    (A B : HarderNarasimhanTower P.slice E) (hE : ¬ IsZero E) :
    A.phase ⟨0, (P.tower_length_pos_iff A).mpr hE⟩ ≤
      B.phase ⟨0, (P.tower_length_pos_iff B).mpr hE⟩ := by
  let hA := (P.tower_length_pos_iff A).mpr hE
  by_contra hlt; push Not at hlt
  obtain ⟨g, hg⟩ := exists_nonzero_hom_from_first P A hA
  have hIso₀ : IsIso (A.mor₂ ⟨0, hA⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (A.distinguished ⟨0, hA⟩)).mp A.isZero_zero
  have hX := P.slice_le_sliceIoi hlt _ ((P.slice (A.phase ⟨0, hA⟩)).prop_of_iso
    (asIso (A.mor₂ ⟨0, hA⟩)).symm (A.grade_mem ⟨0, hA⟩))
  exact hg (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hX
    ⟨B, fun j ↦ B.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))⟩ g)

/-- Any two Harder–Narasimhan towers of a nonzero object `E` share the same initial phase `φ⁺`. -/
theorem topPhase_eq (P : Slicing C) {E : C}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) (hE : ¬ IsZero E) :
    T₁.phase ⟨0, (P.tower_length_pos_iff T₁).mpr hE⟩ =
      T₂.phase ⟨0, (P.tower_length_pos_iff T₂).mpr hE⟩ :=
  le_antisymm (P.topPhase_le_of_towers T₁ T₂ hE) (P.topPhase_le_of_towers T₂ T₁ hE)

private lemma botPhase_le_of_towers (P : Slicing C) {E : C}
    (A B : HarderNarasimhanTower P.slice E) (hE : ¬ IsZero E) :
    B.phase ⟨B.length - 1, Nat.sub_lt ((P.tower_length_pos_iff B).mpr hE) zero_lt_one⟩ ≤
      A.phase ⟨A.length - 1, Nat.sub_lt ((P.tower_length_pos_iff A).mpr hE) zero_lt_one⟩ := by
  let hA := (P.tower_length_pos_iff A).mpr hE
  let lastA : Fin A.length := ⟨A.length - 1, Nat.sub_lt hA zero_lt_one⟩
  by_contra hlt; push Not at hlt
  obtain ⟨p, hp⟩ := exists_nonzero_hom_to_last P A hA
  exact hp (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
    ⟨B, fun j ↦ lt_of_lt_of_le hlt
      (B.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))⟩
    (P.slice_le_sliceIic le_rfl _ (A.grade_mem lastA)) p)

/-- Any two Harder–Narasimhan towers of a nonzero object `E` share the same terminal phase `φ⁻`. -/
theorem botPhase_eq (P : Slicing C) {E : C}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) (hE : ¬ IsZero E) :
    T₁.phase ⟨T₁.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T₁).mpr hE) zero_lt_one⟩ =
      T₂.phase ⟨T₂.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T₂).mpr hE) zero_lt_one⟩ :=
  le_antisymm (P.botPhase_le_of_towers T₂ T₁ hE) (P.botPhase_le_of_towers T₁ T₂ hE)

/-- Canonical maximal (initial) Harder–Narasimhan phase `φ⁺_P(E)` of a nonzero object `E`. -/
noncomputable def topPhase (P : Slicing C) (E : C) (hE : ¬ IsZero E) : ℝ :=
  let T := (P.exists_harderNarasimhan E).some; T.phase ⟨0, (P.tower_length_pos_iff T).mpr hE⟩

/-- Canonical minimal (terminal) Harder–Narasimhan phase `φ⁻_P(E)` of a nonzero object `E`. -/
noncomputable def botPhase (P : Slicing C) (E : C) (hE : ¬ IsZero E) : ℝ :=
  let T := (P.exists_harderNarasimhan E).some
  T.phase ⟨T.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T).mpr hE) zero_lt_one⟩

/-- `P.topPhase E hE` agrees with the initial phase of any Harder–Narasimhan tower of `E`. -/
theorem topPhase_eq_tower_phase (P : Slicing C) {E : C} (hE : ¬ IsZero E)
    (T : HarderNarasimhanTower P.slice E) :
    P.topPhase E hE = T.phase ⟨0, (P.tower_length_pos_iff T).mpr hE⟩ :=
  P.topPhase_eq (P.exists_harderNarasimhan E).some T hE

/-- `P.botPhase E hE` agrees with the terminal phase of any Harder–Narasimhan tower of `E`. -/
theorem botPhase_eq_tower_phase (P : Slicing C) {E : C} (hE : ¬ IsZero E)
    (T : HarderNarasimhanTower P.slice E) :
    P.botPhase E hE =
      T.phase ⟨T.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T).mpr hE) zero_lt_one⟩ :=
  P.botPhase_eq (P.exists_harderNarasimhan E).some T hE

/-- For every nonzero object `E`, `φ⁻_P(E) ≤ φ⁺_P(E)`. -/
theorem botPhase_le_topPhase (P : Slicing C) (E : C) (hE : ¬ IsZero E) :
    P.botPhase E hE ≤ P.topPhase E hE :=
  (P.exists_harderNarasimhan E).some.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- A nonzero object `E` belonging to `P.slice φ` has `φ⁺_P(E) = φ`. -/
theorem topPhase_eq_of_slice (P : Slicing C) {E : C} (hE : ¬ IsZero E) {φ : ℝ}
    (hφ : P.slice φ E) : P.topPhase E hE = φ :=
  P.topPhase_eq_tower_phase hE (HarderNarasimhanTower.single hφ hE)

/-- A nonzero object `E` belonging to `P.slice φ` has `φ⁻_P(E) = φ`. -/
theorem botPhase_eq_of_slice (P : Slicing C) {E : C} (hE : ¬ IsZero E) {φ : ℝ}
    (hφ : P.slice φ E) : P.botPhase E hE = φ :=
  P.botPhase_eq_tower_phase hE (HarderNarasimhanTower.single hφ hE)

/-- For a nonzero object `E`, `φ⁻_P(E) = φ⁺_P(E) ↔ E ∈ P.slice (φ⁺_P(E))`. -/
theorem botPhase_eq_topPhase_iff (P : Slicing C) (E : C) (hE : ¬ IsZero E) :
    P.botPhase E hE = P.topPhase E hE ↔ P.slice (P.topPhase E hE) E := by
  refine ⟨fun heq ↦ ?_, fun hmem ↦ (P.botPhase_eq_of_slice hE hmem).trans
    (P.topPhase_eq_of_slice hE hmem).symm⟩
  let T := (P.exists_harderNarasimhan E).some
  have hm : 0 < T.length := (P.tower_length_pos_iff T).mpr hE
  have hval : T.length - 1 = 0 := congr_arg Fin.val (T.phase_strictAnti.injective heq)
  have hlen1 : T.length = 1 := by omega
  have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
  let e : T.grade ⟨0, hm⟩ ≅ E := (asIso (T.mor₂ ⟨0, hm⟩)).symm ≪≫
    eqToIso (congr_arg T.obj (Fin.ext hlen1.symm : ⟨1, _⟩ = Fin.last T.length)) ≪≫ T.isoLast
  exact (P.slice (P.topPhase E hE)).prop_of_iso e (T.grade_mem ⟨0, hm⟩)

/-- Bridgeland's extended metric distance `d(P, Q) ∈ [0, ∞]` between two slicings `P, Q` of `C`. -/
noncomputable def edist (P Q : Slicing C) : ℝ≥0∞ :=
  ⨆ (E : C) (hE : ¬ IsZero E),
    ENNReal.ofReal (max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE|)

/-- Definitional expansion of `Slicing.edist`. -/
theorem edist_def (P Q : Slicing C) : P.edist Q = ⨆ (E : C) (hE : ¬ IsZero E),
    ENNReal.ofReal
      (max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE|) := rfl

private noncomputable abbrev phaseDiff (P Q : Slicing C) (E : C) (hE : ¬ IsZero E) : ℝ≥0∞ :=
  ENNReal.ofReal (max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE|)

/-- Reflexivity of `Slicing.edist`. -/
@[simp, grind =] theorem edist_self (P : Slicing C) : P.edist P = 0 := by simp [edist]

/-- Symmetry of the extended slicing metric `Slicing.edist`. -/
theorem edist_comm (P Q : Slicing C) : P.edist Q = Q.edist P := by simp only [edist, abs_sub_comm]

/-- Triangle inequality for the extended slicing metric `Slicing.edist`. -/
theorem edist_triangle (P Q R : Slicing C) : P.edist R ≤ P.edist Q + Q.edist R := by
  rw [edist]; refine iSup₂_le fun E hE ↦ ?_
  have hmax : max |P.topPhase E hE - R.topPhase E hE| |P.botPhase E hE - R.botPhase E hE| ≤
      max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE| +
        max |Q.topPhase E hE - R.topPhase E hE| |Q.botPhase E hE - R.botPhase E hE| :=
    max_le ((abs_sub_le _ (Q.topPhase E hE) _).trans (add_le_add (le_max_left _ _)
      (le_max_left _ _))) ((abs_sub_le _ (Q.botPhase E hE) _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))
  refine (ENNReal.ofReal_le_ofReal hmax).trans ?_
  rw [ENNReal.ofReal_add (le_trans (abs_nonneg _) (le_max_left _ _))
    (le_trans (abs_nonneg _) (le_max_left _ _))]
  exact add_le_add (le_iSup₂ (f := phaseDiff P Q) E hE) (le_iSup₂ (f := phaseDiff Q R) E hE)

private lemma slice_le_of_edist_eq_zero {P Q : Slicing C} (h0 : P.edist Q = 0) (φ : ℝ) :
    P.slice φ ≤ Q.slice φ := fun E hP ↦ by
  by_cases hE : IsZero E
  · exact (Q.slice φ).prop_of_isZero hE
  · have hle : phaseDiff P Q E hE ≤ P.edist Q := le_iSup₂ (f := phaseDiff P Q) E hE
    have hmax := ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp (h0 ▸ hle))
    have htop : P.topPhase E hE = Q.topPhase E hE :=
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hmax))
    have hbot : P.botPhase E hE = Q.botPhase E hE :=
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hmax))
    have hQtop : Q.topPhase E hE = φ := htop.symm.trans (P.topPhase_eq_of_slice hE hP)
    have hQbot : Q.botPhase E hE = φ := hbot.symm.trans (P.botPhase_eq_of_slice hE hP)
    exact hQtop ▸ (Q.botPhase_eq_topPhase_iff E hE).mp (hQbot.trans hQtop.symm)

/-- Separation of the extended slicing metric: `P.edist Q = 0 ↔ P = Q`. -/
@[simp, grind =] theorem edist_eq_zero_iff {P Q : Slicing C} : P.edist Q = 0 ↔ P = Q :=
  ⟨fun h0 ↦ Slicing.ext (funext fun φ ↦ le_antisymm (slice_le_of_edist_eq_zero h0 φ)
    (slice_le_of_edist_eq_zero (P.edist_comm Q ▸ h0) φ)), fun h ↦ h ▸ P.edist_self⟩

/-- Translate a slicing `P` by `δ : ℝ`, setting `(P.translate δ).slice φ = P.slice (φ - δ)`. -/
def translate (P : Slicing C) (δ : ℝ) : Slicing C where
  slice φ := P.slice (φ - δ)
  slice_shift n φ X := by
    rw [show φ + (n : ℝ) - δ = φ - δ + (n : ℝ) by ring]; exact P.slice_shift n (φ - δ) X
  hom_eq_zero _ _ hφ _ _ hX hY f := P.hom_eq_zero (sub_lt_sub_right hφ δ) hX hY f
  exists_harderNarasimhan E := by exact ⟨(P.exists_harderNarasimhan E).some.translatePhase δ⟩

/-- The `φ`-slice of `P.translate δ` is `P.slice (φ - δ)`. -/
@[simp, grind =] theorem translate_slice (P : Slicing C) (δ φ : ℝ) :
    (P.translate δ).slice φ = P.slice (φ - δ) := rfl

/-- Translating a slicing by `0` leaves it unchanged. -/
@[simp, grind =] theorem translate_zero (P : Slicing C) : P.translate 0 = P := by ext φ E; simp

/-- Successive phase translations of a slicing add their shifts. -/
@[simp, grind =] theorem translate_translate (P : Slicing C) (δ₁ δ₂ : ℝ) :
    (P.translate δ₁).translate δ₂ = P.translate (δ₁ + δ₂) := by ext φ E; simp [sub_sub, add_comm]

/-- Translating a slicing by `δ` shifts `topPhase` by `+ δ`. -/
@[simp, grind =] theorem topPhase_translate (P : Slicing C) (δ : ℝ) (E : C) (hE : ¬ IsZero E) :
    (P.translate δ).topPhase E hE = P.topPhase E hE + δ :=
  (P.translate δ).topPhase_eq_tower_phase hE ((P.exists_harderNarasimhan E).some.translatePhase δ)

/-- Translating a slicing by `δ` shifts `botPhase` by `+ δ`. -/
@[simp, grind =] theorem botPhase_translate (P : Slicing C) (δ : ℝ) (E : C) (hE : ¬ IsZero E) :
    (P.translate δ).botPhase E hE = P.botPhase E hE + δ :=
  (P.translate δ).botPhase_eq_tower_phase hE ((P.exists_harderNarasimhan E).some.translatePhase δ)

/-- Whenever `C` contains a nonzero object, `(P.translate δ).edist P = ENNReal.ofReal |δ|`. -/
theorem edist_translate_self (P : Slicing C) (δ : ℝ) (hC : ∃ X : C, ¬ IsZero X) :
    (P.translate δ).edist P = ENNReal.ofReal |δ| := by
  rcases hC with ⟨X₀, hX₀⟩
  refine le_antisymm (by rw [edist]; refine iSup₂_le fun E hE ↦ ?_; simp) ?_
  have hle : phaseDiff (P.translate δ) P X₀ hX₀ ≤ (P.translate δ).edist P :=
    le_iSup₂ (f := phaseDiff (P.translate δ) P) X₀ hX₀
  simpa [phaseDiff] using hle

end Slicing

namespace TStructure
/-- Integral phase slice family attached to `t`, placing `t.le n ⊓ t.ge n` at phase `1 - n`. -/
def heartShiftSlice (t : TStructure C) (φ : ℝ) : ObjectProperty C :=
  fun X ↦ IsZero X ∨ ∃ n : ℤ, φ = 1 - (n : ℝ) ∧ t.le n X ∧ t.ge n X

/-- Definitional expansion of `TStructure.heartShiftSlice`. -/
theorem heartShiftSlice_def (t : TStructure C) (φ : ℝ) (X : C) :
    t.heartShiftSlice φ X = (IsZero X ∨ ∃ n : ℤ, φ = 1 - (n : ℝ) ∧ t.le n X ∧ t.ge n X) := rfl

/-- `t.heartShiftSlice φ` is closed under isomorphisms. -/
instance (t : TStructure C) (φ : ℝ) : (t.heartShiftSlice φ).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ h.elim (fun h0 ↦ Or.inl (h0.of_iso e.symm))
    fun ⟨n, hφ, hle, hge⟩ ↦ Or.inr ⟨n, hφ, (t.le n).prop_of_iso e hle, (t.ge n).prop_of_iso e hge⟩⟩

/-- `t.heartShiftSlice φ` contains zero objects. -/
instance (t : TStructure C) (φ : ℝ) : (t.heartShiftSlice φ).ContainsZero :=
  ⟨⟨0, Limits.isZero_zero C, Or.inl (Limits.isZero_zero C)⟩⟩
end TStructure

/-! ### Bounded t-structures induced by slicings and integral slicings from bounded t-structures -/

section IsTriangulated
variable [IsTriangulated C]

/-- Octahedral splitting of a Harder–Narasimhan tower `T` of `A` at any index `k ≤ T.length`. -/
theorem HarderNarasimhanTower.exists_split_triangle {slice : ℝ → ObjectProperty C} {A : C}
    (T : HarderNarasimhanTower slice A) (k : ℕ) (hk : k ≤ T.length) :
    ∃ (Q : C) (f : T.obj ⟨k, Nat.lt_succ_of_le hk⟩ ⟶ A) (g : A ⟶ Q)
      (h : Q ⟶ (T.obj ⟨k, Nat.lt_succ_of_le hk⟩)⟦(1 : ℤ)⟧)
      (TQ : HarderNarasimhanTower slice Q) (hlen : TQ.length = T.length - k),
      Triangle.mk f g h ∈ distTriang C ∧
        ∀ r : Fin TQ.length, TQ.phase r = T.phase ⟨k + r.val, by omega⟩ := by
  let Xk := T.obj ⟨k, Nat.lt_succ_of_le hk⟩
  have hstep : ∀ (j : ℕ) (hjm : j ≤ T.length), k ≤ j →
      ∃ (Q : C) (f : Xk ⟶ T.obj ⟨j, Nat.lt_succ_of_le hjm⟩)
        (g : T.obj ⟨j, Nat.lt_succ_of_le hjm⟩ ⟶ Q) (h : Q ⟶ Xk⟦(1 : ℤ)⟧)
        (TQ : HarderNarasimhanTower slice Q) (hlen : TQ.length = j - k),
        Triangle.mk f g h ∈ distTriang C ∧
          ∀ r : Fin TQ.length, TQ.phase r = T.phase ⟨k + r.val, by omega⟩ := by
    intro j; induction j with
    | zero =>
      intro hjm hjk; obtain rfl : k = 0 := by omega
      exact ⟨0, 𝟙 Xk, 0, 0, HarderNarasimhanTower.ofIsZero slice (Limits.isZero_zero C), rfl,
        contractible_distinguished Xk, fun r ↦ Fin.elim0 r⟩
    | succ j ih =>
      intro hjm hjk; rcases eq_or_lt_of_le hjk with rfl | hklt
      · exact ⟨0, 𝟙 Xk, 0, 0, HarderNarasimhanTower.ofIsZero slice (Limits.isZero_zero C),
          (Nat.sub_self _).symm, contractible_distinguished Xk, fun r ↦ Fin.elim0 r⟩
      · obtain ⟨Qj, fj, _, _, TQj, hlen, hΔ₁₂, hph⟩ := ih (Nat.le_of_succ_le hjm) (by omega)
        let jFin : Fin T.length := ⟨j, hjm⟩
        obtain ⟨Q', g', h', hΔ₁₃⟩ := distinguished_cocone_triangle (fj ≫ T.mor₁ jFin)
        let H := Triangulated.someOctahedron rfl hΔ₁₂ (T.distinguished jFin) hΔ₁₃
        have hψ : ∀ r : Fin TQj.length, T.phase jFin < TQj.phase r := fun r ↦ by
          rw [hph r]; exact T.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
        let TQ' := TQj.snoc hψ (T.grade_mem jFin) (T.not_isZero_grade jFin) H.mem
        have hlen' : TQ'.length = j + 1 - k := by dsimp [TQ', HarderNarasimhanTower.snoc]; omega
        refine ⟨Q', fj ≫ T.mor₁ jFin, g', h', TQ', hlen', hΔ₁₃, fun r ↦ ?_⟩
        by_cases hr : r.val < TQj.length
        · simpa [TQ', HarderNarasimhanTower.snoc, hr] using hph ⟨r.val, hr⟩
        · dsimp [TQ', HarderNarasimhanTower.snoc]; rw [dite_eq_right hr]
          exact congr_arg T.phase (Fin.ext (by dsimp [jFin]; omega))
  obtain ⟨Q, f, g, h, TQ, hlen, hΔ, hph⟩ := hstep T.length le_rfl hk
  exact ⟨Q, f ≫ T.isoLast.hom, T.isoLast.inv ≫ g, h, TQ, hlen, isomorphic_distinguished _ hΔ _
    (Triangle.isoMk _ _ (Iso.refl _) T.isoLast.symm (Iso.refl _) (by simp) (by simp) (by simp)),
    hph⟩

private lemma exists_cutoff_of_strictAnti {m : ℕ} (p : Fin m → ℝ) (hp : StrictAnti p) (φ₀ : ℝ) :
    ∃ k ≤ m, (∀ i : Fin m, i.val < k → φ₀ < p i) ∧ (∀ i : Fin m, k ≤ i.val → p i ≤ φ₀) := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    by_cases hlast : φ₀ < p (Fin.last m)
    · exact ⟨m + 1, le_rfl, fun i ↦ imp_intro (hlast.trans_le (hp.antitone (Fin.le_last i))),
        fun i hi ↦ by omega⟩
    · push Not at hlast
      obtain ⟨k, hkm, hgt, hle⟩ := ih (fun i ↦ p i.castSucc)
        (fun _ _ hij ↦ hp (Fin.castSucc_lt_castSucc_iff.mpr hij))
      refine ⟨k, Nat.le_succ_of_le hkm, fun i hi ↦ hgt ⟨i.val, by omega⟩ hi, fun i hi ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;> [exact hle i' hi; exact hlast]

namespace Slicing
/-- The `t`-structure `(P(> φ₀ - n), P(≤ φ₀ + 1 - n))` induced by a slicing `P` at `φ₀ : ℝ`. -/
noncomputable def tStructure (P : Slicing C) (φ₀ : ℝ) : TStructure C where
  le n := P.sliceIoi (φ₀ - n)
  ge n := P.sliceIic (φ₀ + 1 - n)
  le_shift n a n' h X hX := by
    have : (a : ℝ) + (n' : ℝ) = (n : ℝ) := mod_cast h
    rwa [show φ₀ - (n' : ℝ) = φ₀ - (n : ℝ) + (a : ℝ) by linarith, P.sliceIoi_shift_iff]
  ge_shift n a n' h X hX := by
    have : (a : ℝ) + (n' : ℝ) = (n : ℝ) := mod_cast h
    rwa [show φ₀ + 1 - (n' : ℝ) = φ₀ + 1 - (n : ℝ) + (a : ℝ) by linarith, P.sliceIic_shift_iff]
  zero' {_ _} f hX hY := P.hom_eq_zero_of_sliceIoi_sliceIic (by norm_num) hX hY f
  le_zero_le := P.sliceIoi_antitone (by norm_num)
  ge_one_le := P.sliceIic_monotone (by norm_num)
  exists_triangle_zero_one A := by
    let T := (P.exists_harderNarasimhan A).some
    obtain ⟨k, hk, hgt, hle⟩ := exists_cutoff_of_strictAnti T.phase T.phase_strictAnti φ₀
    obtain ⟨Q, f, g, h, TQ, hlen, hΔ, hph⟩ := T.exists_split_triangle k hk
    refine ⟨_, Q, ⟨T.prefixTower k hk, fun i ↦ ?_⟩, ⟨TQ, fun r ↦ ?_⟩, f, g, h, hΔ⟩
    · simpa [HarderNarasimhanTower.prefixTower] using hgt (Fin.castLE hk i) i.isLt
    · rw [hph r]; simpa using hle ⟨k + r.val, by omega⟩ (Nat.le_add_right k r.val)

/-- Degree-`n` `≤`-part of `P.tStructure φ₀`. -/
@[simp, grind =] theorem tStructure_le (P : Slicing C) (φ₀ : ℝ) (n : ℤ) :
    (P.tStructure φ₀).le n = P.sliceIoi (φ₀ - n) := rfl

/-- Degree-`n` `≥`-part of `P.tStructure φ₀`. -/
@[simp, grind =] theorem tStructure_ge (P : Slicing C) (φ₀ : ℝ) (n : ℤ) :
    (P.tStructure φ₀).ge n = P.sliceIic (φ₀ + 1 - n) := rfl

/-- The heart of `P.tStructure φ₀` coincides with `P.sliceIoc φ₀ (φ₀ + 1)`. -/
@[simp, grind =] theorem tStructure_heart (P : Slicing C) (φ₀ : ℝ) :
    (P.tStructure φ₀).heart = P.sliceIoc φ₀ (φ₀ + 1) := by ext X; simp [TStructure.heart, sliceIoc]
end Slicing

namespace TStructure
/-- Integral Bridgeland slicing induced by a bounded `t`-structure on a triangulated category. -/
noncomputable def slicingOfBounded (t : TStructure C)
    (hBounded : ∀ E : C, ∃ a b : ℤ, t.IsGE E a ∧ t.IsLE E b) : Slicing C where
  slice := t.heartShiftSlice
  slice_shift m φ X := by
    constructor
    · rintro (h0 | ⟨n', hφ, hle, hge⟩)
      · exact Or.inl (((CategoryTheory.shiftFunctor C (-m)).map_isZero h0).of_iso
          ((shiftEquiv C m).unitIso.app X))
      · have : t.IsLE (X⟦m⟧) n' := ⟨hle⟩; have : t.IsGE (X⟦m⟧) n' := ⟨hge⟩
        exact Or.inr ⟨m + n', by push_cast; linarith,
          (t.isLE_of_shift X (m + n') m n' rfl).le, (t.isGE_of_shift X (m + n') m n' rfl).ge⟩
    · rintro (h0 | ⟨n, rfl, hle, hge⟩)
      · exact Or.inl ((CategoryTheory.shiftFunctor C m).map_isZero h0)
      · exact Or.inr ⟨n - m, by push_cast; ring, t.le_shift n m (n - m) (by lia) X hle,
          t.ge_shift n m (n - m) (by lia) X hge⟩
  hom_eq_zero φ₁ φ₂ hφ X Y hX hY f := by
    rcases hX with hX0 | ⟨n₁, rfl, hXle, _⟩; · exact hX0.eq_of_src f 0
    rcases hY with hY0 | ⟨n₂, rfl, _, hYge⟩; · exact hY0.eq_of_tgt f 0
    exact t.zero_of_isLE_of_isGE f n₁ n₂ (Int.cast_lt (R := ℝ).mp (by linarith)) ⟨hXle⟩ ⟨hYge⟩
  exists_harderNarasimhan E := by
    suffices ∀ (k : ℕ) (X : C) (a b : ℤ) [t.IsGE X a] [t.IsLE X b], (b + 1 - a).toNat ≤ k →
        ∃ T : HarderNarasimhanTower t.heartShiftSlice X,
          ∀ i : Fin T.length, 1 - (b : ℝ) ≤ T.phase i by
      obtain ⟨a, b, ha, hb⟩ := hBounded E
      exact ⟨(@this (b + 1 - a).toNat E a b ha hb le_rfl).choose⟩
    intro k; induction k with
    | zero =>
      intro X a b hge hle hk
      exact ⟨HarderNarasimhanTower.ofIsZero t.heartShiftSlice (t.isZero X b a (by omega)),
        fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro X a b hge hle hk; by_cases hba : b < a
      · exact ⟨HarderNarasimhanTower.ofIsZero t.heartShiftSlice (t.isZero X b a hba),
          fun i ↦ Fin.elim0 i⟩
      · obtain ⟨T', hT'⟩ := ih ((t.truncLT b).obj X) a (b - 1) (by omega)
        have hΔ := t.triangleLTGE_distinguished b X
        by_cases hA0 : IsZero ((t.truncGE b).obj X)
        · have hIso : IsIso ((t.truncLTι b).app X) := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hA0
          refine ⟨T'.ofIso (asIso ((t.truncLTι b).app X)), fun i ↦ ?_⟩
          have hi := hT' i; push_cast at hi; dsimp [HarderNarasimhanTower.ofIso]; linarith
        · have hψ : ∀ i : Fin T'.length, 1 - (b : ℝ) < T'.phase i := fun i ↦ by
            have hi := hT' i; push_cast at hi; linarith
          refine ⟨T'.snoc hψ (Or.inr ⟨b, rfl, (inferInstance : t.IsLE _ b).le,
            (inferInstance : t.IsGE _ b).ge⟩) hA0 hΔ, fun i ↦ ?_⟩
          by_cases hi : i.val < T'.length
          · simpa [HarderNarasimhanTower.snoc, hi] using (hψ ⟨i.val, hi⟩).le
          · dsimp [HarderNarasimhanTower.snoc]; rw [dite_eq_right hi]

/-- The `φ`-slice of `t.slicingOfBounded hBounded` is `t.heartShiftSlice φ`. -/
@[simp, grind =] theorem slicingOfBounded_slice (t : TStructure C)
    (hBounded : ∀ E : C, ∃ a b : ℤ, t.IsGE E a ∧ t.IsLE E b) (φ : ℝ) :
    (t.slicingOfBounded hBounded).slice φ = t.heartShiftSlice φ := rfl

/-- Canonical Bridgeland slicing induced by `t` on `t.bounded.FullSubcategory`. -/
noncomputable def boundedSlicing (t : TStructure C) : Slicing t.bounded.FullSubcategory :=
  t.onBounded.slicingOfBounded fun X ↦ by
    rcases X.property with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, (t.bounded.tStructure_isGE_iff t X a).mpr ha,
      (t.bounded.tStructure_isLE_iff t X b).mpr hb⟩
end TStructure
end IsTriangulated
end PretriangulatedSlicing

/-! ### Authentic nontrivial witnesses on `DerivedCategory.Bounded AddCommGrpCat.{0}` -/

section ConcreteWitness
attribute [local instance] HasDerivedCategory.standard

/-- Canonical integral Bridgeland slicing on `DerivedCategory.Bounded AddCommGrpCat.{0}`. -/
noncomputable def boundedDerivedAddCommGrpSlicing :
    Slicing (DerivedCategory.Bounded AddCommGrpCat.{0}) :=
  (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})).boundedSlicing

/-- The group `ℤ` placed in degree `0` inside `DerivedCategory.Bounded AddCommGrpCat.{0}`. -/
noncomputable def boundedDerivedIntObj : DerivedCategory.Bounded AddCommGrpCat.{0} :=
  ⟨(DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of ℤ),
    ⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

/-- `boundedDerivedIntObj` (`ℤ[0]`) is nonzero in `DerivedCategory.Bounded AddCommGrpCat.{0}`. -/
theorem not_isZero_boundedDerivedIntObj : ¬ IsZero boundedDerivedIntObj := fun hZ ↦ by
  have hZZ := IsZero.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0) (AddCommGrpCat.of ℤ)
    (DerivedCategory.Bounded.ι.map_isZero hZ)
  exact one_ne_zero
    (ConcreteCategory.congr_hom (hZZ.eq_of_src (𝟙 (AddCommGrpCat.of ℤ)) 0) (1 : ℤ))

/-- Positive slice witness: `boundedDerivedIntObj` lies in slice `1` of
`boundedDerivedAddCommGrpSlicing`. -/
theorem boundedDerivedAddCommGrpSlicing_slice_one_intObj :
    boundedDerivedAddCommGrpSlicing.slice 1 boundedDerivedIntObj := by
  refine Or.inr ⟨0, by norm_num, ?_, ?_⟩ <;> dsimp [boundedDerivedIntObj, ObjectProperty.tStructure]
  exacts [((DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})).le_iff_isLE _ 0).mpr
    inferInstance, ((DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})).ge_iff_isGE _ 0).mpr
    inferInstance]

/-- Negative slice witness: `boundedDerivedIntObj` is not in slice `0` of
`boundedDerivedAddCommGrpSlicing`. -/
theorem not_boundedDerivedAddCommGrpSlicing_slice_zero_intObj :
    ¬ boundedDerivedAddCommGrpSlicing.slice 0 boundedDerivedIntObj := fun h0 ↦ by
  have h1 := boundedDerivedAddCommGrpSlicing.topPhase_eq_of_slice not_isZero_boundedDerivedIntObj
    boundedDerivedAddCommGrpSlicing_slice_one_intObj
  have h2 := boundedDerivedAddCommGrpSlicing.topPhase_eq_of_slice not_isZero_boundedDerivedIntObj h0
  linarith

/-- Concrete non-vacuity witness: `(boundedDerivedAddCommGrpSlicing.translate 1).edist ... = 1`. -/
theorem edist_translate_one_boundedDerivedAddCommGrpSlicing :
    (boundedDerivedAddCommGrpSlicing.translate 1).edist boundedDerivedAddCommGrpSlicing = 1 := by
  rw [boundedDerivedAddCommGrpSlicing.edist_translate_self 1
    ⟨boundedDerivedIntObj, not_isZero_boundedDerivedIntObj⟩]; simp

end ConcreteWitness
end CategoryTheory.Triangulated
