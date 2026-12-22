module

public import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extended Positive Cone of a Von Neumann Algebra

This module develops Haagerup's extended positive cone `VonNeumannAlgebra.ExtendedPositive N` of
a concrete von Neumann algebra `N : VonNeumannAlgebra H`, consisting of lower semicontinuous,
additive, and $\mathbb{R}_{\ge 0}$-homogeneous functionals `NormalPositiveFunctional N → ℝ≥0∞`.

## Main declarations

* `VonNeumannAlgebra.ExtendedPositive`: the extended positive cone $\widehat{N}_+$ of `N`,
  equipped with `FunLike`, `@[ext]`, `Zero`, `Add`, `AddCommMonoid`, `SMul ℝ≥0`, `Module ℝ≥0`,
  and pointwise `PartialOrder`.
* `VonNeumannAlgebra.ExtendedPositive.directedSup`,
  `VonNeumannAlgebra.ExtendedPositive.isLUB_directedSup`: monotone directed suprema in
  `ExtendedPositive N`, computed pointwise on normal positive functionals.
* `VonNeumannAlgebra.ExtendedPositive.ofNonneg`: canonical embedding of the positive cone `N₊`
  into `ExtendedPositive N`.
* `VonNeumannAlgebra.ExtendedPositive.conj`: conjugation action `ω ↦ h (ω.conj b)` of `b : N`
  on `ExtendedPositive N`.

## References

* David P. Blecher, Ikhan Choi, *A solution to Haagerup's problem: Normality of weights is
  commutatively determined*, arXiv:2610.35774 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

universe u

section ExtendedPositiveSection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An element of Haagerup's extended positive cone $\widehat{N}_+$ of a concrete von Neumann
algebra `N : VonNeumannAlgebra H`: a lower semicontinuous, additive,
$\mathbb{R}_{\ge 0}$-homogeneous map `NormalPositiveFunctional N → ℝ≥0∞`. -/
structure ExtendedPositive (N : VonNeumannAlgebra H) where
  /-- The underlying `ℝ≥0∞`-valued map on normal positive functionals. -/
  toFun : NormalPositiveFunctional N → ℝ≥0∞
  /-- Vanishing at the zero functional. -/
  map_zero' : toFun 0 = 0
  /-- Additivity on normal positive functionals. -/
  map_add' : ∀ ω₁ ω₂ : NormalPositiveFunctional N, toFun (ω₁ + ω₂) = toFun ω₁ + toFun ω₂
  /-- Positive homogeneity with respect to `ℝ≥0`. -/
  map_smul' : ∀ (r : ℝ≥0) (ω : NormalPositiveFunctional N),
    toFun (r • ω) = (r : ℝ≥0∞) * toFun ω
  /-- Lower semicontinuity with respect to the norm-induced topology on
  `NormalPositiveFunctional N`. -/
  lowerSemicontinuous' : LowerSemicontinuous toFun

namespace ExtendedPositive

variable {N : VonNeumannAlgebra H}

instance : FunLike (ExtendedPositive N) (NormalPositiveFunctional N) ℝ≥0∞ where
  coe h := h.toFun
  coe_injective h₁ h₂ h := by cases h₁; cases h₂; congr

/-- Extensionality for elements of the extended positive cone. -/
@[ext]
theorem ext {h₁ h₂ : ExtendedPositive N} (h : ∀ ω : NormalPositiveFunctional N, h₁ ω = h₂ ω) :
    h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- Every element of `ExtendedPositive N` maps `0` to `0`. -/
@[simp, grind =]
theorem apply_zero (h : ExtendedPositive N) : h 0 = 0 := h.map_zero'

/-- Additivity of evaluation in `ExtendedPositive N`. -/
@[simp, grind =]
theorem apply_add (h : ExtendedPositive N) (ω₁ ω₂ : NormalPositiveFunctional N) :
    h (ω₁ + ω₂) = h ω₁ + h ω₂ := h.map_add' ω₁ ω₂

/-- Positive homogeneity of evaluation in `ExtendedPositive N`. -/
@[simp, grind =]
theorem apply_smul (h : ExtendedPositive N) (r : ℝ≥0) (ω : NormalPositiveFunctional N) :
    h (r • ω) = (r : ℝ≥0∞) * h ω := h.map_smul' r ω

/-- Every element of `ExtendedPositive N` is lower semicontinuous. -/
theorem lowerSemicontinuous (h : ExtendedPositive N) : LowerSemicontinuous h :=
  h.lowerSemicontinuous'

/-- Evaluation of an extended positive element is monotone in the normal positive functional. -/
theorem apply_mono (h : ExtendedPositive N) {ω₁ ω₂ : NormalPositiveFunctional N}
    (hle : ω₁ ≤ ω₂) : h ω₁ ≤ h ω₂ := by
  rw [← NormalPositiveFunctional.add_subOfLe hle, h.apply_add]
  exact le_self_add

noncomputable instance : Zero (ExtendedPositive N) where
  zero :=
    { toFun := 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ (zero_add 0).symm
      map_smul' := fun _ _ ↦ (mul_zero _).symm
      lowerSemicontinuous' := lowerSemicontinuous_const }

/-- Evaluation of `0` in `ExtendedPositive N`. -/
@[simp, grind =]
theorem zero_apply (ω : NormalPositiveFunctional N) : (0 : ExtendedPositive N) ω = 0 := rfl

noncomputable instance : Add (ExtendedPositive N) where
  add h₁ h₂ :=
    { toFun := fun ω ↦ h₁ ω + h₂ ω
      map_zero' := by simp
      map_add' := fun ω₁ ω₂ ↦ by simp [add_left_comm, add_assoc]
      map_smul' := fun r ω ↦ by simp [mul_add]
      lowerSemicontinuous' := h₁.lowerSemicontinuous.add h₂.lowerSemicontinuous }

/-- Evaluation of a sum in `ExtendedPositive N`. -/
@[simp, grind =]
theorem add_apply (h₁ h₂ : ExtendedPositive N) (ω : NormalPositiveFunctional N) :
    (h₁ + h₂) ω = h₁ ω + h₂ ω := rfl

noncomputable instance : SMul ℝ≥0 (ExtendedPositive N) where
  smul r h :=
    { toFun := fun ω ↦ (r : ℝ≥0∞) * h ω
      map_zero' := by simp
      map_add' := fun ω₁ ω₂ ↦ by simp [mul_add]
      map_smul' := fun s ω ↦ by simp [mul_left_comm]
      lowerSemicontinuous' :=
        (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
          h.lowerSemicontinuous fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab zero_le }

/-- Evaluation of an `ℝ≥0`-scalar multiple in `ExtendedPositive N`. -/
@[simp, grind =]
theorem smul_apply (r : ℝ≥0) (h : ExtendedPositive N) (ω : NormalPositiveFunctional N) :
    (r • h) ω = (r : ℝ≥0∞) * h ω := rfl

noncomputable instance : SMul ℕ (ExtendedPositive N) where
  smul n h := (n : ℝ≥0) • h

/-- Evaluation of a natural-number multiple in `ExtendedPositive N`. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (h : ExtendedPositive N) (ω : NormalPositiveFunctional N) :
    (n • h) ω = (n : ℝ≥0∞) * h ω := by
  change ((n : ℝ≥0) : ℝ≥0∞) * h ω = (n : ℝ≥0∞) * h ω
  rw [ENNReal.coe_natCast]

noncomputable instance : AddCommMonoid (ExtendedPositive N) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul n h := n • h
  nsmul_zero _ := ext fun _ ↦ by simp
  nsmul_succ n h := ext fun ω ↦ by simp [Nat.cast_succ, add_mul]
  add_comm _ _ := ext fun _ ↦ add_comm _ _

noncomputable instance : Module ℝ≥0 (ExtendedPositive N) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance instPartialOrder : PartialOrder (ExtendedPositive N) where
  le h₁ h₂ := ∀ ω : NormalPositiveFunctional N, h₁ ω ≤ h₂ ω
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ ω := (h₁₂ ω).trans (h₂₃ ω)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun ω ↦ le_antisymm (h₁₂ ω) (h₂₁ ω)

/-- Definitional unfolding of the partial order on `ExtendedPositive N`. -/
theorem le_def (h₁ h₂ : ExtendedPositive N) :
    (h₁ ≤ h₂) = ∀ ω : NormalPositiveFunctional N, h₁ ω ≤ h₂ ω := rfl

/-- Pointwise characterization of the partial order on `ExtendedPositive N`. -/
@[simp, grind =]
theorem le_iff {h₁ h₂ : ExtendedPositive N} :
    h₁ ≤ h₂ ↔ ∀ ω : NormalPositiveFunctional N, h₁ ω ≤ h₂ ω := Iff.rfl

/-- Pointwise supremum of a nonempty monotone directed net in `ExtendedPositive N`. -/
noncomputable def directedSup {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (h : ι → ExtendedPositive N) (hmono : Monotone h) : ExtendedPositive N where
  toFun ω := ⨆ i : ι, h i ω
  map_zero' := by simp
  map_add' ω₁ ω₂ := by
    simp_rw [apply_add]
    exact (ENNReal.iSup_add_iSup fun i j ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      exact ⟨k, add_le_add (hmono hik ω₁) (hmono hjk ω₂)⟩).symm
  map_smul' r ω := by simp [ENNReal.mul_iSup]
  lowerSemicontinuous' := lowerSemicontinuous_iSup fun i ↦ (h i).lowerSemicontinuous

/-- Definitional unfolding of `ExtendedPositive.directedSup`. -/
theorem directedSup_def {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (h : ι → ExtendedPositive N) (hmono : Monotone h) (ω : NormalPositiveFunctional N) :
    directedSup h hmono ω = ⨆ i : ι, h i ω := by rfl

/-- Pointwise evaluation formula for `ExtendedPositive.directedSup`. -/
@[simp, grind =]
theorem directedSup_apply {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (h : ι → ExtendedPositive N) (hmono : Monotone h) (ω : NormalPositiveFunctional N) :
    directedSup h hmono ω = ⨆ i : ι, h i ω := by rfl

/-- `directedSup h hmono` is the least upper bound of `Set.range h` in `ExtendedPositive N`. -/
theorem isLUB_directedSup {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (h : ι → ExtendedPositive N) (hmono : Monotone h) :
    IsLUB (Set.range h) (directedSup h hmono) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ ω; exact le_iSup (fun j ↦ h j ω) i
  · intro u hu ω; exact iSup_le fun i ↦ hu ⟨i, rfl⟩ ω

/-- Pointwise supremum of a nonempty upward-directed subset of `ExtendedPositive N`. -/
noncomputable def directedSetSup {S : Set (ExtendedPositive N)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) : ExtendedPositive N :=
  let _ : Nonempty ↥S := hne.coe_sort
  let _ : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  directedSup (Subtype.val : ↥S → ExtendedPositive N) fun _ _ hab ↦ hab

/-- Pointwise evaluation formula for `ExtendedPositive.directedSetSup`. -/
@[simp, grind =]
theorem directedSetSup_apply {S : Set (ExtendedPositive N)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (ω : NormalPositiveFunctional N) :
    directedSetSup hne hdir ω = ⨆ h : ↥S, h.val ω := by
  let _ : Nonempty ↥S := hne.coe_sort
  let _ : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  rfl

/-- `directedSetSup hne hdir` is the least upper bound of `S` in `ExtendedPositive N`. -/
theorem isLUB_directedSetSup {S : Set (ExtendedPositive N)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) : IsLUB S (directedSetSup hne hdir) := by
  let _ : Nonempty ↥S := hne.coe_sort
  let _ : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  simpa [directedSetSup, Subtype.range_coe] using
    isLUB_directedSup (Subtype.val : ↥S → ExtendedPositive N) fun _ _ hab ↦ hab

/-- Canonical embedding of a positive operator `y ∈ N₊` into `ExtendedPositive N`, given by
`ω ↦ ENNReal.ofReal (ω y).re`. -/
noncomputable def ofNonneg (y : N) (hy : 0 ≤ y) : ExtendedPositive N where
  toFun ω := ENNReal.ofReal (ω y).re
  map_zero' := by simp
  map_add' ω₁ ω₂ := by
    simp only [NormalPositiveFunctional.add_apply, Complex.add_re]
    exact ENNReal.ofReal_add (ω₁.re_apply_nonneg hy) (ω₂.re_apply_nonneg hy)
  map_smul' r ω := by
    simp only [NormalPositiveFunctional.smul_apply, Complex.re_ofReal_mul]
    rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  lowerSemicontinuous' :=
    (ENNReal.continuous_ofReal.comp
      (NormalPositiveFunctional.continuous_re_apply y)).lowerSemicontinuous

/-- Definitional unfolding of `ExtendedPositive.ofNonneg`. -/
theorem ofNonneg_def (y : N) (hy : 0 ≤ y) (ω : NormalPositiveFunctional N) :
    ofNonneg y hy ω = ENNReal.ofReal (ω y).re := by rfl

/-- Evaluation formula for `ExtendedPositive.ofNonneg`. -/
@[simp, grind =]
theorem ofNonneg_apply (y : N) (hy : 0 ≤ y) (ω : NormalPositiveFunctional N) :
    ofNonneg y hy ω = ENNReal.ofReal (ω y).re := by rfl

/-- `ofNonneg` sends `0` to `0`. -/
@[simp]
theorem ofNonneg_zero : ofNonneg (0 : N) le_rfl = 0 := by ext ω; simp

/-- `ofNonneg` preserves addition on `N₊`. -/
@[simp]
theorem ofNonneg_add {x y : N} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ofNonneg (x + y) (add_nonneg hx hy) = ofNonneg x hx + ofNonneg y hy := by
  ext ω
  simp only [ofNonneg_apply, add_apply, map_add, Complex.add_re]
  exact ENNReal.ofReal_add (ω.re_apply_nonneg hx) (ω.re_apply_nonneg hy)

/-- `ofNonneg` preserves nonnegative scalar multiplication on `N₊`. -/
@[simp]
theorem ofNonneg_smul (r : ℝ≥0) {y : N} (hy : 0 ≤ y)
    (hry : 0 ≤ (r : ℝ) • y := smul_nonneg r.coe_nonneg hy) :
    ofNonneg ((r : ℝ) • y) hry = r • ofNonneg y hy := by
  ext ω
  have heq : (r : ℝ) • y = (r : ℂ) • y := Subtype.ext (by ext; simp)
  rw [ofNonneg_apply, heq]
  simp only [ofNonneg_apply, smul_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- `ofNonneg` is monotone on `N₊`. -/
theorem ofNonneg_mono {x y : N} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    ofNonneg x hx ≤ ofNonneg y hy := fun ω ↦ by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_nonneg, ← Complex.sub_re, ← map_sub]
  exact ω.re_apply_nonneg (sub_nonneg.mpr hxy)

/-- Conjugation action `ω ↦ h (ω.conj b)` of an element `b : N` on `ExtendedPositive N`. -/
noncomputable def conj (b : N) (h : ExtendedPositive N) : ExtendedPositive N where
  toFun ω := h (ω.conj b)
  map_zero' := by simp
  map_add' ω₁ ω₂ := by simp
  map_smul' r ω := by simp
  lowerSemicontinuous' ω y hy :=
    (NormalPositiveFunctional.conj_continuous b).continuousAt.preimage_mem_nhds
      (h.lowerSemicontinuous (ω.conj b) y hy)

/-- Definitional unfolding of `ExtendedPositive.conj`. -/
theorem conj_def (b : N) (h : ExtendedPositive N) (ω : NormalPositiveFunctional N) :
    conj b h ω = h (ω.conj b) := by rfl

/-- Evaluation formula for `ExtendedPositive.conj`. -/
@[simp, grind =]
theorem conj_apply (b : N) (h : ExtendedPositive N) (ω : NormalPositiveFunctional N) :
    conj b h ω = h (ω.conj b) := by rfl

/-- Conjugation preserves `0`. -/
@[simp]
theorem conj_zero (b : N) : conj b (0 : ExtendedPositive N) = 0 := by ext ω; simp

/-- Conjugation is additive in `ExtendedPositive N`. -/
@[simp]
theorem conj_add (b : N) (h₁ h₂ : ExtendedPositive N) :
    conj b (h₁ + h₂) = conj b h₁ + conj b h₂ := by ext ω; simp

/-- Conjugation commutes with `ℝ≥0`-scalar multiplication in `ExtendedPositive N`. -/
@[simp]
theorem conj_smul (b : N) (r : ℝ≥0) (h : ExtendedPositive N) :
    conj b (r • h) = r • conj b h := by ext ω; simp

/-- Conjugation is monotone in `ExtendedPositive N`. -/
theorem conj_mono (b : N) {h₁ h₂ : ExtendedPositive N} (hle : h₁ ≤ h₂) :
    conj b h₁ ≤ conj b h₂ := fun ω ↦ hle (ω.conj b)

/-- Conjugation by `1` is the identity on `ExtendedPositive N`. -/
@[simp]
theorem conj_one (h : ExtendedPositive N) : conj (1 : N) h = h := by ext ω; simp

/-- Multiplicativity law for conjugation: `conj (a * b) h = conj b (conj a h)`. -/
theorem conj_mul (a b : N) (h : ExtendedPositive N) :
    conj (a * b) h = conj b (conj a h) := by
  ext ω; simp [NormalPositiveFunctional.conj_mul]

/-- Conjugation intertwines `ofNonneg` with operator conjugation `y ↦ star b * y * b`. -/
theorem conj_ofNonneg (b : N) {y : N} (hy : 0 ≤ y)
    (hconj : 0 ≤ star b * y * b := by
      obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
      have heq : star b * (star s * s) * b = star (s * b) * (s * b) := by
        rw [star_mul]; simp only [mul_assoc]
      exact heq ▸ star_mul_self_nonneg _) :
    conj b (ofNonneg y hy) = ofNonneg (star b * y * b) hconj := by
  ext ω; simp

end ExtendedPositive

end ExtendedPositiveSection

end VonNeumannAlgebra
