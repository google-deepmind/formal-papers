module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.DifferentialGraded.MaurerCartan

/-!
# Filtered Differential Graded Lie Algebras and Maurer--Cartan Lifting

This module develops shifted Maurer--Cartan theory, morphisms and quasi-isomorphisms, decreasing
filtrations, and order-by-order obstruction and quasi-isomorphism lifting on internally `ℤ`-graded
differential graded Lie algebras (`TauCeti.IsDGLieAlgebra ℒ s bracket d`).

## Main declarations

- **Shifted MC & twisting**: `TauCeti.shiftedMCCurvature`, `TauCeti.IsShiftedMaurerCartan`,
  `TauCeti.shiftedTwistDiff`, `TauCeti.shiftedMCCurvature_add`,
  `TauCeti.IsShiftedMaurerCartan.add_iff`, `TauCeti.IsDGLieAlgebra.shiftedTwistDiff_sq_apply`,
  `TauCeti.IsDGLieAlgebra.shiftedTwistDiff_shiftedMCCurvature`,
  `TauCeti.IsDGLieAlgebra.isDGLieAlgebra_shiftedTwistDiff_iff`,
  `TauCeti.IsShiftedMaurerCartan.isDGLieAlgebra_twisted`.
- **Morphisms & quasi-isomorphisms**: `TauCeti.DGLieHom`, `TauCeti.IsDGLieAlgebra.Cohomology`,
  `TauCeti.DGLieHom.cohomologyMap`, `TauCeti.DGLieHom.IsQuasiIso`,
  `TauCeti.DGLieHom.isShiftedMaurerCartan_map`, `TauCeti.DGLieHom.twistShiftedMaurerCartan`.
- **Filtrations & associated graded**: `TauCeti.IsFilteredDGLieAlgebra`,
  `TauCeti.IsSeparatedFiltration`, `TauCeti.IsCauchyFiltrationSeq`, `TauCeti.HasFiltrationLimit`,
  `TauCeti.IsCompleteLieFiltration`, `TauCeti.filteredGradedPiece`, `TauCeti.gradedPieceDiff`,
  `TauCeti.gradedPieceCohomology`, `TauCeti.FilteredDGLieHom`,
  `TauCeti.FilteredDGLieHom.IsFilteredDGLieQuasiIso`.
- **Lifting & witnesses**: `TauCeti.IsFilteredDGLieAlgebra.exists_lift_shiftedMCCurvature_succ`,
  `TauCeti.IsFilteredDGLieAlgebra.exists_isShiftedMaurerCartan_of_acyclic`,
  `TauCeti.FilteredDGLieHom.exists_rel_lift_mod`,
  `TauCeti.FilteredDGLieHom.exists_mc_lift_succ_mod`,
  `TauCeti.FilteredDGLieHom.exists_isShiftedMaurerCartan_lift`,
  `TauCeti.witness_filteredDGLie_abelian_unobstructed`,
  `TauCeti.witness_filteredDGLie_nilpotent_mc`, `TauCeti.witness_filteredDGLie_obstructed`.

## References

* Yin Li, *Aspherical Lagrangian submanifolds, Audin's conjecture and cyclic dilations*,
  arXiv:2308.05086 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum
namespace TauCeti
universe uR uL uL₁ uL₂ uL₃

/-! ### 1. Shifted Maurer--Cartan equation, Bianchi identity, and twisted differentials -/

section ShiftedMaurerCartan
variable {R : Type uR} {L : Type uL} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L}

/-- Negating the bracket of a degree-`s` graded Lie algebra preserves `IsGradedLieAlgebra`. -/
theorem IsGradedLieAlgebra.neg_bracket (hL : IsGradedLieAlgebra ℒ s bracket) :
    IsGradedLieAlgebra ℒ s (-bracket) where
  bracket_mem {_ _ _ _} hx hy := neg_mem (hL.bracket_mem hx hy)
  skew {_ _ _ _} hx hy := by
    simp only [_root_.LinearMap.neg_apply, smul_neg, neg_neg, hL.skew hx hy]
  jacobi {_ _ _ _ _ _} hx hy hz := by
    simp only [_root_.LinearMap.neg_apply, map_neg, neg_neg]; exact hL.jacobi hx hy hz

/-- Negating the bracket of a degree-`s` DG Lie algebra preserves `IsDGLieAlgebra`. -/
theorem IsDGLieAlgebra.neg_bracket (hL : IsDGLieAlgebra ℒ s bracket d) :
    IsDGLieAlgebra ℒ s (-bracket) d where
  __ := hL.toIsGradedLieAlgebra.neg_bracket; map_mem := hL.map_mem; sq_zero := hL.sq_zero
  leibniz {_ _} hx y := by
    simp only [_root_.LinearMap.neg_apply, map_neg, smul_neg, ← neg_add]
    exact congrArg Neg.neg (hL.leibniz hx y)

/-- The **shifted twisted differential** `d_x := d + [x, -]` associated to `x : L`. -/
def shiftedTwistDiff (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) :
    L →ₗ[R] L := d + bracket x
theorem shiftedTwistDiff_def (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) :
    shiftedTwistDiff bracket d x = d + bracket x := rfl
@[simp, grind =] theorem shiftedTwistDiff_apply (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) (x y : L) : shiftedTwistDiff bracket d x y = d y + bracket x y := rfl
@[simp] theorem shiftedTwistDiff_zero (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) :
    shiftedTwistDiff bracket d 0 = d := by ext y; simp
@[simp] theorem shiftedTwistDiff_shiftedTwistDiff (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) (x y : L) : shiftedTwistDiff bracket (shiftedTwistDiff bracket d x) y =
      shiftedTwistDiff bracket d (x + y) := by ext z; simp [add_assoc]
theorem shiftedTwistDiff_neg_bracket (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L)
    (x y : L) : shiftedTwistDiff (-bracket) d x y = d y - bracket x y := by simp [sub_eq_add_neg]

/-- For `x ∈ ℒ (1 - s)`, `shiftedTwistDiff bracket d x` raises homogeneous degrees by `1`. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_mem (hL : IsDGLieAlgebra ℒ s bracket d) {x : L}
    (hx : x ∈ ℒ (1 - s)) {p : ℤ} {y : L} (hy : y ∈ ℒ p) :
    shiftedTwistDiff bracket d x y ∈ ℒ (p + 1) :=
  add_mem (hL.map_mem hy) ((by omega : (1 - s) + p + s = p + 1) ▸ hL.bracket_mem hx hy)

/-- On an associative DG algebra, `shiftedTwistDiff (gradedCommutator 𝒜) d a` equals
`connectionChange 𝒜 d a` for `a ∈ 𝒜 1`. -/
theorem shiftedTwistDiff_gradedCommutator {A : Type*} [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] (d : A →ₗ[R] A) {a : A}
    (ha : a ∈ 𝒜 1) :
    shiftedTwistDiff (gradedCommutator 𝒜) d a = connectionChange 𝒜 d a := by
  ext x; induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ hu hv => rw [map_add, map_add, hu, hv]
  | @homogeneous p x =>
    rw [shiftedTwistDiff_apply, gradedCommutator_of_mem ha x.property, one_mul,
      connectionChange_apply_of_mem 𝒜 x.property d a, add_sub_assoc]

/-- For `x, y ∈ ℒ (1 - s)`, the bracket is symmetric: `bracket y x = bracket x y`. -/
theorem IsGradedLieAlgebra.bracket_comm_of_mem (hL : IsGradedLieAlgebra ℒ s bracket) {x y : L}
    (hx : x ∈ ℒ (1 - s)) (hy : y ∈ ℒ (1 - s)) : bracket y x = bracket x y := by
  rw [hL.skew hx hy, show (1 - s + s) * (1 - s + s) = 1 by ring, Int.negOnePow_one,
    Units.neg_smul, one_smul, neg_neg]

/-- For `x, y ∈ ℒ (1 - s)`, `[x, x] - [y, y] = [x - y, x + y]`. -/
theorem IsGradedLieAlgebra.bracket_sub_bracket_self (hL : IsGradedLieAlgebra ℒ s bracket)
    {x y : L} (hx : x ∈ ℒ (1 - s)) (hy : y ∈ ℒ (1 - s)) :
    bracket x x - bracket y y = bracket (x - y) (x + y) := by
  simp only [map_sub, map_add, _root_.LinearMap.sub_apply, hL.bracket_comm_of_mem hy hx]; abel

/-- Homogeneous Leibniz rule for `shiftedTwistDiff bracket d x`. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_leibniz_of_mem (hL : IsDGLieAlgebra ℒ s bracket d)
    {x : L} (hx : x ∈ ℒ (1 - s)) {p q : ℤ} {y z : L} (hy : y ∈ ℒ p) (hz : z ∈ ℒ q) :
    shiftedTwistDiff bracket d x (bracket y z) = bracket (shiftedTwistDiff bracket d x y) z +
      (p + s).negOnePow • bracket y (shiftedTwistDiff bracket d x z) := by
  simp only [shiftedTwistDiff_apply, map_add, _root_.LinearMap.add_apply]
  rw [hL.leibniz hy z, hL.jacobi hx hy hz,
    show ((1 - s + s) * (p + s)).negOnePow = (p + s).negOnePow by congr 1; ring, smul_add]; abel

/-- Full Leibniz rule for `shiftedTwistDiff bracket d x` on a decomposed DG Lie algebra. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_leibniz [DirectSum.Decomposition ℒ]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s))
    {p : ℤ} {y : L} (hy : y ∈ ℒ p) (z : L) :
    shiftedTwistDiff bracket d x (bracket y z) = bracket (shiftedTwistDiff bracket d x y) z +
      (p + s).negOnePow • bracket y (shiftedTwistDiff bracket d x z) := by
  induction z using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add _ _ hu hv => simp only [map_add, smul_add, hu, hv]; abel
  | @homogeneous q z => exact hL.shiftedTwistDiff_leibniz_of_mem hx hy z.property

/-- In any graded Lie algebra, `3 • [x, [x, x]] = 0` for `x ∈ ℒ (1 - s)`. -/
theorem IsGradedLieAlgebra.three_nsmul_bracket_self_self (hL : IsGradedLieAlgebra ℒ s bracket)
    {x : L} (hx : x ∈ ℒ (1 - s)) : 3 • bracket x (bracket x x) = 0 := by
  have hcyc := hL.jacobi_cyclic hx hx hx
  rw [show (1 - s + s) * (1 - s + s) = 1 by ring, Int.negOnePow_one, Units.neg_smul,
    one_smul, ← neg_add, ← neg_add, neg_eq_zero] at hcyc
  simpa only [succ_nsmul, zero_nsmul, zero_add] using hcyc

/-- When `3` is invertible in `R`, `[x, [x, x]] = 0` for every `x ∈ ℒ (1 - s)`. -/
theorem IsGradedLieAlgebra.bracket_self_self_eq_zero [Invertible (3 : R)]
    (hL : IsGradedLieAlgebra ℒ s bracket) {x : L} (hx : x ∈ ℒ (1 - s)) :
    bracket x (bracket x x) = 0 := by
  have h3 := hL.three_nsmul_bracket_self_self hx
  rw [← Nat.cast_smul_eq_nsmul R 3, Nat.cast_ofNat] at h3
  rw [← one_smul R (bracket x (bracket x x)), ← invOf_mul_self (3 : R), mul_smul, h3, smul_zero]

section InvertibleTwo
variable [Invertible (2 : R)]

/-- The **shifted Maurer--Cartan curvature** `d x + ⅟2 • [x, x]`. -/
def shiftedMCCurvature (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) : L :=
  d x + ⅟(2 : R) • bracket x x
theorem shiftedMCCurvature_def (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) :
    shiftedMCCurvature bracket d x = d x + ⅟(2 : R) • bracket x x := rfl
@[simp, grind =] theorem shiftedMCCurvature_zero (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) : shiftedMCCurvature bracket d (0 : L) = 0 := by
  simp [shiftedMCCurvature_def]
@[simp, grind =] theorem shiftedMCCurvature_zero_differential (bracket : L →ₗ[R] L →ₗ[R] L)
    (x : L) : shiftedMCCurvature bracket (0 : L →ₗ[R] L) x = ⅟(2 : R) • bracket x x := by
  simp [shiftedMCCurvature_def]
@[simp, grind =] theorem shiftedMCCurvature_zero_bracket (d : L →ₗ[R] L) (x : L) :
    shiftedMCCurvature (0 : L →ₗ[R] L →ₗ[R] L) d x = d x := by simp [shiftedMCCurvature_def]
theorem shiftedMCCurvature_neg_bracket (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L)
    (x : L) : shiftedMCCurvature (-bracket) d x = d x - ⅟(2 : R) • bracket x x := by
  simp [shiftedMCCurvature_def, sub_eq_add_neg]
theorem shiftedMCCurvature_neg (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) :
    shiftedMCCurvature bracket d (-x) = -shiftedMCCurvature (-bracket) d x := by
  rw [shiftedMCCurvature_neg_bracket]; simp [shiftedMCCurvature_def, sub_eq_add_neg]; abel
theorem shiftedMCCurvature_eq_inv {K : Type*} [Field K] [Invertible (2 : K)] {M : Type*}
    [AddCommGroup M] [Module K M] (bracket : M →ₗ[K] M →ₗ[K] M) (d : M →ₗ[K] M)
    (x : M) : shiftedMCCurvature bracket d x = d x + (2 : K)⁻¹ • bracket x x := by
  rw [shiftedMCCurvature_def, invOf_eq_inv]
/-- Compatibility of `shiftedMCCurvature (gradedCommutator 𝒜)` with `mcCurvature`. -/
theorem shiftedMCCurvature_gradedCommutator {A : Type*} [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] (d : A →ₗ[R] A) {a : A}
    (ha : a ∈ 𝒜 1) : shiftedMCCurvature (gradedCommutator 𝒜) d a = mcCurvature d a := by
  rw [shiftedMCCurvature_def, mcCurvature_eq_add_mul_self,
    gradedCommutator_self_of_odd odd_one ha, ← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat,
    smul_smul, invOf_mul_self, one_smul]
/-- An element `x : L` is a **shifted Maurer--Cartan element** of `(L, ℒ, s, bracket, d)` if
`x ∈ ℒ (1 - s)` and `shiftedMCCurvature bracket d x = 0`. -/
def IsShiftedMaurerCartan (ℒ : ℤ → Submodule R L) (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) : Prop :=
  x ∈ ℒ (1 - s) ∧ shiftedMCCurvature bracket d x = 0
theorem isShiftedMaurerCartan_def (ℒ : ℤ → Submodule R L) (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (x : L) :
    IsShiftedMaurerCartan ℒ s bracket d x =
      (x ∈ ℒ (1 - s) ∧ shiftedMCCurvature bracket d x = 0) := rfl
@[grind =] theorem isShiftedMaurerCartan_iff {x : L} :
    IsShiftedMaurerCartan ℒ s bracket d x ↔
      x ∈ ℒ (1 - s) ∧ shiftedMCCurvature bracket d x = 0 := Iff.rfl
@[simp, grind .] theorem isShiftedMaurerCartan_zero (ℒ : ℤ → Submodule R L) (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) :
    IsShiftedMaurerCartan ℒ s bracket d 0 := ⟨zero_mem _, shiftedMCCurvature_zero bracket d⟩
theorem IsShiftedMaurerCartan.mem {x : L} (hx : IsShiftedMaurerCartan ℒ s bracket d x) :
    x ∈ ℒ (1 - s) := hx.1
theorem IsShiftedMaurerCartan.shiftedMCCurvature_eq_zero {x : L}
    (hx : IsShiftedMaurerCartan ℒ s bracket d x) : shiftedMCCurvature bracket d x = 0 := hx.2
theorem isShiftedMaurerCartan_neg_bracket_iff {x : L} :
    IsShiftedMaurerCartan ℒ s (-bracket) d x ↔
      x ∈ ℒ (1 - s) ∧ d x - ⅟(2 : R) • bracket x x = 0 := by
  rw [isShiftedMaurerCartan_iff, shiftedMCCurvature_neg_bracket]
theorem isShiftedMaurerCartan_neg_iff {x : L} :
    IsShiftedMaurerCartan ℒ s (-bracket) d x ↔ IsShiftedMaurerCartan ℒ s bracket d (-x) := by
  rw [isShiftedMaurerCartan_iff, isShiftedMaurerCartan_iff, shiftedMCCurvature_neg, neg_eq_zero,
    Submodule.neg_mem_iff]
theorem isShiftedMaurerCartan_gradedCommutator_iff {A : Type*} [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] (d : A →ₗ[R] A) (a : A) :
    IsShiftedMaurerCartan 𝒜 0 (gradedCommutator 𝒜) d a ↔ IsMaurerCartan 𝒜 d a := by
  rw [isShiftedMaurerCartan_iff, isMaurerCartan_iff, sub_zero]
  exact and_congr_right fun ha ↦ by rw [shiftedMCCurvature_gradedCommutator d ha]

/-- **Relative curvature identity**: `curv d (x + y) = curv d x + curv (d_x) y`. -/
theorem shiftedMCCurvature_add (hL : IsGradedLieAlgebra ℒ s bracket) (d : L →ₗ[R] L)
    {x y : L} (hx : x ∈ ℒ (1 - s)) (hy : y ∈ ℒ (1 - s)) :
    shiftedMCCurvature bracket d (x + y) = shiftedMCCurvature bracket d x +
      shiftedMCCurvature bracket (shiftedTwistDiff bracket d x) y := by
  have h2 : ⅟(2 : R) • (bracket x y + bracket x y) = bracket x y := by
    rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]
  simp only [shiftedMCCurvature_def, shiftedTwistDiff_apply, map_add, _root_.LinearMap.add_apply,
    hL.bracket_comm_of_mem hx hy]
  rw [show bracket x x + bracket x y + (bracket x y + bracket y y) =
    bracket x x + (bracket x y + bracket x y) + bracket y y by abel, smul_add, smul_add, h2]; abel
/-- **Relative Maurer--Cartan equation**: for `x` Maurer--Cartan, `x + y` is Maurer--Cartan for
`d` iff `y` is Maurer--Cartan for `d_x`. -/
theorem IsShiftedMaurerCartan.add_iff (hL : IsGradedLieAlgebra ℒ s bracket)
    {x : L} (hx : IsShiftedMaurerCartan ℒ s bracket d x) (y : L) :
    IsShiftedMaurerCartan ℒ s bracket d (x + y) ↔
      IsShiftedMaurerCartan ℒ s bracket (shiftedTwistDiff bracket d x) y := by
  rw [isShiftedMaurerCartan_iff, isShiftedMaurerCartan_iff, Submodule.add_mem_iff_right _ hx.mem]
  exact and_congr_right fun hy ↦ by
    rw [shiftedMCCurvature_add hL d hx.mem hy, hx.shiftedMCCurvature_eq_zero, zero_add]
/-- The shifted curvature of `x ∈ ℒ (1 - s)` lies in degree `2 - s`. -/
theorem IsDGLieAlgebra.shiftedMCCurvature_mem (hL : IsDGLieAlgebra ℒ s bracket d)
    {x : L} (hx : x ∈ ℒ (1 - s)) : shiftedMCCurvature bracket d x ∈ ℒ (2 - s) := by
  rw [shiftedMCCurvature_def]
  exact add_mem ((by omega : (1 - s) + 1 = 2 - s) ▸ hL.map_mem hx)
    (Submodule.smul_mem _ _ ((by omega : (1 - s) + (1 - s) + s = 2 - s) ▸ hL.bracket_mem hx hx))
/-- **Square formula for the twisted differential**: `d_x (d_x y) = [curv d x, y]`. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_sq_apply [DirectSum.Decomposition ℒ]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s)) (y : L) :
    shiftedTwistDiff bracket d x (shiftedTwistDiff bracket d x y) =
      bracket (shiftedMCCurvature bracket d x) y := by
  have hjac : bracket x (bracket x y) = ⅟(2 : R) • bracket (bracket x x) y := by
    have hj := hL.jacobi_of_decomposition hx hx y
    rw [show (1 - s + s) * (1 - s + s) = 1 by ring, Int.negOnePow_one, Units.neg_smul,
      one_smul] at hj
    have h2 : (2 : R) • bracket x (bracket x y) = bracket (bracket x x) y := by
      rw [two_smul]; nth_rw 1 [hj]; abel
    rw [← h2, smul_smul, invOf_mul_self, one_smul]
  have hleib := hL.leibniz hx y
  rw [show (1 - s) + s = 1 by ring, Int.negOnePow_one, Units.neg_smul, one_smul] at hleib
  simp only [shiftedTwistDiff_apply, map_add, hL.sq_zero, zero_add]
  rw [hleib, hjac, shiftedMCCurvature_def, map_add, map_smul, _root_.LinearMap.add_apply,
    _root_.LinearMap.smul_apply]; abel
/-- Unconditional Bianchi identity: `d_x (curv d x) = ⅟2 • [x, [x, x]]`. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_shiftedMCCurvature_eq
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s)) :
    shiftedTwistDiff bracket d x (shiftedMCCurvature bracket d x) =
      ⅟(2 : R) • bracket x (bracket x x) := by
  have hleib := hL.leibniz hx x
  rw [show (1 - s) + s = 1 by ring, Int.negOnePow_one, Units.neg_smul, one_smul] at hleib
  have hskew : bracket (d x) x = -bracket x (d x) := by
    have hs := hL.skew hx (hL.map_mem hx)
    rwa [show (1 - s + s) * (1 - s + 1 + s) = 2 by ring, Int.negOnePow_even _ even_two,
      one_smul] at hs
  rw [shiftedTwistDiff_apply, shiftedMCCurvature_def, map_add, map_smul, hL.sq_zero, zero_add,
    hleib, hskew, map_add, map_smul,
    show ⅟(2 : R) • (-bracket x (d x) + -bracket x (d x)) = -bracket x (d x) by
      rw [← neg_add, smul_neg, ← two_smul R, smul_smul, invOf_mul_self, one_smul],
    neg_add_cancel_left]
/-- **Algebraic Bianchi identity**: `d_x (curv d x) = 0` when `2` and `3` are invertible. -/
theorem IsDGLieAlgebra.shiftedTwistDiff_shiftedMCCurvature [Invertible (3 : R)]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s)) :
    shiftedTwistDiff bracket d x (shiftedMCCurvature bracket d x) = 0 := by
  rw [hL.shiftedTwistDiff_shiftedMCCurvature_eq hx,
    hL.toIsGradedLieAlgebra.bracket_self_self_eq_zero hx, smul_zero]
/-- **Algebraic Bianchi identity (differential form)**: `d (curv d x) = -[x, curv d x]`. -/
theorem IsDGLieAlgebra.map_shiftedMCCurvature_eq_neg_bracket [Invertible (3 : R)]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s)) :
    d (shiftedMCCurvature bracket d x) = -bracket x (shiftedMCCurvature bracket d x) :=
  eq_neg_of_add_eq_zero_left (hL.shiftedTwistDiff_shiftedMCCurvature hx)
/-- **Sharp flatness characterization**: `d_x` makes `(L, ℒ, s, bracket)` a DG Lie algebra iff
`bracket (curv d x) = 0`. -/
theorem IsDGLieAlgebra.isDGLieAlgebra_shiftedTwistDiff_iff [DirectSum.Decomposition ℒ]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : x ∈ ℒ (1 - s)) :
    IsDGLieAlgebra ℒ s bracket (shiftedTwistDiff bracket d x) ↔
      ∀ y : L, bracket (shiftedMCCurvature bracket d x) y = 0 :=
  ⟨fun hTw y ↦ by rw [← hL.shiftedTwistDiff_sq_apply hx y, hTw.sq_zero y], fun hflat ↦
    { toIsGradedLieAlgebra := hL.toIsGradedLieAlgebra
      map_mem := fun _ _ hy ↦ hL.shiftedTwistDiff_mem hx hy
      sq_zero := fun y ↦ by rw [hL.shiftedTwistDiff_sq_apply hx y, hflat y]
      leibniz := fun _ _ hy z ↦ hL.shiftedTwistDiff_leibniz hx hy z }⟩
/-- Every shifted Maurer--Cartan element twists a decomposed DG Lie algebra into a DG Lie
algebra with differential `shiftedTwistDiff bracket d x`. -/
theorem IsShiftedMaurerCartan.isDGLieAlgebra_twisted [DirectSum.Decomposition ℒ]
    (hL : IsDGLieAlgebra ℒ s bracket d) {x : L} (hx : IsShiftedMaurerCartan ℒ s bracket d x) :
    IsDGLieAlgebra ℒ s bracket (shiftedTwistDiff bracket d x) :=
  (hL.isDGLieAlgebra_shiftedTwistDiff_iff hx.mem).mpr fun y ↦ by
    rw [hx.shiftedMCCurvature_eq_zero, map_zero, _root_.LinearMap.zero_apply]
end InvertibleTwo
end ShiftedMaurerCartan

/-! ### 2. Morphisms, cohomology, and quasi-isomorphisms of DG Lie algebras -/

section DGLieHom
variable {R : Type uR} {L₁ : Type uL₁} {L₂ : Type uL₂} {L₃ : Type uL₃} [CommRing R]
  [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃]
  [Module R L₁] [Module R L₂] [Module R L₃]
  {ℒ₁ : ℤ → Submodule R L₁} {ℒ₂ : ℤ → Submodule R L₂}
  {ℒ₃ : ℤ → Submodule R L₃} {s : ℤ}
  {bracket₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
  {bracket₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂}
  {bracket₃ : L₃ →ₗ[R] L₃ →ₗ[R] L₃}
  {d₁ : L₁ →ₗ[R] L₁} {d₂ : L₂ →ₗ[R] L₂} {d₃ : L₃ →ₗ[R] L₃}

/-- A **morphism of differential graded Lie algebras** of degree shift `s`. -/
structure DGLieHom (h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁)
    (h₂ : IsDGLieAlgebra ℒ₂ s bracket₂ d₂) extends L₁ →ₗ[R] L₂ where
  /-- Degree preservation. -/
  map_mem' : ∀ ⦃p : ℤ⦄ ⦃x : L₁⦄, x ∈ ℒ₁ p → toLinearMap x ∈ ℒ₂ p
  /-- Bracket preservation. -/
  map_bracket' (x y : L₁) :
    toLinearMap (bracket₁ x y) = bracket₂ (toLinearMap x) (toLinearMap y)
  /-- Differential preservation. -/
  map_d' (x : L₁) : toLinearMap (d₁ x) = d₂ (toLinearMap x)

namespace DGLieHom
variable {h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁}
  {h₂ : IsDGLieAlgebra ℒ₂ s bracket₂ d₂} {h₃ : IsDGLieAlgebra ℒ₃ s bracket₃ d₃}
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : DGLieHom h₁ h₂ → L₁ →ₗ[R] L₂) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl
instance instFunLike : FunLike (DGLieHom h₁ h₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective <| _root_.LinearMap.ext (congrFun h)
instance instLinearMapClass : LinearMapClass (DGLieHom h₁ h₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul
instance instGradedFunLike : GradedFunLike (DGLieHom h₁ h₂) ℒ₁ ℒ₂ where
  map_mem f {_ _} hx := f.map_mem' hx
@[ext] theorem ext {f g : DGLieHom h₁ h₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toLinearMap (f : DGLieHom h₁ h₂) : ⇑f.toLinearMap = f := rfl
@[simp, grind =] theorem map_bracket (f : DGLieHom h₁ h₂) (x y : L₁) :
    f (bracket₁ x y) = bracket₂ (f x) (f y) := f.map_bracket' x y
@[simp, grind =] theorem map_d (f : DGLieHom h₁ h₂) (x : L₁) :
    f (d₁ x) = d₂ (f x) := f.map_d' x
theorem map_mem (f : DGLieHom h₁ h₂) {p : ℤ} {x : L₁} (hx : x ∈ ℒ₁ p) :
    f x ∈ ℒ₂ p := f.map_mem' hx
/-- A DG Lie morphism commutes with homogeneous degree projections. -/
theorem decompose_map [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (f : DGLieHom h₁ h₂) (p : ℤ) (x : L₁) :
    (DirectSum.decompose ℒ₂ (f x) p : L₂) = f (DirectSum.decompose ℒ₁ x p : L₁) := by
  have hf : LinearMap.IsHomogeneous f.toLinearMap ℒ₁ ℒ₂ 0 :=
    LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [coe_toLinearMap, add_zero] using f.map_mem hx
  have hdec := hf.map_decompose p x; rw [add_zero] at hdec
  simpa only [coe_toLinearMap] using hdec.symm
/-- The identity morphism of a DG Lie algebra. -/
protected def id (h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) : DGLieHom h₁ h₁ where
  toLinearMap := _root_.LinearMap.id; map_mem' {_ _} hx := hx
  map_bracket' _ _ := rfl; map_d' _ := rfl
@[simp] theorem id_apply (h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) (x : L₁) :
    DGLieHom.id h₁ x = x := rfl
/-- Composition of DG Lie algebra morphisms. -/
def comp (g : DGLieHom h₂ h₃) (f : DGLieHom h₁ h₂) : DGLieHom h₁ h₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mem' {_ _} hx := g.map_mem (f.map_mem hx)
  map_bracket' _ _ := by simp
  map_d' _ := by simp
@[simp] theorem comp_apply (g : DGLieHom h₂ h₃) (f : DGLieHom h₁ h₂) (x : L₁) :
    g.comp f x = g (f x) := rfl
theorem map_shiftedTwistDiff (f : DGLieHom h₁ h₂) (x y : L₁) :
    f (shiftedTwistDiff bracket₁ d₁ x y) = shiftedTwistDiff bracket₂ d₂ (f x) (f y) := by
  simp only [shiftedTwistDiff_apply, map_add, f.map_d, f.map_bracket]
theorem map_shiftedMCCurvature [Invertible (2 : R)] (f : DGLieHom h₁ h₂) (x : L₁) :
    f (shiftedMCCurvature bracket₁ d₁ x) = shiftedMCCurvature bracket₂ d₂ (f x) := by
  simp only [shiftedMCCurvature_def, map_add, map_smul, f.map_d, f.map_bracket]
/-- Morphisms of DG Lie algebras preserve shifted Maurer--Cartan elements. -/
theorem isShiftedMaurerCartan_map [Invertible (2 : R)] (f : DGLieHom h₁ h₂) {x : L₁}
    (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) :
    IsShiftedMaurerCartan ℒ₂ s bracket₂ d₂ (f x) :=
  ⟨f.map_mem hx.mem,
    by rw [← f.map_shiftedMCCurvature, hx.shiftedMCCurvature_eq_zero, map_zero]⟩
/-- Twisting a DG Lie morphism along a shifted Maurer--Cartan element. -/
def twistShiftedMaurerCartan [Invertible (2 : R)]
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (f : DGLieHom h₁ h₂) {x : L₁} (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) :
    DGLieHom (hx.isDGLieAlgebra_twisted h₁)
      ((f.isShiftedMaurerCartan_map hx).isDGLieAlgebra_twisted h₂) where
  toLinearMap := f.toLinearMap; map_mem' := f.map_mem'; map_bracket' := f.map_bracket'
  map_d' y := f.map_shiftedTwistDiff x y
@[simp] theorem twistShiftedMaurerCartan_apply [Invertible (2 : R)] [DirectSum.Decomposition ℒ₁]
    [DirectSum.Decomposition ℒ₂] (f : DGLieHom h₁ h₂) {x : L₁}
    (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) (y : L₁) :
    f.twistShiftedMaurerCartan hx y = f y := rfl
end DGLieHom

namespace IsDGLieAlgebra
/-- The `R`-submodule of cycles `ker d` in a DG Lie algebra. -/
def cycles (_hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) : Submodule R L₁ :=
  _root_.LinearMap.ker d₁
@[simp] theorem mem_cycles (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) {x : L₁} :
    x ∈ hL.cycles ↔ d₁ x = 0 := Iff.rfl
/-- The `R`-submodule of boundaries `range d` inside `cycles`. -/
def boundaries (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) : Submodule R hL.cycles :=
  (_root_.LinearMap.range d₁).comap hL.cycles.subtype
@[simp] theorem mem_boundaries (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) {z : hL.cycles} :
    z ∈ hL.boundaries ↔ (z : L₁) ∈ _root_.LinearMap.range d₁ := Iff.rfl
/-- The cohomology `R`-module `H(L, d) := ker d ⧸ range d` of a DG Lie algebra. -/
abbrev Cohomology (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) := hL.cycles ⧸ hL.boundaries
/-- The class in `hL.Cohomology` represented by a cycle `z : hL.cycles`. -/
noncomputable def cohomologyMk (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) (z : hL.cycles) :
    hL.Cohomology := Submodule.Quotient.mk z
@[simp] theorem cohomologyMk_eq_zero_iff (hL : IsDGLieAlgebra ℒ₁ s bracket₁ d₁)
    {z : hL.cycles} : hL.cohomologyMk z = 0 ↔ (z : L₁) ∈ _root_.LinearMap.range d₁ :=
  Submodule.Quotient.mk_eq_zero _
end IsDGLieAlgebra

namespace DGLieHom
variable {h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁}
  {h₂ : IsDGLieAlgebra ℒ₂ s bracket₂ d₂} {h₃ : IsDGLieAlgebra ℒ₃ s bracket₃ d₃}
/-- Restriction of a DG Lie morphism to cycles. -/
def cyclesMap (f : DGLieHom h₁ h₂) : h₁.cycles →ₗ[R] h₂.cycles :=
  (f.toLinearMap.comp h₁.cycles.subtype).codRestrict h₂.cycles fun z ↦ by
    rw [h₂.mem_cycles, _root_.LinearMap.comp_apply, coe_toLinearMap, Submodule.coe_subtype,
      ← f.map_d, h₁.mem_cycles.mp z.property, map_zero]
@[simp] theorem coe_cyclesMap (f : DGLieHom h₁ h₂) (z : h₁.cycles) :
    (f.cyclesMap z : L₂) = f (z : L₁) := rfl
/-- The `R`-linear map on cohomology induced by a DG Lie morphism. -/
noncomputable def cohomologyMap (f : DGLieHom h₁ h₂) :
    h₁.Cohomology →ₗ[R] h₂.Cohomology :=
  Submodule.mapQ h₁.boundaries h₂.boundaries f.cyclesMap fun z hz ↦ by
    obtain ⟨a, ha⟩ := h₁.mem_boundaries.mp hz
    exact h₂.mem_boundaries.mpr ⟨f a, by rw [coe_cyclesMap, ← ha, f.map_d]⟩
@[simp] theorem cohomologyMap_mk (f : DGLieHom h₁ h₂) (z : h₁.cycles) :
    f.cohomologyMap (h₁.cohomologyMk z) = h₂.cohomologyMk (f.cyclesMap z) := rfl
@[simp] theorem cohomologyMap_id (h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) :
    (DGLieHom.id h₁).cohomologyMap = _root_.LinearMap.id :=
  _root_.LinearMap.ext fun z ↦ by obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
@[simp] theorem cohomologyMap_comp (g : DGLieHom h₂ h₃) (f : DGLieHom h₁ h₂) :
    (g.comp f).cohomologyMap = g.cohomologyMap.comp f.cohomologyMap :=
  _root_.LinearMap.ext fun z ↦ by obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
/-- A DG Lie morphism `f` is a **quasi-isomorphism** if `f.cohomologyMap` is bijective. -/
def IsQuasiIso (f : DGLieHom h₁ h₂) : Prop := Function.Bijective f.cohomologyMap
@[grind =] theorem isQuasiIso_iff (f : DGLieHom h₁ h₂) :
    f.IsQuasiIso ↔ Function.Bijective f.cohomologyMap := Iff.rfl
theorem isQuasiIso_id (h₁ : IsDGLieAlgebra ℒ₁ s bracket₁ d₁) :
    (DGLieHom.id h₁).IsQuasiIso := by
  rw [isQuasiIso_iff, cohomologyMap_id]; exact Function.bijective_id
theorem IsQuasiIso.comp {g : DGLieHom h₂ h₃} {f : DGLieHom h₁ h₂} (hg : g.IsQuasiIso)
    (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso := by
  rw [isQuasiIso_iff, cohomologyMap_comp]
  simpa only [_root_.LinearMap.coe_comp] using Function.Bijective.comp hg hf

/-- Relative cycle-boundary characterization of DG Lie quasi-isomorphisms. -/
theorem isQuasiIso_iff_rel (f : DGLieHom h₁ h₂) :
    f.IsQuasiIso ↔
      (∀ z : L₁, d₁ z = 0 → f z ∈ _root_.LinearMap.range d₂ →
        z ∈ _root_.LinearMap.range d₁) ∧
      (∀ w : L₂, d₂ w = 0 →
        ∃ z : L₁, d₁ z = 0 ∧ f z - w ∈ _root_.LinearMap.range d₂) := by
  refine ⟨fun hf ↦ ⟨fun z hz hfz ↦ ?_, fun w hw ↦ ?_⟩,
      fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩⟩
  · exact (h₁.cohomologyMk_eq_zero_iff (z := ⟨z, hz⟩)).mp (hf.1 (show f.cohomologyMap
        (h₁.cohomologyMk ⟨z, hz⟩) = f.cohomologyMap 0 by
      rw [map_zero, cohomologyMap_mk, h₂.cohomologyMk_eq_zero_iff]; exact hfz))
  · obtain ⟨c, hc⟩ := hf.2 (h₂.cohomologyMk ⟨w, hw⟩)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨z.val, z.property, h₂.mem_boundaries.mp ((Submodule.Quotient.eq _).mp hc)⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub] at hxy
    exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr (hinj (a.val - b.val)
      (sub_mem a.property b.property) ((h₂.cohomologyMk_eq_zero_iff (z :=
          f.cyclesMap (a - b))).mp hxy)))
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz, hzw⟩ := hsurj w.val w.property
    exact ⟨h₁.cohomologyMk ⟨z, hz⟩,
      (Submodule.Quotient.eq _).mpr (h₂.mem_boundaries.mpr hzw)⟩

/-- Degree-preserving relative lifting from `DGLieHom.IsQuasiIso` on decomposed algebras. -/
theorem IsQuasiIso.exists_mem_of_rel_cycle [DirectSum.Decomposition ℒ₁]
    {f : DGLieHom h₁ h₂} (hf : f.IsQuasiIso) {p : ℤ} {u : L₁} {v : L₂}
    (hu : u ∈ ℒ₁ p) (hdu : d₁ u = 0) (hfuv : f u = d₂ v) :
    ∃ w : L₁, w ∈ ℒ₁ (p - 1) ∧ d₁ w = u := by
  obtain ⟨w', hw'⟩ := ((isQuasiIso_iff_rel f).mp hf).1 u hdu ⟨v, hfuv.symm⟩
  refine ⟨(DirectSum.decompose ℒ₁ w' (p - 1) : L₁), SetLike.coe_mem _, ?_⟩
  rw [h₁.isHomogeneous_d.map_decompose, sub_add_cancel, hw',
    DirectSum.decompose_of_mem_same ℒ₁ hu]
end DGLieHom
end DGLieHom

/-! ### 3. Filtered DG Lie algebras, completeness, and associated graded quotients -/

section FilteredDGLie
variable {R : Type uR} {L : Type uL} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L}
  {F : ℕ → Submodule R L}

/-- A **filtered differential graded Lie algebra** `(L, ℒ, s, bracket, d, F)`. -/
class IsFilteredDGLieAlgebra (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (s : ℤ)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (F : ℕ → Submodule R L) : Prop
    extends IsDGLieAlgebra ℒ s bracket d where
  /-- Base filtration piece `F 0 = ⊤`. -/
  filtration_zero : F 0 = ⊤
  /-- Antitonicity `F k ≤ F j` for `j ≤ k`. -/
  filtration_antitone : Antitone F
  /-- Compatibility of each `F k` with the `ℤ`-grading `ℒ`. -/
  filtration_homogeneous : ∀ k : ℕ, DirectSum.SetLike.IsHomogeneous ℒ (F k)
  /-- Differential preserves every filtration stage. -/
  map_mem_filtration : ∀ ⦃k : ℕ⦄ ⦃x : L⦄, x ∈ F k → d x ∈ F k
  /-- Bracket is additive on filtration degrees. -/
  bracket_mem_filtration :
    ∀ ⦃j k : ℕ⦄ ⦃x y : L⦄, x ∈ F j → y ∈ F k → bracket x y ∈ F (j + k)

@[simp, grind =] theorem isFilteredDGLieAlgebra_iff [DirectSum.Decomposition ℒ] :
    IsFilteredDGLieAlgebra ℒ s bracket d F ↔
      IsDGLieAlgebra ℒ s bracket d ∧ F 0 = ⊤ ∧ Antitone F ∧
      (∀ k : ℕ, DirectSum.SetLike.IsHomogeneous ℒ (F k)) ∧
      (∀ ⦃k : ℕ⦄ ⦃x : L⦄, x ∈ F k → d x ∈ F k) ∧
      (∀ ⦃j k : ℕ⦄ ⦃x y : L⦄, x ∈ F j → y ∈ F k → bracket x y ∈ F (j + k)) :=
  ⟨fun h ↦ ⟨h.toIsDGLieAlgebra, h.filtration_zero, h.filtration_antitone,
      h.filtration_homogeneous, h.map_mem_filtration, h.bracket_mem_filtration⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦
      { toIsDGLieAlgebra := h₁, filtration_zero := h₂, filtration_antitone := h₃
        filtration_homogeneous := h₄, map_mem_filtration := h₅
        bracket_mem_filtration := h₆ }⟩

/-- Constructor for `IsFilteredDGLieAlgebra` from one-step containment `F (k + 1) ≤ F k`. -/
theorem isFilteredDGLieAlgebra_of_succ [DirectSum.Decomposition ℒ]
    (hL : IsDGLieAlgebra ℒ s bracket d) (h0 : F 0 = ⊤) (hsucc : ∀ k : ℕ, F (k + 1) ≤ F k)
    (hhom : ∀ k : ℕ, DirectSum.SetLike.IsHomogeneous ℒ (F k))
    (hd : ∀ ⦃k : ℕ⦄ ⦃x : L⦄, x ∈ F k → d x ∈ F k)
    (hb : ∀ ⦃j k : ℕ⦄ ⦃x y : L⦄, x ∈ F j → y ∈ F k →
      bracket x y ∈ F (j + k)) :
    IsFilteredDGLieAlgebra ℒ s bracket d F where
  __ := hL; filtration_zero := h0; filtration_antitone := antitone_nat_of_succ_le hsucc
  filtration_homogeneous := hhom; map_mem_filtration := hd; bracket_mem_filtration := hb

namespace IsFilteredDGLieAlgebra
variable [DirectSum.Decomposition ℒ]
theorem filtration_le_of_le (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {j k : ℕ}
    (hjk : j ≤ k) : F k ≤ F j := hF.filtration_antitone hjk
theorem mem_filtration_zero (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (x : L) :
    x ∈ F 0 := hF.filtration_zero ▸ Submodule.mem_top

/-- A shifted curvature of an element in `F k` lies in `F k`. -/
theorem shiftedMCCurvature_mem_filtration [Invertible (2 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ} {x : L} (hx : x ∈ F k) :
    shiftedMCCurvature bracket d x ∈ F k :=
  add_mem (hF.map_mem_filtration hx) (Submodule.smul_mem _ _
    (hF.filtration_le_of_le (Nat.le_add_right k k) (hF.bracket_mem_filtration hx hx)))

/-- Twisting a filtered DG Lie algebra by a shifted Maurer--Cartan element. -/
theorem twisted [Invertible (2 : R)] (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {x : L}
    (hx : IsShiftedMaurerCartan ℒ s bracket d x) :
    IsFilteredDGLieAlgebra ℒ s bracket (shiftedTwistDiff bracket d x) F where
  __ := hx.isDGLieAlgebra_twisted hF.toIsDGLieAlgebra
  filtration_zero := hF.filtration_zero; filtration_antitone := hF.filtration_antitone
  filtration_homogeneous := hF.filtration_homogeneous
  map_mem_filtration {k _} hy := add_mem (hF.map_mem_filtration hy)
    (zero_add k ▸ hF.bracket_mem_filtration (hF.mem_filtration_zero x) hy)
  bracket_mem_filtration := hF.bracket_mem_filtration
end IsFilteredDGLieAlgebra

section SeparationAndCompleteness
/-- A filtration `F : ℕ → Submodule R L` is **separated** if `⨅ k, F k = ⊥`. -/
def IsSeparatedFiltration (F : ℕ → Submodule R L) : Prop := ⨅ k : ℕ, F k = ⊥
@[grind =] theorem isSeparatedFiltration_iff :
    IsSeparatedFiltration F ↔ ∀ x : L, (∀ k : ℕ, x ∈ F k) → x = 0 := by
  rw [IsSeparatedFiltration, Submodule.eq_bot_iff]; simp only [Submodule.mem_iInf]
/-- A sequence `x : ℕ → L` is **Cauchy** with respect to `F`. -/
def IsCauchyFiltrationSeq (F : ℕ → Submodule R L) (x : ℕ → L) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → x m - x n ∈ F k
@[grind =] theorem isCauchyFiltrationSeq_iff {x : ℕ → L} : IsCauchyFiltrationSeq F x ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → x m - x n ∈ F k := Iff.rfl
private theorem sub_mem_of_succ_step (F : ℕ → Submodule R L) {x : ℕ → L} {k N : ℕ}
    (hstep : ∀ n : ℕ, N ≤ n → x (n + 1) - x n ∈ F k) :
    ∀ {m n : ℕ}, N ≤ n → n ≤ m → x m - x n ∈ F k := by
  intro m n hn hnm; induction hnm with
  | refl => rw [sub_self]; exact zero_mem _
  | @step m hnm ih =>
    rw [show x (m + 1) - x n = (x (m + 1) - x m) + (x m - x n) by abel]
    exact add_mem (hstep m (le_trans hn hnm)) ih
/-- One-step differences `x (n + 1) - x n ∈ F k` eventually force `IsCauchyFiltrationSeq F x`. -/
theorem isCauchyFiltrationSeq_of_succ {x : ℕ → L}
    (hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x (n + 1) - x n ∈ F k) :
    IsCauchyFiltrationSeq F x := fun k ↦ by
  obtain ⟨N, hN⟩ := hstep k; refine ⟨N, fun m n hm hn ↦ ?_⟩
  rcases le_total n m with h | h
  · exact sub_mem_of_succ_step F hN hn h
  · exact neg_sub (x n) (x m) ▸ neg_mem (sub_mem_of_succ_step F hN hm h)
/-- A sequence `x : ℕ → L` **converges** to `l : L` with respect to `F`. -/
def HasFiltrationLimit (F : ℕ → Submodule R L) (x : ℕ → L) (l : L) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → l - x n ∈ F k
@[grind =] theorem hasFiltrationLimit_iff {x : ℕ → L} {l : L} : HasFiltrationLimit F x l ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → l - x n ∈ F k := Iff.rfl
/-- Limits in a separated filtration are unique. -/
theorem HasFiltrationLimit.unique (hsep : IsSeparatedFiltration F) {x : ℕ → L} {l₁ l₂ : L}
    (h₁ : HasFiltrationLimit F x l₁) (h₂ : HasFiltrationLimit F x l₂) : l₁ = l₂ :=
  sub_eq_zero.mp <| isSeparatedFiltration_iff.mp hsep (l₁ - l₂) fun k ↦ by
    obtain ⟨N₁, hN₁⟩ := h₁ k; obtain ⟨N₂, hN₂⟩ := h₂ k
    rw [show l₁ - l₂ = (l₁ - x (max N₁ N₂)) - (l₂ - x (max N₁ N₂)) by abel]
    exact sub_mem (hN₁ _ (le_max_left _ _)) (hN₂ _ (le_max_right _ _))
/-- Separated homogeneous filtration limits preserve membership in `ℒ p`. -/
theorem HasFiltrationLimit.mem_piece [DirectSum.Decomposition ℒ]
    (hsep : IsSeparatedFiltration F) (hhom : ∀ k : ℕ, DirectSum.SetLike.IsHomogeneous ℒ (F k))
    {x : ℕ → L} {l : L} (hl : HasFiltrationLimit F x l) {p : ℤ}
    (hx : ∀ n : ℕ, x n ∈ ℒ p) : l ∈ ℒ p := by
  classical
  have hcomp : ∀ q : ℤ, q ≠ p → (DirectSum.decompose ℒ l q : L) = 0 := fun q hqp ↦
    isSeparatedFiltration_iff.mp hsep _ fun k ↦ by
      obtain ⟨N, hN⟩ := hl k
      simpa only [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_ne ℒ (hx N) hqp.symm, ZeroMemClass.coe_zero, sub_zero] using
        hhom k q (hN N le_rfl)
  rw [← DirectSum.sum_support_decompose ℒ l]; refine Submodule.sum_mem _ fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp; exact SetLike.coe_mem _
  · rw [hcomp q hqp]; exact zero_mem _
/-- If `x n ∈ F m` for all large `n`, then any filtration limit `l` lies in `F m`. -/
theorem HasFiltrationLimit.mem_filtration {x : ℕ → L} {l : L} (hl : HasFiltrationLimit F x l)
    {m N₀ : ℕ} (hx : ∀ n : ℕ, N₀ ≤ n → x n ∈ F m) : l ∈ F m := by
  obtain ⟨N₁, hN₁⟩ := hl m
  rw [show l = (l - x (max N₀ N₁)) + x (max N₀ N₁) by abel]
  exact add_mem (hN₁ _ (le_max_right _ _)) (hx _ (le_max_left _ _))
/-- Filtered linear maps preserve filtration limits. -/
theorem HasFiltrationLimit.map_linearMap {L₂ : Type*} [AddCommGroup L₂] [Module R L₂]
    {F₂ : ℕ → Submodule R L₂} (g : L →ₗ[R] L₂)
    (hg : ∀ k : ℕ, ∀ x : L, x ∈ F k → g x ∈ F₂ k) {x : ℕ → L} {l : L}
    (hl : HasFiltrationLimit F x l) : HasFiltrationLimit F₂ (fun n ↦ g (x n)) (g l) := fun k ↦
  let ⟨N, hN⟩ := hl k; ⟨N, fun n hn ↦ by rw [← map_sub]; exact hg k _ (hN n hn)⟩
/-- A filtration `F` is **complete** if every Cauchy sequence with respect to `F` converges. -/
def IsCompleteLieFiltration (F : ℕ → Submodule R L) : Prop :=
  ∀ x : ℕ → L, IsCauchyFiltrationSeq F x → ∃ l : L, HasFiltrationLimit F x l
@[grind =] theorem isCompleteLieFiltration_iff : IsCompleteLieFiltration F ↔
    ∀ x : ℕ → L, IsCauchyFiltrationSeq F x → ∃ l : L, HasFiltrationLimit F x l := Iff.rfl
/-- Passage of `shiftedMCCurvature` to filtration limits in a filtered DG Lie algebra. -/
theorem HasFiltrationLimit.shiftedMCCurvature_tendsto [Invertible (2 : R)]
    [DirectSum.Decomposition ℒ] (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    {x : ℕ → L} {l : L} (hl : HasFiltrationLimit F x l) :
    HasFiltrationLimit F (fun n ↦ shiftedMCCurvature bracket d (x n))
      (shiftedMCCurvature bracket d l) := fun k ↦ by
  obtain ⟨N, hN⟩ := hl k; refine ⟨N, fun n hn ↦ ?_⟩
  rw [show shiftedMCCurvature bracket d l - shiftedMCCurvature bracket d (x n) =
      d (l - x n) + ⅟(2 : R) • (bracket (l - x n) l + bracket (x n) (l - x n)) by
    simp only [shiftedMCCurvature_def, map_sub, _root_.LinearMap.sub_apply, smul_add, smul_sub]
    abel]
  exact add_mem (hF.map_mem_filtration (hN n hn)) (Submodule.smul_mem _ _ (add_mem
    (add_zero k ▸ hF.bracket_mem_filtration (hN n hn) (hF.mem_filtration_zero l))
    (zero_add k ▸ hF.bracket_mem_filtration (hF.mem_filtration_zero (x n)) (hN n hn))))
/-- If `x n ∈ ℒ (1 - s)` converges to `l` and `curv (x n) → 0` in a separated filtered DG Lie
algebra, then `l` is a shifted Maurer--Cartan element. -/
theorem HasFiltrationLimit.isShiftedMaurerCartan [Invertible (2 : R)]
    [DirectSum.Decomposition ℒ] (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    (hsep : IsSeparatedFiltration F) {x : ℕ → L} {l : L} (hl : HasFiltrationLimit F x l)
    (hxdeg : ∀ n : ℕ, x n ∈ ℒ (1 - s)) (hcurv : ∀ k : ℕ, ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → shiftedMCCurvature bracket d (x n) ∈ F k) :
    IsShiftedMaurerCartan ℒ s bracket d l := by
  refine ⟨hl.mem_piece hsep hF.filtration_homogeneous hxdeg,
    isSeparatedFiltration_iff.mp hsep _ fun k ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hl.shiftedMCCurvature_tendsto hF k
  obtain ⟨N₂, hN₂⟩ := hcurv k
  rw [show shiftedMCCurvature bracket d l =
      (shiftedMCCurvature bracket d l - shiftedMCCurvature bracket d (x (max N₁ N₂))) +
        shiftedMCCurvature bracket d (x (max N₁ N₂)) by abel]
  exact add_mem (hN₁ _ (le_max_left _ _)) (hN₂ _ (le_max_right _ _))
end SeparationAndCompleteness

section AssociatedGraded
variable [DirectSum.Decomposition ℒ]
/-- The `k`-th associated graded piece `gr^k F := F k ⧸ F (k + 1)`. -/
abbrev filteredGradedPiece (F : ℕ → Submodule R L) (k : ℕ) :=
  (F k) ⧸ ((F (k + 1)).comap (F k).subtype)
namespace filteredGradedPiece
/-- Quotient projection `F k →ₗ[R] gr^k F`. -/
def mk (F : ℕ → Submodule R L) (k : ℕ) : F k →ₗ[R] filteredGradedPiece F k :=
  ((F (k + 1)).comap (F k).subtype).mkQ
@[simp] theorem mk_eq_zero_iff (F : ℕ → Submodule R L) (k : ℕ) (x : F k) :
    mk F k x = 0 ↔ (x : L) ∈ F (k + 1) := Submodule.Quotient.mk_eq_zero _
theorem mk_surjective (F : ℕ → Submodule R L) (k : ℕ) :
    Function.Surjective (mk F k) := Submodule.mkQ_surjective _
end filteredGradedPiece
/-- The induced `R`-linear differential on `filteredGradedPiece F k`. -/
noncomputable def gradedPieceDiff (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ) :
    filteredGradedPiece F k →ₗ[R] filteredGradedPiece F k :=
  Submodule.mapQ ((F (k + 1)).comap (F k).subtype) ((F (k + 1)).comap (F k).subtype)
    (d.restrict (p := F k) (q := F k) fun _ hx ↦ hF.map_mem_filtration hx)
    fun _ hx ↦ hF.map_mem_filtration hx
@[simp] theorem gradedPieceDiff_mk (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (x : F k) : gradedPieceDiff hF k (filteredGradedPiece.mk F k x) =
      filteredGradedPiece.mk F k ⟨d x, hF.map_mem_filtration x.property⟩ := rfl
@[simp] theorem gradedPieceDiff_sq_zero (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (z : filteredGradedPiece F k) : gradedPieceDiff hF k (gradedPieceDiff hF k z) = 0 := by
  obtain ⟨x, rfl⟩ := filteredGradedPiece.mk_surjective F k z
  rw [gradedPieceDiff_mk, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]; simp [hF.sq_zero]
/-- Twisting by a Maurer--Cartan element `x ∈ F 1` does not change `gradedPieceDiff` on `gr^k`. -/
theorem gradedPieceDiff_shiftedTwistDiff [Invertible (2 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {x : L}
    (hx : IsShiftedMaurerCartan ℒ s bracket d x) (hx1 : x ∈ F 1) (k : ℕ) :
    gradedPieceDiff (hF.twisted hx) k = gradedPieceDiff hF k := by
  refine _root_.LinearMap.ext fun y ↦ ?_; obtain ⟨z, rfl⟩ := filteredGradedPiece.mk_surjective F k y
  rw [gradedPieceDiff_mk, gradedPieceDiff_mk, ← sub_eq_zero, ← map_sub,
    filteredGradedPiece.mk_eq_zero_iff]
  change (d z + bracket x z) - d z ∈ F (k + 1)
  rw [add_sub_cancel_left, add_comm k 1]; exact hF.bracket_mem_filtration hx1 z.property
/-- Cycles of `gradedPieceDiff hF k`. -/
noncomputable def gradedPieceCycles (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ) :
    Submodule R (filteredGradedPiece F k) := _root_.LinearMap.ker (gradedPieceDiff hF k)
@[simp] theorem mem_gradedPieceCycles (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (z : filteredGradedPiece F k) :
    z ∈ gradedPieceCycles hF k ↔ gradedPieceDiff hF k z = 0 := Iff.rfl
/-- Boundaries of `gradedPieceDiff hF k` inside `gradedPieceCycles hF k`. -/
noncomputable def gradedPieceBoundaries (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ) :
    Submodule R (gradedPieceCycles hF k) :=
  (_root_.LinearMap.range (gradedPieceDiff hF k)).comap (gradedPieceCycles hF k).subtype
@[simp] theorem mem_gradedPieceBoundaries (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (z : gradedPieceCycles hF k) : z ∈ gradedPieceBoundaries hF k ↔
      (z : filteredGradedPiece F k) ∈ _root_.LinearMap.range (gradedPieceDiff hF k) := Iff.rfl
/-- Cohomology `H^*(gr^k F)` of the `k`-th associated graded piece. -/
noncomputable abbrev gradedPieceCohomology (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    (k : ℕ) := gradedPieceCycles hF k ⧸ gradedPieceBoundaries hF k
namespace gradedPieceCohomology
/-- Cohomology class represented by a cycle in `gr^k F`. -/
noncomputable def mk (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (z : gradedPieceCycles hF k) : gradedPieceCohomology hF k := Submodule.Quotient.mk z
@[simp] theorem mk_eq_zero_iff (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (k : ℕ)
    (z : gradedPieceCycles hF k) : mk hF k z = 0 ↔
      (z : filteredGradedPiece F k) ∈ _root_.LinearMap.range (gradedPieceDiff hF k) :=
  Submodule.Quotient.mk_eq_zero _
end gradedPieceCohomology
end AssociatedGraded
end FilteredDGLie

section FilteredDGLieHom
variable {R : Type uR} {L₁ : Type uL₁} {L₂ : Type uL₂} {L₃ : Type uL₃} [CommRing R]
  [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃] [Module R L₁]
  [Module R L₂] [Module R L₃] {ℒ₁ : ℤ → Submodule R L₁}
  {ℒ₂ : ℤ → Submodule R L₂} {ℒ₃ : ℤ → Submodule R L₃}
  [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
  [DirectSum.Decomposition ℒ₃] {s : ℤ} {bracket₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
  {bracket₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂}
  {bracket₃ : L₃ →ₗ[R] L₃ →ₗ[R] L₃}
  {d₁ : L₁ →ₗ[R] L₁} {d₂ : L₂ →ₗ[R] L₂} {d₃ : L₃ →ₗ[R] L₃}
  {F₁ : ℕ → Submodule R L₁} {F₂ : ℕ → Submodule R L₂}
  {F₃ : ℕ → Submodule R L₃}

/-- A **filtered DG Lie morphism**: a `DGLieHom` preserving every filtration stage. -/
structure FilteredDGLieHom (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁)
    (hF₂ : IsFilteredDGLieAlgebra ℒ₂ s bracket₂ d₂ F₂)
    extends DGLieHom hF₁.toIsDGLieAlgebra hF₂.toIsDGLieAlgebra where
  /-- Preservation of every filtration stage `F₁ k` into `F₂ k`. -/
  map_filtration' : ∀ ⦃k : ℕ⦄ ⦃x : L₁⦄, x ∈ F₁ k → toDGLieHom x ∈ F₂ k

namespace FilteredDGLieHom
variable {hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁}
  {hF₂ : IsFilteredDGLieAlgebra ℒ₂ s bracket₂ d₂ F₂}
  {hF₃ : IsFilteredDGLieAlgebra ℒ₃ s bracket₃ d₃ F₃}
theorem toDGLieHom_injective :
    Function.Injective (toDGLieHom : FilteredDGLieHom hF₁ hF₂ →
      DGLieHom hF₁.toIsDGLieAlgebra hF₂.toIsDGLieAlgebra) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
instance instFunLike : FunLike (FilteredDGLieHom hF₁ hF₂) L₁ L₂ where
  coe f := f.toDGLieHom
  coe_injective _ _ h := toDGLieHom_injective <| DGLieHom.ext (congrFun h)
instance instLinearMapClass : LinearMapClass (FilteredDGLieHom hF₁ hF₂) R L₁ L₂ where
  map_add f := f.toDGLieHom.map_add; map_smulₛₗ f := f.toDGLieHom.map_smul
instance instGradedFunLike : GradedFunLike (FilteredDGLieHom hF₁ hF₂) ℒ₁ ℒ₂ where
  map_mem f {_ _} hx := f.toDGLieHom.map_mem' hx
@[ext] theorem ext {f g : FilteredDGLieHom hF₁ hF₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toDGLieHom (f : FilteredDGLieHom hF₁ hF₂) : ⇑f.toDGLieHom = f := rfl
@[simp, grind =] theorem map_bracket (f : FilteredDGLieHom hF₁ hF₂) (x y : L₁) :
    f (bracket₁ x y) = bracket₂ (f x) (f y) := f.toDGLieHom.map_bracket x y
@[simp, grind =] theorem map_d (f : FilteredDGLieHom hF₁ hF₂) (x : L₁) :
    f (d₁ x) = d₂ (f x) := f.toDGLieHom.map_d x
theorem map_mem (f : FilteredDGLieHom hF₁ hF₂) {p : ℤ} {x : L₁} (hx : x ∈ ℒ₁ p) :
    f x ∈ ℒ₂ p := f.toDGLieHom.map_mem hx
theorem map_filtration (f : FilteredDGLieHom hF₁ hF₂) {k : ℕ} {x : L₁} (hx : x ∈ F₁ k) :
    f x ∈ F₂ k := f.map_filtration' hx
/-- A filtered DG Lie morphism commutes with homogeneous degree projections. -/
theorem decompose_map (f : FilteredDGLieHom hF₁ hF₂) (p : ℤ) (x : L₁) :
    (DirectSum.decompose ℒ₂ (f x) p : L₂) = f (DirectSum.decompose ℒ₁ x p : L₁) :=
  f.toDGLieHom.decompose_map p x
/-- Identity morphism of a filtered DG Lie algebra. -/
protected def id (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁) :
    FilteredDGLieHom hF₁ hF₁ where
  toDGLieHom := DGLieHom.id hF₁.toIsDGLieAlgebra; map_filtration' {_ _} hx := hx
@[simp] theorem id_apply (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁) (x : L₁) :
    FilteredDGLieHom.id hF₁ x = x := rfl
/-- Composition of filtered DG Lie morphisms. -/
def comp (g : FilteredDGLieHom hF₂ hF₃) (f : FilteredDGLieHom hF₁ hF₂) :
    FilteredDGLieHom hF₁ hF₃ where
  toDGLieHom := g.toDGLieHom.comp f.toDGLieHom
  map_filtration' {_ _} hx := g.map_filtration (f.map_filtration hx)
@[simp] theorem comp_apply (g : FilteredDGLieHom hF₂ hF₃) (f : FilteredDGLieHom hF₁ hF₂)
    (x : L₁) : g.comp f x = g (f x) := rfl
/-- Twisting a filtered DG Lie morphism by a shifted Maurer--Cartan element. -/
def twistShiftedMaurerCartan [Invertible (2 : R)] (f : FilteredDGLieHom hF₁ hF₂) {x : L₁}
    (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) :
    FilteredDGLieHom (hF₁.twisted hx)
      (hF₂.twisted (f.toDGLieHom.isShiftedMaurerCartan_map hx)) where
  toDGLieHom := f.toDGLieHom.twistShiftedMaurerCartan hx; map_filtration' := f.map_filtration'
/-- Induced `R`-linear map `gr^k f : gr^k F₁ →ₗ[R] gr^k F₂`. -/
noncomputable def gradedPieceMap (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) :
    filteredGradedPiece F₁ k →ₗ[R] filteredGradedPiece F₂ k :=
  Submodule.mapQ ((F₁ (k + 1)).comap (F₁ k).subtype) ((F₂ (k + 1)).comap (F₂ k).subtype)
    (f.toDGLieHom.toLinearMap.restrict (p := F₁ k) (q := F₂ k) fun _ hx ↦ f.map_filtration hx)
    fun _ hx ↦ f.map_filtration hx
@[simp] theorem gradedPieceMap_mk (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) (x : F₁ k) :
    f.gradedPieceMap k (filteredGradedPiece.mk F₁ k x) =
      filteredGradedPiece.mk F₂ k ⟨f x, f.map_filtration x.property⟩ := rfl
@[simp] theorem gradedPieceMap_id
    (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁) (k : ℕ) :
    (FilteredDGLieHom.id hF₁).gradedPieceMap k = _root_.LinearMap.id :=
  _root_.LinearMap.ext fun z ↦ by obtain ⟨_, rfl⟩ := filteredGradedPiece.mk_surjective F₁ k z; rfl
@[simp] theorem gradedPieceMap_comp (g : FilteredDGLieHom hF₂ hF₃)
    (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) :
    (g.comp f).gradedPieceMap k = (g.gradedPieceMap k).comp (f.gradedPieceMap k) :=
  _root_.LinearMap.ext fun z ↦ by obtain ⟨_, rfl⟩ := filteredGradedPiece.mk_surjective F₁ k z; rfl
@[simp] theorem twistShiftedMaurerCartan_gradedPieceMap [Invertible (2 : R)]
    (f : FilteredDGLieHom hF₁ hF₂) {x : L₁}
    (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) (k : ℕ) :
    (f.twistShiftedMaurerCartan hx).gradedPieceMap k = f.gradedPieceMap k :=
  _root_.LinearMap.ext fun z ↦ by obtain ⟨_, rfl⟩ := filteredGradedPiece.mk_surjective F₁ k z; rfl
theorem gradedPieceMap_comm_diff (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ)
    (z : filteredGradedPiece F₁ k) : gradedPieceDiff hF₂ k (f.gradedPieceMap k z) =
      f.gradedPieceMap k (gradedPieceDiff hF₁ k z) := by
  obtain ⟨x, rfl⟩ := filteredGradedPiece.mk_surjective F₁ k z
  exact congrArg (filteredGradedPiece.mk F₂ k) (Subtype.ext (f.map_d x).symm)
/-- Restriction of `gradedPieceMap k` to cycles of `gr^k`. -/
noncomputable def gradedPieceCyclesMap (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) :
    gradedPieceCycles hF₁ k →ₗ[R] gradedPieceCycles hF₂ k :=
  ((f.gradedPieceMap k).comp (gradedPieceCycles hF₁ k).subtype).codRestrict
    (gradedPieceCycles hF₂ k) fun z ↦ by
      rw [mem_gradedPieceCycles, _root_.LinearMap.comp_apply, Submodule.coe_subtype,
        f.gradedPieceMap_comm_diff, (mem_gradedPieceCycles hF₁ k _).mp z.property, map_zero]
@[simp] theorem coe_gradedPieceCyclesMap (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ)
    (z : gradedPieceCycles hF₁ k) :
    (f.gradedPieceCyclesMap k z : filteredGradedPiece F₂ k) = f.gradedPieceMap k z := rfl
/-- Induced `R`-linear map on `gr^k` cohomology `H^*(gr^k F₁) →ₗ[R] H^*(gr^k F₂)`. -/
noncomputable def gradedPieceCohomologyMap (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) :
    gradedPieceCohomology hF₁ k →ₗ[R] gradedPieceCohomology hF₂ k :=
  Submodule.mapQ (gradedPieceBoundaries hF₁ k) (gradedPieceBoundaries hF₂ k)
    (f.gradedPieceCyclesMap k) fun z hz ↦ by
      obtain ⟨w, hw⟩ := (mem_gradedPieceBoundaries hF₁ k z).mp hz
      refine (mem_gradedPieceBoundaries hF₂ k _).mpr ⟨f.gradedPieceMap k w, ?_⟩
      rw [coe_gradedPieceCyclesMap, f.gradedPieceMap_comm_diff, hw]
@[simp] theorem gradedPieceCohomologyMap_mk (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ)
    (z : gradedPieceCycles hF₁ k) :
    f.gradedPieceCohomologyMap k (gradedPieceCohomology.mk hF₁ k z) =
      gradedPieceCohomology.mk hF₂ k (f.gradedPieceCyclesMap k z) := rfl
@[simp] theorem gradedPieceCohomologyMap_id
    (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁) (k : ℕ) :
    (FilteredDGLieHom.id hF₁).gradedPieceCohomologyMap k = _root_.LinearMap.id :=
  _root_.LinearMap.ext fun z ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg (gradedPieceCohomology.mk hF₁ k) (Subtype.ext (by simp))
@[simp] theorem gradedPieceCohomologyMap_comp (g : FilteredDGLieHom hF₂ hF₃)
    (f : FilteredDGLieHom hF₁ hF₂) (k : ℕ) : (g.comp f).gradedPieceCohomologyMap k =
      (g.gradedPieceCohomologyMap k).comp (f.gradedPieceCohomologyMap k) :=
  _root_.LinearMap.ext fun z ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg (gradedPieceCohomology.mk hF₃ k) (Subtype.ext (by simp))
/-- A filtered DG Lie morphism `f` is a **filtered quasi-isomorphism** if `gr^k f` induces a
bijection on cohomology `H^*(gr^k F₁) → H^*(gr^k F₂)` for every `k : ℕ`. -/
def IsFilteredDGLieQuasiIso (f : FilteredDGLieHom hF₁ hF₂) : Prop :=
  ∀ k : ℕ, Function.Bijective (f.gradedPieceCohomologyMap k)
@[grind =] theorem isFilteredDGLieQuasiIso_iff (f : FilteredDGLieHom hF₁ hF₂) :
    f.IsFilteredDGLieQuasiIso ↔ ∀ k : ℕ, Function.Bijective (f.gradedPieceCohomologyMap k) :=
  Iff.rfl
theorem isFilteredDGLieQuasiIso_id (hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁) :
    (FilteredDGLieHom.id hF₁).IsFilteredDGLieQuasiIso := fun k ↦ by
  rw [gradedPieceCohomologyMap_id]; exact Function.bijective_id
theorem IsFilteredDGLieQuasiIso.comp {g : FilteredDGLieHom hF₂ hF₃}
    {f : FilteredDGLieHom hF₁ hF₂} (hg : g.IsFilteredDGLieQuasiIso)
    (hf : f.IsFilteredDGLieQuasiIso) : (g.comp f).IsFilteredDGLieQuasiIso := fun k ↦ by
  rw [gradedPieceCohomologyMap_comp]
  simpa only [_root_.LinearMap.coe_comp] using Function.Bijective.comp (hg k) (hf k)
end FilteredDGLieHom
end FilteredDGLieHom

/-! ### 4. Order-by-order Maurer--Cartan obstruction and quasi-isomorphism lifting -/

section InductiveLifting

variable {R : Type uR} {L : Type uL} [CommRing R] [Invertible (2 : R)] [AddCommGroup L]
  [Module R L] {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {s : ℤ}
  {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L} {F : ℕ → Submodule R L}

omit [Invertible (2 : R)] in
private theorem gradedPiece_diff_sub_mem (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ}
    {u : L} (hu : u ∈ F k)
    (hr : filteredGradedPiece.mk F k ⟨u, hu⟩ ∈ _root_.LinearMap.range (gradedPieceDiff hF k)) :
    ∃ y : F k, d y.val - u ∈ F (k + 1) := by
  obtain ⟨ybar, hybar⟩ := hr; obtain ⟨y, rfl⟩ := filteredGradedPiece.mk_surjective F k ybar
  rw [gradedPieceDiff_mk, ← sub_eq_zero, ← map_sub] at hybar
  exact ⟨y, (filteredGradedPiece.mk_eq_zero_iff F k _).mp hybar⟩

omit [Invertible (2 : R)] in
private theorem gradedPieceCohomology_mk_eq_zero_of_sub
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ} {y u : L} (hyF : y ∈ F k)
    (huF : u ∈ F k) (hdu : d u ∈ F (k + 1)) (hsub : d y - u ∈ F (k + 1)) :
    gradedPieceCohomology.mk hF k ⟨filteredGradedPiece.mk F k ⟨u, huF⟩, by
      rw [mem_gradedPieceCycles, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]
      exact hdu⟩ =
      0 :=
  (gradedPieceCohomology.mk_eq_zero_iff hF k _).mpr ⟨filteredGradedPiece.mk F k ⟨y, hyF⟩,
    eq_of_sub_eq_zero <| by
      rw [gradedPieceDiff_mk, ← map_sub, filteredGradedPiece.mk_eq_zero_iff]; exact hsub⟩

omit [Invertible (2 : R)] in
private theorem proj_diff_sub_mem_filtration (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    {k : ℕ} {p : ℤ} {y u : L} (hu : u ∈ ℒ (p + 1)) (hmem : d y - u ∈ F (k + 1)) :
    d (-(DirectSum.decompose ℒ y p : L)) + u ∈ F (k + 1) := by
  have h := hF.filtration_homogeneous (k + 1) (p + 1) hmem
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
    ← hF.toIsDGLieAlgebra.isHomogeneous_d.map_decompose,
    DirectSum.decompose_of_mem_same ℒ hu] at h
  simpa only [map_neg, neg_add_eq_sub, neg_sub] using neg_mem h

private theorem curv_add_mem_filtration_succ (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    {k : ℕ} {x δ : L} (hx1 : x ∈ F 1) (hxdeg : x ∈ ℒ (1 - s)) (hδF : δ ∈ F k)
    (hδdeg : δ ∈ ℒ (1 - s)) (hk : 1 ≤ k)
    (hdδ : d δ + shiftedMCCurvature bracket d x ∈ F (k + 1)) :
    shiftedMCCurvature bracket d (x + δ) ∈ F (k + 1) := by
  rw [shiftedMCCurvature_add hF.toIsGradedLieAlgebra d hxdeg hδdeg,
    show shiftedMCCurvature bracket d x +
        shiftedMCCurvature bracket (shiftedTwistDiff bracket d x) δ =
      (d δ + shiftedMCCurvature bracket d x) + bracket x δ + ⅟(2 : R) • bracket δ δ by
      simp only [shiftedMCCurvature_def, shiftedTwistDiff_apply]; abel]
  exact add_mem (add_mem hdδ (add_comm 1 k ▸ hF.bracket_mem_filtration hx1 hδF))
    (Submodule.smul_mem _ _ (hF.filtration_le_of_le (by omega)
      (hF.bracket_mem_filtration hδF hδF)))

private theorem exists_filtration_limit_of_step (hF : IsFilteredDGLieAlgebra ℒ s bracket d F)
    (hcomp : IsCompleteLieFiltration F) (hsep : IsSeparatedFiltration F) {k₀ : ℕ}
    (P : ℕ → L → Prop) (hF1 : ∀ n x, P n x → x ∈ F 1)
    (hdeg : ∀ n x, P n x → x ∈ ℒ (1 - s))
    (hcurv : ∀ n x, P n x → shiftedMCCurvature bracket d x ∈ F (k₀ + n)) {x₀ : L}
    (hx₀ : P 0 x₀)
    (hstep : ∀ n x, P n x → ∃ x', P (n + 1) x' ∧ x' - x ∈ F (k₀ + n)) :
    ∃ (seq : ℕ → L) (l : L), (∀ n, P n (seq n)) ∧ HasFiltrationLimit F seq l ∧
      l ∈ F 1 ∧ IsShiftedMaurerCartan ℒ s bracket d l ∧ l - x₀ ∈ F k₀ := by
  classical
  let seq : (n : ℕ) → {x : L // P n x} := Nat.rec ⟨x₀, hx₀⟩ fun n p ↦
    ⟨Classical.choose (hstep n p.val p.property), (Classical.choose_spec
        (hstep n p.val p.property)).1⟩
  have hdiff : ∀ n : ℕ, (seq (n + 1)).val - (seq n).val ∈ F (k₀ + n) :=
    fun n ↦ (Classical.choose_spec (hstep n (seq n).val (seq n).property)).2
  obtain ⟨l, hl⟩ := hcomp (fun n ↦ (seq n).val) (isCauchyFiltrationSeq_of_succ fun k ↦ ⟨k,
    fun n hn ↦ hF.filtration_le_of_le (le_trans hn (Nat.le_add_left n k₀)) (hdiff n)⟩)
  obtain ⟨N, hN⟩ := hl k₀
  refine ⟨fun n ↦ (seq n).val, l, fun n ↦ (seq n).property, hl,
    hl.mem_filtration (N₀ := 0) fun n _ ↦ hF1 n _ (seq n).property,
    hl.isShiftedMaurerCartan hF hsep (fun n ↦ hdeg n _ (seq n).property) fun k ↦ ⟨k, fun n hn ↦
      hF.filtration_le_of_le (le_trans hn (Nat.le_add_left n k₀)) (hcurv n _ (seq n).property)⟩, ?_⟩
  rw [show l - x₀ = (l - (seq N).val) + ((seq N).val - x₀) by abel]
  exact add_mem (hN N le_rfl) (sub_mem_of_succ_step F (x := fun m ↦ (seq m).val)
    (fun m _ ↦ hF.filtration_le_of_le (Nat.le_add_right k₀ m) (hdiff m)) le_rfl (Nat.zero_le N))

namespace IsFilteredDGLieAlgebra
/-- General filtration bound: `x ∈ F m ⊓ ℒ (1 - s)` and `curv x ∈ F k` imply
`d (curv x) ∈ F (m + k)`. -/
theorem d_shiftedMCCurvature_mem_filtration [Invertible (3 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {m k : ℕ} {x : L}
    (hxdeg : x ∈ ℒ (1 - s)) (hxm : x ∈ F m) (hcurv : shiftedMCCurvature bracket d x ∈ F k) :
    d (shiftedMCCurvature bracket d x) ∈ F (m + k) := by
  rw [hF.toIsDGLieAlgebra.map_shiftedMCCurvature_eq_neg_bracket hxdeg]
  exact neg_mem (hF.bracket_mem_filtration hxm hcurv)

/-- **Bianchi cycle property modulo `F (k + 1)`**. -/
theorem d_shiftedMCCurvature_mem_filtration_succ [Invertible (3 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ} {x : L}
    (hxdeg : x ∈ ℒ (1 - s)) (hx1 : x ∈ F 1) (hcurv : shiftedMCCurvature bracket d x ∈ F k) :
    d (shiftedMCCurvature bracket d x) ∈ F (k + 1) :=
  add_comm k 1 ▸ hF.d_shiftedMCCurvature_mem_filtration hxdeg hx1 hcurv

/-- The curvature class of `x ∈ F 1 ⊓ ℒ (1 - s)` with `curv x ∈ F k` as a cycle in
`gradedPieceCycles hF k`. -/
noncomputable def shiftedMCCurvatureCycle [Invertible (3 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ} {x : L}
    (hxdeg : x ∈ ℒ (1 - s)) (hx1 : x ∈ F 1) (hcurv : shiftedMCCurvature bracket d x ∈ F k) :
    gradedPieceCycles hF k :=
  ⟨filteredGradedPiece.mk F k ⟨shiftedMCCurvature bracket d x, hcurv⟩, by
    rw [mem_gradedPieceCycles, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]
    exact hF.d_shiftedMCCurvature_mem_filtration_succ hxdeg hx1 hcurv⟩

/-- **One-step Maurer--Cartan lifting**: if `1 ≤ k`, `x ∈ F 1 ⊓ ℒ (1 - s)` has
`curv x ∈ F k`, and `[curv x] = 0` in `H^*(gr^k F)`, then some `δ ∈ F k ⊓ ℒ (1 - s)` gives
`curv (x + δ) ∈ F (k + 1)`. -/
theorem exists_lift_shiftedMCCurvature_succ [Invertible (3 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) {k : ℕ} (hk : 1 ≤ k) {x : L}
    (hxdeg : x ∈ ℒ (1 - s)) (hx1 : x ∈ F 1) (hcurv : shiftedMCCurvature bracket d x ∈ F k)
    (hobs : gradedPieceCohomology.mk hF k (hF.shiftedMCCurvatureCycle hxdeg hx1 hcurv) = 0) :
    ∃ δ : L, δ ∈ F k ∧ δ ∈ ℒ (1 - s) ∧
      x + δ ∈ F 1 ∧ shiftedMCCurvature bracket d (x + δ) ∈ F (k + 1) := by
  obtain ⟨y, hy⟩ := gradedPiece_diff_sub_mem hF hcurv
    ((gradedPieceCohomology.mk_eq_zero_iff hF k _).mp hobs)
  have hδF : -(DirectSum.decompose ℒ y.val (1 - s) : L) ∈ F k :=
    neg_mem (hF.filtration_homogeneous k (1 - s) y.property)
  refine ⟨_, hδF, neg_mem (SetLike.coe_mem _), add_mem hx1 (hF.filtration_le_of_le hk hδF),
    curv_add_mem_filtration_succ hF hx1 hxdeg hδF (neg_mem (SetLike.coe_mem _)) hk
      (proj_diff_sub_mem_filtration hF ((by omega : (1 - s) + 1 = 2 - s) ▸
        hF.toIsDGLieAlgebra.shiftedMCCurvature_mem hxdeg) hy)⟩

/-- **Inductive Maurer--Cartan existence under graded acyclicity** in a complete separated
filtered DG Lie algebra. -/
theorem exists_isShiftedMaurerCartan_of_acyclic [Invertible (3 : R)]
    (hF : IsFilteredDGLieAlgebra ℒ s bracket d F) (hcomp : IsCompleteLieFiltration F)
    (hsep : IsSeparatedFiltration F) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {x₀ : L}
    (hx₀deg : x₀ ∈ ℒ (1 - s)) (hx₀1 : x₀ ∈ F 1)
    (hx₀curv : shiftedMCCurvature bracket d x₀ ∈ F k₀)
    (hacyc : ∀ (k : ℕ), k₀ ≤ k → ∀ z : L, z ∈ F k → z ∈ ℒ (2 - s) →
      d z ∈ F (k + 1) → ∃ y : L, y ∈ F k ∧ d y - z ∈ F (k + 1)) :
    ∃ x : L, x ∈ F 1 ∧ IsShiftedMaurerCartan ℒ s bracket d x ∧ x - x₀ ∈ F k₀ := by
  let P (n : ℕ) (x : L) :=
    x ∈ F 1 ∧ x ∈ ℒ (1 - s) ∧ shiftedMCCurvature bracket d x ∈ F (k₀ + n)
  obtain ⟨_, l, _, _, hl1, hlMC, hdiff⟩ := exists_filtration_limit_of_step hF hcomp hsep P
    (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.2.1) (fun _ _ h ↦ h.2.2)
    ⟨hx₀1, hx₀deg, hx₀curv⟩ fun n x ⟨hx1, hxdeg, hcurv⟩ ↦ by
      have hdc := hF.d_shiftedMCCurvature_mem_filtration_succ hxdeg hx1 hcurv
      obtain ⟨y, hyF, hdy⟩ := hacyc (k₀ + n) (Nat.le_add_right _ _) _ hcurv
        (hF.toIsDGLieAlgebra.shiftedMCCurvature_mem hxdeg) hdc
      obtain ⟨δ, hδF, hδd, hxδ1, hxδc⟩ := hF.exists_lift_shiftedMCCurvature_succ
        (Nat.le_trans hk₀ (Nat.le_add_right _ _)) hxdeg hx1 hcurv
        (gradedPieceCohomology_mk_eq_zero_of_sub hF hyF hcurv hdc hdy)
      exact ⟨x + δ, ⟨hxδ1, add_mem hxdeg hδd, Nat.add_assoc k₀ n 1 ▸ hxδc⟩,
        (add_sub_cancel_left x δ).symm ▸ hδF⟩
  exact ⟨l, hl1, hlMC, hdiff⟩
end IsFilteredDGLieAlgebra

section QuasiIsoLifting
variable {L₁ : Type uL₁} {L₂ : Type uL₂} [AddCommGroup L₁] [AddCommGroup L₂]
  [Module R L₁] [Module R L₂]
  {ℒ₁ : ℤ → Submodule R L₁} {ℒ₂ : ℤ → Submodule R L₂}
  [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
  {bracket₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
  {bracket₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂}
  {d₁ : L₁ →ₗ[R] L₁} {d₂ : L₂ →ₗ[R] L₂}
  {F₁ : ℕ → Submodule R L₁} {F₂ : ℕ → Submodule R L₂}
  {hF₁ : IsFilteredDGLieAlgebra ℒ₁ s bracket₁ d₁ F₁}
  {hF₂ : IsFilteredDGLieAlgebra ℒ₂ s bracket₂ d₂ F₂}

namespace FilteredDGLieHom
/-- Twisting a filtered quasi-isomorphism by `x ∈ F₁ 1` yields a filtered quasi-isomorphism. -/
theorem IsFilteredDGLieQuasiIso.twisted {f : FilteredDGLieHom hF₁ hF₂}
    (hf : f.IsFilteredDGLieQuasiIso) {x : L₁}
    (hx : IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x) (hx1 : x ∈ F₁ 1) :
    (f.twistShiftedMaurerCartan hx).IsFilteredDGLieQuasiIso := fun k ↦ by
  have h1 := gradedPieceDiff_shiftedTwistDiff hF₁ hx hx1 k
  have h2 := gradedPieceDiff_shiftedTwistDiff hF₂
    (f.toDGLieHom.isShiftedMaurerCartan_map hx) (f.map_filtration hx1) k
  refine ⟨fun a b hab ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨za, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨zb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hinj := (hf k).1 (show f.gradedPieceCohomologyMap k
        (gradedPieceCohomology.mk hF₁ k
          ⟨za.val, by rw [mem_gradedPieceCycles, ← h1]; exact za.property⟩) =
        f.gradedPieceCohomologyMap k (gradedPieceCohomology.mk hF₁ k
          ⟨zb.val, by rw [mem_gradedPieceCycles, ← h1]; exact zb.property⟩) by
      rw [← sub_eq_zero, ← map_sub] at hab ⊢
      exact (gradedPieceCohomology.mk_eq_zero_iff hF₂ k _).mpr
        (h2 ▸ (gradedPieceCohomology.mk_eq_zero_iff _ k _).mp hab))
    exact (Submodule.Quotient.eq _).mpr ((mem_gradedPieceBoundaries _ k _).mpr
      (h1.symm ▸ (mem_gradedPieceBoundaries _ k _).mp
        ((Submodule.Quotient.eq (gradedPieceBoundaries hF₁ k)).mp hinj)))
  · obtain ⟨zq, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨p, hp⟩ := (hf k).2 (gradedPieceCohomology.mk hF₂ k
      ⟨zq.val, by rw [mem_gradedPieceCycles, ← h2]; exact zq.property⟩)
    obtain ⟨zp, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    refine ⟨gradedPieceCohomology.mk (hF₁.twisted hx) k
        ⟨zp.val, by rw [mem_gradedPieceCycles, h1]; exact zp.property⟩,
      (Submodule.Quotient.eq _).mpr ((mem_gradedPieceBoundaries _ k _).mpr ?_)⟩
    simpa only [h2, mem_gradedPieceBoundaries, AddSubgroupClass.coe_sub,
      coe_gradedPieceCyclesMap, twistShiftedMaurerCartan_gradedPieceMap]
      using (Submodule.Quotient.eq _).mp hp

omit [Invertible (2 : R)] in
private theorem f_decompose_sub_mem (f : FilteredDGLieHom hF₁ hF₂) {k : ℕ} {p : ℤ}
    {a : L₁} {b : L₂} (hb : b ∈ ℒ₂ p) (hfab : f a - b ∈ F₂ (k + 1)) :
    f (DirectSum.decompose ℒ₁ a p : L₁) - b ∈ F₂ (k + 1) := by
  have h := hF₂.filtration_homogeneous (k + 1) p hfab
  rwa [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
    f.decompose_map p a, DirectSum.decompose_of_mem_same ℒ₂ hb] at h

omit [Invertible (2 : R)] in
/-- **Relative homological lifting on `gr^k`**. -/
theorem exists_rel_lift_mod {f : FilteredDGLieHom hF₁ hF₂} (hfqi : f.IsFilteredDGLieQuasiIso)
    {k : ℕ} (hfsurj : Function.Surjective (f.gradedPieceMap k)) {u : L₁} {v : L₂}
    (huF : u ∈ F₁ k) (huDeg : u ∈ ℒ₁ (2 - s)) (hdu : d₁ u ∈ F₁ (k + 1))
    (hvF : v ∈ F₂ k) (hvDeg : v ∈ ℒ₂ (1 - s)) (hdvu : d₂ v + f u ∈ F₂ (k + 1)) :
    ∃ w : L₁, w ∈ F₁ k ∧ w ∈ ℒ₁ (1 - s) ∧
      d₁ w + u ∈ F₁ (k + 1) ∧ f w - v ∈ F₂ (k + 1) := by
  let uCyc : gradedPieceCycles hF₁ k := ⟨filteredGradedPiece.mk F₁ k ⟨u, huF⟩, by
    rw [mem_gradedPieceCycles, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]; exact hdu⟩
  have hfu0 : f.gradedPieceCohomologyMap k (gradedPieceCohomology.mk hF₁ k uCyc) = 0 :=
    gradedPieceCohomology_mk_eq_zero_of_sub hF₂ (neg_mem hvF) (f.map_filtration huF)
      (f.map_d u ▸ f.map_filtration hdu)
      (by simpa only [map_neg, sub_eq_add_neg, ← neg_add, add_comm (d₂ v)] using neg_mem hdvu)
  obtain ⟨w0raw, hw0bar⟩ := gradedPiece_diff_sub_mem hF₁ huF
    ((gradedPieceCohomology.mk_eq_zero_iff hF₁ k uCyc).mp
      ((hfqi k).1 (hfu0.trans (map_zero _).symm)))
  let w0 : L₁ := -(DirectSum.decompose ℒ₁ w0raw.val (1 - s) : L₁)
  have hw0F : w0 ∈ F₁ k := neg_mem (hF₁.filtration_homogeneous k (1 - s) w0raw.property)
  have hdw0u : d₁ w0 + u ∈ F₁ (k + 1) :=
    proj_diff_sub_mem_filtration hF₁ ((by omega : (1 - s) + 1 = 2 - s) ▸ huDeg) hw0bar
  let c2 : gradedPieceCycles hF₂ k :=
    ⟨filteredGradedPiece.mk F₂ k ⟨v - f w0, sub_mem hvF (f.map_filtration hw0F)⟩, by
      rw [mem_gradedPieceCycles, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]
      change d₂ (v - f w0) ∈ F₂ (k + 1)
      rw [show d₂ (v - f w0) = (d₂ v + f u) - f (d₁ w0 + u) by
        rw [map_sub, map_add, f.map_d]; abel]
      exact sub_mem hdvu (f.map_filtration hdw0u)⟩
  obtain ⟨c1cls, hc1cls⟩ := (hfqi k).2 (gradedPieceCohomology.mk hF₂ k c2)
  obtain ⟨c1, rfl⟩ := Submodule.Quotient.mk_surjective _ c1cls
  obtain ⟨z0raw, hz0raw⟩ := filteredGradedPiece.mk_surjective F₁ k c1.val
  have hz0d : d₁ z0raw.val ∈ F₁ (k + 1) := by
    have hc1 := c1.property
    rwa [mem_gradedPieceCycles, ← hz0raw, gradedPieceDiff_mk,
      filteredGradedPiece.mk_eq_zero_iff] at hc1
  obtain ⟨bbar, hbbar⟩ := (gradedPieceCohomology.mk_eq_zero_iff hF₂ k _).mp
    (show gradedPieceCohomology.mk hF₂ k (f.gradedPieceCyclesMap k c1 - c2) = 0 from by
      rw [gradedPieceCohomology.mk, Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hc1cls)
  obtain ⟨braw, rfl⟩ := filteredGradedPiece.mk_surjective F₂ k bbar
  rw [Submodule.coe_sub, coe_gradedPieceCyclesMap, ← hz0raw, gradedPieceMap_mk,
    gradedPieceDiff_mk, ← sub_eq_zero, ← map_sub, ← map_sub,
    filteredGradedPiece.mk_eq_zero_iff] at hbbar
  let z : L₁ := (DirectSum.decompose ℒ₁ z0raw.val (1 - s) : L₁)
  have hdz : d₁ z ∈ F₁ (k + 1) := by
    have hc := hF₁.filtration_homogeneous (k + 1) (2 - s) hz0d
    rwa [show (2 - s : ℤ) = (1 - s) + 1 by omega,
      ← hF₁.toIsDGLieAlgebra.isHomogeneous_d.map_decompose] at hc
  let b : L₂ := (DirectSum.decompose ℒ₂ braw.val (-s) : L₂)
  have hdb : f z - (v - f w0) - d₂ b ∈ F₂ (k + 1) := by
    have hc := hF₂.filtration_homogeneous (k + 1) (1 - s) hbbar
    change (DirectSum.decompose ℒ₂ (d₂ braw.val - (f z0raw.val - (v - f w0))) (1 - s) : L₂) ∈
      F₂ (k + 1) at hc
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      show (DirectSum.decompose ℒ₂ (d₂ braw.val) (1 - s) : L₂) = d₂ b by
        rw [show (1 - s : ℤ) = (-s) + 1 by omega,
          ← hF₂.toIsDGLieAlgebra.isHomogeneous_d.map_decompose],
      f.decompose_map (1 - s) z0raw.val, DirectSum.decompose_of_mem_same ℒ₂
        (sub_mem hvDeg (f.map_mem (neg_mem (SetLike.coe_mem _))))] at hc
    simpa only [neg_sub, sub_sub] using neg_mem hc
  obtain ⟨btildebar, hbtildebar⟩ :=
    hfsurj (filteredGradedPiece.mk F₂ k ⟨b, hF₂.filtration_homogeneous k (-s) braw.property⟩)
  obtain ⟨btilderaw, rfl⟩ := filteredGradedPiece.mk_surjective F₁ k btildebar
  rw [gradedPieceMap_mk, ← sub_eq_zero, ← map_sub, filteredGradedPiece.mk_eq_zero_iff] at hbtildebar
  let btilde : L₁ := (DirectSum.decompose ℒ₁ btilderaw.val (-s) : L₁)
  refine ⟨w0 + z - d₁ btilde,
    sub_mem (add_mem hw0F (hF₁.filtration_homogeneous k (1 - s) z0raw.property))
      (hF₁.map_mem_filtration (hF₁.filtration_homogeneous k (-s) btilderaw.property)),
    sub_mem (add_mem (neg_mem (SetLike.coe_mem _)) (SetLike.coe_mem _))
      ((by omega : (-s) + 1 = 1 - s) ▸
        hF₁.toIsDGLieAlgebra.map_mem (SetLike.coe_mem _)), ?_, ?_⟩
  · rw [show d₁ (w0 + z - d₁ btilde) + u = (d₁ w0 + u) + d₁ z - d₁ (d₁ btilde) by
      simp only [map_sub, map_add]; abel, hF₁.sq_zero, sub_zero]; exact add_mem hdw0u hdz
  · rw [show f (w0 + z - d₁ btilde) - v = (f z - (v - f w0) - d₂ b) - d₂ (f btilde - b) by
      simp only [map_sub, map_add, f.map_d]; abel]
    exact sub_mem hdb
      (hF₂.map_mem_filtration (f.f_decompose_sub_mem (SetLike.coe_mem _) hbtildebar))

/-- **One-step Maurer--Cartan lifting across a surjective filtered quasi-isomorphism**. -/
theorem exists_mc_lift_succ_mod [Invertible (3 : R)] {f : FilteredDGLieHom hF₁ hF₂}
    (hfqi : f.IsFilteredDGLieQuasiIso) {k : ℕ} (hk : 1 ≤ k)
    (hfsurj : Function.Surjective (f.gradedPieceMap k))
    {x : L₁} (hx1 : x ∈ F₁ 1) (hxDeg : x ∈ ℒ₁ (1 - s))
    (hxcurv : shiftedMCCurvature bracket₁ d₁ x ∈ F₁ k)
    {y : L₂} (hy1 : y ∈ F₂ 1) (hyDeg : y ∈ ℒ₂ (1 - s))
    (hycurv : shiftedMCCurvature bracket₂ d₂ y ∈ F₂ (k + 1)) (hxy : f x - y ∈ F₂ k) :
    ∃ δ : L₁, δ ∈ F₁ k ∧ δ ∈ ℒ₁ (1 - s) ∧ x + δ ∈ F₁ 1 ∧
      shiftedMCCurvature bracket₁ d₁ (x + δ) ∈ F₁ (k + 1) ∧
      f (x + δ) - y ∈ F₂ (k + 1) := by
  have hdvu : d₂ (y - f x) + f (shiftedMCCurvature bracket₁ d₁ x) ∈ F₂ (k + 1) := by
    rw [show d₂ (y - f x) + f (shiftedMCCurvature bracket₁ d₁ x) =
        shiftedMCCurvature bracket₂ d₂ y + ⅟(2 : R) • bracket₂ (f x - y) (f x + y) by
      rw [← hF₂.toIsGradedLieAlgebra.bracket_sub_bracket_self (f.map_mem hxDeg) hyDeg]
      simp only [shiftedMCCurvature_def, map_sub, map_add, map_smul, f.map_d, f.map_bracket,
        smul_sub]; abel]
    exact add_mem hycurv (Submodule.smul_mem _ _ (by
      simpa only [add_comm k 1] using hF₂.bracket_mem_filtration hxy
        (add_mem (f.map_filtration hx1) hy1)))
  obtain ⟨δ, hδF, hδDeg, hdδu, hfδv⟩ := f.exists_rel_lift_mod hfqi hfsurj hxcurv
    (hF₁.toIsDGLieAlgebra.shiftedMCCurvature_mem hxDeg)
    (hF₁.d_shiftedMCCurvature_mem_filtration_succ hxDeg hx1 hxcurv)
    (neg_sub (f x) y ▸ neg_mem hxy) (sub_mem hyDeg (f.map_mem hxDeg)) hdvu
  refine ⟨δ, hδF, hδDeg, add_mem hx1 (hF₁.filtration_le_of_le hk hδF),
    curv_add_mem_filtration_succ hF₁ hx1 hxDeg hδF hδDeg hk hdδu, ?_⟩
  rwa [show f (x + δ) - y = f δ - (y - f x) by rw [map_add]; abel]

/-- **Complete Maurer--Cartan lifting across a surjective filtered quasi-isomorphism**. -/
theorem exists_isShiftedMaurerCartan_lift [Invertible (3 : R)]
    {f : FilteredDGLieHom hF₁ hF₂} (hfqi : f.IsFilteredDGLieQuasiIso)
    (hfsurj : ∀ k : ℕ, 1 ≤ k → Function.Surjective (f.gradedPieceMap k))
    (hcomp₁ : IsCompleteLieFiltration F₁) (hsep₁ : IsSeparatedFiltration F₁)
    (hsep₂ : IsSeparatedFiltration F₂) {y : L₂} (hy1 : y ∈ F₂ 1)
    (hyMC : IsShiftedMaurerCartan ℒ₂ s bracket₂ d₂ y) :
    ∃ x : L₁, x ∈ F₁ 1 ∧ IsShiftedMaurerCartan ℒ₁ s bracket₁ d₁ x ∧
      f x = y := by
  let P (n : ℕ) (x : L₁) := x ∈ F₁ 1 ∧ x ∈ ℒ₁ (1 - s) ∧
    shiftedMCCurvature bracket₁ d₁ x ∈ F₁ (1 + n) ∧ f x - y ∈ F₂ (1 + n)
  obtain ⟨seq, l, hseq, hl, hl1, hlMC, _⟩ :=
    exists_filtration_limit_of_step hF₁ hcomp₁ hsep₁ P
      (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.2.1) (fun _ _ h ↦ h.2.2.1)
      ⟨zero_mem _, zero_mem _, by simp, by simpa using neg_mem hy1⟩
      fun n x ⟨hx1, hxDeg, hxcurv, hxy⟩ ↦ by
        obtain ⟨δ, hδF, hδDeg, hxδ1, hxδcurv, hfxy⟩ := f.exists_mc_lift_succ_mod hfqi
          (Nat.le_add_right 1 n) (hfsurj (1 + n) (Nat.le_add_right 1 n)) hx1 hxDeg hxcurv
          hy1 hyMC.mem (hyMC.shiftedMCCurvature_eq_zero ▸ zero_mem _) hxy
        exact ⟨x + δ, ⟨hxδ1, add_mem hxDeg hδDeg, Nat.add_assoc 1 n 1 ▸ hxδcurv,
          Nat.add_assoc 1 n 1 ▸ hfxy⟩, (add_sub_cancel_left x δ).symm ▸ hδF⟩
  refine ⟨l, hl1, hlMC, sub_eq_zero.mp <| isSeparatedFiltration_iff.mp hsep₂ _ fun k ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := (hl.map_linearMap f.toDGLieHom.toLinearMap
    (fun m _ hm ↦ f.map_filtration hm)) k
  rw [show f l - y = (f l - f (seq (max N₁ k))) + (f (seq (max N₁ k)) - y) by abel]
  exact add_mem (hN₁ _ (le_max_left _ _)) (hF₂.filtration_le_of_le
    (le_trans (le_max_right N₁ k) (Nat.le_add_left _ 1)) (hseq (max N₁ k)).2.2.2)
end FilteredDGLieHom
end QuasiIsoLifting
end InductiveLifting

/-! ### 5. Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses
variable (R : Type*) [CommRing R]

private def twoDegGrading (s : ℤ) : ℤ → Submodule R (R × R)
  | p => if p = 1 - s then _root_.LinearMap.range (_root_.LinearMap.inl R R R)
    else if p = 2 - s then _root_.LinearMap.range (_root_.LinearMap.inr R R R) else ⊥
private theorem twoDeg_one {s : ℤ} {x : R × R} :
    x ∈ twoDegGrading R s (1 - s) ↔ x.2 = 0 := by
  simp only [twoDegGrading, ↓reduceIte]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj h).2.symm, fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩
private theorem twoDeg_two {s : ℤ} {x : R × R} :
    x ∈ twoDegGrading R s (2 - s) ↔ x.1 = 0 := by
  simp only [twoDegGrading, show (2 - s : ℤ) ≠ 1 - s by omega, ↓reduceIte]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj h).1.symm, fun h ↦ ⟨x.2, Prod.ext h.symm rfl⟩⟩
private theorem twoDeg_ne_one_fst {s p : ℤ} {x : R × R} (hp : p ≠ 1 - s)
    (hx : x ∈ twoDegGrading R s p) : x.1 = 0 := by
  by_cases h2 : p = 2 - s
  · subst h2; exact (twoDeg_two R).mp hx
  · simp only [twoDegGrading, hp, h2, ↓reduceIte, Submodule.mem_bot] at hx; simp [hx]

@[instance_reducible]
private noncomputable def twoDegDecomp (s : ℤ) : DirectSum.Decomposition (twoDegGrading R s) :=
  let p1 := ((_root_.LinearMap.inl R R R).comp (_root_.LinearMap.fst R R R)).codRestrict
    (twoDegGrading R s (1 - s)) fun _ ↦ (twoDeg_one R).mpr rfl
  let p2 := ((_root_.LinearMap.inr R R R).comp (_root_.LinearMap.snd R R R)).codRestrict
    (twoDegGrading R s (2 - s)) fun _ ↦ (twoDeg_two R).mpr rfl
  let dec : R × R →ₗ[R] ⨁ p : ℤ, ↥(twoDegGrading R s p) :=
    (DirectSum.lof R ℤ _ (1 - s)).comp p1 + (DirectSum.lof R ℤ _ (2 - s)).comp p2
  DirectSum.Decomposition.ofLinearMap (twoDegGrading R s) dec
    (_root_.LinearMap.ext fun _ ↦ by ext <;> simp [dec, p1, p2])
    (DirectSum.linearMap_ext R fun k ↦ _root_.LinearMap.ext fun x ↦ by
      simp only [_root_.LinearMap.comp_apply, DirectSum.coeLinearMap_lof, _root_.LinearMap.id_apply]
      rcases eq_or_ne k (1 - s) with rfl | hk1
      · have h := (twoDeg_one R).mp x.property
        simp [dec, show p1 x.val = x from Subtype.ext (Prod.ext rfl h.symm),
          show p2 x.val = 0 from Subtype.ext (Prod.ext rfl h)]
      · rcases eq_or_ne k (2 - s) with rfl | hk2
        · have h := (twoDeg_two R).mp x.property
          simp [dec, show p1 x.val = 0 from Subtype.ext (Prod.ext h rfl),
            show p2 x.val = x from Subtype.ext (Prod.ext h.symm rfl)]
        · have h := x.property
          simp only [twoDegGrading, hk1, hk2, ↓reduceIte, Submodule.mem_bot] at h
          have hx' : x = 0 := Subtype.ext (by simp [h])
          subst hx'; simp)
attribute [local instance] twoDegDecomp

private def twoStepFiltration : ℕ → Submodule R (R × R)
  | 0 => ⊤ | 1 => ⊤ | 2 => _root_.LinearMap.range (_root_.LinearMap.inr R R R) | _ + 3 => ⊥
private def twoStepDiff : R × R →ₗ[R] R × R where
  toFun p := (0, -p.1)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp
private def twoStepBracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  _root_.LinearMap.mk₂ R (fun x y ↦ (0, 2 * (x.1 * y.1)))
    (fun _ _ _ ↦ by ext <;> simp [add_mul, mul_add]) (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp; ring)
private theorem twoStepBracket_eq_zero_of_fst {x y : R × R} (hx : x.1 = 0) :
    twoStepBracket R x y = 0 ∧ twoStepBracket R y x = 0 :=
  ⟨by ext <;> simp [twoStepBracket, hx], by ext <;> simp [twoStepBracket, hx]⟩
private theorem twoStepFiltration_hom (s : ℤ) (k : ℕ) :
    DirectSum.SetLike.IsHomogeneous (twoDegGrading R s) (twoStepFiltration R k) := by
  classical
  intro p x hx; match k with
  | 0 | 1 => exact Submodule.mem_top
  | 2 =>
    obtain ⟨b, rfl⟩ := hx; by_cases h2 : p = 2 - s
    · subst h2; rw [DirectSum.decompose_of_mem_same _ ((twoDeg_two R).mpr rfl)]; exact ⟨b, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne _ ((twoDeg_two R).mpr rfl) (Ne.symm h2)]; exact zero_mem _
  | _ + 3 => rw [twoStepFiltration, Submodule.mem_bot] at hx; subst hx; simp

private theorem twoStep_isGradedLie (s : ℤ) :
    IsGradedLieAlgebra (twoDegGrading R s) s (twoStepBracket R) where
  bracket_mem {p q _ _} hx hy := by
    by_cases hp : p = 1 - s
    · by_cases hq : q = 1 - s
      · subst hp hq; exact (by omega : (1 - s) + (1 - s) + s = 2 - s) ▸ (twoDeg_two R).mpr rfl
      · exact (twoStepBracket_eq_zero_of_fst R (twoDeg_ne_one_fst R hq hy)).2 ▸ zero_mem _
    · exact (twoStepBracket_eq_zero_of_fst R (twoDeg_ne_one_fst R hp hx)).1 ▸ zero_mem _
  skew {p q x y} hx hy := by
    by_cases hp : p = 1 - s
    · by_cases hq : q = 1 - s
      · subst hp hq; rw [show (1 - s + s) * (1 - s + s) = 1 by ring, Int.negOnePow_one,
          Units.neg_smul, one_smul, neg_neg]; ext <;> simp [twoStepBracket, mul_comm x.1 y.1]
      · obtain ⟨h1, h2⟩ := twoStepBracket_eq_zero_of_fst R (twoDeg_ne_one_fst R hq hy)
        rw [h1, h2, smul_zero, neg_zero]
    · obtain ⟨h1, h2⟩ := twoStepBracket_eq_zero_of_fst R (twoDeg_ne_one_fst R hp hx)
      rw [h1, h2, smul_zero, neg_zero]
  jacobi {_ _ _ _ _ _} _ _ _ := by
    simp only [show ∀ a b c : R × R, twoStepBracket R a (twoStepBracket R b c) = 0 from
      fun _ _ _ ↦ by ext <;> simp [twoStepBracket], show ∀ a b c : R × R,
      twoStepBracket R (twoStepBracket R a b) c = 0 from
      fun _ _ _ ↦ by ext <;> simp [twoStepBracket], smul_zero, add_zero]

private theorem twoStep_succ_le : ∀ k : ℕ, twoStepFiltration R (k + 1) ≤ twoStepFiltration R k
  | 0 => le_rfl | 1 => le_top | 2 => bot_le | _ + 3 => bot_le
private theorem twoStep_bracket_mem : ∀ ⦃j k : ℕ⦄ ⦃x y : R × R⦄,
    x ∈ twoStepFiltration R j → y ∈ twoStepFiltration R k →
    twoStepBracket R x y ∈ twoStepFiltration R (j + k)
  | 0, 0, _, _, _, _ | 0, 1, _, _, _, _ | 1, 0, _, _, _, _ => Submodule.mem_top
  | 1, 1, x, y, _, _ => ⟨2 * (x.1 * y.1), rfl⟩
  | 0, 2, _, y, _, ⟨_, hb⟩ | 1, 2, _, y, _, ⟨_, hb⟩ =>
    (twoStepBracket_eq_zero_of_fst R (x := y) (hb ▸ rfl)).2 ▸ zero_mem _
  | 2, _, x, _, ⟨_, hb⟩, _ =>
    (twoStepBracket_eq_zero_of_fst R (x := x) (hb ▸ rfl)).1 ▸ zero_mem _
  | _ + 3, _, _, _, hx, _ => by rw [twoStepFiltration, Submodule.mem_bot] at hx; subst hx; simp
  | _, _ + 3, _, _, _, hy => by rw [twoStepFiltration, Submodule.mem_bot] at hy; subst hy; simp
private theorem twoStep_isFiltered_zero (s : ℤ)
    {br : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)}
    (hbr : IsGradedLieAlgebra (twoDegGrading R s) s br)
    (hbf : ∀ ⦃j k : ℕ⦄ ⦃x y : R × R⦄, x ∈ twoStepFiltration R j →
      y ∈ twoStepFiltration R k → br x y ∈ twoStepFiltration R (j + k)) :
    IsFilteredDGLieAlgebra (twoDegGrading R s) s br (0 : R × R →ₗ[R] R × R)
      (twoStepFiltration R) :=
  isFilteredDGLieAlgebra_of_succ (isDGLieAlgebra_zero hbr) rfl (twoStep_succ_le R)
    (twoStepFiltration_hom R s) (fun _ _ _ ↦ zero_mem _) hbf

/-- **Positive abelian filtered DG Lie witness**: on `R × R` with `bracket = 0`, `d = 0`, and a
separated complete filtration, `(1, 0)` is a nonzero shifted Maurer--Cartan element. -/
theorem witness_filteredDGLie_abelian_unobstructed [Nontrivial R] [Invertible (2 : R)] (s : ℤ) :
    ∃ (ℒ : ℤ → Submodule R (R × R)) (_ : DirectSum.Decomposition ℒ)
      (F : ℕ → Submodule R (R × R)),
      IsFilteredDGLieAlgebra ℒ s 0 (0 : R × R →ₗ[R] R × R) F ∧ IsSeparatedFiltration F ∧
      IsCompleteLieFiltration F ∧ ∃ x : R × R, x ∈ F 1 ∧ x ≠ 0 ∧
        IsShiftedMaurerCartan ℒ s 0 (0 : R × R →ₗ[R] R × R) x :=
  ⟨twoDegGrading R s, twoDegDecomp R s, twoStepFiltration R,
    twoStep_isFiltered_zero R s (isGradedLieAlgebra_zero _ s) (fun _ _ _ _ _ _ ↦ zero_mem _),
    isSeparatedFiltration_iff.mpr fun _ hx ↦ by simpa [twoStepFiltration] using hx 3,
    fun seq hseq ↦ let ⟨N, hN⟩ := hseq 3
      ⟨seq N, fun _ ↦ ⟨N, fun n hn ↦ by
        have hm := hN N n le_rfl hn
        rw [twoStepFiltration, Submodule.mem_bot] at hm; rw [hm]; exact zero_mem _⟩⟩,
    (1, 0), Submodule.mem_top, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0),
    (twoDeg_one R).mpr rfl, by simp⟩

/-- **Positive non-abelian 2-step nilpotent filtered DG Lie witness** with nonzero bracket,
differential, filtration, and Maurer--Cartan element `(1, 0)`. -/
theorem witness_filteredDGLie_nilpotent_mc [Nontrivial R] [Invertible (2 : R)] (s : ℤ) :
    ∃ (ℒ : ℤ → Submodule R (R × R)) (_ : DirectSum.Decomposition ℒ)
      (bracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) (d : R × R →ₗ[R] R × R)
      (F : ℕ → Submodule R (R × R)),
      IsFilteredDGLieAlgebra ℒ s bracket d F ∧ bracket ≠ 0 ∧ d ≠ 0 ∧
      ∃ x : R × R, x ∈ F 1 ∧ x ≠ 0 ∧ IsShiftedMaurerCartan ℒ s bracket d x := by
  have hDG : IsDGLieAlgebra (twoDegGrading R s) s (twoStepBracket R) (twoStepDiff R) :=
    { toIsGradedLieAlgebra := twoStep_isGradedLie R s
      map_mem := fun {p x} hx ↦ by
        by_cases hp : p = 1 - s
        · subst hp; exact (by omega : (1 - s) + 1 = 2 - s) ▸ (twoDeg_two R).mpr rfl
        · rw [show twoStepDiff R x = 0 by ext <;> simp [twoStepDiff, twoDeg_ne_one_fst R hp hx]]
          exact zero_mem _
      sq_zero := fun _ ↦ by ext <;> simp [twoStepDiff]
      leibniz := fun {_ x} _ y ↦ by ext <;> simp [twoStepDiff, twoStepBracket] }
  have hF := isFilteredDGLieAlgebra_of_succ hDG rfl (twoStep_succ_le R) (twoStepFiltration_hom R s)
    (fun k _ hx ↦ match k with
      | 0 | 1 => Submodule.mem_top | 2 => ⟨-_, rfl⟩
      | _ + 3 => by rw [twoStepFiltration, Submodule.mem_bot] at hx; subst hx; simp)
    (twoStep_bracket_mem R)
  refine ⟨twoDegGrading R s, twoDegDecomp R s, twoStepBracket R, twoStepDiff R,
    twoStepFiltration R, hF,
    fun h0 ↦ (one_ne_zero (α := R)) <| by
      have h := _root_.LinearMap.congr_fun (_root_.LinearMap.congr_fun h0 (1, 0)) (1, 0)
      simpa [twoStepBracket, invOf_mul_self] using congrArg (⅟(2 : R) * Prod.snd ·) h,
    fun h0 ↦ (one_ne_zero (α := R)) <| by
      simpa [twoStepDiff] using congrArg Prod.snd (_root_.LinearMap.congr_fun h0 (1, 0)),
    (1, 0), Submodule.mem_top, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0),
    (twoDeg_one R).mpr rfl, ?_⟩
  rw [shiftedMCCurvature_def]; ext
  · simp [twoStepDiff, twoStepBracket]
  · change -1 + ⅟(2 : R) • (2 * (1 * 1)) = 0
    rw [mul_one, mul_one, smul_eq_mul, invOf_mul_self, neg_add_cancel]

/-- **Negative obstructed witness**: an approximate Maurer--Cartan element
`(1, 0) ∈ F 1 ⊓ ℒ (1 - s)` whose curvature `(0, 1) ∈ F 2` represents a nonzero class in
`H^*(gr^2 F)` and admits no lift `δ ∈ F 2 ⊓ ℒ (1 - s)` with `curv ((1, 0) + δ) ∈ F 3`. -/
theorem witness_filteredDGLie_obstructed [Nontrivial R] [Invertible (2 : R)] (s : ℤ) :
    ∃ (ℒ : ℤ → Submodule R (R × R)) (hdec : DirectSum.Decomposition ℒ)
      (bracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) (d : R × R →ₗ[R] R × R)
      (F : ℕ → Submodule R (R × R))
      (hF : @IsFilteredDGLieAlgebra R (R × R) _ _ _ ℒ hdec s bracket d F) (x : R × R)
      (hcurv : shiftedMCCurvature bracket d x ∈ F 2), x ∈ F 1 ∧ x ∈ ℒ (1 - s) ∧
      (∃ c : gradedPieceCycles hF 2,
        (c : filteredGradedPiece F 2) = filteredGradedPiece.mk F 2 ⟨_, hcurv⟩ ∧
        gradedPieceCohomology.mk hF 2 c ≠ 0) ∧
      (∀ δ : R × R, δ ∈ F 2 → δ ∈ ℒ (1 - s) →
        shiftedMCCurvature bracket d (x + δ) ∉ F 3) := by
  have hF := twoStep_isFiltered_zero R s (twoStep_isGradedLie R s) (twoStep_bracket_mem R)
  have hcurv : ∀ b : R, shiftedMCCurvature (twoStepBracket R)
      (0 : R × R →ₗ[R] R × R) (1, b) = (0, 1) := fun _ ↦ by
    rw [shiftedMCCurvature_zero_differential]; ext
    · simp [twoStepBracket]
    · change ⅟(2 : R) • (2 * (1 * 1)) = 1; rw [mul_one, mul_one, smul_eq_mul, invOf_mul_self]
  have hmem2 : shiftedMCCurvature (twoStepBracket R) (0 : R × R →ₗ[R] R × R) (1, 0) ∈
      twoStepFiltration R 2 := hcurv 0 ▸ ⟨1, rfl⟩
  let c : gradedPieceCycles hF 2 := ⟨filteredGradedPiece.mk (twoStepFiltration R) 2 ⟨_, hmem2⟩, by
    rw [mem_gradedPieceCycles, gradedPieceDiff_mk, filteredGradedPiece.mk_eq_zero_iff]
    exact zero_mem _⟩
  refine ⟨twoDegGrading R s, twoDegDecomp R s, twoStepBracket R, 0, twoStepFiltration R, hF,
    (1, 0), hmem2, Submodule.mem_top, (twoDeg_one R).mpr rfl, ⟨c, rfl, fun h0 ↦ by
      obtain ⟨w, hw⟩ := (gradedPieceCohomology.mk_eq_zero_iff hF 2 c).mp h0
      obtain ⟨_, rfl⟩ := filteredGradedPiece.mk_surjective (twoStepFiltration R) 2 w
      rw [gradedPieceDiff_mk] at hw
      have h0eq := (filteredGradedPiece.mk_eq_zero_iff (twoStepFiltration R) 2 _).mp
        (hw.symm.trans (Submodule.Quotient.mk_zero _))
      change shiftedMCCurvature (twoStepBracket R) (0 : R × R →ₗ[R] R × R) (1, 0) ∈
        twoStepFiltration R 3 at h0eq
      rw [hcurv 0, twoStepFiltration, Submodule.mem_bot] at h0eq
      exact one_ne_zero (congrArg Prod.snd h0eq)⟩,
    fun δ ⟨b, hb⟩ _ hmem3 ↦ by
      rw [show ((1 : R), (0 : R)) + δ = (1, b) from by rw [← hb]; ext <;> simp,
        hcurv b, twoStepFiltration, Submodule.mem_bot] at hmem3
      exact one_ne_zero (congrArg Prod.snd hmem3)⟩
end SeparationWitnesses
end TauCeti
