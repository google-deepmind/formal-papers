module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.BilinearForm.CharTwo
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic-Radical Bases and Alternating Matrix Congruence Normal Forms

For a possibly degenerate alternating bilinear form `B : LinearMap.BilinForm R M` over a
commutative ring `R`, a **symplectic-radical basis** consists of `k` hyperbolic pairs
`(e i, f i)` (`B (e i) (f j) = δ_{i j}`, `B (e i) (e j) = B (f i) (f j) = 0`) together with `d`
vectors `h l ∈ LinearMap.ker B` whose combined family forms a basis of `M`. Over any field `K`, we
prove that every finite-dimensional alternating bilinear space admits a symplectic-radical basis by
splitting `LinearMap.ker B` and pulling back a symplectic basis from the nondegenerate quotient
`V ⧸ LinearMap.ker B`, and deduce Lang's matrix congruence normal form `Sᵀ * M * S = J_{k, d}` for
alternating matrices in arbitrary characteristic (along with characteristic-`2` and `ZMod 2`
specializations and a rank-`2` degenerate example on `Fin 3 → ZMod 2`).

## Main declarations

* `LinearMap.BilinForm.symplecticRadicalFamily`, `LinearMap.BilinForm.IsSymplecticRadicalBasis`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.basis`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.kerBasis`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.apply_f_e`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.span_range_eq_ker`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.finrank_ker_eq`,
  `LinearMap.BilinForm.IsSymplecticRadicalBasis.finrank_eq`: symplectic-radical families and bases,
  coordinate extraction, radical span equality, and dimension formulas.
* `LinearMap.BilinForm.IsAlt.exists_isSymplecticRadicalBasis`: existence of symplectic-radical
  bases on finite-dimensional alternating bilinear spaces over any field.
* `Matrix.altBlock`, `Matrix.altNormalForm`,
  `Matrix.altNormalForm_submatrix_two_by_two_charTwo`,
  `Matrix.exists_isUnit_det_transpose_mul_self_eq_altNormalForm`,
  `Matrix.exists_isUnit_det_transpose_mul_self_eq_altNormalForm_of_charTwo`,
  `Matrix.exists_det_eq_one_transpose_mul_self_eq_altNormalForm_zmod2`: alternating block-diagonal
  normal-form matrices and matrix congruence normal form theorems.
* `Matrix.degAltMatrixFin3ZMod2`, `Matrix.degAltCongrFin3ZMod2`,
  `Matrix.degAltCongrFin3ZMod2_transpose_mul_eq_altNormalForm`,
  `LinearMap.BilinForm.isSymplecticRadicalBasis_degAltMatrixFin3ZMod2`: concrete degenerate
  rank-`2` example on `Fin 3 → ZMod 2` with `k = 1, d = 1`.

## References

* Ahmet Seven, İbrahim Ünal, *Congruence invariants of matrix mutation*, arXiv:2403.10626 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap.BilinForm

/-! ### 1. Symplectic-radical families and bases -/

section SymplecticRadicalFamily

variable {M : Type*} {k d : ℕ}

/-- Combined vector family `(e, f, h) : (Fin k ⊕ Fin k) ⊕ Fin d → M` sending `.inl (.inl i)` to
`e i`, `.inl (.inr i)` to `f i`, and `.inr l` to `h l`. -/
@[expose]
def symplecticRadicalFamily (e f : Fin k → M) (h : Fin d → M) :
    (Fin k ⊕ Fin k) ⊕ Fin d → M :=
  Sum.elim (Sum.elim e f) h

/-- Explicit definition of `symplecticRadicalFamily`. -/
theorem symplecticRadicalFamily_def (e f : Fin k → M) (h : Fin d → M) :
    symplecticRadicalFamily e f h = Sum.elim (Sum.elim e f) h := rfl

@[simp, grind =]
theorem symplecticRadicalFamily_inl_inl (e f : Fin k → M) (h : Fin d → M) (i : Fin k) :
    symplecticRadicalFamily e f h (.inl (.inl i)) = e i := rfl

@[simp, grind =]
theorem symplecticRadicalFamily_inl_inr (e f : Fin k → M) (h : Fin d → M) (i : Fin k) :
    symplecticRadicalFamily e f h (.inl (.inr i)) = f i := rfl

@[simp, grind =]
theorem symplecticRadicalFamily_inr (e f : Fin k → M) (h : Fin d → M) (l : Fin d) :
    symplecticRadicalFamily e f h (.inr l) = h l := rfl

end SymplecticRadicalFamily

section SymplecticRadicalCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {k d : ℕ} {e f : Fin k → M} {h : Fin d → M}

/-- Predicate stating that `(e, f, h)` is a symplectic-radical basis of `(M, B)`: the combined
family `symplecticRadicalFamily e f h` is an `R`-basis of `M`, `B (e i) (f j) = δ_{i j}`,
`B (e i) (e j) = B (f i) (f j) = 0`, and each `h l` lies in `LinearMap.ker B`.

Note that this predicate only constrains `B (e i) (f j)` and left-radical membership
`h l ∈ LinearMap.ker B`; when `B.IsAlt`, this additionally determines `B (f j) (e i) = -δ_{i j}`
(see `apply_f_e`) and right-radical vanishing `B x (h l) = 0` (see `apply_h_right`). -/
@[expose]
def IsSymplecticRadicalBasis (B : LinearMap.BilinForm R M) {k d : ℕ}
    (e f : Fin k → M) (h : Fin d → M) : Prop :=
  LinearIndependent R (symplecticRadicalFamily e f h) ∧
    Submodule.span R (Set.range (symplecticRadicalFamily e f h)) = ⊤ ∧
    (∀ i j : Fin k, B (e i) (f j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin k, B (e i) (e j) = 0) ∧
    (∀ i j : Fin k, B (f i) (f j) = 0) ∧
    (∀ l : Fin d, h l ∈ LinearMap.ker B)

/-- Explicit definition of `IsSymplecticRadicalBasis`. -/
theorem isSymplecticRadicalBasis_def (B : LinearMap.BilinForm R M)
    (e f : Fin k → M) (h : Fin d → M) :
    IsSymplecticRadicalBasis B e f h =
      (LinearIndependent R (symplecticRadicalFamily e f h) ∧
        Submodule.span R (Set.range (symplecticRadicalFamily e f h)) = ⊤ ∧
        (∀ i j : Fin k, B (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ i j : Fin k, B (e i) (e j) = 0) ∧
        (∀ i j : Fin k, B (f i) (f j) = 0) ∧
        (∀ l : Fin d, h l ∈ LinearMap.ker B)) := rfl

theorem isSymplecticRadicalBasis_iff :
    IsSymplecticRadicalBasis B e f h ↔
      LinearIndependent R (symplecticRadicalFamily e f h) ∧
        Submodule.span R (Set.range (symplecticRadicalFamily e f h)) = ⊤ ∧
        (∀ i j : Fin k, B (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ i j : Fin k, B (e i) (e j) = 0) ∧
        (∀ i j : Fin k, B (f i) (f j) = 0) ∧
        (∀ l : Fin d, h l ∈ LinearMap.ker B) := Iff.rfl

namespace IsSymplecticRadicalBasis

theorem linearIndependent (hb : IsSymplecticRadicalBasis B e f h) :
    LinearIndependent R (symplecticRadicalFamily e f h) := hb.1

theorem span_eq_top (hb : IsSymplecticRadicalBasis B e f h) :
    Submodule.span R (Set.range (symplecticRadicalFamily e f h)) = ⊤ := hb.2.1

theorem apply_e_f (hb : IsSymplecticRadicalBasis B e f h) (i j : Fin k) :
    B (e i) (f j) = if i = j then 1 else 0 := hb.2.2.1 i j

theorem apply_e_f_self (hb : IsSymplecticRadicalBasis B e f h) (i : Fin k) :
    B (e i) (f i) = 1 := by
  simpa using hb.apply_e_f i i

theorem apply_e_f_of_ne (hb : IsSymplecticRadicalBasis B e f h) {i j : Fin k} (hij : i ≠ j) :
    B (e i) (f j) = 0 := by
  simpa [hij] using hb.apply_e_f i j

theorem apply_e_e (hb : IsSymplecticRadicalBasis B e f h) (i j : Fin k) :
    B (e i) (e j) = 0 := hb.2.2.2.1 i j

theorem apply_f_f (hb : IsSymplecticRadicalBasis B e f h) (i j : Fin k) :
    B (f i) (f j) = 0 := hb.2.2.2.2.1 i j

theorem mem_ker (hb : IsSymplecticRadicalBasis B e f h) (l : Fin d) :
    h l ∈ LinearMap.ker B := hb.2.2.2.2.2 l

theorem apply_h_left (hb : IsSymplecticRadicalBasis B e f h) (l : Fin d) (x : M) :
    B (h l) x = 0 := by
  have hl := LinearMap.mem_ker.mp (hb.mem_ker l)
  exact LinearMap.congr_fun hl x

theorem apply_h_right (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsRefl)
    (x : M) (l : Fin d) : B x (h l) = 0 :=
  hB (h l) x (hb.apply_h_left l x)

/-- For an alternating form `B`, `B (f j) (e i) = -1` if `i = j` and `0` otherwise. -/
theorem apply_f_e (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) (j i : Fin k) :
    B (f j) (e i) = if i = j then -1 else 0 := by
  rw [← hB.neg_eq (e i) (f j), hb.apply_e_f i j]
  split_ifs <;> simp

/-- The `R`-basis of `M` indexed by `(Fin k ⊕ Fin k) ⊕ Fin d` associated to a
symplectic-radical basis `(e, f, h)`. -/
@[expose]
noncomputable def basis (hb : IsSymplecticRadicalBasis B e f h) :
    Module.Basis ((Fin k ⊕ Fin k) ⊕ Fin d) R M :=
  Module.Basis.mk hb.linearIndependent hb.span_eq_top.ge

/-- Explicit definition of `IsSymplecticRadicalBasis.basis`. -/
theorem basis_def (hb : IsSymplecticRadicalBasis B e f h) :
    hb.basis = Module.Basis.mk hb.linearIndependent hb.span_eq_top.ge := rfl

theorem coe_basis (hb : IsSymplecticRadicalBasis B e f h) :
    ⇑hb.basis = symplecticRadicalFamily e f h :=
  Module.Basis.coe_mk hb.linearIndependent hb.span_eq_top.ge

@[simp, grind =]
theorem basis_apply_inl_inl (hb : IsSymplecticRadicalBasis B e f h) (i : Fin k) :
    hb.basis (.inl (.inl i)) = e i := by
  rw [hb.coe_basis, symplecticRadicalFamily_inl_inl]

@[simp, grind =]
theorem basis_apply_inl_inr (hb : IsSymplecticRadicalBasis B e f h) (i : Fin k) :
    hb.basis (.inl (.inr i)) = f i := by
  rw [hb.coe_basis, symplecticRadicalFamily_inl_inr]

@[simp, grind =]
theorem basis_apply_inr (hb : IsSymplecticRadicalBasis B e f h) (l : Fin d) :
    hb.basis (.inr l) = h l := by
  rw [hb.coe_basis, symplecticRadicalFamily_inr]

/-- Pairing any vector `x` against `f i` extracts its `e i`-coordinate in `hb.basis`. -/
theorem apply_repr_f (hb : IsSymplecticRadicalBasis B e f h) (x : M) (i : Fin k) :
    B x (f i) = hb.basis.repr x (.inl (.inl i)) := by
  conv_lhs => rw [← hb.basis.sum_repr x]
  rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hb.apply_e_f, hb.apply_f_f, hb.apply_h_left]

/-- Pairing any vector `x` against `e i` under an alternating form extracts minus its
`f i`-coordinate in `hb.basis`. -/
theorem apply_repr_e (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) (x : M) (i : Fin k) :
    B x (e i) = -hb.basis.repr x (.inl (.inr i)) := by
  conv_lhs => rw [← hb.basis.sum_repr x]
  rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hb.apply_e_e, hb.apply_f_e hB, hb.apply_h_left]

/-- For an alternating form `B`, the radical family `h` spans `LinearMap.ker B`. -/
theorem span_range_eq_ker (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) :
    Submodule.span R (Set.range h) = LinearMap.ker B := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hb.mem_ker l
  · intro x hx
    have hxf : ∀ i : Fin k, hb.basis.repr x (.inl (.inl i)) = 0 := fun i ↦ by
      rw [← hb.apply_repr_f x i]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (f i)
    have hxe : ∀ i : Fin k, hb.basis.repr x (.inl (.inr i)) = 0 := fun i ↦ by
      have h0 : B x (e i) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (e i)
      rw [hb.apply_repr_e hB x i, neg_eq_zero] at h0
      exact h0
    rw [← hb.basis.sum_repr x, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [basis_apply_inl_inl, basis_apply_inl_inr, basis_apply_inr, hxf, hxe, zero_smul,
      Finset.sum_const_zero, add_zero, zero_add]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

/-- The `R`-basis of `LinearMap.ker B` indexed by `Fin d` induced by `h` when `B` is
alternating. -/
@[expose]
noncomputable def kerBasis (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) :
    Module.Basis (Fin d) R (LinearMap.ker B) :=
  (Module.Basis.span (hb.linearIndependent.comp Sum.inr Sum.inr_injective)).map
    (LinearEquiv.ofEq _ _ (hb.span_range_eq_ker hB))

/-- Explicit definition of `IsSymplecticRadicalBasis.kerBasis`. -/
theorem kerBasis_def (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) :
    hb.kerBasis hB =
      (Module.Basis.span (hb.linearIndependent.comp Sum.inr Sum.inr_injective)).map
        (LinearEquiv.ofEq _ _ (hb.span_range_eq_ker hB)) := rfl

@[simp, grind =]
theorem coe_kerBasis_apply (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) (l : Fin d) :
    ((hb.kerBasis hB l : LinearMap.ker B) : M) = h l := by
  simp only [kerBasis, Module.Basis.map_apply]
  exact Module.Basis.coe_span_apply (hb.linearIndependent.comp Sum.inr Sum.inr_injective) l

end IsSymplecticRadicalBasis

end SymplecticRadicalCommRing

section SymplecticRadicalField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}

namespace IsSymplecticRadicalBasis

/-- Over a field `K`, the dimension of `LinearMap.ker B` for an alternating form `B` with a
symplectic-radical basis `(e, f, h)` equals `d`. -/
theorem finrank_ker_eq (hb : IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt) :
    Module.finrank K (LinearMap.ker B) = d := by
  rw [Module.finrank_eq_card_basis (hb.kerBasis hB), Fintype.card_fin]

/-- Over a field `K`, the dimension of a space carrying a symplectic-radical basis `(e, f, h)`
equals `2 * k + d`. -/
theorem finrank_eq (hb : IsSymplecticRadicalBasis B e f h) :
    Module.finrank K V = 2 * k + d := by
  rw [Module.finrank_eq_card_basis hb.basis, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, two_mul]

end IsSymplecticRadicalBasis

/-- **Existence of symplectic-radical bases.** Every alternating bilinear form `B` on a
finite-dimensional vector space `V` over a field `K` admits a symplectic-radical basis `(e, f, h)`
for some `k d : ℕ`. -/
theorem IsAlt.exists_isSymplecticRadicalBasis [FiniteDimensional K V] (hB : B.IsAlt) :
    ∃ (k d : ℕ) (e f : Fin k → V) (h : Fin d → V), IsSymplecticRadicalBasis B e f h := by
  obtain ⟨W, hW⟩ := (LinearMap.ker B).exists_isCompl
  let φ := hB.isRefl.restrictComplKerIsometryEquiv hW
  have hQ_alt : hB.isRefl.quotientKer.IsAlt := hB.isRefl.isAlt_quotientKer_iff.mpr hB
  obtain ⟨k, bQ, hbQ⟩ := hQ_alt.exists_basis_toMatrix_eq_J hB.isRefl.nondegenerate_quotientKer
  let bW : Module.Basis (Fin k ⊕ Fin k) K W :=
    (bQ.reindex (Equiv.sumComm (Fin k) (Fin k))).map φ.symm.toLinearEquiv
  let d := Module.finrank K (LinearMap.ker B)
  let bK : Module.Basis (Fin d) K (LinearMap.ker B) := Module.finBasis K (LinearMap.ker B)
  let bV : Module.Basis ((Fin k ⊕ Fin k) ⊕ Fin d) K V :=
    (bW.prod bK).map (W.prodEquivOfIsCompl (LinearMap.ker B) hW.symm)
  let e : Fin k → V := fun i ↦ bV (.inl (.inl i))
  let f : Fin k → V := fun i ↦ bV (.inl (.inr i))
  let h : Fin d → V := fun l ↦ bV (.inr l)
  have hfam : symplecticRadicalFamily e f h = ⇑bV := by
    ext x
    rcases x with (i | i) | l <;> rfl
  have hbW_pair : ∀ x y : Fin k ⊕ Fin k,
      B (bV (.inl x)) (bV (.inl y)) =
        Matrix.J (Fin k) K (Equiv.sumComm (Fin k) (Fin k) x)
          (Equiv.sumComm (Fin k) (Fin k) y) := by
    intro x y
    let qx := bQ (Equiv.sumComm (Fin k) (Fin k) x)
    let qy := bQ (Equiv.sumComm (Fin k) (Fin k) y)
    have hx : bV (.inl x) = (φ.symm qx : V) := by
      simp [bV, bW, qx, Submodule.coe_prodEquivOfIsCompl']
    have hy : bV (.inl y) = (φ.symm qy : V) := by
      simp [bV, bW, qy, Submodule.coe_prodEquivOfIsCompl']
    have hrest : (B.restrict W) (φ.symm qx) (φ.symm qy) = B (φ.symm qx) (φ.symm qy) := by
      rw [restrict_apply, LinearMap.domRestrict_apply]
    rw [hx, hy, ← hrest, φ.symm.map_app, ← BilinForm.toMatrix_apply, hbQ]
  refine ⟨k, d, e, f, h, ?_⟩
  rw [isSymplecticRadicalBasis_iff, hfam]
  refine ⟨bV.linearIndependent, bV.span_eq, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [e, f, Matrix.J, Matrix.fromBlocks, Matrix.one_apply] using hbW_pair (.inl i) (.inr j)
  · intro i j
    simpa [e, Matrix.J, Matrix.fromBlocks] using hbW_pair (.inl i) (.inl j)
  · intro i j
    simpa [f, Matrix.J, Matrix.fromBlocks] using hbW_pair (.inr i) (.inr j)
  · intro l
    have hl : h l = (bK l : V) := by
      simp [h, bV, Submodule.coe_prodEquivOfIsCompl']
    rw [hl]
    exact (bK l).property

end SymplecticRadicalField

end LinearMap.BilinForm

/-! ### 2. Alternating matrix congruence normal form -/

namespace Matrix

/-- Elementary `2 × 2` alternating matrix block `[[0, 1], [-1, 0]]`. -/
@[expose]
def altBlock (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Explicit definition of `Matrix.altBlock`. -/
theorem altBlock_def (R : Type*) [Zero R] [One R] [Neg R] :
    altBlock R = Matrix.of ![![0, 1], ![-1, 0]] := rfl

@[simp, grind =]
theorem altBlock_charTwo (R : Type*) [Ring R] [CharP R 2] :
    altBlock R = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altBlock, CharTwo.neg_eq]

/-- The `(2 * k + d) × (2 * k + d)` alternating block-diagonal normal-form matrix consisting of
`k` consecutive `2 × 2` diagonal blocks `[[0, 1], [-1, 0]]` followed by a `d × d` zero block. -/
@[expose]
def altNormalForm (R : Type*) [Zero R] [One R] [Neg R] (k d : ℕ) :
    Matrix (Fin (2 * k + d)) (Fin (2 * k + d)) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then 1
    else if (j : ℕ) < 2 * k ∧ (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then -1
    else 0

/-- Explicit definition of `Matrix.altNormalForm`. -/
theorem altNormalForm_def (R : Type*) [Zero R] [One R] [Neg R] (k d : ℕ) :
    altNormalForm R k d = Matrix.of fun i j : Fin (2 * k + d) ↦
      if (i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then 1
      else if (j : ℕ) < 2 * k ∧ (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then -1
      else 0 := rfl

@[simp, grind =]
theorem altNormalForm_apply (R : Type*) [Zero R] [One R] [Neg R] (k d : ℕ)
    (i j : Fin (2 * k + d)) :
    altNormalForm R k d i j =
      if (i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then 1
      else if (j : ℕ) < 2 * k ∧ (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then -1
      else 0 := rfl

/-- Each of the `k` leading `2 × 2` diagonal blocks of `Matrix.altNormalForm R k d` equals
`Matrix.of ![![0, 1], ![-1, 0]]`. -/
theorem altNormalForm_submatrix_two_by_two (R : Type*) [Zero R] [One R] [Neg R] (k d : ℕ)
    (r : Fin k) :
    (altNormalForm R k d).submatrix
      ![⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩]
      ![⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩] =
      Matrix.of ![![0, 1], ![-1, 0]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [altNormalForm]

/-- In characteristic `2`, each `2 × 2` diagonal block of `Matrix.altNormalForm R k d` simplifies
to `Matrix.of ![![0, 1], ![1, 0]]`. -/
@[grind =]
theorem altNormalForm_submatrix_two_by_two_charTwo (R : Type*) [Ring R] [CharP R 2] (k d : ℕ)
    (r : Fin k) :
    (altNormalForm R k d).submatrix
      ![⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩]
      ![⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩] =
      Matrix.of ![![0, 1], ![1, 0]] := by
  rw [altNormalForm_submatrix_two_by_two, ← altBlock_def, altBlock_charTwo]

/-- Over a ring of characteristic `2`, `Matrix.altNormalForm R k d` has `1` on the off-diagonal
entries of its `k` leading `2 × 2` blocks and `0` everywhere else. -/
theorem altNormalForm_apply_charTwo (R : Type*) [Ring R] [CharP R 2] (k d : ℕ)
    (i j : Fin (2 * k + d)) :
    altNormalForm R k d i j =
      if (i : ℕ) < 2 * k ∧ (j : ℕ) < 2 * k ∧ (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0 := by
  rw [altNormalForm_apply, CharTwo.neg_eq]
  have hiff : ((i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
      ((j : ℕ) < 2 * k ∧ (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1) ↔
      ((i : ℕ) < 2 * k ∧ (j : ℕ) < 2 * k ∧ (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) := by
    rw [ne_eq, Fin.ext_iff]
    omega
  by_cases h : (i : ℕ) < 2 * k ∧ (j : ℕ) < 2 * k ∧ (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j
  · rw [ite_eq_left h]
    rcases hiff.mpr h with h1 | h2
    · exact ite_eq_left h1
    · rw [ite_eq_right (by omega), ite_eq_left h2]
  · rw [ite_eq_right h]
    have hn1 : ¬((i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) :=
      fun h1 ↦ h (hiff.mp (Or.inl h1))
    have hn2 : ¬((j : ℕ) < 2 * k ∧ (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1) :=
      fun h2 ↦ h (hiff.mp (Or.inr h2))
    rw [ite_eq_right hn1, ite_eq_right hn2]

/-- The trailing `d × d` block of `Matrix.altNormalForm R k d` is the zero matrix. -/
@[simp, grind =]
theorem altNormalForm_submatrix_zero_block (R : Type*) [Zero R] [One R] [Neg R] (k d : ℕ) :
    (altNormalForm R k d).submatrix
      (fun l : Fin d ↦ ⟨2 * k + l.val, by omega⟩)
      (fun l : Fin d ↦ ⟨2 * k + l.val, by omega⟩) = 0 := by
  ext l m
  simp [altNormalForm]

private def finSymplecticRadicalEquiv (k d : ℕ) :
    ((Fin k ⊕ Fin k) ⊕ Fin d) ≃ Fin (2 * k + d) :=
  (Equiv.sumCongr (finSumEquivTwoMul k) (Equiv.refl (Fin d))).trans finSumFinEquiv

private lemma finSymplecticRadicalEquiv_inl_inl (k d : ℕ) (r : Fin k) :
    (finSymplecticRadicalEquiv k d (.inl (.inl r)) : ℕ) = 2 * r.val := rfl

private lemma finSymplecticRadicalEquiv_inl_inr (k d : ℕ) (r : Fin k) :
    (finSymplecticRadicalEquiv k d (.inl (.inr r)) : ℕ) = 2 * r.val + 1 := rfl

private lemma finSymplecticRadicalEquiv_inr (k d : ℕ) (l : Fin d) :
    (finSymplecticRadicalEquiv k d (.inr l) : ℕ) = 2 * k + l.val := rfl

private lemma isAlt_toBilin'_of_diag_zero_of_skew {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hAlt : ∀ i, M i i = 0) (hSkew : Mᵀ = -M) :
    (Matrix.toBilin' M).IsAlt := by
  intro x
  rw [Matrix.toBilin'_apply']
  have hsum : dotProduct x (M *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  have hanti : ∀ i j : Fin n, x j * M j i * x i = -(x i * M i j * x j) := fun i j ↦ by
    have hij : M j i = -M i j := by
      have ht := congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A i j) hSkew
      simpa [transpose_apply] using ht
    rw [hij]
    ring
  have hdiag : ∀ i : Fin n, x i * M i i * x i = 0 := fun i ↦ by rw [hAlt i]; ring
  calc
    ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j
      = ∑ p ∈ Finset.univ ×ˢ Finset.univ, x p.1 * M p.1 p.2 * x p.2 :=
        (Finset.sum_product' Finset.univ Finset.univ fun i j ↦ x i * M i j * x j).symm
    _ = 0 := by
      refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ ?_)
        (fun p _ hne hswap ↦ ?_) (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩) (fun ⟨a, b⟩ _ ↦ rfl)
      · exact add_eq_zero_iff_eq_neg.mpr (hanti p.2 p.1)
      · have hab : p.1 = p.2 := congrArg Prod.fst hswap.symm
        exact absurd (by rw [hab]; exact hdiag p.2) hne

private lemma ker_toBilin'_eq_ker_mulVecLin {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hSkew : Mᵀ = -M) :
    LinearMap.ker (Matrix.toBilin' M) = LinearMap.ker M.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, Matrix.toBilin'_apply', LinearMap.zero_apply,
    mulVecLin_apply]
  have hdot : ∀ y : Fin n → R, dotProduct x (M *ᵥ y) = -dotProduct (M *ᵥ x) y := fun y ↦ by
    have hM : ∀ i j : Fin n, M i j = -M j i := fun i j ↦ by
      have ht := congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A j i) hSkew
      simpa [transpose_apply] using ht
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM i j]
    ring
  constructor
  · intro hx
    funext i
    have hi := hx (Pi.single i 1)
    rw [hdot, dotProduct_single, mul_one, neg_eq_zero] at hi
    exact hi
  · intro hx y
    rw [hdot, hx, zero_dotProduct, neg_zero]

private lemma gram_symplecticRadical_eq_altNormalForm {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : LinearMap.BilinForm R M} {k d : ℕ} {e f : Fin k → M} {h : Fin d → M}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis B e f h) (hB : B.IsAlt)
    (u v : (Fin k ⊕ Fin k) ⊕ Fin d) :
    B (hb.basis u) (hb.basis v) =
      altNormalForm R k d (finSymplecticRadicalEquiv k d u)
        (finSymplecticRadicalEquiv k d v) := by
  rcases u with (i | i) | l <;> rcases v with (j | j) | m
  · rw [hb.basis_apply_inl_inl, hb.basis_apply_inl_inl, hb.apply_e_e, altNormalForm_apply,
      finSymplecticRadicalEquiv_inl_inl, finSymplecticRadicalEquiv_inl_inl,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases hij : i = j
    · subst hij
      rw [hb.basis_apply_inl_inl, hb.basis_apply_inl_inr, hb.apply_e_f_self, altNormalForm_apply,
        finSymplecticRadicalEquiv_inl_inl, finSymplecticRadicalEquiv_inl_inr,
        ite_eq_left ⟨by omega, by omega, rfl⟩]
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rw [hb.basis_apply_inl_inl, hb.basis_apply_inl_inr, hb.apply_e_f_of_ne hij,
        altNormalForm_apply, finSymplecticRadicalEquiv_inl_inl, finSymplecticRadicalEquiv_inl_inr,
        ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inl_inl, hb.basis_apply_inr, hb.apply_h_right hB.isRefl,
      altNormalForm_apply, finSymplecticRadicalEquiv_inl_inl, finSymplecticRadicalEquiv_inr,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases hij : j = i
    · subst hij
      rw [hb.basis_apply_inl_inr, hb.basis_apply_inl_inl, hb.apply_f_e hB, ite_eq_left rfl,
        altNormalForm_apply, finSymplecticRadicalEquiv_inl_inr, finSymplecticRadicalEquiv_inl_inl,
        ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, rfl⟩]
    · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hij
      rw [hb.basis_apply_inl_inr, hb.basis_apply_inl_inl, hb.apply_f_e hB, ite_eq_right hij,
        altNormalForm_apply, finSymplecticRadicalEquiv_inl_inr, finSymplecticRadicalEquiv_inl_inl,
        ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inl_inr, hb.basis_apply_inl_inr, hb.apply_f_f, altNormalForm_apply,
      finSymplecticRadicalEquiv_inl_inr, finSymplecticRadicalEquiv_inl_inr,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inl_inr, hb.basis_apply_inr, hb.apply_h_right hB.isRefl,
      altNormalForm_apply, finSymplecticRadicalEquiv_inl_inr, finSymplecticRadicalEquiv_inr,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inr, hb.basis_apply_inl_inl, hb.apply_h_left, altNormalForm_apply,
      finSymplecticRadicalEquiv_inr, finSymplecticRadicalEquiv_inl_inl,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inr, hb.basis_apply_inl_inr, hb.apply_h_left, altNormalForm_apply,
      finSymplecticRadicalEquiv_inr, finSymplecticRadicalEquiv_inl_inr,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hb.basis_apply_inr, hb.basis_apply_inr, hb.apply_h_left, altNormalForm_apply,
      finSymplecticRadicalEquiv_inr, finSymplecticRadicalEquiv_inr,
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Alternating matrix congruence normal form** (Lang, *Algebra*, Ch. XV, Theorem 8.1). Over any
field `K`, every `n × n` matrix `M` with zero diagonal and `Mᵀ = -M` is congruent via an
invertible matrix `S` (`IsUnit S.det`) to `Matrix.altNormalForm K k d` with `2 * k = M.rank` and
`d = Module.finrank K (LinearMap.ker M.mulVecLin)`. -/
theorem exists_isUnit_det_transpose_mul_self_eq_altNormalForm {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hAlt : ∀ i, M i i = 0) (hSkew : Mᵀ = -M) :
    ∃ (k d : ℕ) (h : 2 * k + d = n) (S : Matrix (Fin n) (Fin n) K),
      IsUnit S.det ∧ 2 * k = M.rank ∧ d = Module.finrank K (LinearMap.ker M.mulVecLin) ∧
        Sᵀ * M * S = (altNormalForm K k d).submatrix (finCongr h.symm) (finCongr h.symm) := by
  let B : LinearMap.BilinForm K (Fin n → K) := Matrix.toBilin' M
  have hB : B.IsAlt := isAlt_toBilin'_of_diag_zero_of_skew hAlt hSkew
  obtain ⟨k, d, e, f, hvec, hb⟩ := hB.exists_isSymplecticRadicalBasis
  have hdim : 2 * k + d = n := by
    have hv := hb.finrank_eq
    rw [Module.finrank_fin_fun] at hv
    exact hv.symm
  have hd : d = Module.finrank K (LinearMap.ker M.mulVecLin) := by
    rw [← ker_toBilin'_eq_ker_mulVecLin hSkew]
    exact (hb.finrank_ker_eq hB).symm
  have hrank : 2 * k = M.rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    omega
  let σ : ((Fin k ⊕ Fin k) ⊕ Fin d) ≃ Fin n :=
    (finSymplecticRadicalEquiv k d).trans (finCongr hdim)
  let b : Module.Basis (Fin n) K (Fin n → K) := hb.basis.reindex σ
  let S : Matrix (Fin n) (Fin n) K := (Pi.basisFun K (Fin n)).toMatrix b
  have hS_unit : IsUnit S.det := by
    rw [← Module.Basis.det_apply]
    exact (Pi.basisFun K (Fin n)).isUnit_det b
  have hS_col : ∀ i p : Fin n, S i p = b p i := fun i p ↦ by
    simp [S, Module.Basis.toMatrix_apply]
  refine ⟨k, d, hdim, S, hS_unit, hrank, hd, ?_⟩
  ext p q
  have hlhs : (Sᵀ * M * S) p q = B (b p) (b q) := by
    simp only [B, Matrix.toBilin'_apply', Matrix.mul_apply, Matrix.transpose_apply, hS_col,
      dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hlhs]
  simp only [b, Module.Basis.reindex_apply, submatrix_apply]
  have hp : finSymplecticRadicalEquiv k d (σ.symm p) = finCongr hdim.symm p := by
    simp [σ]
  have hq : finSymplecticRadicalEquiv k d (σ.symm q) = finCongr hdim.symm q := by
    simp [σ]
  rw [gram_symplecticRadical_eq_altNormalForm hb hB (σ.symm p) (σ.symm q), hp, hq]

/-- Over a field `K` of characteristic `2`, symmetry `M.IsSymm` and zero diagonal suffice for the
alternating matrix congruence normal form. -/
theorem exists_isUnit_det_transpose_mul_self_eq_altNormalForm_of_charTwo
    {K : Type*} [Field K] [CharP K 2] {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hSymm : M.IsSymm) (hDiag : ∀ i, M i i = 0) :
    ∃ (k d : ℕ) (h : 2 * k + d = n) (S : Matrix (Fin n) (Fin n) K),
      IsUnit S.det ∧ 2 * k = M.rank ∧ d = Module.finrank K (LinearMap.ker M.mulVecLin) ∧
        Sᵀ * M * S = (altNormalForm K k d).submatrix (finCongr h.symm) (finCongr h.symm) :=
  exists_isUnit_det_transpose_mul_self_eq_altNormalForm hDiag
    (Matrix.ext fun i j ↦ (hSymm.apply i j).trans (CharTwo.neg_eq (M i j)).symm)

/-- Over `ZMod 2`, every symmetric `n × n` matrix `M` with zero diagonal is congruent via a
matrix `S` of determinant `1` to `Matrix.altNormalForm (ZMod 2) k d`. -/
theorem exists_det_eq_one_transpose_mul_self_eq_altNormalForm_zmod2 {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : M.IsSymm) (hDiag : ∀ i, M i i = 0) :
    ∃ (k d : ℕ) (h : 2 * k + d = n) (S : Matrix (Fin n) (Fin n) (ZMod 2)),
      S.det = 1 ∧ 2 * k = M.rank ∧ d = Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ∧
        Sᵀ * M * S =
          (altNormalForm (ZMod 2) k d).submatrix (finCongr h.symm) (finCongr h.symm) := by
  obtain ⟨k, d, h, S, hS, hr, hd, heq⟩ :=
    exists_isUnit_det_transpose_mul_self_eq_altNormalForm_of_charTwo hSymm hDiag
  have hdet1 : S.det = 1 := by
    rcases eq_or_ne S.det 1 with h1 | h1
    · exact h1
    · exfalso
      apply hS.ne_zero
      revert h1
      generalize S.det = a
      intro ha
      fin_cases a
      · rfl
      · exact absurd rfl ha
  exact ⟨k, d, h, S, hdet1, hr, hd, heq⟩

/-! ### 3. Concrete example on `Fin 3 → ZMod 2` (`k = 1, d = 1`) -/

/-- Degenerate rank-`2` alternating `3 × 3` matrix over `ZMod 2` with all off-diagonal entries
equal to `1`. -/
@[expose]
def degAltMatrixFin3ZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- Explicit definition of `Matrix.degAltMatrixFin3ZMod2`. -/
theorem degAltMatrixFin3ZMod2_def :
    degAltMatrixFin3ZMod2 = Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := rfl

/-- Upper-triangular congruence matrix bringing `degAltMatrixFin3ZMod2` to
`Matrix.altNormalForm (ZMod 2) 1 1`. -/
@[expose]
def degAltCongrFin3ZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]]

/-- Explicit definition of `Matrix.degAltCongrFin3ZMod2`. -/
theorem degAltCongrFin3ZMod2_def :
    degAltCongrFin3ZMod2 = Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]] := rfl

/-- `degAltCongrFin3ZMod2` has determinant `1` and conjugates `degAltMatrixFin3ZMod2` by
congruence to `Matrix.altNormalForm (ZMod 2) 1 1`. -/
theorem degAltCongrFin3ZMod2_transpose_mul_eq_altNormalForm :
    degAltCongrFin3ZMod2.det = 1 ∧
      degAltCongrFin3ZMod2ᵀ * degAltMatrixFin3ZMod2 * degAltCongrFin3ZMod2 =
        altNormalForm (ZMod 2) 1 1 := by
  refine ⟨by decide, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Matrix

namespace LinearMap.BilinForm

/-- Explicit symplectic-radical basis `e 0 = ![1, 0, 0]`, `f 0 = ![0, 1, 0]`, `h 0 = ![1, 1, 1]`
with `k = 1, d = 1` for the degenerate alternating form `Matrix.degAltMatrixFin3ZMod2.toBilin'` on
`Fin 3 → ZMod 2`. -/
theorem isSymplecticRadicalBasis_degAltMatrixFin3ZMod2 :
    IsSymplecticRadicalBasis (Matrix.toBilin' Matrix.degAltMatrixFin3ZMod2)
      (fun _ : Fin 1 ↦ (![1, 0, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![0, 1, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![1, 1, 1] : Fin 3 → ZMod 2)) := by
  let e : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![1, 0, 0]
  let f : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![0, 1, 0]
  let h : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![1, 1, 1]
  have hspan : Submodule.span (ZMod 2) (Set.range (symplecticRadicalFamily e f h)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • symplecticRadicalFamily e f h (.inl (.inl 0)) +
        v 1 • symplecticRadicalFamily e f h (.inl (.inr 0)) +
        v 2 • (symplecticRadicalFamily e f h (.inl (.inl 0)) +
          symplecticRadicalFamily e f h (.inl (.inr 0)) +
          symplecticRadicalFamily e f h (.inr 0)) := by
      ext i
      fin_cases i <;> simp [e, f, h, CharTwo.add_self_eq_zero]
    rw [hv]
    have he : symplecticRadicalFamily e f h (.inl (.inl 0)) ∈
        Submodule.span (ZMod 2) (Set.range (symplecticRadicalFamily e f h)) :=
      Submodule.subset_span ⟨.inl (.inl 0), rfl⟩
    have hf : symplecticRadicalFamily e f h (.inl (.inr 0)) ∈
        Submodule.span (ZMod 2) (Set.range (symplecticRadicalFamily e f h)) :=
      Submodule.subset_span ⟨.inl (.inr 0), rfl⟩
    have hh : symplecticRadicalFamily e f h (.inr 0) ∈
        Submodule.span (ZMod 2) (Set.range (symplecticRadicalFamily e f h)) :=
      Submodule.subset_span ⟨.inr 0, rfl⟩
    exact add_mem (add_mem (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ hf))
      (Submodule.smul_mem _ _ (add_mem (add_mem he hf) hh))
  have hli : LinearIndependent (ZMod 2) (symplecticRadicalFamily e f h) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp)
  rw [isSymplecticRadicalBasis_iff]
  refine ⟨hli, hspan, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro l
    fin_cases l
    rw [LinearMap.mem_ker]
    ext v
    fin_cases v <;> decide

end LinearMap.BilinForm
