module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic

/-!
# The Square-Zero Cone of the Special Linear Lie Algebra

This module develops the quadratic-cone geometry of square-zero matrices in the special linear
Lie algebra `LieAlgebra.SpecialLinear.sl ι K` under standard Lean axioms.

## Main declarations

* `LieAlgebra.SpecialLinear.slReindexLinearEquiv`: reindexing equivalence `sl ι R ≃ₗ[R] sl κ R`
  induced by a bijection `ι ≃ κ`.
* `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl_of_fin`: transport of the square-zero
  preserver classification from `sl (Fin (Fintype.card ι)) K` to `sl ι K`.
* `LieAlgebra.SpecialLinear.sq_eq_zero_iff_of_linearEquiv`: a linear automorphism preserving
  square-zero elements preserves square-zero elements bi-directionally.
* `LieAlgebra.SpecialLinear.slFinTwoDetForm`: the nondegenerate quadratic form `-det` on
  `sl (Fin 2) R` characterizing square-zero elements via Cayley–Hamilton.
* `LieAlgebra.SpecialLinear.slFinTwoDetForm_comp_eq_smul`: every linear automorphism of
  `sl (Fin 2) K` preserving square-zero elements scales `slFinTwoDetForm K` by a nonzero scalar.
* `LieAlgebra.SpecialLinear.slFinTwoDetForm_reflection_eq_neg_conj` and
  `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl_fin_two`: explicit realization of
  reflections of `slFinTwoDetForm` as negated conjugations, yielding Šemrl's classification on
  `sl (Fin 2) K` via Cartan–Dieudonné decomposition.
* `LieAlgebra.SpecialLinear.exists_slFinTwoDetForm_comp_eq_four_smul_rat` and
  `LieAlgebra.SpecialLinear.not_exists_slFinTwoDetForm_comp_eq_two_smul_rat`: concrete rational
  witnesses for nontrivial scaling and non-square scaling obstruction.

## References

* Shavkat Ayupov, Karimbergen Kudaybergenov, *Local automorphisms on finite-dimensional Lie and
  Leibniz algebras*, arXiv:1803.03142 (2018) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra.SpecialLinear

open scoped Matrix

/-! ### 1. Reindexing and Transport to `Fin n` -/

private theorem trace_reindex_eq_zero {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {A : Matrix ι ι R} (hA : Matrix.trace A = 0) :
    Matrix.trace (Matrix.reindex e e A) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun i ↦ A i i)]
  exact hA

/-- Reindexing rows and columns by a bijection `e : ι ≃ κ` induces an `R`-linear equivalence
`sl ι R ≃ₗ[R] sl κ R`. -/
def slReindexLinearEquiv {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) : sl ι R ≃ₗ[R] sl κ R where
  toFun x := ⟨Matrix.reindex e e x.val, trace_reindex_eq_zero e x.property⟩
  invFun y := ⟨Matrix.reindex e.symm e.symm y.val, trace_reindex_eq_zero e.symm y.property⟩
  map_add' x y := by ext i j; rfl
  map_smul' r x := by ext i j; rfl
  left_inv x := by
    ext i j
    simp [Matrix.reindex_apply]
  right_inv y := by
    ext i j
    simp [Matrix.reindex_apply]

@[simp]
theorem val_slReindexLinearEquiv {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (x : sl ι R) :
    (slReindexLinearEquiv e x).val = Matrix.reindex e e x.val := by
  rfl

@[simp]
theorem val_slReindexLinearEquiv_symm {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (y : sl κ R) :
    ((slReindexLinearEquiv e).symm y).val = Matrix.reindex e.symm e.symm y.val := by
  rfl

/-- Transport the square-zero preserver classification from `sl (Fin (Fintype.card ι)) K` to
`sl ι K` along `Fintype.equivFin ι`. -/
theorem semrl_squareZero_preserver_sl_of_fin
    {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hfin : ∀ Ψ : sl (Fin (Fintype.card ι)) K ≃ₗ[K] sl (Fin (Fintype.card ι)) K,
      (∀ x : sl (Fin (Fintype.card ι)) K, x.val ^ 2 = 0 → (Ψ x).val ^ 2 = 0) →
      ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin (Fintype.card ι)) K), c ≠ 0 ∧
        ((∀ x : sl (Fin (Fintype.card ι)) K, (Ψ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
          (∀ x : sl (Fin (Fintype.card ι)) K, (Ψ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))))
    (Φ : sl ι K ≃ₗ[K] sl ι K)
    (hsq : ∀ x : sl ι K, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup ι K), c ≠ 0 ∧
      ((∀ x : sl ι K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl ι K, (Φ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : sl ι K ≃ₗ[K] sl (Fin (Fintype.card ι)) K := slReindexLinearEquiv e
  let Ψ : sl (Fin (Fintype.card ι)) K ≃ₗ[K] sl (Fin (Fintype.card ι)) K :=
    (E.symm.trans Φ).trans E
  let φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K ≃ₐ[K] Matrix ι ι K :=
    Matrix.reindexAlgEquiv K K e.symm
  let ψ : Matrix ι ι K ≃ₐ[K] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K :=
    Matrix.reindexAlgEquiv K K e
  have hΨ_sq : ∀ y : sl (Fin (Fintype.card ι)) K, y.val ^ 2 = 0 → (Ψ y).val ^ 2 = 0 := by
    intro y hy
    have hy' : (E.symm y).val ^ 2 = 0 := by
      change (φ y.val) ^ 2 = 0
      rw [← map_pow, hy, map_zero]
    have hΦy : (Φ (E.symm y)).val ^ 2 = 0 := hsq (E.symm y) hy'
    change (ψ (Φ (E.symm y)).val) ^ 2 = 0
    rw [← map_pow, hΦy, map_zero]
  obtain ⟨c, b, hc, hb⟩ := hfin Ψ hΨ_sq
  let a : Matrix.GeneralLinearGroup ι K := Units.map φ.toMonoidHom b
  refine ⟨c, a, hc, ?_⟩
  have hΦ_eq (x : sl ι K) : (Φ x).val = φ (Ψ (E x)).val := by
    have hx : Φ x = E.symm (Ψ (E x)) := by simp [Ψ]
    rw [hx]
    rfl
  rcases hb with hconj | htrans
  · refine Or.inl fun x ↦ ?_
    rw [hΦ_eq x, hconj (E x)]
    have hEx : (E x).val = ψ x.val := rfl
    rw [hEx, map_smul, map_mul, map_mul]
    have hinv : φ (b⁻¹).val = (a⁻¹).val := by
      change φ (b⁻¹).val = (Units.map φ.toMonoidHom b⁻¹).val
      rfl
    have hback : φ (ψ x.val) = x.val := by
      simp [φ, ψ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    rw [hinv, hback]
    rfl
  · refine Or.inr fun x ↦ ?_
    rw [hΦ_eq x, htrans (E x)]
    have hExT : (E x).valᵀ = ψ (x.valᵀ) := rfl
    rw [hExT, map_smul, map_mul, map_mul]
    have hinv : φ (b⁻¹).val = (a⁻¹).val := by
      change φ (b⁻¹).val = (Units.map φ.toMonoidHom b⁻¹).val
      rfl
    have hback : φ (ψ (x.valᵀ)) = x.valᵀ := by
      simp [φ, ψ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    rw [hinv, hback]
    rfl

/-! ### 2. Bi-directional Square-Zero Preservation -/

private def entrySqForm (K ι : Type*) [CommRing K] [Fintype ι] [DecidableEq ι] (i j : ι) :
    QuadraticForm K (sl ι K) where
  toFun x := (x.val ^ 2) i j
  toFun_smul a x := by
    change ((a • x.val) ^ 2) i j = (a * a) • ((x.val ^ 2) i j)
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, sq]
  exists_companion' :=
    ⟨LinearMap.mk₂ K (fun x y ↦ (x.val * y.val + y.val * x.val) i j)
      (fun x₁ x₂ y ↦ by
        change ((x₁.val + x₂.val) * y.val + y.val * (x₁.val + x₂.val)) i j =
          (x₁.val * y.val + y.val * x₁.val) i j + (x₂.val * y.val + y.val * x₂.val) i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
        ring)
      (fun a x y ↦ by
        change ((a • x.val) * y.val + y.val * (a • x.val)) i j =
          a • ((x.val * y.val + y.val * x.val) i j)
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring)
      (fun x y₁ y₂ ↦ by
        change (x.val * (y₁.val + y₂.val) + (y₁.val + y₂.val) * x.val) i j =
          (x.val * y₁.val + y₁.val * x.val) i j + (x.val * y₂.val + y₂.val * x.val) i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
        ring)
      (fun a x y ↦ by
        change (x.val * (a • y.val) + (a • y.val) * x.val) i j =
          a • ((x.val * y.val + y.val * x.val) i j)
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring),
      fun x y ↦ by
        have hsq : (x.val + y.val) ^ 2 =
          x.val ^ 2 + y.val ^ 2 + (x.val * y.val + y.val * x.val) := by
          simp only [sq, Matrix.add_mul, Matrix.mul_add]
          abel
        simp only [LinearMap.mk₂_apply]
        change ((x.val + y.val) ^ 2) i j = (x.val ^ 2) i j + (y.val ^ 2) i j +
          (x.val * y.val + y.val * x.val) i j
        rw [hsq]
        simp⟩

/-- A linear automorphism of `sl ι K` over a field of characteristic not two that maps
square-zero elements into square-zero elements preserves the square-zero cone bi-directionally. -/
theorem sq_eq_zero_iff_of_linearEquiv
    {K : Type*} [Field K] [NeZero (2 : K)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : sl ι K ≃ₗ[K] sl ι K)
    (hsq : ∀ x : sl ι K, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) (x : sl ι K) :
    x.val ^ 2 = 0 ↔ (Φ x).val ^ 2 = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let W : Submodule K (QuadraticForm K (sl ι K)) :=
    { carrier := {q | ∀ y : sl ι K, y.val ^ 2 = 0 → q y = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {q₁ q₂} h₁ h₂ y hy ↦ by simp [h₁ y hy, h₂ y hy]
      smul_mem' := fun c {q} h y hy ↦ by simp [h y hy] }
  have hfin_quad : Module.Finite K (QuadraticForm K (sl ι K)) :=
    Module.Finite.of_injective
      (QuadraticMap.associated (R := K) (M := sl ι K) (N := K))
      (QuadraticMap.associated_rightInverse (S := K) (R := K) (M := sl ι K) (N := K)).injective
  let _ : Module.Finite K W := inferInstance
  let T : W →ₗ[K] W :=
    { toFun := fun q ↦ ⟨q.val.comp Φ.toLinearMap, fun y hy ↦ q.property (Φ y) (hsq y hy)⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (QuadraticMap.ext fun y ↦ rfl)
      map_smul' := fun c q ↦ Subtype.ext (QuadraticMap.ext fun y ↦ rfl) }
  have hT_inj : Function.Injective T := by
    intro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hq
    apply Subtype.ext
    ext y
    have hq' := congrArg (fun p : W ↦ p.val (Φ.symm y)) hq
    simpa [T] using hq'
  have hT_surj : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp hT_inj
  refine ⟨hsq x, fun hΦx ↦ ?_⟩
  ext i j
  have hmem : entrySqForm K ι i j ∈ W := fun y hy ↦ by
    simp [entrySqForm, hy]
  obtain ⟨⟨p, hp⟩, hTp⟩ := hT_surj ⟨entrySqForm K ι i j, hmem⟩
  have heq : p (Φ x) = entrySqForm K ι i j x :=
    congrArg (fun q : W ↦ q.val x) hTp
  calc
    (x.val ^ 2) i j = entrySqForm K ι i j x := rfl
    _ = p (Φ x) := heq.symm
    _ = 0 := hp (Φ x) hΦx

/-! ### 3. The Determinant Quadratic Form on `sl (Fin 2) R` -/

private theorem sl_fin_two_entry_one_one {R : Type*} [CommRing R] (x : sl (Fin 2) R) :
    x.val 1 1 = -x.val 0 0 := by
  have htr : Matrix.trace x.val = 0 := x.property
  have h : x.val 0 0 + x.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  exact eq_neg_of_add_eq_zero_right h

private theorem neg_det_add_sl_fin_two {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    -(x.val + y.val).det = -x.val.det + -y.val.det + (x.val * y.val).trace := by
  have hx := sl_fin_two_entry_one_one x
  have hy := sl_fin_two_entry_one_one y
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two, Matrix.mul_apply, hx, hy]
  ring

private def slFinTwoTraceBilin (R : Type*) [CommRing R] : LinearMap.BilinForm R (sl (Fin 2) R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.val * y.val).trace)
    (fun x₁ x₂ y ↦ by
      change ((x₁.val + x₂.val) * y.val).trace = (x₁.val * y.val).trace + (x₂.val * y.val).trace
      rw [Matrix.add_mul, Matrix.trace_add])
    (fun a x y ↦ by
      change ((a • x.val) * y.val).trace = a * (x.val * y.val).trace
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by
      change (x.val * (y₁.val + y₂.val)).trace = (x.val * y₁.val).trace + (x.val * y₂.val).trace
      rw [Matrix.mul_add, Matrix.trace_add])
    (fun a x y ↦ by
      change (x.val * (a • y.val)).trace = a * (x.val * y.val).trace
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- The determinant quadratic form `X ↦ -det X` on `sl (Fin 2) R`. -/
def slFinTwoDetForm (R : Type*) [CommRing R] : QuadraticForm R (sl (Fin 2) R) where
  toFun x := -x.val.det
  toFun_smul a x := by
    change -(a • x.val).det = (a * a) • (-x.val.det)
    rw [Matrix.det_smul, Fintype.card_fin, sq, smul_eq_mul, mul_neg]
  exists_companion' :=
    ⟨slFinTwoTraceBilin R, fun x y ↦ neg_det_add_sl_fin_two x y⟩

@[simp]
theorem slFinTwoDetForm_apply {R : Type*} [CommRing R] (x : sl (Fin 2) R) :
    slFinTwoDetForm R x = -x.val.det := by
  rfl

/-- Cayley–Hamilton identity on `sl (Fin 2) R`: `X^2 = (-det X) • 1`. -/
theorem slFinTwoDetForm_sq {R : Type*} [CommRing R] (x : sl (Fin 2) R) :
    x.val ^ 2 = slFinTwoDetForm R x • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hx := sl_fin_two_entry_one_one x
  rw [slFinTwoDetForm_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hx] <;> ring

/-- The polar bilinear form of `slFinTwoDetForm R` is the trace pairing `(x, y) ↦ tr(x y)`. -/
theorem slFinTwoDetForm_polar {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    QuadraticMap.polar (slFinTwoDetForm R) x y = (x.val * y.val).trace := by
  simp only [QuadraticMap.polar, slFinTwoDetForm_apply]
  change -(x.val + y.val).det - (-x.val.det) - (-y.val.det) = (x.val * y.val).trace
  rw [neg_det_add_sl_fin_two]
  ring

/-- Over any integral domain `R`, the determinant quadratic form on `sl (Fin 2) R` is
nondegenerate. -/
theorem nondegenerate_slFinTwoDetForm (R : Type*) [CommRing R] [IsDomain R] :
    (slFinTwoDetForm R).Nondegenerate := by
  let E : sl (Fin 2) R := single (0 : Fin 2) 1 (by decide) 1
  let F : sl (Fin 2) R := single (1 : Fin 2) 0 (by decide) 1
  have hE_trace (x : sl (Fin 2) R) : (x.val * E.val).trace = x.val 1 0 := by
    simp [E, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hF_trace (x : sl (Fin 2) R) : (x.val * F.val).trace = x.val 0 1 := by
    simp [F, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, ?_⟩
  · have hxQ : slFinTwoDetForm R x = 0 := (QuadraticMap.mem_radical_iff'.mp hx).1
    have hxpol := (QuadraticMap.mem_radical_iff'.mp hx).2
    have h10 : x.val 1 0 = 0 := by
      have h := hxpol E
      rw [← sub_eq_zero, show slFinTwoDetForm R (x + E) - slFinTwoDetForm R E =
        QuadraticMap.polar (slFinTwoDetForm R) x E + slFinTwoDetForm R x by
          simp [QuadraticMap.polar]; ring, hxQ, add_zero, slFinTwoDetForm_polar, hE_trace] at h
      exact h
    have h01 : x.val 0 1 = 0 := by
      have h := hxpol F
      rw [← sub_eq_zero, show slFinTwoDetForm R (x + F) - slFinTwoDetForm R F =
        QuadraticMap.polar (slFinTwoDetForm R) x F + slFinTwoDetForm R x by
          simp [QuadraticMap.polar]; ring, hxQ, add_zero, slFinTwoDetForm_polar, hF_trace] at h
      exact h
    have hx11 := sl_fin_two_entry_one_one x
    have h00_sq : x.val 0 0 * x.val 0 0 = 0 := by
      rw [slFinTwoDetForm_apply, Matrix.det_fin_two, hx11, h01, h10] at hxQ
      simpa using hxQ
    have h00 : x.val 0 0 = 0 := mul_self_eq_zero.mp h00_sq
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx11, h00, h01, h10]
  · let f : (slFinTwoDetForm R).polarBilin.ker →ₗ[R] R :=
      { toFun := fun x ↦ x.val.val 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf : Function.Injective f := by
      intro x y hxy
      rw [← sub_eq_zero] at hxy ⊢
      set z : (slFinTwoDetForm R).polarBilin.ker := x - y
      have hz00 : z.val.val 0 0 = 0 := hxy
      have hz_ker : (slFinTwoDetForm R).polarBilin z.val = 0 := z.property
      have hzker (w : sl (Fin 2) R) : QuadraticMap.polar (slFinTwoDetForm R) z.val w = 0 := by
        rw [← QuadraticMap.polarBilin_apply_apply]
        exact LinearMap.congr_fun hz_ker w
      have h10 : z.val.val 1 0 = 0 := by simpa [slFinTwoDetForm_polar, hE_trace] using hzker E
      have h01 : z.val.val 0 1 = 0 := by simpa [slFinTwoDetForm_polar, hF_trace] using hzker F
      have hz11 := sl_fin_two_entry_one_one z.val
      have hz0 : z.val = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hz11, hz00, h01, h10]
      exact Subtype.ext hz0
    exact (LinearMap.rank_le_of_injective f hf).trans (by simp)

/-- Every linear automorphism of `sl (Fin 2) K` preserving square-zero elements scales
`slFinTwoDetForm K` by a nonzero scalar `α`. -/
theorem slFinTwoDetForm_comp_eq_smul
    {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (Φ : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K)
    (hsq : ∀ x : sl (Fin 2) K, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) :
    ∃ α : K, α ≠ 0 ∧ ∀ x : sl (Fin 2) K, slFinTwoDetForm K (Φ x) = α * slFinTwoDetForm K x := by
  let q : QuadraticForm K (sl (Fin 2) K) := (slFinTwoDetForm K).comp Φ.toLinearMap
  let H : sl (Fin 2) K := singleSubSingle (0 : Fin 2) 1 1
  let E : sl (Fin 2) K := single (0 : Fin 2) 1 (by decide) 1
  let F : sl (Fin 2) K := single (1 : Fin 2) 0 (by decide) 1
  have hq_zero (z : sl (Fin 2) K) (hz : z.val ^ 2 = 0) : q z = 0 := by
    have hΦz : (Φ z).val ^ 2 = 0 := hsq z hz
    rw [slFinTwoDetForm_sq (Φ z)] at hΦz
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) K ↦ m 0 0) hΦz
    simpa [q] using h00
  have hE_sq : E.val ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hF_sq : F.val ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hqE : q E = 0 := hq_zero E hE_sq
  have hqF : q F = 0 := hq_zero F hF_sq
  have hpoly (t : K) :
      t * QuadraticMap.polar q H E + t ^ 2 * (q H - QuadraticMap.polar q E F) -
        t ^ 3 * QuadraticMap.polar q H F = 0 := by
    let X : sl (Fin 2) K := t • H + E + (-(t ^ 2)) • F
    have hX_det : slFinTwoDetForm K X = 0 := by
      simp [X, H, E, F, slFinTwoDetForm_apply, Matrix.det_fin_two]
      ring
    have hX_sq : X.val ^ 2 = 0 := by
      rw [slFinTwoDetForm_sq X, hX_det, zero_smul]
    have hqX : q X = 0 := hq_zero X hX_sq
    have hX_expand : q X = t * QuadraticMap.polar q H E +
        t ^ 2 * (q H - QuadraticMap.polar q E F) - t ^ 3 * QuadraticMap.polar q H F := by
      dsimp only [X]
      rw [QuadraticMap.map_add q, QuadraticMap.map_add q, QuadraticMap.map_smul,
        QuadraticMap.map_smul, hqE, hqF, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right]
      simp only [smul_eq_mul]
      ring
    rwa [hX_expand] at hqX
  have h1 := hpoly 1
  have hneg1 := hpoly (-1)
  have h2 := hpoly 2
  have hb : q H - QuadraticMap.polar q E F = 0 := by
    have hsum : (2 : K) * (q H - QuadraticMap.polar q E F) = 0 := by
      linear_combination h1 + hneg1
    exact (mul_eq_zero.mp hsum).resolve_left (NeZero.ne (2 : K))
  have hc : QuadraticMap.polar q H F = 0 := by
    have h6 : (6 : K) ≠ 0 := by
      simpa only [show (6 : K) = 2 * 3 by norm_num] using
        mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (3 : K))
    have hmul : (6 : K) * QuadraticMap.polar q H F = 0 := by
      linear_combination 2 * h1 - h2 + 2 * hb
    exact (mul_eq_zero.mp hmul).resolve_left h6
  have ha : QuadraticMap.polar q H E = 0 := by
    linear_combination h1 - hb + hc
  have hEF : QuadraticMap.polar q E F = q H := (sub_eq_zero.mp hb).symm
  have hdecom (x : sl (Fin 2) K) :
      x = x.val 0 0 • H + x.val 0 1 • E + x.val 1 0 • F := by
    have hx11 := sl_fin_two_entry_one_one x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, E, F, hx11]
  have hscale (x : sl (Fin 2) K) : q x = q H * slFinTwoDetForm K x := by
    conv_lhs => rw [hdecom x]
    rw [QuadraticMap.map_add q, QuadraticMap.map_add q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, QuadraticMap.map_smul, hqE, hqF,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, ha, hc, hEF]
    have hx11 := sl_fin_two_entry_one_one x
    simp only [smul_eq_mul, slFinTwoDetForm_apply, Matrix.det_fin_two, hx11]
    ring
  refine ⟨q H, ?_, fun x ↦ hscale x⟩
  intro hα
  obtain ⟨y, hy⟩ := Φ.surjective H
  have h1' : (1 : K) = 0 := by
    have hH : slFinTwoDetForm K H = 1 := by
      simp [H, slFinTwoDetForm_apply, Matrix.det_fin_two]
    calc
      (1 : K) = slFinTwoDetForm K H := hH.symm
      _ = q y := by simp [q, hy]
      _ = q H * slFinTwoDetForm K y := hscale y
      _ = 0 := by rw [hα, zero_mul]
  exact one_ne_zero h1'

/-! ### 4. Orthogonal Reflections and `sl (Fin 2) K` Classification -/

private theorem slFinTwo_mul_add_mul {R : Type*} [CommRing R] (v x : sl (Fin 2) R) :
    v.val * x.val + x.val * v.val =
      QuadraticMap.polar (slFinTwoDetForm R) v x • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hv := sl_fin_two_entry_one_one v
  have hx := sl_fin_two_entry_one_one x
  rw [slFinTwoDetForm_polar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hv, hx] <;> ring

/-- Every reflection of `slFinTwoDetForm R` along an anisotropic `v : sl (Fin 2) R` equals
the negated conjugation `x ↦ (-1) • (g * x * g⁻¹)`, where `g = v` and
`g⁻¹ = (slFinTwoDetForm R v)⁻¹ • v`. -/
theorem slFinTwoDetForm_reflection_eq_neg_conj {R : Type*} [CommRing R]
    (v : sl (Fin 2) R) [Invertible (slFinTwoDetForm R v)] :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) R,
      g.val = v.val ∧ (g⁻¹).val = ⅟(slFinTwoDetForm R v) • v.val ∧
        ∀ x : sl (Fin 2) R,
          ((TauCeti.QuadraticMap.reflectionOrthogonal (slFinTwoDetForm R) v :
            sl (Fin 2) R ≃ₗ[R] sl (Fin 2) R) x).val = (-1 : R) • (g.val * x.val * (g⁻¹).val) := by
  let g : Matrix.GeneralLinearGroup (Fin 2) R :=
    { val := v.val
      inv := ⅟(slFinTwoDetForm R v) • v.val
      val_inv := by
        rw [Matrix.mul_smul, ← sq, slFinTwoDetForm_sq, smul_smul, invOf_mul_self, one_smul]
      inv_val := by
        rw [Matrix.smul_mul, ← sq, slFinTwoDetForm_sq, smul_smul, invOf_mul_self, one_smul] }
  refine ⟨g, rfl, rfl, fun x ↦ ?_⟩
  rw [TauCeti.QuadraticMap.coe_reflectionOrthogonal, TauCeti.QuadraticMap.reflection_apply]
  have hmul : v.val * x.val * v.val + slFinTwoDetForm R v • x.val =
      QuadraticMap.polar (slFinTwoDetForm R) v x • v.val := by
    calc
      v.val * x.val * v.val + slFinTwoDetForm R v • x.val
          = (v.val * x.val + x.val * v.val) * v.val := by
            rw [Matrix.add_mul, Matrix.mul_assoc x.val v.val v.val, ← sq, slFinTwoDetForm_sq v,
              Matrix.mul_smul, Matrix.mul_one]
      _ = QuadraticMap.polar (slFinTwoDetForm R) v x • v.val := by
            rw [slFinTwo_mul_add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hscaled := congrArg (⅟(slFinTwoDetForm R v) • ·) hmul
  simp only [smul_add, smul_smul, invOf_mul_self, one_smul] at hscaled
  rw [add_comm] at hscaled
  have hconj : g.val * x.val * (g⁻¹).val =
      -x.val + (⅟(slFinTwoDetForm R v) * QuadraticMap.polar (slFinTwoDetForm R) v x) • v.val := by
    change v.val * x.val * (⅟(slFinTwoDetForm R v) • v.val) = _
    rw [Matrix.mul_smul]
    exact eq_neg_add_of_add_eq hscaled
  rw [hconj]
  change (x - (⅟(slFinTwoDetForm R v) * QuadraticMap.polar (slFinTwoDetForm R) v x) • v).val = _
  simp only [neg_one_smul, neg_add_rev, neg_neg, add_comm, sub_eq_add_neg]
  rfl

private theorem list_prod_reflection_eq_smul_conj {K : Type*} [Field K]
    (l : List (TauCeti.QuadraticMap.orthogonalGroup (slFinTwoDetForm K)))
    (hl : ∀ r ∈ l, ∃ (v : sl (Fin 2) K) (_ : Invertible (slFinTwoDetForm K v)),
      TauCeti.QuadraticMap.reflectionOrthogonal (slFinTwoDetForm K) v = r) :
    ∃ (ε : Kˣ) (a : Matrix.GeneralLinearGroup (Fin 2) K),
      ∀ x : sl (Fin 2) K,
        ((l.prod : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K) x).val =
          (ε : K) • (a.val * x.val * (a⁻¹).val) := by
  induction l with
  | nil =>
    exact ⟨1, 1, fun x ↦ by simp⟩
  | cons r l ih =>
    obtain ⟨εl, al, hal⟩ := ih (fun s hs ↦ hl s (List.mem_cons_of_mem r hs))
    obtain ⟨v, _, rfl⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨gv, _, _, hgv⟩ := slFinTwoDetForm_reflection_eq_neg_conj v
    refine ⟨-εl, gv * al, fun x ↦ ?_⟩
    rw [List.prod_cons, Subgroup.coe_mul, mul_apply_eq_comp, hgv]
    rw [hal x, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_neg]
    simp only [Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev, Matrix.mul_assoc]
    congr 1
    simp

/-- **Šemrl's classification on `sl (Fin 2) K`**: over an algebraically closed field `K` of
characteristic distinct from `2` and `3`, every linear automorphism of `sl (Fin 2) K` preserving
square-zero elements is a nonzero scalar multiple of conjugation by some `a ∈ GL (Fin 2) K`. -/
theorem semrl_squareZero_preserver_sl_fin_two
    {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [NeZero (3 : K)]
    (Φ : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K)
    (hsq : ∀ x : sl (Fin 2) K, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin 2) K), c ≠ 0 ∧
      ∀ x : sl (Fin 2) K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val) := by
  obtain ⟨α, hα, hcomp⟩ := slFinTwoDetForm_comp_eq_smul Φ hsq
  obtain ⟨β, hβα⟩ := IsAlgClosed.isSquare α
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβα
    exact hα hβα
  let Ψlin : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K :=
    { toFun := fun x ↦ β⁻¹ • Φ x
      invFun := fun y ↦ Φ.symm (β • y)
      map_add' := fun x y ↦ by simp [smul_add]
      map_smul' := fun r x ↦ by simp [smul_comm r β⁻¹]
      left_inv := fun x ↦ by simp [smul_smul, mul_inv_cancel₀ hβ]
      right_inv := fun y ↦ by simp [smul_smul, inv_mul_cancel₀ hβ] }
  have hΨ_orth : Ψlin ∈ TauCeti.QuadraticMap.orthogonalGroup (slFinTwoDetForm K) := by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro x
    change slFinTwoDetForm K (β⁻¹ • Φ x) = slFinTwoDetForm K x
    rw [QuadraticMap.map_smul, hcomp x, hβα, smul_eq_mul]
    field_simp [hβ]
  let Ψ : TauCeti.QuadraticMap.orthogonalGroup (slFinTwoDetForm K) := ⟨Ψlin, hΨ_orth⟩
  obtain ⟨l, hlrefl, _, hlprod⟩ :=
    TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq
      (slFinTwoDetForm K) (nondegenerate_slFinTwoDetForm K) Ψ
  obtain ⟨ε, a, ha⟩ := list_prod_reflection_eq_smul_conj l hlrefl
  refine ⟨β * (ε : K), a, mul_ne_zero hβ ε.ne_zero, fun x ↦ ?_⟩
  have hΨx : ((Ψ : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K) x).val =
    (ε : K) • (a.val * x.val * (a⁻¹).val) := by
    rw [← hlprod]
    exact ha x
  have hΦx : Φ x = β • Ψlin x := by
    change Φ x = β • (β⁻¹ • Φ x)
    simp [smul_smul, mul_inv_cancel₀ hβ]
  change (Φ x).val = _
  rw [hΦx]
  change β • ((Ψ : sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K) x).val = _
  rw [hΨx, smul_smul]

/-! ### 5. Concrete Rational Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `ℚ` non-vacuity and nontrivial-scaling witness: scaling `sl (Fin 2) ℚ` by `2`
preserves square-zero elements and scales `slFinTwoDetForm ℚ` by `α = 4 ≠ 1`, while
`diag(1, -1)` has determinant norm `1 ≠ 0`. -/
theorem exists_slFinTwoDetForm_comp_eq_four_smul_rat :
    let Φ : sl (Fin 2) ℚ ≃ₗ[ℚ] sl (Fin 2) ℚ :=
      { toFun := fun x ↦ (2 : ℚ) • x
        invFun := fun x ↦ (2⁻¹ : ℚ) • x
        map_add' := fun x y ↦ smul_add (2 : ℚ) x y
        map_smul' := fun r x ↦ smul_comm (2 : ℚ) r x
        left_inv := fun x ↦ by simp [smul_smul]
        right_inv := fun x ↦ by simp [smul_smul] }
    let H : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 1
    slFinTwoDetForm ℚ H = 1 ∧
      (∀ x : sl (Fin 2) ℚ, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) ∧
      (∀ x : sl (Fin 2) ℚ, slFinTwoDetForm ℚ (Φ x) = 4 * slFinTwoDetForm ℚ x) ∧
      (4 : ℚ) ≠ 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simp [slFinTwoDetForm_apply, Matrix.det_fin_two]
  · intro x hx
    change ((2 : ℚ) • x.val) ^ 2 = 0
    rw [smul_pow, hx, smul_zero]
  · intro x
    change slFinTwoDetForm ℚ ((2 : ℚ) • x) = 4 * slFinTwoDetForm ℚ x
    rw [QuadraticMap.map_smul, smul_eq_mul]
    norm_num

private theorem not_exists_rat_sq_eq_eight : ¬ ∃ q : ℚ, q ^ 2 = 8 := by
  rintro ⟨q, hq⟩
  have hz : q.num ^ 2 = 8 * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 8 := by
      simpa [Rat.num_div_den] using hq
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq'' : (q.num : ℚ) ^ 2 = 8 * (q.den : ℚ) ^ 2 := by
      field_simp [hden] at hq'
      linarith
    exact_mod_cast hq''
  have hn : q.num.natAbs ^ 2 = 8 * q.den ^ 2 := by
    have hz' : ((q.num.natAbs : ℤ) ^ 2) = 8 * (q.den : ℤ) ^ 2 := by
      simpa [Int.natAbs_sq] using hz
    exact_mod_cast hz'
  have h2n : 2 ∣ q.num.natAbs := by
    have h2sq : 2 ∣ q.num.natAbs ^ 2 := ⟨4 * q.den ^ 2, by omega⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2sq
  obtain ⟨k, hk⟩ := h2n
  have h2n' : 2 ∣ q.num.natAbs := ⟨k, hk⟩
  have h2k : 2 ∣ k := by
    have hk2 : k ^ 2 = 2 * q.den ^ 2 := by
      rw [hk] at hn
      linarith
    have h2ksq : 2 ∣ k ^ 2 := ⟨q.den ^ 2, hk2⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2ksq
  obtain ⟨m, hm⟩ := h2k
  have h2d : 2 ∣ q.den := by
    have hm2 : q.den ^ 2 = 2 * m ^ 2 := by
      rw [hk, hm] at hn
      linarith
    have h2dsq : 2 ∣ q.den ^ 2 := ⟨m ^ 2, hm2⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dsq
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2n' h2d
  rw [q.reduced] at hgcd
  omega

/-- Concrete `ℚ` non-square scaling obstruction: there is no `ℚ`-linear automorphism of
`sl (Fin 2) ℚ` scaling `slFinTwoDetForm ℚ` by `2` (unlike over an algebraically closed field,
where scaling by a square root reduces every similarity to `O(Q)`). -/
theorem not_exists_slFinTwoDetForm_comp_eq_two_smul_rat :
    ¬ ∃ Ψ : sl (Fin 2) ℚ ≃ₗ[ℚ] sl (Fin 2) ℚ,
      ∀ x : sl (Fin 2) ℚ, slFinTwoDetForm ℚ (Ψ x) = 2 * slFinTwoDetForm ℚ x := by
  rintro ⟨Ψ, hΨ⟩
  let H : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 1
  let E : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1
  let F : sl (Fin 2) ℚ := single (1 : Fin 2) 0 (by decide) 1
  let b : Fin 3 → sl (Fin 2) ℚ := ![H, E, F]
  have hb_lin : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h00 := congrArg (fun z : sl (Fin 2) ℚ ↦ z.val 0 0) hg
    have h01 := congrArg (fun z : sl (Fin 2) ℚ ↦ z.val 0 1) hg
    have h10 := congrArg (fun z : sl (Fin 2) ℚ ↦ z.val 1 0) hg
    simp [Fin.sum_univ_three, b, H, E, F] at h00 h01 h10
    fin_cases i <;> simpa using ‹_›
  have hb_span : Submodule.span ℚ (Set.range b) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx11 := sl_fin_two_entry_one_one x
    have hdecom : x = x.val 0 0 • b 0 + x.val 0 1 • b 1 + x.val 1 0 • b 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b, H, E, F, hx11]
    rw [hdecom]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let B := Module.Basis.mk hb_lin hb_span.ge
  let A : Matrix (Fin 3) (Fin 3) ℚ := LinearMap.toMatrix B B Ψ.toLinearMap
  let G : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
    QuadraticMap.polar (slFinTwoDetForm ℚ) (B i) (B j)
  have hpol (x y : sl (Fin 2) ℚ) :
      QuadraticMap.polar (slFinTwoDetForm ℚ) (Ψ x) (Ψ y) =
        2 * QuadraticMap.polar (slFinTwoDetForm ℚ) x y := by
    simp only [QuadraticMap.polar, ← map_add, hΨ]
    ring
  have hgram : Aᵀ * G * A = (2 : ℚ) • G := by
    ext i j
    have hΨi : Ψ (B i) = ∑ k : Fin 3, A k i • B k := by
      simp [A, LinearMap.toMatrix_apply]
    have hΨj : Ψ (B j) = ∑ l : Fin 3, A l j • B l := by
      simp [A, LinearMap.toMatrix_apply]
    have hbilin : QuadraticMap.polar (slFinTwoDetForm ℚ) (Ψ (B i)) (Ψ (B j)) =
        (Aᵀ * G * A) i j := by
      rw [hΨi, hΨj]
      simp only [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, G,
        Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [← hbilin, hpol]
    simp [G]
  have hG_eq : G = !![(2 : ℚ), 0, 0; 0, 0, 1; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, B, b, H, E, F, slFinTwoDetForm_polar, Matrix.trace, Fin.sum_univ_two,
        Matrix.mul_apply]; norm_num
  have hG_det : G.det = -2 := by
    rw [hG_eq, Matrix.det_fin_three]
    norm_num
  have hdet_eq := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    hG_det] at hdet_eq
  exact not_exists_rat_sq_eq_eight ⟨A.det, by linarith⟩

end LieAlgebra.SpecialLinear
