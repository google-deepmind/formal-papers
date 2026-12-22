module

public import PaperLib.Geometry.Manifold.FrameVolume
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.TopForm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Oriented Carrollian Manifolds, Homogeneous Carroll Group, and Canonical Volume Tensors

This module formalizes oriented `(1 + n)`-dimensional Carrollian manifolds, the homogeneous
Carroll group `Carr(n)`, and canonical top-degree volume forms and polyvectors:

1. **Homogeneous Carroll group `Carr(n)`**: `DifferentialGeometry.IsCarrollianGroupMatrix`,
   unit determinant (`det A = 1`), subgroup closure (`1`, `*`, `⁻¹`), and realization as
   `DifferentialGeometry.carrollGroup n : Subgroup (GL (Fin (n + 1)) ℝ)`.
2. **Oriented Carrollian manifolds `(M, ξ̃, h̃, o)`**:
   `DifferentialGeometry.IsCarrollianAdaptedBasisAt`,
   `DifferentialGeometry.CarrollianManifold`, change-of-basis characterization via `Carr(n)`, and
   construction `DifferentialGeometry.CarrollianManifold.ofPosSemidef` from positive-definiteness
   of `h̃` on a spatial complement of `ℝ ∙ ξ̃`.
3. **Canonical global tensors**: nowhere-vanishing smooth top-degree volume form `volumeForm`,
   dual top form `dualTopFormAt`, top polyvector `topPolyvectorAt`, orientation agreement
   `orientation_ofTopForm_volumeForm`, and smooth canonical rank-1 tensor `kTildeTensor = ξ̃ ⊗ ξ̃`.

All results are proved under standard Lean axioms.

## References

* Marián Fecko, *Galilean and Carrollian Hodge star operators*, arXiv:2206.09788 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace DifferentialGeometry

/-! ### 1. Homogeneous Carroll Group `Carr(n)` -/

section CarrollGroup

variable {n : ℕ}

/-- A `(n + 1) × (n + 1)` real matrix `A` belongs to the homogeneous Carroll group `Carr(n)` if
`A 0 0 = 1`, `A (i + 1) 0 = 0` for all `i : Fin n`, and its spatial block
`R_{i, j} = A_{i+1, j+1}` lies in `SO(n)` (`Rᵀ * R = 1` and `R.det = 1`). -/
def IsCarrollianGroupMatrix (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  A 0 0 = 1 ∧ (∀ i : Fin n, A i.succ 0 = 0) ∧
    (let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
     Rᵀ * R = 1 ∧ R.det = 1)

/-- Unfolding equivalence for `IsCarrollianGroupMatrix`. -/
theorem isCarrollianGroupMatrix_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsCarrollianGroupMatrix A ↔ A 0 0 = 1 ∧ (∀ i : Fin n, A i.succ 0 = 0) ∧
      (let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
       Rᵀ * R = 1 ∧ R.det = 1) := Iff.rfl

/-- Every homogeneous Carroll group matrix has unit determinant (`det A = 1`). -/
theorem isCarrollianGroupMatrix_det {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) : A.det = 1 := by
  rcases hA with ⟨h00, hi0, _, hRdet⟩
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, h00]
    have hsub : A.submatrix (Fin.succAbove 0) Fin.succ =
        Matrix.of fun i j : Fin n ↦ A i.succ j.succ := by ext i j; rfl
    rw [hsub, hRdet]
  · intro i _ hi0'
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0'
    simp [hi0 k]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- The identity matrix belongs to `Carr(n)`. -/
theorem isCarrollianGroupMatrix_one (n : ℕ) :
    IsCarrollianGroupMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  refine ⟨by simp, fun i ↦ by simp [Fin.succ_ne_zero], ?_⟩
  have hR : (Matrix.of fun i j : Fin n ↦
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ j.succ) = 1 := by
    ext i j; simp [Matrix.one_apply, Fin.succ_inj]
  dsimp only; rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.det_one]; exact ⟨rfl, rfl⟩

/-- `Carr(n)` is closed under matrix multiplication. -/
theorem isCarrollianGroupMatrix_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) (hB : IsCarrollianGroupMatrix B) :
    IsCarrollianGroupMatrix (A * B) := by
  rcases hA with ⟨hA00, hAi0, hARTR, hARdet⟩
  rcases hB with ⟨hB00, hBi0, hBRTR, hBRdet⟩
  let RA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
  let RB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ B i.succ j.succ
  have h00 : (A * B) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hA00, hB00, one_mul]
    simp [hBi0]
  have hi0 : ∀ i : Fin n, (A * B) i.succ 0 = 0 := fun i ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hAi0 i, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hBi0 k, mul_zero]
  have hRAB : (Matrix.of fun i j : Fin n ↦ (A * B) i.succ j.succ) = RA * RB := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ, hAi0 i, zero_mul, zero_add,
      RA, RB]
  refine ⟨h00, hi0, ?_⟩
  change (Matrix.of fun i j : Fin n ↦ (A * B) i.succ j.succ)ᵀ *
    (Matrix.of fun i j : Fin n ↦ (A * B) i.succ j.succ) = 1 ∧
    (Matrix.of fun i j : Fin n ↦ (A * B) i.succ j.succ).det = 1
  rw [hRAB, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc RAᵀ RA RB,
    hARTR, Matrix.one_mul, hBRTR, Matrix.det_mul, hARdet, hBRdet, mul_one]
  exact ⟨rfl, rfl⟩

/-- `Carr(n)` is closed under matrix inversion. -/
theorem isCarrollianGroupMatrix_inv {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) : IsCarrollianGroupMatrix A⁻¹ := by
  have hAunit : IsUnit A.det := by rw [isCarrollianGroupMatrix_det hA]; exact isUnit_one
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAunit
  rcases hA with ⟨hA00, hAi0, hARTR, hARdet⟩
  let RA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
  let RB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A⁻¹ i.succ j.succ
  have hRA_mul_vec : RA.mulVec (fun k : Fin n ↦ A⁻¹ k.succ 0) = 0 := by
    ext i
    have h := congrFun (congrFun hAB i.succ) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hAi0 i, zero_mul, zero_add,
      Matrix.one_apply_ne (Fin.succ_ne_zero i)] at h
    exact h
  have hBi0 : ∀ k : Fin n, A⁻¹ k.succ 0 = 0 := fun k ↦ by
    have h1 := congrArg (Matrix.mulVec RAᵀ) hRA_mul_vec
    rw [Matrix.mulVec_mulVec, hARTR, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact congrFun h1 k
  have hB00 : A⁻¹ 0 0 = 1 := by
    have h := congrFun (congrFun hAB 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hA00, one_mul, Matrix.one_apply_eq] at h
    have hsum0 : ∑ k : Fin n, A 0 k.succ * A⁻¹ k.succ 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hBi0 k, mul_zero]
    linarith
  have hRARB : RA * RB = 1 := by
    ext i j
    have h := congrFun (congrFun hAB i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hAi0 i, zero_mul, zero_add, Matrix.one_apply] at h
    simp only [Fin.succ_inj] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h
  have hRB_eq : RB = RAᵀ := by
    calc RB = 1 * RB := (Matrix.one_mul RB).symm
      _ = (RAᵀ * RA) * RB := by rw [hARTR]
      _ = RAᵀ * (RA * RB) := Matrix.mul_assoc RAᵀ RA RB
      _ = RAᵀ := by rw [hRARB, Matrix.mul_one]
  have hRA_RRT : RA * RAᵀ = 1 := by
    have hRAunit : IsUnit RA.det := by rw [hARdet]; exact isUnit_one
    have hRAinv : RA⁻¹ = RAᵀ := Matrix.inv_eq_left_inv hARTR
    rw [← hRAinv, Matrix.mul_nonsing_inv RA hRAunit]
  refine ⟨hB00, hBi0, ?_⟩
  change RBᵀ * RB = 1 ∧ RB.det = 1
  rw [hRB_eq, Matrix.transpose_transpose, hRA_RRT, Matrix.det_transpose, hARdet]; exact ⟨rfl, rfl⟩

/-- The homogeneous Carroll group `Carr(n)` realized as a subgroup of `GL(n + 1, ℝ)`. -/
def carrollGroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) ℝ) where
  carrier := {g | IsCarrollianGroupMatrix (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)}
  one_mem' := isCarrollianGroupMatrix_one n
  mul_mem' ha hb := isCarrollianGroupMatrix_mul ha hb
  inv_mem' {g} hg := by
    have hmul : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change IsCarrollianGroupMatrix (g⁻¹).val
    rw [(Matrix.inv_eq_right_inv hmul).symm]
    exact isCarrollianGroupMatrix_inv hg

@[simp]
theorem mem_carrollGroup_iff (g : GL (Fin (n + 1)) ℝ) :
    g ∈ carrollGroup n ↔
      IsCarrollianGroupMatrix (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := Iff.rfl

end CarrollGroup

/-! ### 2. Oriented Carrollian Manifolds and Adapted Bases -/

section CarrollianManifoldDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E]

/-- A basis `e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)` is adapted to the oriented Carrollian
structure `(ξ̃, h̃, o)` at `x` if it is positively oriented (`e.orientation = o.orientationAt x`),
`e 0 = ξ̃ x`, and `h̃ x (e a) (e b) = diag(0, Iₙ)`. -/
@[expose] def IsCarrollianAdaptedBasisAt {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (xiTilde : ∀ x : M, TangentSpace I x)
    (hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (o : Manifold.Orientation I M (Fin (n + 1))) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) : Prop := e.orientation = o.orientationAt x ∧
  e 0 = xiTilde x ∧ (∀ a b : Fin (n + 1), hTilde x (e a) (e b) = if a = b ∧ a ≠ 0 then 1 else 0)

/-- An oriented `(1 + n)`-dimensional Carrollian manifold `(M, ξ̃, h̃, o)`:
- `xiTilde` is a smooth nowhere-vanishing Carrollian vector field,
- `hTilde` is a smooth symmetric type-`(0, 2)` spatial metric tensor field with
  `h̃(ξ̃, ·) = 0`,
- every tangent space admits a positively oriented adapted basis `(e₀, e₁, …, eₙ)`. -/
structure CarrollianManifold (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin (n + 1))) where
  /-- The nowhere-vanishing Carrollian vector field `ξ̃`. -/
  xiTilde : ∀ x : M, TangentSpace I x
  /-- Smoothness of `ξ̃` as a section of `TM`. -/
  xiTilde_smooth : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (xiTilde x))
  /-- `ξ̃` vanishes nowhere on `M`. -/
  xiTilde_ne_zero : ∀ x : M, xiTilde x ≠ 0
  /-- The spatial symmetric type-`(0, 2)` tensor field `h̃`. -/
  hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- Symmetry of `h̃`. -/
  hTilde_symm : ∀ (x : M) (v w : TangentSpace I x), hTilde x v w = hTilde x w v
  /-- Smoothness of `h̃` in local tangent trivializations. -/
  hTilde_smooth : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ hTilde y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j))
        (fun _ ↦ 0)) x₀
  /-- Degeneracy along the Carrollian vector field: `h̃(ξ̃, ·) = 0`. -/
  hTilde_ker_xiTilde : ∀ (x : M) (w : TangentSpace I x), hTilde x (xiTilde x) w = 0
  /-- Existence of a right-handed adapted frame at every point of `M`. -/
  exists_adaptedBasis : ∀ x : M,
    ∃ e : Basis (Fin (n + 1)) ℝ (TangentSpace I x), IsCarrollianAdaptedBasisAt xiTilde hTilde o x e

variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma bil_sum_sum {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) {d : ℕ} (c₁ c₂ : Fin d → ℝ) (u : Fin d → U) :
    B (∑ r, c₁ r • u r) (∑ s, c₂ s • u s) = ∑ r, ∑ s, c₁ r * (c₂ s * B (u r) (u s)) := by
  have hsum_apply (s : Finset (Fin d)) (f : Fin d → U →L[ℝ] ℝ) (w : U) :
      (∑ r ∈ s, f r) w = ∑ r ∈ s, f r w := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [map_sum B, hsum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [map_smul, smul_eq_mul]

private lemma adapted_bilinear_sum {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] (B : U →L[ℝ] U →L[ℝ] ℝ) (g : Fin (n + 1) → U)
    (hg : ∀ a b : Fin (n + 1), B (g a) (g b) = if a = b ∧ a ≠ 0 then 1 else 0)
    (c₁ c₂ : Fin (n + 1) → ℝ) :
    B (∑ r, c₁ r • g r) (∑ s, c₂ s • g s) = ∑ k : Fin n, c₁ k.succ * c₂ k.succ := by
  rw [bil_sum_sum]
  simp_rw [hg]
  have hrow (r : Fin (n + 1)) :
      (∑ s : Fin (n + 1), c₁ r * (c₂ s * (if r = s ∧ r ≠ 0 then (1 : ℝ) else 0))) =
        c₁ r * (c₂ r * (if r ≠ 0 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_eq_single r]
    · by_cases hr : r = 0 <;> simp [hr]
    · intro s _ hrs; simp [Ne.symm hrs]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hrow]
  rw [Fin.sum_univ_succ]
  have h0 : (if (0 : Fin (n + 1)) ≠ 0 then (1 : ℝ) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd rfl h
  rw [h0, mul_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (if k.succ ≠ 0 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_ne_zero k) h
  rw [hk, mul_one]

/-- Between any two bases `e` and `eHat` at `x` with `e` Carrollian-adapted, `eHat` is
Carrollian-adapted if and only if the change-of-basis matrix `e.toMatrix eHat` lies in the
homogeneous Carroll group `Carr(n)`. -/
theorem isCarrollianAdaptedBasisAt_iff_changeOfBasis {n : ℕ}
    {xiTilde : ∀ x : M, TangentSpace I x}
    {hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt xiTilde hTilde o x e)
    (eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsCarrollianAdaptedBasisAt xiTilde hTilde o x eHat ↔
      IsCarrollianGroupMatrix (e.toMatrix eHat) := by
  let Amat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := e.toMatrix eHat
  let A : Fin (n + 1) → Fin (n + 1) → ℝ := e.toMatrix eHat
  have heHat_expand (c : Fin (n + 1)) : eHat c = ∑ d, A d c • e d := by
    rw [← e.sum_repr (eHat c)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change (e.repr (eHat c)) d • e d = (e.toMatrix eHat) d c • e d
    rw [Basis.toMatrix_apply]
  have hh_eval (a b : Fin (n + 1)) :
      hTilde x (eHat a) (eHat b) = ∑ k : Fin n, A k.succ a * A k.succ b := by
    rw [heHat_expand a, heHat_expand b]
    exact adapted_bilinear_sum (hTilde x) e he.2.2 _ _
  constructor
  · rintro ⟨hor, h0', hh'⟩
    have hcol0 : ∀ b : Fin (n + 1), A b 0 = if b = 0 then 1 else 0 := fun b ↦ by
      have h1 : e.repr (eHat 0) b = e.repr (e 0) b := by rw [h0', he.2.1]
      change (e.toMatrix eHat) b 0 = if b = 0 then 1 else 0
      rw [Basis.toMatrix_apply, h1, Basis.repr_self, Finsupp.single_apply]
    have h00 : A 0 0 = 1 := by simpa using hcol0 0
    have hi0 : ∀ i : Fin n, A i.succ 0 = 0 := fun i ↦ by
      simpa [Fin.succ_ne_zero] using hcol0 i.succ
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
    have hRTR : Rᵀ * R = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hij := hh' i.succ j.succ
      rw [hh_eval] at hij
      simpa [R, Matrix.transpose_apply, Fin.succ_inj] using hij
    have hdetA : Amat.det = R.det := by
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
      · change (-1 : ℝ) ^ (0 : ℕ) * A 0 0 *
          (Amat.submatrix (Fin.succAbove 0) Fin.succ).det = R.det
        rw [pow_zero, one_mul, h00, one_mul]
        have hsub : Amat.submatrix (Fin.succAbove 0) Fin.succ = R := by ext i j; rfl
        rw [hsub]
      · intro i _ hi0'
        obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hi0'
        change (-1 : ℝ) ^ (m.succ : ℕ) * A m.succ 0 *
          (Amat.submatrix m.succ.succAbove Fin.succ).det = 0
        rw [hi0 m, mul_zero, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hdet_pos : 0 < Amat.det := (e.orientation_eq_iff_det_pos eHat).mp (he.1.trans hor.symm)
    have hRdet_sq : R.det ^ 2 = 1 := by
      have h : Rᵀ.det * R.det = 1 := by rw [← Matrix.det_mul, hRTR, Matrix.det_one]
      rw [Matrix.det_transpose, ← sq] at h; exact h
    have hRdet : R.det = 1 := by
      rcases sq_eq_one_iff.mp hRdet_sq with h1 | hm1
      · exact h1
      · linarith [hdetA ▸ hdet_pos]
    exact (isCarrollianGroupMatrix_iff _).mpr ⟨h00, hi0, hRTR, hRdet⟩
  · intro hA
    have hdetA : Amat.det = 1 := isCarrollianGroupMatrix_det hA
    obtain ⟨h00, hi0, hRTR, _⟩ := (isCarrollianGroupMatrix_iff _).mp hA
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
    have hor : eHat.orientation = o.orientationAt x := by
      rw [← he.1, Eq.comm, e.orientation_eq_iff_det_pos eHat]
      change 0 < Amat.det; rw [hdetA]; exact zero_lt_one
    have h0' : eHat 0 = xiTilde x := by
      rw [heHat_expand 0, Fin.sum_univ_succ]
      have h00' : A 0 0 = 1 := h00; have hi0' : ∀ i : Fin n, A i.succ 0 = 0 := hi0
      simp [h00', hi0', he.2.1]
    have hh' : ∀ a b : Fin (n + 1),
        hTilde x (eHat a) (eHat b) = if a = b ∧ a ≠ 0 then 1 else 0 := fun a b ↦ by
      rw [hh_eval]
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
      · simp [A, hi0]
      · simp [A, hi0]
      · simp [A, hi0]
      · have hij := congrFun (congrFun hRTR i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at hij
        simpa [R, Matrix.transpose_apply, Fin.succ_inj] using hij
    exact ⟨hor, h0', hh'⟩

namespace CarrollianManifold

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, `h̃(eₐ, e_b) = diag(0, Iₙ)`. -/
theorem hTilde_adapted {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (a b : Fin (n + 1)) :
    C.hTilde x (e a) (e b) = if a = b ∧ a ≠ 0 then 1 else 0 := he.2.2 a b

private def SpatialTangent (S : Type*) := S

private lemma exists_adaptedBasis_of_posSemidef {m : ℕ}
    (o : Manifold.Orientation I M (Fin (m + 1 + 1)))
    (xiTilde : ∀ x : M, TangentSpace I x)
    (xiTilde_ne_zero : ∀ x : M, xiTilde x ≠ 0)
    (hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hTilde_symm : ∀ (x : M) (v w : TangentSpace I x), hTilde x v w = hTilde x w v)
    (hTilde_ker_xiTilde : ∀ (x : M) (w : TangentSpace I x), hTilde x (xiTilde x) w = 0)
    (S : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (hS_compl : ∀ x : M, IsCompl (Submodule.span ℝ {xiTilde x}) (S x))
    (hTilde_pos : ∀ (x : M) (v : S x), v ≠ 0 → 0 < hTilde x v v)
    (x : M) :
    ∃ e : Basis (Fin (m + 1 + 1)) ℝ (TangentSpace I x),
      IsCarrollianAdaptedBasisAt xiTilde hTilde o x e := by
  classical
  let V := TangentSpace I x
  let W := S x
  have hVdim : finrank ℝ V = m + 1 + 1 :=
    (o.finrank_tangentSpace_eq x).trans (Fintype.card_fin (m + 1 + 1))
  have hspan_dim : finrank ℝ (Submodule.span ℝ {xiTilde x}) = 1 :=
    finrank_span_singleton (xiTilde_ne_zero x)
  have hWdim : finrank ℝ W = m + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {xiTilde x}) W
    rw [(hS_compl x).sup_eq_top, (hS_compl x).inf_eq_bot, finrank_top, finrank_bot,
      hVdim, hspan_dim] at hsum
    omega
  let instAdd : AddCommGroup (SpatialTangent W) := inferInstanceAs (AddCommGroup W)
  let instMod : Module ℝ (SpatialTangent W) := inferInstanceAs (Module ℝ W)
  let asW : SpatialTangent W → W := fun u ↦ u
  let core : @InnerProductSpace.Core ℝ (SpatialTangent W) _ instAdd instMod :=
    { inner := fun u v ↦ hTilde x (asW u : V) (asW v : V)
      conj_inner_symm := fun u v ↦ by simp [hTilde_symm x (asW v : V) (asW u : V)]
      re_inner_nonneg := fun u ↦ by
        by_cases hu : asW u = 0
        · have huV : (asW u : V) = 0 := by rw [hu, Submodule.coe_zero]
          simp [huV]
        · exact le_of_lt (hTilde_pos x (asW u) hu)
      definite := fun u hu ↦ by
        by_contra hne
        have hne' : asW u ≠ 0 := hne
        exact ne_of_gt (hTilde_pos x (asW u) hne') hu
      add_left := fun u v w ↦ by
        change hTilde x ((asW u : V) + (asW v : V)) (asW w : V) = _
        rw [map_add, add_apply]
      smul_left := fun u v r ↦ by
        change hTilde x (r • (asW u : V)) (asW v : V) = _
        simp [map_smul, smul_apply, smul_eq_mul] }
  let normedW : NormedAddCommGroup (SpatialTangent W) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SpatialTangent W) _ instAdd instMod core
  let innerW : @InnerProductSpace ℝ (SpatialTangent W) _ normedW.toSeminormedAddCommGroup :=
    @InnerProductSpace.ofCore ℝ (SpatialTangent W) _ instAdd instMod core.toCore
  let toW : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (SpatialTangent W) W
      normedW.toAddCommMonoid inferInstance innerW.toModule inferInstance :=
    { toFun := fun u ↦ u, invFun := fun u ↦ u, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hWdim' : @Module.finrank ℝ (SpatialTangent W) _
      normedW.toAddCommMonoid innerW.toModule = m + 1 := toW.finrank_eq.trans hWdim
  let instFinW : @FiniteDimensional ℝ (SpatialTangent W) _
      normedW.toAddCommGroup innerW.toModule := toW.symm.finiteDimensional
  let bW : OrthonormalBasis (Fin (m + 1)) ℝ (SpatialTangent W) :=
    (@stdOrthonormalBasis ℝ _ (SpatialTangent W) normedW innerW instFinW).reindex
      (finCongr hWdim')
  let bW_W : Fin (m + 1) → W := fun i ↦ toW (bW i)
  let v₀ : Fin (m + 1 + 1) → V := Fin.cases (xiTilde x) (fun i ↦ (bW_W i : V))
  have hv₀_li : LinearIndependent ℝ v₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hmem_span : c 0 • xiTilde x ∈ Submodule.span ℝ {xiTilde x} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hmem_W : (∑ i : Fin (m + 1), c i.succ • (bW_W i : V)) ∈ W :=
      Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (bW_W i).property
    have heq_neg : c 0 • xiTilde x = -(∑ i : Fin (m + 1), c i.succ • (bW_W i : V)) :=
      eq_neg_of_add_eq_zero_left hc
    have hc0_vec : c 0 • xiTilde x = 0 :=
      (Submodule.disjoint_def.mp (hS_compl x).disjoint) _ hmem_span
        (heq_neg ▸ Submodule.neg_mem W hmem_W)
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_vec).resolve_right (xiTilde_ne_zero x)
    have hsumW : (∑ i : Fin (m + 1), c i.succ • bW i) = 0 := by
      apply toW.injective
      rw [map_zero, map_sum]
      apply Subtype.ext
      push_cast
      have hsum_eq : (∑ i : Fin (m + 1), (toW (c i.succ • bW i) : V)) =
          ∑ i : Fin (m + 1), c i.succ • (bW_W i : V) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearEquiv.map_smul]; rfl
      rw [hsum_eq]
      simpa [v₀, bW_W, hc0] using hc
    exact fun a ↦ Fin.cases hc0
      (Fintype.linearIndependent_iff.mp bW.toBasis.linearIndependent _ hsumW) a
  have hv₀_sp : ⊤ ≤ Submodule.span ℝ (Set.range v₀) := by
    intro z _
    have hz : z ∈ Submodule.span ℝ {xiTilde x} ⊔ W := by rw [(hS_compl x).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    have hw_rep : w =
        ∑ i : Fin (m + 1), bW.toBasis.repr (toW.symm ⟨w, hw⟩) i • (bW_W i : V) := by
      have h1 := congrArg (fun u ↦ (toW u : V)) (bW.toBasis.sum_repr (toW.symm ⟨w, hw⟩))
      simp only [map_sum, LinearEquiv.map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        toW.apply_symm_apply] at h1
      exact h1.symm
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
    rw [hw_rep]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  let e₀ : Basis (Fin (m + 1 + 1)) ℝ V := Basis.mk hv₀_li hv₀_sp
  have he₀_0 : e₀ 0 = xiTilde x := by simp [e₀, v₀]
  have he₀_succ (i : Fin (m + 1)) : e₀ i.succ = (bW_W i : V) := by simp [e₀, v₀]
  let ε : ℝ := if e₀.orientation = o.orientationAt x then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  let uε : ℝˣ := ⟨ε, ε, by rw [← sq]; exact hε_sq, by rw [← sq]; exact hε_sq⟩
  let w : Fin (m + 1 + 1) → ℝˣ := Fin.cases 1 (Fin.cases uε (fun _ ↦ 1))
  let e : Basis (Fin (m + 1 + 1)) ℝ V := e₀.unitsSMul w
  have hw_sq (a : Fin (m + 1 + 1)) : (w a : ℝ) ^ 2 = 1 := by
    refine Fin.cases (by simp [w]) (fun i ↦ Fin.cases hε_sq (fun _ ↦ by simp [w]) i) a
  have hdet_w : (e₀.toMatrix e).det = ε := by
    have hmat : e₀.toMatrix e = Matrix.diagonal (fun a : Fin (m + 1 + 1) ↦ (w a : ℝ)) := by
      ext a b
      rw [Basis.toMatrix_apply, Basis.unitsSMul_apply, Units.smul_def, map_smul, Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hab : a = b <;> simp [hab]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ, Units.val_one, one_mul]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, uε, Units.val_one, Finset.prod_const_one, mul_one]
  have hor : e.orientation = o.orientationAt x := by
    by_cases hsame : e₀.orientation = o.orientationAt x
    · have hε1 : ε = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hsame h
      rw [← hsame, Eq.comm, e₀.orientation_eq_iff_det_pos e, e₀.det_apply, hdet_w, hε1]
      exact zero_lt_one
    · have hεm1 : ε = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hsame
      have hneg : (e₀.toMatrix e).det < 0 := by rw [hdet_w, hεm1]; norm_num
      have hne : e₀.orientation ≠ e.orientation := fun h ↦ by
        rw [e₀.orientation_eq_iff_det_pos e, e₀.det_apply] at h; linarith
      rcases _root_.Orientation.eq_or_eq_neg (o.orientationAt x) e₀.orientation
          (by rw [Nat.card_fin, hVdim]) with h1 | h2
      · exact absurd h1.symm hsame
      · rcases _root_.Orientation.eq_or_eq_neg e.orientation e₀.orientation
            (by rw [Nat.card_fin, hVdim]) with h3 | h4
        · exact absurd h3.symm hne
        · exact h4.trans h2.symm
  refine ⟨e, hor, ?_, fun a b ↦ ?_⟩
  · rw [Basis.unitsSMul_apply, show w 0 = 1 from rfl, one_smul, he₀_0]
  · simp only [e, Basis.unitsSMul_apply, Units.smul_def, map_smul, smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [he₀_0, hTilde_ker_xiTilde]
    · simp [he₀_0, hTilde_ker_xiTilde]
    · simp [he₀_0, hTilde_symm x _ (xiTilde x), hTilde_ker_xiTilde]
    · rw [he₀_succ i, he₀_succ j]
      have horth : hTilde x (bW_W i) (bW_W j) = if i = j then 1 else 0 :=
        @orthonormal_iff_ite ℝ (SpatialTangent W) _ normedW.toSeminormedAddCommGroup innerW
          (Fin (m + 1)) _ bW |>.mp bW.orthonormal i j
      rw [horth]
      by_cases hij : i = j
      · subst hij
        have hw1 : (w i.succ : ℝ) * (w i.succ : ℝ) = 1 := by rw [← sq]; exact hw_sq i.succ
        simp [hw1, Fin.succ_ne_zero]
      · simp [hij, Fin.succ_inj]

/-- Construct an oriented `(1 + (m + 1))`-dimensional Carrollian manifold from a smooth
nowhere-vanishing vector field `xiTilde`, a smooth symmetric type-`(0, 2)` tensor field `hTilde`
annihilating `xiTilde`, and positive definiteness of `hTilde` on a complement `S` of
`ℝ ∙ xiTilde`. -/
def ofPosSemidef {m : ℕ} (o : Manifold.Orientation I M (Fin (m + 1 + 1)))
    (xiTilde : ∀ x : M, TangentSpace I x)
    (xiTilde_smooth : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (xiTilde x)))
    (xiTilde_ne_zero : ∀ x : M, xiTilde x ≠ 0)
    (hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hTilde_symm : ∀ (x : M) (v w : TangentSpace I x), hTilde x v w = hTilde x w v)
    (hTilde_smooth : ∀ (x₀ : M) (b : Basis (Fin (m + 1 + 1)) ℝ E) (i j : Fin (m + 1 + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
          (Classical.propDecidable _)
          (fun hy ↦ hTilde y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j))
          (fun _ ↦ 0)) x₀)
    (hTilde_ker_xiTilde : ∀ (x : M) (w : TangentSpace I x), hTilde x (xiTilde x) w = 0)
    (S : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (hS_compl : ∀ x : M, IsCompl (Submodule.span ℝ {xiTilde x}) (S x))
    (hTilde_pos : ∀ (x : M) (v : S x), v ≠ 0 → 0 < hTilde x v v) :
    CarrollianManifold I M o where
  xiTilde := xiTilde
  xiTilde_smooth := xiTilde_smooth
  xiTilde_ne_zero := xiTilde_ne_zero
  hTilde := hTilde
  hTilde_symm := hTilde_symm
  hTilde_smooth := hTilde_smooth
  hTilde_ker_xiTilde := hTilde_ker_xiTilde
  exists_adaptedBasis := exists_adaptedBasis_of_posSemidef o xiTilde xiTilde_ne_zero hTilde
    hTilde_symm hTilde_ker_xiTilde S hS_compl hTilde_pos

end CarrollianManifold

end CarrollianManifoldDef

/-! ### 3. Canonical Volume Form, Dual Top Form, Top Polyvector, and `kTildeTensor` -/

section CanonicalTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ}
  {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)

namespace CarrollianManifold

/-- The canonical top-degree alternating form `ω_x = e⁰ ∧ e¹ ∧ ⋯ ∧ eⁿ` at `x ∈ M`, defined via any
right-handed adapted basis `e` at `x`. -/
def volumeFormAt (x : M) : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ManifoldFrame.volumeForm (C.exists_adaptedBasis x).choose

/-- `volumeFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem volumeFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    C.volumeFormAt x = ManifoldFrame.volumeForm e := by
  let e₀ := (C.exists_adaptedBasis x).choose
  have hA := (isCarrollianAdaptedBasisAt_iff_changeOfBasis
    (C.exists_adaptedBasis x).choose_spec e).mp he
  dsimp only [volumeFormAt]
  rw [ManifoldFrame.volumeForm_changeOfBasis e₀ e, isCarrollianGroupMatrix_det hA,
    inv_one, one_smul]

/-- `volumeFormAt` vanishes nowhere on `M`. -/
theorem volumeFormAt_ne_zero (x : M) : C.volumeFormAt x ≠ 0 := ManifoldFrame.volumeForm_ne_zero _

/-- The canonical dual top-degree alternating form representing the top polyvector
`ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` at `x ∈ M`. -/
def dualTopFormAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ManifoldFrame.dualTopForm (C.exists_adaptedBasis x).choose

/-- `dualTopFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem dualTopFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    C.dualTopFormAt x = ManifoldFrame.dualTopForm e := by
  let e₀ := (C.exists_adaptedBasis x).choose
  have hA := (isCarrollianAdaptedBasisAt_iff_changeOfBasis
    (C.exists_adaptedBasis x).choose_spec e).mp he
  dsimp only [dualTopFormAt]
  rw [ManifoldFrame.dualTopForm_changeOfBasis e₀ e, isCarrollianGroupMatrix_det hA, one_smul]

/-- The canonical top-degree polyvector `ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` in `⋀[ℝ]^{n+1} T_x M`. -/
def topPolyvectorAt (x : M) : ⋀[ℝ]^(n + 1) (TangentSpace I x) :=
  ManifoldFrame.topPolyvector (C.exists_adaptedBasis x).choose

/-- `topPolyvectorAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem topPolyvectorAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    C.topPolyvectorAt x = ManifoldFrame.topPolyvector e := by
  let e₀ := (C.exists_adaptedBasis x).choose
  have hA := (isCarrollianAdaptedBasisAt_iff_changeOfBasis
    (C.exists_adaptedBasis x).choose_spec e).mp he
  dsimp only [topPolyvectorAt]
  rw [ManifoldFrame.topPolyvector_changeOfBasis e₀ e, isCarrollianGroupMatrix_det hA, one_smul]

private lemma contMDiffAt_xiTilde_coord (C : CarrollianManifold I M o) (x₀ : M)
    (b : Basis (Fin (n + 1)) ℝ E) (a₀ : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ ((trivializationAt E (TangentSpace I) x₀).basisAt b hy).repr (C.xiTilde y) a₀)
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hcoord := ((contMDiffAt_totalSpace_iff (f := fun x ↦ TotalSpace.mk' E x (C.xiTilde x))).mp
    (C.xiTilde_smooth x₀)).2
  change ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x ↦ (e₀ (TotalSpace.mk' E x (C.xiTilde x))).2) x₀ at hcoord
  let lin : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) a₀).comp
      b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hrepr : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ lin (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2) x₀ :=
    lin.contDiff.contMDiff.contMDiffAt.comp x₀ hcoord
  refine hrepr.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  have hv_eq : C.xiTilde y =
      ∑ i, b.equivFun (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 i • e₀.basisAt b hy i := by
    have h1 : (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 =
        ∑ i, b.equivFun (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 i • b i :=
      (b.sum_repr (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2).symm
    have h2 : e₀.symmL ℝ y (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 = C.xiTilde y := by
      rw [Trivialization.symmL_apply]
      · exact e₀.symm_apply_apply_mk hy (C.xiTilde y)
      · exact hy
    conv_lhs => rw [← h2, h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Manifold.basisAt_apply]
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  conv_lhs => arg 1; arg 2; rw [hv_eq]
  rw [Basis.repr_sum_self]
  rfl

/-- Smoothness of the canonical Carrollian top-degree form `volumeFormAt`. -/
theorem isSmoothForm_volumeFormAt : IsSmoothForm I ∞ C.volumeFormAt := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hdim : Module.finrank ℝ E = n + 1 := o.card_eq.symm.trans (Fintype.card_fin (n + 1))
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  let c : ℝ := (Matrix.of fun i j : Fin (n + 1) ↦ b.repr (v j) i).det
  let φ : M → ℝ := fun y ↦ if hy : y ∈ e₀.baseSet then C.volumeFormAt y (e₀.basisAt b hy) else 0
  have heq_ev : (fun y ↦ C.volumeFormAt y (e₀.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀] fun y ↦ c * φ y := by
    filter_upwards [e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
      with y hy
    have hbas : ∀ j, e₀.symmL ℝ y (v j) = ∑ i, b.repr (v j) i • (e₀.basisAt b hy i) := fun j ↦ by
      conv_lhs => rw [← b.sum_repr (v j)]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, Manifold.basisAt_apply]
    have hmap : C.volumeFormAt y (e₀.symmL ℝ y ∘ v) = C.volumeFormAt y (e₀.basisAt b hy) * c := by
      have hdet_eq := AlternatingMap.eq_smul_basis_det (e₀.basisAt b hy)
        (C.volumeFormAt y).toAlternatingMap
      have hev := AlternatingMap.congr_fun hdet_eq (e₀.symmL ℝ y ∘ v)
      change C.volumeFormAt y (e₀.symmL ℝ y ∘ v) =
        (C.volumeFormAt y (e₀.basisAt b hy)) * (e₀.basisAt b hy).det (e₀.symmL ℝ y ∘ v) at hev
      rw [hev]; congr 1; rw [Basis.det_apply]; congr 1; ext i j
      simp only [Matrix.of_apply]; rw [Basis.toMatrix_apply, Function.comp_apply, hbas j]
      exact congrFun (Basis.repr_sum_self (e₀.basisAt b hy) (fun k ↦ b.repr (v j) k)) i
    rw [hmap, show φ y = C.volumeFormAt y (e₀.basisAt b hy) from
      dite_eq_left_of_eq_true (eq_true hy), mul_comm]
  suffices hφ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x₀ from
    (contMDiffAt_const.mul hφ).congr_of_eventuallyEq heq_ev
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let f₀ := e₀.basisAt b hx₀
  have hxi0 : ∃ a₀ : Fin (n + 1), f₀.repr (C.xiTilde x₀) a₀ ≠ 0 := by
    by_contra! hzero; apply C.xiTilde_ne_zero x₀; rw [← f₀.sum_repr (C.xiTilde x₀)]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hzero a, zero_smul]
  obtain ⟨a₀, ha₀⟩ := hxi0
  let u : M → ℝ := fun y ↦ @dite ℝ (y ∈ e₀.baseSet) (Classical.propDecidable _)
    (fun hy ↦ (e₀.basisAt b hy).repr (C.xiTilde y) a₀) (fun _ ↦ 0)
  let Hmat : M → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y ↦ Matrix.of fun i j ↦
    if hy : y ∈ e₀.baseSet then C.hTilde y (e₀.basisAt b hy i) (e₀.basisAt b hy j) else 0
  let adjEntry : M → ℝ := fun y ↦ (Hmat y).adjugate a₀ a₀
  have hu_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x₀ := contMDiffAt_xiTilde_coord C x₀ b a₀
  have hadj_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ adjEntry x₀ :=
    ManifoldFrame.contMDiffAt_adjugate_diag (fun i j ↦ C.hTilde_smooth x₀ b i j) a₀
  have h_sq_on (y : M) (hy : y ∈ e₀.baseSet) : (u y) ^ 2 * (φ y) ^ 2 = adjEntry y := by
    let fy := e₀.basisAt b hy
    let gy := (C.exists_adaptedBasis y).choose
    have hgy : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o y gy :=
      (C.exists_adaptedBasis y).choose_spec
    let Mmat := (fy.toMatrix gy)ᵀ
    let Amat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := gy.toMatrix fy
    let A : Fin (n + 1) → Fin (n + 1) → ℝ := gy.toMatrix fy
    have hA_fy : Amat * fy.toMatrix gy = 1 := gy.toMatrix_mul_toMatrix_flip fy
    have hMunit : IsUnit Mmat.det := by
      rw [Matrix.det_transpose, ← fy.det_apply]; exact fy.isUnit_det gy
    have hMinv : Mmat⁻¹ = Amatᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.transpose_mul, hA_fy, Matrix.transpose_one]
    have hφy : φ y = Amat.det := by
      have h1 : φ y = C.volumeFormAt y (e₀.basisAt b hy) := dite_eq_left_of_eq_true (eq_true hy)
      rw [h1, C.volumeFormAt_eq_of_adapted hgy, ManifoldFrame.volumeForm_apply]
    have huy : u y = Mmat 0 a₀ := by
      have h1u : u y = (e₀.basisAt b hy).repr (C.xiTilde y) a₀ :=
        dite_eq_left_of_eq_true (eq_true hy)
      rw [h1u, ← hgy.2.1]
      change (fy.repr (gy 0)) a₀ = (fy.toMatrix gy) a₀ 0
      rw [Basis.toMatrix_apply]
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (fun a : Fin (n + 1) ↦ if a = 0 then 0 else 1)
    have hHmat : Hmat y = Mmat⁻¹ * D * (Mmat⁻¹)ᵀ := by
      rw [hMinv, Matrix.transpose_transpose]
      ext i j
      have hHy : Hmat y i j = C.hTilde y (e₀.basisAt b hy i) (e₀.basisAt b hy j) := by
        dsimp only [Hmat]; rw [Matrix.of_apply]; exact dite_eq_left_of_eq_true (eq_true hy)
      rw [hHy]
      change C.hTilde y (fy i) (fy j) = (Amatᵀ * D * Amat) i j
      have hexp (c : Fin (n + 1)) : fy c = ∑ r, A r c • gy r := by
        rw [← gy.sum_repr (fy c)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (gy.repr (fy c)) r • gy r = (gy.toMatrix fy) r c • gy r
        rw [Basis.toMatrix_apply]
      rw [hexp i, hexp j, adapted_bilinear_sum (C.hTilde y) gy hgy.2.2]
      have hrhs : (Amatᵀ * D * Amat) i j =
          ∑ r : Fin (n + 1), A r i * (A r j * (if r = 0 then (0 : ℝ) else 1)) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [D]
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        change A r i * (if r = 0 then (0 : ℝ) else 1) * A r j =
          A r i * (A r j * (if r = 0 then (0 : ℝ) else 1))
        ring
      rw [hrhs, Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    have hadj_y : adjEntry y = (Amat.det) ^ 2 * (Mmat 0 a₀) ^ 2 := by
      have hMinv_unit : IsUnit (Mmat⁻¹).det := by
        rw [Matrix.det_nonsing_inv]; exact hMunit.ringInverse
      have hadj0 := ManifoldFrame.adjugate_diag_entry_eq Mmat⁻¹ hMinv_unit a₀
      have hinv2 : (Mmat⁻¹)⁻¹ = Mmat := Matrix.nonsing_inv_nonsing_inv Mmat hMunit
      have hMinv_det : (Mmat⁻¹).det = Amat.det := by rw [hMinv, Matrix.det_transpose]
      dsimp only [adjEntry]; rw [hHmat]
      calc (Mmat⁻¹ * D * (Mmat⁻¹)ᵀ).adjugate a₀ a₀
          = (Mmat⁻¹).det ^ 2 * ((Mmat⁻¹)⁻¹ 0 a₀) ^ 2 := hadj0
        _ = (Amat.det) ^ 2 * (Mmat 0 a₀) ^ 2 := by rw [hMinv_det, hinv2]
    rw [hadj_y, hφy, huy, mul_comm]
  have hu₀ : u x₀ ≠ 0 := by
    rw [show u x₀ = f₀.repr (C.xiTilde x₀) a₀ from dite_eq_left_of_eq_true (eq_true hx₀)]; exact ha₀
  have hφ₀_ne : φ x₀ ≠ 0 := by
    let gz := (C.exists_adaptedBasis x₀).choose; have hgz := (C.exists_adaptedBasis x₀).choose_spec
    have h1 : φ x₀ = C.volumeFormAt x₀ (e₀.basisAt b hx₀) := dite_eq_left_of_eq_true (eq_true hx₀)
    rw [h1, C.volumeFormAt_eq_of_adapted hgz, ManifoldFrame.volumeForm_apply, ← gz.det_apply]
    exact (gz.isUnit_det (e₀.basisAt b hx₀)).ne_zero
  have hadj₀ : 0 < adjEntry x₀ := by
    rw [← h_sq_on x₀ hx₀]; exact mul_pos (sq_pos_of_ne_zero hu₀) (sq_pos_of_ne_zero hφ₀_ne)
  have hpos_iff (z : M) (hz : z ∈ e₀.baseSet) :
      0 < φ z ↔ e₀.mapOrientation (Fin (n + 1)) hz (o.orientationAt z) = b.orientation := by
    let gz := (C.exists_adaptedBasis z).choose; have hgz := (C.exists_adaptedBasis z).choose_spec
    have hφz : φ z = (gz.toMatrix (e₀.basisAt b hz)).det := by
      have h1 : φ z = C.volumeFormAt z (e₀.basisAt b hz) := dite_eq_left_of_eq_true (eq_true hz)
      rw [h1, C.volumeFormAt_eq_of_adapted hgz, ManifoldFrame.volumeForm_apply]
    rw [hφz, ← gz.det_apply, ← gz.orientation_eq_iff_det_pos (e₀.basisAt b hz), hgz.1]
    dsimp only [Trivialization.basisAt]; rw [← e₀.mapOrientation_eq_orientation_iff hz]
  have hsign_ev : ∀ᶠ y in 𝓝 x₀, (0 < φ y ↔ 0 < φ x₀) := by
    have hmap_ev := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq e₀ hx₀
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀, hmap_ev] with y hy hmapy
    have hmapy' := hmapy hy
    simp only [Manifold.Orientation.toVectorBundleOrientation_apply] at hmapy'
    rw [hpos_iff y hy, hpos_iff x₀ hx₀, hmapy']
  exact ManifoldFrame.contMDiffAt_of_sq_eq_div hadj_smooth
    ((hu_smooth.mul hu_smooth).mul hadj_smooth) hadj₀.ne'
    (mul_pos (mul_self_pos.mpr hu₀) hadj₀)
    (by filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
        calc ((u y * u y) * adjEntry y) * (φ y) ^ 2
            = ((u y) ^ 2 * (φ y) ^ 2) * adjEntry y := by ring
          _ = (adjEntry y) ^ 2 := by rw [h_sq_on y hy, sq])
    hsign_ev

/-- The canonical global volume `(n + 1)`-form `ω` of the oriented Carrollian manifold
`(M, ξ̃, h̃, o)`. -/
def volumeForm : SmoothForm I M ℝ (n + 1) :=
  ⟨C.volumeFormAt, C.isSmoothForm_volumeFormAt.mem_smoothBundleForms⟩

@[simp]
theorem coe_volumeForm : (C.volumeForm : RoughForm I M ℝ (n + 1)) = C.volumeFormAt := by
  simp [volumeForm]

/-- The orientation induced by the nowhere-vanishing canonical Carrollian volume form `ω` agrees
with `o`. -/
theorem orientation_ofTopForm_volumeForm :
    Manifold.Orientation.ofTopForm (o.card_eq.symm.trans (Fintype.card_fin (n + 1)))
      C.volumeFormAt (C.isSmoothForm_volumeFormAt.of_le (by simp))
      C.volumeFormAt_ne_zero = o := by
  ext x
  let gx := (C.exists_adaptedBasis x).choose
  have hgx := (C.exists_adaptedBasis x).choose_spec
  rw [← hgx.1, Eq.comm, Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff,
    C.volumeFormAt_eq_of_adapted hgx, ManifoldFrame.volumeForm_apply_self]
  exact zero_lt_one

/-- The derived canonical type-`(2, 0)` tensor field `k̃ := ξ̃ ⊗ ξ̃` on a Carrollian manifold. -/
def kTildeTensor (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ := α (C.xiTilde x) * β (C.xiTilde x)

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, `k̃(eᵃ, eᵇ) = diag(1, 0, …, 0)`. -/
theorem kTildeTensor_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (a b : Fin (n + 1)) :
    C.kTildeTensor x (ManifoldFrame.continuousDualBasis e a)
      (ManifoldFrame.continuousDualBasis e b) = if a = 0 ∧ b = 0 then 1 else 0 := by
  have heval (c : Fin (n + 1)) :
      ManifoldFrame.continuousDualBasis e c (C.xiTilde x) = if c = 0 then 1 else 0 := by
    rw [← he.2.1, ManifoldFrame.continuousDualBasis_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [kTildeTensor, heval]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Smoothness of `k̃ = ξ̃ ⊗ ξ̃` in local tangent trivializations. -/
theorem kTildeTensor_smooth (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ C.kTildeTensor y
          (ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hprod := (contMDiffAt_xiTilde_coord C x₀ b i).mul (contMDiffAt_xiTilde_coord C x₀ b j)
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    with y hy
  rw [Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy),
    dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy)]
  simp only [kTildeTensor, ManifoldFrame.continuousDualBasis_apply]

end CarrollianManifold

end CanonicalTensors

end DifferentialGeometry
