module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLindeberg

/-!
# Two-Vertex Schur Minor Decoupling for 3rd-Order Edge Lindeberg Terms

This module isolates the deterministic two-vertex Schur complement identities and the
3rd-order Lindeberg decoupling bound for elementary off-diagonal Hermitian perturbations:

* `twoMinor` and `twoMinorQuad`: principal submatrix deleting `{a, b}` and the associated
  off-diagonal quadratic form.
* `resolvent_minor_diag_eq` and `resolvent_offdiag_eq_mul_twoMinorQuad`: exact 1-vertex and
  2-vertex Schur resolvent identities when `A a b = 0`.
* `abs_smoothedCount_sub_twoMinor_le`: leave-two-out stability `O(β)` for `smoothedCount`.
* `thirdOrderLeadingSymm`, `thirdOrderLeadingSkew`, and
  `abs_thirdDeriv_edgeCutoff_smoothedCount_sub_leading_le`: `O(β ^ 2)` decoupling of the 3rd-order
  Lindeberg derivative into a minor-conditioned bilinear form in rows `a` and `b`.
-/

open scoped ContDiff Matrix ComplexConjugate
open Complex Matrix

noncomputable section

public section

namespace ProbabilityTheory

/-! ### Two-vertex Schur minor decoupling for 3rd-order Lindeberg terms -/

/-- Principal submatrix obtained by deleting rows and columns `a` and `b`. -/
def twoMinor {n : Type*} (A : Matrix n n ℂ) (a b : n) :
    Matrix {x : n // x ≠ a ∧ x ≠ b} {x : n // x ≠ a ∧ x ≠ b} ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- Entry evaluation of `twoMinor`. -/
@[simp] theorem twoMinor_apply {n : Type*} (A : Matrix n n ℂ) (a b : n)
    (i j : {x : n // x ≠ a ∧ x ≠ b}) : twoMinor A a b i j = A i.val j.val := by
  simp [twoMinor]

/-- Deleting two rows and columns preserves Hermiticity. -/
theorem isHermitian_twoMinor {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (a b : n) :
    (twoMinor A a b).IsHermitian :=
  hA.submatrix Subtype.val

/-- Off-diagonal Schur quadratic form `∑_{k,l ∉ {a,b}} A a k * (A⁽ᵃᵇ⁾ - z • 1)⁻¹ k l * A l b`. -/
def twoMinorQuad {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (a b : n) :
    ℂ :=
  ∑ k : {x : n // x ≠ a ∧ x ≠ b}, ∑ l : {x : n // x ≠ a ∧ x ≠ b},
    A a k.val * (twoMinor A a b - z • 1)⁻¹ k l * A l.val b

private lemma sum_compl_singleton_add' {n : Type*} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommMonoid M] (i : n) (f : n → M) :
    f i + ∑ j : {x : n // x ≠ i}, f j.val = ∑ x : n, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  exact congrArg (f i + ·) (Finset.sum_bij (fun (j : {x : n // x ≠ i}) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl))

private lemma resolvent_row_minor_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a : n)
    (k : {x : n // x ≠ a}) :
    (A - z • 1)⁻¹ a k.val = -((A - z • 1)⁻¹ a a *
      ∑ l : {x : n // x ≠ a}, A a l.val *
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ) - z • 1)⁻¹ l k) := by
  set M₁ : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := A.submatrix Subtype.val Subtype.val
  set R := (A - z • 1)⁻¹
  set R₁ := (M₁ - z • 1)⁻¹
  have hM₁ : M₁.IsHermitian := hA.submatrix (Subtype.val : {x : n // x ≠ a} → n)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (hM₁.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul : R * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv₁ : (M₁ - z • 1) * R₁ = 1 := Matrix.mul_nonsing_inv _ hu₁
  have hsys : (fun l : {x : n // x ≠ a} ↦ R a l.val) ᵥ* (M₁ - z • 1) =
      -(R a a • fun m : {x : n // x ≠ a} ↦ A a m.val) := by
    ext m
    have hm := congrFun (congrFun hmul a) m.val
    rw [Matrix.mul_apply, ← sum_compl_singleton_add' a] at hm
    have h0 : (1 : Matrix n n ℂ) a m.val = 0 := by simp [m.property.symm]
    have hAm : (A - z • 1) a m.val = A a m.val := by simp [m.property.symm]
    have hMlm (l : {x : n // x ≠ a}) : (A - z • 1) l.val m.val = (M₁ - z • 1) l m := by
      simp [M₁, Matrix.one_apply, Subtype.ext_iff]
    simp only [h0, hAm, hMlm] at hm
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hm
  have hvec : (fun l : {x : n // x ≠ a} ↦ R a l.val) =
      -(R a a • ((fun m : {x : n // x ≠ a} ↦ A a m.val) ᵥ* R₁)) := by
    let v : {x : n // x ≠ a} → ℂ := fun l ↦ R a l.val
    calc v = v ᵥ* ((M₁ - z • 1) * R₁) := by rw [hinv₁, Matrix.vecMul_one]
      _ = (v ᵥ* (M₁ - z • 1)) ᵥ* R₁ := (Matrix.vecMul_vecMul v (M₁ - z • 1) R₁).symm
      _ = -(R a a • ((fun m ↦ A a m.val) ᵥ* R₁)) := by
            rw [show v ᵥ* (M₁ - z • 1) = -(R a a • fun m : {x : n // x ≠ a} ↦ A a m.val) from hsys,
              Matrix.neg_vecMul, Matrix.smul_vecMul]
  simpa [Matrix.vecMul, dotProduct, R, R₁, M₁] using congrFun hvec k

private lemma resolvent_col_minor_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a : n)
    (j : {x : n // x ≠ a}) :
    (A - z • 1)⁻¹ j.val a = -((A - z • 1)⁻¹ a a *
      ∑ l : {x : n // x ≠ a},
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ) - z • 1)⁻¹ j l * A l.val a) := by
  set M₁ : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := A.submatrix Subtype.val Subtype.val
  set R := (A - z • 1)⁻¹
  set R₁ := (M₁ - z • 1)⁻¹
  have hM₁ : M₁.IsHermitian := hA.submatrix (Subtype.val : {x : n // x ≠ a} → n)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (hM₁.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul : (A - z • 1) * R = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv₁ : R₁ * (M₁ - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu₁
  have hsys : (M₁ - z • 1) *ᵥ (fun l : {x : n // x ≠ a} ↦ R l.val a) =
      -(R a a • fun m : {x : n // x ≠ a} ↦ A m.val a) := by
    ext m
    have hm := congrFun (congrFun hmul m.val) a
    rw [Matrix.mul_apply, ← sum_compl_singleton_add' a] at hm
    have h0 : (1 : Matrix n n ℂ) m.val a = 0 := by simp [m.property]
    have hAm : (A - z • 1) m.val a = A m.val a := by simp [m.property]
    have hMml (l : {x : n // x ≠ a}) : (A - z • 1) m.val l.val = (M₁ - z • 1) m l := by
      simp [M₁, Matrix.one_apply, Subtype.ext_iff]
    simp only [h0, hAm, hMml] at hm
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hm
  have hvec : (fun l : {x : n // x ≠ a} ↦ R l.val a) =
      -(R a a • (R₁ *ᵥ fun m : {x : n // x ≠ a} ↦ A m.val a)) := by
    let v : {x : n // x ≠ a} → ℂ := fun l ↦ R l.val a
    let Mz : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := M₁ - z • 1
    calc v = (R₁ * Mz) *ᵥ v := by rw [hinv₁, Matrix.one_mulVec]
      _ = R₁ *ᵥ (Mz *ᵥ v) := (Matrix.mulVec_mulVec v R₁ Mz).symm
      _ = -(R a a • (R₁ *ᵥ fun m ↦ A m.val a)) := by
            rw [show Mz *ᵥ v = -(R a a • fun m : {x : n // x ≠ a} ↦ A m.val a) from hsys,
              Matrix.mulVec_neg, Matrix.mulVec_smul]
  simpa [Matrix.mulVec, dotProduct, R, R₁, M₁] using congrFun hvec j

private lemma inv_sub_smul_one_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (A.submatrix e e - z • 1)⁻¹ = ((A - z • 1)⁻¹).submatrix e e := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hsub : A.submatrix e e - z • (1 : Matrix m m ℂ) = (A - z • 1).submatrix e e := by
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  rw [hsub]
  refine Matrix.inv_eq_right_inv ?_
  calc (A - z • 1).submatrix e e * (A - z • 1)⁻¹.submatrix e e
      = ((A - z • 1) * (A - z • 1)⁻¹).submatrix e e := Matrix.submatrix_mul_equiv _ _ e e e
    _ = (1 : Matrix n n ℂ).submatrix e e := by rw [Matrix.mul_nonsing_inv _ hu]
    _ = 1 := Matrix.submatrix_one_equiv e

/-- Exact Schur identity relating `(A - z • 1)⁻¹` and its 1-vertex minor diagonal entry:
`G a a * G⁽ᵃ⁾ b b = G a a * G b b - G b a * G a b`. -/
theorem resolvent_minor_diag_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a b : n} (hab : a ≠ b) :
    (A - z • 1)⁻¹ a a *
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ) - z • 1)⁻¹ ⟨b, hab.symm⟩ ⟨b, hab.symm⟩ =
      (A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b b - (A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b := by
  set b' : {x : n // x ≠ a} := ⟨b, hab.symm⟩
  have hmin := hA.inv_sub_smul_one_apply_minor hz a b' b'
  have hrow := resolvent_row_minor_eq hA hz a b'
  have hcol := resolvent_col_minor_eq hA hz a b'
  have hstar : star (fun x : {x : n // x ≠ a} ↦ A x.val a) =
      fun x : {x : n // x ≠ a} ↦ A a x.val := by
    ext x; exact hA.apply a x.val
  rw [hstar] at hmin
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct] at hmin
  change (A - z • 1)⁻¹ a a * _ = (A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b'.val b'.val -
    (A - z • 1)⁻¹ b'.val a * (A - z • 1)⁻¹ a b'.val
  rw [hmin, hcol, hrow]
  ring

/-- Exact 2-vertex Schur factorization for the off-diagonal resolvent entry when `A a b = 0`:
`G a b = (G a a * G b b - G b a * G a b) * twoMinorQuad A z a b`. -/
theorem resolvent_offdiag_eq_mul_twoMinorQuad {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a b : n} (hab : a ≠ b)
    (hAab : A a b = 0) :
    (A - z • 1)⁻¹ a b =
      ((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b b - (A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) *
        twoMinorQuad A z a b := by
  set M₁ : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := A.submatrix Subtype.val Subtype.val
  set b' : {x : n // x ≠ a} := ⟨b, hab.symm⟩
  have hM₁ : M₁.IsHermitian := hA.submatrix (Subtype.val : {x : n // x ≠ a} → n)
  let e : {y : {x : n // x ≠ a} // y ≠ b'} ≃ {x : n // x ≠ a ∧ x ≠ b} :=
    { toFun := fun y ↦ ⟨y.val.val, y.val.property, fun h ↦ y.property (Subtype.ext h)⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun h ↦ x.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hM₂_eq : (M₁.submatrix Subtype.val Subtype.val :
      Matrix {y : {x : n // x ≠ a} // y ≠ b'} {y : {x : n // x ≠ a} // y ≠ b'} ℂ) =
      (twoMinor A a b).submatrix e e := rfl
  have hR₂_eq : ((M₁.submatrix Subtype.val Subtype.val :
      Matrix {y : {x : n // x ≠ a} // y ≠ b'} {y : {x : n // x ≠ a} // y ≠ b'} ℂ) - z • 1)⁻¹ =
      ((twoMinor A a b - z • 1)⁻¹).submatrix e e := by
    rw [hM₂_eq]
    exact inv_sub_smul_one_submatrix_equiv e (isHermitian_twoMinor hA a b) hz
  have hrow := resolvent_row_minor_eq hA hz a b'
  have hsum_drop : ∑ k : {x : n // x ≠ a}, A a k.val * (M₁ - z • 1)⁻¹ k b' =
      ∑ k : {y : {x : n // x ≠ a} // y ≠ b'}, A a k.val.val * (M₁ - z • 1)⁻¹ k.val b' := by
    rw [← sum_compl_singleton_add' b' (fun k : {x : n // x ≠ a} ↦ A a k.val * (M₁ - z • 1)⁻¹ k b')]
    simp [b', hAab]
  have hsum_col : ∑ k : {y : {x : n // x ≠ a} // y ≠ b'}, A a k.val.val * (M₁ - z • 1)⁻¹ k.val b' =
      -((M₁ - z • 1)⁻¹ b' b' * twoMinorQuad A z a b) := by
    have hterm (k : {y : {x : n // x ≠ a} // y ≠ b'}) :
        A a k.val.val * (M₁ - z • 1)⁻¹ k.val b' =
          -((M₁ - z • 1)⁻¹ b' b' *
            ∑ l : {y : {x : n // x ≠ a} // y ≠ b'},
              A a k.val.val * (twoMinor A a b - z • 1)⁻¹ (e k) (e l) * A l.val.val b) := by
      have hcol := resolvent_col_minor_eq hM₁ hz b' k
      rw [hR₂_eq] at hcol
      rw [hcol, mul_neg, ← mul_assoc, mul_comm (A a k.val.val) ((M₁ - z • 1)⁻¹ b' b'), mul_assoc,
        Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [M₁, Matrix.submatrix_apply, b']
      ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    rw [twoMinorQuad]
    calc ∑ k : {y : {x : n // x ≠ a} // y ≠ b'},
            ∑ l : {y : {x : n // x ≠ a} // y ≠ b'},
              A a k.val.val * (twoMinor A a b - z • 1)⁻¹ (e k) (e l) * A l.val.val b
        = ∑ k : {y : {x : n // x ≠ a} // y ≠ b'},
            ∑ l' : {x : n // x ≠ a ∧ x ≠ b},
              A a (e k).val * (twoMinor A a b - z • 1)⁻¹ (e k) l' * A l'.val b :=
          Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp e (fun l' : {x : n // x ≠ a ∧ x ≠ b} ↦
            A a (e k).val * (twoMinor A a b - z • 1)⁻¹ (e k) l' * A l'.val b)
      _ = ∑ k' : {x : n // x ≠ a ∧ x ≠ b},
            ∑ l' : {x : n // x ≠ a ∧ x ≠ b},
              A a k'.val * (twoMinor A a b - z • 1)⁻¹ k' l' * A l'.val b :=
          Equiv.sum_comp e (fun k' : {x : n // x ≠ a ∧ x ≠ b} ↦
            ∑ l' : {x : n // x ≠ a ∧ x ≠ b},
              A a k'.val * (twoMinor A a b - z • 1)⁻¹ k' l' * A l'.val b)
  calc (A - z • 1)⁻¹ a b
      = -((A - z • 1)⁻¹ a a * ∑ k : {x : n // x ≠ a}, A a k.val * (M₁ - z • 1)⁻¹ k b') := hrow
    _ = -((A - z • 1)⁻¹ a a * (-((M₁ - z • 1)⁻¹ b' b' * twoMinorQuad A z a b))) := by
          rw [hsum_drop, hsum_col]
    _ = ((A - z • 1)⁻¹ a a * (M₁ - z • 1)⁻¹ b' b') * twoMinorQuad A z a b := by ring
    _ = ((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b b - (A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) *
          twoMinorQuad A z a b := by rw [resolvent_minor_diag_eq hA hz hab]

/-- `smoothedCount` is invariant under index-type reindexing `e : m ≃ n`. -/
theorem smoothedCount_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    smoothedCount (A.submatrix e e) E₁ E₂ η = smoothedCount A E₁ E₂ η := by
  rw [smoothedCount_def, smoothedCount_def]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [inv_sub_smul_one_submatrix_equiv e hA (z := (x : ℂ) + (η : ℂ) * I) (by simp [hη])]
  congr 1
  simpa [Matrix.trace, Matrix.diag] using
    Equiv.sum_comp e (fun i : n ↦ (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)

/-- Two-vertex leave-two-out bound for `smoothedCount` near the edge where `G a a, G b b ≈ -1`. -/
theorem abs_smoothedCount_sub_twoMinor_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β) (hβ4 : β ≤ 1 / 4)
    (hG_diag : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i + 1‖ ≤ β)
    (hG_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β) :
    |smoothedCount A E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| ≤ 6 * β := by
  set M₁ : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := A.submatrix Subtype.val Subtype.val
  set b' : {x : n // x ≠ a} := ⟨b, hab.symm⟩
  have hM₁ : M₁.IsHermitian := hA.submatrix Subtype.val
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hdiag_props (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) (i : n)
      (hi : i ∈ ({a, b} : Finset n)) :
      ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(3 / 4 : ℝ) ∧
      ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im ≤ β ∧
      (3 / 4 : ℝ) ≤ ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i‖ := by
    set g := (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
    have hg : ‖g + 1‖ ≤ β := hG_diag E hE i hi
    have hre : |g.re + 1| ≤ β := by
      simpa using (Complex.abs_re_le_norm (g + 1)).trans hg
    have him : |g.im| ≤ β := by
      simpa using (Complex.abs_im_le_norm (g + 1)).trans hg
    have hre_le : g.re ≤ -(3 / 4 : ℝ) := by linarith [(abs_le.mp hre).2]
    have hnorm_ge : (3 / 4 : ℝ) ≤ ‖g‖ := by
      have habs : (3 / 4 : ℝ) ≤ |g.re| := by rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans (Complex.abs_re_le_norm g)
    exact ⟨hre_le, (le_abs_self g.im).trans him, hnorm_ge⟩
  have hstep1 : |smoothedCount A E₁ E₂ η - smoothedCount M₁ E₁ E₂ η| ≤ 2 * β := by
    have h1 := abs_smoothedCount_sub_minor_le_of_re_le hA E₁ E₂ hη a
      ((hdiag_props E₁ (by simp) a (by simp)).1.trans (by norm_num))
      ((hdiag_props E₂ (by simp) a (by simp)).1.trans (by norm_num))
    have him1 := (hdiag_props E₁ (by simp) a (by simp)).2.1
    have him2 := (hdiag_props E₂ (by simp) a (by simp)).2.1
    have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
    calc |smoothedCount A E₁ E₂ η - smoothedCount M₁ E₁ E₂ η|
        ≤ (2 / Real.pi) * (β + β) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ 1 * (β + β) := mul_le_mul_of_nonneg_right h2pi (by linarith)
      _ = 2 * β := by ring
  have hM₁_props (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
      ((M₁ - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b' b').re ≤ -(1 / 2 : ℝ) ∧
      ((M₁ - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b' b').im ≤ (3 / 2 : ℝ) * β := by
    set z : ℂ := (E : ℂ) + (η : ℂ) * I
    have hz : z.im ≠ 0 := by simp [z, hη.ne']
    have hGa := hdiag_props E hE a (by simp)
    have hGb := hdiag_props E hE b (by simp)
    have hGne : (A - z • 1)⁻¹ a a ≠ 0 := norm_pos_iff.mp (by linarith [hGa.2.2])
    have heq : (M₁ - z • 1)⁻¹ b' b' = (A - z • 1)⁻¹ b b -
        ((A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) / (A - z • 1)⁻¹ a a := by
      have hsch := resolvent_minor_diag_eq hA hz hab
      apply mul_left_cancel₀ hGne
      rw [mul_sub, mul_div_cancel₀ _ hGne]
      exact hsch
    have hcorr : ‖((A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) / (A - z • 1)⁻¹ a a‖ ≤
        (1 / 2 : ℝ) * β := by
      rw [norm_div, norm_mul]
      have hnum : ‖(A - z • 1)⁻¹ b a‖ * ‖(A - z • 1)⁻¹ a b‖ ≤ β ^ 2 := by
        rw [sq]
        exact mul_le_mul (hG_off E hE).2 (hG_off E hE).1 (norm_nonneg _) hβ
      calc ‖(A - z • 1)⁻¹ b a‖ * ‖(A - z • 1)⁻¹ a b‖ / ‖(A - z • 1)⁻¹ a a‖
          ≤ β ^ 2 / (3 / 4 : ℝ) :=
            div_le_div₀ (sq_nonneg β) hnum (by norm_num) hGa.2.2
        _ ≤ (1 / 2 : ℝ) * β := by nlinarith
    rw [heq, Complex.sub_re, Complex.sub_im]
    have hcre := (Complex.abs_re_le_norm _).trans hcorr
    have hcim := (Complex.abs_im_le_norm _).trans hcorr
    exact ⟨by linarith [(abs_le.mp hcre).1, hGb.1], by linarith [(abs_le.mp hcim).1, hGb.2.1]⟩
  let e : {y : {x : n // x ≠ a} // y ≠ b'} ≃ {x : n // x ≠ a ∧ x ≠ b} :=
    { toFun := fun y ↦ ⟨y.val.val, y.val.property, fun h ↦ y.property (Subtype.ext h)⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun h ↦ x.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsc_eq : smoothedCount (M₁.submatrix Subtype.val Subtype.val :
      Matrix {y : {x : n // x ≠ a} // y ≠ b'} {y : {x : n // x ≠ a} // y ≠ b'} ℂ) E₁ E₂ η =
      smoothedCount (twoMinor A a b) E₁ E₂ η :=
    smoothedCount_submatrix_equiv e (isHermitian_twoMinor hA a b) E₁ E₂ hη.ne'
  have hstep2 : |smoothedCount M₁ E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| ≤ 3 * β := by
    rw [← hsc_eq]
    have h2 := abs_smoothedCount_sub_minor_le_of_re_le hM₁ E₁ E₂ hη b'
      (hM₁_props E₁ (by simp)).1 (hM₁_props E₂ (by simp)).1
    have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
    calc |smoothedCount M₁ E₁ E₂ η - smoothedCount _ E₁ E₂ η|
        ≤ (2 / Real.pi) * ((3 / 2 : ℝ) * β + (3 / 2 : ℝ) * β) :=
          h2.trans (mul_le_mul_of_nonneg_left
            (add_le_add (hM₁_props E₁ (by simp)).2 (hM₁_props E₂ (by simp)).2) (by positivity))
      _ ≤ 1 * (3 * β) := by
          have : (3 / 2 : ℝ) * β + (3 / 2 : ℝ) * β = 3 * β := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h2pi (by linarith)
      _ = 3 * β := one_mul _
  have htri := abs_sub_le (smoothedCount A E₁ E₂ η) (smoothedCount M₁ E₁ E₂ η)
    (smoothedCount (twoMinor A a b) E₁ E₂ η)
  linarith

/-- Decoupled 3rd-order leading term for `B = Matrix.symmElementary a b` (`a ≠ b`), purely bilinear
in rows `a, b` with coefficient depending only on `twoMinor A a b`. -/
def thirdOrderLeadingSymm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  -(6 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
    ((twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a +
        twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b).im -
      (twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a +
        twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b).im)

/-- Decoupled 3rd-order leading term for `B = Matrix.skewHermitianElementary a b` (`a ≠ b`),
purely bilinear in rows `a, b` with coefficient depending only on `twoMinor A a b`. -/
def thirdOrderLeadingSkew {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  -(6 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
    ((I * (twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a -
        twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
      (I * (twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a -
        twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im)

private lemma abs_deriv_edgeCutoff_sub_le (x y : ℝ) :
    |deriv gueEdgeCut x - deriv gueEdgeCut y| ≤ edgeCutoffDerivMax * |x - y| := by
  have hhd : ∀ s : ℝ, HasDerivAt (deriv gueEdgeCut) (iteratedDeriv 2 gueEdgeCut s) s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : ContDiffAt ℝ 1 (deriv gueEdgeCut) s := by
      have heq : deriv gueEdgeCut = fun u ↦ (fderiv ℝ gueEdgeCut u) 1 := funext fun _ ↦ rfl
      rw [heq]
      exact ((contDiff_gueEdgeCut.contDiffAt.of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).fderiv_right
        (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (h1.differentiableAt one_ne_zero).hasDerivAt
  have hbd := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hhd s).hasDerivWithinAt)
    (fun s _ ↦ by simpa [Real.norm_eq_abs] using (abs_iteratedDeriv_edgeCutoff_le s).2.1)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hbd

private lemma norm_offdiag_sub_twoMinorQuad_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a b : n} (hab : a ≠ b)
    (hAab : A a b = 0) {β : ℝ} (hβ : 0 ≤ β) (hβ4 : β ≤ 1 / 4)
    (hGaa : ‖(A - z • 1)⁻¹ a a + 1‖ ≤ β) (hGbb : ‖(A - z • 1)⁻¹ b b + 1‖ ≤ β)
    (hGab : ‖(A - z • 1)⁻¹ a b‖ ≤ β) (hGba : ‖(A - z • 1)⁻¹ b a‖ ≤ β) :
    ‖(A - z • 1)⁻¹ a b - twoMinorQuad A z a b‖ ≤ 12 * β ^ 2 ∧
    ‖(A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b b - 1‖ ≤ 3 * β := by
  set G := (A - z • 1)⁻¹
  set D := G a a * G b b - G b a * G a b
  have hprod : ‖G a a * G b b - 1‖ ≤ 3 * β := by
    have hsp : G a a * G b b - 1 = (G a a + 1) * (G b b + 1) - (G a a + 1) - (G b b + 1) := by ring
    rw [hsp]
    calc ‖(G a a + 1) * (G b b + 1) - (G a a + 1) - (G b b + 1)‖
        ≤ ‖(G a a + 1) * (G b b + 1) - (G a a + 1)‖ + ‖G b b + 1‖ := norm_sub_le _ _
      _ ≤ ‖(G a a + 1) * (G b b + 1)‖ + ‖G a a + 1‖ + ‖G b b + 1‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖G a a + 1‖ * ‖G b b + 1‖ + ‖G a a + 1‖ + ‖G b b + 1‖ := by rw [norm_mul]
      _ ≤ β * β + β + β := by
          have := mul_le_mul hGaa hGbb (norm_nonneg _) hβ
          linarith
      _ ≤ 3 * β := by nlinarith
  have hD1 : ‖D - 1‖ ≤ 3 * β := by
    have hsp : D - 1 = (G a a * G b b - 1) - G b a * G a b := by dsimp only [D]; ring
    rw [hsp]
    calc ‖(G a a * G b b - 1) - G b a * G a b‖
        ≤ ‖G a a * G b b - 1‖ + ‖G b a * G a b‖ := norm_sub_le _ _
      _ = ‖G a a * G b b - 1‖ + ‖G b a‖ * ‖G a b‖ := by rw [norm_mul]
      _ ≤ (β * β + 2 * β) + β * β := by
          have h1 : ‖G a a * G b b - 1‖ ≤ β * β + 2 * β := by
            have hsp' : G a a * G b b - 1 =
                (G a a + 1) * (G b b + 1) - (G a a + 1) - (G b b + 1) := by ring
            rw [hsp']
            calc ‖(G a a + 1) * (G b b + 1) - (G a a + 1) - (G b b + 1)‖
                ≤ ‖(G a a + 1) * (G b b + 1) - (G a a + 1)‖ + ‖G b b + 1‖ := norm_sub_le _ _
              _ ≤ ‖(G a a + 1) * (G b b + 1)‖ + ‖G a a + 1‖ + ‖G b b + 1‖ :=
                  add_le_add (norm_sub_le _ _) le_rfl
              _ = ‖G a a + 1‖ * ‖G b b + 1‖ + ‖G a a + 1‖ + ‖G b b + 1‖ := by rw [norm_mul]
              _ ≤ β * β + 2 * β := by
                  have := mul_le_mul hGaa hGbb (norm_nonneg _) hβ; linarith
          have h2 := mul_le_mul hGba hGab (norm_nonneg _) hβ
          linarith
      _ ≤ 3 * β := by nlinarith
  have hD_ge : (1 / 4 : ℝ) ≤ ‖D‖ := by
    have hrev : ‖(1 : ℂ)‖ - ‖D - 1‖ ≤ ‖D‖ := by
      simpa [sub_neg_eq_add, norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (1 - D)
    simp only [norm_one] at hrev
    linarith
  have hfac := resolvent_offdiag_eq_mul_twoMinorQuad hA hz hab hAab
  have hu_le : ‖twoMinorQuad A z a b‖ ≤ 4 * β := by
    have hmul : (1 / 4 : ℝ) * ‖twoMinorQuad A z a b‖ ≤ β := by
      calc (1 / 4 : ℝ) * ‖twoMinorQuad A z a b‖
          ≤ ‖D‖ * ‖twoMinorQuad A z a b‖ :=
            mul_le_mul_of_nonneg_right hD_ge (norm_nonneg _)
        _ = ‖D * twoMinorQuad A z a b‖ := (norm_mul _ _).symm
        _ = ‖G a b‖ := by rw [← hfac]
        _ ≤ β := hGab
    linarith
  refine ⟨?_, hprod⟩
  have hdiff : G a b - twoMinorQuad A z a b = (D - 1) * twoMinorQuad A z a b := by
    have hfac' : G a b = D * twoMinorQuad A z a b := hfac
    conv_lhs => rw [hfac']
    ring
  rw [hdiff, norm_mul]
  calc ‖D - 1‖ * ‖twoMinorQuad A z a b‖
      ≤ (3 * β) * (4 * β) := mul_le_mul hD1 hu_le (norm_nonneg _) (by positivity)
    _ = 12 * β ^ 2 := by ring

/-- 3rd-order Lindeberg decoupling bound for both `symmElementary a b` and
`skewHermitianElementary a b` (`a ≠ b`, `A a b = 0`): the 3rd derivative at `0` agrees with the
minor-decoupled bilinear form `thirdOrderLeadingSymm`/`thirdOrderLeadingSkew` up to
`O(β ^ 2)`. -/
theorem abs_thirdDeriv_edgeCutoff_smoothedCount_sub_leading_le {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b)
    (hAab : A a b = 0) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β) (hβ4 : β ≤ 1 / 4)
    (hG_diag : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i + 1‖ ≤ β)
    (hG_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β) :
    |iteratedDeriv 3 (fun s : ℝ ↦ gueEdgeCut (smoothedCount (A + s • Matrix.symmElementary a b)
        E₁ E₂ η)) 0 - thirdOrderLeadingSymm A E₁ E₂ η a b| ≤
      500000 * edgeCutoffDerivMax * β ^ 2 ∧
    |iteratedDeriv 3 (fun s : ℝ ↦ gueEdgeCut (smoothedCount
        (A + s • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0 -
        thirdOrderLeadingSkew A E₁ E₂ η a b| ≤
      500000 * edgeCutoffDerivMax * β ^ 2 := by
  have hAba : A b a = 0 := by rw [← hA.apply b a, hAab, star_zero]
  have hG0_of (B : Matrix n n ℂ) (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
      (∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ 2) ∧
      (∀ i ∈ ({a, b} : Finset n),
        |(Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i i).im| ≤ β) ∧
      (∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β) := by
    have h0 : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
        (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    rw [h0]
    refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have hd := hG_diag E hE i hi
        have htri := norm_sub_le ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i + 1) (1 : ℂ)
        simp only [add_sub_cancel_right, norm_one] at htri
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · exact (hG_off E hE).1.trans (by linarith)
        · exact (hG_off E hE).2.trans (by linarith)
        · exact absurd rfl hij
    · simpa using (Complex.abs_im_le_norm _).trans (hG_diag E hE i hi)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact (hG_off E hE).1
      · exact (hG_off E hE).2
      · exact absurd rfl hij
  have hMpos : 0 ≤ edgeCutoffDerivMax := edgeCutoffDerivMax_pos.le
  have hsc_diff := abs_smoothedCount_sub_twoMinor_le hA hab E₁ E₂ hη hβ hβ4 hG_diag hG_off
  have hφ'_diff : |deriv gueEdgeCut (smoothedCount A E₁ E₂ η) -
      deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)| ≤
      6 * edgeCutoffDerivMax * β := by
    calc |deriv gueEdgeCut (smoothedCount A E₁ E₂ η) -
            deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)|
        ≤ edgeCutoffDerivMax * |smoothedCount A E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| :=
          abs_deriv_edgeCutoff_sub_le _ _
      _ ≤ edgeCutoffDerivMax * (6 * β) := mul_le_mul_of_nonneg_left hsc_diff hMpos
      _ = 6 * edgeCutoffDerivMax * β := by ring
  have htr_err (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
      let z : ℂ := (E : ℂ) + (η : ℂ) * I
      let G := (A - z • 1)⁻¹
      ‖((Matrix.symmElementary a b * G) ^ 3).trace -
          3 * (twoMinorQuad A z b a + twoMinorQuad A z a b)‖ ≤ 92 * β ^ 2 ∧
      ‖((Matrix.skewHermitianElementary a b * G) ^ 3).trace -
          3 * I * (twoMinorQuad A z b a - twoMinorQuad A z a b)‖ ≤ 92 * β ^ 2 := by
    intro z G
    have hz : z.im ≠ 0 := by simp [z, hη.ne']
    have hq_ab := norm_offdiag_sub_twoMinorQuad_le hA hz hab hAab hβ hβ4
      (hG_diag E hE a (by simp)) (hG_diag E hE b (by simp)) (hG_off E hE).1 (hG_off E hE).2
    have hq_ba := norm_offdiag_sub_twoMinorQuad_le hA hz hab.symm hAba hβ hβ4
      (hG_diag E hE b (by simp)) (hG_diag E hE a (by simp)) (hG_off E hE).2 (hG_off E hE).1
    have htrS := (trace_symmElementary_mul_orders hab G).2.2.1
    have htrK := (trace_skewHermitianElementary_mul_orders hab G).2.2.1
    have hcb_ba : ‖G b a ^ 3‖ ≤ β ^ 2 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hG_off E hE).2 3).trans (by nlinarith)
    have hcb_ab : ‖G a b ^ 3‖ ≤ β ^ 2 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hG_off E hE).1 3).trans (by nlinarith)
    have hsum_pm (σ : ℂ) (hσ : ‖σ‖ = 1) :
        ‖G b a ^ 3 + σ * G a b ^ 3 +
          3 * (G a a * G b b - 1) * (G b a + σ * G a b) +
          3 * ((G b a - twoMinorQuad A z b a) + σ * (G a b - twoMinorQuad A z a b))‖ ≤
        92 * β ^ 2 := by
      have ht1 : ‖G b a ^ 3 + σ * G a b ^ 3‖ ≤ 2 * β ^ 2 := by
        calc ‖G b a ^ 3 + σ * G a b ^ 3‖
            ≤ ‖G b a ^ 3‖ + ‖σ‖ * ‖G a b ^ 3‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ 2 * β ^ 2 := by rw [hσ, one_mul]; linarith
      have ht2 : ‖3 * (G a a * G b b - 1) * (G b a + σ * G a b)‖ ≤ 18 * β ^ 2 := by
        have hpm : ‖G b a + σ * G a b‖ ≤ 2 * β := by
          calc ‖G b a + σ * G a b‖
              ≤ ‖G b a‖ + ‖σ‖ * ‖G a b‖ := by rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 2 * β := by rw [hσ, one_mul]; linarith [(hG_off E hE).1, (hG_off E hE).2]
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        have h12 := mul_le_mul hq_ab.2 hpm (norm_nonneg _) (by positivity)
        nlinarith
      have ht3 : ‖3 * ((G b a - twoMinorQuad A z b a) +
          σ * (G a b - twoMinorQuad A z a b))‖ ≤ 72 * β ^ 2 := by
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        have h1 : ‖(G b a - twoMinorQuad A z b a) + σ * (G a b - twoMinorQuad A z a b)‖ ≤
            24 * β ^ 2 := by
          calc _ ≤ ‖G b a - twoMinorQuad A z b a‖ + ‖σ‖ * ‖G a b - twoMinorQuad A z a b‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 24 * β ^ 2 := by rw [hσ, one_mul]; linarith [hq_ba.1, hq_ab.1]
        linarith
      calc ‖G b a ^ 3 + σ * G a b ^ 3 +
              3 * (G a a * G b b - 1) * (G b a + σ * G a b) +
              3 * ((G b a - twoMinorQuad A z b a) + σ * (G a b - twoMinorQuad A z a b))‖
          ≤ ‖G b a ^ 3 + σ * G a b ^ 3 +
              3 * (G a a * G b b - 1) * (G b a + σ * G a b)‖ +
            ‖3 * ((G b a - twoMinorQuad A z b a) + σ * (G a b - twoMinorQuad A z a b))‖ :=
            norm_add_le _ _
        _ ≤ ‖G b a ^ 3 + σ * G a b ^ 3‖ +
            ‖3 * (G a a * G b b - 1) * (G b a + σ * G a b)‖ +
            ‖3 * ((G b a - twoMinorQuad A z b a) + σ * (G a b - twoMinorQuad A z a b))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 92 * β ^ 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [htrS]
      have hsp : G b a ^ 3 + G a b ^ 3 + 3 * G a a * G b b * (G b a + G a b) -
          3 * (twoMinorQuad A z b a + twoMinorQuad A z a b) =
          G b a ^ 3 + 1 * G a b ^ 3 + 3 * (G a a * G b b - 1) * (G b a + 1 * G a b) +
            3 * ((G b a - twoMinorQuad A z b a) + 1 * (G a b - twoMinorQuad A z a b)) := by ring
      rw [hsp]; exact hsum_pm 1 (by simp)
    · rw [htrK]
      have hsp : I * (-(G b a ^ 3 - G a b ^ 3) + 3 * G a a * G b b * (G b a - G a b)) -
          3 * I * (twoMinorQuad A z b a - twoMinorQuad A z a b) =
          I * (-(G b a ^ 3 + (-1) * G a b ^ 3) +
            3 * (G a a * G b b - 1) * (G b a + (-1) * G a b) +
            3 * ((G b a - twoMinorQuad A z b a) +
              (-1) * (G a b - twoMinorQuad A z a b))) := by ring
      rw [hsp, norm_mul, Complex.norm_I, one_mul]
      have hsp2 : -(G b a ^ 3 + (-1) * G a b ^ 3) +
            3 * (G a a * G b b - 1) * (G b a + (-1) * G a b) +
            3 * ((G b a - twoMinorQuad A z b a) +
              (-1) * (G a b - twoMinorQuad A z a b)) =
          -(G b a ^ 3 + (-1) * G a b ^ 3) +
            (3 * (G a a * G b b - 1) * (G b a + (-1) * G a b) +
            3 * ((G b a - twoMinorQuad A z b a) +
              (-1) * (G a b - twoMinorQuad A z a b))) := by ring
      have ht1 : ‖-(G b a ^ 3 + (-1) * G a b ^ 3)‖ ≤ 2 * β ^ 2 := by
        rw [norm_neg]
        calc ‖G b a ^ 3 + (-1) * G a b ^ 3‖
            ≤ ‖G b a ^ 3‖ + ‖(-1 : ℂ)‖ * ‖G a b ^ 3‖ := by rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ 2 * β ^ 2 := by rw [norm_neg, norm_one, one_mul]; linarith
      have ht2 : ‖3 * (G a a * G b b - 1) * (G b a + (-1) * G a b)‖ ≤ 18 * β ^ 2 := by
        have hpm : ‖G b a + (-1) * G a b‖ ≤ 2 * β := by
          calc ‖G b a + (-1) * G a b‖
              ≤ ‖G b a‖ + ‖(-1 : ℂ)‖ * ‖G a b‖ := by rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 2 * β := by simp; linarith [(hG_off E hE).1, (hG_off E hE).2]
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        have h12 := mul_le_mul hq_ab.2 hpm (norm_nonneg _) (by positivity)
        nlinarith
      have ht3 : ‖3 * ((G b a - twoMinorQuad A z b a) +
          (-1) * (G a b - twoMinorQuad A z a b))‖ ≤ 72 * β ^ 2 := by
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        have h1 : ‖(G b a - twoMinorQuad A z b a) + (-1) * (G a b - twoMinorQuad A z a b)‖ ≤
            24 * β ^ 2 := by
          calc _ ≤ ‖G b a - twoMinorQuad A z b a‖ +
                ‖(-1 : ℂ)‖ * ‖G a b - twoMinorQuad A z a b‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 24 * β ^ 2 := by simp; linarith [hq_ba.1, hq_ab.1]
        linarith
      rw [hsp2]
      calc _ ≤ ‖-(G b a ^ 3 + (-1) * G a b ^ 3)‖ +
            ‖3 * (G a a * G b b - 1) * (G b a + (-1) * G a b) +
              3 * ((G b a - twoMinorQuad A z b a) + (-1) * (G a b - twoMinorQuad A z a b))‖ :=
            norm_add_le _ _
        _ ≤ ‖-(G b a ^ 3 + (-1) * G a b ^ 3)‖ +
            (‖3 * (G a a * G b b - 1) * (G b a + (-1) * G a b)‖ +
            ‖3 * ((G b a - twoMinorQuad A z b a) + (-1) * (G a b - twoMinorQuad A z a b))‖) :=
            add_le_add le_rfl (norm_add_le _ _)
        _ ≤ 92 * β ^ 2 := by linarith
  have hcombine (B : Matrix n n ℂ) (hB : B.IsHermitian)
      (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
      (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
      (L₁ L₂ : ℂ)
      (hL₁ : ‖((B * (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace - 3 * L₁‖ ≤ 92 * β ^ 2)
      (hL₂ : ‖((B * (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace - 3 * L₂‖ ≤ 92 * β ^ 2) :
      |iteratedDeriv 3 (fun s : ℝ ↦ gueEdgeCut (smoothedCount (A + s • B) E₁ E₂ η)) 0 -
        (-(6 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
          (L₂.im - L₁.im))| ≤
        500000 * edgeCutoffDerivMax * β ^ 2 := by
    set g := fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η
    have hg0_eq : g 0 = smoothedCount A E₁ E₂ η := by simp [g]
    have hg_cd : ContDiff ℝ ∞ g := contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη.ne'
    have hfb := (faaDiBruno_four contDiff_gueEdgeCut hg_cd 0).2.2.1
    have hg_bd (k : ℕ) :
        |iteratedDeriv (k + 1) g 0| ≤ (k.factorial : ℝ) * (k + 1) * 16 ^ (k + 1) * β := by
      rw [iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' k 0, abs_mul]
      have hcoef : |(-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi| ≤ (k.factorial : ℝ) / 2 := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_two Real.two_le_pi
      have hbE (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
          |((B * Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im| ≤
            (k + 1 : ℝ) * 16 ^ (k + 1) * β :=
        abs_im_trace_pow_elementary_perturbed_le hA hB a b hBsupp hBnorm (by simp [hη.ne'])
          hβ (hG0_of B E hE).1 (hG0_of B E hE).2.1 (hG0_of B E hE).2.2
          (by norm_num : |(0 : ℝ)| ≤ 1 / 16) k
      have hdiff :
          |((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im -
          ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im| ≤
          2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β) := by
        linarith [abs_sub
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im
          ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im,
          hbE E₂ (by simp), hbE E₁ (by simp)]
      calc _ ≤ ((k.factorial : ℝ) / 2) * (2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β)) :=
            mul_le_mul hcoef hdiff (abs_nonneg _) (by positivity)
        _ = (k.factorial : ℝ) * (k + 1) * 16 ^ (k + 1) * β := by ring
    have hg1 : |deriv g 0| ≤ 16 * β := by
      have h := hg_bd 0; rw [iteratedDeriv_one] at h; norm_num at h; exact h
    have hg2 : |iteratedDeriv 2 g 0| ≤ 512 * β := by
      have h := hg_bd 1; norm_num [Nat.factorial] at h; exact h
    have hg3 : |iteratedDeriv 3 g 0| ≤ 24576 * β := by
      have h := hg_bd 2; norm_num [Nat.factorial] at h; exact h
    have ⟨hφ1, hφ2, hφ3, _⟩ := abs_iteratedDeriv_edgeCutoff_le (g 0)
    have hφ1m := (abs_iteratedDeriv_edgeCutoff_le (smoothedCount (twoMinor A a b) E₁ E₂ η)).1
    have hg3_diff : |iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im))| ≤ 184 * β ^ 2 := by
      rw [iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' 2 0]
      have h0E (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
          (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
      rw [h0E E₂, h0E E₁]
      set T₂ := ((B * (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace
      set T₁ := ((B * (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace
      have hsp : (-1 : ℝ) ^ (2 + 1) * ((2 : ℕ).factorial : ℝ) / Real.pi * (T₂.im - T₁.im) -
          -(6 / Real.pi) * (L₂.im - L₁.im) =
          -(2 / Real.pi) * ((T₂ - 3 * L₂).im - (T₁ - 3 * L₁).im) := by
        simp only [Nat.factorial, Complex.sub_im, show ∀ z : ℂ, (3 * z).im = 3 * z.im from
          fun z ↦ by simp]; norm_num; ring
      rw [hsp, abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
      have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
      have hi2 : |(T₂ - 3 * L₂).im| ≤ 92 * β ^ 2 := (Complex.abs_im_le_norm _).trans hL₂
      have hi1 : |(T₁ - 3 * L₁).im| ≤ 92 * β ^ 2 := (Complex.abs_im_le_norm _).trans hL₁
      calc (2 / Real.pi) * |(T₂ - 3 * L₂).im - (T₁ - 3 * L₁).im|
          ≤ 1 * (92 * β ^ 2 + 92 * β ^ 2) :=
            mul_le_mul h2pi ((abs_sub _ _).trans (add_le_add hi2 hi1)) (abs_nonneg _) zero_le_one
        _ = 184 * β ^ 2 := by ring
    have hsp_all : iteratedDeriv 3 (fun s ↦ gueEdgeCut (g s)) 0 -
        (-(6 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
          (L₂.im - L₁.im)) =
        iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3 +
          3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0 +
          (deriv gueEdgeCut (g 0) - deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) *
            iteratedDeriv 3 g 0 +
          deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
            (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im))) := by
      rw [hfb]; ring
    rw [hsp_all]
    have ht1 : |iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3| ≤
        4096 * edgeCutoffDerivMax * β ^ 2 := by
      rw [abs_mul, abs_pow]
      have hcb : |deriv g 0| ^ 3 ≤ 4096 * β ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) hg1 3).trans (by nlinarith)
      exact (mul_le_mul hφ3 hcb (pow_nonneg (abs_nonneg _) 3) hMpos).trans_eq (by ring)
    have ht2 : |3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0| ≤
        24576 * edgeCutoffDerivMax * β ^ 2 := by
      rw [show 3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0 =
        3 * (iteratedDeriv 2 gueEdgeCut (g 0) * (deriv g 0 * iteratedDeriv 2 g 0)) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h12 : |deriv g 0| * |iteratedDeriv 2 g 0| ≤ 8192 * β ^ 2 :=
        (mul_le_mul hg1 hg2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h := mul_le_mul hφ2 h12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMpos
      linarith
    have ht3 : |(deriv gueEdgeCut (g 0) -
        deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) * iteratedDeriv 3 g 0| ≤
        147456 * edgeCutoffDerivMax * β ^ 2 := by
      rw [abs_mul, hg0_eq]
      exact (mul_le_mul hφ'_diff hg3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht4 : |deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
        (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im)))| ≤
        184 * edgeCutoffDerivMax * β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hφ1m hg3_diff (abs_nonneg _) hMpos).trans_eq (by ring)
    calc _ ≤ |iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3 +
              3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0 +
              (deriv gueEdgeCut (g 0) -
                deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) * iteratedDeriv 3 g 0| +
            |deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
              (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im)))| := abs_add_le _ _
      _ ≤ |iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3 +
              3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0| +
            |(deriv gueEdgeCut (g 0) -
                deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) * iteratedDeriv 3 g 0| +
            |deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
              (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im)))| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3| +
            |3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0| +
            |(deriv gueEdgeCut (g 0) -
                deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) * iteratedDeriv 3 g 0| +
            |deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
              (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im)))| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ 500000 * edgeCutoffDerivMax * β ^ 2 := by linarith [mul_nonneg hMpos (sq_nonneg β)]
  refine ⟨?_, ?_⟩
  · exact hcombine (Matrix.symmElementary a b) (Matrix.isHermitian_symmElementary a b)
      (symmElementary_supp_and_norm a b).1 (symmElementary_supp_and_norm a b).2
      (twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a + twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)
      (twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a + twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)
      (htr_err E₁ (by simp)).1 (htr_err E₂ (by simp)).1
  · have h3I (z : ℂ) : 3 * (I * (twoMinorQuad A z b a - twoMinorQuad A z a b)) =
        3 * I * (twoMinorQuad A z b a - twoMinorQuad A z a b) := by ring
    exact hcombine (Matrix.skewHermitianElementary a b)
      (Matrix.isHermitian_skewHermitianElementary a b)
      (skewHermitianElementary_supp_and_norm hab).1 (skewHermitianElementary_supp_and_norm hab).2
      (I * (twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a -
        twoMinorQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b))
      (I * (twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a -
        twoMinorQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b))
      (by rw [h3I]; exact (htr_err E₁ (by simp)).2)
      (by rw [h3I]; exact (htr_err E₂ (by simp)).2)

end ProbabilityTheory
end
end
