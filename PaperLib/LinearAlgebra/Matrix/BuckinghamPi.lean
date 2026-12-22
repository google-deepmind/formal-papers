module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dimensional Scaling Matrices and the Buckingham Pi Theorem

Algebraic and real-analytic theory of physical dimensional matrices, positive unit-rescaling
group actions, annihilating $\Pi$-group exponent matrices, and the Buckingham $\Pi$ theorem for
unit-invariant relations and unit-covariant mappings over `ℝ` (Buckingham 1914; Birkhoff 1950;
Barenblatt 1996).

Given a finite type `d` of fundamental dimensions and a dimensional exponent matrix
`D : Matrix d q ℝ` whose entry `D i j` is the exponent of fundamental dimension `i` in variable
`j`, rescaling fundamental units by positive factors `lam : d → ℝ` multiplies variable `j` by
`Matrix.dimScaleFactor D lam j = ∏ i, lam i ^ D i j`. When a square basis block
`M : Matrix d d ℝ` of repeated variables is nonsingular (`IsUnit M`), the unique annihilating
exponent matrix `Matrix.piExponents M D = -(M⁻¹ * D)` constructs dimensionless $\Pi$-monomials
that are strictly invariant under all positive unit rescalings and normalize to the identity at
unit basis values, yielding exact characterization theorems (`Matrix.buckingham_pi_rel_iff` and
`Matrix.buckingham_pi_map_iff`) under standard Lean axioms.

## Main declarations

- `Matrix.dimScaleFactor`, `Matrix.dimScaleVec`, `Matrix.dimScaleDiag`: monomial unit-scaling
  factors, coordinatewise vector rescaling, and diagonal scaling matrices, together with group
  homomorphism and matrix composition laws (`Matrix.dimScaleFactor_dimScaleFactor`).
- `Matrix.piExponents`, `Matrix.piGroupScale`, `Matrix.piGroupDiag`, `Matrix.normalizingUnitScale`:
  dimensional-annihilating exponent matrices, rational-entry compatibility, dimensionless
  $\Pi$-monomial scaling factors, unit-rescaling invariance (`Matrix.piGroupScale_dimScaleVec`),
  and canonical basis-normalizing unit scales (`Matrix.dimScaleVec_normalizingUnitScale_self`).
- `Matrix.IsUnitInvariantRel`, `Matrix.buckingham_pi_rel_iff`: relational Buckingham $\Pi$ theorem
  with unique reduced dimensionless relation.
- `Matrix.IsUnitCovariantMap`, `Matrix.buckingham_pi_map_iff`,
  `Matrix.buckingham_pi_map_diag_iff`: functional Buckingham $\Pi$ theorem for multi-input,
  multi-output mappings in coordinate and diagonal-matrix form.
- `Matrix.buckingham_pi_fin_two_witness`, `Matrix.buckingham_pi_singular_counterexample`:
  non-degenerate fractional-exponent witness and sharpness of `IsUnit M`.

## References

* Alexandre Girard, *Dimensionless Policies based on the Buckingham $\pi$ Theorem: Is This a
  Good Way to Generalize Numerical Results?*, arXiv:2307.15852 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix

section PrivateHelpers

private lemma rpow_finset_sum_of_pos {ι : Type*} {x : ℝ} (hx : 0 < x) (s : Finset ι)
    (f : ι → ℝ) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.rpow_add hx, Finset.prod_insert ha, ih]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    rw [Finset.prod_insert ha, Real.mul_rpow ha0 hprod0, Finset.prod_insert ha, ih hs0]

end PrivateHelpers

/-! ### 1. Monomial Dimensional Scaling Factors and Diagonal Matrices -/

section DimScale

variable {d q e : Type*} [Fintype d]

/-- Monomial unit-scaling factor `∏ i, lam i ^ D i j` associated to column `j` of a dimensional
exponent matrix `D : Matrix d q ℝ` under fundamental-unit scale vector `lam : d → ℝ`. -/
noncomputable def dimScaleFactor (D : Matrix d q ℝ) (lam : d → ℝ) (j : q) : ℝ :=
  ∏ i : d, lam i ^ D i j

/-- Definitional formula for `Matrix.dimScaleFactor`. -/
theorem dimScaleFactor_def (D : Matrix d q ℝ) (lam : d → ℝ) :
    dimScaleFactor D lam = fun j ↦ ∏ i : d, lam i ^ D i j := by rfl

@[simp, grind =] lemma dimScaleFactor_apply (D : Matrix d q ℝ) (lam : d → ℝ) (j : q) :
    dimScaleFactor D lam j = ∏ i : d, lam i ^ D i j := by rfl

/-- Coordinatewise dimensional rescaling of a vector `v : q → ℝ` by `dimScaleFactor D lam`. -/
noncomputable def dimScaleVec (D : Matrix d q ℝ) (lam : d → ℝ) (v : q → ℝ) : q → ℝ :=
  fun j ↦ dimScaleFactor D lam j * v j

/-- Definitional formula for `Matrix.dimScaleVec`. -/
theorem dimScaleVec_def (D : Matrix d q ℝ) (lam : d → ℝ) (v : q → ℝ) :
    dimScaleVec D lam v = fun j ↦ dimScaleFactor D lam j * v j := by rfl

@[simp, grind =] lemma dimScaleVec_apply (D : Matrix d q ℝ) (lam : d → ℝ) (v : q → ℝ) (j : q) :
    dimScaleVec D lam v j = dimScaleFactor D lam j * v j := by rfl

/-- Diagonal `q × q` scaling matrix with diagonal entries `dimScaleFactor D lam`. -/
noncomputable def dimScaleDiag [DecidableEq q] (D : Matrix d q ℝ) (lam : d → ℝ) : Matrix q q ℝ :=
  diagonal (dimScaleFactor D lam)

/-- Definitional formula for `Matrix.dimScaleDiag`. -/
theorem dimScaleDiag_def [DecidableEq q] (D : Matrix d q ℝ) (lam : d → ℝ) :
    dimScaleDiag D lam = diagonal (dimScaleFactor D lam) := by rfl

@[simp, grind =] lemma dimScaleDiag_apply [DecidableEq q] (D : Matrix d q ℝ) (lam : d → ℝ)
    (i j : q) : dimScaleDiag D lam i j = diagonal (dimScaleFactor D lam) i j := by rfl

/-- Positivity of `dimScaleFactor D lam j` for positive unit scales `∀ i, 0 < lam i`. -/
theorem dimScaleFactor_pos (D : Matrix d q ℝ) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i) (j : q) :
    0 < dimScaleFactor D lam j :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hlam i) (D i j)

/-- At unit scales `lam = fun _ ↦ 1`, every scaling factor equals `1`. -/
theorem dimScaleFactor_one (D : Matrix d q ℝ) (j : q) :
    dimScaleFactor D (fun _ ↦ 1) j = 1 := by simp [dimScaleFactor_apply]

/-- At unit scales `lam = fun _ ↦ 1`, `dimScaleVec` acts as the identity. -/
@[simp] theorem dimScaleVec_one (D : Matrix d q ℝ) (v : q → ℝ) :
    dimScaleVec D (fun _ ↦ 1) v = v := by ext j; simp

/-- At zero dimensional matrix `D = 0`, every scaling factor equals `1`. -/
theorem dimScaleFactor_zero_matrix (lam : d → ℝ) (j : q) :
    dimScaleFactor (0 : Matrix d q ℝ) lam j = 1 := by simp [dimScaleFactor_apply]

/-- Multiplicativity of `dimScaleFactor` in positive unit-scale vectors. -/
theorem dimScaleFactor_mul (D : Matrix d q ℝ) {lam₁ lam₂ : d → ℝ}
    (h₁ : ∀ i, 0 < lam₁ i) (h₂ : ∀ i, 0 < lam₂ i) (j : q) :
    dimScaleFactor D (fun i ↦ lam₁ i * lam₂ i) j =
      dimScaleFactor D lam₁ j * dimScaleFactor D lam₂ j := by
  simp only [dimScaleFactor_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow (h₁ i).le (h₂ i).le

/-- Composition law for `dimScaleVec` under positive unit-scale multiplication. -/
theorem dimScaleVec_dimScaleVec (D : Matrix d q ℝ) {lam₁ lam₂ : d → ℝ}
    (h₁ : ∀ i, 0 < lam₁ i) (h₂ : ∀ i, 0 < lam₂ i) (v : q → ℝ) :
    dimScaleVec D lam₁ (dimScaleVec D lam₂ v) =
      dimScaleVec D (fun i ↦ lam₁ i * lam₂ i) v := by
  ext j
  rw [dimScaleVec_apply, dimScaleVec_apply, dimScaleVec_apply,
    dimScaleFactor_mul D h₁ h₂ j, mul_assoc]

/-- Inversion of `dimScaleFactor` under coordinatewise reciprocal unit scales. -/
theorem dimScaleFactor_inv (D : Matrix d q ℝ) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i) (j : q) :
    dimScaleFactor D (fun i ↦ (lam i)⁻¹) j = (dimScaleFactor D lam j)⁻¹ := by
  simp only [dimScaleFactor_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.inv_rpow (hlam i).le (D i j)

/-- Negating the dimensional matrix inverts `dimScaleFactor` for positive unit scales. -/
theorem dimScaleFactor_neg (D : Matrix d q ℝ) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i) (j : q) :
    dimScaleFactor (-D) lam j = (dimScaleFactor D lam j)⁻¹ := by
  simp only [dimScaleFactor_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_neg (hlam i).le (D i j)

/-- Adding dimensional matrices multiplies `dimScaleFactor` for positive unit scales. -/
theorem dimScaleFactor_add (D₁ D₂ : Matrix d q ℝ) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i) (j : q) :
    dimScaleFactor (D₁ + D₂) lam j = dimScaleFactor D₁ lam j * dimScaleFactor D₂ lam j := by
  simp only [dimScaleFactor_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add (hlam i) (D₁ i j) (D₂ i j)

/-- On the negated identity matrix `-1 : Matrix d d ℝ`, `dimScaleFactor` takes coordinatewise
inverses for positive scales. -/
theorem dimScaleFactor_neg_one [DecidableEq d] {b : d → ℝ} (hb : ∀ i, 0 < b i) (k : d) :
    dimScaleFactor (-(1 : Matrix d d ℝ)) b k = (b k)⁻¹ := by
  let _ := hb
  rw [dimScaleFactor_apply]
  have hprod : (∏ i : d, b i ^ (-(1 : Matrix d d ℝ)) i k) =
      b k ^ (-(1 : Matrix d d ℝ)) k k := by
    refine Finset.prod_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    simp [one_apply_ne hik]
  have hkk : (-(1 : Matrix d d ℝ)) k k = -1 := by simp
  rw [hprod, hkk, Real.rpow_neg_one]

/-- **Matrix-product composition law for monomial dimensional scaling**: applying `dimScaleFactor B`
to `dimScaleFactor A lam` equals `dimScaleFactor (A * B) lam` for positive `lam`. -/
theorem dimScaleFactor_dimScaleFactor [Fintype e] (A : Matrix d e ℝ) (B : Matrix e q ℝ)
    {lam : d → ℝ} (hlam : ∀ i, 0 < lam i) :
    dimScaleFactor B (dimScaleFactor A lam) = dimScaleFactor (A * B) lam := by
  ext j
  simp only [dimScaleFactor_apply]
  calc
    ∏ k : e, (∏ i : d, lam i ^ A i k) ^ B k j
        = ∏ k : e, ∏ i : d, (lam i ^ A i k) ^ B k j :=
          Finset.prod_congr rfl fun k _ ↦
            finset_prod_rpow_of_nonneg Finset.univ _
              (fun i _ ↦ (Real.rpow_pos_of_pos (hlam i) (A i k)).le) (B k j)
    _ = ∏ k : e, ∏ i : d, lam i ^ (A i k * B k j) :=
          Finset.prod_congr rfl fun k _ ↦
            Finset.prod_congr rfl fun i _ ↦ (Real.rpow_mul (hlam i).le (A i k) (B k j)).symm
    _ = ∏ i : d, ∏ k : e, lam i ^ (A i k * B k j) := Finset.prod_comm
    _ = ∏ i : d, lam i ^ (∑ k : e, A i k * B k j) :=
          Finset.prod_congr rfl fun i _ ↦ (rpow_finset_sum_of_pos (hlam i) Finset.univ _).symm

/-- Matrix-vector action of `dimScaleDiag` equals `dimScaleVec`. -/
theorem dimScaleDiag_mulVec [Fintype q] [DecidableEq q] (D : Matrix d q ℝ) (lam : d → ℝ)
    (v : q → ℝ) : dimScaleDiag D lam *ᵥ v = dimScaleVec D lam v := by
  ext j; simp [dimScaleDiag_def, mulVec_diagonal]

/-- Explicit inverse of `dimScaleDiag D lam` for positive `lam`. -/
theorem dimScaleDiag_inv [Fintype q] [DecidableEq q] (D : Matrix d q ℝ) {lam : d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    (dimScaleDiag D lam)⁻¹ = diagonal (fun j ↦ (dimScaleFactor D lam j)⁻¹) := by
  have hmul : dimScaleDiag D lam * diagonal (fun j ↦ (dimScaleFactor D lam j)⁻¹) = 1 := by
    rw [dimScaleDiag_def, diagonal_mul_diagonal]
    have h1 : (fun j ↦ dimScaleFactor D lam j * (dimScaleFactor D lam j)⁻¹) = fun _ ↦ 1 := by
      ext j; exact mul_inv_cancel₀ (dimScaleFactor_pos D hlam j).ne'
    rw [h1, diagonal_one]
  exact inv_eq_right_inv hmul

/-- `dimScaleDiag D lam` is invertible whenever `∀ i, 0 < lam i`. -/
theorem isUnit_dimScaleDiag [Fintype q] [DecidableEq q] (D : Matrix d q ℝ) {lam : d → ℝ}
    (hlam : ∀ i, 0 < lam i) : IsUnit (dimScaleDiag D lam) := by
  let invD := diagonal (fun j ↦ (dimScaleFactor D lam j)⁻¹)
  have hmul₁ : dimScaleDiag D lam * invD = 1 := by
    rw [dimScaleDiag_def, diagonal_mul_diagonal]
    have h1 : (fun j ↦ dimScaleFactor D lam j * (dimScaleFactor D lam j)⁻¹) = fun _ ↦ 1 := by
      ext j; exact mul_inv_cancel₀ (dimScaleFactor_pos D hlam j).ne'
    rw [h1, diagonal_one]
  have hmul₂ : invD * dimScaleDiag D lam = 1 := by
    rw [dimScaleDiag_def, diagonal_mul_diagonal]
    have h1 : (fun j ↦ (dimScaleFactor D lam j)⁻¹ * dimScaleFactor D lam j) = fun _ ↦ 1 := by
      ext j; exact inv_mul_cancel₀ (dimScaleFactor_pos D hlam j).ne'
    rw [h1, diagonal_one]
  exact ⟨⟨dimScaleDiag D lam, invD, hmul₁, hmul₂⟩, rfl⟩

end DimScale

/-! ### 2. Pi-Group Exponents, Unit-Rescaling Invariance, and Normalizing Unit Scales -/

section PiGroups

variable {d r s : Type*} [Fintype d] [DecidableEq d]

/-- The dimensional-annihilating exponent matrix `-(M⁻¹ * D)` solving `M * E + D = 0` for
repeated-variable dimensional matrix `M : Matrix d d ℝ` and target dimensional matrix
`D : Matrix d r ℝ`. -/
noncomputable def piExponents (M : Matrix d d ℝ) (D : Matrix d r ℝ) : Matrix d r ℝ :=
  -(M⁻¹ * D)

/-- Definitional formula for `Matrix.piExponents`. -/
theorem piExponents_def (M : Matrix d d ℝ) (D : Matrix d r ℝ) :
    piExponents M D = -(M⁻¹ * D) := by rfl

@[simp, grind =] lemma piExponents_apply (M : Matrix d d ℝ) (D : Matrix d r ℝ) (i : d) (j : r) :
    piExponents M D i j = -(M⁻¹ * D) i j := by rfl

/-- When `IsUnit M`, `piExponents M D` annihilates the target dimensions: `M * E + D = 0`. -/
theorem mul_piExponents_add {M : Matrix d d ℝ} (hM : IsUnit M) (D : Matrix d r ℝ) :
    M * piExponents M D + D = 0 := by
  rw [piExponents_def, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), Matrix.one_mul, neg_add_cancel]

/-- Uniqueness characterization of `piExponents M D` as the sole solution of `M * E + D = 0` when
`IsUnit M`. -/
theorem eq_piExponents_iff {M : Matrix d d ℝ} (hM : IsUnit M) (D E : Matrix d r ℝ) :
    E = piExponents M D ↔ M * E + D = 0 := by
  constructor
  · rintro rfl; exact mul_piExponents_add hM D
  · intro h
    have hME : M * E = -D := eq_neg_of_add_eq_zero_left h
    calc
      E = 1 * E := (Matrix.one_mul E).symm
      _ = (M⁻¹ * M) * E := by rw [nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)]
      _ = M⁻¹ * (M * E) := Matrix.mul_assoc M⁻¹ M E
      _ = -(M⁻¹ * D) := by rw [hME, Matrix.mul_neg]
      _ = piExponents M D := by rw [piExponents_def]

/-- Rationality preservation: when `M_q : Matrix d d ℚ` is nonsingular and `D_q : Matrix d r ℚ`,
`piExponents` of their real casts is the real cast of the rational matrix `-(M_q⁻¹ * D_q)`. -/
theorem piExponents_map_ratCast {M_q : Matrix d d ℚ} (hM : IsUnit M_q) (D_q : Matrix d r ℚ) :
    piExponents (M_q.map (algebraMap ℚ ℝ)) (D_q.map (algebraMap ℚ ℝ)) =
      (-(M_q⁻¹ * D_q)).map (algebraMap ℚ ℝ) := by
  have hunitR : IsUnit (M_q.map (algebraMap ℚ ℝ)) := by
    have hu := hM.map (RingHom.mapMatrix (algebraMap ℚ ℝ))
    rwa [RingHom.mapMatrix_apply] at hu
  rw [eq_comm, eq_piExponents_iff hunitR]
  have hq : M_q * (-(M_q⁻¹ * D_q)) + D_q = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv M_q ((isUnit_iff_isUnit_det M_q).mp hM), Matrix.one_mul, neg_add_cancel]
  ext i j
  have hij := congr_arg (algebraMap ℚ ℝ) (congr_fun (congr_fun hq i) j)
  rw [Matrix.add_apply, Matrix.zero_apply, map_add, map_zero, Matrix.mul_apply, map_sum] at hij
  simpa [Matrix.mul_apply] using hij

/-- Dimensionless $\Pi$-monomial scaling factor `∏ i, b i ^ piExponents M D i j` evaluated at basis
values `b : d → ℝ`. -/
noncomputable def piGroupScale (M : Matrix d d ℝ) (D : Matrix d r ℝ) (b : d → ℝ) : r → ℝ :=
  dimScaleFactor (piExponents M D) b

/-- Definitional formula for `Matrix.piGroupScale`. -/
theorem piGroupScale_def (M : Matrix d d ℝ) (D : Matrix d r ℝ) (b : d → ℝ) :
    piGroupScale M D b = dimScaleFactor (piExponents M D) b := by rfl

@[simp, grind =] lemma piGroupScale_apply (M : Matrix d d ℝ) (D : Matrix d r ℝ) (b : d → ℝ)
    (j : r) : piGroupScale M D b j = ∏ i : d, b i ^ piExponents M D i j := by rfl

/-- Diagonal `r × r` $\Pi$-group transformation matrix `diagonal (piGroupScale M D b)`. -/
noncomputable def piGroupDiag [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ) (b : d → ℝ) :
    Matrix r r ℝ := diagonal (piGroupScale M D b)

/-- Definitional formula for `Matrix.piGroupDiag`. -/
theorem piGroupDiag_def [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ) (b : d → ℝ) :
    piGroupDiag M D b = diagonal (piGroupScale M D b) := by rfl

@[simp, grind =] lemma piGroupDiag_apply [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    (b : d → ℝ) (i j : r) : piGroupDiag M D b i j = diagonal (piGroupScale M D b) i j := by rfl

/-- Positivity of `piGroupScale M D b j` for positive repeated variables `∀ i, 0 < b i`. -/
theorem piGroupScale_pos (M : Matrix d d ℝ) (D : Matrix d r ℝ) {b : d → ℝ}
    (hb : ∀ i, 0 < b i) (j : r) : 0 < piGroupScale M D b j :=
  dimScaleFactor_pos (piExponents M D) hb j

/-- At normalized basis values `b = fun _ ↦ 1`, every $\Pi$-group scaling factor equals `1`. -/
theorem piGroupScale_one (M : Matrix d d ℝ) (D : Matrix d r ℝ) (j : r) :
    piGroupScale M D (fun _ ↦ 1) j = 1 := by simp

/-- `piGroupDiag M D b` is invertible whenever `∀ i, 0 < b i`. -/
theorem isUnit_piGroupDiag [Fintype r] [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    {b : d → ℝ} (hb : ∀ i, 0 < b i) : IsUnit (piGroupDiag M D b) := by
  rw [piGroupDiag_def, piGroupScale_def, ← dimScaleDiag_def]
  exact isUnit_dimScaleDiag (piExponents M D) hb

/-- Explicit inverse of `piGroupDiag M D b` for positive basis variables `b`. -/
theorem piGroupDiag_inv [Fintype r] [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    {b : d → ℝ} (hb : ∀ i, 0 < b i) :
    (piGroupDiag M D b)⁻¹ = diagonal (fun j ↦ (piGroupScale M D b j)⁻¹) := by
  rw [piGroupDiag_def, piGroupScale_def, ← dimScaleDiag_def]
  exact dimScaleDiag_inv (piExponents M D) hb

/-- Left multiplication of `piGroupDiag` by its inverse cancels for positive basis `b`. -/
theorem inv_mul_piGroupDiag [Fintype r] [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    {b : d → ℝ} (hb : ∀ i, 0 < b i) :
    (piGroupDiag M D b)⁻¹ * piGroupDiag M D b = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_piGroupDiag M D hb))

/-- Right multiplication of `piGroupDiag` by its inverse cancels for positive basis `b`. -/
theorem piGroupDiag_mul_inv [Fintype r] [DecidableEq r] (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    {b : d → ℝ} (hb : ∀ i, 0 < b i) :
    piGroupDiag M D b * (piGroupDiag M D b)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_piGroupDiag M D hb))

/-- **Fundamental unit-rescaling invariance of $\Pi$ groups**: when `IsUnit M`, rescaling both the
basis variables `b` and target variables `v` by any positive unit-scale vector `lam` leaves every
$\Pi$ group `piGroupScale M D b j * v j` unchanged. -/
theorem piGroupScale_dimScaleVec {M : Matrix d d ℝ} (hM : IsUnit M) (D : Matrix d r ℝ)
    {lam b : d → ℝ} (hlam : ∀ i, 0 < lam i) (hb : ∀ i, 0 < b i) (v : r → ℝ) (j : r) :
    piGroupScale M D (dimScaleVec M lam b) j * dimScaleVec D lam v j =
      piGroupScale M D b j * v j := by
  have hMlam : ∀ k, 0 < dimScaleFactor M lam k := dimScaleFactor_pos M hlam
  have hME : M * piExponents M D = -D := eq_neg_of_add_eq_zero_left (mul_piExponents_add hM D)
  have hscale : piGroupScale M D (dimScaleVec M lam b) j =
      (dimScaleFactor D lam j)⁻¹ * piGroupScale M D b j := by
    rw [piGroupScale_def, dimScaleVec_def,
      dimScaleFactor_mul (piExponents M D) hMlam hb j]
    have hcomp := congr_fun (dimScaleFactor_dimScaleFactor M (piExponents M D) hlam) j
    rw [hcomp, hME, dimScaleFactor_neg D hlam j, ← piGroupScale_def]
  rw [hscale, dimScaleVec_apply]
  have hne : dimScaleFactor D lam j ≠ 0 := (dimScaleFactor_pos D hlam j).ne'
  calc
    (dimScaleFactor D lam j)⁻¹ * piGroupScale M D b j * (dimScaleFactor D lam j * v j)
        = (dimScaleFactor D lam j)⁻¹ * dimScaleFactor D lam j *
            (piGroupScale M D b j * v j) := by ring
    _ = piGroupScale M D b j * v j := by rw [inv_mul_cancel₀ hne, one_mul]

/-- The canonical unit-rescaling vector `dimScaleFactor (-(M⁻¹)) b` that normalizes positive
repeated variables `b : d → ℝ` to `(1, …, 1)`. -/
noncomputable def normalizingUnitScale (M : Matrix d d ℝ) (b : d → ℝ) : d → ℝ :=
  dimScaleFactor (-(M⁻¹)) b

/-- Definitional formula for `Matrix.normalizingUnitScale`. -/
theorem normalizingUnitScale_def (M : Matrix d d ℝ) (b : d → ℝ) :
    normalizingUnitScale M b = dimScaleFactor (-(M⁻¹)) b := by rfl

@[simp, grind =] lemma normalizingUnitScale_apply (M : Matrix d d ℝ) (b : d → ℝ) (i : d) :
    normalizingUnitScale M b i = ∏ s : d, b s ^ (-(M⁻¹)) s i := by rfl

/-- Positivity of `normalizingUnitScale M b` when `∀ i, 0 < b i`. -/
theorem normalizingUnitScale_pos (M : Matrix d d ℝ) {b : d → ℝ} (hb : ∀ i, 0 < b i) (i : d) :
    0 < normalizingUnitScale M b i :=
  dimScaleFactor_pos (-(M⁻¹)) hb i

/-- Rescaling positive repeated variables `b` by `normalizingUnitScale M b` yields `fun _ ↦ 1`
when `IsUnit M`. -/
theorem dimScaleVec_normalizingUnitScale_self {M : Matrix d d ℝ} (hM : IsUnit M) {b : d → ℝ}
    (hb : ∀ i, 0 < b i) :
    dimScaleVec M (normalizingUnitScale M b) b = fun _ ↦ 1 := by
  ext k
  rw [dimScaleVec_apply, normalizingUnitScale_def]
  have hcomp := congr_fun (dimScaleFactor_dimScaleFactor (-(M⁻¹)) M hb) k
  have hinv : -(M⁻¹) * M = -(1 : Matrix d d ℝ) := by
    rw [Matrix.neg_mul, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)]
  rw [hcomp, hinv, dimScaleFactor_neg_one hb k, inv_mul_cancel₀ (hb k).ne']

/-- Rescaling any target vector `v : r → ℝ` by `normalizingUnitScale M b` produces its $\Pi$-group
vector `fun j ↦ piGroupScale M D b j * v j`. -/
theorem dimScaleVec_normalizingUnitScale_target (M : Matrix d d ℝ) (D : Matrix d r ℝ) {b : d → ℝ}
    (hb : ∀ i, 0 < b i) (v : r → ℝ) :
    dimScaleVec D (normalizingUnitScale M b) v = fun j ↦ piGroupScale M D b j * v j := by
  ext j
  rw [dimScaleVec_apply, normalizingUnitScale_def]
  have hcomp := congr_fun (dimScaleFactor_dimScaleFactor (-(M⁻¹)) D hb) j
  rw [hcomp, Matrix.neg_mul, ← piExponents_def, ← piGroupScale_def]

end PiGroups

/-! ### 3. Relational and Functional Buckingham Pi Theorems -/

section BuckinghamDefs

variable {d r s : Type*} [Fintype d]

/-- A relation `R : (d → ℝ) → (r → ℝ) → Prop` on positive basis variables `b` and target variables
`v` is **unit-invariant** with respect to `(M, D)` if rescaling `(b, v)` by any positive unit
scale `lam : d → ℝ` preserves truth of `R`. -/
def IsUnitInvariantRel (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    (R : (d → ℝ) → (r → ℝ) → Prop) : Prop :=
  ∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ b : d → ℝ, (∀ i, 0 < b i) → ∀ v : r → ℝ,
    R (dimScaleVec M lam b) (dimScaleVec D lam v) ↔ R b v

/-- Definitional unfolding of `Matrix.IsUnitInvariantRel`. -/
theorem isUnitInvariantRel_def (M : Matrix d d ℝ) (D : Matrix d r ℝ)
    (R : (d → ℝ) → (r → ℝ) → Prop) :
    IsUnitInvariantRel M D R =
      (∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ b : d → ℝ, (∀ i, 0 < b i) → ∀ v : r → ℝ,
        R (dimScaleVec M lam b) (dimScaleVec D lam v) ↔ R b v) := by rfl

@[simp, grind =] lemma isUnitInvariantRel_iff {M : Matrix d d ℝ} {D : Matrix d r ℝ}
    {R : (d → ℝ) → (r → ℝ) → Prop} :
    IsUnitInvariantRel M D R ↔
      ∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ b : d → ℝ, (∀ i, 0 < b i) → ∀ v : r → ℝ,
        R (dimScaleVec M lam b) (dimScaleVec D lam v) ↔ R b v := by rfl

/-- A mapping `Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)` from target inputs `x : r → ℝ` and positive basis
variables `b : d → ℝ` to outputs `u : s → ℝ` is **unit-covariant** with respect to
`(M, D_in, D_out)` if rescaling inputs and basis variables by `lam` rescales the output by
`dimScaleVec D_out lam`. -/
def IsUnitCovariantMap (M : Matrix d d ℝ) (D_in : Matrix d r ℝ) (D_out : Matrix d s ℝ)
    (Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)) : Prop :=
  ∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
    Φ (dimScaleVec D_in lam x) (dimScaleVec M lam b) = dimScaleVec D_out lam (Φ x b)

/-- Definitional unfolding of `Matrix.IsUnitCovariantMap`. -/
theorem isUnitCovariantMap_def (M : Matrix d d ℝ) (D_in : Matrix d r ℝ) (D_out : Matrix d s ℝ)
    (Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)) :
    IsUnitCovariantMap M D_in D_out Φ =
      (∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
        Φ (dimScaleVec D_in lam x) (dimScaleVec M lam b) = dimScaleVec D_out lam (Φ x b)) := by rfl

@[simp, grind =] lemma isUnitCovariantMap_iff {M : Matrix d d ℝ} {D_in : Matrix d r ℝ}
    {D_out : Matrix d s ℝ} {Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)} :
    IsUnitCovariantMap M D_in D_out Φ ↔
      ∀ lam : d → ℝ, (∀ i, 0 < lam i) → ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
        Φ (dimScaleVec D_in lam x) (dimScaleVec M lam b) = dimScaleVec D_out lam (Φ x b) := by rfl

end BuckinghamDefs

section BuckinghamTheorems

variable {d r s : Type*} [Fintype d] [DecidableEq d]

/-- **Relational Buckingham $\Pi$ theorem**: when `IsUnit M`, a relation `R` on positive basis
variables `b : d → ℝ` and target variables `v : r → ℝ` is unit-invariant if and only if there
exists a reduced relation `R_pi : (r → ℝ) → Prop` depending solely on the $\Pi$ groups
`fun j ↦ piGroupScale M D b j * v j`. -/
theorem buckingham_pi_rel_iff {M : Matrix d d ℝ} (hM : IsUnit M) (D : Matrix d r ℝ)
    (R : (d → ℝ) → (r → ℝ) → Prop) :
    IsUnitInvariantRel M D R ↔
      ∃ R_pi : (r → ℝ) → Prop, ∀ b : d → ℝ, (∀ i, 0 < b i) → ∀ v : r → ℝ,
        R b v ↔ R_pi (fun j ↦ piGroupScale M D b j * v j) := by
  constructor
  · intro hinv
    refine ⟨fun w ↦ R (fun _ ↦ 1) w, fun b hb v ↦ ?_⟩
    have hnorm := hinv (normalizingUnitScale M b) (normalizingUnitScale_pos M hb) b hb v
    rwa [dimScaleVec_normalizingUnitScale_self hM hb,
      dimScaleVec_normalizingUnitScale_target M D hb v, iff_comm] at hnorm
  · rintro ⟨R_pi, hR⟩ lam hlam b hb v
    have hb' : ∀ i, 0 < dimScaleVec M lam b i := fun i ↦
      mul_pos (dimScaleFactor_pos M hlam i) (hb i)
    rw [hR _ hb', hR b hb]
    have heq : (fun j ↦ piGroupScale M D (dimScaleVec M lam b) j * dimScaleVec D lam v j) =
        fun j ↦ piGroupScale M D b j * v j :=
      funext (piGroupScale_dimScaleVec hM D hlam hb v)
    rw [heq]

/-- Uniqueness and existence of the reduced dimensionless relation in the Buckingham $\Pi$
theorem. -/
theorem existsUnique_buckingham_pi_rel {M : Matrix d d ℝ} (hM : IsUnit M) (D : Matrix d r ℝ)
    {R : (d → ℝ) → (r → ℝ) → Prop} (hR : IsUnitInvariantRel M D R) :
    ∃! R_pi : (r → ℝ) → Prop, ∀ b : d → ℝ, (∀ i, 0 < b i) → ∀ v : r → ℝ,
      R b v ↔ R_pi (fun j ↦ piGroupScale M D b j * v j) := by
  obtain ⟨R_pi, hspec⟩ := (buckingham_pi_rel_iff hM D R).mp hR
  refine ⟨R_pi, hspec, fun R' hR' ↦ funext fun w ↦ propext ?_⟩
  have h1 : ∀ i : d, (0 : ℝ) < (fun _ ↦ 1) i := fun _ ↦ zero_lt_one
  have hw : (fun j ↦ piGroupScale M D (fun _ ↦ 1) j * w j) = w := by ext j; simp
  have hA := hspec (fun _ ↦ 1) h1 w
  have hB := hR' (fun _ ↦ 1) h1 w
  rw [hw] at hA hB
  exact hB.symm.trans hA

/-- **Functional Buckingham $\Pi$ theorem**: when `IsUnit M`, a mapping
`Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)` is unit-covariant on positive basis variables if and only if
there exists a reduced dimensionless mapping `Φ_pi : (r → ℝ) → (s → ℝ)` eliminating the `d`
basis variables via input and output $\Pi$-group scaling. -/
theorem buckingham_pi_map_iff {M : Matrix d d ℝ} (hM : IsUnit M) (D_in : Matrix d r ℝ)
    (D_out : Matrix d s ℝ) (Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)) :
    IsUnitCovariantMap M D_in D_out Φ ↔
      ∃ Φ_pi : (r → ℝ) → (s → ℝ), ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
        Φ x b = fun j ↦
          (piGroupScale M D_out b j)⁻¹ * Φ_pi (fun i ↦ piGroupScale M D_in b i * x i) j := by
  constructor
  · intro hcov
    refine ⟨fun x_star ↦ Φ x_star (fun _ ↦ 1), fun x b hb ↦ ?_⟩
    have hnorm := hcov (normalizingUnitScale M b) (normalizingUnitScale_pos M hb) x b hb
    rw [dimScaleVec_normalizingUnitScale_self hM hb,
      dimScaleVec_normalizingUnitScale_target M D_in hb x,
      dimScaleVec_normalizingUnitScale_target M D_out hb (Φ x b)] at hnorm
    ext j
    have hj := congr_fun hnorm j
    have hpos : piGroupScale M D_out b j ≠ 0 := (piGroupScale_pos M D_out hb j).ne'
    calc
      Φ x b j = (piGroupScale M D_out b j)⁻¹ * (piGroupScale M D_out b j * Φ x b j) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
      _ = (piGroupScale M D_out b j)⁻¹ *
            Φ (fun i ↦ piGroupScale M D_in b i * x i) (fun _ ↦ 1) j := by rw [← hj]
  · rintro ⟨Φ_pi, hΦ⟩ lam hlam x b hb
    have hb' : ∀ i, 0 < dimScaleVec M lam b i := fun i ↦
      mul_pos (dimScaleFactor_pos M hlam i) (hb i)
    rw [hΦ _ _ hb', hΦ x b hb]
    have hin : (fun i ↦ piGroupScale M D_in (dimScaleVec M lam b) i * dimScaleVec D_in lam x i) =
        fun i ↦ piGroupScale M D_in b i * x i :=
      funext (piGroupScale_dimScaleVec hM D_in hlam hb x)
    ext j
    rw [hin, dimScaleVec_apply]
    have hout := piGroupScale_dimScaleVec hM D_out hlam hb (fun _ ↦ 1) j
    simp only [dimScaleVec_apply, mul_one] at hout
    have hpos1 : piGroupScale M D_out (dimScaleVec M lam b) j ≠ 0 :=
      (piGroupScale_pos M D_out hb' j).ne'
    have hposb : piGroupScale M D_out b j ≠ 0 := (piGroupScale_pos M D_out hb j).ne'
    have hinv : (piGroupScale M D_out (dimScaleVec M lam b) j)⁻¹ =
        dimScaleFactor D_out lam j * (piGroupScale M D_out b j)⁻¹ := by
      apply mul_left_cancel₀ hpos1
      rw [mul_inv_cancel₀ hpos1, ← mul_assoc, hout, mul_inv_cancel₀ hposb]
    rw [hinv, mul_assoc]

/-- Existence and uniqueness of the reduced dimensionless mapping `Φ_pi` in the functional
Buckingham $\Pi$ theorem. -/
theorem existsUnique_buckingham_pi_map {M : Matrix d d ℝ} (hM : IsUnit M) (D_in : Matrix d r ℝ)
    (D_out : Matrix d s ℝ) {Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)}
    (hΦ : IsUnitCovariantMap M D_in D_out Φ) :
    ∃! Φ_pi : (r → ℝ) → (s → ℝ), ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
      Φ x b = fun j ↦
        (piGroupScale M D_out b j)⁻¹ * Φ_pi (fun i ↦ piGroupScale M D_in b i * x i) j := by
  obtain ⟨Φ_pi, hspec⟩ := (buckingham_pi_map_iff hM D_in D_out Φ).mp hΦ
  refine ⟨Φ_pi, hspec, fun Ψ hΨ ↦ funext fun x_star ↦ ?_⟩
  have h1 : ∀ i : d, (0 : ℝ) < (fun _ ↦ 1) i := fun _ ↦ zero_lt_one
  have hA := hspec x_star (fun _ ↦ 1) h1
  have hB := hΨ x_star (fun _ ↦ 1) h1
  simp only [piGroupScale_one, inv_one, one_mul] at hA hB
  exact hB.symm.trans hA

/-- Diagonal transformation-matrix formulation of the functional Buckingham $\Pi$ theorem over
finite input and output index types. -/
theorem buckingham_pi_map_diag_iff [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {M : Matrix d d ℝ} (hM : IsUnit M) (D_in : Matrix d r ℝ) (D_out : Matrix d s ℝ)
    (Φ : (r → ℝ) → (d → ℝ) → (s → ℝ)) :
    IsUnitCovariantMap M D_in D_out Φ ↔
      ∃ Φ_pi : (r → ℝ) → (s → ℝ), ∀ (x : r → ℝ) (b : d → ℝ), (∀ i, 0 < b i) →
        Φ x b = (piGroupDiag M D_out b)⁻¹ *ᵥ Φ_pi (piGroupDiag M D_in b *ᵥ x) := by
  rw [buckingham_pi_map_iff hM D_in D_out Φ]
  refine exists_congr fun Φ_pi ↦ forall_congr' fun x ↦ forall_congr' fun b ↦
    imp_congr_right fun hb ↦ ?_
  have hin : piGroupDiag M D_in b *ᵥ x = fun i ↦ piGroupScale M D_in b i * x i := by
    ext i; simp [piGroupDiag_def, mulVec_diagonal]
  rw [hin, piGroupDiag_inv M D_out hb]
  constructor <;> intro h <;> ext j <;> simpa [mulVec_diagonal] using congr_fun h j

end BuckinghamTheorems

/-! ### 4. Non-Degenerate Fractional-Exponent Witness and Nonsingularity Sharpness -/

section Witnesses

/-- Concrete `Fin 2` witness with non-diagonal basis dimensions `[L, T]` for `(g, l)` (`M =
![![1, 1], ![-2, 0]]`, `det M = 2 ≠ 0`) and velocity input `[L T⁻¹]`, producing fractional
exponents `(-1/2, -1/2)` and scaling factor `(g * l) ^ (-1/2)`. -/
theorem buckingham_pi_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-2, 0]]
    let D_in : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    IsUnit M ∧ piExponents M D_in 0 0 = -(1 / 2 : ℝ) ∧ piExponents M D_in 1 0 = -(1 / 2 : ℝ) := by
  intro M D_in
  have hdet : M.det = 2 := by simp [M, det_fin_two]
  have hM : IsUnit M := (isUnit_iff_isUnit_det M).mpr (by rw [hdet]; norm_num)
  have hE : piExponents M D_in = Matrix.of ![![-(1 / 2 : ℝ)], ![-(1 / 2 : ℝ)]] := by
    rw [eq_comm, eq_piExponents_iff hM]
    ext i j
    fin_cases j
    fin_cases i
    · simp [M, D_in]; norm_num
    · simp [M, D_in]
  refine ⟨hM, ?_, ?_⟩ <;> rw [hE] <;> simp

/-- Sharpness of `IsUnit M`: for the singular basis dimensional matrix `M = 0 : Matrix (Fin 1)
(Fin 1) ℝ`, the unit-covariant identity projection `Φ x b = fun _ ↦ b 0` does not factor through
`piGroupScale` alone. -/
theorem buckingham_pi_singular_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ b ↦ b
    ¬ IsUnit M ∧ IsUnitCovariantMap M D D Φ ∧
      ¬ ∃ Φ_pi : (Fin 1 → ℝ) → (Fin 1 → ℝ), ∀ (x b : Fin 1 → ℝ), (∀ i, 0 < b i) →
        Φ x b =
          fun j ↦ (piGroupScale M D b j)⁻¹ * Φ_pi (fun i ↦ piGroupScale M D b i * x i) j := by
  intro M D Φ
  have hnotUnit : ¬ IsUnit M := by
    rw [isUnit_iff_isUnit_det]
    simp [M]
  have hcov : IsUnitCovariantMap M D D Φ := by
    intro lam _ x b _
    ext j
    simp [M, D, Φ, dimScaleVec_apply]
  refine ⟨hnotUnit, hcov, ?_⟩
  rintro ⟨Φ_pi, hΦ⟩
  have hE : piExponents M D = 0 := by simp [M, D, piExponents_def]
  have h1 := congr_fun (hΦ 0 (fun _ ↦ 1) (fun _ ↦ by norm_num)) 0
  have h2 := congr_fun (hΦ 0 (fun _ ↦ 2) (fun _ ↦ by norm_num)) 0
  simp only [Φ, piGroupScale_def, hE, dimScaleFactor_zero_matrix, inv_one, one_mul,
    Pi.zero_apply, mul_zero] at h1 h2
  linarith

end Witnesses

end Matrix
