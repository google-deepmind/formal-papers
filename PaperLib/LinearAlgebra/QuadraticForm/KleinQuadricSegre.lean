module

public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import TauCeti.Topology.Algebra.Projectivization

/-!
# Split Klein Quadric, Segre Isomorphism, Spinor Double Cover, and Projective Sign Cones

Over any `CommRing R`, the $2 \times 2$ determinant on $M_2(R) \simeq R^4$ defines the split
signature-$(2, 2)$ Klein quadratic form `kleinQuadric R x = x 0 * x 3 - x 1 * x 2`, whose polar
pairing is represented by `kleinSignatureMatrix R`. Over any field `K`, flattening outer products
identifies `ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)` with `Projectivization.projectiveQuadric` of
`kleinQuadric K`, upgrades to a homeomorphism over any `[IsTopologicalDivisionRing K]`, and factors
polar orthogonality into `p = p' ∨ q = q'`. Reindexing Kronecker products yields
`kleinSpinorHom R : SL(2, R) × SL(2, R) →* SL(4, R)` preserving `kleinQuadric R` with kernel
`{(1, 1), (-1, -1)}` over domains, descending to an injective homomorphism
`kleinProjectiveSpinorHom K : PSL(2, K) × PSL(2, K) →* PSL(4, K)`, while `kleinSwapMatrix R`
exchanges the two rulings and spinor factors. Over linearly ordered fields, `projectivePosCone` and
`projectiveNegCone` partition projective space alongside `Projectivization.projectiveQuadric`.

## Main declarations

* `QuadraticForm.kleinSignatureMatrix`, `QuadraticForm.kleinQuadric`
* `QuadraticForm.kleinSegreVec`, `QuadraticForm.polarBilin_kleinQuadric_kleinSegreVec`
* `QuadraticForm.kleinSegreEmbedding`, `QuadraticForm.kleinSegreEquiv`,
  `QuadraticForm.kleinSegreHomeomorph`
* `QuadraticForm.kleinSpinorMatrix`, `QuadraticForm.kleinSpinorHom`,
  `QuadraticForm.kleinProjectiveSpinorHom`, `QuadraticForm.kleinSwapMatrix`
* `QuadraticForm.projectivePosCone`, `QuadraticForm.projectiveNegCone`
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups Kronecker
open Polynomial

namespace QuadraticForm

/-! ### 1. Split $(2, 2)$ Klein signature matrix and quadratic form -/

section KleinForm

variable {R : Type*} [CommRing R]

variable (R) in
/-- Split signature-$(2, 2)$ symmetric involution matrix over `CommRing R`. -/
def kleinSignatureMatrix : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]

variable (R) in
/-- Definitional unfolding of `QuadraticForm.kleinSignatureMatrix`. -/
theorem kleinSignatureMatrix_def :
    kleinSignatureMatrix R =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]] := rfl

@[simp, grind =]
theorem kleinSignatureMatrix_mulVec (y : Fin 4 → R) :
    kleinSignatureMatrix R *ᵥ y = ![y 3, -y 2, -y 1, y 0] := by
  ext i
  fin_cases i <;> simp [kleinSignatureMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `kleinSignatureMatrix R` is symmetric. -/
@[simp]
theorem transpose_kleinSignatureMatrix : (kleinSignatureMatrix R)ᵀ = kleinSignatureMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `kleinSignatureMatrix R` is symmetric as a `Matrix.IsSymm` predicate. -/
theorem isSymm_kleinSignatureMatrix : (kleinSignatureMatrix R).IsSymm :=
  transpose_kleinSignatureMatrix

/-- `kleinSignatureMatrix R` is an involution: `J * J = 1`. -/
@[simp]
theorem kleinSignatureMatrix_mul_self : kleinSignatureMatrix R * kleinSignatureMatrix R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kleinSignatureMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

private def kleinBlockEquiv : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun := Sum.elim ![0, 3] ![1, 2]
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma reindex_kleinSignatureMatrix :
    Matrix.reindex kleinBlockEquiv.symm kleinBlockEquiv.symm (kleinSignatureMatrix R) =
      Matrix.fromBlocks (Matrix.of ![![(0 : R), 1], ![1, 0]]) 0 0
        (-Matrix.of ![![(0 : R), 1], ![1, 0]]) := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [kleinBlockEquiv, kleinSignatureMatrix_def]

/-- The determinant of `kleinSignatureMatrix R` equals `1`. -/
@[simp]
theorem det_kleinSignatureMatrix : (kleinSignatureMatrix R).det = 1 := by
  rw [← Matrix.det_reindex_self kleinBlockEquiv.symm (kleinSignatureMatrix R),
    reindex_kleinSignatureMatrix, Matrix.det_fromBlocks_zero₁₂]; simp [Matrix.det_fin_two]

/-- The characteristic polynomial of `kleinSignatureMatrix R` is `(X - 1) ^ 2 * (X + 1) ^ 2`. -/
theorem charpoly_kleinSignatureMatrix :
    (kleinSignatureMatrix R).charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![1, 0]]
  have hA : A.charpoly = X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]; simp [A]; ring
  have hNegA : (-A).charpoly = X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]; simp [A]; ring
  rw [← Matrix.charpoly_reindex kleinBlockEquiv.symm (kleinSignatureMatrix R),
    reindex_kleinSignatureMatrix, Matrix.charpoly_fromBlocks_zero₁₂, hA, hNegA]; ring

variable (R) in
/-- Split signature-$(2, 2)$ Klein quadratic form `Q(x) = x 0 * x 3 - x 1 * x 2` on `Fin 4 → R`. -/
def kleinQuadric : QuadraticForm R (Fin 4 → R) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 4)) (LinearMap.proj 3) -
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 2))

variable (R) in
/-- Definitional unfolding of `QuadraticForm.kleinQuadric`. -/
theorem kleinQuadric_def :
    kleinQuadric R = LinearMap.BilinMap.toQuadraticMap
      ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 4)) (LinearMap.proj 3) -
        (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 2)) := rfl

@[simp, grind =]
theorem kleinQuadric_apply (x : Fin 4 → R) : kleinQuadric R x = x 0 * x 3 - x 1 * x 2 := rfl

@[simp, grind =]
theorem polar_kleinQuadric (x y : Fin 4 → R) :
    QuadraticMap.polar (kleinQuadric R) x y = x 0 * y 3 - x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := by
  simp only [QuadraticMap.polar, kleinQuadric_apply, Pi.add_apply]; ring

/-- Explicit coordinate formula for `(kleinQuadric R).polarBilin x y`. -/
theorem polarBilin_kleinQuadric_apply (x y : Fin 4 → R) :
    (kleinQuadric R).polarBilin x y = x 0 * y 3 - x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, polar_kleinQuadric]

/-- Matrix representation `(kleinQuadric R).polarBilin x y = x ⬝ᵥ kleinSignatureMatrix R *ᵥ y`. -/
theorem polarBilin_kleinQuadric_eq_dotProduct (x y : Fin 4 → R) :
    (kleinQuadric R).polarBilin x y = dotProduct x (kleinSignatureMatrix R *ᵥ y) := by
  rw [polarBilin_kleinQuadric_apply, kleinSignatureMatrix_mulVec]
  simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_neg]; ring

/-- Diagonal identity `(kleinQuadric R).polarBilin x x = 2 * kleinQuadric R x`. -/
theorem polarBilin_kleinQuadric_self (x : Fin 4 → R) :
    (kleinQuadric R).polarBilin x x = 2 * kleinQuadric R x := by
  rw [polarBilin_kleinQuadric_apply, kleinQuadric_apply]; ring

@[simp]
theorem toMatrix_polarBilin_kleinQuadric :
    LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin 4)) (kleinQuadric R).polarBilin =
      kleinSignatureMatrix R := by
  ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    polarBilin_kleinQuadric_eq_dotProduct]
  fin_cases i <;> fin_cases j <;> simp [kleinSignatureMatrix_def, dotProduct, Pi.single_apply]

/-- Pointwise nondegeneracy of `(kleinQuadric R).polarBilin` over any commutative ring `R`. -/
theorem eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero {x : Fin 4 → R}
    (hx : ∀ y : Fin 4 → R, (kleinQuadric R).polarBilin x y = 0) : x = 0 := by
  ext i; fin_cases i
  · simpa [Pi.single_apply] using hx (Pi.single 3 1)
  · simpa [Pi.single_apply] using hx (Pi.single 2 1)
  · simpa [Pi.single_apply] using hx (Pi.single 1 1)
  · simpa [Pi.single_apply] using hx (Pi.single 0 1)

@[simp]
theorem ker_polarBilin_kleinQuadric : LinearMap.ker (kleinQuadric R).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun _ hx ↦ eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero fun y ↦
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

/-- `(kleinQuadric R).polarBilin` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_polarBilin_kleinQuadric : (kleinQuadric R).polarBilin.Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero hx, fun _ hy ↦
    eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero fun z ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply]; exact hy z⟩

/-- `kleinQuadric R` is nondegenerate over any `CommRing R`, including characteristic `2`. -/
theorem nondegenerate_kleinQuadric : (kleinQuadric R).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot ker_polarBilin_kleinQuadric

end KleinForm

/-! ### 2. Segre map onto the Klein quadric and polar pairing factorization -/

section KleinSegre

section CommRing

variable {R : Type*} [CommRing R]

/-- The flattened Segre vector `![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1] : Fin 4 → R`. -/
def kleinSegreVec (u v : Fin 2 → R) : Fin 4 → R := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]

/-- Definitional unfolding of `QuadraticForm.kleinSegreVec`. -/
theorem kleinSegreVec_def (u v : Fin 2 → R) :
    kleinSegreVec u v = ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1] := rfl

@[simp, grind =]
theorem kleinSegreVec_zero_apply (u v : Fin 2 → R) : kleinSegreVec u v 0 = u 0 * v 0 := rfl

@[simp, grind =]
theorem kleinSegreVec_one_apply (u v : Fin 2 → R) : kleinSegreVec u v 1 = u 0 * v 1 := rfl

@[simp, grind =]
theorem kleinSegreVec_two_apply (u v : Fin 2 → R) : kleinSegreVec u v 2 = u 1 * v 0 := rfl

@[simp, grind =]
theorem kleinSegreVec_three_apply (u v : Fin 2 → R) : kleinSegreVec u v 3 = u 1 * v 1 := rfl

@[simp, grind =]
theorem kleinSegreVec_finProdFinEquiv (u v : Fin 2 → R) (p : Fin 2 × Fin 2) :
    kleinSegreVec u v (finProdFinEquiv p) = u p.1 * v p.2 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- Flattening the outer product `Matrix.vecMulVec u v` produces `kleinSegreVec u v`. -/
theorem matrixFlattenLinearEquiv_vecMulVec_eq_kleinSegreVec (u v : Fin 2 → R) :
    Projectivization.matrixFlattenLinearEquiv R 2 2 (Matrix.vecMulVec u v) = kleinSegreVec u v := by
  ext k; obtain ⟨p, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  rw [Projectivization.matrixFlattenLinearEquiv_apply_finProdFinEquiv, Matrix.vecMulVec_apply,
    kleinSegreVec_finProdFinEquiv]

@[simp]
theorem kleinSegreVec_smul_left (c : R) (u v : Fin 2 → R) :
    kleinSegreVec (c • u) v = c • kleinSegreVec u v := by
  ext i; fin_cases i <;> simp [kleinSegreVec_def, mul_assoc]

@[simp]
theorem kleinSegreVec_smul_right (c : R) (u v : Fin 2 → R) :
    kleinSegreVec u (c • v) = c • kleinSegreVec u v := by
  ext i; fin_cases i <;> simp [kleinSegreVec_def, mul_left_comm]

/-- Every Segre vector `kleinSegreVec u v` is isotropic for `kleinQuadric R`. -/
@[grind =]
theorem kleinQuadric_kleinSegreVec (u v : Fin 2 → R) : kleinQuadric R (kleinSegreVec u v) = 0 := by
  rw [kleinQuadric_apply]
  simp only [kleinSegreVec_zero_apply, kleinSegreVec_one_apply, kleinSegreVec_two_apply,
    kleinSegreVec_three_apply]; ring

/-- **Polar determinant factorization** on flattened Segre vectors. -/
theorem polarBilin_kleinQuadric_kleinSegreVec (u v u' v' : Fin 2 → R) :
    (kleinQuadric R).polarBilin (kleinSegreVec u v) (kleinSegreVec u' v') =
      Projectivization.detFinTwo u u' * Projectivization.detFinTwo v v' := by
  rw [polarBilin_kleinQuadric_apply, Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
  simp only [kleinSegreVec_zero_apply, kleinSegreVec_one_apply, kleinSegreVec_two_apply,
    kleinSegreVec_three_apply]; ring

/-- Over an integral domain `R`, `kleinSegreVec u v` is nonzero whenever `u ≠ 0` and `v ≠ 0`. -/
theorem kleinSegreVec_ne_zero [IsDomain R] {u v : Fin 2 → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    kleinSegreVec u v ≠ 0 := by
  rw [← matrixFlattenLinearEquiv_vecMulVec_eq_kleinSegreVec]
  exact (map_ne_zero_iff _ (Projectivization.matrixFlattenLinearEquiv R 2 2).injective).mpr
    (Projectivization.vecMulVec_ne_zero hu hv)

@[simp]
theorem kleinSegreVec_ne_zero_iff [IsDomain R] {u v : Fin 2 → R} :
    kleinSegreVec u v ≠ 0 ↔ u ≠ 0 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu, hv⟩ ↦ kleinSegreVec_ne_zero hu hv⟩ <;>
    (rintro rfl; exact h (by ext i; fin_cases i <;> simp))

end CommRing

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- Projective Segre embedding `ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) → ℙ K (Fin 4 → K)`. -/
def kleinSegreEmbedding (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) : ℙ K (Fin 4 → K) :=
  Projectivization.lift
    (fun u ↦ Projectivization.lift
      (fun v ↦ Projectivization.mk K (kleinSegreVec u.val v.val)
          (kleinSegreVec_ne_zero u.property v.property))
      (fun ⟨_, _⟩ ⟨v, _⟩ t htv ↦ by
        subst htv; exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
          ⟨t, (kleinSegreVec_smul_right t u.val v).symm⟩) x.2)
    (fun ⟨_, _⟩ ⟨u, _⟩ s hsu ↦ by
      subst hsu; induction x.2 using Projectivization.ind with | h v hv =>
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        ⟨s, (kleinSegreVec_smul_left s u v).symm⟩) x.1

/-- Characterization of `QuadraticForm.kleinSegreEmbedding` via `Projectivization.matrixSegre`. -/
theorem kleinSegreEmbedding_def (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    kleinSegreEmbedding K x =
      Projectivization.mapEquiv (Projectivization.matrixFlattenLinearEquiv K 2 2)
        (Projectivization.matrixSegre K x) := by
  rcases x with ⟨p, q⟩
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  change Projectivization.mk K (kleinSegreVec u v) (kleinSegreVec_ne_zero hu hv) = _
  rw [Projectivization.matrixSegre_mk, Projectivization.mapEquiv_mk]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨1, by rw [one_smul]; exact matrixFlattenLinearEquiv_vecMulVec_eq_kleinSegreVec u v⟩

@[simp, grind =]
theorem kleinSegreEmbedding_mk {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    kleinSegreEmbedding K (Projectivization.mk K u hu, Projectivization.mk K v hv) =
      Projectivization.mk K (kleinSegreVec u v) (kleinSegreVec_ne_zero hu hv) := rfl

@[simp]
theorem kleinSegreEmbedding_mem_projectiveQuadric (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    kleinSegreEmbedding K x ∈ Projectivization.projectiveQuadric (kleinQuadric K) := by
  rcases x with ⟨p, q⟩
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [kleinSegreEmbedding_mk, Projectivization.mk_mem_projectiveQuadric_iff,
    kleinQuadric_kleinSegreVec]

/-- `kleinSegreEmbedding K` is injective over any field `K`. -/
theorem kleinSegreEmbedding_injective : Function.Injective (kleinSegreEmbedding K) := fun _ _ h ↦ by
  rw [kleinSegreEmbedding_def, kleinSegreEmbedding_def] at h
  exact Projectivization.matrixSegre_injective ((Projectivization.mapEquiv _).injective h)

@[simp]
theorem range_kleinSegreEmbedding :
    Set.range (kleinSegreEmbedding K) = Projectivization.projectiveQuadric (kleinQuadric K) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr kleinSegreEmbedding_mem_projectiveQuadric)
    fun z hz ↦ ?_
  induction z using Projectivization.ind with | h x hx =>
  have hQ : x 0 * x 3 = x 1 * x 2 := sub_eq_zero.mp <| by
    simpa [kleinQuadric_apply] using (Projectivization.mk_mem_projectiveQuadric_iff hx).mp hz
  let e := Projectivization.matrixFlattenLinearEquiv K 2 2
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![x 0, x 1], ![x 2, x 3]]
  have hA_eq : e.symm x = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_ne : A ≠ 0 := hA_eq ▸ (map_ne_zero_iff _ e.symm.injective).mpr hx
  obtain ⟨y, hy⟩ : Projectivization.mk K A hA_ne ∈ Set.range (Projectivization.matrixSegre K) := by
    rw [Projectivization.mk_mem_range_matrixSegre_iff hA_ne]; intro i₁ i₂ j₁ j₂
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue] <;>
      first | ring | linear_combination hQ | linear_combination -hQ
  refine ⟨y, ?_⟩; rw [kleinSegreEmbedding_def, hy, Projectivization.mapEquiv_mk]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨1, by rw [one_smul, ← hA_eq]; exact (e.apply_symm_apply x).symm⟩

variable (K) in
/-- **Segre equivalence onto the Klein quadric** over any field `K`. -/
noncomputable def kleinSegreEquiv :
    ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) ≃
      ↥(Projectivization.projectiveQuadric (kleinQuadric K)) :=
  Equiv.ofBijective
    (fun x ↦ ⟨kleinSegreEmbedding K x, kleinSegreEmbedding_mem_projectiveQuadric x⟩)
    ⟨fun _ _ h ↦ kleinSegreEmbedding_injective (congrArg Subtype.val h), fun z ↦ by
      have hz : z.val ∈ Set.range (kleinSegreEmbedding K) := by
        rw [range_kleinSegreEmbedding]; exact z.property
      obtain ⟨x, hx⟩ := hz; exact ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =]
theorem coe_kleinSegreEquiv_apply (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    ((kleinSegreEquiv K x : ↥(Projectivization.projectiveQuadric (kleinQuadric K))) :
      ℙ K (Fin 4 → K)) = kleinSegreEmbedding K x := rfl

@[simp]
theorem kleinSegreEmbedding_kleinSegreEquiv_symm
    (z : ↥(Projectivization.projectiveQuadric (kleinQuadric K))) :
    kleinSegreEmbedding K ((kleinSegreEquiv K).symm z) = z.val :=
  congrArg Subtype.val ((kleinSegreEquiv K).apply_symm_apply z)

/-- **Ruling-line characterization of polar orthogonality on the Klein quadric**. -/
@[simp, grind =]
theorem arePolarOrthogonal_kleinSegreEmbedding_iff (p q p' q' : ℙ K (Fin 2 → K)) :
    Projectivization.ArePolarOrthogonal (kleinQuadric K)
      (kleinSegreEmbedding K (p, q)) (kleinSegreEmbedding K (p', q')) ↔ p = p' ∨ q = q' := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  induction p' using Projectivization.ind with | h u' hu' =>
  induction q' using Projectivization.ind with | h v' hv' =>
  rw [kleinSegreEmbedding_mk, kleinSegreEmbedding_mk, Projectivization.arePolarOrthogonal_mk_iff,
    ← QuadraticMap.polarBilin_apply_apply, polarBilin_kleinQuadric_kleinSegreVec, mul_eq_zero,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero hu hu',
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero hv hv']

@[simp, grind =]
theorem kleinSegreEmbedding_mem_affineOpen_finProdFinEquiv_iff
    (p q : ℙ K (Fin 2 → K)) (i j : Fin 2) :
    kleinSegreEmbedding K (p, q) ∈ Projectivization.affineOpen (finProdFinEquiv (i, j)) ↔
      p ∈ Projectivization.affineOpen i ∧ q ∈ Projectivization.affineOpen j := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [kleinSegreEmbedding_mk, Projectivization.mk_mem_affineOpen_iff,
    Projectivization.mk_mem_affineOpen_iff, Projectivization.mk_mem_affineOpen_iff,
    kleinSegreVec_finProdFinEquiv, mul_ne_zero_iff]

end Field

section Topology

variable (K : Type*) [Field K] [TopologicalSpace K]

/-- Continuity of `kleinSegreEmbedding K` whenever multiplication on `K` is continuous. -/
theorem continuous_kleinSegreEmbedding [ContinuousMul K] : Continuous (kleinSegreEmbedding K) := by
  have hprod : Topology.IsQuotientMap
      (Prod.map (Projectivization.mk' K : {u : Fin 2 → K // u ≠ 0} → ℙ K (Fin 2 → K))
        (Projectivization.mk' K : {v : Fin 2 → K // v ≠ 0} → ℙ K (Fin 2 → K))) :=
    (Projectivization.isOpenQuotientMap_mk'.prodMap Projectivization.isOpenQuotientMap_mk')
      |>.isQuotientMap
  rw [hprod.continuous_iff]
  have hcomp : kleinSegreEmbedding K ∘ Prod.map (Projectivization.mk' K) (Projectivization.mk' K) =
      fun uv : {u : Fin 2 → K // u ≠ 0} × {v : Fin 2 → K // v ≠ 0} ↦
        Projectivization.mk K (kleinSegreVec uv.1.val uv.2.val)
          (kleinSegreVec_ne_zero uv.1.property uv.2.property) := by ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; rfl
  rw [hcomp]; refine Projectivization.continuous_mk (continuous_pi fun k ↦ ?_) _
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  simp only [kleinSegreVec_finProdFinEquiv]
  exact ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd))

/-- Continuity of `kleinSegreEquiv K` whenever multiplication on `K` is continuous. -/
theorem continuous_kleinSegreEquiv [ContinuousMul K] : Continuous (kleinSegreEquiv K) :=
  (continuous_kleinSegreEmbedding K).subtype_mk kleinSegreEmbedding_mem_projectiveQuadric

private lemma indiscrete_proj_of_not_isOpen_compl_zero [IsTopologicalDivisionRing K]
    (h0 : ¬ IsOpen ({(0 : K)}ᶜ : Set K)) (V : Set (ℙ K (Fin 2 → K))) (hVo : IsOpen V) :
    V = ∅ ∨ V = Set.univ := by
  have hindis_K (U : Set K) (hUo : IsOpen U) : U.Nonempty → U = Set.univ := fun ⟨a, ha⟩ ↦
    Set.eq_univ_of_forall fun b ↦ by
      by_contra hbU
      have hne : a - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hbU (h ▸ ha)
      refine h0 (isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_)
      let g : K ≃ₜ K := (Homeomorph.addRight (-b)).trans
        (Homeomorph.mulLeft₀ (x * (a - b)⁻¹) (mul_ne_zero hx (inv_ne_zero hne)))
      have hx_mem : x ∈ g '' U := ⟨a, ha, by
        change x * (a - b)⁻¹ * (a + -b) = x; rw [← sub_eq_add_neg, inv_mul_cancel_right₀ hne]⟩
      refine Filter.mem_of_superset ((g.isOpenMap U hUo).mem_nhds hx_mem) ?_
      rintro _ ⟨y, hyU, rfl⟩ hy0
      exact hbU (add_neg_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left
        (mul_ne_zero hx (inv_ne_zero hne))) ▸ hyU)
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact Or.inl rfl
  · right; rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage] at hVo
    obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨v₀, rfl⟩ := Projectivization.isOpenQuotientMap_mk'.surjective p₀
    have hv₀W : v₀.val ∈ W := by
      have hv₀V : v₀ ∈ Projectivization.mk' K ⁻¹' V := hp₀; rwa [← hW_eq] at hv₀V
    obtain ⟨I, S, hIS, hSW⟩ := isOpen_pi_iff.mp hWo v₀.val hv₀W
    have hW_univ : W = Set.univ := Set.eq_univ_of_forall fun _ ↦ hSW fun i hi ↦ by
      rw [hindis_K (S i) (hIS i hi).1 ⟨v₀.val i, (hIS i hi).2⟩]; exact Set.mem_univ _
    refine Set.eq_univ_of_forall fun p ↦ ?_
    obtain ⟨v, rfl⟩ := Projectivization.isOpenQuotientMap_mk'.surjective p
    change v ∈ Projectivization.mk' K ⁻¹' V; rw [← hW_eq, hW_univ]; exact Set.mem_univ _

/-- Continuity of `(kleinSegreEquiv K).symm` over any topological division ring `K`. -/
theorem continuous_kleinSegreEquiv_symm [IsTopologicalDivisionRing K] :
    Continuous (kleinSegreEquiv K).symm := by
  by_cases h0 : IsOpen ({(0 : K)}ᶜ : Set K)
  · rw [continuous_iff_continuousAt]; intro z
    obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen z.val
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
    let k₀ : Fin 4 := finProdFinEquiv (i, j)
    have hopen_k₀ : IsOpen (Projectivization.affineOpen (K := K) k₀) := by
      rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
      have hpre : Projectivization.mk' K ⁻¹' Projectivization.affineOpen k₀ =
          (fun v : {v : Fin 4 → K // v ≠ 0} ↦ v.val k₀) ⁻¹' {0}ᶜ := by
        ext v; simp [Projectivization.mk'_eq_mk]
      rw [hpre]; exact h0.preimage ((continuous_apply k₀).comp continuous_subtypeVal)
    let φ : ℙ K (Fin 4 → K) → ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) := fun w ↦
      let c := (Fin.insertNth (α := fun _ ↦ K) k₀ 1 : (Fin 3 → K) → Fin 4 → K)
        (Projectivization.affineChart k₀ w)
      ((Projectivization.affineChart i).symm (fun a ↦ c (finProdFinEquiv (i.succAbove a, j))),
        (Projectivization.affineChart j).symm (fun b ↦ c (finProdFinEquiv (i, j.succAbove b))))
    have hc : ContinuousAt
        (fun y : ↥(Projectivization.projectiveQuadric (kleinQuadric K)) ↦
          (Fin.insertNth (α := fun _ ↦ K) k₀ 1 : (Fin 3 → K) → Fin 4 → K)
            (Projectivization.affineChart k₀ y.val)) z :=
      ((continuous_const (y := (1 : K))).finInsertNth (A := fun _ ↦ K) k₀
        continuous_id).continuousAt.comp (((Projectivization.continuousOn_affineChart k₀
          |>.continuousAt (hopen_k₀.mem_nhds hk))).comp continuous_subtypeVal.continuousAt)
    have hφ : ContinuousAt (φ ∘ Subtype.val) z :=
      ((Projectivization.continuous_affineChart_symm i).continuousAt.comp
        (continuousAt_pi.mpr fun a ↦
          (continuous_apply (finProdFinEquiv (i.succAbove a, j))).continuousAt.comp hc)).prodMk
      ((Projectivization.continuous_affineChart_symm j).continuousAt.comp
        (continuousAt_pi.mpr fun b ↦
          (continuous_apply (finProdFinEquiv (i, j.succAbove b))).continuousAt.comp hc))
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [(hopen_k₀.preimage continuous_subtypeVal).mem_nhds hk] with y hy
    obtain ⟨⟨p, q⟩, rfl⟩ := (kleinSegreEquiv K).surjective y
    rw [(kleinSegreEquiv K).symm_apply_apply]; change (p, q) = φ (kleinSegreEmbedding K (p, q))
    obtain ⟨hp_aff, hq_aff⟩ :=
      (kleinSegreEmbedding_mem_affineOpen_finProdFinEquiv_iff p q i j).mp hy
    have hp_eq : (Projectivization.affineChart i).symm (Projectivization.affineChart i p) = p :=
      (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])
    have hq_eq : (Projectivization.affineChart j).symm (Projectivization.affineChart j q) = q :=
      (Projectivization.affineChart j).left_inv (by rwa [Projectivization.affineChart_source])
    let ui : Fin 2 → K := Fin.insertNth (α := fun _ ↦ K) i 1 (Projectivization.affineChart i p)
    let vj : Fin 2 → K := Fin.insertNth (α := fun _ ↦ K) j 1 (Projectivization.affineChart j q)
    have hui_ne : ui ≠ 0 := Fin.insertNth_one_ne_zero i _
    have hvj_ne : vj ≠ 0 := Fin.insertNth_one_ne_zero j _
    have hp_mk : Projectivization.mk K ui hui_ne = p :=
      ((Projectivization.affineChart_symm_apply i _).symm).trans hp_eq
    have hq_mk : Projectivization.mk K vj hvj_ne = q :=
      ((Projectivization.affineChart_symm_apply j _).symm).trans hq_eq
    have hui : ui i = 1 := Fin.insertNth_apply_same i 1 _
    have hvj : vj j = 1 := Fin.insertNth_apply_same j 1 _
    have hseg_eq : kleinSegreEmbedding K (p, q) =
        Projectivization.mk K (kleinSegreVec ui vj) (kleinSegreVec_ne_zero hui_ne hvj_ne) := by
      conv_lhs => rw [← hp_mk, ← hq_mk]
      exact kleinSegreEmbedding_mk hui_ne hvj_ne
    have hk₀_one : kleinSegreVec ui vj k₀ = 1 := by
      change kleinSegreVec ui vj (finProdFinEquiv (i, j)) = 1
      rw [kleinSegreVec_finProdFinEquiv, hui, hvj, mul_one]
    have hc_eq : Fin.insertNth (α := fun _ ↦ K) k₀ 1
        (Projectivization.affineChart k₀ (kleinSegreEmbedding K (p, q))) = kleinSegreVec ui vj := by
      rw [hseg_eq, Projectivization.affineChart_mk]; ext m
      rcases Fin.eq_self_or_eq_succAbove k₀ m with rfl | ⟨m', rfl⟩ <;> simp [hk₀_one]
    dsimp only [φ]; rw [hc_eq]
    have h1_arg : (fun a : Fin 1 ↦ kleinSegreVec ui vj (finProdFinEquiv (i.succAbove a, j))) =
        Projectivization.affineChart i p := by
      ext a; rw [kleinSegreVec_finProdFinEquiv, hvj, mul_one]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ K) i 1 (Projectivization.affineChart i p) a
    have h2_arg : (fun b : Fin 1 ↦ kleinSegreVec ui vj (finProdFinEquiv (i, j.succAbove b))) =
        Projectivization.affineChart j q := by
      ext b; rw [kleinSegreVec_finProdFinEquiv, hui, one_mul]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ K) j 1 (Projectivization.affineChart j q) b
    rw [h1_arg, h2_arg, hp_eq, hq_eq]
  · have hcont (f : ↥(Projectivization.projectiveQuadric (kleinQuadric K)) → ℙ K (Fin 2 → K)) :
        Continuous f := continuous_def.mpr fun V hVo ↦ by
      rcases indiscrete_proj_of_not_isOpen_compl_zero K h0 V hVo with rfl | rfl
      · exact isOpen_empty
      · exact isOpen_univ
    exact (hcont _).prodMk (hcont _)

/-- **Segre homeomorphism onto the Klein quadric** over any topological division ring `K`. -/
noncomputable def kleinSegreHomeomorph [IsTopologicalDivisionRing K] :
    ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) ≃ₜ
      ↥(Projectivization.projectiveQuadric (kleinQuadric K)) where
  toEquiv := kleinSegreEquiv K
  continuous_toFun := continuous_kleinSegreEquiv K
  continuous_invFun := continuous_kleinSegreEquiv_symm K

@[simp]
theorem kleinSegreHomeomorph_toEquiv [IsTopologicalDivisionRing K] :
    (kleinSegreHomeomorph K).toEquiv = kleinSegreEquiv K := rfl

@[simp, grind =]
theorem kleinSegreHomeomorph_apply [IsTopologicalDivisionRing K]
    (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) : kleinSegreHomeomorph K x = kleinSegreEquiv K x := rfl

@[simp, grind =]
theorem kleinSegreHomeomorph_symm_apply [IsTopologicalDivisionRing K]
    (z : ↥(Projectivization.projectiveQuadric (kleinQuadric K))) :
    (kleinSegreHomeomorph K).symm z = (kleinSegreEquiv K).symm z := rfl

end Topology

end KleinSegre

/-! ### 3. Kronecker spinor homomorphism and ruling-swap involution -/

section KleinSpinor

/-- `Fin 4` has even cardinality `4 = 2 + 2`, enabling `-1 : SL(4, R)`. -/
instance fact_even_card_fin_four : Fact (Even (Fintype.card (Fin 4))) := ⟨⟨2, rfl⟩⟩

section CommRing

variable {R : Type*} [CommRing R]

/-- The $4 \times 4$ Kronecker spinor matrix reindexed along `finProdFinEquiv` (`2 × 2 ≃ 4`). -/
def kleinSpinorMatrix (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2)) (A₁ ⊗ₖ A₂)

/-- Definitional unfolding of `QuadraticForm.kleinSpinorMatrix`. -/
theorem kleinSpinorMatrix_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix A₁ A₂ =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
        (A₁ ⊗ₖ A₂) := rfl

@[simp, grind =]
theorem kleinSpinorMatrix_finProdFinEquiv
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (p q : Fin 2 × Fin 2) :
    kleinSpinorMatrix A₁ A₂ (finProdFinEquiv p) (finProdFinEquiv q) = A₁ p.1 q.1 * A₂ p.2 q.2 := by
  simp [kleinSpinorMatrix_def]

@[simp]
theorem kleinSpinorMatrix_one_one : kleinSpinorMatrix (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  rw [kleinSpinorMatrix_def, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- Multiplicativity of `kleinSpinorMatrix`. -/
@[simp]
theorem kleinSpinorMatrix_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix (A₁ * B₁) (A₂ * B₂) =
      kleinSpinorMatrix A₁ A₂ * kleinSpinorMatrix B₁ B₂ := by
  rw [kleinSpinorMatrix_def, Matrix.mul_kronecker_mul, kleinSpinorMatrix_def, kleinSpinorMatrix_def]
  exact (Matrix.submatrix_mul (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂)
    (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm
    (finProdFinEquiv (m := 2) (n := 2)).symm
    (finProdFinEquiv (m := 2) (n := 2)).symm.bijective).symm

@[simp]
theorem kleinSpinorMatrix_smul_left (c : R) (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix (c • A₁) A₂ = c • kleinSpinorMatrix A₁ A₂ := by
  ext k l; obtain ⟨p, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  obtain ⟨q, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective l
  rw [Matrix.smul_apply, kleinSpinorMatrix_finProdFinEquiv, kleinSpinorMatrix_finProdFinEquiv,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

@[simp]
theorem kleinSpinorMatrix_smul_right (c : R) (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix A₁ (c • A₂) = c • kleinSpinorMatrix A₁ A₂ := by
  ext k l; obtain ⟨p, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  obtain ⟨q, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective l
  rw [Matrix.smul_apply, kleinSpinorMatrix_finProdFinEquiv, kleinSpinorMatrix_finProdFinEquiv,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

@[simp]
theorem kleinSpinorMatrix_neg_left (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix (-A₁) A₂ = -kleinSpinorMatrix A₁ A₂ := by
  simpa using kleinSpinorMatrix_smul_left (-1 : R) A₁ A₂

@[simp]
theorem kleinSpinorMatrix_neg_right (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSpinorMatrix A₁ (-A₂) = -kleinSpinorMatrix A₁ A₂ := by
  simpa using kleinSpinorMatrix_smul_right (-1 : R) A₁ A₂

/-- The determinant of `kleinSpinorMatrix A₁ A₂` equals `A₁.det ^ 2 * A₂.det ^ 2`. -/
@[simp]
theorem det_kleinSpinorMatrix (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    (kleinSpinorMatrix A₁ A₂).det = A₁.det ^ 2 * A₂.det ^ 2 := by
  rw [kleinSpinorMatrix_def, Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin]

/-- Equivariance on Segre vectors:
`kleinSpinorMatrix A₁ A₂ *ᵥ kleinSegreVec u v = kleinSegreVec (A₁ *ᵥ u) (A₂ *ᵥ v)`. -/
@[simp, grind =]
theorem kleinSpinorMatrix_mulVec_kleinSegreVec
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    kleinSpinorMatrix A₁ A₂ *ᵥ kleinSegreVec u v = kleinSegreVec (A₁ *ᵥ u) (A₂ *ᵥ v) := by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  rw [kleinSegreVec_finProdFinEquiv, Matrix.mulVec, dotProduct,
    ← (finProdFinEquiv (m := 2) (n := 2)).sum_comp]
  simp only [kleinSpinorMatrix_finProdFinEquiv, kleinSegreVec_finProdFinEquiv,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

/-- Similitude identity `Q(S(A₁, A₂) x) = (A₁.det * A₂.det) * Q(x)`. -/
theorem kleinQuadric_kleinSpinorMatrix_mulVec (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (x : Fin 4 → R) :
    kleinQuadric R (kleinSpinorMatrix A₁ A₂ *ᵥ x) = (A₁.det * A₂.det) * kleinQuadric R x := by
  let e := finProdFinEquiv (m := 2) (n := 2)
  change kleinQuadric R (fun k ↦ dotProduct (kleinSpinorMatrix A₁ A₂ k) x) = _
  rw [kleinQuadric_apply, kleinQuadric_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  change dotProduct (kleinSpinorMatrix A₁ A₂ (e (0, 0))) x *
        dotProduct (kleinSpinorMatrix A₁ A₂ (e (1, 1))) x -
      dotProduct (kleinSpinorMatrix A₁ A₂ (e (0, 1))) x *
        dotProduct (kleinSpinorMatrix A₁ A₂ (e (1, 0))) x = _
  simp only [e, dotProduct, ← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, kleinSpinorMatrix_finProdFinEquiv]
  change ((A₁ 0 0 * A₂ 0 0 * x 0 + A₁ 0 0 * A₂ 0 1 * x 1) +
        (A₁ 0 1 * A₂ 0 0 * x 2 + A₁ 0 1 * A₂ 0 1 * x 3)) *
      ((A₁ 1 0 * A₂ 1 0 * x 0 + A₁ 1 0 * A₂ 1 1 * x 1) +
        (A₁ 1 1 * A₂ 1 0 * x 2 + A₁ 1 1 * A₂ 1 1 * x 3)) -
    ((A₁ 0 0 * A₂ 1 0 * x 0 + A₁ 0 0 * A₂ 1 1 * x 1) +
        (A₁ 0 1 * A₂ 1 0 * x 2 + A₁ 0 1 * A₂ 1 1 * x 3)) *
      ((A₁ 1 0 * A₂ 0 0 * x 0 + A₁ 1 0 * A₂ 0 1 * x 1) +
        (A₁ 1 1 * A₂ 0 0 * x 2 + A₁ 1 1 * A₂ 0 1 * x 3)) = _; ring

/-- Matrix similitude identity `S(A₁, A₂)ᵀ * J * S(A₁, A₂) = (A₁.det * A₂.det) • J`. -/
theorem transpose_kleinSpinorMatrix_mul_kleinSignatureMatrix_mul
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    (kleinSpinorMatrix A₁ A₂)ᵀ * kleinSignatureMatrix R * kleinSpinorMatrix A₁ A₂ =
      (A₁.det * A₂.det) • kleinSignatureMatrix R := by
  have hpol (x y : Fin 4 → R) :
      (kleinQuadric R).polarBilin (kleinSpinorMatrix A₁ A₂ *ᵥ x) (kleinSpinorMatrix A₁ A₂ *ᵥ y) =
        (A₁.det * A₂.det) * (kleinQuadric R).polarBilin x y := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← Matrix.mulVec_add,
      kleinQuadric_kleinSpinorMatrix_mulVec]; ring
  ext i j; have hij := hpol (Pi.single i 1) (Pi.single j 1)
  rw [polarBilin_kleinQuadric_eq_dotProduct, polarBilin_kleinQuadric_eq_dotProduct,
    dotProduct_comm (kleinSpinorMatrix A₁ A₂ *ᵥ Pi.single i 1),
    ← Matrix.dotProduct_transpose_mulVec (kleinSpinorMatrix A₁ A₂), Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at hij
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, smul_eq_mul] using hij

variable (R) in
/-- **Kronecker spinor group homomorphism** `SL(2, R) × SL(2, R) →* SL(4, R)`. -/
def kleinSpinorHom : SL(2, R) × SL(2, R) →* SL(4, R) where
  toFun g := ⟨kleinSpinorMatrix g.1.val g.2.val, by
    rw [det_kleinSpinorMatrix, g.1.property, g.2.property, one_pow, one_mul]⟩
  map_one' := Subtype.ext kleinSpinorMatrix_one_one
  map_mul' g h := Subtype.ext (kleinSpinorMatrix_mul g.1.val h.1.val g.2.val h.2.val)

/-- Definitional unfolding of `QuadraticForm.kleinSpinorHom` on underlying matrices. -/
theorem kleinSpinorHom_def (g : SL(2, R) × SL(2, R)) :
    (kleinSpinorHom R g : Matrix (Fin 4) (Fin 4) R) = kleinSpinorMatrix g.1.val g.2.val := rfl

@[simp, grind =]
theorem coe_kleinSpinorHom (A₁ A₂ : SL(2, R)) :
    (kleinSpinorHom R (A₁, A₂) : Matrix (Fin 4) (Fin 4) R) = kleinSpinorMatrix A₁.val A₂.val := rfl

@[simp]
theorem kleinSpinorHom_smul_kleinSegreVec (A₁ A₂ : SL(2, R)) (u v : Fin 2 → R) :
    kleinSpinorHom R (A₁, A₂) • kleinSegreVec u v = kleinSegreVec (A₁ • u) (A₂ • v) :=
  kleinSpinorMatrix_mulVec_kleinSegreVec A₁.val A₂.val u v

/-- **Orthogonality of `kleinSpinorHom`**: `Mᵀ * J * M = J`. -/
@[simp]
theorem transpose_kleinSpinorHom_mul_kleinSignatureMatrix_mul (g : SL(2, R) × SL(2, R)) :
    (kleinSpinorHom R g : Matrix (Fin 4) (Fin 4) R)ᵀ * kleinSignatureMatrix R *
      (kleinSpinorHom R g : Matrix (Fin 4) (Fin 4) R) = kleinSignatureMatrix R := by
  rcases g with ⟨A₁, A₂⟩
  rw [coe_kleinSpinorHom, transpose_kleinSpinorMatrix_mul_kleinSignatureMatrix_mul,
    A₁.property, A₂.property, mul_one, one_smul]

/-- `kleinSpinorHom R g` preserves `kleinQuadric R` over any commutative ring `R`. -/
@[grind =]
theorem kleinQuadric_kleinSpinorHom_smul (g : SL(2, R) × SL(2, R)) (x : Fin 4 → R) :
    kleinQuadric R (kleinSpinorHom R g • x) = kleinQuadric R x := by
  rcases g with ⟨A₁, A₂⟩
  change kleinQuadric R (kleinSpinorMatrix A₁.val A₂.val *ᵥ x) = kleinQuadric R x
  rw [kleinQuadric_kleinSpinorMatrix_mulVec, A₁.property, A₂.property, mul_one, one_mul]

@[grind =]
theorem polarBilin_kleinQuadric_kleinSpinorHom_smul (g : SL(2, R) × SL(2, R)) (x y : Fin 4 → R) :
    (kleinQuadric R).polarBilin (kleinSpinorHom R g • x) (kleinSpinorHom R g • y) =
      (kleinQuadric R).polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← smul_add,
    kleinQuadric_kleinSpinorHom_smul]

@[simp]
theorem kleinSpinorHom_neg_one_one : kleinSpinorHom R (-1, 1) = -1 := Subtype.ext <| by
  rw [coe_kleinSpinorHom, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    kleinSpinorMatrix_neg_left, kleinSpinorMatrix_one_one]

@[simp]
theorem kleinSpinorHom_one_neg_one : kleinSpinorHom R (1, -1) = -1 := Subtype.ext <| by
  rw [coe_kleinSpinorHom, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    kleinSpinorMatrix_neg_right, kleinSpinorMatrix_one_one]

@[simp]
theorem kleinSpinorHom_neg_one_neg_one : kleinSpinorHom R (-1, -1) = 1 := by
  have hmul : ((-1 : SL(2, R)), (-1 : SL(2, R))) = (-1, 1) * (1, -1) := by ext <;> simp
  rw [hmul, map_mul, kleinSpinorHom_neg_one_one, kleinSpinorHom_one_neg_one, neg_mul_neg, mul_one]

/-- **Exact kernel of the spinor double cover** over an integral domain `R`. -/
theorem kleinSpinorHom_eq_one_iff [IsDomain R] {A₁ A₂ : SL(2, R)} :
    kleinSpinorHom R (A₁, A₂) = 1 ↔ (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = -1 ∧ A₂ = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmat : kleinSpinorMatrix A₁.val A₂.val = 1 := congrArg Subtype.val h
    have hentry (i₁ j₁ i₂ j₂ : Fin 2) :
        A₁.val i₁ j₁ * A₂.val i₂ j₂ = (if i₁ = j₁ ∧ i₂ = j₂ then (1 : R) else 0) := by
      have hp := congrFun (congrFun hmat (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
      rw [kleinSpinorMatrix_finProdFinEquiv, Matrix.one_apply] at hp
      simpa [(finProdFinEquiv (m := 2) (n := 2)).injective.eq_iff, Prod.mk.injEq] using hp
    have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin 2, A₁.val i₀ j₀ ≠ 0 := by
      by_contra! h0; have hdet := A₁.property; rw [Matrix.det_fin_two] at hdet; simp [h0] at hdet
    have hA₂_off (i₂ j₂ : Fin 2) (hne : i₂ ≠ j₂) : A₂.val i₂ j₂ = 0 :=
      (mul_eq_zero.mp (by simpa [hne] using hentry i₀ j₀ i₂ j₂)).resolve_left hij₀
    have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 2, A₂.val k₀ k₀ ≠ 0 := by
      by_contra! hd; have hdet := A₂.property
      rw [Matrix.det_fin_two, hd 0, hd 1, hA₂_off 0 1 Fin.zero_ne_one] at hdet; simp at hdet
    have hA₁_off (i₁ j₁ : Fin 2) (hne : i₁ ≠ j₁) : A₁.val i₁ j₁ = 0 :=
      (mul_eq_zero.mp (by simpa [hne] using hentry i₁ j₁ k₀ k₀)).resolve_right hk₀
    have h00 : A₁.val 0 0 * A₂.val 0 0 = 1 := by simpa using hentry 0 0 0 0
    have hA₁_eq : A₁.val 1 1 = A₁.val 0 0 := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h00)
      ((by simpa using hentry 1 1 0 0 : A₁.val 1 1 * A₂.val 0 0 = 1).trans h00.symm)
    have hA₂_11 : A₂.val 1 1 = A₂.val 0 0 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h00)
      ((by simpa using hentry 0 0 1 1 : A₁.val 0 0 * A₂.val 1 1 = 1).trans h00.symm)
    have hsq : A₁.val 0 0 * A₁.val 0 0 = 1 := by
      have hdet := A₁.property
      rwa [Matrix.det_fin_two, hA₁_eq, hA₁_off 0 1 Fin.zero_ne_one, zero_mul, sub_zero] at hdet
    rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
    · left; have hc1 : A₂.val 0 0 = 1 := by simpa [h1] using h00
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [h1, hc1, hA₁_eq, hA₂_11, hA₁_off 0 1 Fin.zero_ne_one,
          hA₁_off 1 0 Fin.zero_ne_one.symm, hA₂_off 0 1 Fin.zero_ne_one,
          hA₂_off 1 0 Fin.zero_ne_one.symm]
    · right; have hcm1 : A₂.val 0 0 = -1 := neg_eq_iff_eq_neg.mp (by simpa [hm1] using h00)
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hm1, hcm1, hA₁_eq, hA₂_11, hA₁_off 0 1 Fin.zero_ne_one,
          hA₁_off 1 0 Fin.zero_ne_one.symm, hA₂_off 0 1 Fin.zero_ne_one,
          hA₂_off 1 0 Fin.zero_ne_one.symm]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact map_one (kleinSpinorHom R)
    · exact kleinSpinorHom_neg_one_neg_one

@[simp]
theorem kleinSpinorHom_mem_center_iff [IsDomain R] {A₁ A₂ : SL(2, R)} :
    kleinSpinorHom R (A₁, A₂) ∈ Subgroup.center SL(4, R) ↔
      (A₁ = 1 ∨ A₁ = -1) ∧ (A₂ = 1 ∨ A₂ = -1) := by
  refine ⟨fun hcent ↦ ?_, ?_⟩
  · obtain ⟨r, -, hr_mat⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hcent
    have hmat : kleinSpinorMatrix A₁.val A₂.val = Matrix.scalar (Fin 4) r := hr_mat.symm
    have horth := transpose_kleinSpinorMatrix_mul_kleinSignatureMatrix_mul A₁.val A₂.val
    rw [A₁.property, A₂.property, mul_one, one_smul, hmat] at horth
    have hr_sq : r * r = 1 := by
      simpa [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_four, kleinSignatureMatrix_def]
        using congrFun (congrFun horth 0) 3
    rcases mul_self_eq_one_iff.mp hr_sq with rfl | rfl
    · rcases kleinSpinorHom_eq_one_iff.mp (Subtype.ext (by simpa using hmat)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr rfl, Or.inr rfl⟩
    · have hm1 : kleinSpinorHom R (-A₁, A₂) = 1 := Subtype.ext <| by
        rw [coe_kleinSpinorHom, Matrix.SpecialLinearGroup.coe_neg, kleinSpinorMatrix_neg_left, hmat,
          Matrix.SpecialLinearGroup.coe_one]
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, Matrix.one_apply]
      rcases kleinSpinorHom_eq_one_iff.mp hm1 with ⟨hnA₁, rfl⟩ | ⟨hnA₁, rfl⟩
      · exact ⟨Or.inr (neg_eq_iff_eq_neg.mp hnA₁), Or.inl rfl⟩
      · exact ⟨Or.inl (neg_inj.mp hnA₁), Or.inr rfl⟩
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact (map_one (kleinSpinorHom R)).symm ▸ Subgroup.one_mem _
    · rw [kleinSpinorHom_one_neg_one]
      exact Subgroup.mem_center_iff.mpr fun g ↦ by rw [neg_one_mul, mul_neg_one]
    · rw [kleinSpinorHom_neg_one_one]
      exact Subgroup.mem_center_iff.mpr fun g ↦ by rw [neg_one_mul, mul_neg_one]
    · rw [kleinSpinorHom_neg_one_neg_one]; exact Subgroup.one_mem _

variable (R) in
/-- The coordinate swap matrix `kleinSwapMatrix R` swapping coordinates `1` and `2`. -/
def kleinSwapMatrix : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

variable (R) in
/-- Definitional unfolding of `QuadraticForm.kleinSwapMatrix`. -/
theorem kleinSwapMatrix_def :
    kleinSwapMatrix R = Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]] :=
  rfl

@[simp, grind =]
theorem kleinSwapMatrix_finProdFinEquiv (p q : Fin 2 × Fin 2) :
    kleinSwapMatrix R (finProdFinEquiv p) (finProdFinEquiv q) = if p.swap = q then 1 else 0 := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> rfl

@[simp]
theorem transpose_kleinSwapMatrix : (kleinSwapMatrix R)ᵀ = kleinSwapMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem kleinSwapMatrix_mul_self : kleinSwapMatrix R * kleinSwapMatrix R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kleinSwapMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

@[simp, grind =]
theorem kleinSwapMatrix_mulVec (x : Fin 4 → R) :
    kleinSwapMatrix R *ᵥ x = ![x 0, x 2, x 1, x 3] := by
  ext i; fin_cases i <;> simp [kleinSwapMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `kleinSwapMatrix R` swaps the two factors of `kleinSegreVec`. -/
@[grind =]
theorem kleinSwapMatrix_mulVec_kleinSegreVec (u v : Fin 2 → R) :
    kleinSwapMatrix R *ᵥ kleinSegreVec u v = kleinSegreVec v u := by
  ext i; fin_cases i <;> simp [kleinSegreVec_def, mul_comm]

/-- `kleinSwapMatrix R` has determinant `-1`. -/
@[simp]
theorem det_kleinSwapMatrix : (kleinSwapMatrix R).det = -1 := by
  have hperm : kleinSwapMatrix R =
      (1 : Matrix (Fin 4) (Fin 4) R).submatrix (Equiv.swap 1 2) id := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kleinSwapMatrix_def, Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne]
  rw [hperm, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; simp

/-- `kleinSwapMatrix R` preserves `kleinSignatureMatrix R`: `Sᵀ * J * S = J`. -/
theorem transpose_kleinSwapMatrix_mul_kleinSignatureMatrix_mul :
    (kleinSwapMatrix R)ᵀ * kleinSignatureMatrix R * kleinSwapMatrix R =
      kleinSignatureMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kleinSwapMatrix_def, kleinSignatureMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

@[grind =]
theorem kleinQuadric_kleinSwapMatrix_mulVec (x : Fin 4 → R) :
    kleinQuadric R (kleinSwapMatrix R *ᵥ x) = kleinQuadric R x := by
  rw [kleinSwapMatrix_mulVec, kleinQuadric_apply, kleinQuadric_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Conjugating `kleinSpinorMatrix A₁ A₂` by `kleinSwapMatrix R` swaps `A₁` and `A₂`. -/
@[simp]
theorem kleinSwapMatrix_mul_kleinSpinorMatrix_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) :
    kleinSwapMatrix R * kleinSpinorMatrix A₁ A₂ * kleinSwapMatrix R = kleinSpinorMatrix A₂ A₁ := by
  ext k l
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective l
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp only [Matrix.mul_apply, ← (finProdFinEquiv (m := 2) (n := 2)).sum_comp,
      kleinSwapMatrix_finProdFinEquiv, kleinSpinorMatrix_finProdFinEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap_prod_mk, Prod.mk.injEq,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp [mul_comm]

end CommRing

section FieldSpinor

variable {K : Type*} [Field K]

variable (K) in
/-- Left factor homomorphism `PSL(2, K) →* PSL(4, K)` induced by `A₁ ↦ kleinSpinorHom K (A₁, 1)`. -/
def kleinPSLLeftHom : PSL(2, K) →* PSL(4, K) :=
  QuotientGroup.lift (Subgroup.center SL(2, K))
    ((QuotientGroup.mk' (Subgroup.center SL(4, K))).comp
      ((kleinSpinorHom K).comp (MonoidHom.inl SL(2, K) SL(2, K))))
    fun _ hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, kleinSpinorHom_mem_center_iff]
      exact ⟨Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg, Or.inl rfl⟩

variable (K) in
/-- Right factor homomorphism `PSL(2, K) →* PSL(4, K)` induced by
`A₂ ↦ kleinSpinorHom K (1, A₂)`. -/
def kleinPSLRightHom : PSL(2, K) →* PSL(4, K) :=
  QuotientGroup.lift (Subgroup.center SL(2, K))
    ((QuotientGroup.mk' (Subgroup.center SL(4, K))).comp
      ((kleinSpinorHom K).comp (MonoidHom.inr SL(2, K) SL(2, K))))
    fun _ hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, kleinSpinorHom_mem_center_iff]
      exact ⟨Or.inl rfl, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg⟩

@[simp]
theorem kleinPSLLeftHom_mk (A₁ : SL(2, K)) :
    kleinPSLLeftHom K (A₁ : PSL(2, K)) = (kleinSpinorHom K (A₁, 1) : PSL(4, K)) := rfl

@[simp]
theorem kleinPSLRightHom_mk (A₂ : SL(2, K)) :
    kleinPSLRightHom K (A₂ : PSL(2, K)) = (kleinSpinorHom K (1, A₂) : PSL(4, K)) := rfl

variable (K) in
/-- **Projective spinor embedding** `PSL(2, K) × PSL(2, K) →* PSL(4, K)` descended from
`kleinSpinorHom K`. -/
def kleinProjectiveSpinorHom : PSL(2, K) × PSL(2, K) →* PSL(4, K) where
  toFun γ := kleinPSLLeftHom K γ.1 * kleinPSLRightHom K γ.2
  map_one' := by simp
  map_mul' γ δ := by
    have hcomm (γ₂ : PSL(2, K)) (δ₁ : PSL(2, K)) :
        kleinPSLRightHom K γ₂ * kleinPSLLeftHom K δ₁ =
          kleinPSLLeftHom K δ₁ * kleinPSLRightHom K γ₂ := by
      induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
      induction δ₁ using QuotientGroup.induction_on with | H B₁ =>
      rw [kleinPSLRightHom_mk, kleinPSLLeftHom_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← map_mul, ← map_mul]; simp
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    rw [← mul_assoc (kleinPSLRightHom K γ.2), hcomm, mul_assoc]

/-- Definitional unfolding of `QuadraticForm.kleinProjectiveSpinorHom` on product pairs. -/
theorem kleinProjectiveSpinorHom_def (γ : PSL(2, K) × PSL(2, K)) :
    kleinProjectiveSpinorHom K γ = kleinPSLLeftHom K γ.1 * kleinPSLRightHom K γ.2 := rfl

@[simp, grind =]
theorem kleinProjectiveSpinorHom_mk (A₁ A₂ : SL(2, K)) :
    kleinProjectiveSpinorHom K ((A₁ : PSL(2, K)), (A₂ : PSL(2, K))) =
      (kleinSpinorHom K (A₁, A₂) : PSL(4, K)) := by
  rw [kleinProjectiveSpinorHom_def, kleinPSLLeftHom_mk, kleinPSLRightHom_mk,
    ← QuotientGroup.mk_mul, ← map_mul]; simp

/-- **Injectivity of the projective spinor homomorphism**: `kleinProjectiveSpinorHom K` embeds
`PSL(2, K) × PSL(2, K)` faithfully into `PSL(4, K)`. -/
theorem kleinProjectiveSpinorHom_injective : Function.Injective (kleinProjectiveSpinorHom K) := by
  rw [injective_iff_map_eq_one]; rintro ⟨γ₁, γ₂⟩ h
  induction γ₁ using QuotientGroup.induction_on with | H A₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
  rw [kleinProjectiveSpinorHom_mk, QuotientGroup.eq_one_iff, kleinSpinorHom_mem_center_iff] at h
  exact Prod.ext
    ((QuotientGroup.eq_one_iff A₁).mpr
      (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr h.1))
    ((QuotientGroup.eq_one_iff A₂).mpr
      (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr h.2))

@[simp, grind =]
theorem kleinSpinorHom_smul_kleinSegreEmbedding
    (g : SL(2, K) × SL(2, K)) (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    kleinSpinorHom K g • kleinSegreEmbedding K x =
      kleinSegreEmbedding K (g.1 • x.1, g.2 • x.2) := by
  rcases g with ⟨A₁, A₂⟩; rcases x with ⟨p, q⟩
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [kleinSegreEmbedding_mk, Projectivization.smul_mk, Projectivization.smul_mk,
    Projectivization.smul_mk, kleinSegreEmbedding_mk]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨1, by rw [one_smul]; exact (kleinSpinorHom_smul_kleinSegreVec A₁ A₂ u v).symm⟩

/-- Equivariance of `kleinSegreEmbedding K` under `PSL(2, K) × PSL(2, K)`. -/
@[simp, grind =]
theorem kleinProjectiveSpinorHom_smul_kleinSegreEmbedding
    (γ : PSL(2, K) × PSL(2, K)) (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    kleinProjectiveSpinorHom K γ • kleinSegreEmbedding K x =
      kleinSegreEmbedding K (γ.1 • x.1, γ.2 • x.2) := by
  rcases γ with ⟨γ₁, γ₂⟩
  induction γ₁ using QuotientGroup.induction_on with | H A₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
  rw [kleinProjectiveSpinorHom_mk, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  exact kleinSpinorHom_smul_kleinSegreEmbedding (A₁, A₂) x

@[simp]
theorem kleinSpinorHom_smul_mem_projectiveQuadric_iff
    (g : SL(2, K) × SL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinSpinorHom K g • p ∈ Projectivization.projectiveQuadric (kleinQuadric K) ↔
      p ∈ Projectivization.projectiveQuadric (kleinQuadric K) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.smul_mk, Projectivization.mk_mem_projectiveQuadric_iff,
    Projectivization.mk_mem_projectiveQuadric_iff, kleinQuadric_kleinSpinorHom_smul]

@[simp]
theorem kleinProjectiveSpinorHom_smul_mem_projectiveQuadric_iff
    (γ : PSL(2, K) × PSL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinProjectiveSpinorHom K γ • p ∈ Projectivization.projectiveQuadric (kleinQuadric K) ↔
      p ∈ Projectivization.projectiveQuadric (kleinQuadric K) := by
  rcases γ with ⟨γ₁, γ₂⟩
  induction γ₁ using QuotientGroup.induction_on with | H A₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
  rw [kleinProjectiveSpinorHom_mk, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    kleinSpinorHom_smul_mem_projectiveQuadric_iff]

@[simp]
theorem coe_kleinSegreEquiv_smul
    (g : SL(2, K) × SL(2, K)) (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    ((kleinSegreEquiv K (g.1 • x.1, g.2 • x.2) :
        ↥(Projectivization.projectiveQuadric (kleinQuadric K))) : ℙ K (Fin 4 → K)) =
      kleinSpinorHom K g • (kleinSegreEquiv K x : ℙ K (Fin 4 → K)) :=
  (kleinSpinorHom_smul_kleinSegreEmbedding g x).symm

@[simp]
theorem coe_kleinSegreEquiv_psl_smul
    (γ : PSL(2, K) × PSL(2, K)) (x : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K)) :
    ((kleinSegreEquiv K (γ.1 • x.1, γ.2 • x.2) :
        ↥(Projectivization.projectiveQuadric (kleinQuadric K))) : ℙ K (Fin 4 → K)) =
      kleinProjectiveSpinorHom K γ • (kleinSegreEquiv K x : ℙ K (Fin 4 → K)) :=
  (kleinProjectiveSpinorHom_smul_kleinSegreEmbedding γ x).symm

/-- `Matrix.mulVecLin (kleinSwapMatrix R)` is injective over any commutative ring `R`. -/
theorem mulVecLin_kleinSwapMatrix_injective {R : Type*} [CommRing R] :
    Function.Injective (Matrix.mulVecLin (kleinSwapMatrix R)) := fun x y h ↦ by
  have hmul := congrArg (kleinSwapMatrix R *ᵥ ·) h
  rwa [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    kleinSwapMatrix_mul_self, Matrix.one_mulVec, Matrix.mulVec_mulVec, kleinSwapMatrix_mul_self,
    Matrix.one_mulVec] at hmul

/-- Projective action of `kleinSwapMatrix K` exchanges the two Segre factors `(p, q) ↦ (q, p)`. -/
theorem map_kleinSwapMatrix_kleinSegreEmbedding (p q : ℙ K (Fin 2 → K)) :
    Projectivization.map (Matrix.mulVecLin (kleinSwapMatrix K))
        mulVecLin_kleinSwapMatrix_injective (kleinSegreEmbedding K (p, q)) =
      kleinSegreEmbedding K (q, p) := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [kleinSegreEmbedding_mk, Projectivization.map_mk, kleinSegreEmbedding_mk]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨1, by rw [one_smul]; exact (kleinSwapMatrix_mulVec_kleinSegreVec u v).symm⟩

end FieldSpinor

end KleinSpinor

/-! ### 4. Projective sign cones over linearly ordered fields -/

section ProjectiveSignCones

section GeneralSignCone

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- The **projective positive cone** `{[v] ∈ ℙ K V | 0 < Q v}` of `Q : QuadraticForm K V`. -/
def projectivePosCone (Q : QuadraticForm K V) : Set (ℙ K V) :=
  {p | ∀ v ∈ p.submodule, v ≠ 0 → 0 < Q v}

/-- Definitional unfolding of `QuadraticForm.projectivePosCone`. -/
theorem projectivePosCone_def (Q : QuadraticForm K V) :
    projectivePosCone Q = {p | ∀ v ∈ p.submodule, v ≠ 0 → 0 < Q v} := rfl

@[grind =]
theorem mem_projectivePosCone_iff {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectivePosCone Q ↔ ∀ v ∈ p.submodule, v ≠ 0 → 0 < Q v := Iff.rfl

/-- The **projective negative cone** `{[v] ∈ ℙ K V | Q v < 0}` of `Q : QuadraticForm K V`. -/
def projectiveNegCone (Q : QuadraticForm K V) : Set (ℙ K V) :=
  {p | ∀ v ∈ p.submodule, v ≠ 0 → Q v < 0}

/-- Definitional unfolding of `QuadraticForm.projectiveNegCone`. -/
theorem projectiveNegCone_def (Q : QuadraticForm K V) :
    projectiveNegCone Q = {p | ∀ v ∈ p.submodule, v ≠ 0 → Q v < 0} := rfl

@[grind =]
theorem mem_projectiveNegCone_iff {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectiveNegCone Q ↔ ∀ v ∈ p.submodule, v ≠ 0 → Q v < 0 := Iff.rfl

variable [IsStrictOrderedRing K]

/-- Homogeneous-representative criterion: `mk K v hv ∈ projectivePosCone Q ↔ 0 < Q v`. -/
@[simp, grind =]
theorem mk_mem_projectivePosCone_iff {Q : QuadraticForm K V} {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ projectivePosCone Q ↔ 0 < Q v := by
  simp only [mem_projectivePosCone_iff, Projectivization.submodule_mk,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1 (by simpa using hv), fun h c hcv ↦ ?_⟩
  have hc : c ≠ 0 := fun hc0 ↦ hcv (by simp [hc0])
  rw [QuadraticMap.map_smul, smul_eq_mul]; exact mul_pos (mul_self_pos.mpr hc) h

theorem mem_projectivePosCone_iff_rep {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectivePosCone Q ↔ 0 < Q p.rep := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_projectivePosCone_iff p.rep_ne_zero

/-- Homogeneous-representative criterion: `mk K v hv ∈ projectiveNegCone Q ↔ Q v < 0`. -/
@[simp, grind =]
theorem mk_mem_projectiveNegCone_iff {Q : QuadraticForm K V} {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ projectiveNegCone Q ↔ Q v < 0 := by
  simp only [mem_projectiveNegCone_iff, Projectivization.submodule_mk,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1 (by simpa using hv), fun h c hcv ↦ ?_⟩
  have hc : c ≠ 0 := fun hc0 ↦ hcv (by simp [hc0])
  rw [QuadraticMap.map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) h

theorem mem_projectiveNegCone_iff_rep {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectiveNegCone Q ↔ Q p.rep < 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_projectiveNegCone_iff p.rep_ne_zero

@[simp]
theorem projectivePosCone_neg (Q : QuadraticForm K V) :
    projectivePosCone (-Q) = projectiveNegCone Q := by
  ext p; simp [mem_projectivePosCone_iff_rep, mem_projectiveNegCone_iff_rep]

@[simp]
theorem projectiveNegCone_neg (Q : QuadraticForm K V) :
    projectiveNegCone (-Q) = projectivePosCone Q := by
  ext p; simp [mem_projectiveNegCone_iff_rep, mem_projectivePosCone_iff_rep]

/-- `projectivePosCone Q` and `Projectivization.projectiveQuadric Q` are disjoint. -/
theorem disjoint_projectivePosCone_projectiveQuadric (Q : QuadraticForm K V) :
    Disjoint (projectivePosCone Q) (Projectivization.projectiveQuadric Q) :=
  Set.disjoint_left.mpr fun _ hp h0 ↦
    (mem_projectivePosCone_iff_rep.mp hp).ne' (Projectivization.mem_projectiveQuadric_iff_rep.mp h0)

/-- `Projectivization.projectiveQuadric Q` and `projectiveNegCone Q` are disjoint. -/
theorem disjoint_projectiveQuadric_projectiveNegCone (Q : QuadraticForm K V) :
    Disjoint (Projectivization.projectiveQuadric Q) (projectiveNegCone Q) :=
  Set.disjoint_left.mpr fun _ h0 hn ↦
    (mem_projectiveNegCone_iff_rep.mp hn).ne (Projectivization.mem_projectiveQuadric_iff_rep.mp h0)

/-- `projectivePosCone Q` and `projectiveNegCone Q` are disjoint. -/
theorem disjoint_projectivePosCone_projectiveNegCone (Q : QuadraticForm K V) :
    Disjoint (projectivePosCone Q) (projectiveNegCone Q) :=
  Set.disjoint_left.mpr fun _ hp hn ↦
    lt_asymm (mem_projectivePosCone_iff_rep.mp hp) (mem_projectiveNegCone_iff_rep.mp hn)

/-- Trichotomy partition of `ℙ K V` into `projectivePosCone Q`,
`Projectivization.projectiveQuadric Q`, and `projectiveNegCone Q`. -/
theorem projectivePosCone_union_projectiveQuadric_union_projectiveNegCone (Q : QuadraticForm K V) :
    projectivePosCone Q ∪ Projectivization.projectiveQuadric Q ∪ projectiveNegCone Q = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ by
    rcases lt_trichotomy (Q p.rep) 0 with hn | h0 | hp
    · exact Or.inr (mem_projectiveNegCone_iff_rep.mpr hn)
    · exact Or.inl (Or.inr (Projectivization.mem_projectiveQuadric_iff_rep.mpr h0))
    · exact Or.inl (Or.inl (mem_projectivePosCone_iff_rep.mpr hp))

end GeneralSignCone

section KleinSignConeInvariance

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

@[simp, grind =]
theorem kleinSpinorHom_smul_mem_projectivePosCone_iff
    (g : SL(2, K) × SL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinSpinorHom K g • p ∈ projectivePosCone (kleinQuadric K) ↔
      p ∈ projectivePosCone (kleinQuadric K) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.smul_mk, mk_mem_projectivePosCone_iff, mk_mem_projectivePosCone_iff,
    kleinQuadric_kleinSpinorHom_smul]

@[simp, grind =]
theorem kleinSpinorHom_smul_mem_projectiveNegCone_iff
    (g : SL(2, K) × SL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinSpinorHom K g • p ∈ projectiveNegCone (kleinQuadric K) ↔
      p ∈ projectiveNegCone (kleinQuadric K) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.smul_mk, mk_mem_projectiveNegCone_iff, mk_mem_projectiveNegCone_iff,
    kleinQuadric_kleinSpinorHom_smul]

/-- `kleinProjectiveSpinorHom K γ` preserves membership in `projectivePosCone (kleinQuadric K)`. -/
@[simp, grind =]
theorem kleinProjectiveSpinorHom_smul_mem_projectivePosCone_iff
    (γ : PSL(2, K) × PSL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinProjectiveSpinorHom K γ • p ∈ projectivePosCone (kleinQuadric K) ↔
      p ∈ projectivePosCone (kleinQuadric K) := by
  rcases γ with ⟨γ₁, γ₂⟩
  induction γ₁ using QuotientGroup.induction_on with | H A₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
  rw [kleinProjectiveSpinorHom_mk, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    kleinSpinorHom_smul_mem_projectivePosCone_iff]

@[simp, grind =]
theorem kleinProjectiveSpinorHom_smul_mem_projectiveNegCone_iff
    (γ : PSL(2, K) × PSL(2, K)) (p : ℙ K (Fin 4 → K)) :
    kleinProjectiveSpinorHom K γ • p ∈ projectiveNegCone (kleinQuadric K) ↔
      p ∈ projectiveNegCone (kleinQuadric K) := by
  rcases γ with ⟨γ₁, γ₂⟩
  induction γ₁ using QuotientGroup.induction_on with | H A₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H A₂ =>
  rw [kleinProjectiveSpinorHom_mk, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    kleinSpinorHom_smul_mem_projectiveNegCone_iff]

end KleinSignConeInvariance

section RatWitnesses

/-- Concrete witness over `ℚ` belonging to `projectivePosCone (kleinQuadric ℚ)`. -/
theorem exists_nontrivial_mem_projectivePosCone_kleinQuadric_rat :
    ∃ p : ℙ ℚ (Fin 4 → ℚ),
      Nontrivial (ℙ ℚ (Fin 4 → ℚ)) ∧ p ∈ projectivePosCone (kleinQuadric ℚ) := by
  have hv : (![1, 0, 0, 1] : Fin 4 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Projectivization.mk ℚ ![1, 0, 0, 1] hv, inferInstance, ?_⟩
  rw [mk_mem_projectivePosCone_iff, kleinQuadric_apply]; norm_num

/-- Concrete witness over `ℚ` belonging to `projectiveNegCone (kleinQuadric ℚ)`. -/
theorem exists_nontrivial_mem_projectiveNegCone_kleinQuadric_rat :
    ∃ p : ℙ ℚ (Fin 4 → ℚ),
      Nontrivial (ℙ ℚ (Fin 4 → ℚ)) ∧ p ∈ projectiveNegCone (kleinQuadric ℚ) ∧
        p ∉ projectivePosCone (kleinQuadric ℚ) := by
  have hv : (![0, 1, 1, 0] : Fin 4 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  refine ⟨Projectivization.mk ℚ ![0, 1, 1, 0] hv, inferInstance, ?_, ?_⟩
  · rw [mk_mem_projectiveNegCone_iff, kleinQuadric_apply]; norm_num
  · rw [mk_mem_projectivePosCone_iff, kleinQuadric_apply]; norm_num

/-- Concrete witness over `ℚ` belonging to `Projectivization.projectiveQuadric (kleinQuadric ℚ)`. -/
theorem exists_nontrivial_mem_projectiveQuadric_kleinQuadric_rat :
    ∃ p : ℙ ℚ (Fin 4 → ℚ),
      Nontrivial (ℙ ℚ (Fin 4 → ℚ)) ∧
        p ∈ Projectivization.projectiveQuadric (kleinQuadric ℚ) ∧
        p ∉ projectivePosCone (kleinQuadric ℚ) ∧
        p ∉ projectiveNegCone (kleinQuadric ℚ) := by
  have hv : (![1, 0, 0, 0] : Fin 4 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Projectivization.mk ℚ ![1, 0, 0, 0] hv, inferInstance, ?_, ?_, ?_⟩
  · rw [Projectivization.mk_mem_projectiveQuadric_iff, kleinQuadric_apply]; norm_num
  · rw [mk_mem_projectivePosCone_iff, kleinQuadric_apply]; norm_num
  · rw [mk_mem_projectiveNegCone_iff, kleinQuadric_apply]; norm_num

end RatWitnesses

end ProjectiveSignCones

end QuadraticForm
