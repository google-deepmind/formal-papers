module

public import PaperLib.Algebra.AlgebraVariety.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Lie.Derivation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Derivation-Dimension Bounds and Locally Closed Orbits in Algebra Varieties

Upper semicontinuity and strict degeneration jumps of derivation Lie algebra dimensions on the
variety `AlgStruct K n` of `n`-dimensional non-unital non-associative algebras:

1. **Linear system & isomorphism invariance**: The derivation condition on `c.Alg` is cut out by
   the `n³ × n²` homogeneous linear system `derivationSystemMatrix c`, yielding
   `TauCeti.derivationLieAlgebra R c.Alg ≃ₗ[R] LinearMap.ker (derivationSystemMatrix c).mulVecLin`,
   `finrank_derivationLieAlgebra_eq_sub_rank`, and isomorphism invariance of derivation Lie
   algebras and their dimensions.
2. **Upper semicontinuity over arbitrary fields**: High-derivation loci
   `{c | d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)}` are Zariski-closed via
   vanishing minors (`isZariskiClosed_finrank_derivationLieAlgebra_ge`), giving weak upper
   semicontinuity along orbit closures
   (`finrank_derivationLieAlgebra_le_of_mem_zariskiClosure_orbit`).
3. **Locally closed `GL_n`-orbits**: Realizing `Hom((Kⁿ ⊗ Kⁿ), Kⁿ)` as a `GL_n`-comodule via
   `TauCeti.GeneralLinear.standardComodule`, `TauCeti.Comodule.tensor`, and
   `TauCeti.Comodule.linearHom`, the projective embedding into `Proj (Sym ((M × K)∨))` is
   Zariski-continuous and pulls back the projective orbit to `orbit c`, proving
   `isLocallyClosed_orbit` over any algebraically closed field.
4. **Grunewald–O'Halloran strict derivation-dimension jump**: Over an algebraically closed field
   of characteristic zero, identifying the kernel of the differentiated `𝔤𝔩_n`-action with
   `TauCeti.derivationLieAlgebra K c.Alg` and combining
   `TauCeti.Comodule.topologicalKrullDim_range_projectiveOrbitMap_lt` with
   `TauCeti.Comodule.topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range` yields
   strictly larger derivation dimension for every proper degeneration
   (`finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit`).

## Main declarations

- `AlgebraVariety.derivationSystemMatrix`, `AlgebraVariety.derivationLieAlgebraEquivKer`,
  `AlgebraVariety.finrank_derivationLieAlgebra_eq_sub_rank`,
  `AlgebraVariety.finrank_derivationLieAlgebra_le_sq`,
  `AlgebraVariety.finrank_derivationLieAlgebra_zero`,
  `AlgebraVariety.derivationLieAlgebraEquivOfAlgEquiv`,
  `AlgebraVariety.finrank_derivationLieAlgebra_eq_of_isomorphic`
- `AlgebraVariety.isZariskiClosed_finrank_derivationLieAlgebra_ge`,
  `AlgebraVariety.finrank_derivationLieAlgebra_le_of_mem_zariskiClosure_orbit`
- `AlgebraVariety.isLocallyClosed_orbit`
- `AlgebraVariety.finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit`,
  `AlgebraVariety.isomorphic_of_mem_zariskiClosure_orbit_of_min_derivation`
- `AlgebraVariety.zero_mem_zariskiClosure_orbit`,
  `AlgebraVariety.finrank_derivationLieAlgebra_heisenbergStruct_lt_zero`
-/

open scoped Matrix TensorProduct NonUnitalAlgEquiv

namespace AlgebraVariety

universe u

/-! ### 1. Linear System Characterization and Isomorphism Invariance -/

public section

section LinearSystem

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `n³ × n²` coefficient matrix `L(c)` of the homogeneous linear system defining derivations
of `c.Alg`. For a matrix `D : Matrix (Fin n) (Fin n) R`,
`(L(c) *ᵥ (fun pq ↦ D pq.1 pq.2)) (i, j, k)` equals
`∑ r, D k r * c (i, j, r) - ∑ r, D r i * c (r, j, k) - ∑ r, D r j * c (i, r, k)`. -/
def derivationSystemMatrix (c : AlgStruct R n) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun ijk pq ↦
    (if ijk.2.2 = pq.1 then c (ijk.1, ijk.2.1, pq.2) else 0) -
    (if ijk.1 = pq.2 then c (pq.1, ijk.2.1, ijk.2.2) else 0) -
    (if ijk.2.1 = pq.2 then c (ijk.1, pq.1, ijk.2.2) else 0)

@[simp, grind =]
theorem derivationSystemMatrix_apply (c : AlgStruct R n) (i j k p q : Fin n) :
    derivationSystemMatrix c (i, j, k) (p, q) =
      (if k = p then c (i, j, q) else 0) -
      (if i = q then c (p, j, k) else 0) -
      (if j = q then c (i, p, k) else 0) :=
  (rfl)

/-- Applying `derivationSystemMatrix c` to a flattened matrix `D` yields the coordinatewise
Leibniz defect on basis pairs `(e_i, e_j)`. -/
theorem derivationSystemMatrix_mulVec (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    (derivationSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ D pq.1 pq.2)) (i, j, k) =
      ∑ r, D k r * c (i, j, r) - ∑ r, D r i * c (r, j, k) - ∑ r, D r j * c (i, r, k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [mul_comm]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [mul_comm]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]

/-- A matrix `D : Matrix (Fin n) (Fin n) R` induces an endomorphism of `c.Alg` lying in
`TauCeti.derivationLieAlgebra R c.Alg` if and only if its flattened vector lies in the kernel of
`derivationSystemMatrix c`. -/
theorem toLin'_mem_derivationLieAlgebra_iff (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) ∈
        TauCeti.derivationLieAlgebra R c.Alg ↔
      (fun pq : Fin n × Fin n ↦ D pq.1 pq.2) ∈
        LinearMap.ker (derivationSystemMatrix c).mulVecLin := by
  rw [TauCeti.mem_derivationLieAlgebra, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hsymm (x : c.Alg) : (LinearMap.toBilinAlg c.toBilinMap).symm x = x.val :=
    LinearMap.ofBilinAlg_apply x
  have hcoord (x y : c.Alg) (k : Fin n) :
      ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D) (x * y) -
        ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D) x * y +
          x * (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D) y)).val k =
        ∑ i, ∑ j, x.val i * y.val j *
          (derivationSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ D pq.1 pq.2)) (i, j, k) := by
    simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val,
      LinearEquiv.conj_apply_apply, LinearMap.toBilinAlg_val, hsymm, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, AlgStruct.toBilinMap_apply, Pi.sub_apply,
      derivationSystemMatrix_mulVec, mul_sub, Finset.sum_sub_distrib, sub_add_eq_sub_sub]
    congr 1
    · congr 1
      · simp only [Matrix.mulVec, dotProduct, AlgStruct.toBilinMap_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        have hswap1 :
            ∑ a, ∑ b, ∑ r, D a r * x.val r * y.val b * c (a, b, k) =
              ∑ a, ∑ r, ∑ b, D a r * x.val r * y.val b * c (a, b, k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  constructor
  · intro hD
    ext ⟨i, j, k⟩
    have h0 := hcoord (c.basisElem i) (c.basisElem j) k
    rw [hD (c.basisElem i) (c.basisElem j), sub_self] at h0
    simp only [LinearMap.BilinAlg.zero_val, Pi.zero_apply, AlgStruct.basisElem_val,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0.symm
  · intro hker x y
    apply sub_eq_zero.mp
    ext k
    rw [hcoord x y k, hker]
    simp

/-- Canonical `R`-linear equivalence identifying the derivation Lie algebra `Der_R(c.Alg)` with
the kernel of the `n³ × n²` linear system `derivationSystemMatrix c`. -/
def derivationLieAlgebraEquivKer (c : AlgStruct R n) :
    TauCeti.derivationLieAlgebra R c.Alg ≃ₗ[R]
      LinearMap.ker (derivationSystemMatrix c).mulVecLin := by
  let eMat : Module.End R c.Alg ≃ₗ[R] (Fin n × Fin n → R) :=
    ((LinearMap.toBilinAlg c.toBilinMap).conj.symm.trans LinearMap.toMatrix').trans
      { toFun := fun M pq ↦ M pq.1 pq.2
        invFun := fun v ↦ Matrix.of fun p q ↦ v (p, q)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hmem (D : Module.End R c.Alg) :
      D ∈ TauCeti.derivationLieAlgebra R c.Alg ↔
        eMat D ∈ LinearMap.ker (derivationSystemMatrix c).mulVecLin := by
    let M : Matrix (Fin n) (Fin n) R :=
      LinearMap.toMatrix' ((LinearMap.toBilinAlg c.toBilinMap).conj.symm D)
    have hD : (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' M) = D := by
      simp [M]
    have heM : eMat D = fun pq : Fin n × Fin n ↦ M pq.1 pq.2 := rfl
    rw [heM, ← toLin'_mem_derivationLieAlgebra_iff c M, hD]
  exact
    { toFun := fun D ↦ ⟨eMat D.val, (hmem D.val).mp D.property⟩
      invFun := fun v ↦ ⟨eMat.symm v.val, (hmem (eMat.symm v.val)).mpr (by simp)⟩
      left_inv := fun D ↦ Subtype.ext (eMat.symm_apply_apply D.val)
      right_inv := fun v ↦ Subtype.ext (eMat.apply_symm_apply v.val)
      map_add' := fun D₁ D₂ ↦ Subtype.ext (map_add eMat D₁.val D₂.val)
      map_smul' := fun r D ↦ Subtype.ext (map_smul eMat r D.val) }

/-- A non-unital algebra equivalence induces a Lie algebra equivalence of derivation Lie
algebras. -/
def derivationLieAlgebraEquivOfAlgEquiv {A B : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) :
    TauCeti.derivationLieAlgebra R A ≃ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B :=
  TauCeti.derivationLieAlgebraCongr
    { toEquiv := e.toEquiv
      map_add' := map_add e
      map_smul' := map_smul e }
    (map_mul e)

/-- Isomorphic structure constant tensors have isomorphic derivation Lie algebras. -/
theorem nonempty_derivationLieAlgebra_equiv_of_isomorphic {c₁ c₂ : AlgStruct R n}
    (h : Isomorphic c₁ c₂) :
    Nonempty
      (TauCeti.derivationLieAlgebra R c₁.Alg ≃ₗ⁅R⁆ TauCeti.derivationLieAlgebra R c₂.Alg) := by
  rcases isomorphic_iff_nonempty_algEquiv.mp h with ⟨e⟩
  exact ⟨derivationLieAlgebraEquivOfAlgEquiv e⟩

end LinearSystem

section FieldLinearSystem

variable {K : Type*} [Field K] {n : ℕ}

/-- Over a field `K`, the derivation dimension of `c.Alg` equals `n² - rank (L(c))`. -/
theorem finrank_derivationLieAlgebra_eq_sub_rank (c : AlgStruct K n) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) =
      n ^ 2 - (derivationSystemMatrix c).rank := by
  rw [(derivationLieAlgebraEquivKer c).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (derivationSystemMatrix c).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  rw [Matrix.finrank_range_mulVecLin] at h
  omega

/-- Over a field `K`, the derivation dimension of any `n`-dimensional algebra is at most `n²`. -/
theorem finrank_derivationLieAlgebra_le_sq (c : AlgStruct K n) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) ≤ n ^ 2 := by
  rw [finrank_derivationLieAlgebra_eq_sub_rank]
  exact Nat.sub_le _ _

variable (K n) in
/-- Over a field `K`, the zero (abelian) `n`-dimensional algebra has derivation dimension `n²`. -/
@[simp]
theorem finrank_derivationLieAlgebra_zero :
    Module.finrank K (TauCeti.derivationLieAlgebra K (0 : AlgStruct K n).Alg) = n ^ 2 := by
  rw [finrank_derivationLieAlgebra_eq_sub_rank]
  have h0 : derivationSystemMatrix (0 : AlgStruct K n) = 0 := by
    ext ⟨i, j, k⟩ ⟨p, q⟩
    simp [derivationSystemMatrix_apply]
  rw [h0, Matrix.rank_zero, Nat.sub_zero]

/-- Isomorphic structure constant tensors over a field have equal derivation dimensions. -/
theorem finrank_derivationLieAlgebra_eq_of_isomorphic {c₁ c₂ : AlgStruct K n}
    (h : Isomorphic c₁ c₂) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg) =
      Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) := by
  rcases nonempty_derivationLieAlgebra_equiv_of_isomorphic h with ⟨e⟩
  exact e.toLinearEquiv.finrank_eq

end FieldLinearSystem

/-! ### 2. Zariski Closedness of High-Derivation Loci and Weak Semicontinuity -/

section UpperSemicontinuity

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The universal `n³ × n²` derivation-system matrix over `MvPolynomial (Fin n × Fin n × Fin n) K`.
-/
private noncomputable def univDerivMatrix :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n)
      (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  Matrix.of fun ijk pq ↦
    (if ijk.2.2 = pq.1 then MvPolynomial.X (ijk.1, ijk.2.1, pq.2) else 0) -
    (if ijk.1 = pq.2 then MvPolynomial.X (pq.1, ijk.2.1, ijk.2.2) else 0) -
    (if ijk.2.1 = pq.2 then MvPolynomial.X (ijk.1, pq.1, ijk.2.2) else 0)

private lemma univDerivMatrix_map_aeval (c : AlgStruct K n) :
    (univDerivMatrix K n).map (MvPolynomial.aeval c) = derivationSystemMatrix c := by
  ext ⟨i, j, k⟩ ⟨p, q⟩
  simp only [Matrix.map_apply, univDerivMatrix, Matrix.of_apply, derivationSystemMatrix_apply,
    map_sub]
  congr 1
  · congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp

/-- Over any field `K`, for every `d : ℕ`, the upper level set
`{c : AlgStruct K n | d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)}` is
Zariski-closed in `AlgStruct K n`. -/
theorem isZariskiClosed_finrank_derivationLieAlgebra_ge (d : ℕ) :
    IsZariskiClosed
      {c : AlgStruct K n | d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)} := by
  by_cases hd : n ^ 2 < d
  · have hempty :
        {c : AlgStruct K n | d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (finrank_derivationLieAlgebra_le_sq c) hd
    rw [hempty]
    exact isZariskiClosed_empty
  · push Not at hd
    let p : ℕ := n ^ 2 - d
    let minors : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
      {q | ∃ (r : Fin (p + 1) ↪ Fin n × Fin n × Fin n) (col : Fin (p + 1) ↪ Fin n × Fin n),
        q = ((univDerivMatrix K n).submatrix r col).det}
    refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span minors, ?_⟩
    rw [MvPolynomial.zeroLocus_span]
    ext c
    simp only [Set.mem_ofPred_eq, finrank_derivationLieAlgebra_eq_sub_rank]
    have hrank_le : (derivationSystemMatrix c).rank ≤ n ^ 2 := by
      have h := (derivationSystemMatrix c).rank_le_card_width
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using h
    have hiff : d ≤ n ^ 2 - (derivationSystemMatrix c).rank ↔
        (derivationSystemMatrix c).rank ≤ p := by
      omega
    rw [hiff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    have hdet (r : Fin (p + 1) ↪ Fin n × Fin n × Fin n) (col : Fin (p + 1) ↪ Fin n × Fin n) :
        MvPolynomial.aeval c ((univDerivMatrix K n).submatrix r col).det =
          ((derivationSystemMatrix c).submatrix r col).det := by
      rw [AlgHom.map_det (MvPolynomial.aeval c), AlgHom.mapMatrix_apply,
        ← Matrix.submatrix_map, univDerivMatrix_map_aeval]
    constructor
    · intro h r col
      rw [← hdet r col]
      exact h _ ⟨r, col, rfl⟩
    · rintro h _ ⟨r, col, rfl⟩
      rw [hdet r col]
      exact h r col

/-- **Weak upper semicontinuity of derivation dimension.** Over any field `K`, if `c₂` lies in
the Zariski closure of `orbit c₁`, then the derivation dimension of `c₁.Alg` is at most that of
`c₂.Alg`. -/
theorem finrank_derivationLieAlgebra_le_of_mem_zariskiClosure_orbit {c₁ c₂ : AlgStruct K n}
    (hdeg : c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg) ≤
      Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) := by
  let d := Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg)
  have hsub : orbit c₁ ⊆
      {c : AlgStruct K n | d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)} := by
    intro c hc
    exact (finrank_derivationLieAlgebra_eq_of_isomorphic hc).le
  exact (isZariskiClosed_finrank_derivationLieAlgebra_ge (K := K) (n := n) d).closure_le_iff.mpr
    hsub hdeg

end UpperSemicontinuity

end

/-! ### 3. Comodule Model for `GL_n` and Zariski-Continuous Projective Embedding -/

section ComoduleModel

open AlgebraicGeometry WithConv TauCeti.Comodule TauCeti.GeneralLinear

/-- Ambient `GL_n`-representation space `Hom_K(Kⁿ ⊗ Kⁿ, Kⁿ)` modeling structure constant tensors.
-/
private abbrev TensorHom (K : Type u) [Field K] (n : ℕ) : Type u :=
  ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] (Fin n → K)

section GeneralComoduleHelpers

variable {K H V W : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
  [AddCommGroup V] [Module K V] [TauCeti.Comodule K H V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [TauCeti.Comodule K H W]

attribute [local instance] dual tensor linearHom

/-- A rational point acts on the linear-Hom comodule `V →ₗ[K] W` by conjugation. -/
private lemma basePointsRepresentation_linearHom_apply
    (g : WithConv (H →ₐ[K] K)) (f : V →ₗ[K] W) (v : V) :
    basePointsRepresentation (H := H) (V →ₗ[K] W) g f v =
      basePointsRepresentation (H := H) W g (f (basePointsRepresentation (H := H) V g⁻¹ v)) := by
  have hpoint := baseChangeTensorHom_endOfPoint_linearHom
    (R := K) (H := H) (M := V) (N := W) (A := K) g (1 ⊗ₜ[K] f)
  have hv := LinearMap.congr_fun hpoint (1 ⊗ₜ[K] v)
  simp only [LinearMap.comp_apply, endOfPoint_tmul, one_smul,
    endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
    LinearMap.baseChangeTensorHom_tmul, LinearMap.baseChange_tmul] at hv
  simpa using congrArg (TensorProduct.lid K W) hv

/-- A tangent vector acts on the linear-Hom comodule `V →ₗ[K] W` by commutator
`(d • f)(v) = d • (f v) - f (d • v)`. -/
private lemma differential_linearHom_apply
    (d : Derivation K H (TauCeti.Bialgebra.CounitAlgebra K H K)) (f : V →ₗ[K] W) (v : V) :
    differential (R := K) (H := H) (M := V →ₗ[K] W) d f v =
      differential (R := K) (H := H) (M := W) d (f v) -
        f (differential (R := K) (H := H) (M := V) d v) := by
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv K V W).surjective f
  rw [differential_apply, linearHom_coact, LinearEquiv.symm_apply_apply,
    LinearMap.tensorComponent_map, LinearMap.comp_id,
    ← differential_apply (R := K) (H := H) (M := Module.Dual K V ⊗[K] W)]
  have hval (x : Module.Dual K V ⊗[K] W) :
      dualTensorHomEquiv K V W x = dualTensorHom K V W x := by
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv]
  simp only [hval]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | tmul φ w =>
      rw [differential_tensor_tmul, map_add, LinearMap.add_apply,
        dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply,
        differential_dual_apply, neg_smul, map_smul, add_comm, sub_eq_add_neg]

end GeneralComoduleHelpers

variable {K : Type u} [Field K] {n : ℕ}

variable (K n) in
private noncomputable abbrev stdComodule :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) (Fin n → K) :=
  standardComodule K n

variable (K n) in
private noncomputable abbrev sqComodule :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) ((Fin n → K) ⊗[K] (Fin n → K)) :=
  let _ := stdComodule K n
  tensor K (coordinateHopfAlgebra K n) (Fin n → K) (Fin n → K)

variable (K n) in
private noncomputable abbrev homComodule :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) (TensorHom K n) :=
  let _ := stdComodule K n
  let _ := sqComodule K n
  linearHom

variable (K n) in
private noncomputable abbrev prodComodule :
    TauCeti.Comodule K (coordinateHopfAlgebra K n) (TensorHom K n × K) :=
  let _ := homComodule K n
  prodTrivial K (coordinateHopfAlgebra K n)

attribute [local instance] stdComodule sqComodule homComodule prodComodule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The rational-point representation of `GL_n` on `TensorHom K n` agrees with `conjAction`. -/
private lemma basePointsRepresentation_toTensorHom
    (g : Matrix.GeneralLinearGroup (Fin n) K) (c : AlgStruct K n) :
    basePointsRepresentation (H := coordinateHopfAlgebra K n) (TensorHom K n)
        (generalLinearToPoint n g) c.toTensorHom =
      (conjAction g c).toTensorHom := by
  apply TensorProduct.ext'
  intro x y
  rw [basePointsRepresentation_linearHom_apply, basePointsRepresentation_tensor_tmul]
  have hinv : (generalLinearToPoint (R := K) n g)⁻¹ = generalLinearToPoint (R := K) n g⁻¹ := by
    simpa only [pointsMulEquiv_symm_apply] using
      ((pointsMulEquiv (R := K) (A := K) n).symm.map_inv g).symm
  rw [hinv, basePointsRepresentation_eq_mulVec, basePointsRepresentation_eq_mulVec,
    basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint,
    pointToGeneralLinear_generalLinearToPoint]
  simp [AlgStruct.toTensorHom_tmul, conjAction_toBilinMap]

/-- Map sending a structure constant tensor `c` to the closed point `[c.toTensorHom : 1]` in
`Proj (Sym ((TensorHom K n × K)∨))`. -/
private noncomputable def toProj (c : AlgStruct K n) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K
      (Module.Dual K (TensorHom K n × K))) :=
  projectiveOrbitMap (H := coordinateHopfAlgebra K n)
    (c.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c.toTensorHom)
    (AlgHom.kernelPoint (Bialgebra.counitAlgHom K (coordinateHopfAlgebra K n)))

variable (K n) in
/-- Evaluation homomorphism `Sym ((TensorHom K n × K)∨) →ₐ[K] K[X_{i,j}^k]` encoding polynomial
evaluation at `(c.toTensorHom, 1)`. -/
private noncomputable def symToMvPoly :
    SymmetricAlgebra K (Module.Dual K (TensorHom K n × K)) →ₐ[K]
      MvPolynomial (Fin n × Fin n × Fin n) K :=
  SymmetricAlgebra.lift
    { toFun := fun Φ ↦
        (∑ p : Fin n × Fin n × Fin n,
          MvPolynomial.C (Φ (AlgStruct.toTensorHom (Pi.single p (1 : K)), 0)) *
            MvPolynomial.X p) +
          MvPolynomial.C (Φ (0, 1))
      map_add' := fun Φ Ψ ↦ by
        simp only [LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r Φ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, ← mul_add, Algebra.smul_def, MvPolynomial.algebraMap_eq] }

private lemma aeval_comp_symToMvPoly (c : AlgStruct K n) :
    (MvPolynomial.aeval c).comp (symToMvPoly K n) =
      SymmetricAlgebra.lift (Module.Dual.eval K (TensorHom K n × K) (c.toTensorHom, 1)) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun Φ ↦ ?_)
  change MvPolynomial.aeval c (symToMvPoly K n (SymmetricAlgebra.ι K _ Φ)) =
    SymmetricAlgebra.lift (Module.Dual.eval K (TensorHom K n × K) (c.toTensorHom, 1))
      (SymmetricAlgebra.ι K _ Φ)
  rw [symToMvPoly, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    Module.Dual.eval_apply]
  have hc : c = ∑ p : Fin n × Fin n × Fin n, c p • Pi.single (M := fun _ ↦ K) p 1 := by
    ext q; simp [Pi.single_apply]
  have hlin : (c.toTensorHom, (1 : K)) =
      (∑ p : Fin n × Fin n × Fin n,
        c p • (AlgStruct.toTensorHom (Pi.single p (1 : K)), (0 : K))) + (0, 1) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_zero]
      conv_lhs => rw [hc]
      rw [← algStructEquivTensorHom_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, algStructEquivTensorHom_apply]
    · simp [Prod.snd_sum]
  rw [hlin, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The map `toProj : AlgStruct K n → Proj (Sym ((TensorHom K n × K)∨))` is continuous for
`zariskiTopology K n`. -/
private lemma continuous_toProj :
    @Continuous _ _ (zariskiTopology K n) inferInstance (toProj (K := K) (n := n)) := by
  classical
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (TensorHom K n × K))
  rw [(Proj.isBasis_basicOpen 𝒜).continuous_iff]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  rw [← isClosed_compl_iff, isClosed_zariskiTopology_iff, isZariskiClosed_iff_exists_ideal]
  refine ⟨Ideal.span (Set.range fun d : ℕ ↦ symToMvPoly K n (GradedRing.proj 𝒜 d f)), ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, SetLike.mem_coe,
    Proj.mem_basicOpen, not_not, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hmem (d : ℕ) (t : SymmetricAlgebra K (Module.Dual K (TensorHom K n × K)))
      (ht : t ∈ 𝒜 d) :
      t ∈ (toProj c).asHomogeneousIdeal ↔ MvPolynomial.aeval c (symToMvPoly K n t) = 0 := by
    have h := mem_projectiveOrbitMap_kernelPoint_iff (H := coordinateHopfAlgebra K n)
      (m := (AlgStruct.toTensorHom c, (1 : K)))
      (Module.isUnimodular_mk_one (AlgStruct.toTensorHom c)) 1 ht
    simp only [map_one, one_apply_eq_self] at h
    simp only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] at h
    rw [← aeval_comp_symToMvPoly c, AlgHom.comp_apply] at h
    dsimp only [toProj]
    exact h
  constructor
  · intro hc
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    exact Ideal.sum_mem _ fun d _ ↦ (hmem d (GradedRing.proj 𝒜 d f) (SetLike.coe_mem _)).mpr (hc d)
  · intro hc d
    exact (hmem d (GradedRing.proj 𝒜 d f) (SetLike.coe_mem _)).mp
      ((toProj c).asHomogeneousIdeal.isHomogeneous d hc)

/-- Over an algebraically closed field, the preimage under `toProj` of the projective orbit of
`(c.toTensorHom, 1)` is precisely `orbit c`. -/
private lemma preimage_range_projectiveOrbitMap [IsAlgClosed K] (c : AlgStruct K n) :
    toProj ⁻¹' Set.range (projectiveOrbitMap (H := coordinateHopfAlgebra K n)
      (c.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c.toTensorHom)) = orbit c := by
  ext c₂
  simp only [Set.mem_preimage, mem_orbit_iff]
  have hcl : toProj c₂ ∈ closedPoints _ :=
    projectiveOrbitMap_kernelPoint_mem_closedPoints (H := coordinateHopfAlgebra K n) _ _ _
  have hrng := range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    (H := coordinateHopfAlgebra K n) (c.toTensorHom, (1 : K))
    (Module.isUnimodular_mk_one c.toTensorHom)
  constructor
  · intro hc₂
    have hmem : toProj c₂ ∈ Set.range (fun g : WithConv (coordinateHopfAlgebra K n →ₐ[K] K) ↦
        projectiveOrbitMap (H := coordinateHopfAlgebra K n) (c.toTensorHom, (1 : K))
          (Module.isUnimodular_mk_one c.toTensorHom) (AlgHom.kernelPoint g.ofConv)) :=
      hrng.symm ▸ ⟨hc₂, hcl⟩
    rcases hmem with ⟨p, hp⟩
    dsimp only [toProj] at hp
    have hline := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := coordinateHopfAlgebra K n)
      (c.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c.toTensorHom)
      (c₂.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c₂.toTensorHom) p 1).mp (by
        simpa only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using hp)
    simp only [basePointsRepresentation_prodTrivial, map_one, one_apply_eq_self] at hline
    obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp hline
    have hu1 : (u : K) = 1 := by simpa [Units.smul_def] using congrArg Prod.snd hu
    have hfst : basePointsRepresentation (H := coordinateHopfAlgebra K n) (TensorHom K n) p
        c.toTensorHom = c₂.toTensorHom := by
      simpa [Units.smul_def, hu1] using congrArg Prod.fst hu
    let g := pointToGeneralLinear n p
    refine ⟨g, (algStructEquivTensorHom K n).injective ?_⟩
    rw [algStructEquivTensorHom_apply, algStructEquivTensorHom_apply,
      ← basePointsRepresentation_toTensorHom g c, generalLinearToPoint_pointToGeneralLinear]
    exact hfst
  · rintro ⟨g, rfl⟩
    have hmem : toProj (conjAction g c) ∈ Set.range
        (fun p : WithConv (coordinateHopfAlgebra K n →ₐ[K] K) ↦
          projectiveOrbitMap (H := coordinateHopfAlgebra K n) (c.toTensorHom, (1 : K))
            (Module.isUnimodular_mk_one c.toTensorHom) (AlgHom.kernelPoint p.ofConv)) := by
      refine ⟨generalLinearToPoint n g, ?_⟩
      dsimp only [toProj]
      have hline := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := coordinateHopfAlgebra K n)
        (c.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c.toTensorHom)
        ((conjAction g c).toTensorHom, (1 : K))
        (Module.isUnimodular_mk_one (conjAction g c).toTensorHom)
        (generalLinearToPoint n g) 1).mpr (by
          simp [basePointsRepresentation_prodTrivial, basePointsRepresentation_toTensorHom])
      simpa only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using hline
    exact (hrng ▸ hmem).1

/-! ### 4. Locally Closed `GL_n`-Orbits -/

/-- **Locally closed orbits.** Over an algebraically closed field `K`, every `GL_n(K)`-orbit in
`AlgStruct K n` is locally closed for the Zariski topology `zariskiTopology K n`. -/
public theorem isLocallyClosed_orbit [IsAlgClosed K] (c : AlgStruct K n) :
    let _ := zariskiTopology K n
    IsLocallyClosed (orbit c) := by
  let _ := zariskiTopology K n
  rw [← preimage_range_projectiveOrbitMap c]
  exact (isLocallyClosed_range_projectiveOrbitMap (H := coordinateHopfAlgebra K n)
    (c.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c.toTensorHom)).preimage
    (continuous_toProj (K := K) (n := n))

/-! ### 5. Differentiated Action and Grunewald–O'Halloran Strict Jump -/

/-- On the standard comodule `Fin n → K`, a tangent vector to `GL_n` acts by multiplication with
its tangent matrix. -/
private lemma differential_standardComodule_apply
    (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K))
    (v : Fin n → K) :
    differential (R := K) (H := coordinateHopfAlgebra K n) (M := Fin n → K) d v =
      (tangentMatrix n d) *ᵥ v := by
  rw [differential_apply, LinearMap.tensorComponent_def]
  have h := LinearMap.congr_fun (rid_lTensor_comp_standardCoact K n
    ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K
      (coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ d.toLinearMap)) v
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply] at h
  rw [standardComodule_coact]
  refine h.trans ?_
  congr 1; ext i j; rw [tangentMatrix_apply]; rfl

/-- Differentiated `𝔤𝔩_n`-action on `c.toTensorHom` evaluated on a pure tensor `x ⊗ y`:
`(d • c.toTensorHom)(x ⊗ y) = X(c(x, y)) - c(X x, y) - c(x, X y)` where `X = tangentMatrix n d`.
-/
private lemma differential_toTensorHom_tmul
    (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K))
    (c : AlgStruct K n) (x y : Fin n → K) :
    differential (R := K) (H := coordinateHopfAlgebra K n) (M := TensorHom K n)
        d c.toTensorHom (x ⊗ₜ[K] y) =
      (tangentMatrix n d) *ᵥ c.toBilinMap x y -
        c.toBilinMap ((tangentMatrix n d) *ᵥ x) y -
        c.toBilinMap x ((tangentMatrix n d) *ᵥ y) := by
  rw [differential_linearHom_apply, differential_tensor_tmul, map_add,
    AlgStruct.toTensorHom_tmul, AlgStruct.toTensorHom_tmul, AlgStruct.toTensorHom_tmul,
    differential_standardComodule_apply, differential_standardComodule_apply,
    differential_standardComodule_apply, sub_add_eq_sub_sub]

/-- The kernel of the differentiated `𝔤𝔩_n`-action on `c.toTensorHom` is linearly equivalent to
`TauCeti.derivationLieAlgebra K c.Alg`. -/
private noncomputable def kerDifferentialEquivDerivationLieAlgebra (c : AlgStruct K n) :
    LinearMap.ker ((differential (R := K) (H := coordinateHopfAlgebra K n)
      (M := TensorHom K n)).toLinearMap.flip c.toTensorHom) ≃ₗ[K]
      TauCeti.derivationLieAlgebra K c.Alg := by
  let eAll :
      Derivation K (coordinateHopfAlgebra K n)
          (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K) ≃ₗ[K]
        Module.End K c.Alg :=
    (tangentLinearEquivMatrix n).trans
      ((Matrix.toLin').trans (LinearMap.toBilinAlg c.toBilinMap).conj)
  have hsymm (z : c.Alg) : (LinearMap.toBilinAlg c.toBilinMap).symm z = z.val :=
    LinearMap.ofBilinAlg_apply z
  have hmem (d : Derivation K (coordinateHopfAlgebra K n)
      (TauCeti.Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) :
      d ∈ LinearMap.ker ((differential (R := K) (H := coordinateHopfAlgebra K n)
          (M := TensorHom K n)).toLinearMap.flip c.toTensorHom) ↔
        eAll d ∈ TauCeti.derivationLieAlgebra K c.Alg := by
    rw [LinearMap.mem_ker, LinearMap.flip_apply, LieHom.coe_toLinearMap,
      TauCeti.mem_derivationLieAlgebra]
    constructor
    · intro hd x y
      have h0 := LinearMap.congr_fun hd (x.val ⊗ₜ[K] y.val)
      rw [differential_toTensorHom_tmul, LinearMap.zero_apply, sub_sub, sub_eq_zero] at h0
      ext k
      simpa [eAll, hsymm, LinearMap.BilinAlg.mul_val] using congrFun h0 k
    · intro hD
      apply TensorProduct.ext'
      intro x y
      rw [differential_toTensorHom_tmul, LinearMap.zero_apply, sub_sub, sub_eq_zero]
      have hxy := congrArg LinearMap.BilinAlg.val
        (hD (LinearMap.toBilinAlg c.toBilinMap x) (LinearMap.toBilinAlg c.toBilinMap y))
      simpa [eAll, hsymm, LinearMap.BilinAlg.mul_val] using hxy
  exact
    { toFun := fun d ↦ ⟨eAll d.val, (hmem d.val).mp d.property⟩
      invFun := fun D ↦ ⟨eAll.symm D.val, (hmem (eAll.symm D.val)).mpr (by simp)⟩
      left_inv := fun d ↦ Subtype.ext (eAll.symm_apply_apply d.val)
      right_inv := fun D ↦ Subtype.ext (eAll.apply_symm_apply D.val)
      map_add' := fun d₁ d₂ ↦ Subtype.ext (map_add eAll d₁.val d₂.val)
      map_smul' := fun r d ↦ Subtype.ext (map_smul eAll r d.val) }

/-- **Grunewald–O'Halloran strict derivation-dimension jump.** Over an algebraically closed field
of characteristic zero, if `c₁` properly degenerates to `c₂` (i.e., `c₂` lies in the Zariski
closure of `orbit c₁` and `c₁` is not isomorphic to `c₂`), then the derivation Lie algebra of
`c₂.Alg` has strictly larger dimension than that of `c₁.Alg`. -/
public theorem finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit
    [IsAlgClosed K] [CharZero K] {c₁ c₂ : AlgStruct K n}
    (hdeg : c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁))
    (hiso : ¬ Isomorphic c₁ c₂) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg) <
      Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) := by
  have hbound : toProj c₂ ∈
      closure (Set.range (projectiveOrbitMap (H := coordinateHopfAlgebra K n)
        (c₁.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c₁.toTensorHom))) \
      Set.range (projectiveOrbitMap (H := coordinateHopfAlgebra K n)
        (c₁.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c₁.toTensorHom)) := by
    refine ⟨?_, fun hmem ↦ hiso ((preimage_range_projectiveOrbitMap c₁).subset hmem)⟩
    let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
    have hc₂ : c₂ ∈ closure (orbit c₁) := by rwa [closure_zariskiTopology_eq]
    have himg : toProj '' orbit c₁ ⊆ Set.range (projectiveOrbitMap (H := coordinateHopfAlgebra K n)
        (c₁.toTensorHom, (1 : K)) (Module.isUnimodular_mk_one c₁.toTensorHom)) :=
      Set.image_subset_iff.mpr (preimage_range_projectiveOrbitMap c₁).ge
    exact closure_mono himg
      (image_closure_subset_closure_image (continuous_toProj (K := K) (n := n)) ⟨c₂, hc₂, rfl⟩)
  have hdim := topologicalKrullDim_range_projectiveOrbitMap_lt (H := coordinateHopfAlgebra K n)
    (Module.isUnimodular_mk_one c₁.toTensorHom)
    (Module.isUnimodular_mk_one c₂.toTensorHom) hbound
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range,
    topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range] at hdim
  norm_cast at hdim
  let f (c : AlgStruct K n) :=
    (differential (R := K) (H := coordinateHopfAlgebra K n)
      (M := TensorHom K n)).toLinearMap.flip c.toTensorHom
  have hdim' : Module.finrank K (LinearMap.range (f c₂)) <
      Module.finrank K (LinearMap.range (f c₁)) := hdim
  have h1 := LinearMap.finrank_range_add_finrank_ker (f c₁)
  have h2 := LinearMap.finrank_range_add_finrank_ker (f c₂)
  rw [(kerDifferentialEquivDerivationLieAlgebra c₁).finrank_eq] at h1
  rw [(kerDifferentialEquivDerivationLieAlgebra c₂).finrank_eq] at h2
  omega

/-- Over an algebraically closed field of characteristic zero, if `c₂` attains the minimum
derivation dimension in a subset `V ⊆ AlgStruct K n`, then any `c₁ ∈ V` degenerating to `c₂` is
already isomorphic to `c₂`. -/
public theorem isomorphic_of_mem_zariskiClosure_orbit_of_min_derivation
    [IsAlgClosed K] [CharZero K] {V : Set (AlgStruct K n)} {c₁ c₂ : AlgStruct K n}
    (hc₁ : c₁ ∈ V)
    (hmin : ∀ c ∈ V, Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) ≤
      Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg))
    (hdeg : c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)) :
    Isomorphic c₁ c₂ := by
  by_contra hiso
  exact (hmin c₁ hc₁).not_gt
    (finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit hdeg hiso)

end ComoduleModel

/-! ### 6. Concrete Non-Vacuity Witnesses -/

public section

section Witnesses

/-- Over any infinite field `K`, every structure constant tensor `c : AlgStruct K n` degenerates
to the zero (abelian) multiplication `0 : AlgStruct K n`. -/
theorem zero_mem_zariskiClosure_orbit {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (c : AlgStruct K n) :
    (0 : AlgStruct K n) ∈ MvPolynomial.zariskiClosure K (orbit c) := by
  rw [MvPolynomial.zariskiClosure_apply]
  refine MvPolynomial.mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem (v := c) fun t ht ↦ ?_
  rw [zero_add, mem_orbit_iff]
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨t⁻¹ • (1 : Matrix (Fin n) (Fin n) K), t • (1 : Matrix (Fin n) (Fin n) K),
      by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ ht, one_smul],
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ ht, one_smul]⟩
  refine ⟨g, (algStructEquivBilinMap K n).injective ?_⟩
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  simp only [algStructEquivBilinMap_apply, conjAction_toBilinMap, map_smul]
  have hg (v : Fin n → K) : g.val *ᵥ v = t⁻¹ • v := by simp [g, Matrix.smul_mulVec]
  have hgi (v : Fin n → K) : (g⁻¹).val *ᵥ v = t • v := by simp [g, Matrix.smul_mulVec]
  rw [hg, hgi, hgi, map_smul, LinearMap.smul_apply, map_smul, smul_smul,
    inv_mul_cancel₀ ht, one_smul]

/-- Concrete non-vacuity witness of the Grunewald–O'Halloran strict derivation-dimension jump:
over any algebraically closed field `K` of characteristic zero, the 3-dimensional Heisenberg Lie
algebra has strictly smaller derivation dimension than the 3-dimensional abelian algebra. -/
theorem finrank_derivationLieAlgebra_heisenbergStruct_lt_zero
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Module.finrank K (TauCeti.derivationLieAlgebra K (heisenbergStruct K).Alg) <
      Module.finrank K (TauCeti.derivationLieAlgebra K (0 : AlgStruct K 3).Alg) :=
  finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit
    (zero_mem_zariskiClosure_orbit (heisenbergStruct K))
    (heisenbergStruct_not_mem_nilpotent_one K).2

end Witnesses

end

end AlgebraVariety
