module

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Three
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Three-Dimensional Euclidean Clifford Algebra and Vector--Bivector Duality

General Clifford commutator product, pure bivectors, Euler's exponential formula in complete real
normed algebras, and Euclidean 3D Clifford algebra `Cl(3, 0)` duality theory on
`EuclideanSpace ℝ (Fin 3)` and `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`.

All proofs use only standard Lean axioms.

## References

* Alastair L Gregory, Anurag Agarwal, Joan Lasenby, *Using geometric algebra to represent
  curvature in shell theory with applications to Starling resistors*, arXiv:1710.11542 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

universe u v

namespace CliffordAlgebra

section GeneralCommutatorAndPureBivector

variable {R : Type u} {A : Type v} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

/-- Half-normalized commutator product `⅟ (2 : R) • (x * y - y * x)` in an `R`-algebra `A`. -/
def commutatorProd (x y : A) : A := (⅟ (2 : R)) • (x * y - y * x)

theorem commutatorProd_def (x y : A) :
    commutatorProd (R := R) x y = (⅟ (2 : R)) • (x * y - y * x) := by rw [commutatorProd]

@[simp] theorem commutatorProd_self (x : A) : commutatorProd (R := R) x x = 0 := by
  rw [commutatorProd_def, sub_self, smul_zero]

theorem commutatorProd_anticomm (x y : A) :
    commutatorProd (R := R) x y = -commutatorProd (R := R) y x := by
  rw [commutatorProd_def, commutatorProd_def, ← smul_neg, neg_sub]

theorem commutatorProd_add_left (x y z : A) : commutatorProd (R := R) (x + y) z =
    commutatorProd (R := R) x z + commutatorProd (R := R) y z := by
  rw [commutatorProd_def, commutatorProd_def, commutatorProd_def, ← smul_add]; congr 1; noncomm_ring

theorem commutatorProd_add_right (x y z : A) : commutatorProd (R := R) x (y + z) =
    commutatorProd (R := R) x y + commutatorProd (R := R) x z := by
  rw [commutatorProd_def, commutatorProd_def, commutatorProd_def, ← smul_add]; congr 1; noncomm_ring

theorem commutatorProd_smul_left (r : R) (x y : A) :
    commutatorProd (R := R) (r • x) y = r • commutatorProd (R := R) x y := by
  rw [commutatorProd_def, commutatorProd_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]

theorem commutatorProd_smul_right (r : R) (x y : A) :
    commutatorProd (R := R) x (r • y) = r • commutatorProd (R := R) x y := by
  rw [commutatorProd_def, commutatorProd_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]

@[simp] theorem commutatorProd_zero_left (y : A) : commutatorProd (R := R) 0 y = 0 := by
  rw [commutatorProd_def]; simp

@[simp] theorem commutatorProd_zero_right (x : A) : commutatorProd (R := R) x 0 = 0 := by
  rw [commutatorProd_def]; simp
end GeneralCommutatorAndPureBivector
section PureBivectorsAndExponential
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
/-- Predicate characterizing pure bivectors (grade-2 elements) in `CliffordAlgebra Q` as the range
of the exterior-square bivector map `CliffordAlgebra.bivectorExterior Q`. -/
@[expose] def IsPureBivector (Q : QuadraticForm R M) [Invertible (2 : R)]
    (B : CliffordAlgebra Q) : Prop :=
  B ∈ LinearMap.range (CliffordAlgebra.bivectorExterior Q)

@[simp] theorem isPureBivector_iff (Q : QuadraticForm R M) [Invertible (2 : R)]
    (B : CliffordAlgebra Q) :
    IsPureBivector Q B ↔ B ∈ LinearMap.range (CliffordAlgebra.bivectorExterior Q) := Iff.rfl

theorem isPureBivector_zero (Q : QuadraticForm R M) [Invertible (2 : R)] :
    IsPureBivector Q 0 :=
  Submodule.zero_mem _

theorem IsPureBivector.add {Q : QuadraticForm R M} [Invertible (2 : R)] {A B : CliffordAlgebra Q}
    (hA : IsPureBivector Q A) (hB : IsPureBivector Q B) : IsPureBivector Q (A + B) :=
  Submodule.add_mem _ hA hB

theorem IsPureBivector.sub {Q : QuadraticForm R M} [Invertible (2 : R)] {A B : CliffordAlgebra Q}
    (hA : IsPureBivector Q A) (hB : IsPureBivector Q B) : IsPureBivector Q (A - B) :=
  Submodule.sub_mem _ hA hB

theorem IsPureBivector.smul {Q : QuadraticForm R M} [Invertible (2 : R)] {B : CliffordAlgebra Q}
    (r : R) (hB : IsPureBivector Q B) : IsPureBivector Q (r • B) :=
  Submodule.smul_mem _ r hB

theorem IsPureBivector.neg {Q : QuadraticForm R M} [Invertible (2 : R)] {B : CliffordAlgebra Q}
    (hB : IsPureBivector Q B) : IsPureBivector Q (-B) :=
  Submodule.neg_mem _ hB

theorem isPureBivector_bivector (Q : QuadraticForm R M) [Invertible (2 : R)] (a b : M) :
    IsPureBivector Q (CliffordAlgebra.bivector Q a b) :=
  ⟨exteriorPower.ιMulti R 2 ![a, b], CliffordAlgebra.bivectorExterior_apply_ιMulti Q a b⟩

private def evenAntiReverseSubmodule (Q : QuadraticForm R M) :
    Submodule R (CliffordAlgebra Q) where
  carrier := {B | B ∈ CliffordAlgebra.even Q ∧ CliffordAlgebra.reverse B = -B}
  add_mem' hA hB := ⟨Subalgebra.add_mem _ hA.1 hB.1, by simp [map_add, hA.2, hB.2]; abel⟩
  zero_mem' := ⟨Subalgebra.zero_mem _, by simp⟩
  smul_mem' r _ hB := ⟨Subalgebra.smul_mem _ hB.1 r, by simp [map_smul, hB.2]⟩

private theorem mem_evenAntiReverseSubmodule_of_isPureBivector {Q : QuadraticForm R M}
    [Invertible (2 : R)] {B : CliffordAlgebra Q} (hB : IsPureBivector Q B) :
    B ∈ evenAntiReverseSubmodule Q := by
  refine CliffordAlgebra.bivectorExterior_range_le_of_bivector_mem Q
    (evenAntiReverseSubmodule Q) (fun a b ↦ ⟨?_, CliffordAlgebra.reverse_bivector Q a b⟩) hB
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  exact CliffordAlgebra.bivector_mem_evenOdd_zero Q a b

theorem IsPureBivector.mem_even {Q : QuadraticForm R M} [Invertible (2 : R)]
    {B : CliffordAlgebra Q} (hB : IsPureBivector Q B) : B ∈ CliffordAlgebra.even Q :=
  (mem_evenAntiReverseSubmodule_of_isPureBivector hB).1

theorem IsPureBivector.reverse_eq_neg {Q : QuadraticForm R M} [Invertible (2 : R)]
    {B : CliffordAlgebra Q} (hB : IsPureBivector Q B) : CliffordAlgebra.reverse B = -B :=
  (mem_evenAntiReverseSubmodule_of_isPureBivector hB).2

/-- Euler exponential formula `exp (t • J) = cos t • 1 + sin t • J` in any complete real normed
algebra whenever `J * J = -1`. -/
theorem exp_smul_of_sq_eq_neg_one {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (J : A) (hJ : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) = (Real.cos t) • (1 : A) + (Real.sin t) • J := by
  let g : ℝ → A := fun s ↦ (Real.cos s) • (1 : A) + (Real.sin s) • J
  let gNeg : ℝ → A := fun s ↦ (Real.cos s) • (1 : A) - (Real.sin s) • J
  let e : ℝ → A := fun s ↦ NormedSpace.exp (s • J)
  have hgNeg : ∀ s : ℝ, HasDerivAt gNeg (-(gNeg s * J)) s := fun s ↦ by
    have hd := ((Real.hasDerivAt_cos s).smul_const (1 : A)).sub
      ((Real.hasDerivAt_sin s).smul_const J)
    rwa [show (-Real.sin s) • (1 : A) - (Real.cos s) • J = -(gNeg s * J) by
      simp only [gNeg, sub_mul, smul_mul_assoc, one_mul, hJ, smul_neg, sub_neg_eq_add]; module]
      at hd
  have he : ∀ s : ℝ, HasDerivAt e (J * e s) s := fun s ↦ by
    simpa [e] using hasDerivAt_exp_smul_const' J s
  have hh : ∀ s : ℝ, HasDerivAt (fun r ↦ gNeg r * e r) 0 s := fun s ↦ by
    have hm := ((ContinuousLinearMap.mul ℝ A).hasFDerivAt.comp_hasDerivAt s (hgNeg s)).clm_apply
      (he s)
    change HasDerivAt (fun r ↦ gNeg r * e r) (-(gNeg s * J) * e s + gNeg s * (J * e s)) s at hm
    rwa [show -(gNeg s * J) * e s + gNeg s * (J * e s) = 0 by noncomm_ring] at hm
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hh s).differentiableAt)
    (fun s ↦ (hh s).deriv) t 0
  have h0 : gNeg 0 * e 0 = 1 := by simp [gNeg, e, NormedSpace.exp_zero]
  have hmul : g t * gNeg t = 1 := by
    calc g t * gNeg t = (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : A) := by
          simp only [g, gNeg, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
            hJ, smul_neg]; module
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_smul]
  calc NormedSpace.exp (t • J) = (g t * gNeg t) * e t := by rw [hmul, one_mul]
    _ = g t * (gNeg t * e t) := by rw [mul_assoc]
    _ = g t := by rw [hconst, h0, mul_one]
end PureBivectorsAndExponential
section EuclideanThreeClifford

/-- Continuous linear inclusion of `EuclideanSpace ℝ (Fin 3)` into
`CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreeVec :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  ((CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap

theorem euclideanThreeVec_def : euclideanThreeVec =
    ((CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap := by
  rw [euclideanThreeVec]

@[simp] theorem euclideanThreeVec_apply (v : EuclideanSpace ℝ (Fin 3)) : euclideanThreeVec v =
    CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0) (WithLp.ofLp v) := by
  rw [euclideanThreeVec]; rfl

theorem euclideanThreeVec_injective : Function.Injective euclideanThreeVec := fun _ _ h ↦ by
  rw [euclideanThreeVec_apply, euclideanThreeVec_apply] at h
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    (CliffordAlgebra.ι_injective (Q := TauCeti.realCliffordForm 3 0) h)

theorem euclideanThreeVec_inj {u v : EuclideanSpace ℝ (Fin 3)} :
    euclideanThreeVec u = euclideanThreeVec v ↔ u = v := euclideanThreeVec_injective.eq_iff

theorem euclideanThreeVec_sq (v : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeVec v * euclideanThreeVec v =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 3 0)) (‖v‖ ^ 2) := by
  rw [euclideanThreeVec_apply, CliffordAlgebra.ι_sq_scalar,
    TauCeti.realCliffordForm_three_zero_apply]
  congr 1; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem euclideanThreeVec_mul_add (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeVec u * euclideanThreeVec v + euclideanThreeVec v * euclideanThreeVec u =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 3 0)) (2 * ⟪u, v⟫) := by
  have hsq := euclideanThreeVec_sq (u + v)
  have h1 : euclideanThreeVec (u + v) * euclideanThreeVec (u + v) =
      euclideanThreeVec u * euclideanThreeVec u +
        (euclideanThreeVec u * euclideanThreeVec v + euclideanThreeVec v * euclideanThreeVec u) +
        euclideanThreeVec v * euclideanThreeVec v := by rw [map_add]; noncomm_ring
  rw [h1, norm_add_sq_real u v, euclideanThreeVec_sq u, euclideanThreeVec_sq v, map_add, map_add]
    at hsq
  exact add_left_cancel (add_right_cancel hsq)

/-- Norm of the cross product of two orthonormal vectors in `EuclideanSpace ℝ (Fin 3)` is `1`. -/
theorem norm_cross3_of_orthonormal {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) : ‖EuclideanSpace.cross3 a b‖ = 1 := by
  have hsq : ‖EuclideanSpace.cross3 a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_cross3_sq, ha, hb, hab]; norm_num
  nlinarith [norm_nonneg (EuclideanSpace.cross3 a b)]

/-- Wedge bivector `a ∧ b` embedded into `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreeBivector : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  (CliffordAlgebra.bivectorBilinear (TauCeti.realCliffordForm 3 0)).compl₁₂
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

@[simp] theorem euclideanThreeBivector_apply (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeBivector a b =
      CliffordAlgebra.bivector (TauCeti.realCliffordForm 3 0) (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [euclideanThreeBivector, LinearMap.compl₁₂_apply, CliffordAlgebra.bivectorBilinear_apply]; rfl

theorem euclideanThreeBivector_def (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeBivector a b = (1 / 2 : ℝ) •
      (euclideanThreeVec a * euclideanThreeVec b - euclideanThreeVec b * euclideanThreeVec a) := by
  rw [euclideanThreeBivector_apply, CliffordAlgebra.bivector_def,
    euclideanThreeVec_apply, euclideanThreeVec_apply]
  congr 1; simp [invOf_eq_inv, one_div]

theorem euclideanThreeBivector_eq_mul_of_ortho {a b : EuclideanSpace ℝ (Fin 3)}
    (hab : ⟪a, b⟫ = 0) : euclideanThreeBivector a b =
      euclideanThreeVec a * euclideanThreeVec b := by
  rw [euclideanThreeBivector_def]
  have hm : euclideanThreeVec a * euclideanThreeVec b +
      euclideanThreeVec b * euclideanThreeVec a = 0 := by
    rw [euclideanThreeVec_mul_add, hab, mul_zero, map_zero]
  rw [eq_neg_of_add_eq_zero_right hm, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

theorem euclideanThreeBivector_swap (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeBivector b a = -euclideanThreeBivector a b := by
  rw [euclideanThreeBivector_apply,
    euclideanThreeBivector_apply]; exact CliffordAlgebra.bivector_swap _ _ _

theorem euclideanThreeBivector_self (a : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeBivector a a = 0 := by
  rw [euclideanThreeBivector_apply]; exact CliffordAlgebra.bivector_self _ _

theorem reverse_euclideanThreeBivector (a b : EuclideanSpace ℝ (Fin 3)) :
    CliffordAlgebra.reverse (euclideanThreeBivector a b) = -euclideanThreeBivector a b := by
  rw [euclideanThreeBivector_apply, CliffordAlgebra.reverse_bivector]

theorem euclideanThreeBivector_mem_even (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeBivector a b ∈ CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := by
  rw [euclideanThreeBivector_apply, ← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  exact CliffordAlgebra.bivector_mem_evenOdd_zero _ _ _

theorem isPureBivector_euclideanThreeBivector (a b : EuclideanSpace ℝ (Fin 3)) :
    IsPureBivector (TauCeti.realCliffordForm 3 0) (euclideanThreeBivector a b) := by
  rw [euclideanThreeBivector_apply]
  exact isPureBivector_bivector _ _ _

theorem commutatorProd_euclideanThreeBivector_vec (a b x : EuclideanSpace ℝ (Fin 3)) :
    commutatorProd (R := ℝ) (euclideanThreeBivector a b) (euclideanThreeVec x) =
      euclideanThreeVec (⟪b, x⟫ • a - ⟪a, x⟫ • b) := by
  have hlie := CliffordAlgebra.bivector_lie_ι (TauCeti.realCliffordForm 3 0)
    (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp x)
  have hpol : ∀ u v : EuclideanSpace ℝ (Fin 3),
      QuadraticMap.polar (TauCeti.realCliffordForm 3 0) (WithLp.ofLp u) (WithLp.ofLp v) =
        2 * ⟪u, v⟫ := fun u v ↦ by
    rw [QuadraticMap.polar, TauCeti.realCliffordForm_three_zero_apply,
      TauCeti.realCliffordForm_three_zero_apply, TauCeti.realCliffordForm_three_zero_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Pi.add_apply, dotProduct, Fin.sum_univ_three, star_trivial]; ring
  rw [commutatorProd_def, euclideanThreeBivector_apply, euclideanThreeVec_apply]
  change (⅟ (2 : ℝ)) • ⁅bivector (TauCeti.realCliffordForm 3 0) a.ofLp b.ofLp, ι _ x.ofLp⁆ = _
  rw [hlie, hpol b x, hpol a x, euclideanThreeVec_apply]
  have hsmul : (⅟ (2 : ℝ)) • ((2 * ⟪b, x⟫) • a.ofLp - (2 * ⟪a, x⟫) • b.ofLp) =
      ⟪b, x⟫ • a.ofLp - ⟪a, x⟫ • b.ofLp := by ext i; simp [invOf_eq_inv]; ring
  rw [← map_smul, hsmul]; simp [WithLp.ofLp_sub, WithLp.ofLp_smul]

theorem commutatorProd_vec_euclideanThreeBivector (a b x : EuclideanSpace ℝ (Fin 3)) :
    commutatorProd (R := ℝ) (euclideanThreeVec x) (euclideanThreeBivector a b) =
      euclideanThreeVec (⟪a, x⟫ • b - ⟪b, x⟫ • a) := by
  rw [commutatorProd_anticomm, commutatorProd_euclideanThreeBivector_vec, ← map_neg, neg_sub]

/-- Standard orthonormal basis vector `e_i` of `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanThreeBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

theorem euclideanThreeBasisVec_def (i : Fin 3) :
    euclideanThreeBasisVec i = WithLp.toLp 2 (Pi.single i 1) := by
  rw [euclideanThreeBasisVec, EuclideanSpace.basisFun_apply]; rfl

@[simp] theorem euclideanThreeBasisVec_apply (i j : Fin 3) :
    euclideanThreeBasisVec i j = if j = i then 1 else 0 := by simp [euclideanThreeBasisVec_def]

theorem euclideanThreeBasisVec_inner (i j : Fin 3) :
    ⟪euclideanThreeBasisVec i, euclideanThreeBasisVec j⟫ = if i = j then 1 else 0 := by
  simp only [euclideanThreeBasisVec_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

theorem euclideanThreeBasisVec_inner_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪euclideanThreeBasisVec i, euclideanThreeBasisVec j⟫ = 0 := by
  rw [euclideanThreeBasisVec_inner, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]

theorem euclideanThreeBasisVec_norm (i : Fin 3) : ‖euclideanThreeBasisVec i‖ = 1 := by
  have hsq : ‖euclideanThreeBasisVec i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, euclideanThreeBasisVec_inner,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  nlinarith [norm_nonneg (euclideanThreeBasisVec i)]

/-- Basis bivector `e₁ ∧ e₂` in `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreeB12 : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  euclideanThreeBivector (euclideanThreeBasisVec 1) (euclideanThreeBasisVec 2)

/-- Basis bivector `e₂ ∧ e₀` in `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreeB20 : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  euclideanThreeBivector (euclideanThreeBasisVec 2) (euclideanThreeBasisVec 0)

/-- Basis bivector `e₀ ∧ e₁` in `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreeB01 : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  euclideanThreeBivector (euclideanThreeBasisVec 0) (euclideanThreeBasisVec 1)

theorem euclideanThreeB12_def : euclideanThreeB12 =
    euclideanThreeBivector (euclideanThreeBasisVec 1) (euclideanThreeBasisVec 2) := by
  rw [euclideanThreeB12]

theorem euclideanThreeB20_def : euclideanThreeB20 =
    euclideanThreeBivector (euclideanThreeBasisVec 2) (euclideanThreeBasisVec 0) := by
  rw [euclideanThreeB20]

theorem euclideanThreeB01_def : euclideanThreeB01 =
    euclideanThreeBivector (euclideanThreeBasisVec 0) (euclideanThreeBasisVec 1) := by
  rw [euclideanThreeB01]

theorem euclideanThreeB12_eq : euclideanThreeB12 =
    euclideanThreeVec (euclideanThreeBasisVec 1) * euclideanThreeVec (euclideanThreeBasisVec 2) :=
  euclideanThreeBivector_eq_mul_of_ortho (euclideanThreeBasisVec_inner_ne (by decide))

theorem euclideanThreeB20_eq : euclideanThreeB20 =
    euclideanThreeVec (euclideanThreeBasisVec 2) * euclideanThreeVec (euclideanThreeBasisVec 0) :=
  euclideanThreeBivector_eq_mul_of_ortho (euclideanThreeBasisVec_inner_ne (by decide))

theorem euclideanThreeB01_eq : euclideanThreeB01 =
    euclideanThreeVec (euclideanThreeBasisVec 0) * euclideanThreeVec (euclideanThreeBasisVec 1) :=
  euclideanThreeBivector_eq_mul_of_ortho (euclideanThreeBasisVec_inner_ne (by decide))

private lemma ι_euclideanThreeBasisVec_sq (i : Fin 3) :
    euclideanThreeVec (euclideanThreeBasisVec i) *
      euclideanThreeVec (euclideanThreeBasisVec i) = 1 := by
  rw [euclideanThreeVec_sq, euclideanThreeBasisVec_norm, one_pow, map_one]

private lemma ι_euclideanThreeBasisVec_anticomm {i j : Fin 3} (hij : i ≠ j) :
    euclideanThreeVec (euclideanThreeBasisVec j) * euclideanThreeVec (euclideanThreeBasisVec i) =
      -(euclideanThreeVec (euclideanThreeBasisVec i) *
        euclideanThreeVec (euclideanThreeBasisVec j)) := by
  have h := euclideanThreeVec_mul_add (euclideanThreeBasisVec i) (euclideanThreeBasisVec j)
  rw [euclideanThreeBasisVec_inner_ne hij, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma even_euclideanThreeBivector_basis {i j : Fin 3} (hij : i ≠ j) :
    (⟨euclideanThreeBivector (euclideanThreeBasisVec i) (euclideanThreeBasisVec j),
        euclideanThreeBivector_mem_even _ _⟩ :
          CliffordAlgebra.even (TauCeti.realCliffordForm 3 0)) =
      (CliffordAlgebra.even.ι (TauCeti.realCliffordForm 3 0)).bilin
        (Pi.single i 1) (Pi.single j 1) := by
  apply Subtype.ext
  change euclideanThreeBivector (euclideanThreeBasisVec i) (euclideanThreeBasisVec j) =
    ι (TauCeti.realCliffordForm 3 0) (Pi.single i 1) *
      ι (TauCeti.realCliffordForm 3 0) (Pi.single j 1)
  rw [euclideanThreeBivector_eq_mul_of_ortho (euclideanThreeBasisVec_inner_ne hij)]
  simp [euclideanThreeVec_apply, euclideanThreeBasisVec_def]

private lemma even_combo_toQuaternion (a₀ a₁ a₂ a₃ : ℝ) :
    TauCeti.realCliffordThreeZeroEvenEquivQuaternion
        (a₀ • 1 + a₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
          a₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
          a₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩) =
      (⟨a₀, -a₁, a₂, -a₃⟩ : Quaternion ℝ) := by
  simp only [euclideanThreeB12_def, euclideanThreeB20_def, euclideanThreeB01_def,
    map_add, map_smul, map_one, even_euclideanThreeBivector_basis (by decide : (1 : Fin 3) ≠ 2),
    even_euclideanThreeBivector_basis (by decide : (2 : Fin 3) ≠ 0),
    even_euclideanThreeBivector_basis (by decide : (0 : Fin 3) ≠ 1),
    TauCeti.realCliffordThreeZeroEvenEquivQuaternion_ι_single_one_two,
    TauCeti.realCliffordThreeZeroEvenEquivQuaternion_ι_single_two_zero,
    TauCeti.realCliffordThreeZeroEvenEquivQuaternion_ι_single_zero_one]
  ext <;> simp

private lemma even_antiReverse_eq_sum {B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)}
    (hEven : B ∈ CliffordAlgebra.even (TauCeti.realCliffordForm 3 0))
    (hRev : CliffordAlgebra.reverse B = -B) : ∃ c₀ c₁ c₂ : ℝ, B =
    c₀ • euclideanThreeB12 + c₁ • euclideanThreeB20 + c₂ • euclideanThreeB01 := by
  let Be : CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := ⟨B, hEven⟩
  let q := TauCeti.realCliffordThreeZeroEvenEquivQuaternion Be
  have hrev : CliffordAlgebra.reverseEven (TauCeti.realCliffordForm 3 0) Be = -Be :=
    Subtype.ext (by rw [CliffordAlgebra.coe_reverseEven_apply]; exact hRev)
  have hre : q.re = 0 := by
    have hstar : star q = -q := by
      dsimp [q]; rw [← TauCeti.realCliffordThreeZeroEvenEquivQuaternion_reverseEven, hrev, map_neg]
    have h0 := congrArg QuaternionAlgebra.re hstar; simp at h0; linarith
  refine ⟨q.imJ, -q.imI, -q.imK, ?_⟩
  have heq : Be =
    (0 : ℝ) • 1 + (-q.imI) • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
      q.imJ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
      (-q.imK) • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩ := by
    apply TauCeti.realCliffordThreeZeroEvenEquivQuaternion.injective
    rw [even_combo_toQuaternion]; change q = _; ext <;> simp [hre]
  have hv : B = (-q.imI) • euclideanThreeB20 + q.imJ • euclideanThreeB12 +
      (-q.imK) • euclideanThreeB01 := by
    simpa only [Be, Subalgebra.coe_add, Subalgebra.coe_smul, zero_smul, zero_add] using
      congrArg Subtype.val heq
  rw [hv]; abel

private lemma isPureBivector_eq_sum {B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)}
    (hB : IsPureBivector (TauCeti.realCliffordForm 3 0) B) : ∃ c₀ c₁ c₂ : ℝ, B =
    c₀ • euclideanThreeB12 + c₁ • euclideanThreeB20 + c₂ • euclideanThreeB01 :=
  even_antiReverse_eq_sum hB.mem_even hB.reverse_eq_neg

/-- In `Cl(3, 0)`, an element is a pure bivector if and only if it is even and anti-reversed. -/
theorem isPureBivector_realCliffordForm_three_zero_iff
    (B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) :
    IsPureBivector (TauCeti.realCliffordForm 3 0) B ↔
      B ∈ CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) ∧
        CliffordAlgebra.reverse B = -B := by
  refine ⟨fun hB ↦ ⟨hB.mem_even, hB.reverse_eq_neg⟩, fun ⟨hEven, hRev⟩ ↦ ?_⟩
  obtain ⟨c₀, c₁, c₂, rfl⟩ := even_antiReverse_eq_sum hEven hRev
  exact (((isPureBivector_euclideanThreeBivector _ _).smul c₀).add
    ((isPureBivector_euclideanThreeBivector _ _).smul c₁)).add
    ((isPureBivector_euclideanThreeBivector _ _).smul c₂)

/-- Inner contraction `x · B` of a vector `x : EuclideanSpace ℝ (Fin 3)` with a Clifford element
`B`, extracted as a vector in `EuclideanSpace ℝ (Fin 3)` via `CliffordAlgebra.ιInv`. -/
def euclideanThreeVecDotBivector (x : EuclideanSpace ℝ (Fin 3))
    (B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0)
    (commutatorProd (R := ℝ) (euclideanThreeVec x) B))

theorem euclideanThreeVecDotBivector_def (x : EuclideanSpace ℝ (Fin 3))
    (B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) : euclideanThreeVecDotBivector x B =
    WithLp.toLp 2 (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0)
      (commutatorProd (R := ℝ) (euclideanThreeVec x) B)) := by rw [euclideanThreeVecDotBivector]

theorem commutatorProd_euclideanThreeVec_mem_range_of_isPureBivector
    (x : EuclideanSpace ℝ (Fin 3)) {B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)}
    (hB : IsPureBivector (TauCeti.realCliffordForm 3 0) B) :
    commutatorProd (R := ℝ) (euclideanThreeVec x) B ∈
      LinearMap.range (ι (TauCeti.realCliffordForm 3 0)) := by
  obtain ⟨c₀, c₁, c₂, rfl⟩ := isPureBivector_eq_sum hB
  simp only [euclideanThreeB12_def, euclideanThreeB20_def, euclideanThreeB01_def,
    commutatorProd_add_right, commutatorProd_smul_right,
    commutatorProd_vec_euclideanThreeBivector]
  simp only [euclideanThreeVec_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;> exact Submodule.smul_mem _ _ ⟨_,
    rfl⟩

theorem euclideanThreeVec_dotBivector (x : EuclideanSpace ℝ (Fin 3))
    {B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)}
    (hB : IsPureBivector (TauCeti.realCliffordForm 3 0) B) :
    euclideanThreeVec (euclideanThreeVecDotBivector x B) =
      commutatorProd (R := ℝ) (euclideanThreeVec x) B := by
  rw [euclideanThreeVecDotBivector_def, euclideanThreeVec_apply, WithLp.ofLp_toLp]
  exact CliffordAlgebra.ι_ιInv_of_mem (TauCeti.realCliffordForm 3 0)
    (commutatorProd_euclideanThreeVec_mem_range_of_isPureBivector x hB)

theorem euclideanThreeVecDotBivector_bivector (x a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeVecDotBivector x (euclideanThreeBivector a b) = ⟪a, x⟫ • b - ⟪b, x⟫ • a := by
  apply euclideanThreeVec_injective
  rw [euclideanThreeVec_dotBivector x (isPureBivector_euclideanThreeBivector a b),
    commutatorProd_vec_euclideanThreeBivector]

@[simp] theorem euclideanThreeVecDotBivector_zero (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeVecDotBivector x 0 = 0 := by simp [euclideanThreeVecDotBivector_def]

theorem euclideanThreeVecDotBivector_add (x : EuclideanSpace ℝ (Fin 3))
    (A B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) : euclideanThreeVecDotBivector x (A +
      B) =
    euclideanThreeVecDotBivector x A + euclideanThreeVecDotBivector x B := by
  ext i; simp [euclideanThreeVecDotBivector_def, commutatorProd_add_right, map_add]

theorem euclideanThreeVecDotBivector_smul (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) :
    euclideanThreeVecDotBivector x (r • B) = r • euclideanThreeVecDotBivector x B := by
  ext i; simp [euclideanThreeVecDotBivector_def, commutatorProd_smul_right, map_smul]

theorem inner_euclideanThreeVecDotBivector_self (x : EuclideanSpace ℝ (Fin 3))
    {B : CliffordAlgebra (TauCeti.realCliffordForm 3 0)}
    (hB : IsPureBivector (TauCeti.realCliffordForm 3 0) B) :
    ⟪x, euclideanThreeVecDotBivector x B⟫ = 0 := by
  obtain ⟨c₀, c₁, c₂, rfl⟩ := isPureBivector_eq_sum hB
  simp only [euclideanThreeB12_def, euclideanThreeB20_def, euclideanThreeB01_def,
    euclideanThreeVecDotBivector_add, euclideanThreeVecDotBivector_smul,
    euclideanThreeVecDotBivector_bivector, inner_add_right, real_inner_smul_right, inner_sub_right]
  rw [real_inner_comm (euclideanThreeBasisVec 1) x, real_inner_comm (euclideanThreeBasisVec 2) x,
    real_inner_comm (euclideanThreeBasisVec 0) x]; ring

/-- Unit pseudoscalar `I₃ = e₀ e₁ e₂` in `CliffordAlgebra (TauCeti.realCliffordForm 3 0)`. -/
def euclideanThreePseudoscalar : CliffordAlgebra (TauCeti.realCliffordForm 3 0) :=
  ([Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1].map
    (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0))).prod

theorem euclideanThreePseudoscalar_def : euclideanThreePseudoscalar =
    ([Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1].map
      (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0))).prod := by
  rw [euclideanThreePseudoscalar]

private lemma basis_list_pairwise_isOrtho :
    ([Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1]).Pairwise
      (TauCeti.realCliffordForm 3 0).IsOrtho := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const]
  exact ⟨⟨TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1,
    TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1⟩,
    TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1⟩

theorem euclideanThreePseudoscalar_sq :
    euclideanThreePseudoscalar * euclideanThreePseudoscalar = -1 := by
  rw [euclideanThreePseudoscalar_def,
    CliffordAlgebra.prod_map_ι_sq_scalar basis_list_pairwise_isOrtho]
  norm_num [TauCeti.realCliffordForm_zero_single_one]

theorem euclideanThreePseudoscalar_mem_center : euclideanThreePseudoscalar ∈
    Subalgebra.center ℝ (CliffordAlgebra (TauCeti.realCliffordForm 3 0)) := by
  rw [euclideanThreePseudoscalar_def]
  refine CliffordAlgebra.prod_map_ι_mem_center_of_odd_length basis_list_pairwise_isOrtho
    (by decide) ?_
  rw [eq_top_iff]; intro v _
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hv]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem commute_euclideanThreePseudoscalar (x : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) :
    Commute x euclideanThreePseudoscalar :=
  Subalgebra.mem_center_iff.mp euclideanThreePseudoscalar_mem_center x

/-- Clifford duality relating the Euclidean 3D cross product to the wedge bivector:
`ι (a × b) = -I₃ (a ∧ b)`. -/
theorem euclideanThreeVec_cross3 (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeVec (EuclideanSpace.cross3 a b) =
      -euclideanThreePseudoscalar * euclideanThreeBivector a b := by
  let e0 := euclideanThreeBasisVec 0; let e1 := euclideanThreeBasisVec 1
  let e2 := euclideanThreeBasisVec 2
  let v0 := euclideanThreeVec e0; let v1 := euclideanThreeVec e1; let v2 := euclideanThreeVec e2
  have ha : a = (a 0) • e0 + (a 1) • e1 + (a 2) • e2 := by ext i; fin_cases i <;> simp [e0, e1, e2]
  have hb : b = (b 0) • e0 + (b 1) • e1 + (b 2) • e2 := by ext i; fin_cases i <;> simp [e0, e1, e2]
  have hp : euclideanThreePseudoscalar = v0 * v1 * v2 := by
    simp [euclideanThreePseudoscalar_def, v0, v1, v2, euclideanThreeVec_apply, e0, e1, e2,
      euclideanThreeBasisVec_def, mul_assoc]
  have h01 := ι_euclideanThreeBasisVec_anticomm (by decide : (0 : Fin 3) ≠ 1)
  have h02 := ι_euclideanThreeBasisVec_anticomm (by decide : (0 : Fin 3) ≠ 2)
  have h12 := ι_euclideanThreeBasisVec_anticomm (by decide : (1 : Fin 3) ≠ 2)
  have hsq0 := ι_euclideanThreeBasisVec_sq 0; have hsq1 := ι_euclideanThreeBasisVec_sq 1
  have hsq2 := ι_euclideanThreeBasisVec_sq 2
  have hcross_eq : EuclideanSpace.cross3 a b = (a 1 * b 2 - a 2 * b 1) • e0 +
      (a 2 * b 0 - a 0 * b 2) • e1 + (a 0 * b 1 - a 1 * b 0) • e2 := by
    ext i; fin_cases i
    · simpa [e0, e1, e2] using EuclideanSpace.cross3_apply_zero a b
    · simpa [e0, e1, e2] using EuclideanSpace.cross3_apply_one a b
    · simpa [e0, e1, e2] using EuclideanSpace.cross3_apply_two a b
  have hbiv_eq : euclideanThreeBivector a b = (a 1 * b 2 - a 2 * b 1) • euclideanThreeB12 +
      (a 2 * b 0 - a 0 * b 2) • euclideanThreeB20 +
        (a 0 * b 1 - a 1 * b 0) • euclideanThreeB01 := by
    conv_lhs => rw [ha, hb]
    simp only [euclideanThreeB12_def, euclideanThreeB20_def, euclideanThreeB01_def, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, euclideanThreeBivector_self, smul_zero,
      add_zero, zero_add]
    rw [euclideanThreeBivector_swap e0 e1, euclideanThreeBivector_swap e1 e2,
      euclideanThreeBivector_swap e0 e2]; module
  have hm01 : -euclideanThreePseudoscalar * euclideanThreeB01 = v2 := by
    rw [euclideanThreeB01_eq, hp]
    calc -(v0 * v1 * v2) * (v0 * v1) = -(v0 * v1 * (v2 * v0) * v1) := by noncomm_ring
      _ = v0 * (v1 * v0) * (v2 * v1) := by dsimp [v0, v1, v2]; rw [h02]; noncomm_ring
      _ = (v0 * v0) * (v1 * v1) * v2 := by dsimp [v0, v1, v2]; rw [h01, h12]; noncomm_ring
      _ = v2 := by dsimp [v0, v1, v2]; rw [hsq0, hsq1]; simp
  have hm12 : -euclideanThreePseudoscalar * euclideanThreeB12 = v0 := by
    rw [euclideanThreeB12_eq, hp]
    calc -(v0 * v1 * v2) * (v1 * v2) = -(v0 * v1 * (v2 * v1) * v2) := by noncomm_ring
      _ = v0 * (v1 * v1) * (v2 * v2) := by dsimp [v0, v1, v2]; rw [h12]; noncomm_ring
      _ = v0 := by dsimp [v0, v1, v2]; rw [hsq1, hsq2]; simp
  have hm20 : -euclideanThreePseudoscalar * euclideanThreeB20 = v1 := by
    rw [euclideanThreeB20_eq, hp]
    calc -(v0 * v1 * v2) * (v2 * v0) = -(v0 * v1 * (v2 * v2) * v0) := by noncomm_ring
      _ = -(v0 * (v1 * v0)) := by dsimp [v0, v1, v2]; rw [hsq2]; noncomm_ring
      _ = (v0 * v0) * v1 := by dsimp [v0, v1, v2]; rw [h01]; noncomm_ring
      _ = v1 := by dsimp [v0, v1, v2]; rw [hsq0]; simp
  rw [hcross_eq, hbiv_eq, map_add, map_add, map_smul, map_smul, map_smul,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hm12, hm20, hm01]

/-- Vector rotation action of `spinGroup (TauCeti.realCliffordForm 3 0)` on
`EuclideanSpace ℝ (Fin 3)`, given by `v ↦ R v R~`. -/
def spinThreeAct (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans
    ((CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R).trans
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have hq := CliffordAlgebra.spinVectorAction_map_app (TauCeti.realCliffordForm 3 0) R v.ofLp
    rw [TauCeti.realCliffordForm_three_zero_apply, TauCeti.realCliffordForm_three_zero_apply] at hq
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, pow_two] using hq

theorem spinThreeAct_def (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    (spinThreeAct R).toLinearEquiv = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans
      ((CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R).trans
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm) := by rw [spinThreeAct]

@[simp] theorem spinThreeAct_apply (R : spinGroup (TauCeti.realCliffordForm 3 0))
    (v : EuclideanSpace ℝ (Fin 3)) : spinThreeAct R v =
    WithLp.toLp 2 (CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R v.ofLp) := by
  rw [spinThreeAct]; rfl

theorem euclideanThreeVec_spinThreeAct (R : spinGroup (TauCeti.realCliffordForm 3 0))
    (v : EuclideanSpace ℝ (Fin 3)) : euclideanThreeVec (spinThreeAct R v) =
    (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) * euclideanThreeVec v *
      CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) := by
  rw [spinThreeAct_apply, euclideanThreeVec_apply, WithLp.ofLp_toLp,
    CliffordAlgebra.ι_spinVectorAction_apply, ← CliffordAlgebra.reverse_eq_star_of_mem_even
      ⟨(R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)), _root_.spinGroup.mem_even R.property⟩,
    euclideanThreeVec_apply]

private lemma spinGroup_cliffordNorm_eq_one (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    CliffordAlgebra.cliffordNorm (TauCeti.realCliffordForm 3 0)
      (CliffordAlgebra.spinToLipschitz (TauCeti.realCliffordForm 3 0) R) = 1 := by
  let l := CliffordAlgebra.spinToLipschitz (TauCeti.realCliffordForm 3 0) R
  have hmem : ((l : (CliffordAlgebra (TauCeti.realCliffordForm 3 0))ˣ) :
      CliffordAlgebra (TauCeti.realCliffordForm 3 0)) ∈ spinGroup (TauCeti.realCliffordForm 3 0) :=
    (CliffordAlgebra.coe_spinToLipschitz_apply (TauCeti.realCliffordForm 3 0) R).symm ▸ R.property
  exact (CliffordAlgebra.mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one l).1 hmem |>.2

theorem spinGroup_reverse_mul_self (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) *
      (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) = 1 := by
  have h := CliffordAlgebra.reverse_mul_self_eq_algebraMap_cliffordNorm
    (Q := TauCeti.realCliffordForm 3 0)
    (CliffordAlgebra.spinToLipschitz (TauCeti.realCliffordForm 3 0) R)
  rw [CliffordAlgebra.coe_spinToLipschitz_apply, spinGroup_cliffordNorm_eq_one R] at h
  simpa using h

theorem spinGroup_self_mul_reverse (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) *
      CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) = 1 := by
  have h := CliffordAlgebra.self_mul_reverse_eq_algebraMap_cliffordNorm
    (Q := TauCeti.realCliffordForm 3 0)
    (CliffordAlgebra.spinToLipschitz (TauCeti.realCliffordForm 3 0) R)
  rw [CliffordAlgebra.coe_spinToLipschitz_apply, spinGroup_cliffordNorm_eq_one R] at h
  simpa using h

/-- Determinant of the `Spin(3)` vector rotation `spinThreeAct R` on `EuclideanSpace ℝ (Fin 3)`
equals `1`. -/
theorem det_spinThreeAct (R : spinGroup (TauCeti.realCliffordForm 3 0)) : LinearMap.det
    (spinThreeAct R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  let Q := TauCeti.realCliffordForm 3 0
  let wEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let e : Q.IsometryEquiv Q := QuadraticMap.IsometryEquiv.refl Q
  let e' : Q.IsometryEquiv Q :=
    { toLinearEquiv := CliffordAlgebra.spinVectorAction Q R
      map_app' := CliffordAlgebra.spinVectorAction_map_app Q R }
  have hdet_le := (QuadraticMap.IsometryEquiv.exists_spinVectorAction_eq_iff_det_eq_one
    (TauCeti.posDef_realCliffordForm_zero 3) e e').mp ⟨R, fun _ ↦ rfl⟩
  have hdet_spin : LinearMap.det
      (CliffordAlgebra.spinVectorAction Q R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1 := by
    have htr : (e.symm.trans e').toLinearEquiv = CliffordAlgebra.spinVectorAction Q R := by
      ext m i; rfl
    rw [htr] at hdet_le
    have hval := congrArg Units.val hdet_le; rwa [LinearEquiv.coe_det, Units.val_one] at hval
  have hconj : (spinThreeAct R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (wEquiv.symm : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (CliffordAlgebra.spinVectorAction Q R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ
        (wEquiv.symm.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ)) := by
    ext v i; simp [spinThreeAct_apply, wEquiv, Q]
  rw [hconj, LinearMap.det_conj _ wEquiv.symm]; exact hdet_spin

private lemma spinThreeAct_mul_euclideanThreeVec (R : spinGroup (TauCeti.realCliffordForm 3 0))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) *
        (euclideanThreeVec a * euclideanThreeVec b) *
        CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) =
      euclideanThreeVec (spinThreeAct R a) * euclideanThreeVec (spinThreeAct R b) := by
  let Rc : CliffordAlgebra (TauCeti.realCliffordForm 3 0) := R
  rw [euclideanThreeVec_spinThreeAct, euclideanThreeVec_spinThreeAct]
  calc Rc * (euclideanThreeVec a * euclideanThreeVec b) * CliffordAlgebra.reverse Rc
      = Rc * euclideanThreeVec a * (CliffordAlgebra.reverse Rc * Rc) * euclideanThreeVec b *
          CliffordAlgebra.reverse Rc := by rw [spinGroup_reverse_mul_self R]; noncomm_ring
    _ = (Rc * euclideanThreeVec a * CliffordAlgebra.reverse Rc) *
          (Rc * euclideanThreeVec b * CliffordAlgebra.reverse Rc) := by noncomm_ring

/-- The `Spin(3)` rotation action preserves the 3D cross product:
`R (a × b) R~ = (R a R~) × (R b R~)`. -/
theorem spinThreeAct_cross3 (R : spinGroup (TauCeti.realCliffordForm 3 0))
    (a b : EuclideanSpace ℝ (Fin 3)) : spinThreeAct R (EuclideanSpace.cross3 a b) =
    EuclideanSpace.cross3 (spinThreeAct R a) (spinThreeAct R b) := by
  apply euclideanThreeVec_injective
  rw [euclideanThreeVec_spinThreeAct, euclideanThreeVec_cross3, euclideanThreeVec_cross3,
    euclideanThreeBivector_def, euclideanThreeBivector_def]
  let Rc : CliffordAlgebra (TauCeti.realCliffordForm 3 0) := R
  have hcomm : Rc * (-euclideanThreePseudoscalar) = (-euclideanThreePseudoscalar) * Rc := by
    rw [mul_neg, neg_mul, (commute_euclideanThreePseudoscalar Rc).eq]
  calc Rc * (-euclideanThreePseudoscalar * ((1 / 2 : ℝ) •
          (euclideanThreeVec a * euclideanThreeVec b -
            euclideanThreeVec b * euclideanThreeVec a))) * CliffordAlgebra.reverse Rc
      = -euclideanThreePseudoscalar * ((1 / 2 : ℝ) •
          (Rc * (euclideanThreeVec a * euclideanThreeVec b) * CliffordAlgebra.reverse Rc -
            Rc * (euclideanThreeVec b * euclideanThreeVec a) * CliffordAlgebra.reverse Rc)) := by
        rw [← mul_assoc Rc (-euclideanThreePseudoscalar), hcomm,
          mul_assoc (-euclideanThreePseudoscalar), mul_assoc (-euclideanThreePseudoscalar),
          mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, ← mul_smul_comm]
    _ = -euclideanThreePseudoscalar * ((1 / 2 : ℝ) •
          (euclideanThreeVec (spinThreeAct R a) * euclideanThreeVec (spinThreeAct R b) -
            euclideanThreeVec (spinThreeAct R b) * euclideanThreeVec (spinThreeAct R a))) := by
        rw [spinThreeAct_mul_euclideanThreeVec R a b, spinThreeAct_mul_euclideanThreeVec R b a]

/-- Normal transformation under a `Spin(3)` rotor for orthogonal vectors `v₁ ⊥ v₂`:
`e₃ = -I₃ R v₁ v₂ R~ = R (v₁ × v₂) R~`. -/
theorem normal_cross3_spinThreeAct_eq (R : spinGroup (TauCeti.realCliffordForm 3 0))
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} (hv : ⟪v₁, v₂⟫ = 0) :
    euclideanThreeVec (EuclideanSpace.cross3 (spinThreeAct R v₁) (spinThreeAct R v₂)) =
      -euclideanThreePseudoscalar *
        ((R : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) *
          (euclideanThreeVec v₁ * euclideanThreeVec v₂) *
          CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm 3 0))) ∧
    EuclideanSpace.cross3 (spinThreeAct R v₁) (spinThreeAct R v₂) =
      spinThreeAct R (EuclideanSpace.cross3 v₁ v₂) := by
  have hR12 : ⟪spinThreeAct R v₁, spinThreeAct R v₂⟫ = 0 :=
    ((spinThreeAct R).inner_map_map v₁ v₂).trans hv
  refine ⟨?_, (spinThreeAct_cross3 R v₁ v₂).symm⟩
  rw [euclideanThreeVec_cross3, euclideanThreeBivector_eq_mul_of_ortho hR12,
    spinThreeAct_mul_euclideanThreeVec R v₁ v₂]

private lemma even_combo_mul_eq (a₁ a₂ a₃ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ)
    (hq : (⟨0, -a₁, a₂, -a₃⟩ : Quaternion ℝ) * ⟨0, -b₁, b₂, -b₃⟩ = ⟨c₀, -c₁, c₂, -c₃⟩) :
    (a₁ • euclideanThreeB20 + a₂ • euclideanThreeB12 + a₃ • euclideanThreeB01) *
        (b₁ • euclideanThreeB20 + b₂ • euclideanThreeB12 + b₃ • euclideanThreeB01) =
      c₀ • (1 : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) +
        c₁ • euclideanThreeB20 + c₂ • euclideanThreeB12 + c₃ • euclideanThreeB01 := by
  let lhs : CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := (0 : ℝ) • 1 +
    a₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
    a₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
    a₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩
  let rhs : CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := (0 : ℝ) • 1 +
    b₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
    b₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
    b₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩
  let res : CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := c₀ • 1 +
    c₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
    c₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
    c₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩
  have he : lhs * rhs = res := by
    apply TauCeti.realCliffordThreeZeroEvenEquivQuaternion.injective
    rw [map_mul, even_combo_toQuaternion, even_combo_toQuaternion, even_combo_toQuaternion, hq]
  have hv := congrArg Subtype.val he
  simpa only [lhs, rhs, res, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
    Subalgebra.coe_one, zero_smul, zero_add] using hv

theorem euclideanThreeB20_mul_euclideanThreeB01 :
    euclideanThreeB20 * euclideanThreeB01 = -euclideanThreeB12 := by
  simpa using even_combo_mul_eq 1 0 0 0 0 1 0 0 (-1) 0 (by ext <;> simp)

theorem euclideanThreeB12_mul_euclideanThreeB01 :
    euclideanThreeB12 * euclideanThreeB01 = euclideanThreeB20 := by
  simpa using even_combo_mul_eq 0 1 0 0 0 1 0 1 0 0 (by ext <;> simp)

/-- Linear independence of `{1, euclideanThreeB20, euclideanThreeB12, euclideanThreeB01}` in the
even subalgebra of `Cl(3, 0)`. -/
theorem euclideanThreeEven_basis_eq_iff (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    a₀ • (1 : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) +
        a₁ • euclideanThreeB20 + a₂ • euclideanThreeB12 + a₃ • euclideanThreeB01 =
      b₀ • (1 : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) +
        b₁ • euclideanThreeB20 + b₂ • euclideanThreeB12 + b₃ • euclideanThreeB01 →
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  intro h
  have hsub : (a₀ • 1 + a₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
        a₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
        a₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩ :
      CliffordAlgebra.even (TauCeti.realCliffordForm 3 0)) =
    (b₀ • 1 + b₁ • ⟨euclideanThreeB20, euclideanThreeBivector_mem_even _ _⟩ +
        b₂ • ⟨euclideanThreeB12, euclideanThreeBivector_mem_even _ _⟩ +
        b₃ • ⟨euclideanThreeB01, euclideanThreeBivector_mem_even _ _⟩ :
      CliffordAlgebra.even (TauCeti.realCliffordForm 3 0)) := Subtype.ext h
  have hq := congrArg TauCeti.realCliffordThreeZeroEvenEquivQuaternion hsub
  rw [even_combo_toQuaternion, even_combo_toQuaternion] at hq
  have h0 := congrArg QuaternionAlgebra.re hq; have h1 := congrArg QuaternionAlgebra.imI hq
  have h2 := congrArg QuaternionAlgebra.imJ hq; have h3 := congrArg QuaternionAlgebra.imK hq
  simp only at h0 h1 h2 h3; exact ⟨h0, by linarith, h2, by linarith⟩

/-- Any linear combination `B = c₀ e₁∧e₂ + c₁ e₂∧e₀ + c₂ e₀∧e₁` in `Cl(3, 0)` is a pure
bivector and satisfies `B * B = -(c₀² + c₁² + c₂²) • 1`. -/
theorem isPureBivector_euclideanThree_sq (c₀ c₁ c₂ : ℝ) :
    let B := c₀ • euclideanThreeB12 + c₁ • euclideanThreeB20 + c₂ • euclideanThreeB01
    IsPureBivector (TauCeti.realCliffordForm 3 0) B ∧
      B * B = -(c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) •
        (1 : CliffordAlgebra (TauCeti.realCliffordForm 3 0)) := by
  refine ⟨(((isPureBivector_euclideanThreeBivector _ _).smul c₀).add
    ((isPureBivector_euclideanThreeBivector _ _).smul c₁)).add
    ((isPureBivector_euclideanThreeBivector _ _).smul c₂), ?_⟩
  have hmul := even_combo_mul_eq c₁ c₀ c₂ c₁ c₀ c₂ (-(c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2)) 0 0 0
    (by ext <;> simp <;> ring)
  simpa only [add_assoc, add_left_comm (c₀ • euclideanThreeB12), zero_smul, add_zero, neg_smul]
    using hmul

end EuclideanThreeClifford

end CliffordAlgebra

end
