module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Signature Bilinear Forms, Pseudo-Hyperbolic Quadrics, and Isometry Invariance

This module develops the canonical signature `(s, r)` bilinear and quadratic geometry on
`(Fin s → R) × (Fin r → R)` (`s` timelike coordinates weighted `-1`, `r` spacelike coordinates
weighted `+1`), bridges to `PseudoEuclidean.signedBilinForm` and
`QuadraticForm.realSignatureForm`, scalar extension along `R →+* A`, quadric level sets
`PseudoEuclidean.hyperbolicQuadric`, isometry invariance, curve and Fréchet calculus, and
non-vacuity witnesses over `ℝ` and `ℂ`.

## Main declarations

- `PseudoEuclidean.signatureBilin`, `PseudoEuclidean.signatureBilin_apply`,
  `PseudoEuclidean.signatureBilin_comm`, `PseudoEuclidean.isSymm_signatureBilin`,
  `PseudoEuclidean.signatureBilin_inl_piSingle`, `PseudoEuclidean.signatureBilin_inr_piSingle`,
  `PseudoEuclidean.signatureBilin_inl_inr`, `PseudoEuclidean.signatureBilin_separatingLeft`,
  `PseudoEuclidean.nondegenerate_signatureBilin`
- `PseudoEuclidean.signatureQuad`, `PseudoEuclidean.signatureQuad_apply`,
  `PseudoEuclidean.signatureQuad_eq_signatureBilin_self`,
  `PseudoEuclidean.signatureQuad_eq_toQuadraticMap`,
  `PseudoEuclidean.two_mul_signatureBilin_eq_polar`, `PseudoEuclidean.signatureQuad_add`,
  `PseudoEuclidean.signatureQuad_neg`, `PseudoEuclidean.signatureQuad_smul`
- `PseudoEuclidean.splitSignedEquiv`, `PseudoEuclidean.signatureBilinIsometrySignedBilin`,
  `PseudoEuclidean.signatureQuadIsometryRealSignatureForm`,
  `PseudoEuclidean.signatureQuadEquivRealSignatureForm`,
  `PseudoEuclidean.sigPos_signatureQuad`, `PseudoEuclidean.sigNeg_signatureQuad`,
  `PseudoEuclidean.nondegenerate_signatureQuad`
- `PseudoEuclidean.algebraMapVec`, `PseudoEuclidean.algebraMapVec_injective_of_injective`,
  `PseudoEuclidean.signatureBilin_algebraMapVec`, `PseudoEuclidean.signatureQuad_algebraMapVec`,
  `PseudoEuclidean.mem_hyperbolicQuadric_algebraMapVec_iff`
- `PseudoEuclidean.hyperbolicQuadric`, `PseudoEuclidean.mem_hyperbolicQuadric_iff`,
  `PseudoEuclidean.mem_hyperbolicQuadric_smul`,
  `PseudoEuclidean.map_mem_hyperbolicQuadric_of_isometry`,
  `PseudoEuclidean.isIsometry_mem_hyperbolicQuadric`,
  `PseudoEuclidean.signatureBilin_map_eq_of_isIsometry`,
  `PseudoEuclidean.isIsometry_signatureBilin_of_signatureQuad_eq`,
  `PseudoEuclidean.mem_hyperbolicQuadric_isometryGroup_iff`,
  `PseudoEuclidean.hyperbolicQuadric_invariant_isometryGroup`,
  `PseudoEuclidean.map_mem_hyperbolicQuadric_of_isometryEquiv_iff`,
  `PseudoEuclidean.image_hyperbolicQuadric_of_isometryEquiv`,
  `PseudoEuclidean.mem_hyperbolicQuadric_iff_signedBilinForm`,
  `PseudoEuclidean.isometryGroupEquivSignedBilin`
- `PseudoEuclidean.hasDerivAt_signatureBilin`, `PseudoEuclidean.hasDerivAt_signatureQuad`,
  `PseudoEuclidean.signatureBilin_eq_zero_of_hyperbolicQuadric`,
  `PseudoEuclidean.signatureBilin_eq_zero_of_hyperbolicQuadric_forall`,
  `PseudoEuclidean.signatureBilinCLM`, `PseudoEuclidean.hasFDerivAt_signatureQuad`,
  `PseudoEuclidean.fderiv_signatureQuad`, `PseudoEuclidean.fderiv_signatureQuad_apply`,
  `PseudoEuclidean.surjective_fderiv_signatureQuad_of_ne_zero`
- `PseudoEuclidean.hyperbolicBoost11`,
  `PseudoEuclidean.exists_mem_and_not_mem_hyperbolicQuadric_real`,
  `PseudoEuclidean.exists_mem_and_not_mem_hyperbolicQuadric_complex`,
  `PseudoEuclidean.exists_isometry_ne_one_and_smul_not_mem_real`,
  `PseudoEuclidean.exists_isometry_ne_one_and_smul_not_mem_complex`,
  `PseudoEuclidean.exists_ne_zero_mem_hyperbolicQuadric_zero_real`,
  `PseudoEuclidean.exists_ne_zero_mem_hyperbolicQuadric_zero_complex`
-/

@[expose] public section

open scoped BigOperators Topology

namespace PseudoEuclidean

section SignatureForms

/-- Canonical signature `(s, r)` symmetric bilinear form on `(Fin s → R) × (Fin r → R)`,
weighting the `s` timelike coordinates by `-1` and the `r` spacelike coordinates by `+1`. -/
def signatureBilin (s r : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinForm R ((Fin s → R) × (Fin r → R)) :=
  LinearMap.mk₂ R (fun p q ↦ -(∑ i : Fin s, p.1 i * q.1 i) + ∑ j : Fin r, p.2 j * q.2 j)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]; ring)

/-- Coordinate evaluation formula for `PseudoEuclidean.signatureBilin`. -/
@[simp, grind =]
theorem signatureBilin_apply (s r : ℕ) (R : Type*) [CommRing R]
    (p q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r R p q = -(∑ i : Fin s, p.1 i * q.1 i) + ∑ j : Fin r, p.2 j * q.2 j :=
  rfl

/-- Symmetry `B p q = B q p` of `PseudoEuclidean.signatureBilin`. -/
theorem signatureBilin_comm (s r : ℕ) (R : Type*) [CommRing R]
    (p q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r R p q = signatureBilin s r R q p := by
  simp only [signatureBilin_apply]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (p.1 i) (q.1 i)
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm (p.2 j) (q.2 j)

/-- Symmetry predicate `(signatureBilin s r R).IsSymm`. -/
theorem isSymm_signatureBilin (s r : ℕ) (R : Type*) [CommRing R] :
    (signatureBilin s r R).IsSymm :=
  ⟨signatureBilin_comm s r R⟩

/-- Pairing a timelike standard basis vector `(Pi.single i 1, 0)` on the left. -/
@[grind =]
theorem signatureBilin_inl_piSingle (s r : ℕ) (R : Type*) [CommRing R] (i : Fin s)
    (q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r R (Pi.single i 1, 0) q = -q.1 i := by
  rw [signatureBilin_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairing a spacelike standard basis vector `(0, Pi.single j 1)` on the left. -/
@[grind =]
theorem signatureBilin_inr_piSingle (s r : ℕ) (R : Type*) [CommRing R] (j : Fin r)
    (q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r R (0, Pi.single j 1) q = q.2 j := by
  rw [signatureBilin_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Pairing a timelike standard basis vector `(Pi.single i 1, 0)` on the right. -/
@[grind =]
theorem signatureBilin_piSingle_inl (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) (i : Fin s) :
    signatureBilin s r R p (Pi.single i 1, 0) = -p.1 i :=
  (signatureBilin_comm s r R p _).trans (signatureBilin_inl_piSingle s r R i p)

/-- Pairing a spacelike standard basis vector `(0, Pi.single j 1)` on the right. -/
@[grind =]
theorem signatureBilin_piSingle_inr (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) (j : Fin r) :
    signatureBilin s r R p (0, Pi.single j 1) = p.2 j :=
  (signatureBilin_comm s r R p _).trans (signatureBilin_inr_piSingle s r R j p)

/-- Orthogonality between the timelike factor `(t, 0)` and the spacelike factor `(0, x)`. -/
@[grind =]
theorem signatureBilin_inl_inr (s r : ℕ) (R : Type*) [CommRing R]
    (t : Fin s → R) (x : Fin r → R) :
    signatureBilin s r R (t, 0) (0, x) = 0 := by
  simp [signatureBilin_apply]

/-- Orthogonality between the spacelike factor `(0, x)` and the timelike factor `(t, 0)`. -/
@[grind =]
theorem signatureBilin_inr_inl (s r : ℕ) (R : Type*) [CommRing R]
    (x : Fin r → R) (t : Fin s → R) :
    signatureBilin s r R (0, x) (t, 0) = 0 := by
  simp [signatureBilin_apply]

/-- Unconditional left separation of `PseudoEuclidean.signatureBilin` over any `[CommRing R]`. -/
theorem signatureBilin_separatingLeft (s r : ℕ) (R : Type*) [CommRing R] :
    (signatureBilin s r R).SeparatingLeft := by
  intro p hp
  ext i
  · have hi := hp (Pi.single i 1, 0)
    rw [signatureBilin_piSingle_inl] at hi; exact neg_eq_zero.mp hi
  · have hj := hp (0, Pi.single i 1); rw [signatureBilin_piSingle_inr] at hj; exact hj

/-- Unconditional nondegeneracy of `PseudoEuclidean.signatureBilin` over any `[CommRing R]`. -/
theorem nondegenerate_signatureBilin (s r : ℕ) (R : Type*) [CommRing R] :
    (signatureBilin s r R).Nondegenerate :=
  ⟨signatureBilin_separatingLeft s r R, fun p hp ↦
    signatureBilin_separatingLeft s r R p fun q ↦ (signatureBilin_comm s r R p q).trans (hp q)⟩

private lemma sum_add_sq {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] (a b : ι → R) :
    ∑ i : ι, (a i + b i) ^ 2 =
      (∑ i : ι, a i ^ 2) + (∑ i : ι, b i ^ 2) + 2 * ∑ i : ι, a i * b i := by
  have h : ∀ i : ι, (a i + b i) ^ 2 = a i ^ 2 + b i ^ 2 + 2 * (a i * b i) := fun i ↦ by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Canonical signature `(s, r)` quadratic form on `(Fin s → R) × (Fin r → R)`, constructed
directly without requiring `Invertible (2 : R)`. -/
def signatureQuad (s r : ℕ) (R : Type*) [CommRing R] :
    QuadraticForm R ((Fin s → R) × (Fin r → R)) where
  toFun p := -(∑ i : Fin s, p.1 i ^ 2) + ∑ j : Fin r, p.2 j ^ 2
  toFun_smul a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    ring
  exists_companion' := ⟨(2 : R) • signatureBilin s r R, fun p q ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, signatureBilin_apply, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, sum_add_sq]
    ring⟩

/-- Coordinate evaluation formula for `PseudoEuclidean.signatureQuad`. -/
@[simp, grind =]
theorem signatureQuad_apply (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r R p = -(∑ i : Fin s, p.1 i ^ 2) + ∑ j : Fin r, p.2 j ^ 2 :=
  rfl

/-- Diagonal identity expressing `signatureQuad` as `signatureBilin` evaluated on `(p, p)`. -/
theorem signatureQuad_eq_signatureBilin_self (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r R p = signatureBilin s r R p p := by
  simp [signatureQuad_apply, signatureBilin_apply, sq]

/-- Identification of `signatureQuad` with `(signatureBilin s r R).toQuadraticMap`. -/
theorem signatureQuad_eq_toQuadraticMap (s r : ℕ) (R : Type*) [CommRing R] :
    signatureQuad s r R = (signatureBilin s r R).toQuadraticMap :=
  QuadraticMap.ext fun p ↦ signatureQuad_eq_signatureBilin_self s r R p

/-- Polarity identity `2 * B(p, q) = Q(p + q) - Q(p) - Q(q)` over any `[CommRing R]`. -/
theorem two_mul_signatureBilin_eq_polar (s r : ℕ) (R : Type*) [CommRing R]
    (p q : (Fin s → R) × (Fin r → R)) :
    2 * signatureBilin s r R p q = QuadraticMap.polar (signatureQuad s r R) p q := by
  simp only [QuadraticMap.polar, signatureQuad_apply, signatureBilin_apply, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, sum_add_sq]
  ring

/-- Polar bilinear form identity `(signatureQuad s r R).polarBilin = 2 • signatureBilin s r R`. -/
theorem polarBilin_signatureQuad (s r : ℕ) (R : Type*) [CommRing R] :
    (signatureQuad s r R).polarBilin = (2 : R) • signatureBilin s r R := by
  refine LinearMap.ext₂ fun p q ↦ ?_
  rw [QuadraticMap.polarBilin_apply_apply, ← two_mul_signatureBilin_eq_polar]
  simp

/-- Expansion of `signatureQuad` on a sum of two vectors. -/
theorem signatureQuad_add (s r : ℕ) (R : Type*) [CommRing R]
    (p q : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r R (p + q) =
      signatureQuad s r R p + signatureQuad s r R q + 2 * signatureBilin s r R p q := by
  rw [two_mul_signatureBilin_eq_polar, QuadraticMap.polar]
  ring

/-- Evenness `signatureQuad s r R (-p) = signatureQuad s r R p`. -/
theorem signatureQuad_neg (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r R (-p) = signatureQuad s r R p := by
  simp [signatureQuad_apply]

/-- Quadratic homogeneity `signatureQuad s r R (a • p) = a ^ 2 * signatureQuad s r R p`. -/
theorem signatureQuad_smul (s r : ℕ) (R : Type*) [CommRing R] (a : R)
    (p : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r R (a • p) = a ^ 2 * signatureQuad s r R p := by
  rw [QuadraticMap.map_smul, smul_eq_mul, sq]

end SignatureForms

section MovingFrameAndRealBridges

/-- Canonical linear equivalence `((Fin s → R) × (Fin r → R)) ≃ₗ[R] (Fin (r + s) → R)` placing
spacelike coordinates `x : Fin r → R` in positions `< r` followed by timelike coordinates
`t : Fin s → R` in positions `≥ r` via `Fin.addCases`. -/
def splitSignedEquiv (s r : ℕ) (R : Type*) [CommRing R] :
    ((Fin s → R) × (Fin r → R)) ≃ₗ[R] (Fin (r + s) → R) where
  toFun p := Fin.addCases p.2 p.1
  invFun v := (fun k ↦ v (Fin.natAdd r k), fun j ↦ v (Fin.castAdd s j))
  left_inv p := by ext i <;> simp
  right_inv v := funext fun i ↦ Fin.addCases_castAdd_natAdd v i
  map_add' p q := by funext i; cases i using Fin.addCases <;> simp
  map_smul' c p := by funext i; cases i using Fin.addCases <;> simp

/-- Forward evaluation formula for `PseudoEuclidean.splitSignedEquiv`. -/
@[simp, grind =]
theorem splitSignedEquiv_apply (s r : ℕ) (R : Type*) [CommRing R]
    (p : (Fin s → R) × (Fin r → R)) :
    splitSignedEquiv s r R p = Fin.addCases p.2 p.1 :=
  rfl

/-- Inverse evaluation formula for `PseudoEuclidean.splitSignedEquiv`. -/
@[simp, grind =]
theorem splitSignedEquiv_symm_apply (s r : ℕ) (R : Type*) [CommRing R]
    (v : Fin (r + s) → R) :
    (splitSignedEquiv s r R).symm v =
      (fun k ↦ v (Fin.natAdd r k), fun j ↦ v (Fin.castAdd s j)) :=
  rfl

/-- Isometric equivalence between `signatureBilin s r ℝ` and `signedBilinForm` of
`pseudoEuclideanSign (r + s) s` via `splitSignedEquiv s r ℝ`. -/
def signatureBilinIsometrySignedBilin (s r : ℕ) :
    (signatureBilin s r ℝ).IsometryEquiv (signedBilinForm (pseudoEuclideanSign (r + s) s)) where
  toLinearEquiv := splitSignedEquiv s r ℝ
  map_app' p q := by
    simp only [LinearEquiv.toFun_eq_coe, splitSignedEquiv_apply, signedBilinForm_apply,
      Fin.sum_univ_add, pseudoEuclideanSign_apply, signatureBilin_apply]
    have hpos : ∀ j : Fin r, (Fin.castAdd s j : ℕ) < r + s - s := fun j ↦ by simp
    have hneg : ∀ k : Fin s, ¬ (Fin.natAdd r k : ℕ) < r + s - s := fun k ↦ by simp
    simp only [hpos, ↓reduceIte, one_mul, Fin.addCases_left, hneg, Fin.addCases_right, neg_mul,
      Finset.sum_neg_distrib]
    ring

/-- Underlying linear equivalence of `signatureBilinIsometrySignedBilin`. -/
@[simp]
theorem toLinearEquiv_signatureBilinIsometrySignedBilin (s r : ℕ) :
    (signatureBilinIsometrySignedBilin s r :
      ((Fin s → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] (Fin (r + s) → ℝ)) = splitSignedEquiv s r ℝ :=
  rfl

/-- Forward application formula for `signatureBilinIsometrySignedBilin`. -/
@[simp]
theorem signatureBilinIsometrySignedBilin_apply (s r : ℕ)
    (p : (Fin s → ℝ) × (Fin r → ℝ)) :
    signatureBilinIsometrySignedBilin s r p = Fin.addCases p.2 p.1 :=
  rfl

/-- Inverse application formula for `signatureBilinIsometrySignedBilin`. -/
@[simp]
theorem signatureBilinIsometrySignedBilin_symm_apply (s r : ℕ)
    (v : Fin (r + s) → ℝ) :
    (signatureBilinIsometrySignedBilin s r).symm v =
      (fun k ↦ v (Fin.natAdd r k), fun j ↦ v (Fin.castAdd s j)) :=
  rfl

/-- Explicit isometric equivalence between `signatureQuad s r ℝ` and
`QuadraticForm.realSignatureForm r s`. -/
def signatureQuadIsometryRealSignatureForm (s r : ℕ) :
    (signatureQuad s r ℝ).IsometryEquiv (QuadraticForm.realSignatureForm r s) where
  toFun p := Sum.elim p.2 p.1
  invFun v := (v ∘ Sum.inr, v ∘ Sum.inl)
  left_inv p := by ext i <;> rfl
  right_inv v := by funext x; cases x <;> rfl
  map_add' p q := by funext x; cases x <;> rfl
  map_smul' c p := by funext x; cases x <;> rfl
  map_app' p := by
    simp [QuadraticForm.realSignatureForm_apply, signatureQuad_apply, sub_eq_add_neg, add_comm]

/-- Forward application formula for `signatureQuadIsometryRealSignatureForm`. -/
@[simp]
theorem signatureQuadIsometryRealSignatureForm_apply (s r : ℕ)
    (p : (Fin s → ℝ) × (Fin r → ℝ)) :
    signatureQuadIsometryRealSignatureForm s r p = Sum.elim p.2 p.1 :=
  rfl

/-- Inverse application formula for `signatureQuadIsometryRealSignatureForm`. -/
@[simp]
theorem signatureQuadIsometryRealSignatureForm_symm_apply (s r : ℕ)
    (v : Fin r ⊕ Fin s → ℝ) :
    (signatureQuadIsometryRealSignatureForm s r).symm v = (v ∘ Sum.inr, v ∘ Sum.inl) :=
  rfl

/-- Equivalence of `signatureQuad s r ℝ` with `QuadraticForm.realSignatureForm r s`. -/
theorem signatureQuadEquivRealSignatureForm (s r : ℕ) :
    (signatureQuad s r ℝ).Equivalent (QuadraticForm.realSignatureForm r s) :=
  ⟨signatureQuadIsometryRealSignatureForm s r⟩

/-- The positive index of inertia `sigPos (signatureQuad s r ℝ)` equals `r`. -/
@[simp]
theorem sigPos_signatureQuad (s r : ℕ) : sigPos (signatureQuad s r ℝ) = r := by
  rw [(signatureQuadEquivRealSignatureForm s r).sigPos_eq, QuadraticForm.sigPos_realSignatureForm]

/-- The negative index of inertia `sigNeg (signatureQuad s r ℝ)` equals `s`. -/
@[simp]
theorem sigNeg_signatureQuad (s r : ℕ) : sigNeg (signatureQuad s r ℝ) = s := by
  rw [(signatureQuadEquivRealSignatureForm s r).sigNeg_eq, QuadraticForm.sigNeg_realSignatureForm]

/-- Nondegeneracy of the real signature quadratic form `signatureQuad s r ℝ`. -/
theorem nondegenerate_signatureQuad (s r : ℕ) : (signatureQuad s r ℝ).Nondegenerate :=
  (signatureQuadIsometryRealSignatureForm s r).nondegenerate_iff.mpr
    (QuadraticForm.nondegenerate_realSignatureForm r s)

end MovingFrameAndRealBridges

section ScalarExtension

/-- Canonical `R`-linear scalar extension map `(Fin s → R) × (Fin r → R) →ₗ[R] (Fin s → A) ×
(Fin r → A)` induced by `algebraMap R A` (e.g. the real slice `ℝ ↪ ℂ`). -/
def algebraMapVec (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    ((Fin s → R) × (Fin r → R)) →ₗ[R] ((Fin s → A) × (Fin r → A)) where
  toFun p := (algebraMap R A ∘ p.1, algebraMap R A ∘ p.2)
  map_add' p q := by
    ext i <;> simp
  map_smul' c p := by
    ext i <;> simp [Algebra.smul_def]

/-- Definitional unfolding of `PseudoEuclidean.algebraMapVec`. -/
theorem algebraMapVec_apply (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : (Fin s → R) × (Fin r → R)) :
    algebraMapVec s r R A p = (algebraMap R A ∘ p.1, algebraMap R A ∘ p.2) :=
  rfl

/-- First (timelike) block formula for `PseudoEuclidean.algebraMapVec`. -/
@[simp, grind =]
theorem algebraMapVec_fst (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : (Fin s → R) × (Fin r → R)) :
    (algebraMapVec s r R A p).1 = algebraMap R A ∘ p.1 :=
  rfl

/-- Second (spacelike) block formula for `PseudoEuclidean.algebraMapVec`. -/
@[simp, grind =]
theorem algebraMapVec_snd (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : (Fin s → R) × (Fin r → R)) :
    (algebraMapVec s r R A p).2 = algebraMap R A ∘ p.2 :=
  rfl

/-- Injectivity of `algebraMapVec` when `algebraMap R A` is injective. -/
theorem algebraMapVec_injective_of_injective {s r : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (hinj : Function.Injective (algebraMap R A)) :
    Function.Injective (algebraMapVec s r R A) := by
  intro p q hpq
  ext i
  · exact hinj (congrFun (congrArg Prod.fst hpq) i)
  · exact hinj (congrFun (congrArg Prod.snd hpq) i)

/-- Compatibility of `signatureBilin` with scalar extension `algebraMapVec`. -/
theorem signatureBilin_algebraMapVec (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r A (algebraMapVec s r R A p) (algebraMapVec s r R A q) =
      algebraMap R A (signatureBilin s r R p q) := by
  simp [signatureBilin_apply]

/-- Compatibility of `signatureQuad` with scalar extension `algebraMapVec`. -/
theorem signatureQuad_algebraMapVec (s r : ℕ) (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : (Fin s → R) × (Fin r → R)) :
    signatureQuad s r A (algebraMapVec s r R A p) =
      algebraMap R A (signatureQuad s r R p) := by
  simp [signatureQuad_apply]

end ScalarExtension

section HyperbolicQuadricAndIsometry

/-- Pseudo-hyperbolic quadric `{p | signatureQuad s r R p = c}` of level `c` in `(Fin s → R) ×
(Fin r → R)`. -/
def hyperbolicQuadric (s r : ℕ) {R : Type*} [CommRing R] (c : R) :
    Set ((Fin s → R) × (Fin r → R)) :=
  {p | signatureQuad s r R p = c}

/-- Definitional unfolding of `PseudoEuclidean.hyperbolicQuadric`. -/
theorem hyperbolicQuadric_def (s r : ℕ) {R : Type*} [CommRing R] (c : R) :
    hyperbolicQuadric s r c = {p | signatureQuad s r R p = c} :=
  rfl

/-- Membership characterization for `PseudoEuclidean.hyperbolicQuadric`. -/
@[simp, grind =]
theorem mem_hyperbolicQuadric_iff {s r : ℕ} {R : Type*} [CommRing R] {c : R}
    {p : (Fin s → R) × (Fin r → R)} :
    p ∈ hyperbolicQuadric s r c ↔ signatureQuad s r R p = c :=
  Iff.rfl

/-- Scaling behavior `p ∈ Q(c) → a • p ∈ Q(a ^ 2 * c)` for `hyperbolicQuadric`. -/
theorem mem_hyperbolicQuadric_smul {s r : ℕ} {R : Type*} [CommRing R] {c a : R}
    {p : (Fin s → R) × (Fin r → R)} (hp : p ∈ hyperbolicQuadric s r c) :
    a • p ∈ hyperbolicQuadric s r (a ^ 2 * c) := by
  rw [mem_hyperbolicQuadric_iff, signatureQuad_smul, mem_hyperbolicQuadric_iff.mp hp]

/-- Real-slice invariance of `hyperbolicQuadric` under injective scalar extension. -/
theorem mem_hyperbolicQuadric_algebraMapVec_iff {s r : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (hinj : Function.Injective (algebraMap R A)) (c : R)
    (p : (Fin s → R) × (Fin r → R)) :
    algebraMapVec s r R A p ∈ hyperbolicQuadric s r (algebraMap R A c) ↔
      p ∈ hyperbolicQuadric s r c := by
  simp only [mem_hyperbolicQuadric_iff, signatureQuad_algebraMapVec]
  exact hinj.eq_iff

/-- Isometric linear maps `f : signatureBilin s r R →bᵢ signatureBilin s' r' R` carry
`hyperbolicQuadric s r c` into `hyperbolicQuadric s' r' c`. -/
theorem map_mem_hyperbolicQuadric_of_isometry {s r s' r' : ℕ} {R : Type*} [CommRing R]
    (f : signatureBilin s r R →bᵢ signatureBilin s' r' R) {c : R}
    {p : (Fin s → R) × (Fin r → R)} (hp : p ∈ hyperbolicQuadric s r c) :
    f p ∈ hyperbolicQuadric s' r' c := by
  rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self, f.map_app,
    ← signatureQuad_eq_signatureBilin_self]
  exact hp

/-- Linear endomorphisms satisfying `TauCeti.BilinForm.IsIsometry (signatureBilin s r R) f`
preserve `hyperbolicQuadric s r c`. -/
theorem isIsometry_mem_hyperbolicQuadric {s r : ℕ} {R : Type*} [CommRing R]
    {f : ((Fin s → R) × (Fin r → R)) →ₗ[R] ((Fin s → R) × (Fin r → R))}
    (hf : TauCeti.BilinForm.IsIsometry (signatureBilin s r R) f) {c : R}
    {p : (Fin s → R) × (Fin r → R)} (hp : p ∈ hyperbolicQuadric s r c) :
    f p ∈ hyperbolicQuadric s r c := by
  simpa using map_mem_hyperbolicQuadric_of_isometry hf.toIsometry hp

/-- Unfolding of `signatureBilin` invariance for a `TauCeti.BilinForm.IsIsometry`. -/
theorem signatureBilin_map_eq_of_isIsometry {s r : ℕ} {R : Type*} [CommRing R]
    {f : ((Fin s → R) × (Fin r → R)) →ₗ[R] ((Fin s → R) × (Fin r → R))}
    (hf : TauCeti.BilinForm.IsIsometry (signatureBilin s r R) f)
    (p q : (Fin s → R) × (Fin r → R)) :
    signatureBilin s r R (f p) (f q) = signatureBilin s r R p q :=
  hf.apply p q

/-- Any linear map preserving `signatureQuad s r R` also preserves `signatureBilin s r R` whenever
`2` is a regular scalar (e.g. `[IsDomain R] [CharZero R]`). -/
theorem isIsometry_signatureBilin_of_signatureQuad_eq {s r : ℕ} {R : Type*} [CommRing R]
    (h2 : IsSMulRegular R (2 : R))
    {f : ((Fin s → R) × (Fin r → R)) →ₗ[R] ((Fin s → R) × (Fin r → R))}
    (hf : ∀ p, signatureQuad s r R (f p) = signatureQuad s r R p) :
    TauCeti.BilinForm.IsIsometry (signatureBilin s r R) f := by
  have hpolar := QuadraticForm.isIsometry_polarBilin_of_forall_map_app hf
  rw [TauCeti.BilinForm.isIsometry_iff] at hpolar ⊢
  intro p q
  apply h2
  simpa only [polarBilin_signatureQuad, LinearMap.smul_apply, smul_eq_mul] using hpolar p q

/-- Membership equivalence for elements of `(signatureBilin s r R).isometryGroup`. -/
theorem mem_hyperbolicQuadric_isometryGroup_iff {s r : ℕ} {R : Type*} [CommRing R]
    (g : (signatureBilin s r R).isometryGroup) {c : R} (p : (Fin s → R) × (Fin r → R)) :
    (g : ((Fin s → R) × (Fin r → R)) ≃ₗ[R] ((Fin s → R) × (Fin r → R))) p ∈
        hyperbolicQuadric s r c ↔
      p ∈ hyperbolicQuadric s r c := by
  constructor
  · intro hgp
    have hinv := isIsometry_mem_hyperbolicQuadric
      (LinearMap.BilinForm.mem_isometryGroup.mp g⁻¹.property) hgp
    simpa using hinv
  · exact isIsometry_mem_hyperbolicQuadric (LinearMap.BilinForm.mem_isometryGroup.mp g.property)

/-- Set invariance `g '' hyperbolicQuadric s r c = hyperbolicQuadric s r c` under any element of
`(signatureBilin s r R).isometryGroup`. -/
theorem hyperbolicQuadric_invariant_isometryGroup {s r : ℕ} {R : Type*} [CommRing R]
    (g : (signatureBilin s r R).isometryGroup) (c : R) :
    (g : ((Fin s → R) × (Fin r → R)) ≃ₗ[R] ((Fin s → R) × (Fin r → R))) ''
        hyperbolicQuadric s r c =
      hyperbolicQuadric s r c := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_hyperbolicQuadric_isometryGroup_iff g p).mpr hp
  · intro hq
    refine ⟨(g : ((Fin s → R) × (Fin r → R)) ≃ₗ[R] _).symm q, ?_, by simp⟩
    have hinv := isIsometry_mem_hyperbolicQuadric
      (LinearMap.BilinForm.mem_isometryGroup.mp g⁻¹.property) hq
    simpa using hinv

/-- Membership transfer along a `LinearMap.BilinForm.IsometryEquiv` between signature forms. -/
theorem map_mem_hyperbolicQuadric_of_isometryEquiv_iff {s r s' r' : ℕ} {R : Type*} [CommRing R]
    (e : (signatureBilin s r R).IsometryEquiv (signatureBilin s' r' R)) {c : R}
    (p : (Fin s → R) × (Fin r → R)) :
    e p ∈ hyperbolicQuadric s' r' c ↔ p ∈ hyperbolicQuadric s r c := by
  simp only [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self, e.map_app]

/-- Image transport of `hyperbolicQuadric` along a `LinearMap.BilinForm.IsometryEquiv`. -/
theorem image_hyperbolicQuadric_of_isometryEquiv {s r s' r' : ℕ} {R : Type*} [CommRing R]
    (e : (signatureBilin s r R).IsometryEquiv (signatureBilin s' r' R)) (c : R) :
    e '' hyperbolicQuadric s r c = hyperbolicQuadric s' r' c := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (map_mem_hyperbolicQuadric_of_isometryEquiv_iff e p).mpr hp
  · intro hq
    refine ⟨e.symm q, ?_, e.toLinearEquiv.apply_symm_apply q⟩
    rw [← map_mem_hyperbolicQuadric_of_isometryEquiv_iff e]
    simpa using hq

/-- Equivalence characterizing `hyperbolicQuadric s r c` in `MovingFrame`'s `signedBilinForm`
coordinates via `splitSignedEquiv s r ℝ`. -/
theorem mem_hyperbolicQuadric_iff_signedBilinForm {s r : ℕ} {c : ℝ}
    (p : (Fin s → ℝ) × (Fin r → ℝ)) :
    p ∈ hyperbolicQuadric s r c ↔
      signedBilinForm (pseudoEuclideanSign (r + s) s)
        (splitSignedEquiv s r ℝ p) (splitSignedEquiv s r ℝ p) = c := by
  have hm := (signatureBilinIsometrySignedBilin s r).map_app p p
  rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self]
  exact ⟨fun h ↦ by simpa [signatureBilinIsometrySignedBilin_apply] using hm.trans h,
    fun h ↦ by simpa [signatureBilinIsometrySignedBilin_apply] using hm.symm.trans h⟩

private lemma congr_splitSignedEquiv_signatureBilin (s r : ℕ) :
    LinearMap.BilinForm.congr (splitSignedEquiv s r ℝ) (signatureBilin s r ℝ) =
      signedBilinForm (pseudoEuclideanSign (r + s) s) := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  rw [LinearMap.BilinForm.congr_apply]
  have hm := (signatureBilinIsometrySignedBilin s r).map_app
    ((splitSignedEquiv s r ℝ).symm v) ((splitSignedEquiv s r ℝ).symm u)
  simpa only [signatureBilinIsometrySignedBilin_apply, ← splitSignedEquiv_apply,
    LinearEquiv.apply_symm_apply] using hm.symm

/-- Conjugation isomorphism `(signatureBilin s r ℝ).isometryGroup ≃*
(signedBilinForm (pseudoEuclideanSign (r + s) s)).isometryGroup` transported along
`splitSignedEquiv s r ℝ`. -/
def isometryGroupEquivSignedBilin (s r : ℕ) :
    (signatureBilin s r ℝ).isometryGroup ≃*
      (signedBilinForm (pseudoEuclideanSign (r + s) s)).isometryGroup where
  toFun g := ⟨(LinearMap.BilinForm.isometryGroupCongr (signatureBilin s r ℝ)
    (splitSignedEquiv s r ℝ) g : _), by
    rw [← congr_splitSignedEquiv_signatureBilin s r]
    exact (LinearMap.BilinForm.isometryGroupCongr (signatureBilin s r ℝ)
      (splitSignedEquiv s r ℝ) g).property⟩
  invFun g := (LinearMap.BilinForm.isometryGroupCongr (signatureBilin s r ℝ)
    (splitSignedEquiv s r ℝ)).symm ⟨g.val, by
    rw [congr_splitSignedEquiv_signatureBilin s r]
    exact g.property⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp

end HyperbolicQuadricAndIsometry

section Calculus

private lemma hasDerivAt_fst_coords {s r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {u : ℝ → (Fin s → A) × (Fin r → A)} {u' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hu : HasDerivAt u u' ψ) :
    ∀ i : Fin s, HasDerivAt (fun τ ↦ (u τ).1 i) (u'.1 i) ψ :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (Fin s → A)
    (Fin r → A)).hasFDerivAt.comp_hasDerivAt ψ hu)

private lemma hasDerivAt_snd_coords {s r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {u : ℝ → (Fin s → A) × (Fin r → A)} {u' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hu : HasDerivAt u u' ψ) :
    ∀ j : Fin r, HasDerivAt (fun τ ↦ (u τ).2 j) (u'.2 j) ψ :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (Fin s → A)
    (Fin r → A)).hasFDerivAt.comp_hasDerivAt ψ hu)

/-- Product rule for `τ ↦ signatureBilin s r A (u τ) (v τ)` along differentiable curves in any
normed commutative `ℝ`-algebra `A` (including `A = ℝ` and `A = ℂ`). -/
theorem hasDerivAt_signatureBilin {s r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {u v : ℝ → (Fin s → A) × (Fin r → A)} {u' v' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hu : HasDerivAt u u' ψ) (hv : HasDerivAt v v' ψ) :
    HasDerivAt (fun τ ↦ signatureBilin s r A (u τ) (v τ))
      (signatureBilin s r A u' (v ψ) + signatureBilin s r A (u ψ) v') ψ := by
  have hsum₁ : HasDerivAt (fun τ ↦ ∑ i : Fin s, (u τ).1 i * (v τ).1 i)
      (∑ i : Fin s, (u'.1 i * (v ψ).1 i + (u ψ).1 i * v'.1 i)) ψ :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_fst_coords hu i).mul (hasDerivAt_fst_coords hv i)
  have hsum₂ : HasDerivAt (fun τ ↦ ∑ j : Fin r, (u τ).2 j * (v τ).2 j)
      (∑ j : Fin r, (u'.2 j * (v ψ).2 j + (u ψ).2 j * v'.2 j)) ψ :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_snd_coords hu j).mul (hasDerivAt_snd_coords hv j)
  have hsum : HasDerivAt (fun τ ↦ -(∑ i : Fin s, (u τ).1 i * (v τ).1 i) +
      ∑ j : Fin r, (u τ).2 j * (v τ).2 j)
      (-(∑ i : Fin s, (u'.1 i * (v ψ).1 i + (u ψ).1 i * v'.1 i)) +
        ∑ j : Fin r, (u'.2 j * (v ψ).2 j + (u ψ).2 j * v'.2 j)) ψ :=
    hsum₁.fun_neg.fun_add hsum₂
  refine hsum.congr_deriv ?_
  simp only [signatureBilin_apply, Finset.sum_add_distrib]
  ring

/-- Derivative of `τ ↦ signatureQuad s r A (p τ)` along a differentiable curve in any normed
commutative `ℝ`-algebra `A`. -/
theorem hasDerivAt_signatureQuad {s r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {p : ℝ → (Fin s → A) × (Fin r → A)} {p' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hp : HasDerivAt p p' ψ) :
    HasDerivAt (fun τ ↦ signatureQuad s r A (p τ)) (2 * signatureBilin s r A (p ψ) p') ψ := by
  have h := hasDerivAt_signatureBilin hp hp
  have hfn : (fun τ ↦ signatureQuad s r A (p τ)) = (fun τ ↦ signatureBilin s r A (p τ) (p τ)) :=
    funext fun τ ↦ signatureQuad_eq_signatureBilin_self s r A (p τ)
  rw [signatureBilin_comm s r A p' (p ψ), ← two_mul] at h
  rw [hfn]
  exact h

/-- Tangent orthogonality for a differentiable curve lying in `hyperbolicQuadric s r c` on a
neighborhood of `ψ`. -/
theorem signatureBilin_eq_zero_of_hyperbolicQuadric {s r : ℕ} {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [IsDomain A] [CharZero A] {c : A}
    {p : ℝ → (Fin s → A) × (Fin r → A)} {p' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hp_mem : ∀ᶠ τ in 𝓝 ψ, p τ ∈ hyperbolicQuadric s r c) (hp : HasDerivAt p p' ψ) :
    signatureBilin s r A (p ψ) p' = 0 := by
  have heq : (fun τ ↦ signatureQuad s r A (p τ)) =ᶠ[𝓝 ψ] (fun _ ↦ c) :=
    hp_mem.mono fun τ hτ ↦ mem_hyperbolicQuadric_iff.mp hτ
  have hc : HasDerivAt (fun τ ↦ signatureQuad s r A (p τ)) 0 ψ :=
    (hasDerivAt_const ψ c).congr_of_eventuallyEq heq
  have h2 : 2 * signatureBilin s r A (p ψ) p' = 0 := (hasDerivAt_signatureQuad hp).unique hc
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Tangent orthogonality for a differentiable curve lying globally in `hyperbolicQuadric s r c`. -/
theorem signatureBilin_eq_zero_of_hyperbolicQuadric_forall {s r : ℕ} {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [IsDomain A] [CharZero A] {c : A}
    {p : ℝ → (Fin s → A) × (Fin r → A)} {p' : (Fin s → A) × (Fin r → A)} {ψ : ℝ}
    (hp_mem : ∀ τ, p τ ∈ hyperbolicQuadric s r c) (hp : HasDerivAt p p' ψ) :
    signatureBilin s r A (p ψ) p' = 0 :=
  signatureBilin_eq_zero_of_hyperbolicQuadric (Filter.Eventually.of_forall hp_mem) hp

/-- Continuous linear map `v ↦ signatureBilin s r 𝕜 p v` over any `[NontriviallyNormedField 𝕜]`,
constructed directly without requiring `[CompleteSpace 𝕜]`. -/
def signatureBilinCLM (s r : ℕ) {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    ((Fin s → 𝕜) × (Fin r → 𝕜)) →L[𝕜] 𝕜 where
  toLinearMap := signatureBilin s r 𝕜 p
  cont := by
    change Continuous (fun v ↦ signatureBilin s r 𝕜 p v)
    simp only [signatureBilin_apply]
    fun_prop

/-- Underlying linear map of `PseudoEuclidean.signatureBilinCLM`. -/
@[simp]
theorem toLinearMap_signatureBilinCLM (s r : ℕ) {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    (signatureBilinCLM s r p).toLinearMap = signatureBilin s r 𝕜 p :=
  rfl

/-- Evaluation formula for `PseudoEuclidean.signatureBilinCLM`. -/
@[grind =]
theorem signatureBilinCLM_apply (s r : ℕ) {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p v : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    signatureBilinCLM s r p v = signatureBilin s r 𝕜 p v :=
  rfl

/-- Exact Fréchet derivative `HasFDerivAt (signatureQuad s r 𝕜) (2 • signatureBilinCLM s r p) p`
over any `[NontriviallyNormedField 𝕜]`. -/
theorem hasFDerivAt_signatureQuad {s r : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    HasFDerivAt (signatureQuad s r 𝕜) ((2 : 𝕜) • signatureBilinCLM s r p) p := by
  let L₁ : Fin s → ((Fin s → 𝕜) × (Fin r → 𝕜)) →L[𝕜] 𝕜 := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst 𝕜 (Fin s → 𝕜) (Fin r → 𝕜))
  let L₂ : Fin r → ((Fin s → 𝕜) × (Fin r → 𝕜)) →L[𝕜] 𝕜 := fun j ↦
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd 𝕜 (Fin s → 𝕜) (Fin r → 𝕜))
  have h₁ : HasFDerivAt (fun v : (Fin s → 𝕜) × (Fin r → 𝕜) ↦ ∑ i : Fin s, v.1 i * v.1 i)
      (∑ i : Fin s, (p.1 i • L₁ i + p.1 i • L₁ i)) p :=
    HasFDerivAt.fun_sum fun i _ ↦ (L₁ i).hasFDerivAt.mul (L₁ i).hasFDerivAt
  have h₂ : HasFDerivAt (fun v : (Fin s → 𝕜) × (Fin r → 𝕜) ↦ ∑ j : Fin r, v.2 j * v.2 j)
      (∑ j : Fin r, (p.2 j • L₂ j + p.2 j • L₂ j)) p :=
    HasFDerivAt.fun_sum fun j _ ↦ (L₂ j).hasFDerivAt.mul (L₂ j).hasFDerivAt
  have hsum : HasFDerivAt (fun v : (Fin s → 𝕜) × (Fin r → 𝕜) ↦
      -(∑ i : Fin s, v.1 i * v.1 i) + ∑ j : Fin r, v.2 j * v.2 j)
      (-(∑ i : Fin s, (p.1 i • L₁ i + p.1 i • L₁ i)) +
        ∑ j : Fin r, (p.2 j • L₂ j + p.2 j • L₂ j)) p :=
    h₁.fun_neg.fun_add h₂
  have hfn : (signatureQuad s r 𝕜 : ((Fin s → 𝕜) × (Fin r → 𝕜)) → 𝕜) =
      fun v ↦ -(∑ i : Fin s, v.1 i * v.1 i) + ∑ j : Fin r, v.2 j * v.2 j :=
    funext fun v ↦ by simp [signatureQuad_apply, sq]
  rw [hfn]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, signatureBilinCLM_apply, signatureBilin_apply, add_apply, neg_apply,
    sum_apply, L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  ring

/-- Fréchet derivative formula `fderiv 𝕜 (signatureQuad s r 𝕜) p = 2 • signatureBilinCLM s r p`. -/
theorem fderiv_signatureQuad {s r : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    fderiv 𝕜 (signatureQuad s r 𝕜) p = (2 : 𝕜) • signatureBilinCLM s r p :=
  (hasFDerivAt_signatureQuad p).fderiv

/-- Evaluation formula for `fderiv 𝕜 (signatureQuad s r 𝕜) p v`. -/
theorem fderiv_signatureQuad_apply {s r : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p v : (Fin s → 𝕜) × (Fin r → 𝕜)) :
    fderiv 𝕜 (signatureQuad s r 𝕜) p v = 2 * signatureBilin s r 𝕜 p v := by
  rw [fderiv_signatureQuad, smul_apply, smul_eq_mul, signatureBilinCLM_apply]

/-- Submersion surjectivity: at every nonzero vector `p ≠ 0`, `fderiv 𝕜 (signatureQuad s r 𝕜) p`
is surjective onto `𝕜`. -/
theorem surjective_fderiv_signatureQuad_of_ne_zero {s r : ℕ} {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {p : (Fin s → 𝕜) × (Fin r → 𝕜)} (hp : p ≠ 0) :
    Function.Surjective (fderiv 𝕜 (signatureQuad s r 𝕜) p) := by
  have hv_ex : ∃ v : (Fin s → 𝕜) × (Fin r → 𝕜), signatureBilin s r 𝕜 p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (signatureBilin_separatingLeft s r 𝕜 p h)
  obtain ⟨v, hv⟩ := hv_ex
  have h2v : (2 : 𝕜) * signatureBilin s r 𝕜 p v ≠ 0 := mul_ne_zero two_ne_zero hv
  intro y
  refine ⟨(y / (2 * signatureBilin s r 𝕜 p v)) • v, ?_⟩
  rw [fderiv_signatureQuad_apply, LinearMap.map_smul, smul_eq_mul]
  calc
    2 * ((y / (2 * signatureBilin s r 𝕜 p v)) * signatureBilin s r 𝕜 p v)
        = (y / (2 * signatureBilin s r 𝕜 p v)) * (2 * signatureBilin s r 𝕜 p v) := by ring
    _ = y := div_mul_cancel₀ y h2v

end Calculus

section Witnesses

/-- Hyperbolic boost `(t, x) ↦ ((5/4) t + (3/4) x, (3/4) t + (5/4) x)` in `(signatureBilin 1 1
𝕜).isometryGroup` over any `[Field 𝕜] [CharZero 𝕜]`. -/
def hyperbolicBoost11 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (signatureBilin 1 1 𝕜).isometryGroup :=
  ⟨{ toFun := fun p ↦ (fun _ ↦ (5 / 4 : 𝕜) * p.1 0 + (3 / 4 : 𝕜) * p.2 0,
        fun _ ↦ (3 / 4 : 𝕜) * p.1 0 + (5 / 4 : 𝕜) * p.2 0)
     invFun := fun p ↦ (fun _ ↦ (5 / 4 : 𝕜) * p.1 0 - (3 / 4 : 𝕜) * p.2 0,
        fun _ ↦ -(3 / 4 : 𝕜) * p.1 0 + (5 / 4 : 𝕜) * p.2 0)
     left_inv := fun p ↦ by ext i <;> · fin_cases i; dsimp; ring
     right_inv := fun p ↦ by ext i <;> · fin_cases i; dsimp; ring
     map_add' := fun p q ↦ by ext i <;> · simp; ring
     map_smul' := fun c p ↦ by ext i <;> · simp; ring },
   LinearMap.mem_isometryGroup_iff.mpr fun p q ↦ by
     dsimp
     simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
     ring⟩

/-- `hyperbolicBoost11 𝕜` is nontrivial (`≠ 1`) over any `[Field 𝕜] [CharZero 𝕜]`. -/
theorem hyperbolicBoost11_ne_one (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    hyperbolicBoost11 𝕜 ≠ 1 := by
  intro h
  have hval := congrArg (fun g : (signatureBilin 1 1 𝕜).isometryGroup ↦
    ((g : ((Fin 1 → 𝕜) × (Fin 1 → 𝕜)) ≃ₗ[𝕜] ((Fin 1 → 𝕜) × (Fin 1 → 𝕜)))
      (0, fun _ ↦ 1)).1 0) h
  norm_num [hyperbolicBoost11] at hval

/-- Scaling a point of `hyperbolicQuadric s r c` by `a` leaves `hyperbolicQuadric s r c` whenever
`a ^ 2 * c ≠ c`. -/
theorem not_mem_hyperbolicQuadric_smul_of_sq_ne_one {s r : ℕ} {R : Type*} [CommRing R]
    {c a : R} {p : (Fin s → R) × (Fin r → R)} (hp : p ∈ hyperbolicQuadric s r c)
    (hac : a ^ 2 * c ≠ c) :
    a • p ∉ hyperbolicQuadric s r c := by
  intro hsmul
  have h1 : signatureQuad s r R (a • p) = a ^ 2 * c := by
    rw [signatureQuad_smul, mem_hyperbolicQuadric_iff.mp hp]
  exact hac (h1.symm.trans (mem_hyperbolicQuadric_iff.mp hsmul))

/-- Non-vacuity and non-tautology witness over `ℝ` for `hyperbolicQuadric 1 1 1`. -/
theorem exists_mem_and_not_mem_hyperbolicQuadric_real :
    (∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), p ∈ hyperbolicQuadric 1 1 (1 : ℝ)) ∧
      ((0 : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∉ hyperbolicQuadric 1 1 (1 : ℝ)) := by
  refine ⟨⟨(0, fun _ ↦ 1), ?_⟩, ?_⟩ <;> simp

/-- Non-vacuity and non-tautology witness over `ℂ` for `hyperbolicQuadric 1 1 1`. -/
theorem exists_mem_and_not_mem_hyperbolicQuadric_complex :
    (∃ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), p ∈ hyperbolicQuadric 1 1 (1 : ℂ)) ∧
      ((0 : (Fin 1 → ℂ) × (Fin 1 → ℂ)) ∉ hyperbolicQuadric 1 1 (1 : ℂ)) := by
  refine ⟨⟨(0, fun _ ↦ 1), ?_⟩, ?_⟩ <;> simp

/-- Separation witness over any `[Field 𝕜] [CharZero 𝕜]`: `hyperbolicBoost11 𝕜 ≠ 1` preserves
`hyperbolicQuadric 1 1 c` for all `c`, whereas scaling by `2` leaves `hyperbolicQuadric 1 1 1`. -/
theorem exists_isometry_ne_one_and_smul_not_mem (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (∃ g : (signatureBilin 1 1 𝕜).isometryGroup, g ≠ 1 ∧
      ∀ (c : 𝕜) (p : (Fin 1 → 𝕜) × (Fin 1 → 𝕜)),
        p ∈ hyperbolicQuadric 1 1 c →
          (g : ((Fin 1 → 𝕜) × (Fin 1 → 𝕜)) ≃ₗ[𝕜] ((Fin 1 → 𝕜) × (Fin 1 → 𝕜))) p ∈
            hyperbolicQuadric 1 1 c) ∧
    (∃ p : (Fin 1 → 𝕜) × (Fin 1 → 𝕜),
      p ∈ hyperbolicQuadric 1 1 (1 : 𝕜) ∧ (2 : 𝕜) • p ∉ hyperbolicQuadric 1 1 (1 : 𝕜)) := by
  refine ⟨⟨hyperbolicBoost11 𝕜, hyperbolicBoost11_ne_one 𝕜, fun c p hp ↦
    (mem_hyperbolicQuadric_isometryGroup_iff (hyperbolicBoost11 𝕜) p).mpr hp⟩,
    ⟨(0, fun _ ↦ 1), by simp, not_mem_hyperbolicQuadric_smul_of_sq_ne_one (by simp) (by norm_num)⟩⟩

/-- Separation witness over `ℝ` between isometries and non-isometric scaling on
`hyperbolicQuadric 1 1`. -/
theorem exists_isometry_ne_one_and_smul_not_mem_real :
    (∃ g : (signatureBilin 1 1 ℝ).isometryGroup, g ≠ 1 ∧
      ∀ (c : ℝ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        p ∈ hyperbolicQuadric 1 1 c →
          (g : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ))) p ∈
            hyperbolicQuadric 1 1 c) ∧
    (∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      p ∈ hyperbolicQuadric 1 1 (1 : ℝ) ∧ (2 : ℝ) • p ∉ hyperbolicQuadric 1 1 (1 : ℝ)) :=
  exists_isometry_ne_one_and_smul_not_mem ℝ

/-- Separation witness over `ℂ` between isometries and non-isometric scaling on
`hyperbolicQuadric 1 1`. -/
theorem exists_isometry_ne_one_and_smul_not_mem_complex :
    (∃ g : (signatureBilin 1 1 ℂ).isometryGroup, g ≠ 1 ∧
      ∀ (c : ℂ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)),
        p ∈ hyperbolicQuadric 1 1 c →
          (g : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ≃ₗ[ℂ] ((Fin 1 → ℂ) × (Fin 1 → ℂ))) p ∈
            hyperbolicQuadric 1 1 c) ∧
    (∃ p : (Fin 1 → ℂ) × (Fin 1 → ℂ),
      p ∈ hyperbolicQuadric 1 1 (1 : ℂ) ∧ (2 : ℂ) • p ∉ hyperbolicQuadric 1 1 (1 : ℂ)) :=
  exists_isometry_ne_one_and_smul_not_mem ℂ

/-- Existence of a nonzero isotropic (null) vector in `hyperbolicQuadric 1 1 (0 : R)` over any
nontrivial commutative ring `R`. -/
theorem exists_ne_zero_mem_hyperbolicQuadric_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ p : (Fin 1 → R) × (Fin 1 → R), p ≠ 0 ∧ p ∈ hyperbolicQuadric 1 1 (0 : R) := by
  refine ⟨(fun _ ↦ 1, fun _ ↦ 1), fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0), by simp⟩

/-- Existence of a nonzero isotropic (null) vector in `hyperbolicQuadric 1 1 (0 : ℝ)`. -/
theorem exists_ne_zero_mem_hyperbolicQuadric_zero_real :
    ∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), p ≠ 0 ∧ p ∈ hyperbolicQuadric 1 1 (0 : ℝ) :=
  exists_ne_zero_mem_hyperbolicQuadric_zero ℝ

/-- Existence of a nonzero isotropic (null) vector in `hyperbolicQuadric 1 1 (0 : ℂ)`. -/
theorem exists_ne_zero_mem_hyperbolicQuadric_zero_complex :
    ∃ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), p ≠ 0 ∧ p ∈ hyperbolicQuadric 1 1 (0 : ℂ) :=
  exists_ne_zero_mem_hyperbolicQuadric_zero ℂ

end Witnesses

end PseudoEuclidean
