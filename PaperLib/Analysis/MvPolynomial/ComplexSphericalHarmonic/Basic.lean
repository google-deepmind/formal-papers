module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Bigraded Complex Polynomials, Complex Laplacian, and Fischer Splitting

Real Euclidean identification `ℂᵐ ≃ₗᵢ[ℝ] ℝ²ᵐ`, circle phase invariance of `volume.toSphere` on
`S^{2m-1} ⊂ ℂᵐ`, bigraded `(j, k)`-bihomogeneous polynomial submodules `B_{j,k}`, the complex
Laplacian `Δ_ℂ = ∑ r, ∂_{z_r} ∂_{w_r}`, the `sl₂` commutator identity, the bigraded Fischer
decomposition, and exact binomial-difference and closed-form factorial dimension formulas for
`H_{j,k}`.

## Main declarations

* `MvPolynomial.complexToRealEuclidean`, `MvPolynomial.complexToRealSphereHomeomorph`,
  `MvPolynomial.circlePhaseEquiv`, `MvPolynomial.circlePhaseSphereHomeomorph`,
  `MvPolynomial.measurePreserving_circlePhaseSphereHomeomorph`
* `MvPolynomial.holoDeg`, `MvPolynomial.antiHoloDeg`, `MvPolynomial.IsBihomogeneous`,
  `MvPolynomial.bihomogeneousSubmodule`, `MvPolynomial.finrank_bihomogeneousSubmodule`,
  `MvPolynomial.bihomogeneousComponent`
* `MvPolynomial.complexLaplacian`, `MvPolynomial.normSqPoly`,
  `MvPolynomial.complexLaplacian_normSqPoly_mul`, `MvPolynomial.biharmonicSubmodule`,
  `MvPolynomial.biharmonicSubmodule_sup_map_mulLeft_normSqPoly`,
  `MvPolynomial.bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule`,
  `MvPolynomial.finrank_biharmonicSubmodule_of_pos`,
  `MvPolynomial.finrank_biharmonicSubmodule_eq_factorial_div`
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MvPolynomial

/-! ### Section 1: Real Euclidean coordinates and spherical surface measure on `ℂᵐ` -/

section ComplexToReal

/-- Canonical real linear isometric equivalence `ℂᵐ ≃ₗᵢ[ℝ] ℝᵐ ⊕ ℝᵐ` via `z ↦ (Re z, Im z)`. -/
def complexToRealEuclidean (m : ℕ) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun r ↦ (z r).re) (fun r ↦ (z r).im))
  invFun x := WithLp.toLp 2 (fun r ↦ ⟨x (Sum.inl r), x (Sum.inr r)⟩)
  map_add' _ _ := by ext s; cases s <;> simp
  map_smul' _ _ := by ext s; cases s <;> simp
  left_inv _ := by ext r; simp
  right_inv _ := by ext s; cases s <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Fintype.sum_sum_type, Complex.sq_norm, Complex.normSq_apply, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem complexToRealEuclidean_apply_inl {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (r : Fin m) :
    complexToRealEuclidean m z (Sum.inl r) = (z r).re := rfl

@[simp, grind =]
theorem complexToRealEuclidean_apply_inr {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (r : Fin m) :
    complexToRealEuclidean m z (Sum.inr r) = (z r).im := rfl

/-- Homeomorphism between the unit sphere in `ℂᵐ` and the unit sphere in `ℝ²ᵐ`. -/
def complexToRealSphereHomeomorph (m : ℕ) :
    sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1 :=
  (complexToRealEuclidean m).unitSphereIsometryEquiv.toHomeomorph

@[simp, grind =]
theorem coe_complexToRealSphereHomeomorph_apply {m : ℕ}
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    (complexToRealSphereHomeomorph m ζ : EuclideanSpace ℝ (Fin m ⊕ Fin m)) =
      complexToRealEuclidean m ζ :=
  (complexToRealEuclidean m).coe_unitSphereIsometryEquiv_apply ζ

@[simp, grind =]
theorem coe_complexToRealSphereHomeomorph_symm_apply {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :
    ((complexToRealSphereHomeomorph m).symm u : EuclideanSpace ℂ (Fin m)) =
      (complexToRealEuclidean m).symm u := by
  simp [complexToRealSphereHomeomorph]

/-- Pushforward of `volume.toSphere` along `complexToRealSphereHomeomorph m`. -/
theorem map_complexToRealEuclidean_toSphere (m : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere.map
        (complexToRealSphereHomeomorph m) =
      (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere := by
  have hfn : ⇑(complexToRealSphereHomeomorph m) =
      Subtype.map (complexToRealEuclidean m) (fun x hx ↦ by simpa using hx) := by ext ζ s; simp
  rw [hfn, (complexToRealEuclidean m).map_toSphere,
    (complexToRealEuclidean m).measurePreserving.map_eq]

/-- `complexToRealSphereHomeomorph m` preserves `volume.toSphere`. -/
theorem measurePreserving_complexToRealSphereHomeomorph (m : ℕ) :
    MeasurePreserving (complexToRealSphereHomeomorph m)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere :=
  ⟨(complexToRealSphereHomeomorph m).continuous.measurable,
    map_complexToRealEuclidean_toSphere m⟩

/-- Inverse of `complexToRealSphereHomeomorph m` preserves `volume.toSphere`. -/
theorem measurePreserving_complexToRealSphereHomeomorph_symm (m : ℕ) :
    MeasurePreserving (complexToRealSphereHomeomorph m).symm
      (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
  (measurePreserving_complexToRealSphereHomeomorph m).symm
    (complexToRealSphereHomeomorph m).toMeasurableEquiv

/-- Circle phase rotation `z ↦ e^{i θ} • z` as a real linear isometry of `ℂᵐ`. -/
def circlePhaseEquiv (m : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) • z
  invFun z := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • z
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv z := by
    dsimp only; rw [smul_smul, ← Complex.exp_add,
      show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
  right_inv z := by
    dsimp only; rw [smul_smul, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
  norm_map' z := by
    change ‖Complex.exp ((θ : ℂ) * Complex.I) • z‖ = ‖z‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp, grind =]
theorem circlePhaseEquiv_apply {m : ℕ} (θ : ℝ) (z : EuclideanSpace ℂ (Fin m)) :
    circlePhaseEquiv m θ z = Complex.exp ((θ : ℂ) * Complex.I) • z := rfl

/-- Circle phase rotation restricted to the unit sphere `S^{2m-1} ⊂ ℂᵐ`. -/
def circlePhaseSphereHomeomorph (m : ℕ) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin m)) 1 :=
  (circlePhaseEquiv m θ).unitSphereIsometryEquiv.toHomeomorph

@[simp, grind =]
theorem coe_circlePhaseSphereHomeomorph_apply {m : ℕ} (θ : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    (circlePhaseSphereHomeomorph m θ ζ : EuclideanSpace ℂ (Fin m)) = circlePhaseEquiv m θ ζ :=
  (circlePhaseEquiv m θ).coe_unitSphereIsometryEquiv_apply ζ

/-- Circle phase rotation preserves `volume.toSphere` on `EuclideanSpace ℂ (Fin m)`. -/
theorem measurePreserving_circlePhaseSphereHomeomorph (m : ℕ) (θ : ℝ) :
    MeasurePreserving (circlePhaseSphereHomeomorph m θ)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere := by
  have hfn : ⇑(circlePhaseSphereHomeomorph m θ) =
      Subtype.map (circlePhaseEquiv m θ) (fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [(circlePhaseEquiv m θ).norm_map, hx]) := by
    ext ζ r; simp
  refine ⟨(circlePhaseSphereHomeomorph m θ).continuous.measurable, ?_⟩
  rw [hfn, (circlePhaseEquiv m θ).map_toSphere, (circlePhaseEquiv m θ).measurePreserving.map_eq]

/-- `volume.toSphere` on `EuclideanSpace ℂ (Fin m)` is positive on nonempty open sets. -/
scoped instance instIsOpenPosMeasureComplexToSphereVolume (m : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere.IsOpenPosMeasure := by
  rw [← (measurePreserving_complexToRealSphereHomeomorph_symm m).map_eq]
  exact (complexToRealSphereHomeomorph m).symm.continuous.isOpenPosMeasure_map
    (complexToRealSphereHomeomorph m).symm.surjective

end ComplexToReal

/-! ### Section 2: Bidegree, bihomogeneous submodules, complex Laplacian, and Fischer splitting -/

section Bihomogeneous

/-- Holomorphic degree `∑ r, s (Sum.inl r)` of `s : (Fin m ⊕ Fin m) →₀ ℕ`. -/
def holoDeg {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) : ℕ := ∑ r : Fin m, s (Sum.inl r)

theorem holoDeg_def {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    holoDeg s = ∑ r : Fin m, s (Sum.inl r) := rfl

/-- Antiholomorphic degree `∑ r, s (Sum.inr r)` of `s : (Fin m ⊕ Fin m) →₀ ℕ`. -/
def antiHoloDeg {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) : ℕ := ∑ r : Fin m, s (Sum.inr r)

theorem antiHoloDeg_def {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    antiHoloDeg s = ∑ r : Fin m, s (Sum.inr r) := rfl

/-- Total degree splits as `holoDeg s + antiHoloDeg s`. -/
theorem holoDeg_add_antiHoloDeg {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    holoDeg s + antiHoloDeg s = s.degree := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, holoDeg, antiHoloDeg]

private lemma weight_one_zero {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    Finsupp.weight (Sum.elim (1 : Fin m → ℕ) (0 : Fin m → ℕ)) s = holoDeg s := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type]
  simp [holoDeg]

private lemma weight_zero_one {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    Finsupp.weight (Sum.elim (0 : Fin m → ℕ) (1 : Fin m → ℕ)) s = antiHoloDeg s := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type]
  simp [antiHoloDeg]

/-- `(j, k)`-bihomogeneity: every monomial in `P.support` has bidegree `(j, k)`. -/
def IsBihomogeneous {m : ℕ} (j k : ℕ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) : Prop :=
  ∀ s ∈ P.support, holoDeg s = j ∧ antiHoloDeg s = k

private lemma isBihomogeneous_iff_weighted {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} :
    IsBihomogeneous j k P ↔
      P.IsWeightedHomogeneous (Sum.elim (1 : Fin m → ℕ) (0 : Fin m → ℕ)) j ∧
        P.IsWeightedHomogeneous (Sum.elim (0 : Fin m → ℕ) (1 : Fin m → ℕ)) k := by
  simp only [IsBihomogeneous, IsWeightedHomogeneous, mem_support_iff, weight_one_zero,
    weight_zero_one, forall_and]

/-- Submodule `B_{j,k}` of `(j, k)`-bihomogeneous polynomials in
`MvPolynomial (Fin m ⊕ Fin m) ℂ`. -/
def bihomogeneousSubmodule (m j k : ℕ) : Submodule ℂ (MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
  weightedHomogeneousSubmodule ℂ (Sum.elim (1 : Fin m → ℕ) (0 : Fin m → ℕ)) j ⊓
    weightedHomogeneousSubmodule ℂ (Sum.elim (0 : Fin m → ℕ) (1 : Fin m → ℕ)) k

@[simp, grind =]
theorem mem_bihomogeneousSubmodule_iff {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} :
    P ∈ bihomogeneousSubmodule m j k ↔ IsBihomogeneous j k P :=
  isBihomogeneous_iff_weighted.symm

/-- Every `(j, k)`-bihomogeneous polynomial is homogeneous of total degree `j + k`. -/
theorem IsBihomogeneous.isHomogeneous {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) : P.IsHomogeneous (j + k) := by
  intro s hs; obtain ⟨hj, hk⟩ := hP s (mem_support_iff.mpr hs)
  change Finsupp.weight (fun _ ↦ 1) s = j + k
  rw [← Finsupp.degree_eq_weight_one, ← holoDeg_add_antiHoloDeg, hj, hk]

instance instFiniteDimensionalBihomogeneousSubmodule (m j k : ℕ) :
    FiniteDimensional ℂ (bihomogeneousSubmodule m j k) :=
  Submodule.finiteDimensional_of_le (show bihomogeneousSubmodule m j k ≤
    homogeneousSubmodule (Fin m ⊕ Fin m) ℂ (j + k) from
      fun _ hP ↦ (mem_bihomogeneousSubmodule_iff.mp hP).isHomogeneous)

theorem IsBihomogeneous.mul {m j₁ k₁ j₂ k₂ : ℕ} {P Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j₁ k₁ P) (hQ : IsBihomogeneous j₂ k₂ Q) :
    IsBihomogeneous (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  rw [isBihomogeneous_iff_weighted] at hP hQ ⊢; exact ⟨hP.1.mul hQ.1, hP.2.mul hQ.2⟩

theorem isBihomogeneous_C (m : ℕ) (c : ℂ) :
    IsBihomogeneous 0 0 (C c : MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
  isBihomogeneous_iff_weighted.mpr ⟨isWeightedHomogeneous_C _ c, isWeightedHomogeneous_C _ c⟩

theorem isBihomogeneous_X_inl {m : ℕ} (r : Fin m) :
    IsBihomogeneous 1 0 (X (Sum.inl r) : MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
  isBihomogeneous_iff_weighted.mpr
    ⟨isWeightedHomogeneous_X ℂ _ (Sum.inl r), isWeightedHomogeneous_X ℂ _ (Sum.inl r)⟩

theorem isBihomogeneous_X_inr {m : ℕ} (r : Fin m) :
    IsBihomogeneous 0 1 (X (Sum.inr r) : MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
  isBihomogeneous_iff_weighted.mpr
    ⟨isWeightedHomogeneous_X ℂ _ (Sum.inr r), isWeightedHomogeneous_X ℂ _ (Sum.inr r)⟩

theorem isBihomogeneous_monomial {m : ℕ} (s : (Fin m ⊕ Fin m) →₀ ℕ) (c : ℂ) :
    IsBihomogeneous (holoDeg s) (antiHoloDeg s) (monomial s c) :=
  isBihomogeneous_iff_weighted.mpr
    ⟨isWeightedHomogeneous_monomial _ s c (weight_one_zero s),
      isWeightedHomogeneous_monomial _ s c (weight_zero_one s)⟩

private lemma pderiv_inl_eq_zero_of_zero {m k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous 0 k P) (r : Fin m) : pderiv (Sum.inl r) P = 0 := by
  rw [P.as_sum, map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp [pderiv_monomial, Finset.sum_eq_zero_iff.mp (hP s hs).1 r (Finset.mem_univ r)]

private lemma pderiv_inr_eq_zero_of_zero {m j : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j 0 P) (r : Fin m) : pderiv (Sum.inr r) P = 0 := by
  rw [P.as_sum, map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp [pderiv_monomial, Finset.sum_eq_zero_iff.mp (hP s hs).2 r (Finset.mem_univ r)]

theorem IsBihomogeneous.pderiv_inl {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) (r : Fin m) :
    IsBihomogeneous (j - 1) k (pderiv (Sum.inl r) P) := by
  rcases j with _ | j
  · rw [pderiv_inl_eq_zero_of_zero hP r]; intro s hs; simp at hs
  · rw [isBihomogeneous_iff_weighted] at hP ⊢
    exact ⟨hP.1.pderiv (by simp), hP.2.pderiv (by simp)⟩

theorem IsBihomogeneous.pderiv_inr {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) (r : Fin m) :
    IsBihomogeneous j (k - 1) (pderiv (Sum.inr r) P) := by
  rcases k with _ | k
  · rw [pderiv_inr_eq_zero_of_zero hP r]; intro s hs; simp at hs
  · rw [isBihomogeneous_iff_weighted] at hP ⊢
    exact ⟨hP.1.pderiv (by simp), hP.2.pderiv (by simp)⟩

/-- Exact binomial `ℂ`-dimension of `bihomogeneousSubmodule m j k`:
`(m + j - 1).choose j * (m + k - 1).choose k`. -/
theorem finrank_bihomogeneousSubmodule (m j k : ℕ) :
    Module.finrank ℂ (bihomogeneousSubmodule m j k) =
      (m + j - 1).choose j * (m + k - 1).choose k := by
  classical
  let A := (Finset.univ : Finset (Fin m)).finsuppAntidiag j
  let B := (Finset.univ : Finset (Fin m)).finsuppAntidiag k
  let e : ↥{s : (Fin m ⊕ Fin m) →₀ ℕ | holoDeg s = j ∧ antiHoloDeg s = k} ≃ ↥A × ↥B :=
    { toFun := fun s ↦
        (⟨(Finsupp.sumFinsuppEquivProdFinsupp s.val).1, Finset.mem_finsuppAntidiag.mpr
          ⟨(Finset.sum_congr rfl fun r _ ↦
              Finsupp.fst_sumFinsuppEquivProdFinsupp s.val r).trans s.property.1,
            Finset.subset_univ _⟩⟩,
         ⟨(Finsupp.sumFinsuppEquivProdFinsupp s.val).2, Finset.mem_finsuppAntidiag.mpr
          ⟨(Finset.sum_congr rfl fun r _ ↦
              Finsupp.snd_sumFinsuppEquivProdFinsupp s.val r).trans s.property.2,
            Finset.subset_univ _⟩⟩)
      invFun := fun ab ↦
        ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (ab.1.val, ab.2.val),
          by simpa [holoDeg] using (Finset.mem_finsuppAntidiag.mp ab.1.property).1,
          by simpa [antiHoloDeg] using (Finset.mem_finsuppAntidiag.mp ab.2.property).1⟩
      left_inv := fun s ↦ Subtype.ext (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply s.val)
      right_inv := fun ab ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst
          (Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (ab.1.val, ab.2.val))))
        (Subtype.ext (congrArg Prod.snd
          (Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (ab.1.val, ab.2.val)))) }
  have hres : bihomogeneousSubmodule m j k =
      restrictSupport ℂ {s : (Fin m ⊕ Fin m) →₀ ℕ | holoDeg s = j ∧ antiHoloDeg s = k} := by
    ext P; simp [mem_restrictSupport_iff, Set.subset_def, IsBihomogeneous]
  rw [hres, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ _), Nat.card_congr e,
    Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, A, B,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    Nat.multichoose_eq]

/-- The `(j, k)`-bihomogeneous component of `P : MvPolynomial (Fin m ⊕ Fin m) ℂ`. -/
def bihomogeneousComponent {m : ℕ} (j k : ℕ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  ∑ s ∈ P.support with holoDeg s = j ∧ antiHoloDeg s = k, monomial s (P.coeff s)

theorem isBihomogeneous_bihomogeneousComponent {m : ℕ} (j k : ℕ)
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    IsBihomogeneous j k (bihomogeneousComponent j k P) := by
  rw [bihomogeneousComponent, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun s hs ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.mp hs).2; exact isBihomogeneous_monomial s (P.coeff s)

/-- Every homogeneous polynomial of total degree `d` splits over the antidiagonal of `(j, k)`. -/
theorem sum_bihomogeneousComponent_eq_of_isHomogeneous {m d : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : P.IsHomogeneous d) :
    ∑ p ∈ Finset.antidiagonal d, bihomogeneousComponent p.1 p.2 P = P := by
  classical
  simp only [bihomogeneousComponent]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := Finset.antidiagonal d)
    (g := fun s ↦ (holoDeg s, antiHoloDeg s)) (f := fun s ↦ monomial s (P.coeff s))
    (fun s hs ↦ Finset.mem_antidiagonal.mpr <| by
      rw [holoDeg_add_antiHoloDeg, Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hs))
  exact (Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr (by ext s; simp [Prod.ext_iff]) fun _ _ ↦ rfl).symm.trans
      (hfib.trans P.as_sum.symm)

/-- The complex Laplacian `Δ_ℂ = ∑ r, ∂_{z_r} ∂_{w_r}` on `MvPolynomial (Fin m ⊕ Fin m) ℂ`. -/
def complexLaplacian (m : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  ∑ r : Fin m, (pderiv (Sum.inl r)).toLinearMap ∘ₗ (pderiv (Sum.inr r)).toLinearMap

@[simp]
theorem complexLaplacian_apply {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    complexLaplacian m P = ∑ r : Fin m, pderiv (Sum.inl r) (pderiv (Sum.inr r) P) := by
  simp [complexLaplacian]

theorem IsBihomogeneous.complexLaplacian {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) :
    IsBihomogeneous (j - 1) (k - 1) (MvPolynomial.complexLaplacian m P) := by
  rw [complexLaplacian_apply, ← mem_bihomogeneousSubmodule_iff]
  exact Submodule.sum_mem _ fun r _ ↦
    mem_bihomogeneousSubmodule_iff.mpr ((hP.pderiv_inr r).pderiv_inl r)

theorem IsBihomogeneous.complexLaplacian_eq_zero_of_left_zero {m k : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : IsBihomogeneous 0 k P) :
    MvPolynomial.complexLaplacian m P = 0 := by
  rw [complexLaplacian_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [pderiv_comm, pderiv_inl_eq_zero_of_zero hP r, map_zero]

theorem IsBihomogeneous.complexLaplacian_eq_zero_of_right_zero {m j : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : IsBihomogeneous j 0 P) :
    MvPolynomial.complexLaplacian m P = 0 := by
  rw [complexLaplacian_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [pderiv_inr_eq_zero_of_zero hP r, map_zero]

/-- The Hermitian radius-squared polynomial `∑ r, z_r w_r`. -/
def normSqPoly (m : ℕ) : MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  ∑ r : Fin m, X (Sum.inl r) * X (Sum.inr r)

theorem normSqPoly_def (m : ℕ) :
    normSqPoly m = ∑ r : Fin m, X (Sum.inl r) * X (Sum.inr r) := rfl

theorem isBihomogeneous_normSqPoly (m : ℕ) : IsBihomogeneous 1 1 (normSqPoly m) := by
  rw [normSqPoly, ← mem_bihomogeneousSubmodule_iff]
  exact Submodule.sum_mem _ fun r _ ↦ mem_bihomogeneousSubmodule_iff.mpr <| by
    simpa using (isBihomogeneous_X_inl r).mul (isBihomogeneous_X_inr r)

theorem normSqPoly_ne_zero {m : ℕ} [NeZero m] : normSqPoly m ≠ 0 := by
  intro h; let h0 : Fin m := ⟨0, NeZero.pos m⟩
  have hev := congrArg (eval (Sum.elim (Pi.single h0 (1 : ℂ)) (Pi.single h0 (1 : ℂ)))) h
  simp only [normSqPoly, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, map_zero] at hev
  rw [Finset.sum_eq_single h0 (fun r _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)] at hev
  simp at hev

/-- **Fundamental `sl₂` commutator identity**: for `(j, k)`-bihomogeneous `P`,
`Δ_ℂ (normSqPoly m * P) = normSqPoly m * Δ_ℂ P + (m + j + k : ℂ) • P`. -/
theorem complexLaplacian_normSqPoly_mul {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) :
    complexLaplacian m (normSqPoly m * P) =
      normSqPoly m * complexLaplacian m P + (m + j + k : ℂ) • P := by
  have he1 : ∑ r : Fin m, X (Sum.inl r) * pderiv (Sum.inl r) P = j • P := by
    simpa [Fintype.sum_sum_type] using
      (isBihomogeneous_iff_weighted.mp hP).1.sum_weight_X_mul_pderiv
  have he2 : ∑ r : Fin m, X (Sum.inr r) * pderiv (Sum.inr r) P = k • P := by
    simpa [Fintype.sum_sum_type] using
      (isBihomogeneous_iff_weighted.mp hP).2.sum_weight_X_mul_pderiv
  have hpi (r : Fin m) : pderiv (Sum.inl r) (normSqPoly m) = X (Sum.inr r) := by
    rw [normSqPoly, map_sum, Finset.sum_eq_single r (fun r' _ hne ↦ by
      rw [pderiv_mul, pderiv_X_of_ne (by simpa using hne), pderiv_X_of_ne (by simp)]; simp)
      (by simp)]; simp
  have hpj (r : Fin m) : pderiv (Sum.inr r) (normSqPoly m) = X (Sum.inl r) := by
    rw [normSqPoly, map_sum, Finset.sum_eq_single r (fun r' _ hne ↦ by
      rw [pderiv_mul, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simpa using hne)]; simp)
      (by simp)]; simp
  have hmul : complexLaplacian m (normSqPoly m * P) = complexLaplacian m (normSqPoly m) * P +
      (∑ r : Fin m, (pderiv (Sum.inl r) (normSqPoly m) * pderiv (Sum.inr r) P +
        pderiv (Sum.inr r) (normSqPoly m) * pderiv (Sum.inl r) P)) +
      normSqPoly m * complexLaplacian m P := by
    simp only [complexLaplacian_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [pderiv_mul, map_add]; ring
  rw [hmul, show complexLaplacian m (normSqPoly m) = (m : MvPolynomial (Fin m ⊕ Fin m) ℂ) by
    rw [complexLaplacian_apply]; simp [hpj]]
  simp only [hpi, hpj, Finset.sum_add_distrib, he1, he2, Algebra.smul_def, map_add, map_natCast,
    eq_natCast]; ring

/-- Submodule `H_{j,k}` of `(j, k)`-bihomogeneous `complexLaplacian`-harmonic polynomials. -/
def biharmonicSubmodule (m j k : ℕ) : Submodule ℂ (MvPolynomial (Fin m ⊕ Fin m) ℂ) :=
  bihomogeneousSubmodule m j k ⊓ LinearMap.ker (complexLaplacian m)

@[simp, grind =]
theorem mem_biharmonicSubmodule_iff {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} :
    P ∈ biharmonicSubmodule m j k ↔ IsBihomogeneous j k P ∧ complexLaplacian m P = 0 := by
  simp [biharmonicSubmodule]

instance instFiniteDimensionalBiharmonicSubmodule (m j k : ℕ) :
    FiniteDimensional ℂ (biharmonicSubmodule m j k) :=
  Submodule.finiteDimensional_of_le inf_le_left

@[simp]
theorem biharmonicSubmodule_zero_left (m k : ℕ) :
    biharmonicSubmodule m 0 k = bihomogeneousSubmodule m 0 k :=
  inf_eq_left.mpr fun _ hP ↦
    (mem_bihomogeneousSubmodule_iff.mp hP).complexLaplacian_eq_zero_of_left_zero

@[simp]
theorem biharmonicSubmodule_zero_right (m j : ℕ) :
    biharmonicSubmodule m j 0 = bihomogeneousSubmodule m j 0 :=
  inf_eq_left.mpr fun _ hP ↦
    (mem_bihomogeneousSubmodule_iff.mp hP).complexLaplacian_eq_zero_of_right_zero

private lemma eq_zero_of_lap_mul_add {m : ℕ} [NeZero m] :
    ∀ {d j k : ℕ} {Q : MvPolynomial (Fin m ⊕ Fin m) ℂ} {c : ℕ}, j + k = d →
      IsBihomogeneous j k Q → complexLaplacian m (normSqPoly m * Q) + c • Q = 0 → Q = 0 := by
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j k Q c hd hQ h
  rw [complexLaplacian_normSqPoly_mul hQ] at h
  set N : ℕ := m + j + k + c
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := NeZero.pos m; omega)
  have hsum : normSqPoly m * complexLaplacian m Q + (N : ℂ) • Q = 0 := by
    simpa only [N, Nat.cast_add, add_smul, Nat.cast_smul_eq_nsmul, add_assoc] using h
  have hQ' : Q = normSqPoly m * (-(N : ℂ)⁻¹ • complexLaplacian m Q) := by
    rw [mul_smul_comm, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hsum,
      inv_smul_smul₀ hN]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hQ', hQ.complexLaplacian_eq_zero_of_left_zero, smul_zero, mul_zero]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [hQ', hQ.complexLaplacian_eq_zero_of_right_zero, smul_zero, mul_zero]
  set Q' := -(N : ℂ)⁻¹ • complexLaplacian m Q
  have hQ'bi : IsBihomogeneous (j - 1) (k - 1) Q' := mem_bihomogeneousSubmodule_iff.mp
    (Submodule.smul_mem _ _ (mem_bihomogeneousSubmodule_iff.mpr hQ.complexLaplacian))
  have hmul : normSqPoly m * (complexLaplacian m (normSqPoly m * Q') + N • Q') = 0 := by
    rw [mul_add, ← hQ', mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ N, ← hQ']; exact hsum
  rw [hQ', ih (j - 1 + (k - 1)) (by omega) rfl hQ'bi
    ((mul_eq_zero.mp hmul).resolve_left normSqPoly_ne_zero), mul_zero]

/-- **Bigraded Fischer decomposition** (disjointness): `H_{j+1, k+1}` and
`normSqPoly m * B_{j, k}` are disjoint (`m ≥ 1`). -/
theorem disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly {m j k : ℕ} [NeZero m] :
    Disjoint (biharmonicSubmodule m (j + 1) (k + 1))
      ((bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m))) := by
  rw [Submodule.disjoint_def]; rintro _ hH ⟨Q, hQ, rfl⟩
  have hz := eq_zero_of_lap_mul_add (c := 0) rfl (mem_bihomogeneousSubmodule_iff.mp hQ)
    (by simpa using (mem_biharmonicSubmodule_iff.mp hH).2)
  rw [LinearMap.mulLeft_apply, hz, mul_zero]

/-- **Bigraded Fischer decomposition** (spanning):
`B_{j+1, k+1} = H_{j+1, k+1} ⊕ normSqPoly m * B_{j, k}` (`m ≥ 1`). -/
theorem biharmonicSubmodule_sup_map_mulLeft_normSqPoly {m j k : ℕ} [NeZero m] :
    biharmonicSubmodule m (j + 1) (k + 1) ⊔
        (bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m)) =
      bihomogeneousSubmodule m (j + 1) (k + 1) := by
  refine le_antisymm (sup_le inf_le_left ?_) fun P hP ↦ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    have hmul : IsBihomogeneous (j + 1) (k + 1) (normSqPoly m * Q) := by
      simpa [add_comm 1] using
        (isBihomogeneous_normSqPoly m).mul (mem_bihomogeneousSubmodule_iff.mp hQ)
    exact mem_bihomogeneousSubmodule_iff.mpr hmul
  · let T : Module.End ℂ (bihomogeneousSubmodule m j k) :=
      (complexLaplacian m ∘ₗ LinearMap.mulLeft ℂ (normSqPoly m)).restrict fun Q hQ ↦ by
        rw [mem_bihomogeneousSubmodule_iff] at hQ ⊢
        simpa [add_comm 1] using ((isBihomogeneous_normSqPoly m).mul hQ).complexLaplacian
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun Q hQ ↦ Subtype.ext <|
      eq_zero_of_lap_mul_add (c := 0) rfl (mem_bihomogeneousSubmodule_iff.mp Q.property)
        (by simpa [T] using congrArg Subtype.val hQ)
    obtain ⟨Q, hQ⟩ := LinearMap.injective_iff_surjective.mp hT
      ⟨complexLaplacian m P, mem_bihomogeneousSubmodule_iff.mpr
        (by simpa using (mem_bihomogeneousSubmodule_iff.mp hP).complexLaplacian)⟩
    have hrQbi : IsBihomogeneous (j + 1) (k + 1) (normSqPoly m * Q.val) := by
      simpa [add_comm 1] using
        (isBihomogeneous_normSqPoly m).mul (mem_bihomogeneousSubmodule_iff.mp Q.property)
    refine Submodule.mem_sup.mpr ⟨P - normSqPoly m * Q.val, mem_biharmonicSubmodule_iff.mpr
      ⟨mem_bihomogeneousSubmodule_iff.mp (Submodule.sub_mem _ hP
        (mem_bihomogeneousSubmodule_iff.mpr hrQbi)),
       by simpa [T, sub_eq_zero] using (congrArg Subtype.val hQ).symm⟩,
      normSqPoly m * Q.val, ⟨Q.val, Q.property, rfl⟩, sub_add_cancel P _⟩

/-- **Full bigraded Fischer decomposition**: `B_{j, k} = ⨆ s ≤ min j k, |z|^{2s} H_{j-s, k-s}`. -/
theorem bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule {m : ℕ} [NeZero m] :
    ∀ j k : ℕ, bihomogeneousSubmodule m j k =
      ⨆ s ≤ min j k, (biharmonicSubmodule m (j - s) (k - s)).map
        (LinearMap.mulLeft ℂ (normSqPoly m ^ s)) := by
  intro j; induction j with
  | zero => intro k; simp [biharmonicSubmodule_zero_left]
  | succ j ih =>
    intro k; rcases k with _ | k
    · simp [biharmonicSubmodule_zero_right]
    · rw [min_add_add_right j k 1, Nat.iSup_le_succ',
        ← biharmonicSubmodule_sup_map_mulLeft_normSqPoly, ih k]
      simp_rw [Submodule.map_iSup, ← Submodule.map_comp, ← LinearMap.mulLeft_mul, ← pow_succ',
        Nat.succ_sub_succ]
      simp

theorem finrank_biharmonicSubmodule_succ_add {m j k : ℕ} [NeZero m] :
    Module.finrank ℂ (biharmonicSubmodule m (j + 1) (k + 1)) +
        Module.finrank ℂ (bihomogeneousSubmodule m j k) =
      Module.finrank ℂ (bihomogeneousSubmodule m (j + 1) (k + 1)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (biharmonicSubmodule m (j + 1) (k + 1))
    ((bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m)))
  rwa [biharmonicSubmodule_sup_map_mulLeft_normSqPoly,
    disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly.eq_bot, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ normSqPoly_ne_zero) _).finrank_eq,
    eq_comm] at h

/-- Exact binomial-difference dimension formula for `H_{j, k}` (`m ≥ 1`, `j ≥ 1`, `k ≥ 1`). -/
theorem finrank_biharmonicSubmodule_of_pos {m j k : ℕ} [NeZero m] (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Module.finrank ℂ (biharmonicSubmodule m j k) =
      (m + j - 1).choose j * (m + k - 1).choose k -
        (m + j - 2).choose (j - 1) * (m + k - 2).choose (k - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := finrank_biharmonicSubmodule_succ_add (m := m) (j := j') (k := k')
  rw [finrank_bihomogeneousSubmodule, finrank_bihomogeneousSubmodule] at h
  simp only [Nat.add_sub_cancel, show m + (j' + 1) - 2 = m + j' - 1 by omega,
    show m + (k' + 1) - 2 = m + k' - 1 by omega]; omega

/-- Cleared-denominator factorial dimension formula on `S^{2n+1} ⊂ ℂ^{n+1}` (`n ≥ 1`):
`finrank ℂ H_{j,k} * (n! (n-1)! j! k!) = (j+n-1)! (k+n-1)! (n + j + k)`. -/
theorem finrank_biharmonicSubmodule_mul_factorial {n : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule (n + 1) j k) *
        (n.factorial * (n - 1).factorial * j.factorial * k.factorial) =
      (j + n - 1).factorial * (k + n - 1).factorial * (n + j + k) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hcho (a : ℕ) : (a + (r + 1)).choose a * a.factorial * (r + 1).factorial =
      (a + r + 1) * (a + r).factorial := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial (r + 1) a
    rw [add_comm (r + 1) a] at h1
    rw [mul_right_comm _ a.factorial, h1, show a + (r + 1) = (a + r) + 1 by omega,
      Nat.factorial_succ]
  rcases j with _ | j
  · rw [biharmonicSubmodule_zero_left, finrank_bihomogeneousSubmodule]
    simp only [Nat.add_sub_cancel, zero_add, Nat.choose_zero_right, one_mul, Nat.factorial_zero,
      mul_one, show r + 1 + 1 + k - 1 = k + (r + 1) by omega, show k + (r + 1) - 1 = k + r by omega]
    calc _ = ((k + (r + 1)).choose k * k.factorial * (r + 1).factorial) * r.factorial := by ring
      _ = _ := by rw [hcho k]; ring
  · rcases k with _ | k
    · rw [biharmonicSubmodule_zero_right, finrank_bihomogeneousSubmodule]
      simp only [Nat.add_sub_cancel, add_zero, zero_add, Nat.choose_zero_right, mul_one,
        Nat.factorial_zero, show r + 1 + 1 + (j + 1) - 1 = (j + 1) + (r + 1) by omega,
        show j + 1 + (r + 1) - 1 = j + 1 + r by omega]
      calc _ = (((j + 1) + (r + 1)).choose (j + 1) * (j + 1).factorial * (r + 1).factorial) *
            r.factorial := by ring
        _ = _ := by rw [hcho (j + 1)]; ring
    · have hadd := finrank_biharmonicSubmodule_succ_add (m := r + 2) (j := j) (k := k)
      rw [finrank_bihomogeneousSubmodule, finrank_bihomogeneousSubmodule] at hadd
      simp only [show r + 2 + j - 1 = j + (r + 1) by omega,
        show r + 2 + k - 1 = k + (r + 1) by omega,
        show r + 2 + (j + 1) - 1 = (j + 1) + (r + 1) by omega,
        show r + 2 + (k + 1) - 1 = (k + 1) + (r + 1) by omega] at hadd
      set D := (r + 1).factorial * r.factorial * (j + 1).factorial * (k + 1).factorial
      have hD : (r + 1) * D =
          (r + 1).factorial * (r + 1).factorial * (j + 1).factorial * (k + 1).factorial := by
        dsimp [D]; rw [Nat.factorial_succ r]; ring
      have hmul := congrArg (· * ((r + 1) * D)) hadd
      rw [Nat.add_mul, hD] at hmul
      have h1 : (j + (r + 1)).choose j * (k + (r + 1)).choose k *
          ((r + 1).factorial * (r + 1).factorial * (j + 1).factorial * (k + 1).factorial) =
          (j + 1 + r).factorial * (k + 1 + r).factorial * ((j + 1) * (k + 1)) := by
        rw [Nat.factorial_succ j, Nat.factorial_succ k, show j + 1 + r = (j + r) + 1 by omega,
          show k + 1 + r = (k + r) + 1 by omega, Nat.factorial_succ (j + r),
          Nat.factorial_succ (k + r)]
        calc _ = ((j + (r + 1)).choose j * j.factorial * (r + 1).factorial) *
              ((k + (r + 1)).choose k * k.factorial * (r + 1).factorial) *
              ((j + 1) * (k + 1)) := by ring
          _ = _ := by rw [hcho j, hcho k]
      have h2 : ((j + 1) + (r + 1)).choose (j + 1) * ((k + 1) + (r + 1)).choose (k + 1) *
          ((r + 1).factorial * (r + 1).factorial * (j + 1).factorial * (k + 1).factorial) =
          (j + 1 + r).factorial * (k + 1 + r).factorial *
            ((j + 1 + r + 1) * (k + 1 + r + 1)) := by
        calc _ = (((j + 1) + (r + 1)).choose (j + 1) * (j + 1).factorial * (r + 1).factorial) *
              (((k + 1) + (r + 1)).choose (k + 1) * (k + 1).factorial * (r + 1).factorial) := by
                ring
          _ = _ := by rw [hcho (j + 1), hcho (k + 1)]; ring
      rw [h1, h2] at hmul
      have hcancel : (r + 1) *
          (Module.finrank ℂ (biharmonicSubmodule (r + 2) (j + 1) (k + 1)) * D) =
          (r + 1) * ((j + 1 + r).factorial * (k + 1 + r).factorial *
            (r + 1 + (j + 1) + (k + 1))) := by
        rw [show Module.finrank ℂ (biharmonicSubmodule (r + 2) (j + 1) (k + 1)) *
            ((r + 1).factorial * (r + 1).factorial * (j + 1).factorial * (k + 1).factorial) =
            (r + 1) * (Module.finrank ℂ (biharmonicSubmodule (r + 2) (j + 1) (k + 1)) * D) by
              rw [← hD]; ring,
          show (j + 1 + r + 1) * (k + 1 + r + 1) =
            (j + 1) * (k + 1) + (r + 1) * (r + 1 + (j + 1) + (k + 1)) by ring, Nat.mul_add] at hmul
        linarith
      simpa only [Nat.add_sub_cancel, show j + 1 + (r + 1) - 1 = j + 1 + r by omega,
        show k + 1 + (r + 1) - 1 = k + 1 + r by omega] using
        Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hcancel

/-- **Exact closed-form factorial dimension formula** on `S^{2n+1} ⊂ ℂ^{n+1}` (`n ≥ 1`). -/
theorem finrank_biharmonicSubmodule_eq_factorial_div {n : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule (n + 1) j k) =
      (j + n - 1).factorial * (k + n - 1).factorial * (n + j + k) /
        (n.factorial * (n - 1).factorial * j.factorial * k.factorial) := by
  have hpos : 0 < n.factorial * (n - 1).factorial * j.factorial * k.factorial := by positivity
  rw [← finrank_biharmonicSubmodule_mul_factorial hn j k, Nat.mul_div_cancel _ hpos]

@[simp]
theorem finrank_biharmonicSubmodule_zero_left (m k : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m 0 k) = (m + k - 1).choose k := by
  rw [biharmonicSubmodule_zero_left, finrank_bihomogeneousSubmodule]; simp

@[simp]
theorem finrank_biharmonicSubmodule_zero_right (m j : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m j 0) = (m + j - 1).choose j := by
  rw [biharmonicSubmodule_zero_right, finrank_bihomogeneousSubmodule]; simp

theorem finrank_biharmonicSubmodule_zero_zero (m : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m 0 0) = 1 := by simp

theorem finrank_biharmonicSubmodule_zero_one (m : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m 0 1) = m := by simp

theorem finrank_biharmonicSubmodule_one_zero (m : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m 1 0) = m := by simp

theorem finrank_biharmonicSubmodule_two_zero (m : ℕ) :
    Module.finrank ℂ (biharmonicSubmodule m 2 0) = m * (m + 1) / 2 := by
  rw [finrank_biharmonicSubmodule_zero_right]
  rcases m with _ | m
  · simp
  · rw [show m + 1 + 2 - 1 = (m + 1) + 1 by omega, Nat.choose_two_right, Nat.add_sub_cancel,
      mul_comm]

theorem finrank_biharmonicSubmodule_one_one {m : ℕ} [NeZero m] :
    Module.finrank ℂ (biharmonicSubmodule m 1 1) = m ^ 2 - 1 := by
  simpa [sq, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] using
    finrank_biharmonicSubmodule_of_pos (m := m) (j := 1) (k := 1) le_rfl le_rfl

end Bihomogeneous

end MvPolynomial
