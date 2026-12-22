module

public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
import PaperLib.Analysis.OperatorAlgebraClassification.MatrixStability
import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Stability of $K_0$ and $K_1$ under Compact Stabilization

Proves that for every (possibly non-unital) complex $C^*$-algebra $A$:
1. Non-unital matrix stability: the upper-left corner inclusion
   $A \hookrightarrow M_k(A)$ ($k \ge 1$) induces bijections on `NonUnitalK0` and `NonUnitalK1`.
2. Compact stability: the upper-left corner inclusion
   `CompactStabilization.cornerToCompact A : A →⋆ₙₐ[ℂ] CompactStabilization A`
   induces bijections on `NonUnitalK0` and `NonUnitalK1`.

## Main declarations

- `NonUnitalK0.map_cornerInclusion_bijective_nonunital`: non-unital matrix stability for $K_0$.
- `NonUnitalK1.map_cornerInclusion_bijective_nonunital`: non-unital matrix stability for $K_1$.
- `NonUnitalK1.map_cornerToCompact_bijective`: compact stability for $K_1$.
- `NonUnitalK0.map_cornerToCompact_bijective`: compact stability for $K_0$.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

section CompactStabilityHelpers

/-! ### Entrywise Matrix Homomorphisms and Non-Unital Matrix Stability -/

private def cstarMatrixMapU {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (k : ℕ) (φ : D₁ →⋆ₐ[ℂ] D₂) :
    CStarMatrix (Fin k) (Fin k) D₁ →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) D₂ where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ φ (M i j)
  map_one' := by
    ext i j
    change φ ((1 : CStarMatrix (Fin k) (Fin k) D₁) i j) = (1 : CStarMatrix (Fin k) (Fin k) D₂) i j
    simp only [CStarMatrix.one_apply]
    split_ifs <;> simp
  map_mul' M N := by
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    ext i j
    change φ ((algebraMap ℂ (CStarMatrix (Fin k) (Fin k) D₁) c) i j) =
      (algebraMap ℂ (CStarMatrix (Fin k) (Fin k) D₂) c) i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply]
    split_ifs <;> simp
  map_star' M := by
    ext i j
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_star]

private lemma cstarMatrixMapU_apply {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (k : ℕ) (φ : D₁ →⋆ₐ[ℂ] D₂) (M : CStarMatrix (Fin k) (Fin k) D₁) (i j : Fin k) :
    cstarMatrixMapU k φ M i j = φ (M i j) := rfl

private lemma cstarMatrixMapU_injective {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (k : ℕ) {φ : D₁ →⋆ₐ[ℂ] D₂} (hφ : Function.Injective φ) :
    Function.Injective (cstarMatrixMapU k φ) := fun _ _ h ↦
  CStarMatrix.ext fun i j ↦ hφ (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)

private lemma bijective_of_splitExact_comm
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    {j₁ : A₁ →+ B₁} {q₁ : B₁ →+ C₁} {j₂ : A₂ →+ B₂} {q₂ : B₂ →+ C₂}
    {fA : A₁ →+ A₂} {fB : B₁ →+ B₂} {fC : C₁ →+ C₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hex₁ : ∀ x, q₁ x = 0 ↔ x ∈ Set.range j₁)
    (hqj₂ : ∀ x, q₂ (j₂ x) = 0)
    (hcomm1 : ∀ x, j₂ (fA x) = fB (j₁ x))
    (hcomm2 : ∀ x, q₂ (fB x) = fC (q₁ x))
    (hfB : Function.Bijective fB) (hfC : Function.Injective fC) :
    Function.Bijective fA := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · exact hj₁ (hfB.1 (by rw [← hcomm1, ← hcomm1, h]))
  · obtain ⟨w, hw⟩ := hfB.2 (j₂ y)
    have hq1w : q₁ w = 0 := hfC (by rw [map_zero, ← hcomm2, hw, hqj₂])
    obtain ⟨x, rfl⟩ := (hex₁ w).mp hq1w
    exact ⟨x, hj₂ (by rw [hcomm1, hw])⟩

private lemma unitization_splitExact_data (A : Type*) [NonUnitalCStarAlgebra A] :
    let j₁ := Unitization.inrNonUnitalStarAlgHom ℂ A
    let q₁ := (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
    let s₁ := (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
    Function.Injective j₁ ∧ (∀ z, q₁ (s₁ z) = z) ∧
      ∀ x : Unitization ℂ A, q₁ x = 0 ↔ x ∈ Set.range j₁ := by
  refine ⟨Unitization.inr_injective, fun c ↦ by
      change (Unitization.fstStarAlgHom ℂ A) (algebraMap ℂ (Unitization ℂ A) c) = c
      simp [Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl], fun x ↦ ?_⟩
  constructor
  · intro h
    refine ⟨x.snd, ?_⟩
    change Unitization.inr x.snd = x
    have hx := (Unitization.inl_fst_add_inr_snd_eq x).symm
    have hfst : x.fst = 0 := by simpa [Unitization.fstStarAlgHom_apply] using h
    rw [hfst, Unitization.inl_zero, zero_add] at hx
    exact hx.symm
  · rintro ⟨a, rfl⟩
    change (Unitization.fstStarAlgHom ℂ A) (Unitization.inr a) = 0
    simp [Unitization.fstStarAlgHom_apply]

private lemma matrix_unitization_splitExact_data (A : Type*) [NonUnitalCStarAlgebra A] (k : ℕ) :
    let j₂ := CStarMatrix.mapₙₐ (n := Fin k) (Unitization.inrNonUnitalStarAlgHom ℂ A)
    let q₂ := CStarMatrix.mapₙₐ (n := Fin k) (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
    let s₂ := CStarMatrix.mapₙₐ (n := Fin k)
      (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
    Function.Injective j₂ ∧ (∀ z, q₂ (s₂ z) = z) ∧
      ∀ M : CStarMatrix (Fin k) (Fin k) (Unitization ℂ A), q₂ M = 0 ↔ M ∈ Set.range j₂ := by
  refine ⟨fun _ _ h ↦ CStarMatrix.ext fun i j ↦
      Unitization.inr_injective (congrFun (congrFun h i) j),
    fun M ↦ CStarMatrix.ext fun i j ↦ by
      change (Unitization.fstStarAlgHom ℂ A) (algebraMap ℂ (Unitization ℂ A) (M i j)) = M i j
      simp [Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl],
    fun M ↦ ?_⟩
  constructor
  · intro h
    refine ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (M i j).snd), CStarMatrix.ext fun i j ↦ ?_⟩
    have hij : (M i j).fst = 0 := by
      have h' := congrFun (congrFun h i) j
      simpa [Unitization.fstStarAlgHom_apply] using h'
    have hx := (Unitization.inl_fst_add_inr_snd_eq (M i j)).symm
    rw [hij, Unitization.inl_zero, zero_add] at hx
    exact hx.symm
  · rintro ⟨N, rfl⟩
    exact CStarMatrix.ext fun i j ↦ by
      change (Unitization.fstStarAlgHom ℂ A) (Unitization.inr (N i j)) = 0
      simp [Unitization.fstStarAlgHom_apply]

private lemma cornerInclusion_unitization_comm (A : Type*) [NonUnitalCStarAlgebra A]
    (k : ℕ) [NeZero k] :
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    let j₁ := Unitization.inrNonUnitalStarAlgHom ℂ A
    let q₁ := (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
    let j₂ := CStarMatrix.mapₙₐ (n := Fin k) j₁
    let q₂ := CStarMatrix.mapₙₐ (n := Fin k) q₁
    j₂.comp (cornerInclusion A k) = (cornerInclusion (Unitization ℂ A) k).comp j₁ ∧
      q₂.comp (cornerInclusion (Unitization ℂ A) k) = (cornerInclusion ℂ k).comp q₁ ∧
      q₂.comp j₂ = 0 := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  refine ⟨?_, ?_, ?_⟩
  · refine NonUnitalStarAlgHom.ext fun a ↦ CStarMatrix.ext fun i j ↦ ?_
    change Unitization.inr (cornerInclusion A k a i j) =
      cornerInclusion (Unitization ℂ A) k (Unitization.inr a) i j
    rw [cornerInclusion_apply, cornerInclusion_apply]
    split_ifs <;> simp
  · refine NonUnitalStarAlgHom.ext fun x ↦ CStarMatrix.ext fun i j ↦ ?_
    change (Unitization.fstStarAlgHom ℂ A) (cornerInclusion (Unitization ℂ A) k x i j) =
      cornerInclusion ℂ k (Unitization.fstStarAlgHom ℂ A x) i j
    rw [cornerInclusion_apply, cornerInclusion_apply]
    split_ifs <;> simp
  · refine NonUnitalStarAlgHom.ext fun M ↦ CStarMatrix.ext fun i j ↦ ?_
    change (Unitization.fstStarAlgHom ℂ A) (Unitization.inr (M i j)) = 0
    simp [Unitization.fstStarAlgHom_apply]

/-- Non-unital matrix stability for $K_0$: the upper-left corner inclusion
$A \hookrightarrow M_k(A)$ ($k \ge 1$) induces a bijection on `NonUnitalK0`. -/
theorem NonUnitalK0.map_cornerInclusion_bijective_nonunital (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : ℕ) [NeZero k] :
    Function.Bijective (NonUnitalK0.map (cornerInclusion A k)) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨hj₁, hqs₁, hex₁⟩ := unitization_splitExact_data A
  obtain ⟨hj₂, hqs₂, hex₂⟩ := matrix_unitization_splitExact_data A k
  obtain ⟨hcomm1, hcomm2, hqj₂⟩ := cornerInclusion_unitization_comm A k
  refine bijective_of_splitExact_comm
    (NonUnitalK0.splitExact_injective hj₁ hqs₁ hex₁)
    (NonUnitalK0.splitExact_injective hj₂ hqs₂ hex₂)
    (NonUnitalK0.splitExact_ker_eq_range hj₁ hqs₁ hex₁)
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hqj₂, NonUnitalK0.map_zero_hom,
        AddMonoidHom.zero_apply])
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hcomm1, NonUnitalK0.map_comp,
        AddMonoidHom.comp_apply])
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hcomm2, NonUnitalK0.map_comp,
        AddMonoidHom.comp_apply])
    (NonUnitalK0.map_cornerInclusion_bijective (Unitization ℂ A) k)
    (NonUnitalK0.map_cornerInclusion_bijective ℂ k).1

/-- Non-unital matrix stability for $K_1$: the upper-left corner inclusion
$A \hookrightarrow M_k(A)$ ($k \ge 1$) induces a bijection on `NonUnitalK1`. -/
theorem NonUnitalK1.map_cornerInclusion_bijective_nonunital (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : ℕ) [NeZero k] :
    Function.Bijective (NonUnitalK1.map (cornerInclusion A k)) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨hj₁, hqs₁, hex₁⟩ := unitization_splitExact_data A
  obtain ⟨hj₂, hqs₂, hex₂⟩ := matrix_unitization_splitExact_data A k
  obtain ⟨hcomm1, hcomm2, hqj₂⟩ := cornerInclusion_unitization_comm A k
  refine bijective_of_splitExact_comm
    (NonUnitalK1.splitExact_injective hj₁ hqs₁ hex₁)
    (NonUnitalK1.splitExact_injective hj₂ hqs₂ hex₂)
    (NonUnitalK1.splitExact_ker_eq_range hj₁ hqs₁ hex₁)
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hqj₂, NonUnitalK1.map_zero_hom,
        AddMonoidHom.zero_apply])
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hcomm1, NonUnitalK1.map_comp,
        AddMonoidHom.comp_apply])
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hcomm2, NonUnitalK1.map_comp,
        AddMonoidHom.comp_apply])
    (NonUnitalK1.map_cornerInclusion_bijective (Unitization ℂ A) k)
    (NonUnitalK1.map_cornerInclusion_bijective ℂ k).1

/-! ### Simultaneous Finite-Matrix Approximation -/

private lemma cstarMatrixMapU_sub_entry_inr {B C : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] {p : ℕ} (φ : B →⋆ₙₐ[ℂ] C)
    (x : CStarMatrix (Fin p) (Fin p) (Unitization ℂ C)) (b : Fin p → Fin p → B) (i j : Fin p) :
    (cstarMatrixMapU p (Unitization.starMap φ)
        (CStarMatrix.ofMatrix <| Matrix.of fun r s ↦
          Unitization.inl (x r s).fst + Unitization.inr (b r s)) - x) i j =
      Unitization.inr (φ (b i j) - (x i j).snd) := by
  rw [CStarMatrix.sub_apply, cstarMatrixMapU_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    map_add, Unitization.starMap_inl, Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
  conv_lhs => arg 2; rw [← Unitization.inl_fst_add_inr_snd_eq (x i j)]
  rw [add_sub_add_left_eq_sub, ← Unitization.inr_sub]

private lemma exists_common_cornerMat_approx {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (Unitization ℂ (CompactStabilization A))]
    [StarOrderedRing (Unitization ℂ (CompactStabilization A))]
    {p m : ℕ} (X : Fin m → CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N)
      (Y : Fin m → CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))),
      (∀ k, ‖cstarMatrixMapU p (Unitization.starMap (CompactStabilization.cornerMat A N)) (Y k) -
          X k‖ < ε) ∧
      (∀ k i j, (Y k i j).fst = (X k i j).fst) := by
  let δ : ℝ := ε / ((p * p : ℕ) + 1 : ℝ)
  have hden : (0 : ℝ) < ((p * p : ℕ) + 1 : ℝ) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have happrox : ∀ (k : Fin m) (i j : Fin p),
      ∃ F : FinMat A, ‖CompactStabilization.ofFinMat A F - (X k i j).snd‖ < δ := fun k i j ↦ by
    obtain ⟨F, hdist⟩ :=
      Metric.denseRange_iff.mp (CompactStabilization.denseRange_ofFinMat A) (X k i j).snd δ hδ
    exact ⟨F, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩
  choose F hF using happrox
  let N : ℕ := max 1 (Finset.univ.sup fun q : Fin m × Fin p × Fin p ↦ (F q.1 q.2.1 q.2.2).bound)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNne : NeZero N := ⟨by omega⟩
  let Y : Fin m → CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
    fun k ↦ CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      Unitization.inl (X k i j).fst + Unitization.inr ((F k i j).toMatrix N)
  refine ⟨N, hNne, Y, fun k ↦ ?_, fun k i j ↦ by simp [Y]⟩
  let Z : CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A)) :=
    cstarMatrixMapU p (Unitization.starMap (CompactStabilization.cornerMat A N)) (Y k) - X k
  change ‖Z‖ < ε
  refine (norm_cstarMatrix_le_sum Z).trans_lt ?_
  have hentry (i j : Fin p) : ‖Z i j‖ < δ := by
    have hbd : (F k i j).bound ≤ N :=
      (Finset.le_sup (f := fun q : Fin m × Fin p × Fin p ↦ (F q.1 q.2.1 q.2.2).bound)
        (Finset.mem_univ (k, i, j))).trans (le_max_right _ _)
    have hcm : CompactStabilization.cornerMat A N ((F k i j).toMatrix N) =
        CompactStabilization.ofFinMat A (F k i j) := by
      change CompactStabilization.ofFinMat A (FinMat.ofMatrix N ((F k i j).toMatrix N)) = _
      rw [FinMat.ofMatrix_toMatrix hbd]
    have hdiff : Z i j =
        Unitization.inr (CompactStabilization.ofFinMat A (F k i j) - (X k i j).snd) := by
      rw [show Z i j = _ from cstarMatrixMapU_sub_entry_inr
        (CompactStabilization.cornerMat A N) (X k) (fun r s ↦ (F k r s).toMatrix N) i j, hcm]
    rw [hdiff, Unitization.norm_inr]
    exact hF k i j
  have hsum : ∑ i : Fin p, ∑ j : Fin p, ‖Z i j‖ ≤ (p * p : ℕ) * δ := by
    calc ∑ i : Fin p, ∑ j : Fin p, ‖Z i j‖
        ≤ ∑ _i : Fin p, ∑ _j : Fin p, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hentry i j).le
      _ = (p * p : ℕ) * δ := by simp [Nat.cast_mul, mul_assoc]
  calc ∑ i : Fin p, ∑ j : Fin p, ‖Z i j‖
      ≤ (p * p : ℕ) * δ := hsum
    _ < ((p * p : ℕ) + 1 : ℝ) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-! ### Polar Retraction onto Unitaries -/

private lemma norm_unitary_le_one {D : Type*} [CStarAlgebra D] (u : unitary D) :
    ‖(u : D)‖ ≤ 1 := by
  by_cases h : Nontrivial D
  · have h1 : ‖(1 : D)‖ = 1 := norm_one
    have hsq : ‖(u : D)‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, u.property.1, h1]
    nlinarith [norm_nonneg (u : D)]
  · rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim (u : D) 0, norm_zero]
    exact zero_le_one

private lemma norm_isStarProjection_le_one {D : Type*} [CStarAlgebra D] {p : D}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

private lemma polarUnitary_of_nearUnitary {D : Type*} [CStarAlgebra D]
    {v : D} (h1 : ‖star v * v - 1‖ < 1 / 2) (h2 : ‖v * star v - 1‖ < 1 / 2) :
    ∃ w : unitary D, ‖(w : D) - v‖ ≤ 2 * ‖v‖ * ‖star v * v - 1‖ := by
  let s : D := star v * v
  have hs : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self v
  have hspec : ∀ t ∈ spectrum ℝ s, |t - 1| ≤ ‖s - 1‖ := fun t ht ↦ by
    have hpoly : s - 1 = cfc (fun x : ℝ ↦ x - 1) s := by
      rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) s continuousOn_id continuousOn_const,
        cfc_id' ℝ s hs, cfc_const (1 : ℝ) s, map_one]
    rw [← Real.norm_eq_abs, hpoly]
    exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - 1) s ht
      (continuousOn_id.sub continuousOn_const) hs
  have hgt : ∀ t ∈ spectrum ℝ s, (1 / 2 : ℝ) < t := fun t ht ↦ by
    have := hspec t ht
    rw [abs_le] at this
    linarith
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  have hf_cont : ContinuousOn f (spectrum ℝ s) :=
    ContinuousOn.inv₀ (Real.continuous_sqrt.continuousOn) fun t ht ↦
      (Real.sqrt_pos.mpr (by linarith [hgt t ht])).ne'
  let h0 : D := cfc f s
  have hh0_sa : IsSelfAdjoint h0 := by cfc_tac
  have h0_sq_s : h0 * s * h0 = 1 := by
    have hmul1 : h0 * s = cfc (fun t : ℝ ↦ f t * t) s := by
      conv_lhs => rw [show s = cfc (fun t : ℝ ↦ t) s from (cfc_id' ℝ s hs).symm]
      exact (cfc_mul f (fun t : ℝ ↦ t) s hf_cont continuousOn_id).symm
    have hmul2 : h0 * s * h0 = cfc (fun t : ℝ ↦ f t * t * f t) s := by
      rw [hmul1]
      exact (cfc_mul (fun t : ℝ ↦ f t * t) f s (hf_cont.mul continuousOn_id) hf_cont).symm
    rw [hmul2]
    have hcongr : cfc (fun t : ℝ ↦ f t * t * f t) s = cfc (fun _ : ℝ ↦ (1 : ℝ)) s :=
      cfc_congr fun t ht ↦ by
        have ht0 : 0 < t := by linarith [hgt t ht]
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        dsimp only [f]
        field_simp [hne]
        linarith [hsq]
    rw [hcongr, cfc_const (1 : ℝ) s, map_one]
  let w0 : D := v * h0
  have hw1 : star w0 * w0 = 1 := by
    calc star w0 * w0 = star h0 * (star v * v) * h0 := by simp [w0, star_mul, mul_assoc]
      _ = h0 * s * h0 := by rw [hh0_sa.star_eq]
      _ = 1 := h0_sq_s
  have hlt1 : ‖1 - v * star v‖ < 1 := by
    rw [norm_sub_rev]; linarith
  let z : Dˣ := Units.oneSub (1 - v * star v) hlt1
  have hz : (z : D) = v * star v := by
    change 1 - (1 - v * star v) = v * star v
    abel
  let b : D := star v * ↑(z⁻¹)
  have hvb : v * b = 1 := by
    calc v * b = (v * star v) * ↑(z⁻¹) := by simp [b, mul_assoc]
      _ = (z : D) * ↑(z⁻¹) := by rw [hz]
      _ = 1 := z.mul_inv
  have hright : w0 * (s * h0 * b) = 1 := by
    calc w0 * (s * h0 * b) = v * (h0 * s * h0) * b := by simp [w0, mul_assoc]
      _ = v * 1 * b := by rw [h0_sq_s]
      _ = 1 := by rw [mul_one, hvb]
  have hstar_eq : star w0 = s * h0 * b := by
    calc star w0 = star w0 * (w0 * (s * h0 * b)) := by rw [hright, mul_one]
      _ = (star w0 * w0) * (s * h0 * b) := by rw [← mul_assoc]
      _ = s * h0 * b := by rw [hw1, one_mul]
  have hw2 : w0 * star w0 = 1 := by rw [hstar_eq, hright]
  refine ⟨⟨w0, hw1, hw2⟩, ?_⟩
  have hdiff : w0 - v = v * (h0 - 1) := by simp [w0, mul_sub]
  have hh0_sub : h0 - 1 = cfc (fun t : ℝ ↦ f t - 1) s := by
    rw [cfc_sub f (fun _ : ℝ ↦ (1 : ℝ)) s hf_cont continuousOn_const, cfc_const (1 : ℝ) s, map_one]
  have hh0_norm : ‖h0 - 1‖ ≤ 2 * ‖s - 1‖ := by
    rw [hh0_sub]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_gt : (1 / 2 : ℝ) < t := hgt t ht
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt_pos : 0 < Real.sqrt t := by linarith
    have hden_pos : 0 < Real.sqrt t * (1 + Real.sqrt t) := by positivity
    have hdiff_id : (Real.sqrt t)⁻¹ - 1 = (1 - t) / (Real.sqrt t * (1 + Real.sqrt t)) := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
      field_simp [hsqrt_pos.ne', (by linarith : 1 + Real.sqrt t ≠ 0)]
      linarith [hsq]
    rw [Real.norm_eq_abs, show f t - 1 = (Real.sqrt t)⁻¹ - 1 from rfl, hdiff_id, abs_div,
      abs_of_pos hden_pos, abs_sub_comm]
    have hden_ge : (1 / 2 : ℝ) ≤ Real.sqrt t * (1 + Real.sqrt t) := by nlinarith
    have hspec_t : |t - 1| ≤ ‖s - 1‖ := hspec t ht
    rw [div_le_iff₀ hden_pos]
    nlinarith [abs_nonneg (t - 1)]
  calc ‖w0 - v‖ = ‖v * (h0 - 1)‖ := by rw [hdiff]
    _ ≤ ‖v‖ * ‖h0 - 1‖ := norm_mul_le v (h0 - 1)
    _ ≤ ‖v‖ * (2 * ‖s - 1‖) := mul_le_mul_of_nonneg_left hh0_norm (norm_nonneg v)
    _ = 2 * ‖v‖ * ‖s - 1‖ := by ring

private lemma nearUnitary_of_close_to_unitary {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    (φ : D →⋆ₐ[ℂ] E) (hφ : Function.Injective φ)
    {v : D} {u : unitary E} {δ : ℝ} (hδ : δ ≤ 1 / 8) (hclose : ‖φ v - (u : E)‖ < δ) :
    ∃ w : unitary D, ‖φ (w : D) - (u : E)‖ < 6 * δ := by
  have hiso : ∀ x : D, ‖φ x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map φ hφ
  have hu : ‖(u : E)‖ ≤ 1 := norm_unitary_le_one u
  have hδ_pos : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hclose
  have hv_norm : ‖v‖ ≤ 9 / 8 := by
    rw [← hiso v]
    calc ‖φ v‖ = ‖(φ v - (u : E)) + (u : E)‖ := by abel_nf
      _ ≤ ‖φ v - (u : E)‖ + ‖(u : E)‖ := norm_add_le _ _
      _ ≤ 9 / 8 := by linarith
  have hs1 : ‖star v * v - 1‖ ≤ (17 / 8 : ℝ) * δ := by
    rw [← hiso (star v * v - 1), map_sub, map_mul, map_star, map_one]
    have hid : star (φ v) * φ v - 1 =
        star (φ v - (u : E)) * φ v + star (u : E) * (φ v - (u : E)) := by
      have hu1 : star (u : E) * (u : E) = 1 := u.property.1
      rw [← hu1, star_sub, sub_mul, mul_sub]
      abel
    rw [hid]
    calc ‖star (φ v - (u : E)) * φ v + star (u : E) * (φ v - (u : E))‖
        ≤ ‖star (φ v - (u : E)) * φ v‖ + ‖star (u : E) * (φ v - (u : E))‖ := norm_add_le _ _
      _ ≤ ‖star (φ v - (u : E))‖ * ‖φ v‖ + ‖star (u : E)‖ * ‖φ v - (u : E)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖φ v - (u : E)‖ * ‖v‖ + ‖(u : E)‖ * ‖φ v - (u : E)‖ := by
          rw [norm_star, norm_star, hiso v]
      _ ≤ δ * (9 / 8) + 1 * δ := by
          nlinarith [norm_nonneg (φ v - (u : E)), norm_nonneg v, norm_nonneg (u : E)]
      _ = (17 / 8 : ℝ) * δ := by ring
  have hs2 : ‖v * star v - 1‖ ≤ (17 / 8 : ℝ) * δ := by
    rw [← hiso (v * star v - 1), map_sub, map_mul, map_star, map_one]
    have hid : φ v * star (φ v) - 1 =
        (φ v - (u : E)) * star (φ v) + (u : E) * star (φ v - (u : E)) := by
      have hu2 : (u : E) * star (u : E) = 1 := u.property.2
      rw [← hu2, star_sub, sub_mul, mul_sub]
      abel
    rw [hid]
    calc ‖(φ v - (u : E)) * star (φ v) + (u : E) * star (φ v - (u : E))‖
        ≤ ‖(φ v - (u : E)) * star (φ v)‖ + ‖(u : E) * star (φ v - (u : E))‖ := norm_add_le _ _
      _ ≤ ‖φ v - (u : E)‖ * ‖star (φ v)‖ + ‖(u : E)‖ * ‖star (φ v - (u : E))‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖φ v - (u : E)‖ * ‖v‖ + ‖(u : E)‖ * ‖φ v - (u : E)‖ := by
          rw [norm_star, norm_star, hiso v]
      _ ≤ δ * (9 / 8) + 1 * δ := by
          nlinarith [norm_nonneg (φ v - (u : E)), norm_nonneg v, norm_nonneg (u : E)]
      _ = (17 / 8 : ℝ) * δ := by ring
  obtain ⟨w, hw⟩ := polarUnitary_of_nearUnitary (v := v) (by linarith) (by linarith)
  refine ⟨w, ?_⟩
  have h1 : ‖φ (w : D) - φ v‖ ≤ 2 * ‖v‖ * ‖star v * v - 1‖ := by
    rw [← map_sub, hiso]; exact hw
  calc ‖φ (w : D) - (u : E)‖
      = ‖(φ (w : D) - φ v) + (φ v - (u : E))‖ := by abel_nf
    _ ≤ ‖φ (w : D) - φ v‖ + ‖φ v - (u : E)‖ := norm_add_le _ _
    _ < 2 * (9 / 8) * ((17 / 8) * δ) + δ := by
        have hmul : 2 * ‖v‖ * ‖star v * v - 1‖ ≤ 2 * (9 / 8) * ((17 / 8) * δ) := by
          nlinarith [norm_nonneg v, norm_nonneg (star v * v - 1)]
        linarith
    _ < 6 * δ := by linarith

/-! ### Compact Stability for $K_1$ -/

/-- **Compact stability for $K_1$**: the upper-left corner inclusion
`CompactStabilization.cornerToCompact A : A →⋆ₙₐ[ℂ] CompactStabilization A` induces a bijection
on `NonUnitalK1`. -/
theorem NonUnitalK1.map_cornerToCompact_bijective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Bijective (NonUnitalK1.map (CompactStabilization.cornerToCompact A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ (CompactStabilization A)) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CompactStabilization A)) :=
    CStarAlgebra.spectralOrderedRing _
  constructor
  · -- Injectivity
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    refine K1Group.ind (fun {p} u hx ↦ ?_) x hx
    change K1Group.map (Unitization.starMap (CompactStabilization.cornerToCompact A))
      (k1OfUnitary u) = 0 at hx
    rw [K1Group.map_k1OfUnitary,
      show (0 : K1Group (Unitization ℂ (CompactStabilization A))) =
        k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0)
          (Unitization ℂ (CompactStabilization A)))) from rfl,
      k1OfUnitary_eq_k1OfUnitary_iff] at hx
    obtain ⟨q, hpq, h0q, hmem⟩ := hx
    rw [padOne_one, inv_one, mul_one, ← mapMatrixUnitary_padOne] at hmem
    let u' : unitary (CStarMatrix (Fin q) (Fin q) (Unitization ℂ A)) := padOne hpq u
    have hx_eq : k1OfUnitary u = k1OfUnitary u' := (k1OfUnitary_padOne hpq u).symm
    let uK : unitary (CStarMatrix (Fin q) (Fin q) (Unitization ℂ (CompactStabilization A))) :=
      mapMatrixUnitary q (Unitization.starMap (CompactStabilization.cornerToCompact A)) u'
    have huK_mem : uK ∈ pathComponent (1 : unitary (CStarMatrix (Fin q) (Fin q)
        (Unitization ℂ (CompactStabilization A)))) := hmem
    obtain ⟨γ⟩ := mem_pathComponent_iff.mp huK_mem
    let MqK := CStarMatrix (Fin q) (Fin q) (Unitization ℂ (CompactStabilization A))
    have huc : UniformContinuous fun t : unitInterval ↦ (γ t : MqK) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp γ.continuous)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (1 / 16) (by norm_num)
    obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt hδ_pos
    let M : ℕ := M0 + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_inv : 1 / (M : ℝ) < δ := by simpa [M] using hM0
    let ts : Fin (M + 1) → unitInterval := fun k ↦
      ⟨(k.val : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg _) hM_pos.le,
        (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
    have hts_zero : ts 0 = 0 := Subtype.ext (by simp [ts])
    have hts_last : ts (Fin.last M) = 1 :=
      Subtype.ext (by change (M : ℝ) / (M : ℝ) = 1; exact div_self hM_pos.ne')
    have hstep_γ : ∀ k : Fin M,
        ‖(γ (ts k.succ) : MqK) - (γ (ts k.castSucc) : MqK)‖ < 1 / 16 := fun k ↦ by
      have hdist : dist (ts k.succ) (ts k.castSucc) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : (ts k.succ : ℝ) - (ts k.castSucc : ℝ) = 1 / (M : ℝ) := by
          simp only [ts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hsub, abs_of_pos (one_div_pos.mpr hM_pos)]
        exact hM_inv
      simpa only [dist_eq_norm] using hδ hdist
    obtain ⟨N, hNne, V, hV, _⟩ := exists_common_cornerMat_approx (A := A)
      (fun k : Fin (M + 1) ↦ (γ (ts k) : MqK)) (by norm_num : (0 : ℝ) < 1 / 32)
    let φN := cstarMatrixMapU q (Unitization.starMap (CompactStabilization.cornerMat A N))
    have hφN_inj : Function.Injective φN :=
      cstarMatrixMapU_injective q
        (Unitization.starMap_injective (CompactStabilization.cornerMat_injective A N))
    have hretr : ∀ k : Fin (M + 1),
        ∃ w : unitary (CStarMatrix (Fin q) (Fin q)
          (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))),
        ‖φN (w : _) - (γ (ts k) : MqK)‖ < 3 / 16 := fun k ↦ by
      obtain ⟨w, hw⟩ := nearUnitary_of_close_to_unitary φN hφN_inj
        (δ := 1 / 32) (by norm_num) (hV k)
      exact ⟨w, by linarith⟩
    choose w0 hw0 using hretr
    let uN : unitary (CStarMatrix (Fin q) (Fin q)
        (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))) :=
      mapMatrixUnitary q (Unitization.starMap (cornerInclusion A N)) u'
    let w : Fin (M + 1) → unitary (CStarMatrix (Fin q) (Fin q)
        (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))) := fun k ↦
      if k = 0 then 1 else if k = Fin.last M then uN else w0 k
    have hw_dist : ∀ k : Fin (M + 1), ‖φN (w k : _) - (γ (ts k) : MqK)‖ < 3 / 16 := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [w, ↓reduceIte, OneMemClass.coe_one, map_one, hts_zero, γ.source,
          sub_self, norm_zero]
        norm_num
      · by_cases hkM : k = Fin.last M
        · subst hkM
          simp only [w, hk0, ↓reduceIte, hts_last, γ.target]
          have heq : φN (uN : _) = (uK : MqK) := by
            refine CStarMatrix.ext fun i j ↦ ?_
            change Unitization.starMap (CompactStabilization.cornerMat A N)
              (Unitization.starMap (cornerInclusion A N)
                ((u' : CStarMatrix (Fin q) (Fin q) (Unitization ℂ A)) i j)) =
              Unitization.starMap (CompactStabilization.cornerToCompact A)
                ((u' : CStarMatrix (Fin q) (Fin q) (Unitization ℂ A)) i j)
            rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp,
              CompactStabilization.cornerMat_comp_cornerInclusion]
          rw [heq, sub_self, norm_zero]
          norm_num
        · simp only [w, hk0, hkM, ↓reduceIte]
          exact hw0 k
    have hjoined_step : ∀ k : Fin M, Joined (w k.castSucc) (w k.succ) := fun k ↦ by
      refine Unitary.joined (w k.castSucc) (w k.succ) ?_
      rw [← NonUnitalStarAlgHom.norm_map φN hφN_inj, map_sub]
      calc ‖φN (w k.succ : _) - φN (w k.castSucc : _)‖
          = ‖(φN (w k.succ : _) - (γ (ts k.succ) : MqK)) +
              ((γ (ts k.succ) : MqK) - (γ (ts k.castSucc) : MqK)) +
              ((γ (ts k.castSucc) : MqK) - φN (w k.castSucc : _))‖ := by abel_nf
        _ ≤ ‖φN (w k.succ : _) - (γ (ts k.succ) : MqK)‖ +
              ‖(γ (ts k.succ) : MqK) - (γ (ts k.castSucc) : MqK)‖ +
              ‖(γ (ts k.castSucc) : MqK) - φN (w k.castSucc : _)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < 3 / 16 + 1 / 16 + 3 / 16 := by
            have hrev : ‖(γ (ts k.castSucc) : MqK) - φN (w k.castSucc : _)‖ < 3 / 16 := by
              rw [norm_sub_rev]; exact hw_dist k.castSucc
            linarith [hw_dist k.succ, hstep_γ k]
        _ < 2 := by norm_num
    have hjoined_all : ∀ j : ℕ, (hj : j ≤ M) → Joined (w 0) (w ⟨j, Nat.lt_succ_of_le hj⟩) := by
      intro j
      induction j with
      | zero => intro _; exact Joined.refl _
      | succ j ih =>
        intro hj
        exact (ih (Nat.le_of_succ_le hj)).trans
          (hjoined_step ⟨j, Nat.lt_of_succ_le hj⟩)
    have h1uN : Joined (1 : unitary (CStarMatrix (Fin q) (Fin q)
        (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)))) uN := by
      have h := hjoined_all M le_rfl
      have hw0_eq : w 0 = 1 := by simp [w]
      have hwM_eq : w ⟨M, Nat.lt_succ_self M⟩ = uN := by
        have hne : Fin.last M ≠ 0 := fun h0 ↦ by
          have := congrArg Fin.val h0; simp [M] at this
        change w (Fin.last M) = uN
        simp [w, hne]
      rwa [hw0_eq, hwM_eq] at h
    let _ : PartialOrder (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
      CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
      CStarAlgebra.spectralOrderedRing _
    have hmapN : NonUnitalK1.map (cornerInclusion A N) (k1OfUnitary u) = 0 := by
      rw [hx_eq]
      change K1Group.map (Unitization.starMap (cornerInclusion A N)) (k1OfUnitary u') = 0
      rw [K1Group.map_k1OfUnitary]
      exact k1OfUnitary_eq_zero_of_mem_pathComponentOne (mem_pathComponent_iff.mpr h1uN)
    exact (NonUnitalK1.map_cornerInclusion_bijective_nonunital A N).1
      (hmapN.trans (map_zero _).symm)
  · -- Surjectivity
    intro x
    refine K1Group.ind (fun {p} u ↦ ?_) x
    obtain ⟨N, hNne, V, hV, _⟩ := exists_common_cornerMat_approx (A := A)
      (fun _ : Fin 1 ↦ (u : CStarMatrix (Fin p) (Fin p)
        (Unitization ℂ (CompactStabilization A)))) (by norm_num : (0 : ℝ) < 1 / 16)
    let φN := cstarMatrixMapU p (Unitization.starMap (CompactStabilization.cornerMat A N))
    have hφN_inj : Function.Injective φN :=
      cstarMatrixMapU_injective p
        (Unitization.starMap_injective (CompactStabilization.cornerMat_injective A N))
    obtain ⟨w, hw⟩ := nearUnitary_of_close_to_unitary φN hφN_inj (δ := 1 / 16) (by norm_num) (hV 0)
    have hjoined : Joined
        (mapMatrixUnitary p (Unitization.starMap (CompactStabilization.cornerMat A N)) w) u :=
      Unitary.joined _ u (by
        rw [norm_sub_rev]
        exact hw.trans (by norm_num))
    let _ : PartialOrder (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
      CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
      CStarAlgebra.spectralOrderedRing _
    have hK1_eq : NonUnitalK1.map (CompactStabilization.cornerMat A N) (k1OfUnitary w) =
        k1OfUnitary u := by
      change K1Group.map (Unitization.starMap (CompactStabilization.cornerMat A N))
        (k1OfUnitary w) = k1OfUnitary u
      rw [K1Group.map_k1OfUnitary]
      have hmul : (mapMatrixUnitary p (Unitization.starMap (CompactStabilization.cornerMat A N)) w)
          * u⁻¹ ∈ pathComponent 1 := by
        obtain ⟨γ⟩ := hjoined.symm
        exact mem_pathComponent_iff.mpr ⟨{
          toFun := fun t ↦ γ t * u⁻¹
          continuous_toFun := γ.continuous.mul continuous_const
          source' := by simp [γ.source]
          target' := by simp [γ.target] }⟩
      have h0 := k1OfUnitary_eq_zero_of_mem_pathComponentOne hmul
      rw [k1OfUnitary_mul, k1OfUnitary_inv] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    obtain ⟨y, hy⟩ := (NonUnitalK1.map_cornerInclusion_bijective_nonunital A N).2 (k1OfUnitary w)
    refine ⟨y, ?_⟩
    rw [← CompactStabilization.cornerMat_comp_cornerInclusion (A := A) N, NonUnitalK1.map_comp,
      AddMonoidHom.comp_apply, hy, hK1_eq]

/-! ### Compact Stability for $K_0$ -/

private lemma nearProjection_eq_self {D : Type*} [CStarAlgebra D] {p : D}
    (hp : IsStarProjection p) : CStarAlgebra.nearProjection p = p := by
  have h0 : ‖p ^ 2 - p‖ = 0 := by
    rw [sq, hp.isIdempotentElem.eq, sub_self, norm_zero]
  have hle := CStarAlgebra.norm_nearProjection_sub_le hp.isSelfAdjoint (by rw [h0]; norm_num)
  rw [h0, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma map_nearProjection {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (ψ : D₁ →⋆ₐ[ℂ] D₂) {a : D₁} (ha : IsSelfAdjoint a) (ha_near : ‖a ^ 2 - a‖ < 1 / 4) :
    ψ (CStarAlgebra.nearProjection a) = CStarAlgebra.nearProjection (ψ a) := by
  have hnotMem := CStarAlgebra.one_half_notMem_spectrum_of_norm_sq_sub_lt ha ha_near
  have hcont_ind : ContinuousOn ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ a) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
    have hx2 : x = 1 / 2 := by
      have hfr : frontier (Set.Ioi (1 / 2 : ℝ)) = {1 / 2} := frontier_Ioi
      exact Set.mem_singleton_iff.mp (hfr ▸ hx.2)
    exact absurd (hx2 ▸ hx.1) hnotMem
  rw [CStarAlgebra.nearProjection_def, CStarAlgebra.nearProjection_def]
  exact ψ.map_cfc ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) a hcont_ind (map_continuous ψ)
    ha (ha.map ψ)

private lemma mvN_of_unitary_conj_mat {D : Type*} [Ring D] [StarRing D] {p : ℕ}
    {P Q U : Matrix (Fin p) (Fin p) D}
    (hP : IsStarProjection P) (hU1 : Uᴴ * U = 1) (hconj : U * P * Uᴴ = Q) :
    StarProjection.MurrayVonNeumannEquiv P Q := by
  have hPsa : Pᴴ = P := hP.isSelfAdjoint.star_eq
  exact ⟨U * P,
    by
      calc (U * P)ᴴ * (U * P) = Pᴴ * (Uᴴ * U) * P := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pᴴ * P := by rw [hU1, Matrix.mul_one]
        _ = P := by rw [hPsa, hP.isIdempotentElem.eq],
    by
      calc (U * P) * (U * P)ᴴ = U * (P * Pᴴ) * Uᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * P * Uᴴ := by rw [hPsa, hP.isIdempotentElem.eq]
        _ = Q := hconj⟩

private lemma exists_unitary_conj_of_hom_approx {D₁ D₂ : Type*}
    [CStarAlgebra D₁] [CStarAlgebra D₂]
    (φ : D₁ →⋆ₐ[ℂ] D₂) (hφ : Function.Injective φ)
    {P S : D₁} (hP : IsStarProjection P) (hS : IsStarProjection S)
    {U : D₂} (hU1 : star U * U = 1) (hU2 : U * star U = 1) {V : D₁}
    (hφP : φ P = U * φ S * star U)
    (hV : ‖φ V - U‖ < 1 / 16) :
    ∃ Z : unitary D₁, (Z : D₁) * S * star (Z : D₁) = P := by
  let Uu : unitary D₂ := ⟨U, hU1, hU2⟩
  obtain ⟨W, hW0⟩ := nearUnitary_of_close_to_unitary φ hφ (δ := 1 / 16) (u := Uu) (by norm_num) hV
  have hW : ‖φ (W : D₁) - U‖ < 1 / 2 := lt_trans hW0 (by norm_num)
  have hWSW : IsStarProjection ((W : D₁) * S * star (W : D₁)) :=
    { isIdempotentElem := by
        change ((W : D₁) * S * star (W : D₁)) * ((W : D₁) * S * star (W : D₁)) =
          (W : D₁) * S * star (W : D₁)
        calc ((W : D₁) * S * star (W : D₁)) * ((W : D₁) * S * star (W : D₁))
            = (W : D₁) * S * (star (W : D₁) * (W : D₁)) * S * star (W : D₁) := by
              simp only [mul_assoc]
          _ = (W : D₁) * (S * S) * star (W : D₁) := by simp only [W.property.1, mul_one, mul_assoc]
          _ = (W : D₁) * S * star (W : D₁) := by rw [hS.isIdempotentElem.eq]
      isSelfAdjoint := by
        rw [IsSelfAdjoint, star_mul, star_mul, star_star, hS.isSelfAdjoint.star_eq, mul_assoc] }
  have hclose_proj : ‖(W : D₁) * S * star (W : D₁) - P‖ < 1 := by
    rw [← NonUnitalStarAlgHom.norm_map φ hφ, map_sub, map_mul, map_mul, map_star, hφP]
    have hid : φ (W : D₁) * φ S * star (φ (W : D₁)) - U * φ S * star U =
        (φ (W : D₁) - U) * φ S * star (φ (W : D₁)) +
          U * φ S * star (φ (W : D₁) - U) := by
      rw [star_sub, sub_mul, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [hid]
    have hW_norm : ‖φ (W : D₁)‖ ≤ 1 := by
      rw [NonUnitalStarAlgHom.norm_map φ hφ]; exact norm_unitary_le_one W
    have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one Uu
    have hS_norm : ‖φ S‖ ≤ 1 := by
      rw [NonUnitalStarAlgHom.norm_map φ hφ]; exact norm_isStarProjection_le_one hS
    calc ‖(φ (W : D₁) - U) * φ S * star (φ (W : D₁)) +
            U * φ S * star (φ (W : D₁) - U)‖
        ≤ ‖(φ (W : D₁) - U) * φ S * star (φ (W : D₁))‖ +
            ‖U * φ S * star (φ (W : D₁) - U)‖ := norm_add_le _ _
      _ ≤ ‖φ (W : D₁) - U‖ * ‖φ S‖ * ‖star (φ (W : D₁))‖ +
            ‖U‖ * ‖φ S‖ * ‖star (φ (W : D₁) - U)‖ :=
          add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      _ = ‖φ (W : D₁) - U‖ * ‖φ S‖ * ‖φ (W : D₁)‖ +
            ‖U‖ * ‖φ S‖ * ‖φ (W : D₁) - U‖ := by
          rw [norm_star, norm_star]
      _ ≤ ‖φ (W : D₁) - U‖ * 1 * 1 + 1 * 1 * ‖φ (W : D₁) - U‖ := by
          have h1 : ‖φ (W : D₁) - U‖ * ‖φ S‖ * ‖φ (W : D₁)‖ ≤
              ‖φ (W : D₁) - U‖ * 1 * 1 := by gcongr
          have h2 : ‖U‖ * ‖φ S‖ * ‖φ (W : D₁) - U‖ ≤
              1 * 1 * ‖φ (W : D₁) - U‖ := by gcongr
          linarith
      _ < 1 := by linarith
  let _ : PartialOrder D₁ := CStarAlgebra.spectralOrder D₁
  let _ : StarOrderedRing D₁ := CStarAlgebra.spectralOrderedRing D₁
  let Z := hWSW.closeProjUnitary hP hclose_proj
  have hZconj : (Z : D₁) * ((W : D₁) * S * star (W : D₁)) * star (Z : D₁) = P :=
    hWSW.closeProjUnitary_conj hP hclose_proj
  refine ⟨Z * W, ?_⟩
  simpa only [Submonoid.coe_mul, star_mul, mul_assoc] using hZconj

private lemma k0OfProj_eq_of_unitary_conj_mat {D : Type*} [Ring D] [StarRing D] {p : ℕ}
    {P Q U : Matrix (Fin p) (Fin p) D}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU1 : Uᴴ * U = 1) (hconj : U * P * Uᴴ = Q) :
    StarProjection.k0OfProj P hP = StarProjection.k0OfProj Q hQ :=
  StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv (mvN_of_unitary_conj_mat hP hU1 hconj)

private lemma cstarMatrix_unitary_conj_to_k0 {R : Type*} [CStarAlgebra R] {q : ℕ}
    {P S : Matrix (Fin q) (Fin q) R} (hP : IsStarProjection P) (hS : IsStarProjection S)
    {ZW : unitary (CStarMatrix (Fin q) (Fin q) R)}
    (hconj : (ZW : CStarMatrix (Fin q) (Fin q) R) * CStarMatrix.ofMatrix S *
      star (ZW : CStarMatrix (Fin q) (Fin q) R) = CStarMatrix.ofMatrix P) :
    StarProjection.k0OfProj P hP = StarProjection.k0OfProj S hS := by
  have hZWconj : (CStarMatrix.ofMatrix.symm (ZW : CStarMatrix (Fin q) (Fin q) R)) * S *
      (CStarMatrix.ofMatrix.symm (ZW : CStarMatrix (Fin q) (Fin q) R))ᴴ = P := by
    have h' := congrArg CStarMatrix.ofMatrix.symm hconj
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    exact h'
  have hZW1 : (CStarMatrix.ofMatrix.symm (ZW : CStarMatrix (Fin q) (Fin q) R))ᴴ *
      (CStarMatrix.ofMatrix.symm (ZW : CStarMatrix (Fin q) (Fin q) R)) = 1 := by
    have h' := congrArg CStarMatrix.ofMatrix.symm ZW.property.1
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      CStarMatrix.ofMatrix_symm_one] at h'
    exact h'
  exact (k0OfProj_eq_of_unitary_conj_mat hS hP hZW1 hZWconj).symm

private lemma k0OfProj_eq_of_matrix_unitary_approx {R₁ R₂ : Type*}
    [CStarAlgebra R₁] [PartialOrder R₁] [StarOrderedRing R₁]
    [CStarAlgebra R₂] [PartialOrder R₂] [StarOrderedRing R₂] {q : ℕ}
    (f : R₁ →⋆ₐ[ℂ] R₂) (hf : Function.Injective f)
    {P S : Matrix (Fin q) (Fin q) R₁} (hP : IsStarProjection P) (hS : IsStarProjection S)
    {U : Matrix (Fin q) (Fin q) R₂} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hUconj : U * S.map f * Uᴴ = P.map f)
    {V : CStarMatrix (Fin q) (Fin q) R₁}
    (hV : ‖cstarMatrixMapU q f V - CStarMatrix.ofMatrix U‖ < 1 / 16) :
    StarProjection.k0OfProj P hP = StarProjection.k0OfProj S hS := by
  have hU_M1 : star (CStarMatrix.ofMatrix U) * CStarMatrix.ofMatrix U = 1 :=
    CStarMatrix.ofMatrix.symm.injective (by
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
        Equiv.symm_apply_apply, CStarMatrix.ofMatrix_symm_one]
      exact hU1)
  have hU_M2 : CStarMatrix.ofMatrix U * star (CStarMatrix.ofMatrix U) = 1 :=
    CStarMatrix.ofMatrix.symm.injective (by
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
        Equiv.symm_apply_apply, CStarMatrix.ofMatrix_symm_one]
      exact hU2)
  have hφ_PS : cstarMatrixMapU q f (CStarMatrix.ofMatrix P) =
      CStarMatrix.ofMatrix U * cstarMatrixMapU q f (CStarMatrix.ofMatrix S) *
        star (CStarMatrix.ofMatrix U) := by
    have hmap (M : Matrix (Fin q) (Fin q) R₁) :
        cstarMatrixMapU q f (CStarMatrix.ofMatrix M) = CStarMatrix.ofMatrix (M.map f) :=
      CStarMatrix.ext fun i j ↦ cstarMatrixMapU_apply q f (CStarMatrix.ofMatrix M) i j
    rw [hmap P, hmap S]
    refine CStarMatrix.ofMatrix.symm.injective ?_
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact hUconj.symm
  obtain ⟨ZW, hZW_conj_M⟩ := exists_unitary_conj_of_hom_approx
    (cstarMatrixMapU q f) (cstarMatrixMapU_injective q hf)
    (CStarMatrix.isStarProjection_ofMatrix_iff.mpr hP)
    (CStarMatrix.isStarProjection_ofMatrix_iff.mpr hS)
    hU_M1 hU_M2 hφ_PS hV
  exact cstarMatrix_unitary_conj_to_k0 hP hS hZW_conj_M

private lemma exists_cornerInclusion_k0_eq_of_compact_unitary_conj {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {q : ℕ}
    {P_A S_A : Matrix (Fin q) (Fin q) (Unitization ℂ A)}
    (hP_A : IsStarProjection P_A) (hS_A : IsStarProjection S_A)
    {U : Matrix (Fin q) (Fin q) (Unitization ℂ (CompactStabilization A))}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hUconj : U * (S_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A))) * Uᴴ =
      P_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A))) :
    ∃ (N : ℕ) (_ : NeZero N),
      StarProjection.k0OfProj (P_A.map (Unitization.starMap (cornerInclusion A N)))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP_A) =
        StarProjection.k0OfProj (S_A.map (Unitization.starMap (cornerInclusion A N)))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hS_A) := by
  let _ : PartialOrder (Unitization ℂ (CompactStabilization A)) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CompactStabilization A)) :=
    CStarAlgebra.spectralOrderedRing _
  obtain ⟨N, hNne, V, hV, _⟩ := exists_common_cornerMat_approx (A := A)
    (fun _ : Fin 1 ↦ CStarMatrix.ofMatrix U) (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨N, hNne, ?_⟩
  let f := Unitization.starMap (CompactStabilization.cornerMat A N)
  let ιN := Unitization.starMap (cornerInclusion A N)
  have hf_inj : Function.Injective f :=
    Unitization.starMap_injective (CompactStabilization.cornerMat_injective A N)
  have hcomp (M : Matrix (Fin q) (Fin q) (Unitization ℂ A)) :
      (M.map ιN).map f = M.map (Unitization.starMap (CompactStabilization.cornerToCompact A)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]
    rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp,
      CompactStabilization.cornerMat_comp_cornerInclusion]
  have hUconj' : U * (S_A.map ιN).map f * Uᴴ = (P_A.map ιN).map f := by
    rw [hcomp S_A, hcomp P_A]; exact hUconj
  let _ : PartialOrder (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
    CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)) :=
    CStarAlgebra.spectralOrderedRing _
  exact k0OfProj_eq_of_matrix_unitary_approx f hf_inj
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hP_A)
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hS_A)
    hU1 hU2 hUconj' (hV 0)

private lemma NonUnitalK0.map_cornerToCompact_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (NonUnitalK0.map (CompactStabilization.cornerToCompact A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨p, r, hrp, P, hP, hPfst, hx_val⟩ := NonUnitalK0.exists_standard_rep x
  let srA : Matrix (Fin p) (Fin p) (Unitization ℂ A) :=
    (scalarProjComplex p r).map (StarAlgHom.ofId ℂ (Unitization ℂ A))
  let srK : Matrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A)) :=
    (scalarProjComplex p r).map (StarAlgHom.ofId ℂ (Unitization ℂ (CompactStabilization A)))
  have hsrA : IsStarProjection srA :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (StarAlgHom.ofId ℂ (Unitization ℂ A)) (isStarProjection_scalarProjComplex p r)
  have hsrK : IsStarProjection srK :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (StarAlgHom.ofId ℂ (Unitization ℂ (CompactStabilization A)))
      (isStarProjection_scalarProjComplex p r)
  have hsr_map : srA.map (Unitization.starMap (CompactStabilization.cornerToCompact A)) = srK :=
    Matrix.ext fun i j ↦ by simp [srA, srK, Unitization.algebraMap_eq_inl]
  let PK : Matrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A)) :=
    P.map (Unitization.starMap (CompactStabilization.cornerToCompact A))
  have hPK : IsStarProjection PK :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP
  have hxK : StarProjection.k0OfProj PK hPK = StarProjection.k0OfProj srK hsrK := by
    have hv := congrArg NonUnitalK0.val hx
    change StarProjection.OrderedK0.map
      (Unitization.starMap (CompactStabilization.cornerToCompact A)) x.val = 0 at hv
    rw [hx_val, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj] at hv
    have hsr_eq : StarProjection.k0OfProj
          (srA.map (Unitization.starMap (CompactStabilization.cornerToCompact A)))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsrA) =
        StarProjection.k0OfProj srK hsrK := by simp only [hsr_map]
    rw [hsr_eq] at hv
    exact sub_eq_zero.mp hv
  obtain ⟨m, hmvN⟩ := orderedK0_eq_implies_padOne_mvN hPK hsrK hxK
  obtain ⟨U0, hU01, hU02, hU0conj⟩ := mvN_to_twoByTwo_unitary
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPK (.one _))
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrK (.one _)) hmvN
  let q : ℕ := (p + m) + (p + m)
  let U : Matrix (Fin q) (Fin q) (Unitization ℂ (CompactStabilization A)) := U0ᴴ
  have hU1 : Uᴴ * U = 1 := by simpa [U] using hU02
  have hU2 : U * Uᴴ = 1 := by simpa [U] using hU01
  let P_A : Matrix (Fin q) (Fin q) (Unitization ℂ A) :=
    (P.finBlockDiag (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A))).finBlockDiag
      (0 : Matrix (Fin (p + m)) (Fin (p + m)) (Unitization ℂ A))
  let S_A : Matrix (Fin q) (Fin q) (Unitization ℂ A) :=
    (srA.finBlockDiag (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A))).finBlockDiag
      (0 : Matrix (Fin (p + m)) (Fin (p + m)) (Unitization ℂ A))
  have hP_A : IsStarProjection P_A :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.one _)) (.zero _)
  have hS_A : IsStarProjection S_A :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrA (.one _)) (.zero _)
  have hPA_map : P_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A)) =
      (PK.finBlockDiag 1).finBlockDiag 0 := by
    rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag]
    congr 1
    · congr 1; exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
    · exact Matrix.ext fun i j ↦ by simp
  have hSA_map : S_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A)) =
      (srK.finBlockDiag 1).finBlockDiag 0 := by
    rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, hsr_map]
    congr 1
    · congr 1; exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
    · exact Matrix.ext fun i j ↦ by simp
  have hUconj : U * (S_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A))) * Uᴴ =
      P_A.map (Unitization.starMap (CompactStabilization.cornerToCompact A)) := by
    rw [hPA_map, hSA_map, ← hU0conj]
    calc U * (U0 * ((PK.finBlockDiag 1).finBlockDiag 0) * U0ᴴ) * Uᴴ
        = (U0ᴴ * U0) * ((PK.finBlockDiag 1).finBlockDiag 0) * (U0ᴴ * U0) := by
          simp only [U, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (PK.finBlockDiag 1).finBlockDiag 0 := by
          rw [hU01, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hNne, hk0_N⟩ :=
    exists_cornerInclusion_k0_eq_of_compact_unitary_conj hP_A hS_A hU1 hU2 hUconj
  let ιN := Unitization.starMap (cornerInclusion A N)
  let P_N := P_A.map ιN
  let S_N := S_A.map ιN
  have hP_N : IsStarProjection P_N :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hP_A
  have hS_N : IsStarProjection S_N :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hS_A
  have hP_N_eq : P_N = ((P.map ιN).finBlockDiag 1).finBlockDiag 0 := by
    dsimp only [P_N, P_A]
    rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag]
    congr 1
    · congr 1; exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
    · exact Matrix.ext fun i j ↦ by simp
  have hS_N_eq : S_N = ((srA.map ιN).finBlockDiag 1).finBlockDiag 0 := by
    dsimp only [S_N, S_A]
    rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag]
    congr 1
    · congr 1; exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
    · exact Matrix.ext fun i j ↦ by simp
  have hP1 : IsStarProjection ((P.map ιN).finBlockDiag
      (1 : Matrix (Fin m) (Fin m) (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)))) :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hP) (.one _)
  have hS1 : IsStarProjection ((srA.map ιN).finBlockDiag
      (1 : Matrix (Fin m) (Fin m) (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)))) :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hsrA) (.one _)
  have hk0_eq1 : StarProjection.k0OfProj (P.map ιN)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hP) =
      StarProjection.k0OfProj (srA.map ιN)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hsrA) := by
    have ha : StarProjection.k0OfProj P_N hP_N =
        StarProjection.k0OfProj (P.map ιN)
          (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hP) +
        StarProjection.k0OfProj (1 : Matrix (Fin m) (Fin m)
          (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))) (.one _) := by
      have h' : StarProjection.k0OfProj P_N hP_N =
          StarProjection.k0OfProj
            (((P.map ιN).finBlockDiag 1).finBlockDiag
              (0 : Matrix (Fin (p + m)) (Fin (p + m))
                (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))))
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP1 (.zero _)) := by
        simp only [hP_N_eq]
      rw [h', k0OfProj_finBlockDiag_zero _ hP1, k0OfProj_finBlockDiag_one _ _]
    have hb : StarProjection.k0OfProj S_N hS_N =
        StarProjection.k0OfProj (srA.map ιN)
          (StarProjection.MatrixProjection.isStarProjection_map_matrix ιN hsrA) +
        StarProjection.k0OfProj (1 : Matrix (Fin m) (Fin m)
          (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))) (.one _) := by
      have h' : StarProjection.k0OfProj S_N hS_N =
          StarProjection.k0OfProj
            (((srA.map ιN).finBlockDiag 1).finBlockDiag
              (0 : Matrix (Fin (p + m)) (Fin (p + m))
                (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A))))
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS1 (.zero _)) := by
        simp only [hS_N_eq]
      rw [h', k0OfProj_finBlockDiag_zero _ hS1, k0OfProj_finBlockDiag_one _ _]
    rw [ha, hb] at hk0_N
    exact add_right_cancel hk0_N
  have hmapN : NonUnitalK0.map (cornerInclusion A N) x = 0 := by
    apply NonUnitalK0.ext
    change StarProjection.OrderedK0.map ιN x.val = 0
    rw [hx_val, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj, hk0_eq1, sub_self]
  exact (NonUnitalK0.map_cornerInclusion_bijective_nonunital A N).1
    (hmapN.trans (map_zero _).symm)

private lemma NonUnitalK0.map_cornerToCompact_surjective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Surjective (NonUnitalK0.map (CompactStabilization.cornerToCompact A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (Unitization ℂ (CompactStabilization A)) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CompactStabilization A)) :=
    CStarAlgebra.spectralOrderedRing _
  intro x
  obtain ⟨p, r, hrp, P, hP, hPfst, hx_val⟩ := NonUnitalK0.exists_standard_rep x
  let P_M : CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A)) :=
    CStarMatrix.ofMatrix P
  have hP_M : IsStarProjection P_M := CStarMatrix.isStarProjection_ofMatrix_iff.mpr hP
  obtain ⟨N, hNne, Y0, hY0, hY0_fst⟩ := exists_common_cornerMat_approx (A := A)
    (fun _ : Fin 1 ↦ P_M) (by norm_num : (0 : ℝ) < 1 / 64)
  let Y := Y0 0
  let Y_sa := (1 / 2 : ℂ) • (Y + star Y)
  let φN := cstarMatrixMapU p (Unitization.starMap (CompactStabilization.cornerMat A N))
  have hφN_inj : Function.Injective φN :=
    cstarMatrixMapU_injective p
      (Unitization.starMap_injective (CompactStabilization.cornerMat_injective A N))
  have hY_sa : IsSelfAdjoint Y_sa := by
    change star ((1 / 2 : ℂ) • (Y + star Y)) = (1 / 2 : ℂ) • (Y + star Y)
    rw [star_smul, star_add, star_star, add_comm]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
  have hY_sa_close : ‖φN Y_sa - P_M‖ < 1 / 64 := by
    have hid : φN Y_sa - P_M =
        (1 / 2 : ℂ) • ((φN Y - P_M) + star (φN Y - P_M)) := by
      have h1 : (1 / 2 : ℂ) • (P_M + P_M) = P_M := by
        rw [smul_add, ← add_smul]; norm_num
      dsimp only [Y_sa]
      rw [map_smul, map_add, map_star, star_sub, hP_M.isSelfAdjoint.star_eq]
      conv_lhs => rw [← h1]
      rw [← smul_sub]
      congr 1
      abel
    rw [hid, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri : ‖(φN Y - P_M) + star (φN Y - P_M)‖ ≤ 2 * ‖φN Y - P_M‖ := by
      calc ‖(φN Y - P_M) + star (φN Y - P_M)‖
          ≤ ‖φN Y - P_M‖ + ‖star (φN Y - P_M)‖ := norm_add_le _ _
        _ = 2 * ‖φN Y - P_M‖ := by rw [norm_star]; ring
    have hYlt : ‖φN Y - P_M‖ < 1 / 64 := hY0 0
    linarith
  have hP_norm : ‖P_M‖ ≤ 1 := norm_isStarProjection_le_one hP_M
  have hY_sa_norm : ‖φN Y_sa‖ ≤ 65 / 64 := by
    calc ‖φN Y_sa‖ = ‖(φN Y_sa - P_M) + P_M‖ := by abel_nf
      _ ≤ ‖φN Y_sa - P_M‖ + ‖P_M‖ := norm_add_le _ _
      _ ≤ 65 / 64 := by linarith
  have hnear : ‖Y_sa ^ 2 - Y_sa‖ < 1 / 16 := by
    rw [← NonUnitalStarAlgHom.norm_map φN hφN_inj, map_sub, map_pow, sq]
    have hid : φN Y_sa * φN Y_sa - φN Y_sa =
        (φN Y_sa - P_M) * φN Y_sa + P_M * (φN Y_sa - P_M) - (φN Y_sa - P_M) := by
      have hP2 : P_M * P_M = P_M := hP_M.isIdempotentElem.eq
      simp only [sub_mul, mul_sub, hP2]; abel
    rw [hid]
    calc ‖(φN Y_sa - P_M) * φN Y_sa + P_M * (φN Y_sa - P_M) - (φN Y_sa - P_M)‖
        ≤ ‖(φN Y_sa - P_M) * φN Y_sa + P_M * (φN Y_sa - P_M)‖ + ‖φN Y_sa - P_M‖ :=
          norm_sub_le _ _
      _ ≤ ‖(φN Y_sa - P_M) * φN Y_sa‖ + ‖P_M * (φN Y_sa - P_M)‖ + ‖φN Y_sa - P_M‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖φN Y_sa - P_M‖ * ‖φN Y_sa‖ + ‖P_M‖ * ‖φN Y_sa - P_M‖ + ‖φN Y_sa - P_M‖ :=
          add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) le_rfl
      _ < (1 / 64) * (65 / 64) + 1 * (1 / 64) + 1 / 64 := by
          nlinarith [norm_nonneg (φN Y_sa - P_M), norm_nonneg (φN Y_sa), norm_nonneg P_M]
      _ < 1 / 16 := by norm_num
  let Q_M := CStarAlgebra.nearProjection Y_sa
  have hQ_M : IsStarProjection Q_M := CStarAlgebra.isStarProjection_nearProjection Y_sa
  have hQ_dist : ‖Q_M - Y_sa‖ < 1 / 8 :=
    (CStarAlgebra.norm_nearProjection_sub_le hY_sa (by linarith)).trans_lt (by linarith)
  have hφQ_close : ‖φN Q_M - P_M‖ < 1 := by
    calc ‖φN Q_M - P_M‖ = ‖φN (Q_M - Y_sa) + (φN Y_sa - P_M)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖φN (Q_M - Y_sa)‖ + ‖φN Y_sa - P_M‖ := norm_add_le _ _
      _ = ‖Q_M - Y_sa‖ + ‖φN Y_sa - P_M‖ := by
          rw [NonUnitalStarAlgHom.norm_map φN hφN_inj]
      _ < 1 := by linarith
  have hY_sa_fst : cstarMatrixMapU p (Unitization.fstStarAlgHom ℂ (CStarMatrix (Fin N) (Fin N) A))
      Y_sa = CStarMatrix.ofMatrix (scalarProjComplex p r) := by
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [cstarMatrixMapU_apply, CStarMatrix.ofMatrix_apply]
    have h1 : (Y i j).fst = (P i j).fst := hY0_fst 0 i j
    have h2 : (Y j i).fst = (P j i).fst := hY0_fst 0 j i
    have hPij : (P i j).fst = scalarProjComplex p r i j := by
      simpa [Unitization.fstStarAlgHom_apply] using congrFun (congrFun hPfst i) j
    have hPji : (P j i).fst = scalarProjComplex p r j i := by
      simpa [Unitization.fstStarAlgHom_apply] using congrFun (congrFun hPfst j) i
    have hsr_sa : star (scalarProjComplex p r j i) = scalarProjComplex p r i j :=
      congrFun (congrFun (isStarProjection_scalarProjComplex p r).isSelfAdjoint.star_eq i) j
    have hY_entry : (Y_sa i j).fst = (1 / 2 : ℂ) * ((Y i j).fst + star (Y j i).fst) := by
      simp only [Y_sa, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.star_apply,
        Unitization.fst_smul, Unitization.fst_add, Unitization.fst_star, smul_eq_mul]
    rw [Unitization.fstStarAlgHom_apply, hY_entry, h1, h2, hPij, hPji, hsr_sa]
    ring
  have hQ_fst_M : cstarMatrixMapU p (Unitization.fstStarAlgHom ℂ (CStarMatrix (Fin N) (Fin N) A))
      Q_M = CStarMatrix.ofMatrix (scalarProjComplex p r) := by
    rw [show Q_M = CStarAlgebra.nearProjection Y_sa from rfl,
      map_nearProjection _ hY_sa (by linarith), hY_sa_fst]
    exact nearProjection_eq_self
      (CStarMatrix.isStarProjection_ofMatrix_iff.mpr (isStarProjection_scalarProjComplex p r))
  let Q := CStarMatrix.ofMatrix.symm Q_M
  have hQ : IsStarProjection Q :=
    CStarMatrix.isStarProjection_ofMatrix_symm_iff.mpr hQ_M
  have hQ_fst : Q.map (Unitization.fstStarAlgHom ℂ (CStarMatrix (Fin N) (Fin N) A)) =
      scalarProjComplex p r :=
    Matrix.ext fun i j ↦ congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hQ_fst_M) i) j
  let MpK := CStarMatrix (Fin p) (Fin p) (Unitization ℂ (CompactStabilization A))
  have hφQ : IsStarProjection (φN Q_M) :=
    { isIdempotentElem := by
        change φN Q_M * φN Q_M = φN Q_M; rw [← map_mul, hQ_M.isIdempotentElem.eq]
      isSelfAdjoint := by
        rw [IsSelfAdjoint, ← map_star, hQ_M.isSelfAdjoint.star_eq] }
  have hφQ_mat : CStarMatrix.ofMatrix.symm (φN Q_M) =
      Q.map (Unitization.starMap (CompactStabilization.cornerMat A N)) :=
    Matrix.ext fun i j ↦ rfl
  let Z := hφQ.closeProjUnitary hP_M hφQ_close
  have hZconj : (CStarMatrix.ofMatrix.symm (Z : MpK)) *
      (Q.map (Unitization.starMap (CompactStabilization.cornerMat A N))) *
      (CStarMatrix.ofMatrix.symm (Z : MpK))ᴴ = P := by
    have h' := congrArg CStarMatrix.ofMatrix.symm (hφQ.closeProjUnitary_conj hP_M hφQ_close)
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_star, hφQ_mat,
      show CStarMatrix.ofMatrix.symm P_M = P from Equiv.symm_apply_apply _ _] at h'
    exact h'
  have hZ1 : (CStarMatrix.ofMatrix.symm (Z : MpK))ᴴ *
      (CStarMatrix.ofMatrix.symm (Z : MpK)) = 1 := by
    have h' := congrArg CStarMatrix.ofMatrix.symm Z.property.1
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      CStarMatrix.ofMatrix_symm_one] at h'
    exact h'
  have hk0_QP : StarProjection.k0OfProj
        (Q.map (Unitization.starMap (CompactStabilization.cornerMat A N)))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hQ) =
      StarProjection.k0OfProj P hP :=
    StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv
      (mvN_of_unitary_conj_mat
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hQ) hZ1 hZconj)
  let srN := (scalarProjComplex p r).map
    (StarAlgHom.ofId ℂ (Unitization ℂ (CStarMatrix (Fin N) (Fin N) A)))
  have hsrN : IsStarProjection srN :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix _
      (isStarProjection_scalarProjComplex p r)
  let z : NonUnitalK0 (CStarMatrix (Fin N) (Fin N) A) :=
    ⟨StarProjection.k0OfProj Q hQ - StarProjection.k0OfProj srN hsrN, by
      rw [AddMonoidHom.mem_ker, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj]
      have hsrN_fst : srN.map (Unitization.fstStarAlgHom ℂ _) = scalarProjComplex p r :=
        Matrix.ext fun i j ↦ by
          simp [srN, Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl]
      have h1 : StarProjection.k0OfProj (Q.map (Unitization.fstStarAlgHom ℂ _))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hQ) =
          StarProjection.k0OfProj (scalarProjComplex p r)
            (isStarProjection_scalarProjComplex p r) := by simp only [hQ_fst]
      have h2 : StarProjection.k0OfProj (srN.map (Unitization.fstStarAlgHom ℂ _))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsrN) =
          StarProjection.k0OfProj (scalarProjComplex p r)
            (isStarProjection_scalarProjComplex p r) := by simp only [hsrN_fst]
      rw [h1, h2, sub_self]⟩
  have hmap_z : NonUnitalK0.map (CompactStabilization.cornerMat A N) z = x := by
    apply NonUnitalK0.ext
    change StarProjection.OrderedK0.map
      (Unitization.starMap (CompactStabilization.cornerMat A N))
      (StarProjection.k0OfProj Q hQ - StarProjection.k0OfProj srN hsrN) = x.val
    rw [hx_val, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj, hk0_QP]
    have hsr_eq : srN.map (Unitization.starMap (CompactStabilization.cornerMat A N)) =
        (scalarProjComplex p r).map
          (StarAlgHom.ofId ℂ (Unitization ℂ (CompactStabilization A))) :=
      Matrix.ext fun i j ↦ by simp [srN, Unitization.algebraMap_eq_inl]
    congr 1
    simp only [hsr_eq]
  obtain ⟨y, hy⟩ := (NonUnitalK0.map_cornerInclusion_bijective_nonunital A N).2 z
  refine ⟨y, ?_⟩
  rw [← CompactStabilization.cornerMat_comp_cornerInclusion (A := A) N, NonUnitalK0.map_comp,
    AddMonoidHom.comp_apply, hy, hmap_z]

/-- **Compact stability for $K_0$**: the upper-left corner inclusion
`CompactStabilization.cornerToCompact A` induces a bijection on `NonUnitalK0`. -/
theorem NonUnitalK0.map_cornerToCompact_bijective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Bijective (NonUnitalK0.map (CompactStabilization.cornerToCompact A)) :=
  ⟨NonUnitalK0.map_cornerToCompact_injective A, NonUnitalK0.map_cornerToCompact_surjective A⟩

end CompactStabilityHelpers

end CStarAlgebra
