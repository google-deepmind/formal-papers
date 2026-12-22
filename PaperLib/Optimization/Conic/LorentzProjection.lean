module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Conic.LorentzJordan

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euclidean Lorentz Cone Projections, Jacobian Spectrum, and Arrowhead Schur Blocks

This module develops the projection calculus, Jacobian matrix spectrum, and arrowhead block
positivity for canonical Euclidean second-order (Lorentz) cones
`ProperCone.euclideanLorentz d ⊆ EuclideanSpace ℝ (Fin (d + 1))` (unifying `m = 1` at `d = 0` and
`m > 1` at `d ≥ 1`):

1. **Canonical Euclidean Lorentz cone & projection (`[FU02]` Proposition 3.3)**:
   `ProperCone.euclideanLorentz`, `ProperCone.boundaryPos`, isometric projection equivariance
   `ProperCone.comap_linearIsometryEquiv_proj_eq`, self-dual Moreau reflection
   `ProperCone.proj_neg_eq_proj_sub_self`, closed-form projection
   `ProperCone.euclideanLorentz_proj_eq`, spectral decomposition
   `ProperCone.euclideanLorentz_proj_eq_spectral`, and `ProperCone.socBoundaryTilde`.
2. **Projection Jacobian matrix `Matrix.lorentzProjJacobian`**:
   block formula `M(ξ, w)`, complement identity `1 - M(-ξ, -w) = M(ξ, w)`, and rank-one
   boundary identity `(J *ᵥ g̃)(J *ᵥ g̃)ᵀ = 2 ‖ḡ‖² M(-1, -ḡ / ‖ḡ‖)`.
3. **Spectral decomposition (`[KA09]` Lemma 2.8)**:
   exact eigenvectors (`1`, `0`, and `(1 + ξ) / 2`), quadratic form identity, positive
   semidefiniteness and contraction bounds for `|ξ| ≤ 1`, and exact characteristic polynomial
   `(X - C 1) * (X - C 0) * (X - C ((1 + ξ) / 2)) ^ (d - 1)`.
4. **Arrowhead Schur blocks**: `Matrix.socArrowBlock`, positive semidefiniteness (`0 < β`, `0 ≤ ξ`),
   and positive definiteness (`0 < β`, `0 < ξ`).
5. **Concrete `Fin 2` and `Fin 3` witnesses**: boundary points, middle-eigenvalue multiplicity, and
   arrowhead positive definiteness/sharpness.

## Main declarations

- `ProperCone.euclideanLorentz`, `ProperCone.boundaryPos`,
  `ProperCone.comap_linearIsometryEquiv_proj_eq`, `ProperCone.proj_neg_eq_proj_sub_self`,
  `ProperCone.euclideanLorentz_proj_eq`, `ProperCone.euclideanLorentz_proj_eq_spectral`,
  `ProperCone.socBoundaryTilde`.
- `Matrix.lorentzProjJacobian`, `Matrix.one_sub_lorentzProjJacobian_neg`,
  `Matrix.vecMulVec_lorentzSignature_socBoundaryTilde`.
- `Matrix.posSemidef_lorentzProjJacobian`, `Matrix.posSemidef_one_sub_lorentzProjJacobian`,
  `Matrix.maxEigenvalue_lorentzProjJacobian_le_one`,
  `Matrix.eigenvalues_lorentzProjJacobian_mem_Icc`, `Matrix.charpoly_lorentzProjJacobian`,
  `Matrix.map_eigenvalues_lorentzProjJacobian`.
- `Matrix.socArrowBlock`, `Matrix.posSemidef_socArrowBlock`, `Matrix.posDef_socArrowBlock`.

## References

* Ellen H. Fukuda, Kosuke Okabe, *A second-order sequential optimality condition for nonlinear
  second-order cone programming problems*, arXiv:2310.01971 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Matrix Polynomial
open scoped Topology NNReal Pointwise InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Canonical Euclidean Lorentz Cone and Projection Equivariance -/

namespace ProperCone

section GeneralProj

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The positive boundary `K \ ({0} ∪ interior K)` of a proper cone `K`, denoted `bd⁺(K)`. -/
def boundaryPos {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup X] [TopologicalSpace X] [Module R X] (K : ProperCone R X) : Set X :=
  (K : Set X) \ ({(0 : X)} ∪ interior (K : Set X))

lemma boundaryPos_def {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup X] [TopologicalSpace X] [Module R X] (K : ProperCone R X) :
    K.boundaryPos = (K : Set X) \ ({(0 : X)} ∪ interior (K : Set X)) := rfl

@[simp, grind =] lemma mem_boundaryPos_iff {R X : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup X] [TopologicalSpace X] [Module R X]
    {K : ProperCone R X} {x : X} :
    x ∈ K.boundaryPos ↔ x ∈ K ∧ x ≠ 0 ∧ x ∉ interior (K : Set X) := by
  simp [boundaryPos_def, not_or]

/-- Equivariance of metric projection onto a proper cone pulled back along a linear isometric
equivalence. -/
theorem comap_linearIsometryEquiv_proj_eq (K : ProperCone ℝ F) (e : E ≃ₗᵢ[ℝ] F) (z : E) :
    (K.comap e.toContinuousLinearEquiv.toContinuousLinearMap).proj z = e.symm (K.proj (e z)) := by
  symm
  rw [eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · change e (e.symm (K.proj (e z))) ∈ K
    rw [e.apply_symm_apply]
    exact K.proj_mem (e z)
  · rw [← e.inner_map_map, map_sub, e.apply_symm_apply, K.inner_sub_proj_self]
  · rw [mem_polar_iff]
    intro x hx
    change e x ∈ K at hx
    rw [← e.inner_map_map, map_sub, e.apply_symm_apply]
    exact mem_polar_iff.mp (K.sub_proj_mem_polar (e z)) (e x) hx

/-- Moreau reflection identity for any self-dual proper cone `K`: `K.proj (-y) = K.proj y - y`. -/
theorem proj_neg_eq_proj_sub_self {K : ProperCone ℝ E} (hK : K.IsSelfDual) (y : E) :
    K.proj (-y) = K.proj y - y := by
  have h1 := K.add_polar_proj_eq_self (-y)
  have h2 := K.polar_proj_eq_neg_innerDual_proj_neg (-y)
  rw [neg_neg, hK.innerDual_eq] at h2
  rw [h2] at h1
  exact eq_sub_of_add_eq h1 |>.trans (by abel)

end GeneralProj

section EuclideanLorentz

/-- Canonical Euclidean second-order (Lorentz) cone in `EuclideanSpace ℝ (Fin (d + 1))`,
covering both `[0, ∞)` (`d = 0`) and `{(w₀, w̄) | ‖w̄‖ ≤ w₀}` (`d ≥ 1`). -/
noncomputable def euclideanLorentz (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  (secondOrderCone (EuclideanSpace ℝ (Fin d))).comap
    (socCoordEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma euclideanLorentz_def (d : ℕ) :
    euclideanLorentz d = (secondOrderCone (EuclideanSpace ℝ (Fin d))).comap
      (socCoordEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_euclideanLorentz_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ euclideanLorentz d ↔ ‖WithLp.toLp 2 (socTail x.ofLp)‖ ≤ x 0 := Iff.rfl

/-- Coordinate bridge between `ProperCone.euclideanLorentz d` and `ProperCone.lorentzCone d`. -/
theorem mem_euclideanLorentz_iff_mem_lorentzCone {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ euclideanLorentz d ↔ x.ofLp ∈ lorentzCone d := Iff.rfl

/-- At `d = 0`, `ProperCone.euclideanLorentz 0` is the half-line `{x | 0 ≤ x 0}`. -/
theorem mem_euclideanLorentz_zero_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ euclideanLorentz 0 ↔ 0 ≤ x 0 := by
  have h0 : WithLp.toLp 2 (socTail x.ofLp) = (0 : EuclideanSpace ℝ (Fin 0)) :=
    Subsingleton.elim _ _
  simp [mem_euclideanLorentz_iff, h0]

/-- Topological interior of `ProperCone.euclideanLorentz d`. -/
theorem mem_interior_euclideanLorentz_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ↔
      ‖WithLp.toLp 2 (socTail x.ofLp)‖ < x 0 := by
  let e := (socCoordEquiv d).symm.toHomeomorph
  have hpre : (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      e ⁻¹' (secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := rfl
  rw [hpre, ← e.preimage_interior, Set.mem_preimage, mem_interior_secondOrderCone_iff]
  rfl

/-- Topological interior of `-ProperCone.euclideanLorentz d`. -/
theorem mem_interior_neg_euclideanLorentz_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ↔
      ‖WithLp.toLp 2 (socTail x.ofLp)‖ < -x 0 := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) := Homeomorph.neg _
  change x ∈ interior (e ⁻¹' (euclideanLorentz d : Set _)) ↔ _
  rw [← e.preimage_interior, Set.mem_preimage, mem_interior_euclideanLorentz_iff]
  have htail : WithLp.toLp 2 (socTail (-x).ofLp) = -WithLp.toLp 2 (socTail x.ofLp) := by
    ext i; rfl
  change ‖WithLp.toLp 2 (socTail (-x).ofLp)‖ < (-x) 0 ↔ _
  rw [htail, norm_neg, PiLp.neg_apply]

/-- `ProperCone.euclideanLorentz d` is self-dual. -/
theorem isSelfDual_euclideanLorentz (d : ℕ) : (euclideanLorentz d).IsSelfDual := by
  rw [isSelfDual_iff]
  ext y
  rw [mem_innerDual]
  change (∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      x ∈ (euclideanLorentz d : Set _) → 0 ≤ ⟪x, y⟫_ℝ) ↔ y ∈ (euclideanLorentz d : Set _)
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hy' : (socCoordEquiv d).symm y ∈
        ProperCone.innerDual (secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
      rw [mem_innerDual]
      intro u hu
      have hmem : socCoordEquiv d u ∈ euclideanLorentz d := by
        rw [mem_euclideanLorentz_iff]
        have hsnd : WithLp.toLp 2 (socTail (socCoordEquiv d u).ofLp) = u.snd := by ext i; rfl
        rw [socCoordEquiv_apply_zero, hsnd]
        exact mem_secondOrderCone_iff.mp hu
      have hxy := hy (socCoordEquiv d u) hmem
      rwa [← (socCoordEquiv d).symm.inner_map_map, (socCoordEquiv d).symm_apply_apply] at hxy
    rw [innerDual_secondOrderCone, mem_secondOrderCone_iff, socCoordEquiv_symm_fst,
      socCoordEquiv_symm_snd] at hy'
    exact mem_euclideanLorentz_iff.mpr hy'
  · have hmem1 : (socCoordEquiv d).symm x ∈ secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
      rw [mem_secondOrderCone_iff, socCoordEquiv_symm_fst, socCoordEquiv_symm_snd]
      exact mem_euclideanLorentz_iff.mp hx
    have hmem2 : (socCoordEquiv d).symm y ∈
        ProperCone.innerDual (secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
      rw [innerDual_secondOrderCone, mem_secondOrderCone_iff, socCoordEquiv_symm_fst,
        socCoordEquiv_symm_snd]
      exact mem_euclideanLorentz_iff.mp hy
    rw [← (socCoordEquiv d).symm.inner_map_map]
    exact (mem_innerDual.mp hmem2) hmem1

/-- `ProperCone.euclideanLorentz d` is salient. -/
theorem isSalient_euclideanLorentz (d : ℕ) : (euclideanLorentz d).IsSalient :=
  (isSelfDual_euclideanLorentz d).isSalient

/-- `ProperCone.euclideanLorentz d` is regular (salient and solid). -/
theorem isRegular_euclideanLorentz (d : ℕ) : (euclideanLorentz d).IsRegular :=
  (isSelfDual_euclideanLorentz d).isRegular

/-- Polar cone of `ProperCone.euclideanLorentz d` equals `-ProperCone.euclideanLorentz d`. -/
theorem mem_polar_euclideanLorentz_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ (euclideanLorentz d).polar ↔ ‖WithLp.toLp 2 (socTail x.ofLp)‖ ≤ -x 0 := by
  rw [mem_polar_iff_neg_mem_innerDual, (isSelfDual_euclideanLorentz d).innerDual_eq,
    mem_euclideanLorentz_iff]
  have htail : WithLp.toLp 2 (socTail (-x).ofLp) = -WithLp.toLp 2 (socTail x.ofLp) := by
    ext i; rfl
  change ‖WithLp.toLp 2 (socTail (-x).ofLp)‖ ≤ (-x) 0 ↔ _
  rw [htail, norm_neg, PiLp.neg_apply]

/-- Explicit characterization of the positive boundary `bd⁺(K_d)`. -/
theorem mem_boundaryPos_euclideanLorentz_iff {d : ℕ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ (euclideanLorentz d).boundaryPos ↔
      ‖WithLp.toLp 2 (socTail x.ofLp)‖ = x 0 ∧ x ≠ 0 := by
  rw [mem_boundaryPos_iff, mem_euclideanLorentz_iff, mem_interior_euclideanLorentz_iff]
  constructor
  · rintro ⟨hle, hne, hnlt⟩
    exact ⟨le_antisymm hle (not_lt.mp hnlt), hne⟩
  · rintro ⟨heq, hne⟩
    exact ⟨heq.le, hne, not_lt.mpr heq.ge⟩

/-- On `(euclideanLorentz d).boundaryPos`, both `x 0` and `socTail x.ofLp` are strictly nonzero. -/
lemma socTail_ne_zero_of_mem_boundaryPos {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ (euclideanLorentz d).boundaryPos) :
    0 < ‖WithLp.toLp 2 (socTail x.ofLp)‖ ∧ socTail x.ofLp ≠ 0 := by
  obtain ⟨heq, hne⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hx
  have hpos : 0 < ‖WithLp.toLp 2 (socTail x.ofLp)‖ := by
    by_contra h0
    have hn0 : ‖WithLp.toLp 2 (socTail x.ofLp)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [norm_eq_zero] at hn0
    apply hne
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [← heq, norm_eq_zero.mpr hn0, PiLp.zero_apply]
    · intro j
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hn0
  refine ⟨hpos, fun h0 ↦ hpos.ne' ?_⟩
  rw [h0]; simp

/-- At `d = 0`, the positive boundary `bd⁺(K₀)` is empty. -/
@[simp] theorem boundaryPos_euclideanLorentz_zero :
    (euclideanLorentz 0).boundaryPos = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  exact (socTail_ne_zero_of_mem_boundaryPos hx).2 (Subsingleton.elim _ _)

/-- Closed-form three-branch Moreau projection onto `ProperCone.euclideanLorentz d`. -/
theorem euclideanLorentz_proj_eq {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    (euclideanLorentz d).proj z =
      if ‖WithLp.toLp 2 (socTail z.ofLp)‖ ≤ z 0 then z
      else if z 0 ≤ -‖WithLp.toLp 2 (socTail z.ofLp)‖ then 0
      else ((z 0 + ‖WithLp.toLp 2 (socTail z.ofLp)‖) / 2) •
        socCoordEquiv d (WithLp.toLp 2
          (1, ‖WithLp.toLp 2 (socTail z.ofLp)‖⁻¹ • WithLp.toLp 2 (socTail z.ofLp))) := by
  rw [euclideanLorentz_def, comap_linearIsometryEquiv_proj_eq, secondOrderCone_proj_eq]
  simp only [LinearIsometryEquiv.symm_symm]
  by_cases h1 : ‖WithLp.toLp 2 (socTail z.ofLp)‖ ≤ z 0
  · have h1' : ‖((socCoordEquiv d).symm z).snd‖ ≤ ((socCoordEquiv d).symm z).fst := h1
    simp only [h1', h1, ↓reduceIte, (socCoordEquiv d).apply_symm_apply]
  · by_cases h2 : z 0 ≤ -‖WithLp.toLp 2 (socTail z.ofLp)‖
    · have h1' : ¬ ‖((socCoordEquiv d).symm z).snd‖ ≤ ((socCoordEquiv d).symm z).fst := h1
      have h2' : ((socCoordEquiv d).symm z).fst ≤ -‖((socCoordEquiv d).symm z).snd‖ := h2
      simp only [h1', h2', h1, h2, ↓reduceIte, map_zero]
    · have h1' : ¬ ‖((socCoordEquiv d).symm z).snd‖ ≤ ((socCoordEquiv d).symm z).fst := h1
      have h2' : ¬ ((socCoordEquiv d).symm z).fst ≤ -‖((socCoordEquiv d).symm z).snd‖ := h2
      simp only [h1', h2', h1, h2, ↓reduceIte, map_smul]
      rfl

/-- Head coordinate of `(euclideanLorentz d).proj z`. -/
theorem euclideanLorentz_proj_zero {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ((euclideanLorentz d).proj z) 0 =
      if ‖WithLp.toLp 2 (socTail z.ofLp)‖ ≤ z 0 then z 0
      else if z 0 ≤ -‖WithLp.toLp 2 (socTail z.ofLp)‖ then 0
      else (z 0 + ‖WithLp.toLp 2 (socTail z.ofLp)‖) / 2 := by
  rw [euclideanLorentz_proj_eq]
  split_ifs <;> simp

/-- **Spectral projection decomposition (`[FU02]` Proposition 3.3)**: metric projection onto
`euclideanLorentz d` acts by `z ↦ max 0 η₁ • u₁ + max 0 η₂ • u₂` on the Jordan eigenvalues
`η₁ = z₀ - ‖z̄‖` and `η₂ = z₀ + ‖z̄‖` for any `w : Fin d → ℝ` (including `d = 0`). -/
theorem euclideanLorentz_proj_eq_spectral {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1)))
    (w : Fin d → ℝ) :
    let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
    let η₁ := z 0 - r
    let η₂ := z 0 + r
    let dir : Fin d → ℝ := if r = 0 then w else r⁻¹ • socTail z.ofLp
    let u₁ : EuclideanSpace ℝ (Fin (d + 1)) := (1 / 2 : ℝ) • WithLp.toLp 2 (Fin.cons 1 (-dir))
    let u₂ : EuclideanSpace ℝ (Fin (d + 1)) := (1 / 2 : ℝ) • WithLp.toLp 2 (Fin.cons 1 dir)
    (euclideanLorentz d).proj z = max 0 η₁ • u₁ + max 0 η₂ • u₂ := by
  intro r η₁ η₂ dir u₁ u₂
  rw [euclideanLorentz_proj_eq]
  have hr_nn : 0 ≤ r := norm_nonneg _
  split_ifs with h1 h2
  · have hη1 : 0 ≤ η₁ := sub_nonneg.mpr h1
    have hη2 : 0 ≤ η₂ := by dsimp [η₂]; linarith
    rw [max_eq_right hη1, max_eq_right hη2]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [u₁, u₂, η₁, η₂, PiLp.add_apply, PiLp.smul_apply, Fin.cons_zero, smul_eq_mul]
      ring
    · intro j
      simp only [u₁, u₂, PiLp.add_apply, PiLp.smul_apply, Fin.cons_succ, Pi.neg_apply, smul_eq_mul]
      by_cases hr0 : r = 0
      · have htail0 : socTail z.ofLp = 0 := by
          ext k
          have hzero : WithLp.toLp 2 (socTail z.ofLp) = 0 := norm_eq_zero.mp hr0
          exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hzero
        have htailj : z j.succ = 0 := congrFun htail0 j
        simp only [dir, hr0, ↓reduceIte]
        rw [show η₁ = z 0 by dsimp [η₁]; linarith, show η₂ = z 0 by dsimp [η₂]; linarith, htailj]
        ring
      · have hdirj : dir j = r⁻¹ * z j.succ := by
          simp only [dir, hr0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, socTail_apply]
        rw [hdirj]
        have hr_eq : (r + r) * (r⁻¹ * z j.succ) = 2 * z j.succ := by
          field_simp [hr0]
          ring
        refine Eq.symm ?_
        calc η₁ * ((1 / 2) * -(r⁻¹ * z j.succ)) + η₂ * ((1 / 2) * (r⁻¹ * z j.succ))
            = (1 / 2) * ((r + r) * (r⁻¹ * z j.succ)) := by dsimp [η₁, η₂]; ring
          _ = z j.succ := by rw [hr_eq]; ring
  · have hη1 : η₁ ≤ 0 := by dsimp [η₁]; linarith
    have hη2 : η₂ ≤ 0 := by dsimp [η₂]; linarith
    rw [max_eq_left hη1, max_eq_left hη2, zero_smul, zero_smul, add_zero]
  · have hr_pos : 0 < r := by linarith
    have hη1 : η₁ ≤ 0 := by dsimp [η₁]; linarith
    have hη2 : 0 ≤ η₂ := by dsimp [η₂]; linarith
    rw [max_eq_left hη1, max_eq_right hη2, zero_smul, zero_add]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [u₂, η₂, PiLp.smul_apply, socCoordEquiv_apply_zero, WithLp.toLp_fst,
        Fin.cons_zero, smul_eq_mul]
      ring
    · intro j
      simp only [u₂, η₂, dir, hr_pos.ne', ↓reduceIte, PiLp.smul_apply, socCoordEquiv_apply_succ,
        WithLp.toLp_snd, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, socTail_apply]
      ring

/-- Boundary companion vector `g̃ = (‖ḡ‖, ḡ)` for `g : Fin (d + 1) → ℝ`. -/
noncomputable def socBoundaryTilde {d : ℕ} (g : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons ‖WithLp.toLp 2 (socTail g)‖ (socTail g)

lemma socBoundaryTilde_def {d : ℕ} (g : Fin (d + 1) → ℝ) :
    socBoundaryTilde g = Fin.cons ‖WithLp.toLp 2 (socTail g)‖ (socTail g) := rfl

@[simp, grind =] lemma socBoundaryTilde_zero {d : ℕ} (g : Fin (d + 1) → ℝ) :
    socBoundaryTilde g 0 = ‖WithLp.toLp 2 (socTail g)‖ := rfl

@[simp, grind =] lemma socBoundaryTilde_succ {d : ℕ} (g : Fin (d + 1) → ℝ) (i : Fin d) :
    socBoundaryTilde g i.succ = g i.succ := rfl

@[simp] lemma socTail_socBoundaryTilde {d : ℕ} (g : Fin (d + 1) → ℝ) :
    socTail (socBoundaryTilde g) = socTail g := rfl

end EuclideanLorentz

end ProperCone

/-! ### 2. Lorentz Projection Jacobian Matrix `Matrix.lorentzProjJacobian` -/

namespace Matrix

section LorentzProjJacobianDef

/-- The Lorentz projection Jacobian block matrix
`M(ξ, w) = (1 / 2) [1, wᵀ; w, (1 + ξ) I_d - ξ w wᵀ]` on `Fin (d + 1)`. -/
noncomputable def lorentzProjJacobian {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (1 / 2 : ℝ) • Matrix.of (Fin.cases (Fin.cases 1 w)
    fun i ↦ Fin.cases (w i) fun j ↦ (1 + ξ) * (if i = j then 1 else 0) - ξ * (w i * w j))

lemma lorentzProjJacobian_def {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    lorentzProjJacobian ξ w = (1 / 2 : ℝ) • Matrix.of (Fin.cases (Fin.cases 1 w)
      fun i ↦ Fin.cases (w i) fun j ↦ (1 + ξ) * (if i = j then 1 else 0) - ξ * (w i * w j)) :=
  rfl

@[simp, grind =] lemma lorentzProjJacobian_zero_zero {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    lorentzProjJacobian ξ w 0 0 = 1 / 2 := by
  simp [lorentzProjJacobian_def]

@[simp, grind =] lemma lorentzProjJacobian_zero_succ {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) (j : Fin d) :
    lorentzProjJacobian ξ w 0 j.succ = (1 / 2 : ℝ) * w j := by
  simp [lorentzProjJacobian_def]

@[simp, grind =] lemma lorentzProjJacobian_succ_zero {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) (i : Fin d) :
    lorentzProjJacobian ξ w i.succ 0 = (1 / 2 : ℝ) * w i := by
  simp [lorentzProjJacobian_def]

@[simp, grind =] lemma lorentzProjJacobian_succ_succ {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ)
    (i j : Fin d) :
    lorentzProjJacobian ξ w i.succ j.succ =
      (1 / 2 : ℝ) * ((1 + ξ) * (if i = j then 1 else 0) - ξ * (w i * w j)) := by
  simp [lorentzProjJacobian_def]

/-- `Matrix.lorentzProjJacobian ξ w` is symmetric. -/
@[simp] theorem lorentzProjJacobian_transpose {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    (lorentzProjJacobian ξ w)ᵀ = lorentzProjJacobian ξ w := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp only [transpose_apply, lorentzProjJacobian_succ_succ, eq_comm, mul_comm (w j')]

/-- `Matrix.lorentzProjJacobian ξ w` is real Hermitian. -/
theorem isHermitian_lorentzProjJacobian {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    (lorentzProjJacobian ξ w).IsHermitian :=
  isHermitian_iff_isSymm.mpr (lorentzProjJacobian_transpose ξ w)

/-- Complement identity `1 - M(-ξ, -w) = M(ξ, w)`. -/
theorem one_sub_lorentzProjJacobian_neg {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    1 - lorentzProjJacobian (-ξ) (-w) = lorentzProjJacobian ξ w := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp only [Matrix.sub_apply, Matrix.one_apply_eq, lorentzProjJacobian_zero_zero]; norm_num
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm,
      lorentzProjJacobian_zero_succ, Pi.neg_apply, zero_sub]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i'),
      lorentzProjJacobian_succ_zero, Pi.neg_apply, zero_sub]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply, Fin.succ_inj, lorentzProjJacobian_succ_succ,
      Pi.neg_apply]
    split_ifs <;> ring

/-- Head coordinate of `lorentzProjJacobian ξ w *ᵥ u`. -/
theorem lorentzProjJacobian_mulVec_zero {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) (u : Fin (d + 1) → ℝ) :
    (lorentzProjJacobian ξ w *ᵥ u) 0 = (1 / 2 : ℝ) * (u 0 + w ⬝ᵥ ProperCone.socTail u) := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [lorentzProjJacobian_zero_zero, lorentzProjJacobian_zero_succ,
    ProperCone.socTail_apply, dotProduct]
  have hsum : (∑ x : Fin d, (1 / 2 : ℝ) * w x * u x.succ) =
      (1 / 2 : ℝ) * ∑ x : Fin d, w x * u x.succ := by
    calc (∑ x : Fin d, (1 / 2 : ℝ) * w x * u x.succ)
        = ∑ x : Fin d, (1 / 2 : ℝ) * (w x * u x.succ) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 / 2 : ℝ) * ∑ x : Fin d, w x * u x.succ := (Finset.mul_sum _ _ _).symm
  rw [hsum]
  ring

/-- Spatial tail of `lorentzProjJacobian ξ w *ᵥ u`. -/
theorem socTail_lorentzProjJacobian_mulVec {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ)
    (u : Fin (d + 1) → ℝ) :
    ProperCone.socTail (lorentzProjJacobian ξ w *ᵥ u) =
      (1 / 2 : ℝ) • (u 0 • w + (1 + ξ) • ProperCone.socTail u -
        (ξ * (w ⬝ᵥ ProperCone.socTail u)) • w) := by
  ext i
  simp only [ProperCone.socTail_apply, mulVec, dotProduct, Fin.sum_univ_succ,
    lorentzProjJacobian_succ_zero, lorentzProjJacobian_succ_succ, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  have hsplit : (∑ x : Fin d, (1 / 2 : ℝ) *
        ((1 + ξ) * (if i = x then 1 else 0) - ξ * (w i * w x)) * u x.succ) =
      (∑ x : Fin d, ((1 / 2 : ℝ) * (1 + ξ) * (if i = x then 1 else 0)) * u x.succ) -
        ∑ x : Fin d, ((1 / 2 : ℝ) * ξ * w i) * (w x * u x.succ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hterm1 : (∑ x : Fin d, ((1 / 2 : ℝ) * (1 + ξ) * (if i = x then 1 else 0)) * u x.succ) =
      (1 / 2 : ℝ) * (1 + ξ) * u i.succ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm2 : (∑ x : Fin d, ((1 / 2 : ℝ) * ξ * w i) * (w x * u x.succ)) =
      (1 / 2 : ℝ) * ξ * w i * ∑ x : Fin d, w x * u x.succ := by
    rw [← Finset.mul_sum]
  rw [hsplit, hterm1, hterm2]
  ring

/-- Rank-one boundary outer-product identity (`[eq:gammas]`):
`(J *ᵥ g̃)(J *ᵥ g̃)ᵀ = (2 (ḡ · ḡ)) • M(-1, -‖ḡ‖⁻¹ • ḡ)` unconditionally for all `g`. -/
theorem vecMulVec_lorentzSignature_socBoundaryTilde {d : ℕ} (g : Fin (d + 1) → ℝ) :
    Matrix.vecMulVec (lorentzSignature d *ᵥ ProperCone.socBoundaryTilde g)
        (lorentzSignature d *ᵥ ProperCone.socBoundaryTilde g) =
      (2 * (ProperCone.socTail g ⬝ᵥ ProperCone.socTail g)) •
        lorentzProjJacobian (-1)
          (-(‖WithLp.toLp 2 (ProperCone.socTail g)‖⁻¹ • ProperCone.socTail g)) := by
  set r := ‖WithLp.toLp 2 (ProperCone.socTail g)‖
  set tailNormSq := ProperCone.socTail g ⬝ᵥ ProperCone.socTail g
  have hsq : r ^ 2 = tailNormSq := ProperCone.norm_toLp_socTail_sq g
  by_cases hr0 : r = 0
  · have htail0 : ProperCone.socTail g = 0 := by
      ext i
      have hv : WithLp.toLp 2 (ProperCone.socTail g) = 0 := norm_eq_zero.mp hr0
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hv
    have hnorm0 : tailNormSq = 0 := by simp [tailNormSq, htail0]
    have hj0 : lorentzSignature d *ᵥ ProperCone.socBoundaryTilde g = 0 := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hr0, r]
      · intro j
        have hgj : g j.succ = 0 := congrFun htail0 j
        simp [hgj]
    rw [hj0, Matrix.vecMulVec_zero, hnorm0, mul_zero, zero_smul]
  · ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [vecMulVec_apply, lorentzSignature_mulVec_zero, ProperCone.socBoundaryTilde_zero,
        Matrix.smul_apply, lorentzProjJacobian_zero_zero, smul_eq_mul]
      rw [← hsq]; ring
    · simp only [vecMulVec_apply, lorentzSignature_mulVec_zero, ProperCone.socBoundaryTilde_zero,
        lorentzSignature_mulVec_succ, ProperCone.socBoundaryTilde_succ, Matrix.smul_apply,
        lorentzProjJacobian_zero_succ, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        ProperCone.socTail_apply]
      rw [← hsq]; field_simp [hr0]; ring
    · simp only [vecMulVec_apply, lorentzSignature_mulVec_zero, ProperCone.socBoundaryTilde_zero,
        lorentzSignature_mulVec_succ, ProperCone.socBoundaryTilde_succ, Matrix.smul_apply,
        lorentzProjJacobian_succ_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        ProperCone.socTail_apply]
      rw [← hsq]; field_simp [hr0]; ring
    · simp only [vecMulVec_apply, lorentzSignature_mulVec_succ, ProperCone.socBoundaryTilde_succ,
        Matrix.smul_apply, lorentzProjJacobian_succ_succ, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, ProperCone.socTail_apply]
      have h1 : 1 + (-1 : ℝ) = 0 := by ring
      rw [h1, zero_mul, zero_sub, ← hsq]
      field_simp [hr0]

end LorentzProjJacobianDef

/-! ### 3. Spectral Decomposition of `M(ξ, w)` (`[KA09]` Lemma 2.8) -/

section LorentzJacobianSpectrum

/-- Unit dot product `w ⬝ᵥ w = 1` on `Fin d` forces `1 ≤ d`. -/
lemma one_le_of_dotProduct_eq_one {d : ℕ} {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) : 1 ≤ d := by
  by_contra h
  have hd0 : d = 0 := by omega
  subst hd0
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at hw
  exact zero_ne_one hw

/-- `Fin.cons 1 w` is an eigenvector of `lorentzProjJacobian ξ w` with eigenvalue `1` whenever
`w ⬝ᵥ w = 1`. -/
theorem lorentzProjJacobian_mulVec_one_cons {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    lorentzProjJacobian ξ w *ᵥ Fin.cons 1 w = Fin.cons 1 w := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [lorentzProjJacobian_mulVec_zero]
    have htail : ProperCone.socTail (Fin.cons (1 : ℝ) w) = w := by ext j; rfl
    rw [Fin.cons_zero, htail, hw]; ring
  · intro j
    have htail := congrArg (fun v : Fin d → ℝ ↦ v j) (socTail_lorentzProjJacobian_mulVec ξ w
      (Fin.cons 1 w))
    have htail0 : ProperCone.socTail (Fin.cons (1 : ℝ) w) = w := by ext k; rfl
    simp only [ProperCone.socTail_apply] at htail
    rw [htail, htail0, Fin.cons_zero, Fin.cons_succ, hw]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, one_smul, smul_eq_mul]
    ring

/-- `Fin.cons 1 (-w)` lies in the kernel of `lorentzProjJacobian ξ w` whenever `w ⬝ᵥ w = 1`. -/
theorem lorentzProjJacobian_mulVec_one_cons_neg {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    lorentzProjJacobian ξ w *ᵥ Fin.cons 1 (-w) = 0 := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [lorentzProjJacobian_mulVec_zero]
    have htail : ProperCone.socTail (Fin.cons (1 : ℝ) (-w)) = -w := by ext j; rfl
    rw [Fin.cons_zero, htail, dotProduct_neg, hw]; simp
  · intro j
    have htail := congrArg (fun v : Fin d → ℝ ↦ v j) (socTail_lorentzProjJacobian_mulVec ξ w
      (Fin.cons 1 (-w)))
    have htail0 : ProperCone.socTail (Fin.cons (1 : ℝ) (-w)) = -w := by ext k; rfl
    simp only [ProperCone.socTail_apply] at htail
    rw [htail, htail0, Fin.cons_zero, dotProduct_neg, hw]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, one_smul, smul_eq_mul,
      Pi.zero_apply]
    ring

/-- Any vector `Fin.cons 0 v` with `w ⬝ᵥ v = 0` is an eigenvector of `lorentzProjJacobian ξ w`
with eigenvalue `(1 + ξ) / 2`. -/
theorem lorentzProjJacobian_mulVec_zero_cons {d : ℕ} (ξ : ℝ) {w v : Fin d → ℝ}
    (hwv : w ⬝ᵥ v = 0) :
    lorentzProjJacobian ξ w *ᵥ Fin.cons 0 v = ((1 + ξ) / 2) • Fin.cons 0 v := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [lorentzProjJacobian_mulVec_zero]
    have htail : ProperCone.socTail (Fin.cons (0 : ℝ) v) = v := by ext j; rfl
    rw [Fin.cons_zero, htail, hwv, add_zero, mul_zero]; simp
  · intro j
    have htail := congrArg (fun x : Fin d → ℝ ↦ x j) (socTail_lorentzProjJacobian_mulVec ξ w
      (Fin.cons 0 v))
    have htail0 : ProperCone.socTail (Fin.cons (0 : ℝ) v) = v := by ext k; rfl
    simp only [ProperCone.socTail_apply] at htail
    rw [htail, htail0, Fin.cons_zero, hwv]
    simp only [Pi.smul_apply, zero_smul, zero_add, mul_zero, sub_zero, smul_eq_mul, Fin.cons_succ]
    ring

/-- Exact quadratic-form decomposition of `Matrix.lorentzProjJacobian ξ w` for any `w : Fin d → ℝ`
(including `d = 0`): `uᵀ M(ξ, w) u = (u₀ + w · ū)² / 2 + ((1 + ξ) / 2) (‖ū‖² - (w · ū)²)`. -/
theorem dotProduct_lorentzProjJacobian_mulVec {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (u : Fin (d + 1) → ℝ) :
    u ⬝ᵥ (lorentzProjJacobian ξ w *ᵥ u) =
      (1 / 2 : ℝ) * (u 0 + w ⬝ᵥ ProperCone.socTail u) ^ 2 +
        ((1 + ξ) / 2) *
          (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u - (w ⬝ᵥ ProperCone.socTail u) ^ 2) := by
  rw [ProperCone.dotProduct_eq_head_add_socTail, lorentzProjJacobian_mulVec_zero,
    socTail_lorentzProjJacobian_mulVec]
  simp only [dotProduct_smul, dotProduct_sub, dotProduct_add, smul_eq_mul,
    dotProduct_comm _ w]
  ring

private lemma sq_dotProduct_le_dotProduct_of_unit {d : ℕ} {w v : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :
    (w ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 v)) 2
  rw [show ⟪WithLp.toLp 2 w, WithLp.toLp 2 v⟫_ℝ = w ⬝ᵥ v by
      simp [PiLp.inner_apply, dotProduct, mul_comm],
    mul_pow, show ‖WithLp.toLp 2 w‖ ^ 2 = 1 by
      rw [PiLp.norm_sq_eq_of_L2]; simpa [dotProduct, sq] using hw,
    show ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq],
    one_mul, sq_abs] at hsq
  exact hsq

/-- Positive semidefiniteness of `Matrix.lorentzProjJacobian ξ w` whenever `w ⬝ᵥ w = 1` and
`-1 ≤ ξ`. -/
theorem posSemidef_lorentzProjJacobian {d : ℕ} {ξ : ℝ} {w : Fin d → ℝ}
    (hξ : -1 ≤ ξ) (hw : w ⬝ᵥ w = 1) :
    (lorentzProjJacobian ξ w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lorentzProjJacobian ξ w) fun u ↦ ?_
  rw [star_trivial, dotProduct_lorentzProjJacobian_mulVec ξ u]
  have hcs : 0 ≤ ProperCone.socTail u ⬝ᵥ ProperCone.socTail u - (w ⬝ᵥ ProperCone.socTail u) ^ 2 :=
    sub_nonneg.mpr (sq_dotProduct_le_dotProduct_of_unit hw)
  have h1 : 0 ≤ (1 + ξ) / 2 := by linarith
  positivity

/-- Contraction bound `(1 - Matrix.lorentzProjJacobian ξ w).PosSemidef` whenever `w ⬝ᵥ w = 1` and
`ξ ≤ 1`. -/
theorem posSemidef_one_sub_lorentzProjJacobian {d : ℕ} {ξ : ℝ} {w : Fin d → ℝ}
    (hξ : ξ ≤ 1) (hw : w ⬝ᵥ w = 1) :
    (1 - lorentzProjJacobian ξ w).PosSemidef := by
  have heq : 1 - lorentzProjJacobian ξ w = lorentzProjJacobian (-ξ) (-w) := by
    rw [← one_sub_lorentzProjJacobian_neg (-ξ) (-w), neg_neg, neg_neg]
  rw [heq]
  exact posSemidef_lorentzProjJacobian (by linarith) (by simpa using hw)

/-- Spectral upper bound `λ_max(M(ξ, w)) ≤ 1` whenever `w ⬝ᵥ w = 1` and `ξ ≤ 1`. -/
theorem maxEigenvalue_lorentzProjJacobian_le_one {d : ℕ} {ξ : ℝ} {w : Fin d → ℝ}
    (hξ : ξ ≤ 1) (hw : w ⬝ᵥ w = 1) :
    (isHermitian_lorentzProjJacobian ξ w).maxEigenvalue ≤ 1 := by
  set hM := isHermitian_lorentzProjJacobian ξ w
  have hpsd := posSemidef_one_sub_lorentzProjJacobian hξ hw
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v : EuclideanSpace ℝ (Fin (d + 1)) := hM.eigenvectorBasis i
  have hnn : 0 ≤ star v.ofLp ⬝ᵥ (1 - lorentzProjJacobian ξ w) *ᵥ v.ofLp :=
    hpsd.dotProduct_mulVec_nonneg v.ofLp
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hv := hM.eigenvectorBasis.orthonormal.1 i
    have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hv2
    simpa [dotProduct, sq, Real.norm_eq_abs] using hv2
  have heig : lorentzProjJacobian ξ w *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp :=
    hM.mulVec_eigenvectorBasis i
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, heig, dotProduct_smul,
    smul_eq_mul, hnorm, mul_one, hi] at hnn
  linarith

/-- Every eigenvalue of `lorentzProjJacobian ξ w` lies in `[0, 1]` whenever `w ⬝ᵥ w = 1` and
`|ξ| ≤ 1`. -/
theorem eigenvalues_lorentzProjJacobian_mem_Icc {d : ℕ} {ξ : ℝ} {w : Fin d → ℝ}
    (hξ : |ξ| ≤ 1) (hw : w ⬝ᵥ w = 1) (i : Fin (d + 1)) :
    (isHermitian_lorentzProjJacobian ξ w).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have habs := abs_le.mp hξ
  refine ⟨?_, ?_⟩
  · exact (posSemidef_lorentzProjJacobian habs.1 hw).eigenvalues_nonneg i
  · exact ((isHermitian_lorentzProjJacobian ξ w).eigenvalues_le_maxEigenvalue i).trans
      (maxEigenvalue_lorentzProjJacobian_le_one habs.2 hw)

private lemma inner_toLp_fin_cons {d : ℕ} (a b : ℝ) (u v : Fin d → ℝ) :
    ⟪WithLp.toLp 2 (Fin.cons a u : Fin (d + 1) → ℝ),
      WithLp.toLp 2 (Fin.cons b v : Fin (d + 1) → ℝ)⟫_ℝ = a * b + u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    RCLike.inner_apply, conj_trivial, dotProduct]
  rw [mul_comm b a]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

private lemma fin_cons_head_socTail {d : ℕ} (u : Fin (d + 1) → ℝ) :
    Fin.cons (u 0) (ProperCone.socTail u) = u := by
  ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma ofLp_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma lorentzProjJacobian_toEuclideanLin_basis_action {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let v₁ : E := (1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) w)
    let v₂ : E := (1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) (-w))
    (lorentzProjJacobian ξ w).toEuclideanLin v₁ = v₁ ∧
      (lorentzProjJacobian ξ w).toEuclideanLin v₂ = 0 ∧
      ∀ u : E, ⟪v₁, u⟫_ℝ = 0 → ⟪v₂, u⟫_ℝ = 0 →
        (lorentzProjJacobian ξ w).toEuclideanLin u = ((1 + ξ) / 2) • u := by
  intro E v₁ v₂
  refine ⟨?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin]
    change lorentzProjJacobian ξ w *ᵥ ((1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) w)).ofLp =
      ((1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) w)).ofLp
    rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul, lorentzProjJacobian_mulVec_one_cons ξ hw]
  · apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin, WithLp.ofLp_zero]
    change lorentzProjJacobian ξ w *ᵥ ((1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) (-w))).ofLp = 0
    rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul,
      lorentzProjJacobian_mulVec_one_cons_neg ξ hw, smul_zero]
  · intro u h1 h2
    have h1' : (1 / √2 : ℝ) * (u 0 + w ⬝ᵥ ProperCone.socTail u.ofLp) = 0 := by
      have hcons : WithLp.toLp 2 (Fin.cons (u 0) (ProperCone.socTail u.ofLp)) = u := by
        apply WithLp.ofLp_injective 2; exact fin_cons_head_socTail u.ofLp
      rw [← hcons] at h1
      rw [inner_smul_left, RCLike.conj_to_real, inner_toLp_fin_cons, one_mul] at h1
      simpa [smul_eq_mul] using h1
    have h2' : (1 / √2 : ℝ) * (u 0 - w ⬝ᵥ ProperCone.socTail u.ofLp) = 0 := by
      have hcons : WithLp.toLp 2 (Fin.cons (u 0) (ProperCone.socTail u.ofLp)) = u := by
        apply WithLp.ofLp_injective 2; exact fin_cons_head_socTail u.ofLp
      rw [← hcons] at h2
      rw [inner_smul_left, RCLike.conj_to_real, inner_toLp_fin_cons, one_mul,
        neg_dotProduct, ← sub_eq_add_neg] at h2
      simpa [smul_eq_mul] using h2
    have hsqrt_ne : (1 / √2 : ℝ) ≠ 0 := by positivity
    have hsum0 : u 0 + w ⬝ᵥ ProperCone.socTail u.ofLp = 0 :=
      (mul_eq_zero.mp h1').resolve_left hsqrt_ne
    have hdiff0 : u 0 - w ⬝ᵥ ProperCone.socTail u.ofLp = 0 :=
      (mul_eq_zero.mp h2').resolve_left hsqrt_ne
    have hu0 : u 0 = 0 := by linarith
    have huw : w ⬝ᵥ ProperCone.socTail u.ofLp = 0 := by linarith
    have hu_eq : u.ofLp = Fin.cons 0 (ProperCone.socTail u.ofLp) := by
      rw [← hu0]; exact (fin_cons_head_socTail u.ofLp).symm
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin, WithLp.ofLp_smul, hu_eq, lorentzProjJacobian_mulVec_zero_cons ξ huw]

private lemma charpoly_of_orthonormalBasis_eig {d k : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (B : OrthonormalBasis (Fin 2 ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (vals : Fin 2 ⊕ Fin k → ℝ)
    (hAct : ∀ j, M.toEuclideanLin (B j) = vals j • B j) :
    M.charpoly = ∏ j, (X - C (vals j)) := by
  have hchar : M.charpoly =
      (M.toEuclideanLin : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] _).charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  have htoMat :
      LinearMap.toMatrix B.toBasis B.toBasis
        (M.toEuclideanLin : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] _) =
        Matrix.diagonal vals := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply, hAct j,
      inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [hchar, ← LinearMap.charpoly_toMatrix _ B.toBasis, htoMat, Matrix.charpoly_diagonal]

/-- **Characteristic polynomial of `M(ξ, w)` (`[KA09]` Lemma 2.8)**:
for `w ⬝ᵥ w = 1` (hence `1 ≤ d`),
`charpoly (M(ξ, w)) = (X - C 1) * (X - C 0) * (X - C ((1 + ξ) / 2)) ^ (d - 1)`. -/
theorem charpoly_lorentzProjJacobian {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    (lorentzProjJacobian ξ w).charpoly =
      (X - C (1 : ℝ)) * (X - C (0 : ℝ)) * (X - C ((1 + ξ) / 2)) ^ (d - 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let v₁ : E := (1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) w)
  let v₂ : E := (1 / √2) • WithLp.toLp 2 (Fin.cons (1 : ℝ) (-w))
  have hsqrt2_sq : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    nlinarith
  have hv₁₁ : ⟪v₁, v₁⟫_ℝ = 1 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_toLp_fin_cons, hw]
    nlinarith [hsqrt2_sq]
  have hv₂₂ : ⟪v₂, v₂⟫_ℝ = 1 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_toLp_fin_cons,
      neg_dotProduct, dotProduct_neg, neg_neg, hw]
    nlinarith [hsqrt2_sq]
  have hv₁₂ : ⟪v₁, v₂⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_toLp_fin_cons,
      dotProduct_neg, hw]
    nlinarith [hsqrt2_sq]
  let S : Submodule ℝ E := Submodule.span ℝ ({v₁, v₂} : Set E)
  let bW := stdOrthonormalBasis ℝ Sᗮ
  let fam : Fin 2 ⊕ Fin (Module.finrank ℝ Sᗮ) → E :=
    Sum.elim ![v₁, v₂] (fun j ↦ (bW j : E))
  have hon : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]
    rintro (a | a) (b | b)
    · dsimp only [fam, Sum.elim_inl]
      fin_cases a <;> fin_cases b
      · simpa using hv₁₁
      · simpa using hv₁₂
      · rw [real_inner_comm]; simpa using hv₁₂
      · simpa using hv₂₂
    · dsimp only [fam, Sum.elim_inl, Sum.elim_inr]
      simp only [Sum.inl_ne_inr, ↓reduceIte]
      have haS : ![v₁, v₂] a ∈ S := by
        fin_cases a
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      exact (Submodule.mem_orthogonal S _).mp (bW b).property _ haS
    · dsimp only [fam, Sum.elim_inr, Sum.elim_inl]
      simp only [Sum.inr_ne_inl, ↓reduceIte]
      rw [real_inner_comm]
      have hbS : ![v₁, v₂] b ∈ S := by
        fin_cases b
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      exact (Submodule.mem_orthogonal S _).mp (bW a).property _ hbS
    · dsimp only [fam, Sum.elim_inr]
      simp only [Sum.inr.injEq]
      exact orthonormal_iff_ite.mp bW.orthonormal a b
  have hsp : (Submodule.span ℝ (Set.range fam))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have hzS : z ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hy_range : y ∈ Submodule.span ℝ (Set.range fam) := by
        refine Submodule.span_le.mpr ?_ hy
        rintro x (rfl | rfl)
        · exact Submodule.subset_span ⟨Sum.inl 0, rfl⟩
        · exact Submodule.subset_span ⟨Sum.inl 1, rfl⟩
      exact hz y hy_range
    have hz0 : (⟨z, hzS⟩ : Sᗮ) = 0 := by
      apply bW.repr.injective
      ext j
      rw [bW.repr_apply_apply, map_zero, PiLp.zero_apply]
      change ⟪(bW j : E), z⟫_ℝ = 0
      exact hz (bW j) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    exact Subtype.ext_iff.mp hz0
  let B := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  have hB_coe : ⇑B = fam := OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hsp
  have hfinrank : Module.finrank ℝ Sᗮ = d - 1 := by
    have hcard : Fintype.card (Fin 2 ⊕ Fin (Module.finrank ℝ Sᗮ)) = Module.finrank ℝ E := by
      rw [← Module.finrank_eq_card_basis B.toBasis]
    have hE : Module.finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
    have hsum : 2 + Module.finrank ℝ Sᗮ = d + 1 := by
      simpa [Fintype.card_sum, Fintype.card_fin, hE] using hcard
    have hd1 : 1 ≤ d := one_le_of_dotProduct_eq_one hw
    omega
  let vals : Fin 2 ⊕ Fin (Module.finrank ℝ Sᗮ) → ℝ := Sum.elim ![1, 0] (fun _ ↦ (1 + ξ) / 2)
  obtain ⟨hB1, hB2, hB3⟩ := lorentzProjJacobian_toEuclideanLin_basis_action ξ hw
  have hAct : ∀ j, (lorentzProjJacobian ξ w).toEuclideanLin (B j) = vals j • B j := by
    intro j
    rw [hB_coe]
    rcases j with a | k
    · fin_cases a
      · dsimp only [vals, fam, Sum.elim_inl]
        change (lorentzProjJacobian ξ w).toEuclideanLin v₁ = (1 : ℝ) • v₁
        rw [one_smul]
        exact hB1
      · dsimp only [vals, fam, Sum.elim_inl]
        change (lorentzProjJacobian ξ w).toEuclideanLin v₂ = (0 : ℝ) • v₂
        rw [zero_smul]
        exact hB2
    · dsimp only [vals, fam, Sum.elim_inr]
      have huO : (bW k : E) ∈ Sᗮ := (bW k).property
      have h1 : ⟪v₁, (bW k : E)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal S _).mp huO _ (Submodule.subset_span (by simp))
      have h2 : ⟪v₂, (bW k : E)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal S _).mp huO _ (Submodule.subset_span (by simp))
      exact hB3 (bW k) h1 h2
  rw [charpoly_of_orthonormalBasis_eig (lorentzProjJacobian ξ w) B vals hAct,
    Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [vals, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.prod_const, Finset.card_fin, hfinrank]

/-- Exact eigenvalue multiset of `M(ξ, w)` (`[KA09]` Lemma 2.8):
one `1`, one `0`, and `d - 1` copies of `(1 + ξ) / 2`. -/
theorem map_eigenvalues_lorentzProjJacobian {d : ℕ} (ξ : ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    Multiset.map (isHermitian_lorentzProjJacobian ξ w).eigenvalues Finset.univ.val =
      (1 : ℝ) ::ₘ (0 : ℝ) ::ₘ Multiset.replicate (d - 1) ((1 + ξ) / 2) := by
  have hroots := (isHermitian_lorentzProjJacobian ξ w).roots_charpoly_eq_eigenvalues
  have hRCLike : (RCLike.ofReal ∘ (isHermitian_lorentzProjJacobian ξ w).eigenvalues) =
      (isHermitian_lorentzProjJacobian ξ w).eigenvalues := by
    ext i; simp
  rw [hRCLike] at hroots
  rw [← hroots, charpoly_lorentzProjJacobian ξ hw]
  have hne1 : (X - C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hne2 : (X - C (0 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 0
  have hne3 : (X - C ((1 + ξ) / 2)) ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp [Multiset.singleton_add, Multiset.nsmul_singleton]

end LorentzJacobianSpectrum

end Matrix

/-! ### 4. Arrowhead Schur Matrix (`Matrix.socArrowBlock`) -/

namespace Matrix

section ArrowheadBlock

/-- Symmetric arrowhead Schur block matrix `[β, bᵀ; b, (1 / β) b bᵀ + ξ I_m]` on `Fin (m + 1)`. -/
noncomputable def socArrowBlock {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases β b)
    fun i ↦ Fin.cases (b i) fun j ↦ (1 / β) * (b i * b j) + ξ * (if i = j then 1 else 0))

lemma socArrowBlock_def {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) :
    socArrowBlock β ξ b = Matrix.of (Fin.cases (Fin.cases β b)
      fun i ↦ Fin.cases (b i) fun j ↦ (1 / β) * (b i * b j) + ξ * (if i = j then 1 else 0)) :=
  rfl

@[simp, grind =] lemma socArrowBlock_zero_zero {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) :
    socArrowBlock β ξ b 0 0 = β := by simp [socArrowBlock_def]

@[simp, grind =] lemma socArrowBlock_zero_succ {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) (j : Fin m) :
    socArrowBlock β ξ b 0 j.succ = b j := by simp [socArrowBlock_def]

@[simp, grind =] lemma socArrowBlock_succ_zero {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) (i : Fin m) :
    socArrowBlock β ξ b i.succ 0 = b i := by simp [socArrowBlock_def]

@[simp, grind =] lemma socArrowBlock_succ_succ {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) (i j : Fin m) :
    socArrowBlock β ξ b i.succ j.succ = (1 / β) * (b i * b j) + ξ * (if i = j then 1 else 0) := by
  simp [socArrowBlock_def]

/-- `Matrix.socArrowBlock β ξ b` is symmetric. -/
@[simp] theorem socArrowBlock_transpose {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) :
    (socArrowBlock β ξ b)ᵀ = socArrowBlock β ξ b := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp only [transpose_apply, socArrowBlock_succ_succ, eq_comm, mul_comm (b j')]

/-- `Matrix.socArrowBlock β ξ b` is real Hermitian. -/
theorem isHermitian_socArrowBlock {m : ℕ} (β ξ : ℝ) (b : Fin m → ℝ) :
    (socArrowBlock β ξ b).IsHermitian :=
  isHermitian_iff_isSymm.mpr (socArrowBlock_transpose β ξ b)

/-- Quadratic-form sum-of-squares identity for `Matrix.socArrowBlock β ξ b` when `0 < β`. -/
theorem dotProduct_socArrowBlock_mulVec {m : ℕ} {β : ℝ} (hβ : 0 < β) (ξ : ℝ) (b : Fin m → ℝ)
    (u : Fin (m + 1) → ℝ) :
    u ⬝ᵥ (socArrowBlock β ξ b *ᵥ u) =
      (√β * u 0 + (1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) ^ 2 +
        ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) := by
  rw [ProperCone.dotProduct_eq_head_add_socTail, mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [socArrowBlock_zero_zero, socArrowBlock_zero_succ]
  have htail : ProperCone.socTail (socArrowBlock β ξ b *ᵥ u) =
      (u 0) • b + ((1 / β) * (b ⬝ᵥ ProperCone.socTail u)) • b + ξ • ProperCone.socTail u := by
    ext i
    simp only [ProperCone.socTail_apply, mulVec, dotProduct, Fin.sum_univ_succ,
      socArrowBlock_succ_zero, socArrowBlock_succ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    have hsum1 : (∑ x : Fin m, (1 / β) * (b i * b x) * u x.succ) =
        (1 / β) * (∑ x : Fin m, b x * u x.succ) * b i := by
      calc (∑ x : Fin m, (1 / β) * (b i * b x) * u x.succ)
          = ∑ x : Fin m, ((1 / β) * b i) * (b x * u x.succ) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ((1 / β) * b i) * ∑ x : Fin m, b x * u x.succ := (Finset.mul_sum _ _ _).symm
        _ = (1 / β) * (∑ x : Fin m, b x * u x.succ) * b i := by ring
    have hsum2 : (∑ x : Fin m, (ξ * (if i = x then (1 : ℝ) else 0)) * u x.succ) =
        ξ * u i.succ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum1, hsum2]
    ring
  rw [htail]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm _ b]
  have hcross : (1 / √β) ^ 2 = 1 / β := by
    rw [one_div, inv_pow, Real.sq_sqrt hβ.le, one_div]
  have hlin : 2 * (√β * u 0) * ((1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) =
      2 * u 0 * (b ⬝ᵥ ProperCone.socTail u) := by
    have hsqrt_ne : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    field_simp [hsqrt_ne]
  calc
    u 0 * (β * u 0 + ∑ x : Fin m, b x * u x.succ) +
        (u 0 * (b ⬝ᵥ ProperCone.socTail u) +
          (1 / β) * (b ⬝ᵥ ProperCone.socTail u) * (b ⬝ᵥ ProperCone.socTail u) +
          ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u))
      = β * u 0 ^ 2 + 2 * u 0 * (b ⬝ᵥ ProperCone.socTail u) +
          (1 / β) * (b ⬝ᵥ ProperCone.socTail u) ^ 2 +
          ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) := by
          simp only [dotProduct, ProperCone.socTail_apply]; ring
    _ = (√β) ^ 2 * u 0 ^ 2 + 2 * (√β * u 0) * ((1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) +
          (1 / √β) ^ 2 * (b ⬝ᵥ ProperCone.socTail u) ^ 2 +
          ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) := by
          rw [Real.sq_sqrt hβ.le, hlin, hcross]
    _ = (√β * u 0 + (1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) ^ 2 +
          ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) := by ring

/-- **Positive semidefiniteness of `Matrix.socArrowBlock`**: if `0 < β` and `0 ≤ ξ`, then
`socArrowBlock β ξ b` is positive semidefinite. -/
theorem posSemidef_socArrowBlock {m : ℕ} {β ξ : ℝ} (hβ : 0 < β) (hξ : 0 ≤ ξ) (b : Fin m → ℝ) :
    (socArrowBlock β ξ b).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_socArrowBlock β ξ b) fun u ↦ ?_
  rw [star_trivial, dotProduct_socArrowBlock_mulVec hβ ξ b u]
  have hdot_nn : 0 ≤ ProperCone.socTail u ⬝ᵥ ProperCone.socTail u := by
    rw [← ProperCone.norm_toLp_socTail_sq u]
    exact sq_nonneg _
  positivity

/-- **Positive definiteness of `Matrix.socArrowBlock`**: if `0 < β` and `0 < ξ`, then
`socArrowBlock β ξ b` is positive definite. -/
theorem posDef_socArrowBlock {m : ℕ} {β ξ : ℝ} (hβ : 0 < β) (hξ : 0 < ξ) (b : Fin m → ℝ) :
    (socArrowBlock β ξ b).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_socArrowBlock β ξ b) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_socArrowBlock_mulVec hβ ξ b u]
  by_cases htail0 : ProperCone.socTail u = 0
  · have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      ext i
      refine Fin.cases h0 (fun j ↦ congrFun htail0 j) i
    have hdot0 : b ⬝ᵥ ProperCone.socTail u = 0 := by simp [htail0]
    have hsqrt_pos : 0 < √β := Real.sqrt_pos.mpr hβ
    have hterm_pos : 0 < (√β * u 0 + (1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) ^ 2 := by
      rw [hdot0, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero hsqrt_pos.ne' hu0)
    have htail_sq0 : ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) = 0 := by
      simp [htail0]
    linarith
  · have hpos_tail : 0 < ProperCone.socTail u ⬝ᵥ ProperCone.socTail u := by
      rw [← ProperCone.norm_toLp_socTail_sq u]
      have hv_ne : WithLp.toLp 2 (ProperCone.socTail u) ≠ 0 := fun h0 ↦ htail0 <| by
        ext j; exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) h0
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
    have h1 : 0 ≤ (√β * u 0 + (1 / √β) * (b ⬝ᵥ ProperCone.socTail u)) ^ 2 := sq_nonneg _
    have h2 : 0 < ξ * (ProperCone.socTail u ⬝ᵥ ProperCone.socTail u) := mul_pos hξ hpos_tail
    linarith

end ArrowheadBlock

/-! ### 5. Concrete `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

/-- Witness in `EuclideanSpace ℝ (Fin 3)` showing the middle eigenvalue `(1 + ξ) / 2` has exact
multiplicity `d - 1 = 1` in `charpoly_lorentzProjJacobian`. -/
theorem charpoly_lorentzProjJacobian_fin_three_witness :
    (lorentzProjJacobian (1 / 2 : ℝ) ![1, 0]).charpoly =
      (X - C (1 : ℝ)) * (X - C (0 : ℝ)) * (X - C (3 / 4 : ℝ)) := by
  have hw : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
  have h := charpoly_lorentzProjJacobian (1 / 2 : ℝ) hw
  norm_num at h
  simpa using h

/-- Witness in `Fin 3` exhibiting positive definiteness of `Matrix.socArrowBlock` for `β > 0`,
`ξ > 0`. -/
theorem posDef_socArrowBlock_fin_three_witness :
    (socArrowBlock (2 : ℝ) (1 : ℝ) ![1, 2]).PosDef :=
  posDef_socArrowBlock zero_lt_two one_pos ![1, 2]

/-- Witness showing positive semidefiniteness without positive definiteness for
`Matrix.socArrowBlock` when `ξ = 0`. -/
theorem posSemidef_not_posDef_socArrowBlock_fin_two_witness :
    (socArrowBlock (1 : ℝ) (0 : ℝ) ![1]).PosSemidef ∧
      ¬ (socArrowBlock (1 : ℝ) (0 : ℝ) ![1]).PosDef := by
  refine ⟨posSemidef_socArrowBlock one_pos le_rfl ![1], fun hpd ↦ ?_⟩
  have hne : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (1 : Fin 2)
    norm_num at h1
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [star_trivial, dotProduct_socArrowBlock_mulVec one_pos (0 : ℝ) (![1] : Fin 1 → ℝ)
    (![-1, 1] : Fin 2 → ℝ)] at hpos
  simp [dotProduct, ProperCone.socTail_apply] at hpos

end Witnesses

end Matrix
