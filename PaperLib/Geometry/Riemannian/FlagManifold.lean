module

public import PaperLib.Geometry.Riemannian.FlagChart
public import PaperLib.Geometry.Riemannian.GrassmannianExt
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Canonical Riemannian Metric on Partial Flag Manifolds and Grassmannian Isometry

This module equips the smooth real partial flag manifold `Manifold.RealFlagManifold p q` with its
canonical `O(p)`-invariant real-analytic Riemannian metric via graded orthogonal slice projectors
and proves that for singleton dimension profiles `![r]`, the canonical identification with
`Manifold.RealGrassmannian p r` is a smooth Riemannian isometry intertwining Riemannian gradients
and Riemannian exponential maps, under standard Lean axioms.

Following Edelman, Arias, and Smith (1998, Section 2.5) and Ye, Wong, and Lim (2022, Section 2):
1. Extending a partial flag's cumulative orthogonal projection matrices by `0` at the bottom and
   `1` at the top defines `Manifold.RealFlagManifold.extendedProjectorMatrix` and the `d + 1`
   graded orthogonal slice projection matrices `Manifold.RealFlagManifold.sliceProjectorMatrix`,
   which are symmetric, idempotent, pairwise orthogonal (`P_k * P_l = 0` for `k ≠ l`), smooth, and
   recover both each cumulative projector `Π_j = ∑_{k ≤ j} P_k` and `1 = ∑_k P_k` by telescoping.
2. Scaling the tuple of `d + 1` slice projection matrices by `1 / 2` yields a real-analytic
   immersion `Manifold.RealFlagManifold.sliceProjectorImmersion` into the Euclidean product space
   `Manifold.RealFlagManifold.SliceAmbient p d`, whose pullback metric defines
   `Manifold.RealFlagManifold.riemannianMetric` and registers `RiemannianBundle`,
   `IsContMDiffRiemannianBundle`, and `IsContinuousRiemannianBundle` instances.
3. For a singleton dimension profile `![r]`, `Manifold.RealFlagManifold.ofGrassmannian` and
   `Manifold.RealFlagManifold.toGrassmannian` assemble into the smooth diffeomorphism
   `Manifold.RealFlagManifold.singletonDiffeomorph` and smooth Riemannian isometry
   `Manifold.RealFlagManifold.singletonRiemannianIsometry`, intertwining `mgradient` and
   `riemannianExp`.

## Main declarations

* `Manifold.RealFlagManifold.extendedProjectorMatrix`,
  `Manifold.RealFlagManifold.sliceProjectorMatrix`,
  `Manifold.RealFlagManifold.sliceProjectorMatrix_isSymm`,
  `Manifold.RealFlagManifold.sliceProjectorMatrix_mul_self`,
  `Manifold.RealFlagManifold.sliceProjectorMatrix_mul_of_ne`,
  `Manifold.RealFlagManifold.sum_sliceProjectorMatrix_le`,
  `Manifold.RealFlagManifold.sum_sliceProjectorMatrix`,
  `Manifold.RealFlagManifold.contMDiff_sliceProjectorMatrix`.
* `Manifold.RealFlagManifold.SliceAmbient`,
  `Manifold.RealFlagManifold.sliceProjectorImmersion`,
  `Manifold.RealFlagManifold.contMDiff_sliceProjectorImmersion`,
  `Manifold.RealFlagManifold.injective_mvfderiv_sliceProjectorImmersion`,
  `Manifold.RealFlagManifold.riemannianMetric`,
  `Manifold.RealFlagManifold.instRiemannianBundle`,
  `Manifold.RealFlagManifold.instIsContMDiffRiemannianBundle`,
  `Manifold.RealFlagManifold.instIsContinuousRiemannianBundle`,
  `Manifold.RealFlagManifold.inner_tangentSpace`.
* `Manifold.RealFlagManifold.ofGrassmannian`, `Manifold.RealFlagManifold.toGrassmannian`,
  `Manifold.RealFlagManifold.singletonDiffeomorph`,
  `Manifold.RealFlagManifold.singletonRiemannianIsometry`,
  `Manifold.RealFlagManifold.mfderiv_singletonRiemannianIsometry_mgradient`,
  `Manifold.RealFlagManifold.riemannianExp_singletonRiemannianIsometry`,
  `Manifold.RealFlagManifold.instNontrivialThreeOneTwo`.

## References

* Dian Jin, Jeremy Coulson, *Online Subspace Learning on Flag Manifolds for System
  Identification*, arXiv:2511.06416 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

namespace Manifold

namespace RealFlagManifold

noncomputable section

/-- Local operator-norm topological space instance on finite real matrices matching
`Matrix.Norms.Operator`. -/
local instance instFlagManifoldMatrixLinftyOpTop (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  Matrix.linftyOpTopologicalSpace m n ℝ

/-- Local forgetful coercion from `NormedAddCommGroup` to `SeminormedAddCommGroup` for manifold
model spaces. -/
local instance instFlagManifoldNormedToSeminormed {E : Type*} [NormedAddCommGroup E] :
    SeminormedAddCommGroup E :=
  NormedAddCommGroup.toSeminormedAddCommGroup

/-! ### 1. Extended Projector Chain and Graded Slice Projectors -/

section SliceProjectors

variable {p d : ℕ} {q : Fin d → ℕ}

/-- Extended chain of `d + 2` cumulative orthogonal projection matrices associated to a partial
flag `F : RealFlagManifold p q`, taking value `0` at `k = 0`, `F.projectorMatrix j` at
`k = j.castSucc.succ`, and `1` at `k = Fin.last (d + 1)`. -/
def extendedProjectorMatrix (F : RealFlagManifold p q) (k : Fin (d + 2)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Fin.cases 0 (Fin.lastCases 1 F.projectorMatrix) k

/-- Definitional formula for `extendedProjectorMatrix`. -/
theorem extendedProjectorMatrix_def (F : RealFlagManifold p q) (k : Fin (d + 2)) :
    F.extendedProjectorMatrix k = Fin.cases 0 (Fin.lastCases 1 F.projectorMatrix) k := by rfl

/-- At `k = 0`, `F.extendedProjectorMatrix 0 = 0`. -/
@[simp, grind =]
theorem extendedProjectorMatrix_zero (F : RealFlagManifold p q) :
    F.extendedProjectorMatrix 0 = 0 := by rfl

/-- At interior index `j.castSucc.succ` (`j : Fin d`), `F.extendedProjectorMatrix` recovers
`F.projectorMatrix j`. -/
@[simp, grind =]
theorem extendedProjectorMatrix_succ_castSucc (F : RealFlagManifold p q) (j : Fin d) :
    F.extendedProjectorMatrix j.castSucc.succ = F.projectorMatrix j := by
  rw [extendedProjectorMatrix_def, Fin.cases_succ, Fin.lastCases_castSucc]

/-- At the top index `Fin.last (d + 1)`, `F.extendedProjectorMatrix` equals `1`. -/
@[simp, grind =]
theorem extendedProjectorMatrix_last (F : RealFlagManifold p q) :
    F.extendedProjectorMatrix (Fin.last (d + 1)) = 1 := by
  have hlast : Fin.last (d + 1) = (Fin.last d).succ := rfl
  rw [hlast, extendedProjectorMatrix_def, Fin.cases_succ, Fin.lastCases_last]

/-- Every matrix in `F.extendedProjectorMatrix` is symmetric. -/
theorem extendedProjectorMatrix_isSymm (F : RealFlagManifold p q) (k : Fin (d + 2)) :
    (F.extendedProjectorMatrix k).IsSymm := by
  refine Fin.cases Matrix.isSymm_zero (fun m ↦ ?_) k
  refine Fin.lastCases ?_ (fun j ↦ ?_) m
  · rw [Fin.succ_last, extendedProjectorMatrix_last]; exact Matrix.isSymm_one
  · rw [extendedProjectorMatrix_succ_castSucc]; exact F.projectorMatrix_isSymm j

/-- Symmetry `(F.extendedProjectorMatrix k)ᵀ = F.extendedProjectorMatrix k`. -/
@[simp]
theorem extendedProjectorMatrix_transpose (F : RealFlagManifold p q) (k : Fin (d + 2)) :
    (F.extendedProjectorMatrix k)ᵀ = F.extendedProjectorMatrix k :=
  F.extendedProjectorMatrix_isSymm k

/-- Cumulative absorption `E_a * E_b = E_a` along the extended projector chain for `a ≤ b`. -/
theorem extendedProjectorMatrix_mul_of_le (F : RealFlagManifold p q) {a b : Fin (d + 2)}
    (hab : a ≤ b) :
    F.extendedProjectorMatrix a * F.extendedProjectorMatrix b = F.extendedProjectorMatrix a := by
  revert hab
  refine Fin.cases ?_ (fun a' ↦ ?_) a
  · intro _
    rw [extendedProjectorMatrix_zero, Matrix.zero_mul]
  · refine Fin.cases ?_ (fun b' ↦ ?_) b
    · intro hab; exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
    · intro hab
      have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
      revert hab hab'
      refine Fin.lastCases ?_ (fun j ↦ ?_) b'
      · intro _ _
        rw [Fin.succ_last, extendedProjectorMatrix_last, Matrix.mul_one]
      · refine Fin.lastCases ?_ (fun i ↦ ?_) a'
        · intro _ hab'
          exact absurd (hab'.trans_lt (Fin.castSucc_lt_last j)) (lt_irrefl _)
        · intro _ hab'
          have hij : i ≤ j := Fin.castSucc_le_castSucc_iff.mp hab'
          rw [extendedProjectorMatrix_succ_castSucc, extendedProjectorMatrix_succ_castSucc]
          exact F.projectorMatrix_mul_of_le hij

/-- Reverse cumulative absorption `E_b * E_a = E_a` along the extended projector chain for
`a ≤ b`. -/
theorem extendedProjectorMatrix_mul_of_ge (F : RealFlagManifold p q) {a b : Fin (d + 2)}
    (hab : a ≤ b) :
    F.extendedProjectorMatrix b * F.extendedProjectorMatrix a = F.extendedProjectorMatrix a := by
  have h := congrArg Matrix.transpose (F.extendedProjectorMatrix_mul_of_le hab)
  simpa [Matrix.transpose_mul] using h

/-- Idempotence of every extended projector matrix `F.extendedProjectorMatrix k`. -/
@[simp]
theorem extendedProjectorMatrix_mul_self (F : RealFlagManifold p q) (k : Fin (d + 2)) :
    F.extendedProjectorMatrix k * F.extendedProjectorMatrix k = F.extendedProjectorMatrix k :=
  F.extendedProjectorMatrix_mul_of_le le_rfl

/-- Every extended projector map `F ↦ F.extendedProjectorMatrix k` is `ContMDiff` of all orders
`n : ℕ∞ω`. -/
theorem contMDiff_extendedProjectorMatrix {n : ℕ∞ω} (k : Fin (d + 2)) :
    ContMDiff (model p q) 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) n
      (fun F : RealFlagManifold p q ↦ F.extendedProjectorMatrix k) := by
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simpa only [extendedProjectorMatrix_zero] using contMDiff_const
  · refine Fin.lastCases ?_ (fun j ↦ ?_) m
    · simpa only [Fin.succ_last, extendedProjectorMatrix_last] using contMDiff_const
    · simpa only [extendedProjectorMatrix_succ_castSucc] using
        contMDiff_projectorMatrix j

/-- The `k`-th graded orthogonal slice projector matrix (`k : Fin (d + 1)`) of `F`, representing
orthogonal projection onto the orthogonal complement `E_{k-1}ᗮ ⊓ E_k` (with `E_{-1} = ⊥` and
`E_d = ⊤`). -/
def sliceProjectorMatrix (F : RealFlagManifold p q) (k : Fin (d + 1)) :
    Matrix (Fin p) (Fin p) ℝ :=
  F.extendedProjectorMatrix k.succ - F.extendedProjectorMatrix k.castSucc

/-- Definitional formula for `sliceProjectorMatrix`. -/
theorem sliceProjectorMatrix_def (F : RealFlagManifold p q) (k : Fin (d + 1)) :
    F.sliceProjectorMatrix k =
      F.extendedProjectorMatrix k.succ - F.extendedProjectorMatrix k.castSucc := by rfl

/-- Every graded slice projector matrix `F.sliceProjectorMatrix k` is symmetric. -/
theorem sliceProjectorMatrix_isSymm (F : RealFlagManifold p q) (k : Fin (d + 1)) :
    (F.sliceProjectorMatrix k).IsSymm :=
  (F.extendedProjectorMatrix_isSymm k.succ).sub (F.extendedProjectorMatrix_isSymm k.castSucc)

/-- Symmetry `(F.sliceProjectorMatrix k)ᵀ = F.sliceProjectorMatrix k`. -/
@[simp]
theorem sliceProjectorMatrix_transpose (F : RealFlagManifold p q) (k : Fin (d + 1)) :
    (F.sliceProjectorMatrix k)ᵀ = F.sliceProjectorMatrix k :=
  F.sliceProjectorMatrix_isSymm k

/-- Every graded slice projector matrix `F.sliceProjectorMatrix k` is idempotent. -/
@[simp]
theorem sliceProjectorMatrix_mul_self (F : RealFlagManifold p q) (k : Fin (d + 1)) :
    F.sliceProjectorMatrix k * F.sliceProjectorMatrix k = F.sliceProjectorMatrix k := by
  have hle : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
  rw [sliceProjectorMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    F.extendedProjectorMatrix_mul_self, F.extendedProjectorMatrix_mul_self,
    F.extendedProjectorMatrix_mul_of_le hle, F.extendedProjectorMatrix_mul_of_ge hle]
  abel

private lemma sliceProjectorMatrix_mul_of_lt (F : RealFlagManifold p q) {k l : Fin (d + 1)}
    (hkl : k < l) :
    F.sliceProjectorMatrix k * F.sliceProjectorMatrix l = 0 := by
  have hle : k.succ ≤ l.castSucc := hkl
  have hk : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
  have hl : l.castSucc ≤ l.succ := Fin.castSucc_le_succ l
  rw [sliceProjectorMatrix_def, sliceProjectorMatrix_def, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub,
    F.extendedProjectorMatrix_mul_of_le (hle.trans hl),
    F.extendedProjectorMatrix_mul_of_le hle,
    F.extendedProjectorMatrix_mul_of_le (hk.trans (hle.trans hl)),
    F.extendedProjectorMatrix_mul_of_le (hk.trans hle)]
  abel

/-- Distinct graded slice projector matrices are mutually orthogonal (`P_k * P_l = 0` for
`k ≠ l`). -/
theorem sliceProjectorMatrix_mul_of_ne (F : RealFlagManifold p q) {k l : Fin (d + 1)}
    (hkl : k ≠ l) :
    F.sliceProjectorMatrix k * F.sliceProjectorMatrix l = 0 := by
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · exact F.sliceProjectorMatrix_mul_of_lt hlt
  · exact absurd rfl hkl
  · have h := congrArg Matrix.transpose (F.sliceProjectorMatrix_mul_of_lt hgt)
    simpa [Matrix.transpose_mul] using h

private lemma sum_filter_lt_sub {G : Type*} [AddCommGroup G] (g : Fin (d + 2) → G) :
    ∀ m : ℕ, (hm : m ≤ d + 1) →
      (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < m),
        (g k.succ - g k.castSucc)) = g ⟨m, Nat.lt_succ_of_le hm⟩ - g 0
  | 0, _ => by simp
  | m + 1, hm => by
      have hm' : m < d + 1 := Nat.lt_of_succ_le hm
      let km : Fin (d + 1) := ⟨m, hm'⟩
      have hfilt : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, km]
        omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < m) := by
        simp [km]
      rw [hfilt, Finset.sum_insert hnotmem, sum_filter_lt_sub g m (Nat.le_of_lt hm')]
      have hsucc : km.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have hcast : km.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ := rfl
      rw [hsucc, hcast]
      abel

/-- Telescoping recovery of each cumulative projector matrix:
`∑_{k ≤ j} F.sliceProjectorMatrix k = F.projectorMatrix j`. -/
theorem sum_sliceProjectorMatrix_le (F : RealFlagManifold p q) (j : Fin d) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val ≤ j.val), F.sliceProjectorMatrix k) =
      F.projectorMatrix j := by
  have hfilt : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val ≤ j.val) =
      Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < j.val + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hj : j.val + 1 ≤ d + 1 := Nat.succ_le_succ (Nat.le_of_lt j.isLt)
  rw [hfilt]
  simpa [sliceProjectorMatrix_def] using
    (sum_filter_lt_sub F.extendedProjectorMatrix (j.val + 1) hj).trans
      (by
        have hidx : (⟨j.val + 1, Nat.lt_succ_of_le hj⟩ : Fin (d + 2)) = j.castSucc.succ := rfl
        rw [hidx, F.extendedProjectorMatrix_succ_castSucc, F.extendedProjectorMatrix_zero,
          sub_zero])

/-- Complete resolution of the identity: the `d + 1` graded slice projector matrices sum to `1`. -/
@[simp]
theorem sum_sliceProjectorMatrix (F : RealFlagManifold p q) :
    (∑ k : Fin (d + 1), F.sliceProjectorMatrix k) = 1 := by
  have hfilt : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val < d + 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ k.isLt
  have h := sum_filter_lt_sub F.extendedProjectorMatrix (d + 1) le_rfl
  rw [hfilt] at h
  have hlast : (⟨d + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (d + 2)) = Fin.last (d + 1) := rfl
  simpa [sliceProjectorMatrix_def, hlast] using h

/-- The tuple of graded slice projector matrices `F ↦ F.sliceProjectorMatrix` is injective. -/
theorem sliceProjectorMatrix_injective :
    Function.Injective (sliceProjectorMatrix (p := p) (q := q)) := by
  intro F₁ F₂ h
  apply projectorMatrix_injective
  funext j
  rw [← F₁.sum_sliceProjectorMatrix_le j, ← F₂.sum_sliceProjectorMatrix_le j, h]

/-- Every graded slice projector map `F ↦ F.sliceProjectorMatrix k` is `ContMDiff` of all orders
`n : ℕ∞ω`. -/
theorem contMDiff_sliceProjectorMatrix {n : ℕ∞ω} (k : Fin (d + 1)) :
    ContMDiff (model p q) 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) n
      (fun F : RealFlagManifold p q ↦ F.sliceProjectorMatrix k) :=
  (contMDiff_extendedProjectorMatrix k.succ).sub (contMDiff_extendedProjectorMatrix k.castSucc)

end SliceProjectors

/-! ### 2. Canonical `O(p)`-Invariant Riemannian Metric -/

section RiemannianMetric

/-- Ambient Euclidean Hilbert space `∏_{k : Fin (d + 1)}^{L²} ℝ^{p × p}` for the scaled
slice-projector immersion of `RealFlagManifold p q`. -/
abbrev SliceAmbient (p d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin (d + 1) ↦ EuclideanSpace ℝ (Fin p × Fin p))

private def toSliceAmbientCLM (p d : ℕ) :
    (Fin (d + 1) → Matrix (Fin p) (Fin p) ℝ) →L[ℝ] SliceAmbient p d :=
  LinearMap.toContinuousLinearMap
    { toFun S := WithLp.toLp 2 fun k ↦ (1 / 2 : ℝ) • WithLp.toLp 2 (Function.uncurry (S k))
      map_add' S₁ S₂ := by
        ext k ij
        change (1 / 2 : ℝ) * (S₁ k ij.1 ij.2 + S₂ k ij.1 ij.2) =
          (1 / 2 : ℝ) * S₁ k ij.1 ij.2 + (1 / 2 : ℝ) * S₂ k ij.1 ij.2
        ring
      map_smul' c S := by
        ext k ij
        change (1 / 2 : ℝ) * (c * S k ij.1 ij.2) = c * ((1 / 2 : ℝ) * S k ij.1 ij.2)
        ring }

private def recoverProjectorsCLM (p d : ℕ) :
    SliceAmbient p d →L[ℝ] (Fin d → Matrix (Fin p) (Fin p) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun X j :=
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val ≤ j.val),
          (2 : ℝ) • Matrix.of (Function.curry (X.ofLp k).ofLp)
      map_add' X₁ X₂ := by
        ext j a b
        simp only [Pi.add_apply, Matrix.add_apply, Matrix.sum_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (2 : ℝ) * ((X₁.ofLp k).ofLp (a, b) + (X₂.ofLp k).ofLp (a, b)) =
          (2 : ℝ) * (X₁.ofLp k).ofLp (a, b) + (2 : ℝ) * (X₂.ofLp k).ofLp (a, b)
        ring
      map_smul' c X := by
        ext j a b
        simp only [Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
          Matrix.sum_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (2 : ℝ) * (c * (X.ofLp k).ofLp (a, b)) = c * ((2 : ℝ) * (X.ofLp k).ofLp (a, b))
        ring }

variable {p d : ℕ} {q : Fin d → ℕ}

/-- Scaled slice-projector immersion `ι(F)_k = (1 / 2) • P_k(F)` into `SliceAmbient p d`, inducing
the canonical `O(p)`-invariant Riemannian metric of Ye, Wong, and Lim (2022, Section 2). -/
def sliceProjectorImmersion (F : RealFlagManifold p q) : SliceAmbient p d :=
  WithLp.toLp 2 fun k : Fin (d + 1) ↦
    (1 / 2 : ℝ) • WithLp.toLp 2 (Function.uncurry (F.sliceProjectorMatrix k))

/-- Definitional formula for `sliceProjectorImmersion`. -/
theorem sliceProjectorImmersion_def (F : RealFlagManifold p q) :
    sliceProjectorImmersion F =
      WithLp.toLp 2 fun k : Fin (d + 1) ↦
        (1 / 2 : ℝ) • WithLp.toLp 2 (Function.uncurry (F.sliceProjectorMatrix k)) := by rfl

/-- Entrywise evaluation of `sliceProjectorImmersion`. -/
@[simp, grind =]
theorem sliceProjectorImmersion_apply (F : RealFlagManifold p q) (k : Fin (d + 1))
    (ij : Fin p × Fin p) :
    ((sliceProjectorImmersion F).ofLp k).ofLp ij =
      (1 / 2 : ℝ) * F.sliceProjectorMatrix k ij.1 ij.2 := by rfl

private lemma recoverProjectorsCLM_sliceProjectorImmersion (F : RealFlagManifold p q) :
    recoverProjectorsCLM p d (sliceProjectorImmersion F) = F.projectorMatrix := by
  funext j
  rw [← F.sum_sliceProjectorMatrix_le j]
  change (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k.val ≤ j.val),
      (2 : ℝ) • Matrix.of (Function.curry ((sliceProjectorImmersion F).ofLp k).ofLp)) = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext a b
  simp [Matrix.smul_apply]

/-- `sliceProjectorImmersion` is `ContMDiff` of every regularity order `n : ℕ∞ω`. -/
theorem contMDiff_sliceProjectorImmersion {n : ℕ∞ω} :
    ContMDiff (model p q) 𝓘(ℝ, SliceAmbient p d) n
      (sliceProjectorImmersion (p := p) (q := q)) := by
  have heq : sliceProjectorImmersion (p := p) (q := q) =
      toSliceAmbientCLM p d ∘ sliceProjectorMatrix := by rfl
  rw [heq]
  exact (toSliceAmbientCLM p d).contDiff.contMDiff.comp
    (contMDiff_pi_module_iff.mpr contMDiff_sliceProjectorMatrix)

/-- At every partial flag `F : RealFlagManifold p q`, the differential
`mvfderiv (model p q) sliceProjectorImmersion F` is injective. -/
theorem injective_mvfderiv_sliceProjectorImmersion (F : RealFlagManifold p q) :
    Function.Injective (mvfderiv (model p q) sliceProjectorImmersion F) := by
  obtain ⟨σ, hF⟩ := exists_flagChartOpen F
  let ψ : SliceAmbient p d → ↥(FlagModel p q) :=
    fun X ↦ readFlagChart F.monotone_profile F.le_ambient σ (recoverProjectorsCLM p d X)
  let γ : ↥(FlagModel p q) → RealFlagManifold p q :=
    flagGraph F.monotone_profile F.le_ambient σ
  have hγ_smooth : ContMDiff (model p q) (model p q) ∞ γ :=
    contMDiff_iff_forall_projectorMatrix.mpr fun j ↦
      (contDiff_projectorMatrix_flagGraph F.monotone_profile F.le_ambient σ j).contMDiff
  have hread_at :
      ContDiffAt ℝ ∞ (readFlagChart F.monotone_profile F.le_ambient σ) F.projectorMatrix :=
    (contDiffOn_readFlagChart F.monotone_profile F.le_ambient σ).contDiffAt
      ((isOpen_flagChartOpen p q F.le_ambient σ).mem_nhds hF)
  have hψ_at : ContDiffAt ℝ ∞ ψ (sliceProjectorImmersion F) := by
    have hrec : recoverProjectorsCLM p d (sliceProjectorImmersion F) = F.projectorMatrix :=
      recoverProjectorsCLM_sliceProjectorImmersion F
    exact (hrec ▸ hread_at).comp (sliceProjectorImmersion F)
      (recoverProjectorsCLM p d).contDiff.contDiffAt
  have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, SliceAmbient p d) (model p q) ψ
      (sliceProjectorImmersion F) :=
    hψ_at.contMDiffAt.mdifferentiableAt (by simp)
  have himm_mdiff : MDifferentiableAt (model p q) 𝓘(ℝ, SliceAmbient p d)
      sliceProjectorImmersion F :=
    (contMDiff_sliceProjectorImmersion (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hγ_mdiff : MDifferentiableAt (model p q) (model p q) γ ((ψ ∘ sliceProjectorImmersion) F) :=
    hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hev : (γ ∘ (ψ ∘ sliceProjectorImmersion)) =ᶠ[𝓝 F] id := by
    have hopen : IsOpen ((RealFlagManifold.projectorMatrix (p := p) (q := q)) ⁻¹'
        flagChartOpen p q F.le_ambient σ) :=
      (isOpen_flagChartOpen p q F.le_ambient σ).preimage
        (continuous_projectorMatrix (p := p) (q := q))
    filter_upwards [hopen.mem_nhds hF] with G hG
    change flagGraph F.monotone_profile F.le_ambient σ
      (readFlagChart F.monotone_profile F.le_ambient σ
        (recoverProjectorsCLM p d (sliceProjectorImmersion G))) = G
    rw [recoverProjectorsCLM_sliceProjectorImmersion G]
    exact flagGraph_readFlagChart F.monotone_profile F.le_ambient σ hG
  have hcomp_has :
      HasMFDerivAt (model p q) (model p q) (γ ∘ (ψ ∘ sliceProjectorImmersion)) F
        ((mfderiv (model p q) (model p q) γ ((ψ ∘ sliceProjectorImmersion) F)).comp
          ((mfderiv 𝓘(ℝ, SliceAmbient p d) (model p q) ψ (sliceProjectorImmersion F)).comp
            (mfderiv (model p q) 𝓘(ℝ, SliceAmbient p d) sliceProjectorImmersion F))) :=
    (hγ_mdiff.hasMFDerivAt.comp F (hψ_mdiff.hasMFDerivAt.comp F himm_mdiff.hasMFDerivAt))
  have hid_has :
      HasMFDerivAt (model p q) (model p q) (γ ∘ (ψ ∘ sliceProjectorImmersion)) F
        (ContinuousLinearMap.id ℝ (TangentSpace (model p q) F)) :=
    (hasMFDerivAt_id (I := model p q) (x := F)).congr_of_eventuallyEq hev
  have hchain :
      (mfderiv (model p q) (model p q) γ ((ψ ∘ sliceProjectorImmersion) F)).comp
          ((mfderiv 𝓘(ℝ, SliceAmbient p d) (model p q) ψ (sliceProjectorImmersion F)).comp
            (mfderiv (model p q) 𝓘(ℝ, SliceAmbient p d) sliceProjectorImmersion F)) =
        ContinuousLinearMap.id ℝ (TangentSpace (model p q) F) :=
    hcomp_has.mfderiv.symm.trans hid_has.mfderiv
  have hleft :
      Function.LeftInverse
        (fun X : SliceAmbient p d ↦
          mfderiv (model p q) (model p q) γ ((ψ ∘ sliceProjectorImmersion) F)
            (mfderiv 𝓘(ℝ, SliceAmbient p d) (model p q) ψ (sliceProjectorImmersion F) X))
        (mvfderiv (model p q) sliceProjectorImmersion F) := fun v ↦
    congrArg (fun L : TangentSpace (model p q) F →L[ℝ] TangentSpace (model p q) F ↦ L v) hchain
  exact hleft.injective

/-- Canonical real-analytic `O(p)`-invariant Riemannian metric on `RealFlagManifold p q` induced
by `sliceProjectorImmersion`. -/
def riemannianMetric (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    Bundle.ContMDiffRiemannianMetric (model p q) ω ↥(FlagModel p q)
      (fun F : RealFlagManifold p q ↦ TangentSpace (model p q) F) :=
  TauCeti.inducedRiemannianMetric sliceProjectorImmersion contMDiff_sliceProjectorImmersion
    injective_mvfderiv_sliceProjectorImmersion

/-- Definitional formula for `riemannianMetric`. -/
theorem riemannianMetric_def (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    riemannianMetric p q =
      TauCeti.inducedRiemannianMetric sliceProjectorImmersion contMDiff_sliceProjectorImmersion
        injective_mvfderiv_sliceProjectorImmersion := by rfl

instance instRiemannianBundle :
    Bundle.RiemannianBundle (fun F : RealFlagManifold p q ↦ TangentSpace (model p q) F) :=
  ⟨(riemannianMetric p q).toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundle (n : ℕ∞ω) :
    IsContMDiffRiemannianBundle (model p q) n ↥(FlagModel p q)
      (fun F : RealFlagManifold p q ↦ TangentSpace (model p q) F) :=
  (Bundle.instIsContMDiffRiemannianBundle (riemannianMetric p q)).of_le le_top

instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ↥(FlagModel p q)
      (fun F : RealFlagManifold p q ↦ TangentSpace (model p q) F) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := model p q) (n := ω)

/-- Pointwise inner product of tangent vectors on `RealFlagManifold p q` via
`sliceProjectorImmersion`. -/
@[simp]
theorem inner_tangentSpace (F : RealFlagManifold p q)
    (v w : TangentSpace (model p q) F) :
    ⟪v, w⟫_ℝ =
      ⟪mvfderiv (model p q) sliceProjectorImmersion F v,
        mvfderiv (model p q) sliceProjectorImmersion F w⟫_ℝ :=
  TauCeti.inducedRiemannianMetric_inner _ _ _ F v w

/-- Concrete nontriviality witness: the complete real flag manifold `RealFlagManifold 3 ![1, 2]` in
`ℝ³` has at least two distinct flags. -/
instance instNontrivialThreeOneTwo : Nontrivial (RealFlagManifold 3 ![1, 2]) := by
  have hq_mono : Monotone (![1, 2] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hq_le : ∀ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j ≤ 3 := by
    intro j; fin_cases j <;> decide
  let U₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let U₂ : Matrix (Fin 3) (Fin 3) ℝ := U₁.submatrix σ id
  have hU₁ : U₁ᵀ * U₁ = 1 := by simp [U₁]
  have hU₂ : U₂ᵀ * U₂ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [U₂, U₁, σ, Matrix.one_apply, Equiv.swap_apply_def]
  refine ⟨ofOrthonormalMatrix U₁ hU₁ hq_mono hq_le,
    ofOrthonormalMatrix U₂ hU₂ hq_mono hq_le, fun h ↦ ?_⟩
  have hmat := congrFun (congrFun (congrArg (fun F ↦ F.projectorMatrix 0) h) 0) 0
  rw [projectorMatrix_ofOrthonormalMatrix, projectorMatrix_ofOrthonormalMatrix] at hmat
  have hlhs : ((U₁.submatrix id (Fin.castLE (hq_le 0)) *
      (U₁.submatrix id (Fin.castLE (hq_le 0)))ᵀ) 0 0) = 1 := by
    rw [Matrix.mul_apply]
    change (∑ k : Fin 1, U₁ 0 (Fin.castLE (hq_le 0) k) * U₁ 0 (Fin.castLE (hq_le 0) k)) = 1
    rw [Fin.sum_univ_one]
    simp [U₁]
  have hrhs : ((U₂.submatrix id (Fin.castLE (hq_le 0)) *
      (U₂.submatrix id (Fin.castLE (hq_le 0)))ᵀ) 0 0) = 0 := by
    rw [Matrix.mul_apply]
    change (∑ k : Fin 1, U₂ 0 (Fin.castLE (hq_le 0) k) * U₂ 0 (Fin.castLE (hq_le 0) k)) = 0
    rw [Fin.sum_univ_one]
    simp [U₂, U₁, σ]
  linarith

end RiemannianMetric

/-! ### 3. Singleton-Signature Smooth Riemannian Isometry with the Grassmannian -/

section SingletonIsometry

variable {p r : ℕ}

/-- Embeds an `r`-plane `U : RealGrassmannian p r` as a 1-step partial flag in
`RealFlagManifold p ![r]`. -/
def ofGrassmannian (U : RealGrassmannian p r) : RealFlagManifold p ![r] :=
  ⟨{ subspace := fun _ ↦ U.submodule
     finiteDimensional := inferInstance
     mono := monotone_const
     finrank_subspace := fun j ↦ by
       rw [Fin.eq_zero j]
       exact U.finrank_submodule }⟩

/-- Definitional formula for `ofGrassmannian`. -/
theorem ofGrassmannian_def (U : RealGrassmannian p r) :
    ofGrassmannian U =
      ⟨{ subspace := fun _ ↦ U.submodule
         finiteDimensional := inferInstance
         mono := monotone_const
         finrank_subspace := fun j ↦ by
           rw [Fin.eq_zero j]
           exact U.finrank_submodule }⟩ := by rfl

/-- The unique subspace of `ofGrassmannian U` is `U.submodule`. -/
@[simp, grind =]
theorem subspace_ofGrassmannian (U : RealGrassmannian p r) :
    (ofGrassmannian U).subspace 0 = U.submodule := by
  rw [subspace_def, ofGrassmannian_def]

/-- The cumulative projector matrix of `ofGrassmannian U` at index `0` is `U.projectorMatrix`. -/
@[simp, grind =]
theorem projectorMatrix_ofGrassmannian (U : RealGrassmannian p r) :
    (ofGrassmannian U).projectorMatrix 0 = U.projectorMatrix := by
  apply (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) ((ofGrassmannian U).projectorMatrix 0) =
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) U.projectorMatrix
  rw [toEuclideanCLM_projectorMatrix, RealGrassmannian.toEuclideanCLM_projectorMatrix,
    starProjection_def, RealGrassmannian.starProjection_def, subspace_ofGrassmannian]

/-- First graded slice projector matrix `(ofGrassmannian U).sliceProjectorMatrix 0 =
U.projectorMatrix`. -/
@[simp, grind =]
theorem sliceProjectorMatrix_ofGrassmannian_zero (U : RealGrassmannian p r) :
    (ofGrassmannian U).sliceProjectorMatrix 0 = U.projectorMatrix := by
  have h1 : ((0 : Fin 2).succ : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  rw [sliceProjectorMatrix_def, h1, h0, extendedProjectorMatrix_succ_castSucc,
    extendedProjectorMatrix_zero, sub_zero, projectorMatrix_ofGrassmannian]

/-- Second graded slice projector matrix `(ofGrassmannian U).sliceProjectorMatrix 1 =
1 - U.projectorMatrix`. -/
@[simp, grind =]
theorem sliceProjectorMatrix_ofGrassmannian_one (U : RealGrassmannian p r) :
    (ofGrassmannian U).sliceProjectorMatrix 1 = 1 - U.projectorMatrix := by
  have h2 : ((1 : Fin 2).succ : Fin 3) = Fin.last 2 := rfl
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  rw [sliceProjectorMatrix_def, h2, h1, extendedProjectorMatrix_last,
    extendedProjectorMatrix_succ_castSucc, projectorMatrix_ofGrassmannian]

/-- Extracts the underlying `r`-plane in `RealGrassmannian p r` from a 1-step flag
`F : RealFlagManifold p ![r]`. -/
def toGrassmannian (F : RealFlagManifold p ![r]) : RealGrassmannian p r :=
  ⟨⟨(F.subspace 0).map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, F.finrank_subspace 0]
    rfl⟩⟩

/-- Definitional formula for `toGrassmannian`. -/
theorem toGrassmannian_def (F : RealFlagManifold p ![r]) :
    toGrassmannian F =
      ⟨⟨(F.subspace 0).map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap, by
        rw [LinearEquiv.finrank_map_eq, F.finrank_subspace 0]
        rfl⟩⟩ := by rfl

/-- The Euclidean subspace of `toGrassmannian F` is `F.subspace 0`. -/
@[simp, grind =]
theorem submodule_toGrassmannian (F : RealFlagManifold p ![r]) :
    (toGrassmannian F).submodule = F.subspace 0 := by
  rw [RealGrassmannian.submodule_def, toGrassmannian_def]
  ext x
  rw [TauCeti.finiteGrassmannian.mem_toEuclidean, Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hxy : y = x := WithLp.ofLp_injective 2 hyx
  exact hxy ▸ hy

/-- The projector matrix of `toGrassmannian F` is `F.projectorMatrix 0`. -/
@[simp, grind =]
theorem projectorMatrix_toGrassmannian (F : RealFlagManifold p ![r]) :
    (toGrassmannian F).projectorMatrix = F.projectorMatrix 0 := by
  apply (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (toGrassmannian F).projectorMatrix =
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (F.projectorMatrix 0)
  rw [RealGrassmannian.toEuclideanCLM_projectorMatrix, toEuclideanCLM_projectorMatrix,
    RealGrassmannian.starProjection_def, starProjection_def, submodule_toGrassmannian]

/-- `toGrassmannian` is a left inverse to `ofGrassmannian`. -/
@[simp, grind =]
theorem toGrassmannian_ofGrassmannian (U : RealGrassmannian p r) :
    toGrassmannian (ofGrassmannian U) = U := by
  apply RealGrassmannian.ext_submodule
  simp

/-- `ofGrassmannian` is a left inverse to `toGrassmannian`. -/
@[simp, grind =]
theorem ofGrassmannian_toGrassmannian (F : RealFlagManifold p ![r]) :
    ofGrassmannian (toGrassmannian F) = F := by
  apply ext_subspace
  intro j
  rw [Fin.eq_zero j]
  simp

/-- `ofGrassmannian` is `ContMDiff` of every regularity order `n : ℕ∞ω`. -/
theorem contMDiff_ofGrassmannian {n : ℕ∞ω} :
    ContMDiff (RealGrassmannian.model p r) (model p ![r]) n
      (ofGrassmannian (p := p) (r := r)) := by
  rw [contMDiff_iff_forall_projectorMatrix]
  intro j
  rw [Fin.eq_zero j]
  simpa using RealGrassmannian.contMDiff_projectorMatrix

/-- `toGrassmannian` is `ContMDiff` of every regularity order `n : ℕ∞ω`. -/
theorem contMDiff_toGrassmannian {n : ℕ∞ω} :
    ContMDiff (model p ![r]) (RealGrassmannian.model p r) n
      (toGrassmannian (p := p) (r := r)) := by
  rw [RealGrassmannian.contMDiff_iff_projectorMatrix]
  have hfun :
      (RealGrassmannian.projectorMatrix (p := p) (r := r) ∘ toGrassmannian) =
        fun F : RealFlagManifold p ![r] ↦ F.projectorMatrix 0 := by
    funext F; exact projectorMatrix_toGrassmannian F
  rw [hfun]
  exact contMDiff_projectorMatrix 0

/-- Smooth (`C^∞`) diffeomorphism between `RealGrassmannian p r` and the 1-step flag manifold
`RealFlagManifold p ![r]`. -/
def singletonDiffeomorph (p r : ℕ) :
    Diffeomorph (RealGrassmannian.model p r) (model p ![r])
      (RealGrassmannian p r) (RealFlagManifold p ![r]) ∞ where
  toFun := ofGrassmannian
  invFun := toGrassmannian
  left_inv := toGrassmannian_ofGrassmannian
  right_inv := ofGrassmannian_toGrassmannian
  contMDiff_toFun := contMDiff_ofGrassmannian
  contMDiff_invFun := contMDiff_toGrassmannian

/-- Definitional formula for `singletonDiffeomorph`. -/
theorem singletonDiffeomorph_def (p r : ℕ) :
    singletonDiffeomorph p r =
      { toFun := ofGrassmannian
        invFun := toGrassmannian
        left_inv := toGrassmannian_ofGrassmannian
        right_inv := ofGrassmannian_toGrassmannian
        contMDiff_toFun := contMDiff_ofGrassmannian
        contMDiff_invFun := contMDiff_toGrassmannian } := by rfl

/-- Applying `singletonDiffeomorph p r` evaluates `ofGrassmannian`. -/
@[simp, grind =]
theorem singletonDiffeomorph_apply (U : RealGrassmannian p r) :
    singletonDiffeomorph p r U = ofGrassmannian U := by rfl

/-- Applying `(singletonDiffeomorph p r).symm` evaluates `toGrassmannian`. -/
@[simp, grind =]
theorem singletonDiffeomorph_symm_apply (F : RealFlagManifold p ![r]) :
    (singletonDiffeomorph p r).symm F = toGrassmannian F := by rfl

private def singletonPairIsometry (p : ℕ) :
    EuclideanSpace ℝ (Fin p × Fin p) →ₗᵢ[ℝ] SliceAmbient p 1 where
  toFun X := WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)]
  map_add' X Y := by
    ext k ij
    fin_cases k <;> simp [add_comm]
  map_smul' c X := by
    ext k ij
    fin_cases k <;> simp [mul_left_comm]
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    have h0 :
        (WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
            SliceAmbient p 1).ofLp 0 = (1 / Real.sqrt 2) • X := rfl
    have h1 :
        (WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
            SliceAmbient p 1).ofLp 1 = -((1 / Real.sqrt 2) • X) := rfl
    change ⟪(WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
          SliceAmbient p 1).ofLp 0,
        (WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
          SliceAmbient p 1).ofLp 0⟫_ℝ +
      ⟪(WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
          SliceAmbient p 1).ofLp 1,
        (WithLp.toLp 2 ![(1 / Real.sqrt 2) • X, -((1 / Real.sqrt 2) • X)] :
          SliceAmbient p 1).ofLp 1⟫_ℝ = ⟪X, X⟫_ℝ
    rw [h0, h1, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      real_inner_smul_right]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    have hprod : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ⟪X, X⟫_ℝ) = (1 / 2 : ℝ) * ⟪X, X⟫_ℝ := by
      rw [← mul_assoc, hsq]
    rw [hprod]
    ring

private lemma sliceProjectorImmersion_ofGrassmannian_eq (U : RealGrassmannian p r) :
    sliceProjectorImmersion (ofGrassmannian U) =
      singletonPairIsometry p (RealGrassmannian.projectorImmersion U) +
        WithLp.toLp 2
          ![0, (1 / 2 : ℝ) • WithLp.toLp 2 (Function.uncurry (1 : Matrix (Fin p) (Fin p) ℝ))] := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  ext k ij
  fin_cases k
  · simp only [Fin.zero_eta, sliceProjectorImmersion_apply,
      sliceProjectorMatrix_ofGrassmannian_zero, WithLp.ofLp_add, Pi.add_apply,
      singletonPairIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RealGrassmannian.projectorImmersion_apply]
    change (1 / 2 : ℝ) * U.projectorMatrix ij.1 ij.2 =
      (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * U.projectorMatrix ij.1 ij.2)
    rw [← mul_assoc, hsq]
  · change (1 / 2 : ℝ) * (ofGrassmannian U).sliceProjectorMatrix 1 ij.1 ij.2 =
      (-(1 / Real.sqrt 2 * (RealGrassmannian.projectorImmersion U).ofLp ij)) +
        (1 / 2 : ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ) ij.1 ij.2
    rw [sliceProjectorMatrix_ofGrassmannian_one, Matrix.sub_apply,
      RealGrassmannian.projectorImmersion_apply, ← neg_mul]
    have hneg : -(1 / Real.sqrt 2) * (1 / Real.sqrt 2) = -(1 / 2 : ℝ) := by
      rw [neg_mul, hsq]
    rw [← mul_assoc, hneg]
    ring

/-- Canonical smooth Riemannian isometry between `RealGrassmannian p r` and the 1-step partial flag
manifold `RealFlagManifold p ![r]`. -/
def singletonRiemannianIsometry (p r : ℕ) :
    TauCeti.RiemannianIsometry (RealGrassmannian.model p r) (model p ![r])
      (RealGrassmannian p r) (RealFlagManifold p ![r]) where
  toDiffeomorph := singletonDiffeomorph p r
  inner_mfderiv' U v w := by
    rw [inner_tangentSpace, RealGrassmannian.inner_tangentSpace]
    let L := (singletonPairIsometry p).toContinuousLinearMap
    let c₀ : SliceAmbient p 1 :=
      WithLp.toLp 2
        ![0, (1 / 2 : ℝ) • WithLp.toLp 2 (Function.uncurry (1 : Matrix (Fin p) (Fin p) ℝ))]
    let aff : EuclideanSpace ℝ (Fin p × Fin p) → SliceAmbient p 1 := fun X ↦ L X + c₀
    have hcomp : sliceProjectorImmersion ∘ (singletonDiffeomorph p r :
        RealGrassmannian p r → RealFlagManifold p ![r]) =
        aff ∘ RealGrassmannian.projectorImmersion := by
      funext W
      exact sliceProjectorImmersion_ofGrassmannian_eq W
    have haff_has :
        HasFDerivAt aff L (RealGrassmannian.projectorImmersion U) :=
      L.hasFDerivAt.add_const c₀
    have hmdiff_gr : MDifferentiableAt (RealGrassmannian.model p r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin p × Fin p)) RealGrassmannian.projectorImmersion U :=
      (RealGrassmannian.contMDiff_projectorImmersion (k := 1)).mdifferentiable one_ne_zero U
    have hmdiff_fl : MDifferentiableAt (model p ![r]) 𝓘(ℝ, SliceAmbient p 1)
        sliceProjectorImmersion (singletonDiffeomorph p r U) :=
      (contMDiff_sliceProjectorImmersion (n := 1)).mdifferentiable one_ne_zero
        (singletonDiffeomorph p r U)
    have hmdiff_diffeo : MDifferentiableAt (RealGrassmannian.model p r) (model p ![r])
        (singletonDiffeomorph p r) U :=
      (singletonDiffeomorph p r).contMDiff.mdifferentiable (by simp) U
    have hlhs_has :
        HasMFDerivAt (RealGrassmannian.model p r) 𝓘(ℝ, SliceAmbient p 1)
          (sliceProjectorImmersion ∘ singletonDiffeomorph p r) U
          ((mvfderiv (model p ![r]) sliceProjectorImmersion (singletonDiffeomorph p r U)).comp
            (mfderiv (RealGrassmannian.model p r) (model p ![r]) (singletonDiffeomorph p r) U)) :=
      hmdiff_fl.hasMFDerivAt.comp U hmdiff_diffeo.hasMFDerivAt
    have hrhs_has :
        HasMFDerivAt (RealGrassmannian.model p r) 𝓘(ℝ, SliceAmbient p 1)
          (aff ∘ RealGrassmannian.projectorImmersion) U
          (L.comp (mvfderiv (RealGrassmannian.model p r) RealGrassmannian.projectorImmersion U)) :=
      haff_has.hasMFDerivAt.comp U hmdiff_gr.hasMFDerivAt
    have hchain :
        (mvfderiv (model p ![r]) sliceProjectorImmersion (singletonDiffeomorph p r U)).comp
            (mfderiv (RealGrassmannian.model p r) (model p ![r]) (singletonDiffeomorph p r) U) =
          L.comp (mvfderiv (RealGrassmannian.model p r) RealGrassmannian.projectorImmersion U) := by
      have hrhs_has' :
          HasMFDerivAt (RealGrassmannian.model p r) 𝓘(ℝ, SliceAmbient p 1)
            (sliceProjectorImmersion ∘ singletonDiffeomorph p r) U
            (L.comp
              (mvfderiv (RealGrassmannian.model p r) RealGrassmannian.projectorImmersion U)) :=
        hcomp ▸ hrhs_has
      exact hlhs_has.mfderiv.symm.trans hrhs_has'.mfderiv
    have hv := congrArg (fun T : TangentSpace (RealGrassmannian.model p r) U →L[ℝ]
        SliceAmbient p 1 ↦ T v) hchain
    have hw := congrArg (fun T : TangentSpace (RealGrassmannian.model p r) U →L[ℝ]
        SliceAmbient p 1 ↦ T w) hchain
    dsimp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw]
    exact (singletonPairIsometry p).inner_map_map _ _

/-- Underlying diffeomorphism of `singletonRiemannianIsometry p r`. -/
@[simp]
theorem toDiffeomorph_singletonRiemannianIsometry (p r : ℕ) :
    (singletonRiemannianIsometry p r).toDiffeomorph = singletonDiffeomorph p r := by rfl

/-- Applying `singletonRiemannianIsometry p r` evaluates `ofGrassmannian`. -/
@[simp, grind =]
theorem singletonRiemannianIsometry_apply (U : RealGrassmannian p r) :
    singletonRiemannianIsometry p r U = ofGrassmannian U := by rfl

/-- Applying `(singletonRiemannianIsometry p r).symm` evaluates `toGrassmannian`. -/
@[simp, grind =]
theorem singletonRiemannianIsometry_symm_apply (F : RealFlagManifold p ![r]) :
    (singletonRiemannianIsometry p r).symm F = toGrassmannian F := by
  rw [TauCeti.RiemannianIsometry.coe_symm, toDiffeomorph_singletonRiemannianIsometry]
  rfl

/-- `singletonRiemannianIsometry p r` intertwines the Riemannian gradient `mgradient` of any
real-valued function `φ : RealFlagManifold p ![r] → ℝ` differentiable at
`singletonRiemannianIsometry p r U`. -/
theorem mfderiv_singletonRiemannianIsometry_mgradient
    {φ : RealFlagManifold p ![r] → ℝ} {U : RealGrassmannian p r}
    (hφ : MDifferentiableAt (model p ![r]) 𝓘(ℝ) φ (singletonRiemannianIsometry p r U)) :
    mfderiv (RealGrassmannian.model p r) (model p ![r]) (singletonRiemannianIsometry p r) U
        (TauCeti.Manifold.mgradient (RealGrassmannian.model p r)
          (φ ∘ singletonRiemannianIsometry p r) U) =
      TauCeti.Manifold.mgradient (model p ![r]) φ (singletonRiemannianIsometry p r U) :=
  (singletonRiemannianIsometry p r).isLocalRiemannianIsometry.mfderiv_mgradient_comp hφ

/-- `singletonRiemannianIsometry p r` intertwines the Riemannian exponential maps on
`RealGrassmannian p r` and `RealFlagManifold p ![r]`. -/
theorem riemannianExp_singletonRiemannianIsometry
    (U : RealGrassmannian p r) (v : TangentSpace (RealGrassmannian.model p r) U) :
    TauCeti.Manifold.riemannianExp (model p ![r]) (RealFlagManifold p ![r])
        (singletonRiemannianIsometry p r U)
        (mfderiv (RealGrassmannian.model p r) (model p ![r])
          (singletonRiemannianIsometry p r) U v) =
      singletonRiemannianIsometry p r
        (TauCeti.Manifold.riemannianExp (RealGrassmannian.model p r)
          (RealGrassmannian p r) U v) :=
  (singletonRiemannianIsometry p r).riemannianExp_mfderiv U v

end SingletonIsometry

end

end RealFlagManifold

end Manifold
