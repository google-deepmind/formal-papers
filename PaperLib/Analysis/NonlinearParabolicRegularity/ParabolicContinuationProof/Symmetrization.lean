module

public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hessian-Argument Symmetrization for Fully Nonlinear Parabolic Operators

Defines the matrix-argument symmetrization `symmJetOp F` of a fully nonlinear 2-jet operator
`F(x, z, p, R)` and the corresponding preimage jet domain `symmJetDomain Ω_jet`, and proves that
symmetrization preserves openness, `C^∞` smoothness, corner compatibility, and maximal continuation
while enforcing symmetry of the matrix partial derivative `matrixPartialDeriv`.

## Main declarations

* `TauCeti.PDE.symmJetOp`, `TauCeti.PDE.symmJetDomain`: matrix-argument symmetrization of `F` and
  its preimage 2-jet domain, together with `_def` and `@[simp, grind =]` characterization lemmas.
* `TauCeti.PDE.isOpen_symmJetDomain`, `TauCeti.PDE.contDiffOn_symmJetOp`: openness and `C^∞`
  regularity preservation under symmetrization.
* `TauCeti.PDE.matrixPartialDeriv_symmJetOp_isSymm`,
  `TauCeti.PDE.matrixPartialDeriv_symmJetOp_eq_of_isSymm`,
  `TauCeti.PDE.matrixPartialDeriv_symmJetOp_eq_of_mem`: unconditional symmetry of
  `matrixPartialDeriv (symmJetOp F x z p) R` and agreement with `matrixPartialDeriv (F x z p) R`
  when `R` and `matrixPartialDeriv (F x z p) R` are symmetric.
* `TauCeti.PDE.satisfiesNonlinearParabolicCompatibility_symmJetOp`: preservation of infinite-order
  corner compatibility.
* `TauCeti.PDE.hasMaximalParabolicContinuationFrom_of_symmJetOp`: maximal continuation for the
  symmetrized problem implies maximal continuation for the original operator `F`.
* `TauCeti.PDE.symmJetOp_nonsymm_fin2_witness`: positive witness in `Fin 2` (in Lean with standard
  axioms) showing symmetrization cancels an antisymmetric off-diagonal term
  `z * (R 0 1 - R 1 0)`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Function Matrix Set Topology PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

private lemma mat_isSymm_symm (R : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (R + Rᵀ)).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply]; ring

private lemma symm_eq_self_of_isSymm {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm) :
    (1 / 2 : ℝ) • (R + Rᵀ) = R := by
  ext i j
  have hij : R j i = R i j := congrFun (congrFun hR.eq i) j
  simp [Matrix.transpose_apply, hij]
  ring

private def symmMatCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ (1 / 2 : ℝ) • (R + Rᵀ)
      map_add' := fun A B ↦ by
        rw [Matrix.transpose_add, add_add_add_comm, smul_add]
      map_smul' := fun c A ↦ by
        rw [Matrix.transpose_smul, ← smul_add, smul_comm, RingHom.id_apply] }
    1
    (fun R ↦ by
      rw [one_mul]
      refine (Matrix.norm_le_iff (norm_nonneg R)).mpr fun i j ↦ ?_
      change |(1 / 2 : ℝ) * (R i j + R j i)| ≤ ‖R‖
      have hi : |R i j| ≤ ‖R‖ := by
        simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm R (i := i) (j := j))
      have hj : |R j i| ≤ ‖R‖ := by
        simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm R (i := j) (j := i))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (R i j) (R j i)])

private lemma symmMatCLM_apply (R : Matrix (Fin n) (Fin n) ℝ) :
    symmMatCLM n R = (1 / 2 : ℝ) • (R + Rᵀ) := rfl

private def jetSymmCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap (symmMatCLM n)))

private lemma jetSymmCLM_apply
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    jetSymmCLM n q = (q.1, q.2.1, q.2.2.1, (1 / 2 : ℝ) • (q.2.2.2 + q.2.2.2ᵀ)) := rfl

/-! ### Section 1: Symmetrized operator and domain -/

section SymmDef

/-- Matrix-argument symmetrization of a fully nonlinear 2-jet operator `F(x, z, p, R)`,
evaluating `F` at the symmetric part `(1 / 2 : ℝ) • (R + Rᵀ)` of `R`. -/
def symmJetOp
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  F x z p ((1 / 2 : ℝ) • (R + Rᵀ))

/-- Definitional unfolding of `symmJetOp`. -/
theorem symmJetOp_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    symmJetOp F x z p R = F x z p ((1 / 2 : ℝ) • (R + Rᵀ)) := by
  rw [symmJetOp]

/-- Pointwise evaluation rule for `symmJetOp`. -/
@[simp, grind =]
theorem symmJetOp_apply
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    symmJetOp F x z p R = F x z p ((1 / 2 : ℝ) • (R + Rᵀ)) :=
  symmJetOp_def F x z p R

/-- On symmetric matrices `R`, `symmJetOp F x z p R` agrees with `F x z p R`. -/
theorem symmJetOp_eq_self
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm) :
    symmJetOp F x z p R = F x z p R := by
  rw [symmJetOp_apply, symm_eq_self_of_isSymm hR]

/-- Preimage of a 2-jet domain `Ω_jet` under the matrix symmetrization map
`(x, z, p, R) ↦ (x, z, p, (1 / 2) • (R + Rᵀ))`. -/
def symmJetDomain
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  {q | (q.1, q.2.1, q.2.2.1, (1 / 2 : ℝ) • (q.2.2.2 + q.2.2.2ᵀ)) ∈ Ω_jet}

/-- Definitional unfolding of `symmJetDomain`. -/
theorem symmJetDomain_def
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)) :
    symmJetDomain Ω_jet =
      {q | (q.1, q.2.1, q.2.2.1, (1 / 2 : ℝ) • (q.2.2.2 + q.2.2.2ᵀ)) ∈ Ω_jet} := by
  rw [symmJetDomain]

/-- Membership characterization for `symmJetDomain`. -/
@[simp, grind =]
theorem mem_symmJetDomain_iff
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    q ∈ symmJetDomain Ω_jet ↔
      (q.1, q.2.1, q.2.2.1, (1 / 2 : ℝ) • (q.2.2.2 + q.2.2.2ᵀ)) ∈ Ω_jet := by
  rw [symmJetDomain_def, Set.mem_ofPred_eq]

/-- A 2-jet `(x, z, p, R) ∈ Ω_jet` with symmetric `R` belongs to `symmJetDomain Ω_jet`. -/
theorem mem_symmJetDomain_of_isSymm
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {x : EuclideanSpace ℝ (Fin n)} {z : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hq : (x, z, p, R) ∈ Ω_jet) (hR : R.IsSymm) :
    (x, z, p, R) ∈ symmJetDomain Ω_jet := by
  rw [mem_symmJetDomain_iff, symm_eq_self_of_isSymm hR]
  exact hq

end SymmDef

/-! ### Section 2: Openness, smoothness, and matrix partial derivatives -/

section OpenSmoothDeriv

/-- `symmJetDomain Ω_jet` is open whenever `Ω_jet` is open. -/
theorem isOpen_symmJetDomain
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    (hΩ : IsOpen Ω_jet) :
    IsOpen (symmJetDomain Ω_jet) := by
  have hpre : symmJetDomain Ω_jet = jetSymmCLM n ⁻¹' Ω_jet := by
    ext q; simp [jetSymmCLM_apply]
  rw [hpre]
  exact hΩ.preimage (jetSymmCLM n).continuous

/-- `symmJetOp F` is `C^∞` on `symmJetDomain Ω_jet` whenever `F` is `C^∞` on `Ω_jet`. -/
theorem contDiffOn_symmJetOp
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      Ω_jet) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ ↦ symmJetOp F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (symmJetDomain Ω_jet) := by
  have hcomp :
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
          Matrix (Fin n) (Fin n) ℝ ↦ symmJetOp F q.1 q.2.1 q.2.2.1 q.2.2.2) =
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
          Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ jetSymmCLM n := by
    ext q; simp [jetSymmCLM_apply]
  rw [hcomp]
  exact hF_sm.comp (jetSymmCLM n).contDiff.contDiffOn fun _ hq ↦
    (mem_symmJetDomain_iff Ω_jet _).mp hq

/-- The matrix partial derivative of `symmJetOp F x z p` is unconditionally symmetric at every
matrix `R`. -/
theorem matrixPartialDeriv_symmJetOp_isSymm
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    (matrixPartialDeriv (symmJetOp F x z p) R).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, matrixPartialDeriv_apply, matrixPartialDeriv_apply]
  have hfun :
      (fun s : ℝ ↦ symmJetOp F x z p (R + s • Matrix.single j i (1 : ℝ))) =
        fun s : ℝ ↦ symmJetOp F x z p (R + s • Matrix.single i j (1 : ℝ)) := by
    funext s
    simp only [symmJetOp_apply]
    congr 2
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_single, Matrix.transpose_single]
    ext a b
    simp [add_assoc, add_left_comm, add_comm]
  rw [hfun]

private lemma matrixPartialDeriv_eq_fderiv_single {G : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hG : DifferentiableAt ℝ G R) (i j : Fin n) :
    matrixPartialDeriv G R i j = fderiv ℝ G R (Matrix.single i j (1 : ℝ)) := by
  rw [matrixPartialDeriv_apply]
  have hlin0 : HasDerivAt (fun s : ℝ ↦ s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j (1 : ℝ)) 0 :=
    HasDerivAt.congr_deriv
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (Matrix.single i j (1 : ℝ)))
      (one_smul ℝ (Matrix.single i j (1 : ℝ)))
  have hlin : HasDerivAt (fun s : ℝ ↦ R + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j (1 : ℝ)) 0 := HasDerivAt.const_add R hlin0
  have hG' : HasFDerivAt G (fderiv ℝ G R) (R + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    simpa using hG.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (R + s • Matrix.single i j (1 : ℝ)))
      (fderiv ℝ G R (Matrix.single i j (1 : ℝ))) 0 :=
    hG'.comp_hasDerivAt 0 hlin
  exact hcomp.deriv

/-- At a symmetric matrix `R` where `F x z p` is differentiable and `matrixPartialDeriv (F x z p) R`
is symmetric, `matrixPartialDeriv (symmJetOp F x z p) R` equals `matrixPartialDeriv (F x z p) R`. -/
theorem matrixPartialDeriv_symmJetOp_eq_of_isSymm
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {z : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hF : DifferentiableAt ℝ (F x z p) R) (hR : R.IsSymm)
    (hP : (matrixPartialDeriv (F x z p) R).IsSymm) :
    matrixPartialDeriv (symmJetOp F x z p) R = matrixPartialDeriv (F x z p) R := by
  ext i j
  rw [matrixPartialDeriv_apply]
  have hfun : (fun s : ℝ ↦ symmJetOp F x z p (R + s • Matrix.single i j (1 : ℝ))) =
      fun s : ℝ ↦ F x z p (R + s • symmMatCLM n (Matrix.single i j (1 : ℝ))) := by
    funext s
    rw [symmJetOp_apply, ← symmMatCLM_apply, map_add, map_smul,
      symmMatCLM_apply, symm_eq_self_of_isSymm hR]
  have hlin0 : HasDerivAt (fun s : ℝ ↦ s • symmMatCLM n (Matrix.single i j (1 : ℝ)))
      (symmMatCLM n (Matrix.single i j (1 : ℝ))) 0 :=
    HasDerivAt.congr_deriv
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (symmMatCLM n (Matrix.single i j (1 : ℝ))))
      (one_smul ℝ (symmMatCLM n (Matrix.single i j (1 : ℝ))))
  have hlin : HasDerivAt (fun s : ℝ ↦ R + s • symmMatCLM n (Matrix.single i j (1 : ℝ)))
      (symmMatCLM n (Matrix.single i j (1 : ℝ))) 0 := HasDerivAt.const_add R hlin0
  have hF' : HasFDerivAt (F x z p) (fderiv ℝ (F x z p) R)
      (R + (0 : ℝ) • symmMatCLM n (Matrix.single i j (1 : ℝ))) := by
    simpa using hF.hasFDerivAt
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ F x z p (R + s • symmMatCLM n (Matrix.single i j (1 : ℝ))))
      (fderiv ℝ (F x z p) R (symmMatCLM n (Matrix.single i j (1 : ℝ)))) 0 :=
    hF'.comp_hasDerivAt 0 hlin
  rw [hfun, hcomp.deriv, symmMatCLM_apply, Matrix.transpose_single, map_smul, map_add,
    smul_eq_mul, ← matrixPartialDeriv_eq_fderiv_single hF i j,
    ← matrixPartialDeriv_eq_fderiv_single hF j i]
  have hsym_ij : matrixPartialDeriv (F x z p) R j i = matrixPartialDeriv (F x z p) R i j :=
    congrFun (congrFun hP.eq i) j
  rw [hsym_ij]
  ring

/-- Open-domain form of `matrixPartialDeriv_symmJetOp_eq_of_isSymm`: if `F` is `C^∞` on an open
set `Ω_jet` containing `(x, z, p, R)` with `R.IsSymm` and `(matrixPartialDeriv (F x z p) R).IsSymm`,
then `matrixPartialDeriv (symmJetOp F x z p) R = matrixPartialDeriv (F x z p) R`. -/
theorem matrixPartialDeriv_symmJetOp_eq_of_mem
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x : EuclideanSpace ℝ (Fin n)} {z : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hq : (x, z, p, R) ∈ Ω_jet) (hR : R.IsSymm)
    (hP : (matrixPartialDeriv (F x z p) R).IsSymm) :
    matrixPartialDeriv (symmJetOp F x z p) R = matrixPartialDeriv (F x z p) R := by
  have hF_at : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (x, z, p, R) :=
    hF_sm.contDiffAt (hΩ.mem_nhds hq)
  have hmap : ContDiffAt ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (x, z, p, M)) R :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hF_cd := hF_at.comp R hmap
  have hF_M : DifferentiableAt ℝ (F x z p) R := hF_cd.differentiableAt (by simp)
  exact matrixPartialDeriv_symmJetOp_eq_of_isSymm hF_M hR hP

end OpenSmoothDeriv

/-! ### Section 3: Corner compatibility and maximal continuation reduction -/

section CompatibilityAndContinuation

/-- Infinite-order corner compatibility for `F` transfers to its matrix symmetrization
`symmJetOp F`, because every local smooth witness `w` has a symmetric spatial Hessian on a
neighborhood of `(x, 0)`. -/
theorem satisfiesNonlinearParabolicCompatibility_symmJetOp
    {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U F g u₀) :
    SatisfiesNonlinearParabolicCompatibility Q U (symmJetOp F) g u₀ := by
  obtain ⟨w, δ, hδ, hw_cd, hw_init, hw_bc, hw_res⟩ :=
    satisfiesNonlinearParabolicCompatibility_iff.mp hcompat
  refine satisfiesNonlinearParabolicCompatibility_iff.mpr
    ⟨w, δ, hδ, hw_cd, hw_init, hw_bc, fun x hx m ↦ ?_⟩
  have hw0 : ContDiffAt ℝ ∞ (uncurry w) (x, 0) :=
    hw_cd x hx 0 (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hδ, hδ⟩)
  have hev_cd : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 (x, 0),
      ContDiffAt ℝ 2 (uncurry w) z :=
    (hw0.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  have hev_eq :
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (w z.1) z.2 -
          symmJetOp F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
            (hessianMatrix (fun y ↦ w y z.2) z.1)) =ᶠ[𝓝 (x, 0)]
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (w z.1) z.2 -
          F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
            (hessianMatrix (fun y ↦ w y z.2) z.1)) := by
    refine hev_cd.mono fun z hz ↦ ?_
    dsimp only
    have hz_x : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ w y z.2) z.1 :=
      hz.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
    rw [symmJetOp_eq_self F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
      (hessianMatrix_isSymm hz_x)]
  rw [(hev_eq.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hw_res x hx m

/-- Reduction of maximal continuation: if `Ω_jet` is open and `F` is `C^∞` on `Ω_jet`, then any
maximal parabolic continuation for `(symmJetDomain Ω_jet, symmJetOp F)` gives a maximal parabolic
continuation for `(Ω_jet, F)` with the exact same maximal horizon `T_max` and solution `u`. -/
theorem hasMaximalParabolicContinuationFrom_of_symmJetOp
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      Ω_jet)
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmax : HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ symmJetDomain Ω_jet}
      (fun x _t z p r ↦ symmJetOp F x z p r) (fun x _t ↦ g x) u₀) :
    HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀ := by
  obtain ⟨T_max, u, hT_pos, hu_sm, hu_jet, hu_pde, hu_init, hu_bc, halt⟩ := hmax
  have hhess_symm : ∀ x ∈ closure Q, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_max →
      (hessianMatrix (fun y ↦ u y t) x).IsSymm := fun x hx t ht0 ht_lt ↦ by
    have hu_x : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ u y t) x :=
      ((hu_sm x hx t ht0 ht_lt).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    exact hessianMatrix_isSymm hu_x
  refine ⟨T_max, u, hT_pos, hu_sm, ?_, ?_, hu_init, hu_bc, ?_⟩
  · intro x hx t ht0 ht_lt
    have hj := (mem_symmJetDomain_iff Ω_jet _).mp (hu_jet x hx t ht0 ht_lt)
    rwa [symm_eq_self_of_isSymm (hhess_symm x hx t ht0 ht_lt)] at hj
  · intro x hx t ht0 ht_lt
    have hp := hu_pde x hx t ht0 ht_lt
    dsimp only at hp ⊢
    rwa [symmJetOp_eq_self F x (u x t) (gradient (fun y ↦ u y t) x)
      (hhess_symm x (subset_closure hx) t ht0.le ht_lt)] at hp
  · intro hfin
    refine halt fun T_star hT_star_pos hTs_star ↦ ?_
    obtain ⟨⟨K_jet, hK_comp, hK_sub, hK_mem⟩, ⟨lam₁, Lam₁, hlam₁, hLam₁, hpar_mem⟩, hCm⟩ :=
      hfin T_star hT_star_pos hTs_star
    have hlt_of_Ico : ∀ {t : ℝ}, t ∈ Ico 0 T_star → ENNReal.ofReal t < T_max := fun ht ↦
      hTs_star ▸ (ENNReal.ofReal_lt_ofReal_iff hT_star_pos).mpr ht.2
    have hclosed_symm : IsClosed {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ | q.2.2.2.2.IsSymm} := by
      have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
          EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ (q.2.2.2.2ᵀ, q.2.2.2.2)) :=
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          continuous_snd))).matrix_transpose.prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      exact isClosed_diagonal.preimage hcont
    refine ⟨⟨K_jet ∩ {q | q.2.2.2.2.IsSymm}, hK_comp.inter_right hclosed_symm, ?_, ?_⟩,
      ⟨lam₁, Lam₁, hlam₁, hLam₁, ?_⟩, fun m _ ↦ hCm m (mod_cast le_top)⟩
    · intro q hq
      exact mem_symmJetDomain_of_isSymm (hK_sub hq.1) hq.2
    · intro z hz
      exact ⟨hK_mem z hz, hhess_symm z.1 hz.1 z.2 hz.2.1 (hlt_of_Ico hz.2)⟩
    · intro z hz
      have hpar := hpar_mem z hz
      dsimp only at hpar ⊢
      have hP_symm : (matrixPartialDeriv (F z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
          (hessianMatrix (fun y ↦ u y z.2) z.1)).IsSymm :=
        (isUniformlyParabolicMatrix_iff.mp hpar).2.2.1
      rw [matrixPartialDeriv_symmJetOp_eq_of_mem hΩ hF_sm (hK_sub (hK_mem z hz))
        (hhess_symm z.1 hz.1 z.2 hz.2.1 (hlt_of_Ico hz.2)) hP_symm]
      exact hpar

end CompatibilityAndContinuation

/-! ### Section 4: Positive witness in `Fin 2` -/

section PositiveWitness

/-- Under standard Lean axioms, positive witness in `Fin 2`: symmetrizing
`F_nonsymm x z p R := R 0 0 + R 1 1 + z * (R 0 1 - R 1 0)` cancels the antisymmetric off-diagonal
term `z * (R 0 1 - R 1 0)`, producing `R 0 0 + R 1 1` with `(1, 1)`-uniformly parabolic symmetric
matrix partial derivative `1 : Matrix (Fin 2) (Fin 2) ℝ` even when `F_nonsymm` itself has
non-symmetric matrix partial derivative at `z = 1`. -/
theorem symmJetOp_nonsymm_fin2_witness :
    let F_nonsymm : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun _ z _ R ↦ R 0 0 + R 1 1 + z * (R 0 1 - R 1 0)
    (∀ x z p R, symmJetOp F_nonsymm x z p R = R 0 0 + R 1 1) ∧
    (∀ x z p R, matrixPartialDeriv (symmJetOp F_nonsymm x z p) R = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ x z p R, IsUniformlyParabolicMatrix 1 1 (matrixPartialDeriv (symmJetOp F_nonsymm x z p) R)) ∧
    (∀ x p R, ¬ (matrixPartialDeriv (F_nonsymm x 1 p) R).IsSymm) := by
  intro F_nonsymm
  have hsym : ∀ x z p R, symmJetOp F_nonsymm x z p R = R 0 0 + R 1 1 := by
    intro x z p R
    simp only [symmJetOp_apply, F_nonsymm, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  have hmpd : ∀ x z p R,
      matrixPartialDeriv (symmJetOp F_nonsymm x z p) R = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x z p R
    have hlin : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, symmJetOp F_nonsymm x z p M =
        ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * M i j := fun M ↦ by
      rw [hsym]
      simp [Fin.sum_univ_two]
    exact matrixPartialDeriv_trace_mul hlin R
  refine ⟨hsym, hmpd, fun x z p R ↦ ?_, fun x p R hanti ↦ ?_⟩
  · rw [hmpd x z p R]
    exact isUniformlyParabolicMatrix_one
  · have hlin1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, F_nonsymm x 1 p M =
        ∑ i : Fin 2, ∑ j : Fin 2, !![(1 : ℝ), 1; -1, 1] i j * M i j := fun M ↦ by
      simp only [F_nonsymm, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hm1 : matrixPartialDeriv (F_nonsymm x 1 p) R = !![(1 : ℝ), 1; -1, 1] :=
      matrixPartialDeriv_trace_mul hlin1 R
    have h01 := congrFun (congrFun hanti.eq 1) 0
    rw [hm1, Matrix.transpose_apply] at h01
    norm_num at h01

end PositiveWitness

end TauCeti.PDE
