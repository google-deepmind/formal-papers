module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hermitian $\mathfrak{sl}_2$ $*$-Representations, Casimir Sectors, and Ladder Isometries

This module develops the general theory of Hermitian $\mathfrak{sl}_2$ $*$-representations on
complex inner product spaces, their quadratic Casimir operator, simultaneous orthogonal sector
decompositions, normalized ladder isometries, and finite-dimensional spectral branching:

1. **Hermitian $\mathfrak{sl}_2$ $*$-representations (`Sl2StarRep.IsSl2StarRep`)**:
   equivalence with `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm` under Hermiticity of `Sz` and adjointness
   of `Sp` and `Sm`, normal- and anti-normal-ordered identities for `Sl2StarRep.casimirOp`,
   symmetry, commutation with all generators, and positive semidefiniteness.
2. **Joint Casimir and magnetic sectors (`Sl2StarRep.sector`, `Sl2StarRep.casimirSector`)**:
   normalized raising/lowering ladder maps `Sl2StarRep.stepRaiseIsometry`,
   `Sl2StarRep.raiseToTopIsometry`, and `Sl2StarRep.ladderIsometry`, together with $M$-independence
   of matrix elements and restricted traces for operators commuting with `Sz, Sp, Sm`.
3. **Finite-dimensional spectral decomposition and rank-nullity branching**:
   vanishing of invalid `(twoS, twoM)` sectors, pairwise orthogonality of sectors, exhaustion of
   `V` and `casimirSector twoS` by valid sectors, multiplicity formula
   `dim (casimirSector twoS) = (twoS + 1) * dim (sector twoS twoS)`, and the highest-weight
   rank-nullity identity `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`.
4. **Spin-$1/2$ Pauli witness (`Sl2StarRep.isSl2StarRep_spinHalf`)**:
   concrete realization on `EuclideanSpace ℂ (Fin 2)` verifying `finrank (sector ... 1 1) = 1`,
   `finrank (sector ... 1 (-1)) = 1`, and `sector ... 0 0 = ⊥`.

## Main declarations

* `Sl2StarRep.IsSl2StarRep`, `Sl2StarRep.casimirOp`: Hermitian $\mathfrak{sl}_2$ $*$-representation
  predicate and quadratic Casimir operator `Sz² + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`.
* `Sl2StarRep.IsSl2StarRep.toIsSl2Triple`, `Sl2StarRep.IsSl2StarRep.ofIsSl2Triple`:
  bridge to Mathlib's `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`.
* `Sl2StarRep.IsSl2StarRep.casimirOp_isSymmetric`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sz`,
  `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sp`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sm`,
  `Sl2StarRep.IsSl2StarRep.inner_casimirOp_nonneg`: symmetry, centrality, and positivity of
  `casimirOp`.
* `Sl2StarRep.casimirEigenvalue`, `Sl2StarRep.szEigenvalue`, `Sl2StarRep.sector`,
  `Sl2StarRep.casimirSector`, `Sl2StarRep.raiseCoeff`: eigenvalues, joint sectors, and ladder
  normalization constants.
* `Sl2StarRep.IsSl2StarRep.stepRaiseIsometry`, `Sl2StarRep.IsSl2StarRep.raiseToTopIsometry`,
  `Sl2StarRep.IsSl2StarRep.ladderIsometry`: unitary ladder equivalences between `(twoS, twoM)`
  sectors.
* `Sl2StarRep.IsSl2StarRep.ladderIsometry_comm_of_comm`,
  `Sl2StarRep.IsSl2StarRep.inner_ladderIsometry_of_comm`,
  `Sl2StarRep.IsSl2StarRep.trace_restrict_sector_eq_of_comm`:
  spin-$0$ Wigner–Eckart commutation and $M$-independence of inner products and sector traces.
* `Sl2StarRep.IsSl2StarRep.orthogonalFamily_sector`,
  `Sl2StarRep.IsSl2StarRep.sector_eq_bot_of_not_valid`,
  `Sl2StarRep.IsSl2StarRep.iSup_sector_eq_top`,
  `Sl2StarRep.IsSl2StarRep.casimirSector_eq_iSup_sector`,
  `Sl2StarRep.IsSl2StarRep.finrank_casimirSector_eq`,
  `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`:
  finite-dimensional spectral decomposition and rank-nullity branching.
* `Sl2StarRep.spinHalfSz`, `Sl2StarRep.spinHalfSp`, `Sl2StarRep.spinHalfSm`,
  `Sl2StarRep.isSl2StarRep_spinHalf`: explicit spin-$1/2$ Pauli realization on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling,
  *Solving one-body ensemble N-representability problems with spin*, arXiv:2412.01805 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section StarRepAndCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Hermitian $\mathfrak{sl}_2$ $*$-representation on a complex inner product space `V`. -/
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm

/-- The quadratic Casimir operator `Sz ^ 2 + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`. -/
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)

/-- Definitional unfolding of `Sl2StarRep.casimirOp`. -/
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.casimirOp`. -/
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    mul_apply_eq_comp]

namespace IsSl2StarRep

variable {Sz Sp Sm : V →ₗ[ℂ] V}

/-- The lowering operator is adjoint to the raising operator: `⟪Sm x, y⟫ = ⟪x, Sp y⟫`. -/
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _

/-- Any `IsSl2StarRep` with `Sz ≠ 0` induces `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`. -/
theorem toIsSl2Triple (h : IsSl2StarRep Sz Sp Sm) (hsz : Sz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Sz) Sp Sm where
  h_ne_zero h0 := hsz <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h0 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left (two_ne_zero' ℂ)
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact h.comm_sp_sm
  lie_h_e_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul]
    calc (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v)
        = (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • Sp v := by rw [hv]
      _ = (2 • Sp) v := by rw [two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sm v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply]
    calc (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v)
        = (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • (-Sm v) := by rw [hv]
      _ = (-(2 • Sm)) v := by
          rw [LinearMap.neg_apply, two_smul, two_smul, LinearMap.add_apply]
          abel

/-- Conversely, an `IsSl2Triple` for `((2 : ℂ) • Sz, Sp, Sm)` with Hermitian generators
yields an `IsSl2StarRep`. -/
theorem ofIsSl2Triple (ht : IsSl2Triple ((2 : ℂ) • Sz) Sp Sm)
    (hsz : Sz.IsSymmetric) (hadj : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ) :
    IsSl2StarRep Sz Sp Sm where
  sz_isSymmetric := hsz
  sp_adjoint_sm := hadj
  comm_sp_sm := by
    have he := ht.lie_e_f
    rwa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp] at he
  comm_sz_sp := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_e_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul] at hv
    have h2 : (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) = (2 : ℂ) • Sp v := by
      calc (2 : ℂ) • (Sz (Sp v) - Sp (Sz v))
          = (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v) := smul_sub _ _ _
        _ = (2 • Sp) v := hv
        _ = (2 : ℂ) • Sp v := by rw [two_smul, two_smul, LinearMap.add_apply]
    calc (Sz ∘ₗ Sp - Sp ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sp v) - Sp (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sp v) - Sp (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sp v) := by rw [h2]
      _ = Sp v := by rw [smul_smul]; norm_num
  comm_sz_sm := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_f_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply] at hv
    have h2 : (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) = (2 : ℂ) • (-Sm v) := by
      calc (2 : ℂ) • (Sz (Sm v) - Sm (Sz v))
          = (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v) := smul_sub _ _ _
        _ = -(2 • Sm) v := hv
        _ = (2 : ℂ) • (-Sm v) := by
            rw [two_smul, two_smul, LinearMap.add_apply]
            abel
    calc (Sz ∘ₗ Sm - Sm ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sm v) - Sm (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sm v) - Sm (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (-Sm v)) := by rw [h2]
      _ = (-Sm) v := by rw [smul_smul]; norm_num

/-- Normal-ordered Casimir identity: `S² = Sz² + Sz + Sm ∘ₗ Sp`. -/
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, mul_apply_eq_comp]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module

/-- Anti-normal-ordered Casimir identity: `S² = Sz² - Sz + Sp ∘ₗ Sm`. -/
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, mul_apply_eq_comp]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module

/-- The Casimir operator of an `IsSl2StarRep` is symmetric (Hermitian). -/
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]

/-- `casimirOp` commutes with `Sz`. -/
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, mul_apply_eq_comp] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]

/-- `casimirOp` commutes with `Sp`. -/
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, mul_apply_eq_comp] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module

/-- `casimirOp` commutes with `Sm`. -/
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, mul_apply_eq_comp] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module

/-- The Casimir operator is positive semidefinite: `0 ≤ Re ⟪x, casimirOp x⟫`. -/
theorem inner_casimirOp_nonneg (h : IsSl2StarRep Sz Sp Sm) (x : V) :
    0 ≤ (⟪x, casimirOp Sz Sp Sm x⟫_ℂ).re := by
  have h1 : ⟪x, Sz (Sz x)⟫_ℂ = ((‖Sz x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sz_isSymmetric x (Sz x), inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, Sp (Sm x)⟫_ℂ = ((‖Sm x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sm_adjoint_sp x (Sm x), inner_self_eq_norm_sq_to_K]; simp
  have h3 : ⟪x, Sm (Sp x)⟫_ℂ = ((‖Sp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sp_adjoint_sm x (Sp x), inner_self_eq_norm_sq_to_K]; simp
  rw [casimirOp_apply, inner_add_right, inner_smul_right, inner_add_right, h1, h2, h3]
  have hcast : (((‖Sz x‖ ^ 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (((‖Sm x‖ ^ 2 : ℝ) : ℂ) + ((‖Sp x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖Sz x‖ ^ 2 + (1 / 2 : ℝ) * (‖Sm x‖ ^ 2 + ‖Sp x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

end IsSl2StarRep

end StarRepAndCasimir

section SectorAndLadder

/-- The quadratic Casimir eigenvalue `(twoS / 2) * (twoS / 2 + 1)` for `twoS = 2s`. -/
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)

/-- Definitional unfolding of `Sl2StarRep.casimirEigenvalue`. -/
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl

/-- `casimirEigenvalue` is injective on `ℕ`. -/
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))

/-- The spin-projection eigenvalue `m = twoM / 2` for `twoM = 2m`. -/
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2

/-- Definitional unfolding of `Sl2StarRep.szEigenvalue`. -/
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl

/-- `szEigenvalue` is injective on `ℤ`. -/
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast

/-- The joint `(twoS, twoM)` eigenspace of `casimirOp Sz Sp Sm` and `Sz`. -/
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)

/-- Definitional unfolding of `Sl2StarRep.sector`. -/
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl

/-- Membership characterization for `Sl2StarRep.sector`. -/
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

/-- The total-spin Casimir eigenspace for `twoS = 2s`. -/
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)

/-- Definitional unfolding of `Sl2StarRep.casimirSector`. -/
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl

/-- Membership characterization for `Sl2StarRep.casimirSector`. -/
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]

/-- Squared ladder normalization `(s - m)(s + m + 1) = (2s - 2m)(2s + 2m + 2) / 4`. -/
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4

/-- Definitional unfolding of `Sl2StarRep.raiseCoeff`. -/
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl

/-- Positivity of `raiseCoeff` for `-(twoS : ℤ) ≤ twoM < twoS`. -/
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity

namespace IsSl2StarRep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}

private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

/-- `Sp` maps `sector twoS twoM` into `sector twoS (twoM + 2)`. -/
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- `Sm` maps `sector twoS twoM` into `sector twoS (twoM - 2)`. -/
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- Action of `Sm ∘ Sp` on `sector twoS twoM`. -/
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, mul_apply_eq_comp] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module

/-- Action of `Sp ∘ Sm` on `sector twoS twoM`. -/
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, mul_apply_eq_comp] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module

/-- Squared norm identity `‖Sp v‖² = raiseCoeff twoS twoM * ‖v‖²` on `sector twoS twoM`. -/
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp

/-- Highest-weight characterization: `v ∈ sector twoS twoS ↔ Sp v = 0 ∧ (2 • Sz) v = twoS • v`. -/
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, mul_apply_eq_comp] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module

/-- Single-step normalized raising isometry `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS (twoM + 2)`. -/
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.val,
    Submodule.smul_mem _ _ (h.sp_mem_sector v.property)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.val, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.property)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.val) = v.val
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.property, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.property
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.val) = w.val
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.val‖ = ‖v.val‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.val‖ ^ 2 = (α * ‖v.val‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.property, ← hαsq]
        ring
      have hnorm : ‖Sp v.val‖ = α * ‖v.val‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.val)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.val))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }

/-- Evaluation of `stepRaiseIsometry` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.val := by
  rfl

/-- Evaluation of `stepRaiseIsometry.symm` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.val := by
  rfl

private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _

private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl

private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))

/-- Canonical normalized iterated raising isometry from `sector twoS twoM` to `sector twoS twoS`. -/
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)

/-- Canonical ladder linear isometry equivalence `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS twoM'`. -/
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm

/-- `ladderIsometry` from `twoM` to itself is the identity map. -/
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]

section InvariantOperator

variable {E : V →ₗ[ℂ] V}

/-- An operator commuting with `Sz, Sp, Sm` commutes with `casimirOp Sz Sp Sm`. -/
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']

/-- An operator commuting with `Sz, Sp, Sm` preserves every `(twoS, twoM)` sector. -/
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩

private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.val
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep

/-- **Spin-$0$ Wigner–Eckart commutation**: `ladderIsometry` commutes with any invariant `E`. -/
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.val, mem_sector_map_of_comm hEz hEp hEm w.property⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.val, mem_sector_map_of_comm hEz hEp hEm w.property⟩ =
      Φ ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.val, mem_sector_map_of_comm hEz hEp hEm v.property⟩) : V)
  exact congrArg Subtype.val h_symm

/-- **$M$-independence of matrix elements** for spin-$0$ invariant operators. -/
theorem inner_ladderIsometry_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (x y : sector Sz Sp Sm twoS twoM) :
    ⟪(h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : V),
        E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : V)⟫_ℂ =
      ⟪(x : V), E (y : V)⟫_ℂ := by
  let Φ := h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  rw [h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' y]
  exact Φ.inner_map_map x ⟨E y.val, mem_sector_map_of_comm hEz hEp hEm y.property⟩

/-- **$M$-independence of sector traces** for spin-$0$ invariant operators. -/
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']

end InvariantOperator

section FiniteDimensionalSpectrum

private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', mul_apply_eq_comp, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', mul_apply_eq_comp, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', mul_apply_eq_comp, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', mul_apply_eq_comp, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', mul_apply_eq_comp] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', mul_apply_eq_comp] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, mul_apply_eq_comp] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, mul_apply_eq_comp] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl

/-- Distinct `(twoS, twoM)` sectors are pairwise orthogonal. -/
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.property with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.property with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.val, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.val, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.val, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.val, Module.End.mem_eigenspace_iff.mpr hyc⟩

variable [FiniteDimensional ℂ V]

/-- Invalid `(twoS, twoM)` pairs give `sector = ⊥`. -/
theorem sector_eq_bot_of_not_valid (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ}
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    sector Sz Sp Sm twoS twoM = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  obtain ⟨twoS', twoM', hlo', hhi', hpar', hc', hμ'⟩ :=
    exists_twoS_twoM_of_hasJointEigenvector h hv0 hcas hsz
  obtain rfl := casimirEigenvalue_inj hc'
  obtain rfl := szEigenvalue_inj hμ'
  exact hbad ⟨hlo', hhi', hpar'⟩

/-- Simultaneous spectral decomposition: the `(twoS, twoM)` sectors span all of `V`. -/
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)

/-- Every `casimirSector twoS` decomposes orthogonally over its `twoS + 1` magnetic sectors. -/
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

/-- Dimension of `casimirSector twoS`: `(twoS + 1)` times the highest-weight multiplicity. -/
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.property)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.val, hle k y.property⟩, y.property⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]

/-- Rank-nullity branching identity for any finite-dimensional `IsSl2StarRep`. -/
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.val v.property)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.val.val, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.property),
            Module.End.mem_eigenspace_iff.mp x.val.property⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.property
         exact ⟨⟨⟨y.val, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.val,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.property).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega

end FiniteDimensionalSpectrum

end IsSl2StarRep

end SectorAndLadder

section SpinHalfWitness

/-- Spin-`z` Pauli generator `(1 / 2) σ_z` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfSz`. -/
theorem spinHalfSz_def :
    (spinHalfSz : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSz`. -/
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Raising Pauli generator `σ_+` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSp`. -/
theorem spinHalfSp_def :
    (spinHalfSp : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSp`. -/
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl

/-- Lowering Pauli generator `σ_-` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSm`. -/
theorem spinHalfSm_def :
    (spinHalfSm : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSm`. -/
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl

/-- Non-vacuity witness: the spin-`1/2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` satisfy
`Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_spinHalf : IsSl2StarRep spinHalfSz spinHalfSp spinHalfSm where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, spinHalfSz_apply, Fin.isValue, one_div, neg_mul,
      RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, map_mul, map_inv₀, one_ne_zero, map_neg,
      mul_neg, ite_mul, map_ofNat]
    ring
  sp_adjoint_sm x y := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  comm_sp_sm := by
    ext v i
    fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  comm_sz_sp := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring
  comm_sz_sm := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring

/-- The spin-`1/2` generator `spinHalfSz` is nonzero. -/
theorem spinHalfSz_ne_zero : spinHalfSz ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [EuclideanSpace.basisFun_apply] at h00

/-- The Casimir operator of the spin-`1/2` Pauli representation equals `(3 / 4) • id`. -/
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 1` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 1) = 1 := by
  have hmem : ∀ v : EuclideanSpace ℂ (Fin 2),
      v ∈ sector spinHalfSz spinHalfSp spinHalfSm 1 1 ↔ v 1 = 0 := fun v ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      isSl2StarRep_spinHalf.mem_sector_top_iff_sp_eq_zero, PiLp.ext_iff, PiLp.ext_iff]
    simp only [Fin.forall_fin_two, spinHalfSp_apply, PiLp.smul_apply,
      spinHalfSz_apply, smul_eq_mul, Fin.isValue]
    constructor
    · rintro ⟨⟨h0, _⟩, _⟩; simpa using h0
    · intro h1; simp [h1]
  let e : sector spinHalfSz spinHalfSp spinHalfSm 1 1 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.val 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨WithLp.toLp 2 ![c, 0], (hmem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ by
        fin_cases i <;> simp [(hmem v.val).mp v.property]
      right_inv := fun c ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 (-1)` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_neg_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 (-1)) = 1 := by
  have heq := (isSl2StarRep_spinHalf.stepRaiseIsometry 1 (-1) (by omega) (by omega)).toLinearEquiv
  rw [heq.finrank_eq]
  exact finrank_sector_spinHalf_one_one

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 0 0` is trivial (`⊥`). -/
theorem sector_spinHalf_zero_zero :
    sector spinHalfSz spinHalfSp spinHalfSm 0 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcas := (mem_sector_iff.mp hv).1
  rw [casimirOp_spinHalf, LinearMap.smul_apply, LinearMap.id_apply, casimirEigenvalue_def] at hcas
  norm_num at hcas
  exact hcas

end SpinHalfWitness

end Sl2StarRep
