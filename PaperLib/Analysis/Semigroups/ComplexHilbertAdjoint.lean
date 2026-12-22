module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import PaperLib.Analysis.Semigroups.CommutingPerturbation
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Complex Hilbert-Space Adjoint Semigroups and Unbounded Adjoint Resolvents

This module develops the Hilbert-space adjoint $C_0$-semigroup `complexHilbertAdjoint` for a
complex-linear strongly continuous semigroup `S` on a complex Hilbert space `H`, together with
the unbounded adjoint resolvent duality
`z ∈ A†.continuousResolventSet ↔ star z ∈ A.continuousResolventSet` and
`A†.resolvent z = (A.resolvent (star z)).adjoint`.

## Main declarations

* `LinearPMap.IsResolventAt.adjoint`, `LinearPMap.mem_resolventSet_adjoint_of_mem_resolventSet`,
  `LinearPMap.resolvent_adjoint_of_mem_resolventSet`,
  `LinearPMap.norm_resolvent_adjoint_of_mem_resolventSet`: adjoint resolvent duality for any
  densely defined unbounded linear operator on a Hilbert space over an `RCLike` field.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexHilbertAdjoint`: complex-linear
  Hilbert-space adjoint $C_0$-semigroup `S†`, with `complexHilbertAdjoint_def`,
  `complexHilbertAdjoint_apply`, `complexHilbertAdjoint_apply_apply`,
  `complexHilbertAdjoint_realOperator`, `isComplexLinear_complexHilbertAdjoint`,
  `complexLinearOperator_complexHilbertAdjoint`, `inner_complexHilbertAdjoint_left`,
  `inner_complexHilbertAdjoint_right`, `norm_complexHilbertAdjoint_apply`,
  `norm_complexHilbertAdjoint_realOperator`, `HasGrowthBound.complexHilbertAdjoint`,
  `growthBound_complexHilbertAdjoint`, `complexHilbertAdjoint_complexHilbertAdjoint`,
  `complexHilbertAdjoint_ofBounded`, and `complexHilbertAdjoint_expShift`.
* `StronglyContinuousSemigroup.isFormalAdjoint_complexGenerator_complexHilbertAdjoint`,
  `StronglyContinuousSemigroup.complexGenerator_complexHilbertAdjoint`,
  `StronglyContinuousSemigroup.adjoint_adjoint_complexGenerator`,
  `StronglyContinuousSemigroup.mem_resolventSet_adjoint_complexGenerator_iff`,
  `StronglyContinuousSemigroup.resolvent_adjoint_complexGenerator`,
  `StronglyContinuousSemigroup.norm_resolvent_adjoint_complexGenerator`:
  identification of the generator of `S.complexHilbertAdjoint hS` with `(S.complexGenerator hS)†`
  and exact conjugate-parameter resolvent duality.
* Nontrivial non-self-adjoint witness on `ℂ`:
  `TauCeti.Semigroups.complexHilbertAdjoint_unitary_witness` showing `(-I) ∈ ρ(A) \ ρ(A†)` and
  `‖R(1 + I, A)‖ ≠ ‖R(1 + I, A†)‖` while `‖R(1 + I, A†)‖ = ‖R(star (1 + I), A)‖`.

## References

* Filippo Dell'Oro, *A remark on the growth rate of operator semigroups under resolvent bounds*,
  arXiv:2505.12807 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped NNReal InnerProductSpace ComplexConjugate LinearPMap

namespace LinearPMap

section AdjointResolvent

open scoped LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- If `A : E →ₗ.[𝕜] E` is densely defined and `R` is the resolvent inverse of `z • I - A`,
then `R†` is the resolvent inverse of `(starRingEnd 𝕜 z) • I - A†`. -/
theorem IsResolventAt.adjoint {A : E →ₗ.[𝕜] E} (hdense : Dense (A.domain : Set E))
    {z : 𝕜} {R : E →L[𝕜] E} (hR : A.IsResolventAt z R) :
    (A†).IsResolventAt ((starRingEnd 𝕜) z) (ContinuousLinearMap.adjoint R) := by
  have hpair (y : E) (v : A.domain) :
      ⟪(starRingEnd 𝕜) z • ContinuousLinearMap.adjoint R y - y, (v : E)⟫_𝕜 =
        ⟪ContinuousLinearMap.adjoint R y, A v⟫_𝕜 := by
    have hv_left : R (z • (v : E) - A v) = (v : E) := hR.apply_smul_sub v
    have hRv : R (A v) = z • R (v : E) - (v : E) := by
      have hlin := hv_left
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hlin
      exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hlin).symm
    calc ⟪(starRingEnd 𝕜) z • ContinuousLinearMap.adjoint R y - y, (v : E)⟫_𝕜
        = z * ⟪ContinuousLinearMap.adjoint R y, (v : E)⟫_𝕜 - ⟪y, (v : E)⟫_𝕜 := by
          simp [inner_sub_left, inner_smul_left]
      _ = z * ⟪y, R (v : E)⟫_𝕜 - ⟪y, (v : E)⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪y, z • R (v : E) - (v : E)⟫_𝕜 := by
          simp [inner_sub_right, inner_smul_right]
      _ = ⟪y, R (A v)⟫_𝕜 := by rw [hRv]
      _ = ⟪ContinuousLinearMap.adjoint R y, A v⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_inner_left]
  have hmem (y : E) : ContinuousLinearMap.adjoint R y ∈ (A†).domain :=
    mem_adjoint_domain_of_exists _ ⟨_, hpair y⟩
  refine ⟨hmem, fun y ↦ ?_, fun w ↦ ?_⟩
  · rw [adjoint_apply_eq hdense ⟨ContinuousLinearMap.adjoint R y, hmem y⟩ (hpair y)]
    abel
  · refine ext_inner_left 𝕜 fun u ↦ ?_
    have hRu : R u ∈ A.domain := hR.mem_domain u
    have hAdj := adjoint_isFormalAdjoint hdense w ⟨R u, hRu⟩
    have hinner_sym : ⟪R u, (A†) w⟫_𝕜 = ⟪A ⟨R u, hRu⟩, (w : E)⟫_𝕜 := by
      have hc := congrArg (starRingEnd 𝕜) hAdj
      simpa only [inner_conj_symm] using hc
    calc ⟪u, ContinuousLinearMap.adjoint R ((starRingEnd 𝕜) z • (w : E) - (A†) w)⟫_𝕜
        = ⟪R u, (starRingEnd 𝕜) z • (w : E) - (A†) w⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = (starRingEnd 𝕜) z * ⟪R u, (w : E)⟫_𝕜 - ⟪R u, (A†) w⟫_𝕜 := by
          simp [inner_sub_right, inner_smul_right]
      _ = (starRingEnd 𝕜) z * ⟪R u, (w : E)⟫_𝕜 - ⟪A ⟨R u, hRu⟩, (w : E)⟫_𝕜 := by
          rw [hinner_sym]
      _ = ⟪z • R u - A ⟨R u, hRu⟩, (w : E)⟫_𝕜 := by
          simp [inner_sub_left, inner_smul_left]
      _ = ⟪u, (w : E)⟫_𝕜 := by rw [hR.smul_sub_apply u]

/-- For a densely defined `A : E →ₗ.[𝕜] E`, `z ∈ A.continuousResolventSet` implies
`conj z ∈ A†.continuousResolventSet`. -/
theorem mem_resolventSet_adjoint_of_mem_resolventSet {A : E →ₗ.[𝕜] E}
    (hdense : Dense (A.domain : Set E)) {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    (starRingEnd 𝕜) z ∈ (A†).continuousResolventSet :=
  ((isResolventAt_resolvent hz).adjoint hdense).mem_continuousResolventSet

/-- For a densely defined `A : E →ₗ.[𝕜] E` and `z ∈ A.continuousResolventSet`,
`R(conj z, A†) = R(z, A)†`. -/
theorem resolvent_adjoint_of_mem_resolventSet {A : E →ₗ.[𝕜] E}
    (hdense : Dense (A.domain : Set E)) {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    (A†).resolvent ((starRingEnd 𝕜) z) = ContinuousLinearMap.adjoint (A.resolvent z) :=
  resolvent_eq_of_isResolventAt ((isResolventAt_resolvent hz).adjoint hdense)

/-- For a densely defined `A : E →ₗ.[𝕜] E` and `z ∈ A.continuousResolventSet`,
`‖R(conj z, A†)‖ = ‖R(z, A)‖`. -/
theorem norm_resolvent_adjoint_of_mem_resolventSet {A : E →ₗ.[𝕜] E}
    (hdense : Dense (A.domain : Set E)) {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    ‖(A†).resolvent ((starRingEnd 𝕜) z)‖ = ‖A.resolvent z‖ := by
  rw [resolvent_adjoint_of_mem_resolventSet hdense hz, LinearIsometryEquiv.norm_map]

end AdjointResolvent

end LinearPMap

namespace TauCeti.Semigroups

section ComplexHilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace StronglyContinuousSemigroup

private lemma complexAdjoint_eq_hilbertAdjoint_apply (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) (y : H) :
    ContinuousLinearMap.adjoint (S.complexLinearOperator hS t) y =
      (@StronglyContinuousSemigroup.hilbertAdjoint H _ (InnerProductSpace.rclikeToReal ℂ H) _ S)
        t y := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let Sadj :=
    (@StronglyContinuousSemigroup.hilbertAdjoint H _ (InnerProductSpace.rclikeToReal ℂ H) _ S)
  set d : H := ContinuousLinearMap.adjoint (S.complexLinearOperator hS t) y - Sadj t y
  have hre : RCLike.re ⟪d, d⟫_ℂ = 0 := by
    change RCLike.re ⟪ContinuousLinearMap.adjoint (S.complexLinearOperator hS t) y - Sadj t y,
        d⟫_ℂ = 0
    rw [inner_sub_left, map_sub, ContinuousLinearMap.adjoint_inner_left]
    have h1 : RCLike.re ⟪Sadj t y, d⟫_ℂ = RCLike.re ⟪y, S.complexLinearOperator hS t d⟫_ℂ := by
      rw [← real_inner_eq_re_inner, ← real_inner_eq_re_inner, complexLinearOperator_apply]
      exact S.inner_hilbertAdjoint_left t y d
    rw [h1, sub_self]
  have hsq : ‖d‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) d]
    exact hre
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The **complex Hilbert-space adjoint $C_0$-semigroup** `S.complexHilbertAdjoint hS` associated
to a complex-linear $C_0$-semigroup `S` on a complex Hilbert space `H`, given at time `t` by
`(S.complexLinearOperator hS t)†`. -/
def complexHilbertAdjoint (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) :
    StronglyContinuousSemigroup H where
  toFun t := (ContinuousLinearMap.adjoint (S.complexLinearOperator hS t)).restrictScalars ℝ
  map_zero' := by
    ext x
    simp [ContinuousLinearMap.adjoint_id]
  map_add' s t := by
    ext x
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
    have hadd : S.complexLinearOperator hS (s + t) =
        (S.complexLinearOperator hS t).comp (S.complexLinearOperator hS s) := by
      rw [add_comm, complexLinearOperator_add]
    rw [hadd, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  continuousAt_zero' x := by
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    let Sadj :=
      (@StronglyContinuousSemigroup.hilbertAdjoint H _ (InnerProductSpace.rclikeToReal ℂ H) _ S)
    have hcont : ContinuousAt (fun t : ℝ≥0 ↦ Sadj t x) 0 := Sadj.continuousAt_zero x
    have heq : (fun t : ℝ≥0 ↦
          ((ContinuousLinearMap.adjoint (S.complexLinearOperator hS t)).restrictScalars ℝ) x) =
        fun t : ℝ≥0 ↦ Sadj t x := by
      ext t
      exact complexAdjoint_eq_hilbertAdjoint_apply S hS t x
    simpa only [heq] using hcont

/-- Function-level unfolding of `StronglyContinuousSemigroup.complexHilbertAdjoint`. -/
theorem complexHilbertAdjoint_def (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) :
    ⇑(S.complexHilbertAdjoint hS) =
      fun t ↦ (ContinuousLinearMap.adjoint (S.complexLinearOperator hS t)).restrictScalars ℝ := by
  rw [complexHilbertAdjoint]
  rfl

/-- Evaluation of `S.complexHilbertAdjoint hS` at nonnegative time `t : ℝ≥0`. -/
@[simp, grind =]
theorem complexHilbertAdjoint_apply (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (t : ℝ≥0) :
    S.complexHilbertAdjoint hS t =
      (ContinuousLinearMap.adjoint (S.complexLinearOperator hS t)).restrictScalars ℝ := by
  rw [complexHilbertAdjoint]
  rfl

/-- Pointwise evaluation of `S.complexHilbertAdjoint hS` at `t : ℝ≥0` and `x : H`. -/
theorem complexHilbertAdjoint_apply_apply (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) (x : H) :
    S.complexHilbertAdjoint hS t x =
      ContinuousLinearMap.adjoint (S.complexLinearOperator hS t) x := by
  rw [complexHilbertAdjoint_apply, ContinuousLinearMap.coe_restrictScalars']

/-- Real-time evaluation of `S.complexHilbertAdjoint hS` at `t : ℝ`. -/
@[simp]
theorem complexHilbertAdjoint_realOperator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ) :
    (S.complexHilbertAdjoint hS).realOperator t =
      (ContinuousLinearMap.adjoint (S.complexLinearOperator hS t.toNNReal)).restrictScalars ℝ := by
  rw [realOperator_def, complexHilbertAdjoint_apply]

/-- Pointwise real-time evaluation of `S.complexHilbertAdjoint hS` at `t : ℝ`. -/
theorem complexHilbertAdjoint_realOperator_apply (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ) (x : H) :
    (S.complexHilbertAdjoint hS).realOperator t x =
      ContinuousLinearMap.adjoint (S.complexLinearOperator hS t.toNNReal) x := by
  rw [complexHilbertAdjoint_realOperator, ContinuousLinearMap.coe_restrictScalars']

/-- `S.complexHilbertAdjoint hS` is complex linear. -/
theorem isComplexLinear_complexHilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) : (S.complexHilbertAdjoint hS).IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z x
  rw [complexHilbertAdjoint_apply_apply, complexHilbertAdjoint_apply_apply, map_smul]

/-- Complex-linear operator bundle of `S.complexHilbertAdjoint hS` at time `t : ℝ≥0`. -/
@[simp]
theorem complexLinearOperator_complexHilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) :
    (S.complexHilbertAdjoint hS).complexLinearOperator (S.isComplexLinear_complexHilbertAdjoint hS)
        t =
      ContinuousLinearMap.adjoint (S.complexLinearOperator hS t) := by
  ext x
  rw [complexLinearOperator_apply]
  exact complexHilbertAdjoint_apply_apply S hS t x

/-- Left complex inner-product characterization of `S.complexHilbertAdjoint hS`. -/
theorem inner_complexHilbertAdjoint_left (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) (x y : H) :
    ⟪S.complexHilbertAdjoint hS t x, y⟫_ℂ = ⟪x, S t y⟫_ℂ := by
  rw [complexHilbertAdjoint_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    complexLinearOperator_apply]

/-- Right complex inner-product characterization of `S.complexHilbertAdjoint hS`. -/
theorem inner_complexHilbertAdjoint_right (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) (x y : H) :
    ⟪x, S.complexHilbertAdjoint hS t y⟫_ℂ = ⟪S t x, y⟫_ℂ := by
  rw [complexHilbertAdjoint_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    complexLinearOperator_apply]

/-- Left complex inner-product characterization at real time `t : ℝ`. -/
theorem inner_complexHilbertAdjoint_realOperator_left (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ) (x y : H) :
    ⟪(S.complexHilbertAdjoint hS).realOperator t x, y⟫_ℂ = ⟪x, S.realOperator t y⟫_ℂ := by
  rw [realOperator_def, realOperator_def, inner_complexHilbertAdjoint_left]

/-- Right complex inner-product characterization at real time `t : ℝ`. -/
theorem inner_complexHilbertAdjoint_realOperator_right (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ) (x y : H) :
    ⟪x, (S.complexHilbertAdjoint hS).realOperator t y⟫_ℂ = ⟪S.realOperator t x, y⟫_ℂ := by
  rw [realOperator_def, realOperator_def, inner_complexHilbertAdjoint_right]

/-- Operator-norm isometry `‖S.complexHilbertAdjoint hS t‖ = ‖S t‖`. -/
theorem norm_complexHilbertAdjoint_apply (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) :
    ‖S.complexHilbertAdjoint hS t‖ = ‖S t‖ := by
  rw [complexHilbertAdjoint_apply, ContinuousLinearMap.norm_restrictScalars,
    LinearIsometryEquiv.norm_map, ← complexLinearOperator_restrictScalars S hS t,
    ContinuousLinearMap.norm_restrictScalars]

/-- Real-time operator-norm isometry
`‖(S.complexHilbertAdjoint hS).realOperator t‖ = ‖S.realOperator t‖`. -/
theorem norm_complexHilbertAdjoint_realOperator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ) :
    ‖(S.complexHilbertAdjoint hS).realOperator t‖ = ‖S.realOperator t‖ := by
  rw [realOperator_def, realOperator_def, norm_complexHilbertAdjoint_apply]

/-- Involution: taking `complexHilbertAdjoint` twice recovers `S`. -/
@[simp]
theorem complexHilbertAdjoint_complexHilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    (S.complexHilbertAdjoint hS).complexHilbertAdjoint
        (S.isComplexLinear_complexHilbertAdjoint hS) = S := by
  ext t x
  rw [complexHilbertAdjoint_apply_apply, complexLinearOperator_complexHilbertAdjoint,
    ContinuousLinearMap.adjoint_adjoint, complexLinearOperator_apply]

/-- Any exponential growth bound `(ω, M)` of `S` transfers unchanged to
`S.complexHilbertAdjoint hS`. -/
theorem HasGrowthBound.complexHilbertAdjoint {S : StronglyContinuousSemigroup H}
    {hS : S.IsComplexLinear} {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    (S.complexHilbertAdjoint hS).HasGrowthBound ω M :=
  hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [norm_complexHilbertAdjoint_realOperator]
    exact hb.bound t ht

/-- `S.complexHilbertAdjoint hS` has the same uniform growth bound as `S`. -/
@[simp]
theorem growthBound_complexHilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    (S.complexHilbertAdjoint hS).growthBound = S.growthBound := by
  refine le_antisymm ?_ ?_
  · rw [S.growthBound_def]
    refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    exact growthBound_le_of_hasGrowthBound (hb.complexHilbertAdjoint (hS := hS))
  · rw [(S.complexHilbertAdjoint hS).growthBound_def]
    refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    have hb2 : ((S.complexHilbertAdjoint hS).complexHilbertAdjoint
        (S.isComplexLinear_complexHilbertAdjoint hS)).HasGrowthBound ω M :=
      hb.complexHilbertAdjoint (hS := S.isComplexLinear_complexHilbertAdjoint hS)
    rw [complexHilbertAdjoint_complexHilbertAdjoint] at hb2
    exact growthBound_le_of_hasGrowthBound hb2

/-- The complex Hilbert adjoint commutes with exponential shifts. -/
@[simp]
theorem complexHilbertAdjoint_expShift (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (a : ℝ) :
    (S.expShift a).complexHilbertAdjoint (hS.expShift a) =
      (S.complexHilbertAdjoint hS).expShift a := by
  ext t x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [complexHilbertAdjoint_apply_apply, expShift_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, complexLinearOperator_apply, expShift_apply_apply,
    ← algebraMap_smul ℂ (Real.exp (-(a * (t : ℝ)))), Complex.coe_algebraMap, inner_smul_right,
    ← Complex.conj_ofReal (Real.exp (-(a * (t : ℝ)))), ← complexLinearOperator_apply S hS t,
    ← ContinuousLinearMap.adjoint_inner_left, ← inner_smul_left,
    ← Complex.coe_algebraMap, algebraMap_smul ℂ (Real.exp (-(a * (t : ℝ)))),
    ← complexHilbertAdjoint_apply_apply S hS t]

private theorem restrictScalars_exp (B : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp (t • B.restrictScalars ℝ) =
      (NormedSpace.exp ((t : ℂ) • B)).restrictScalars ℝ := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  let φ : (H →L[ℂ] H) →+* (H →L[ℝ] H) :=
    { toFun := fun C ↦ C.restrictScalars ℝ
      map_one' := by ext x; rfl
      map_mul' := by intro C D; ext x; rfl
      map_zero' := by ext x; rfl
      map_add' := by intro C D; ext x; rfl }
  have hφ : Continuous φ := by
    change Continuous (fun C : H →L[ℂ] H ↦ C.restrictScalars ℝ)
    exact (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).continuous
  have h := NormedSpace.map_exp φ hφ ((t : ℂ) • B)
  have hsmul : φ ((t : ℂ) • B) = t • φ B := by
    ext x
    rfl
  rw [hsmul] at h
  exact h.symm

/-- The complex Hilbert adjoint of `ofBounded (B.restrictScalars ℝ)` is
`ofBounded (B.adjoint.restrictScalars ℝ)`. -/
@[simp]
theorem complexHilbertAdjoint_ofBounded (B : H →L[ℂ] H) :
    (ofBounded (B.restrictScalars ℝ)).complexHilbertAdjoint
        (isComplexLinear_of_generator_eq_restrictScalars _ (A := (B : H →ₗ[ℂ] H).toPMap ⊤) (by
          rw [ofBounded_generator]
          exact LinearPMap.ext (by ext; simp) (fun _ _ _ ↦ by simp))) =
      ofBounded ((ContinuousLinearMap.adjoint B).restrictScalars ℝ) := by
  ext t x
  have hB_exp : ofBounded (B.restrictScalars ℝ) t =
      (NormedSpace.exp ((t : ℂ) • B)).restrictScalars ℝ := by
    rw [ofBounded_apply, restrictScalars_exp]
  have hstar : ContinuousLinearMap.adjoint (NormedSpace.exp ((t : ℂ) • B)) =
      NormedSpace.exp ((t : ℂ) • ContinuousLinearMap.adjoint B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      NormedSpace.star_exp, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hBadj_exp : ofBounded ((ContinuousLinearMap.adjoint B).restrictScalars ℝ) t =
      (NormedSpace.exp ((t : ℂ) • ContinuousLinearMap.adjoint B)).restrictScalars ℝ := by
    rw [ofBounded_apply, restrictScalars_exp]
  rw [complexHilbertAdjoint_apply_apply, hBadj_exp, ContinuousLinearMap.coe_restrictScalars',
    ← hstar]
  refine congrArg (fun T : H →L[ℂ] H ↦ ContinuousLinearMap.adjoint T x) ?_
  ext y
  rw [complexLinearOperator_apply, hB_exp, ContinuousLinearMap.coe_restrictScalars']

/-- The complex generators of `S` and `S.complexHilbertAdjoint hS` are formal adjoints. -/
theorem isFormalAdjoint_complexGenerator_complexHilbertAdjoint
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) :
    (S.complexGenerator hS).IsFormalAdjoint
      ((S.complexHilbertAdjoint hS).complexGenerator
        (S.isComplexLinear_complexHilbertAdjoint hS)) := by
  intro x y
  let A := S.complexGenerator hS
  let Sadj := S.complexHilbertAdjoint hS
  let Aadj := Sadj.complexGenerator (S.isComplexLinear_complexHilbertAdjoint hS)
  have hxS : (x : H) ∈ S.domain := by
    simpa only [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS] using x.property
  have hyS : (y : H) ∈ Sadj.domain := by
    simpa only [← Sadj.mem_complexDomain_iff (S.isComplexLinear_complexHilbertAdjoint hS),
      ← Sadj.complexGenerator_domain (S.isComplexLinear_complexHilbertAdjoint hS)] using y.property
  have hAx : A x = S.generator ⟨(x : H), S.generator_domain.symm ▸ hxS⟩ :=
    S.complexGenerator_apply hS x
  have hAy : Aadj y = Sadj.generator ⟨(y : H), Sadj.generator_domain.symm ▸ hyS⟩ :=
    Sadj.complexGenerator_apply (S.isComplexLinear_complexHilbertAdjoint hS) y
  have hlim_x : Tendsto (fun t : ℝ ↦
      ⟪(1 / t) • (S.realOperator t (x : H) - (x : H)), (y : H)⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪A x, (y : H)⟫_ℂ) := by
    rw [hAx]
    exact ((continuous_id.inner continuous_const).tendsto _).comp
      (S.generator_tendsto ⟨(x : H), hxS⟩)
  have hlim_y : Tendsto (fun t : ℝ ↦
      ⟪(x : H), (1 / t) • (Sadj.realOperator t (y : H) - (y : H))⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪(x : H), Aadj y⟫_ℂ) := by
    rw [hAy]
    exact ((continuous_const.inner continuous_id).tendsto _).comp
      (Sadj.generator_tendsto ⟨(y : H), hyS⟩)
  have heq_on : ∀ t : ℝ,
      ⟪(1 / t) • (S.realOperator t (x : H) - (x : H)), (y : H)⟫_ℂ =
        ⟪(x : H), (1 / t) • (Sadj.realOperator t (y : H) - (y : H))⟫_ℂ := fun t ↦ by
    conv_lhs =>
      rw [← algebraMap_smul ℂ (1 / t), Complex.coe_algebraMap, inner_smul_left,
        Complex.conj_ofReal, inner_sub_left]
    conv_rhs =>
      rw [← algebraMap_smul ℂ (1 / t), Complex.coe_algebraMap, inner_smul_right,
        inner_sub_right]
    congr 1
    rw [S.inner_complexHilbertAdjoint_realOperator_right hS t (x : H) (y : H)]
  exact tendsto_nhds_unique (hlim_x.congr heq_on) hlim_y

private lemma dense_complexGenerator_domain (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) : Dense ((S.complexGenerator hS).domain : Set H) := by
  rw [S.complexGenerator_domain hS]
  exact S.dense_complexDomain hS

/-- **Generator of the complex Hilbert-space adjoint semigroup**: the complex generator of
`S.complexHilbertAdjoint hS` equals `(S.complexGenerator hS)†`. -/
@[simp]
theorem complexGenerator_complexHilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    (S.complexHilbertAdjoint hS).complexGenerator (S.isComplexLinear_complexHilbertAdjoint hS) =
      (S.complexGenerator hS)† := by
  let A := S.complexGenerator hS
  let Sadj := S.complexHilbertAdjoint hS
  let hSadj := S.isComplexLinear_complexHilbertAdjoint hS
  let Aadj := Sadj.complexGenerator hSadj
  have hle : Aadj ≤ A† :=
    (S.isFormalAdjoint_complexGenerator_complexHilbertAdjoint hS).le_adjoint
      (dense_complexGenerator_domain S hS)
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hmem_A : ((ω + 1 : ℝ) : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  have hmem_Aadj : ((ω + 1 : ℝ) : ℂ) ∈ Aadj.continuousResolventSet :=
    Sadj.mem_continuousResolventSet_complexGenerator hSadj
      (hb.complexHilbertAdjoint (hS := hS)) (by simp)
  have hmem_Adagger : ((ω + 1 : ℝ) : ℂ) ∈ (A†).continuousResolventSet := by
    simpa using LinearPMap.mem_resolventSet_adjoint_of_mem_resolventSet
      (dense_complexGenerator_domain S hS) hmem_A
  exact LinearPMap.eq_of_le_of_mem_continuousResolventSet hle hmem_Aadj hmem_Adagger

/-- Double adjoint of the complex generator of a complex-linear $C_0$-semigroup recovers the
generator: `((S.complexGenerator hS)†)† = S.complexGenerator hS`. -/
@[simp]
theorem adjoint_adjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    ((S.complexGenerator hS)†)† = S.complexGenerator hS := by
  rw [← S.complexGenerator_complexHilbertAdjoint hS,
    ← (S.complexHilbertAdjoint hS).complexGenerator_complexHilbertAdjoint
      (S.isComplexLinear_complexHilbertAdjoint hS)]
  congr 1
  exact S.complexHilbertAdjoint_complexHilbertAdjoint hS

/-- Density of the domain of `(S.complexGenerator hS)†`. -/
theorem dense_adjoint_complexGenerator_domain (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    Dense (((S.complexGenerator hS)†).domain : Set H) := by
  rw [← S.complexGenerator_complexHilbertAdjoint hS]
  exact dense_complexGenerator_domain (S.complexHilbertAdjoint hS)
    (S.isComplexLinear_complexHilbertAdjoint hS)

/-- **Adjoint resolvent set characterization**:
`z ∈ A†.continuousResolventSet ↔ star z ∈ A.continuousResolventSet`. -/
@[simp]
theorem mem_resolventSet_adjoint_complexGenerator_iff (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (z : ℂ) :
    z ∈ ((S.complexGenerator hS)†).continuousResolventSet ↔
      star z ∈ (S.complexGenerator hS).continuousResolventSet := by
  constructor
  · intro hz
    have h1 := LinearPMap.mem_resolventSet_adjoint_of_mem_resolventSet
      (S.dense_adjoint_complexGenerator_domain hS) hz
    simpa [S.adjoint_adjoint_complexGenerator hS] using h1
  · intro hz
    have h1 := LinearPMap.mem_resolventSet_adjoint_of_mem_resolventSet
      (dense_complexGenerator_domain S hS) hz
    simpa using h1

/-- **Adjoint resolvent identity**: for `star z ∈ ρ(A)`,
`R(z, A†) = R(star z, A)†`. -/
theorem resolvent_adjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {z : ℂ}
    (hz : star z ∈ (S.complexGenerator hS).continuousResolventSet) :
    ((S.complexGenerator hS)†).resolvent z =
      ContinuousLinearMap.adjoint ((S.complexGenerator hS).resolvent (star z)) := by
  have h := LinearPMap.resolvent_adjoint_of_mem_resolventSet
    (dense_complexGenerator_domain S hS) hz
  simpa using h

/-- **Adjoint resolvent norm identity**: for `star z ∈ ρ(A)`,
`‖R(z, A†)‖ = ‖R(star z, A)‖`. -/
theorem norm_resolvent_adjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {z : ℂ}
    (hz : star z ∈ (S.complexGenerator hS).continuousResolventSet) :
    ‖((S.complexGenerator hS)†).resolvent z‖ = ‖(S.complexGenerator hS).resolvent (star z)‖ := by
  rw [S.resolvent_adjoint_complexGenerator hS hz, LinearIsometryEquiv.norm_map]

end StronglyContinuousSemigroup

section Witness

/-- Non-self-adjoint witness on `ℂ`: for the unitary semigroup `S(t) = exp (i t) • I` with
generator `A = i I`, `-i ∈ ρ(A) \ ρ(A†)` and `‖R(1 + i, A)‖ = 1 ≠ 1 / √5 = ‖R(1 + i, A†)‖`,
while `‖R(1 + i, A†)‖ = ‖R(1 - i, A)‖ = 1 / √5`. -/
theorem complexHilbertAdjoint_unitary_witness :
    let B : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
    let S : StronglyContinuousSemigroup ℂ :=
      StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
    let hS : S.IsComplexLinear :=
      StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
        (A := (B : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) (by
          rw [StronglyContinuousSemigroup.ofBounded_generator]
          exact LinearPMap.ext (by ext; simp) (fun _ _ _ ↦ by simp))
    let A := S.complexGenerator hS
    (-Complex.I) ∈ A.continuousResolventSet ∧ (-Complex.I) ∉ (A†).continuousResolventSet ∧
      ‖A.resolvent (1 + Complex.I)‖ = 1 ∧
      ‖(A†).resolvent (1 + Complex.I)‖ = 1 / Real.sqrt 5 ∧
      ‖(A†).resolvent (1 + Complex.I)‖ = ‖A.resolvent (star (1 + Complex.I))‖ := by
  intro B S hS A
  have hA_eq : A = (B : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ :=
    StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars S hS (by
      rw [StronglyContinuousSemigroup.ofBounded_generator]
      exact LinearPMap.ext (by ext; simp) (fun _ _ _ ↦ by simp))
  have hinv_at : ∀ z : ℂ, z ≠ Complex.I →
      A.IsResolventAt z ((z - Complex.I)⁻¹ • ContinuousLinearMap.id ℂ ℂ) := fun z hne ↦ by
    rw [hA_eq]
    refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · change z • ((z - Complex.I)⁻¹ * y) - Complex.I * ((z - Complex.I)⁻¹ * y) = y
      have h1 : z * ((z - Complex.I)⁻¹ * y) - Complex.I * ((z - Complex.I)⁻¹ * y) =
          ((z - Complex.I) * (z - Complex.I)⁻¹) * y := by ring
      rw [smul_eq_mul, h1, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
    · change (z - Complex.I)⁻¹ * (z * (x : ℂ) - Complex.I * (x : ℂ)) = (x : ℂ)
      have h1 : (z - Complex.I)⁻¹ * (z * (x : ℂ) - Complex.I * (x : ℂ)) =
          ((z - Complex.I)⁻¹ * (z - Complex.I)) * (x : ℂ) := by ring
      rw [h1, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  have hmem_iff : ∀ z : ℂ, z ∈ A.continuousResolventSet ↔ z ≠ Complex.I := fun z ↦ by
    constructor
    · intro hz heq
      subst heq
      rw [hA_eq] at hz
      have h0 := LinearPMap.eq_zero_of_apply_eq_smul hz ⟨1, Submodule.mem_top⟩ (by
        change (B : ℂ →ₗ[ℂ] ℂ) 1 = Complex.I • (1 : ℂ)
        simp [B])
      exact one_ne_zero (congrArg Subtype.val h0)
    · intro hne
      exact (hinv_at z hne).mem_continuousResolventSet
  have hR_norm : ∀ z : ℂ, z ≠ Complex.I → ‖A.resolvent z‖ = ‖z - Complex.I‖⁻¹ := fun z hne ↦ by
    rw [LinearPMap.resolvent_eq_of_isResolventAt (hinv_at z hne), norm_smul,
      ContinuousLinearMap.norm_id, mul_one, norm_inv]
  have h1 : (-Complex.I) ∈ A.continuousResolventSet := (hmem_iff _).mpr (by
    intro h
    have heq := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.I_im] at heq
    norm_num at heq)
  have h2 : (-Complex.I) ∉ (A†).continuousResolventSet := by
    rw [S.mem_resolventSet_adjoint_complexGenerator_iff hS, hmem_iff]
    simp
  have h3 : ‖A.resolvent (1 + Complex.I)‖ = 1 := by
    have hne : (1 + Complex.I) ≠ Complex.I := fun h ↦ by
      have heq := congrArg Complex.re h
      simp at heq
    rw [hR_norm _ hne]
    simp
  have hstar_mem : star (1 + Complex.I) ∈ A.continuousResolventSet := by
    rw [hmem_iff]
    intro h
    have heq := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im, Complex.add_im, Complex.one_im,
      Complex.I_im, zero_add] at heq
    norm_num at heq
  have h4 : ‖(A†).resolvent (1 + Complex.I)‖ = 1 / Real.sqrt 5 := by
    rw [S.norm_resolvent_adjoint_complexGenerator hS hstar_mem]
    have hne : star (1 + Complex.I) ≠ Complex.I := fun h ↦ by
      have heq := congrArg Complex.re h
      simp at heq
    rw [hR_norm _ hne]
    have hsub : star (1 + Complex.I) - Complex.I = (1 : ℂ) + (-2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; norm_num
    rw [hsub, one_div, inv_inj]
    have hnorm : ‖(1 : ℂ) + (-2 : ℂ) * Complex.I‖ ^ 2 = 5 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm]
  exact ⟨h1, h2, h3, h4, S.norm_resolvent_adjoint_complexGenerator hS hstar_mem⟩

end Witness

end ComplexHilbertAdjoint

end TauCeti.Semigroups

end
