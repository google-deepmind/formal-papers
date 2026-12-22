module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Complex Extrapolation Spaces and Extended Semigroups

Constructs the canonical first complex extrapolation Banach space $X_{-1}^{\mathbb{C}}$ associated
to any complex-linear strongly continuous semigroup `S` (`hS : S.IsComplexLinear`) on a complex
Banach space `X`, avoiding scalar-restriction typeclass diamonds by completing a dedicated complex
pre-extrapolation wrapper `ComplexExtrapolationPre S hS`.

On `ComplexExtrapolationSpace S hS`, this module builds:
1. Complex resolvent injectivity, operator-semigroup commutation across $\rho(A_{\mathbb{C}})$, and
   pairwise equivalence of all resolvent norms $x \mapsto \|R(\mu, A_{\mathbb{C}}) x\|$
   ($\mu \in \rho(A_{\mathbb{C}})$).
2. The dense continuous $\mathbb{C}$-linear injection `embedCLM` (and real restriction `embed`),
   the surjective $\mathbb{C}$-linear isometry `canonicalResolventLiComplex`, the surjectivity
   characterization `Surjective (embedCLM S hS) ↔ dom(A_ℂ) = ⊤`, and the extended complex resolvent
   isomorphisms `complexResolventEquiv` across the entire complex resolvent set
   $\rho(A_{\mathbb{C}})$.
3. The complex-linear extended semigroup `extSemigroup S hS`, proving that its complex generator has
   exact domain `range (embedCLM S hS)`, extends $A_{\mathbb{C}}$ on $\mathrm{dom}(A_{\mathbb{C}})$,
   preserves growth bounds and $\omega_0(S_{-1}) = \omega_0(S)$, and has resolvent
   `embedCLM ∘L complexResolventEquiv` at every $\mu \in \rho(A_{\mathbb{C}})$.

## Main declarations

- **Complex resolvent & extrapolation space**:
  `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_complexGenerator_injective`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexExtrapNorm_le_mul`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexExtrapNorm_equiv`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.apply_resolvent_complexGenerator_comm`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup`
  `.extrapolationShift_mem_resolventSet_complexGenerator`,
  `OperatorSemigroup.ComplexExtrapolationPre`, `OperatorSemigroup.ComplexExtrapolationSpace`,
  `OperatorSemigroup.ComplexExtrapolationSpace.embedCLM`,
  `OperatorSemigroup.ComplexExtrapolationSpace.embed`,
  `OperatorSemigroup.ComplexExtrapolationSpace.canonicalResolventLiComplex`,
  `OperatorSemigroup.ComplexExtrapolationSpace.surjective_embedCLM_iff_domain_eq_top`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexResolventEquiv`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexResolventEquiv_apply`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexResolventEquiv_symm_apply`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexResolventEquiv_resolvent_identity`.
- **Extended complex semigroup & generator**:
  `OperatorSemigroup.ComplexExtrapolationSpace.extSemigroup`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extSemigroup_isComplexLinear`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extSemigroup_apply_embedCLM`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extSemigroup_realOperator_apply_embedCLM`,
  `OperatorSemigroup.ComplexExtrapolationSpace.extSemigroup_growthBound`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexResolventEquiv_extSemigroup_comm`,
  `OperatorSemigroup.ComplexExtrapolationSpace.complexGenerator_extSemigroup_domain`,
  `OperatorSemigroup.ComplexExtrapolationSpace`
  `.complexGenerator_extSemigroup_apply_embedCLM_of_mem_domain`,
  `OperatorSemigroup.ComplexExtrapolationSpace.embedCLM_comp_complexResolventEquiv`,
  `OperatorSemigroup.ComplexExtrapolationSpace`
  `.complexGenerator_extSemigroup_apply_embedCLM_complexResolventEquiv`,
  `OperatorSemigroup.ComplexExtrapolationSpace.smul_sub_complexGenerator_extSemigroup_embedCLM`.

## References

* B. Shklyar, *On Zero Controllability of Evolution Equations*, arXiv:0906.3303 (2009) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

/-! ### 1. Complex resolvent preliminaries and extrapolation norm equivalence -/

section ComplexResolventPrelim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Injectivity of the complex resolvent `R(μ, A_ℂ)` at any `μ ∈ ρ(A_ℂ)`. -/
theorem resolvent_complexGenerator_injective (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    Function.Injective (LinearPMap.resolvent (S.complexGenerator hS) μ) := by
  intro x y hxy
  have h1 := LinearPMap.smul_sub_apply_resolvent hμ x
  have h2 := LinearPMap.smul_sub_apply_resolvent hμ y
  have hdom : (⟨LinearPMap.resolvent (S.complexGenerator hS) μ x,
      LinearPMap.resolvent_mem_domain hμ x⟩ : (S.complexGenerator hS).domain) =
      ⟨LinearPMap.resolvent (S.complexGenerator hS) μ y,
        LinearPMap.resolvent_mem_domain hμ y⟩ := Subtype.ext hxy
  rw [← h1, ← h2, hdom, hxy]

/-- One-sided comparison between complex extrapolation norms at any two resolvent points
`μ, ν ∈ ρ(A_ℂ)`. -/
theorem complexExtrapNorm_le_mul (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {μ ν : ℂ} (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hν : ν ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) (x : X) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) μ x‖ ≤
      (1 + ‖ν - μ‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) μ‖) *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖ := by
  have heq : LinearPMap.resolvent (S.complexGenerator hS) μ x =
      LinearPMap.resolvent (S.complexGenerator hS) ν x +
        (ν - μ) • LinearPMap.resolvent (S.complexGenerator hS) μ
          (LinearPMap.resolvent (S.complexGenerator hS) ν x) := by
    rw [← LinearPMap.resolvent_sub_resolvent_apply hμ hν x]; abel
  rw [heq]
  calc ‖LinearPMap.resolvent (S.complexGenerator hS) ν x +
          (ν - μ) • LinearPMap.resolvent (S.complexGenerator hS) μ
            (LinearPMap.resolvent (S.complexGenerator hS) ν x)‖
      ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖ +
          ‖ν - μ‖ * (‖LinearPMap.resolvent (S.complexGenerator hS) μ‖ *
            ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        gcongr
        exact (LinearPMap.resolvent (S.complexGenerator hS) μ).le_opNorm _
    _ = (1 + ‖ν - μ‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) μ‖) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖ := by ring

/-- **Norm equivalence across the complex resolvent set.** For any two complex resolvent points
`μ, ν ∈ ρ(A_ℂ)`, the norms `x ↦ ‖R(μ, A_ℂ) x‖` and `x ↦ ‖R(ν, A_ℂ) x‖` are equivalent on `X`. -/
theorem complexExtrapNorm_equiv (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {μ ν : ℂ} (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hν : ν ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X,
      c * ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖ ≤
        ‖LinearPMap.resolvent (S.complexGenerator hS) μ x‖ ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) μ x‖ ≤
        C * ‖LinearPMap.resolvent (S.complexGenerator hS) ν x‖ := by
  let K₁ : ℝ := 1 + ‖μ - ν‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) ν‖
  let K₂ : ℝ := 1 + ‖ν - μ‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) μ‖
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨K₁⁻¹, K₂, inv_pos.mpr hK₁, by positivity,
    fun x ↦ ⟨?_, S.complexExtrapNorm_le_mul hS hμ hν x⟩⟩
  rw [inv_mul_le_iff₀ hK₁]
  exact S.complexExtrapNorm_le_mul hS hν hμ x

/-- Every semigroup operator `S t` commutes with the complex resolvent `R(μ, A_ℂ)` at any
`μ ∈ ρ(A_ℂ)`. -/
theorem apply_resolvent_complexGenerator_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) (t : ℝ≥0) (x : X) :
    S t (LinearPMap.resolvent (S.complexGenerator hS) μ x) =
      LinearPMap.resolvent (S.complexGenerator hS) μ (S t x) := by
  have hcomm_op : ∀ (s : ℝ≥0) (y : X), S s (S.complexLinearOperator hS t y) =
      S.complexLinearOperator hS t (S s y) := fun s y ↦ by
    simp only [S.complexLinearOperator_apply, ← S.map_add_apply, add_comm s t]
  have hint : (S.complexGenerator hS).Intertwines (S.complexGenerator hS)
      (S.complexLinearOperator hS t) :=
    ⟨fun u ↦ (S.complexGenerator_commute hS (S.complexLinearOperator hS t) hcomm_op u).choose,
      fun u ↦ ((S.complexGenerator_commute hS (S.complexLinearOperator hS t) hcomm_op
        u).choose_spec).symm⟩
  have heq := hint.comp_eq_of_isResolventAt
    (LinearPMap.isResolventAt_resolvent hμ) (LinearPMap.isResolventAt_resolvent hμ)
  simpa only [ContinuousLinearMap.comp_apply, S.complexLinearOperator_apply] using
    DFunLike.congr_fun heq x

section Complete

variable [CompleteSpace X]

/-- The canonical real shift `S.extrapolationShift` cast to `ℂ` belongs to the complex resolvent
set `ρ(A_ℂ)`. -/
theorem extrapolationShift_mem_resolventSet_complexGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    ((S.extrapolationShift : ℝ) : ℂ) ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
  S.mem_continuousResolventSet_complexGenerator hS S.canonicalGrowthBound
    (by simpa using S.canonicalGrowthOmega_lt_extrapolationShift)

/-- Restricting scalars of `R(λ₀, A_ℂ)` to `ℝ` recovers the real resolvent `R(λ₀, A)`. -/
theorem resolvent_complexGenerator_extrapolationShift_restrictScalars
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ)).restrictScalars ℝ =
      S.generator.resolvent S.extrapolationShift := by
  have hreal : S.extrapolationShift ∈
      LinearPMap.continuousResolventSet ((S.complexGenerator hS).restrictScalars ℝ) := by
    rw [S.complexGenerator_restrictScalars hS]
    exact S.extrapolationShift_mem_resolventSet
  have h := LinearPMap.restrictScalars_resolvent (A := S.complexGenerator hS)
    (mu := S.extrapolationShift) hreal
  simpa only [Complex.coe_algebraMap, S.complexGenerator_restrictScalars hS] using h

/-- At `λ₀ = S.extrapolationShift`, the complex resolvent agrees pointwise with the real
resolvent. -/
theorem resolvent_complexGenerator_extrapolationShift_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (x : X) :
    LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x =
      S.generator.resolvent S.extrapolationShift x :=
  DFunLike.congr_fun (S.resolvent_complexGenerator_extrapolationShift_restrictScalars hS) x

end Complete
end TauCeti.Semigroups.StronglyContinuousSemigroup
end ComplexResolventPrelim

/-! ### 2. Complex pre-extrapolation and completion `ComplexExtrapolationSpace` -/

namespace OperatorSemigroup

open TauCeti.Semigroups

section ComplexExtrapolationDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Dedicated complex pre-extrapolation wrapper carrying `X` with the complex vector-space
structure and weaker norm `‖x‖_{-1} = ‖R(λ₀, A_ℂ) x‖`. -/
@[ext]
structure ComplexExtrapolationPre (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) where
  /-- Underlying vector in the base space `X`. -/
  toBase : X

namespace ComplexExtrapolationPre

variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}

/-- `ComplexExtrapolationPre S hS` is a normed additive commutative group under
`‖x‖_{-1} = ‖R(λ₀, A_ℂ) x.toBase‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ComplexExtrapolationPre S hS) where
  zero := ⟨0⟩
  add x y := ⟨x.toBase + y.toBase⟩
  neg x := ⟨-x.toBase⟩
  sub x y := ⟨x.toBase - y.toBase⟩
  nsmul n x := ⟨n • x.toBase⟩
  zsmul z x := ⟨z • x.toBase⟩
  add_assoc _ _ _ := ComplexExtrapolationPre.ext (add_assoc _ _ _)
  zero_add _ := ComplexExtrapolationPre.ext (zero_add _)
  add_zero _ := ComplexExtrapolationPre.ext (add_zero _)
  nsmul_zero _ := ComplexExtrapolationPre.ext (zero_nsmul _)
  nsmul_succ _ _ := ComplexExtrapolationPre.ext (succ_nsmul _ _)
  zsmul_zero' _ := ComplexExtrapolationPre.ext (zero_zsmul _)
  zsmul_succ' n x := ComplexExtrapolationPre.ext (by
    change (Int.ofNat n.succ) • x.toBase = (Int.ofNat n) • x.toBase + x.toBase
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ComplexExtrapolationPre.ext (by
    change (Int.negSucc n) • x.toBase = -((Int.ofNat n.succ) • x.toBase)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := ComplexExtrapolationPre.ext (neg_add_cancel _)
  add_comm _ _ := ComplexExtrapolationPre.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ComplexExtrapolationPre.ext (sub_eq_add_neg _ _)
  norm x :=
    ‖LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x.toBase‖
  dist x y :=
    ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ) (x.toBase - y.toBase)‖
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub, map_neg, norm_neg]
  dist_triangle x y z := by
    have h : x.toBase - z.toBase = (x.toBase - y.toBase) + (y.toBase - z.toBase) := by abel
    rw [h, map_add]; exact norm_add_le _ _
  dist_eq x y := by
    change ‖LinearPMap.resolvent (S.complexGenerator hS) _ (x.toBase - y.toBase)‖ =
      ‖LinearPMap.resolvent (S.complexGenerator hS) _ (-x.toBase + y.toBase)‖
    rw [show -x.toBase + y.toBase = -(x.toBase - y.toBase) by abel, map_neg, norm_neg]
  eq_of_dist_eq_zero {x y} h := by
    rw [norm_eq_zero] at h
    exact ComplexExtrapolationPre.ext <| sub_eq_zero.mp <|
      S.resolvent_complexGenerator_injective hS
        (S.extrapolationShift_mem_resolventSet_complexGenerator hS)
        (h.trans (map_zero _).symm)

/-- `ComplexExtrapolationPre S hS` is a complex normed space under `c • x = ⟨c • x.toBase⟩`. -/
instance instNormedSpace : NormedSpace ℂ (ComplexExtrapolationPre S hS) where
  smul c x := ⟨c • x.toBase⟩
  one_smul _ := ComplexExtrapolationPre.ext (one_smul ℂ _)
  mul_smul a b _ := ComplexExtrapolationPre.ext (mul_smul a b _)
  smul_zero a := ComplexExtrapolationPre.ext (smul_zero a)
  smul_add a _ _ := ComplexExtrapolationPre.ext (smul_add a _ _)
  add_smul a b _ := ComplexExtrapolationPre.ext (add_smul a b _)
  zero_smul _ := ComplexExtrapolationPre.ext (zero_smul ℂ _)
  norm_smul_le c x := by
    change ‖LinearPMap.resolvent (S.complexGenerator hS) _ (c • x.toBase)‖ ≤
      ‖c‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) _ x.toBase‖
    rw [map_smul, norm_smul]

@[simp] theorem toBase_zero : (0 : ComplexExtrapolationPre S hS).toBase = 0 := by
  change (⟨0⟩ : ComplexExtrapolationPre S hS).toBase = 0; rfl

@[simp] theorem toBase_add (x y : ComplexExtrapolationPre S hS) :
    (x + y).toBase = x.toBase + y.toBase := by
  change (⟨x.toBase + y.toBase⟩ : ComplexExtrapolationPre S hS).toBase = _; rfl

@[simp] theorem toBase_neg (x : ComplexExtrapolationPre S hS) : (-x).toBase = -x.toBase := by
  change (⟨-x.toBase⟩ : ComplexExtrapolationPre S hS).toBase = _; rfl

@[simp] theorem toBase_sub (x y : ComplexExtrapolationPre S hS) :
    (x - y).toBase = x.toBase - y.toBase := by
  change (⟨x.toBase - y.toBase⟩ : ComplexExtrapolationPre S hS).toBase = _; rfl

@[simp] theorem toBase_smul (c : ℂ) (x : ComplexExtrapolationPre S hS) :
    (c • x).toBase = c • x.toBase := by
  change (⟨c • x.toBase⟩ : ComplexExtrapolationPre S hS).toBase = _; rfl

/-- Unfolding formula for the pre-extrapolation norm `‖x‖ = ‖R(λ₀, A_ℂ) x.toBase‖`. -/
theorem norm_def (x : ComplexExtrapolationPre S hS) :
    ‖x‖ = ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ) x.toBase‖ := rfl

/-- Continuous `ℂ`-linear map `X →L[ℂ] ComplexExtrapolationPre S hS` acting as the identity on
underlying vectors. -/
def ofBaseCLM (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    X →L[ℂ] ComplexExtrapolationPre S hS :=
  LinearMap.mkContinuous
    { toFun := ComplexExtrapolationPre.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ)‖
    fun x ↦ (LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ)).le_opNorm x

@[simp]
theorem ofBaseCLM_toBase (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (x : X) :
    (ofBaseCLM S hS x).toBase = x := by rw [ofBaseCLM]; rfl

end ComplexExtrapolationPre

/-- The **complex first extrapolation Banach space** $X_{-1}^{\mathbb{C}}$ of a complex-linear
strongly continuous semigroup `S`, defined as the uniform completion of
`ComplexExtrapolationPre S hS`. -/
@[expose]
def ComplexExtrapolationSpace (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) : Type _ :=
  UniformSpace.Completion (ComplexExtrapolationPre S hS)

namespace ComplexExtrapolationSpace

variable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)

/-- `ComplexExtrapolationSpace S hS` is a normed additive commutative group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ComplexExtrapolationSpace S hS) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (ComplexExtrapolationPre S hS)))

/-- `ComplexExtrapolationSpace S hS` is a complex normed space (inducing `NormedSpace ℝ` and
`IsScalarTower ℝ ℂ` via `NormedSpace.complexToReal` without diamonds). -/
instance instNormedSpace : NormedSpace ℂ (ComplexExtrapolationSpace S hS) :=
  inferInstanceAs (NormedSpace ℂ (UniformSpace.Completion (ComplexExtrapolationPre S hS)))

/-- `ComplexExtrapolationSpace S hS` is a complete Banach space. -/
instance instCompleteSpace : CompleteSpace (ComplexExtrapolationSpace S hS) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (ComplexExtrapolationPre S hS)))

/-- Canonical dense continuous `ℂ`-linear injection `X →L[ℂ] ComplexExtrapolationSpace S hS`. -/
def embedCLM : X →L[ℂ] ComplexExtrapolationSpace S hS :=
  (UniformSpace.Completion.toComplL :
    ComplexExtrapolationPre S hS →L[ℂ] UniformSpace.Completion (ComplexExtrapolationPre S hS)).comp
    (ComplexExtrapolationPre.ofBaseCLM S hS)

/-- Canonical dense continuous `ℝ`-linear injection `X →L[ℝ] ComplexExtrapolationSpace S hS`,
defined as the real scalar restriction of `embedCLM S hS`. -/
def embed : X →L[ℝ] ComplexExtrapolationSpace S hS :=
  (embedCLM S hS).restrictScalars ℝ

/-- Definitional unfolding of `embed S hS` as `(embedCLM S hS).restrictScalars ℝ`. -/
theorem embed_def : embed S hS = (embedCLM S hS).restrictScalars ℝ := by rw [embed]

@[simp, grind =]
theorem embed_apply (x : X) : embed S hS x = embedCLM S hS x := by rw [embed]; rfl

@[simp]
theorem embedCLM_restrictScalars : (embedCLM S hS).restrictScalars ℝ = embed S hS := by
  rw [embed]

/-- Coercion bridge identifying `embedCLM S hS x` with the completion embedding of
`ComplexExtrapolationPre.ofBaseCLM S hS x`. -/
theorem embedCLM_eq_coe (x : X) :
    embedCLM S hS x =
      ((ComplexExtrapolationPre.ofBaseCLM S hS x : ComplexExtrapolationPre S hS) :
        UniformSpace.Completion (ComplexExtrapolationPre S hS)) := by
  change (UniformSpace.Completion.toComplL :
    ComplexExtrapolationPre S hS →L[ℂ] UniformSpace.Completion (ComplexExtrapolationPre S hS))
    (ComplexExtrapolationPre.ofBaseCLM S hS x) = _
  rfl

/-- The complex extrapolation norm of `embedCLM S hS x` equals `‖R(λ₀, A_ℂ) x‖`. -/
@[simp]
theorem norm_embedCLM (x : X) :
    ‖embedCLM S hS x‖ =
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x‖ := by
  change ‖((ComplexExtrapolationPre.ofBaseCLM S hS x : ComplexExtrapolationPre S hS) :
    UniformSpace.Completion (ComplexExtrapolationPre S hS))‖ = _
  rw [UniformSpace.Completion.norm_coe, ComplexExtrapolationPre.norm_def,
    ComplexExtrapolationPre.ofBaseCLM_toBase]

/-- `embedCLM S hS` is injective. -/
theorem embedCLM_injective : Function.Injective (embedCLM S hS) := by
  intro x y hxy
  have h0 : embedCLM S hS (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ) (x - y)‖ = 0 := by
    rw [← norm_embedCLM S hS (x - y), h0, norm_zero]
  exact sub_eq_zero.mp <| S.resolvent_complexGenerator_injective hS
    (S.extrapolationShift_mem_resolventSet_complexGenerator hS)
    ((norm_eq_zero.mp hnorm).trans (map_zero _).symm)

/-- `embed S hS` is injective. -/
theorem embed_injective : Function.Injective (embed S hS) := by
  rw [embed_def]; exact embedCLM_injective S hS

/-- `embedCLM S hS` has dense range in `ComplexExtrapolationSpace S hS`. -/
theorem denseRange_embedCLM : DenseRange (embedCLM S hS) := by
  have hrange : Set.range (embedCLM S hS) =
      Set.range ((↑) : ComplexExtrapolationPre S hS →
        UniformSpace.Completion (ComplexExtrapolationPre S hS)) := by
    ext z; simp only [Set.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨ComplexExtrapolationPre.ofBaseCLM S hS x,
      (embedCLM_eq_coe S hS x).symm.trans hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    refine ⟨y.toBase, ?_⟩
    rw [embedCLM_eq_coe]
    have hy_eq : ComplexExtrapolationPre.ofBaseCLM S hS y.toBase = y :=
      ComplexExtrapolationPre.ext (ComplexExtrapolationPre.ofBaseCLM_toBase S hS y.toBase)
    rw [hy_eq]; exact hy
  change Dense (Set.range (embedCLM S hS))
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

/-- `embed S hS` has dense range in `ComplexExtrapolationSpace S hS`. -/
theorem denseRange_embed : DenseRange (embed S hS) := by
  rw [embed_def]; exact denseRange_embedCLM S hS

/-- Surjective `ℂ`-linear isometry equivalence
`R_{-1}(λ₀) : ComplexExtrapolationSpace S hS ≃ₗᵢ[ℂ] X` extending `R(λ₀, A_ℂ)`. -/
def canonicalResolventLiComplex : ComplexExtrapolationSpace S hS ≃ₗᵢ[ℂ] X :=
  let R0 := LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ)
  let R : ComplexExtrapolationSpace S hS →ₗᵢ[ℂ] X :=
    R0.toLinearMap.extendOfIsometry (e := (embedCLM S hS).toLinearMap)
      (denseRange_embedCLM S hS) (fun x ↦ (norm_embedCLM S hS x).symm)
  LinearIsometryEquiv.ofSurjective R <| by
    have hclosed : IsClosed (Set.range R) := R.isometry.isClosedEmbedding.isClosed_range
    have hdense : Dense (Set.range R) := by
      refine (S.dense_complexDomain hS).mono fun y hy ↦ ?_
      let y' : (S.complexGenerator hS).domain := ⟨y, (S.complexGenerator_domain hS).symm ▸ hy⟩
      refine ⟨embedCLM S hS (((S.extrapolationShift : ℝ) : ℂ) • y - S.complexGenerator hS y'), ?_⟩
      change R ((embedCLM S hS).toLinearMap
        (((S.extrapolationShift : ℝ) : ℂ) • y - S.complexGenerator hS y')) = y
      rw [LinearMap.extendOfIsometry_eq]
      exact LinearPMap.resolvent_smul_sub_apply
        (S.extrapolationShift_mem_resolventSet_complexGenerator hS) y'
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

@[simp, grind =]
theorem canonicalResolventLiComplex_apply_embedCLM (x : X) :
    canonicalResolventLiComplex S hS (embedCLM S hS x) =
      LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x := by
  rw [canonicalResolventLiComplex]
  change (LinearPMap.resolvent (S.complexGenerator hS)
      ((S.extrapolationShift : ℝ) : ℂ)).toLinearMap.extendOfIsometry
      (e := (embedCLM S hS).toLinearMap) (denseRange_embedCLM S hS)
      (fun y ↦ (norm_embedCLM S hS y).symm) ((embedCLM S hS).toLinearMap x) = _
  rw [LinearMap.extendOfIsometry_eq]; rfl

/-- **Surjectivity criterion for `embedCLM`.** The canonical injection
`embedCLM S hS : X →L[ℂ] ComplexExtrapolationSpace S hS` is surjective if and only if the complex
generator domain `(S.complexGenerator hS).domain` is all of `X`. -/
theorem surjective_embedCLM_iff_domain_eq_top :
    Function.Surjective (embedCLM S hS) ↔ (S.complexGenerator hS).domain = ⊤ := by
  have hmem : ∀ z : ComplexExtrapolationSpace S hS,
      z ∈ Set.range (embedCLM S hS) ↔
        canonicalResolventLiComplex S hS z ∈ (S.complexGenerator hS).domain := fun z ↦ by
    constructor
    · rintro ⟨x, rfl⟩
      rw [canonicalResolventLiComplex_apply_embedCLM]
      exact LinearPMap.resolvent_mem_domain
        (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x
    · intro hz
      let y' : (S.complexGenerator hS).domain := ⟨canonicalResolventLiComplex S hS z, hz⟩
      refine ⟨((S.extrapolationShift : ℝ) : ℂ) • (y' : X) - S.complexGenerator hS y', ?_⟩
      apply (canonicalResolventLiComplex S hS).injective
      rw [canonicalResolventLiComplex_apply_embedCLM,
        LinearPMap.resolvent_smul_sub_apply
          (S.extrapolationShift_mem_resolventSet_complexGenerator hS) y']
  refine ⟨fun hsurj ↦ Submodule.eq_top_iff'.mpr fun y ↦ ?_, fun htop z ↦ (hmem z).mpr ?_⟩
  · have hy := (hmem _).mp (hsurj ((canonicalResolventLiComplex S hS).symm y))
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy
  · rw [htop]; exact Submodule.mem_top

/-- Extended complex resolvent isomorphism
`(μ - A_{-1})^{-1} : ComplexExtrapolationSpace S hS ≃L[ℂ] X` for every
`μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)`. -/
def complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    ComplexExtrapolationSpace S hS ≃L[ℂ] X :=
  let lam0 : ℂ := ((S.extrapolationShift : ℝ) : ℂ)
  let hlam0 := S.extrapolationShift_mem_resolventSet_complexGenerator hS
  let R0 : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) lam0
  let Rμ : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) μ
  let F : X →L[ℂ] X := ContinuousLinearMap.id ℂ X + (lam0 - μ) • Rμ
  let G : X →L[ℂ] X := ContinuousLinearMap.id ℂ X + (μ - lam0) • R0
  let transEquiv : X ≃L[ℂ] X :=
    { toLinearEquiv :=
        { toFun := F
          invFun := G
          map_add' := F.map_add
          map_smul' := F.map_smul
          left_inv := fun x ↦ by
            have hid := LinearPMap.resolvent_sub_resolvent_apply hlam0 hμ x
            simp only [F, G, add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
              map_smul, smul_add]
            have h1 : (μ - lam0) • (R0 x - Rμ x) =
                (μ - lam0) • ((μ - lam0) • R0 (Rμ x)) := congrArg ((μ - lam0) • ·) hid
            have h2 : (lam0 - μ) • Rμ x = -((μ - lam0) • Rμ x) := by rw [← neg_smul, neg_sub]
            have h3 : (lam0 - μ) • ((μ - lam0) • R0 (Rμ x)) =
                -((μ - lam0) • ((μ - lam0) • R0 (Rμ x))) := by rw [← neg_smul, neg_sub]
            rw [smul_sub] at h1; rw [h2, h3, ← h1]; abel
          right_inv := fun x ↦ by
            have hid := LinearPMap.resolvent_sub_resolvent_apply hμ hlam0 x
            simp only [F, G, add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
              map_smul, smul_add]
            have h1 : (lam0 - μ) • (Rμ x - R0 x) =
                (lam0 - μ) • ((lam0 - μ) • Rμ (R0 x)) := congrArg ((lam0 - μ) • ·) hid
            have h2 : (μ - lam0) • R0 x = -((lam0 - μ) • R0 x) := by rw [← neg_smul, neg_sub]
            have h3 : (μ - lam0) • ((lam0 - μ) • Rμ (R0 x)) =
                -((lam0 - μ) • ((lam0 - μ) • Rμ (R0 x))) := by rw [← neg_smul, neg_sub]
            rw [smul_sub] at h1; rw [h2, h3, ← h1]; abel }
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  (canonicalResolventLiComplex S hS).toContinuousLinearEquiv.trans transEquiv

/-- Explicit formula for `complexResolventEquiv`:
`R_{-1}(μ) z = (id + (λ₀ - μ) R(μ, A_ℂ)) (R_{-1}(λ₀) z)`. -/
theorem complexResolventEquiv_apply {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (z : ComplexExtrapolationSpace S hS) :
    complexResolventEquiv S hS hμ z =
      (ContinuousLinearMap.id ℂ X +
        (((S.extrapolationShift : ℝ) : ℂ) - μ) •
          LinearPMap.resolvent (S.complexGenerator hS) μ)
        (canonicalResolventLiComplex S hS z) := by
  rw [complexResolventEquiv]; rfl

/-- Explicit inverse formula for `complexResolventEquiv`:
`R_{-1}(μ)^{-1} x = R_{-1}(λ₀)^{-1} ((id + (μ - λ₀) R(λ₀, A_ℂ)) x)`. -/
theorem complexResolventEquiv_symm_apply {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) (x : X) :
    (complexResolventEquiv S hS hμ).symm x =
      (canonicalResolventLiComplex S hS).symm
        ((ContinuousLinearMap.id ℂ X +
          (μ - ((S.extrapolationShift : ℝ) : ℂ)) •
            LinearPMap.resolvent (S.complexGenerator hS)
              ((S.extrapolationShift : ℝ) : ℂ)) x) := by
  rw [complexResolventEquiv]; rfl

/-- On embedded vectors `embedCLM S hS x`, `complexResolventEquiv` evaluates to `R(μ, A_ℂ) x`. -/
@[simp, grind =]
theorem complexResolventEquiv_apply_embedCLM {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) (x : X) :
    complexResolventEquiv S hS hμ (embedCLM S hS x) =
      LinearPMap.resolvent (S.complexGenerator hS) μ x := by
  have heval : complexResolventEquiv S hS hμ (embedCLM S hS x) =
      canonicalResolventLiComplex S hS (embedCLM S hS x) +
        (((S.extrapolationShift : ℝ) : ℂ) - μ) •
          LinearPMap.resolvent (S.complexGenerator hS) μ
            (canonicalResolventLiComplex S hS (embedCLM S hS x)) := by
    rw [complexResolventEquiv]; rfl
  rw [heval, canonicalResolventLiComplex_apply_embedCLM,
    ← LinearPMap.resolvent_sub_resolvent_apply hμ
      (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x]
  abel

/-- Intertwining identity
`R(λ₀, A_ℂ) ∘ complexResolventEquiv = R(μ, A_ℂ) ∘ canonicalResolventLiComplex`. -/
theorem resolvent_canonical_comp_complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (z : ComplexExtrapolationSpace S hS) :
    LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ)
        (complexResolventEquiv S hS hμ z) =
      LinearPMap.resolvent (S.complexGenerator hS) μ (canonicalResolventLiComplex S hS z) := by
  have hfun : (LinearPMap.resolvent (S.complexGenerator hS)
        ((S.extrapolationShift : ℝ) : ℂ)).comp
        (complexResolventEquiv S hS hμ).toContinuousLinearMap =
      (LinearPMap.resolvent (S.complexGenerator hS) μ).comp
        (canonicalResolventLiComplex S hS).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (denseRange_embedCLM S hS).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, complexResolventEquiv_apply_embedCLM,
      canonicalResolventLiComplex_apply_embedCLM]
    exact DFunLike.congr_fun
      (LinearPMap.resolvent_comm (S.extrapolationShift_mem_resolventSet_complexGenerator hS) hμ) x
  exact DFunLike.congr_fun hfun z

/-- Extrapolated first resolvent identity:
`R_{-1}(lam) z - R_{-1}(mu) z = (mu - lam) • R(mu, A_ℂ) (R_{-1}(lam) z)`. -/
theorem complexResolventEquiv_resolvent_identity {lam mu : ℂ}
    (hlam : lam ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (hmu : mu ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (z : ComplexExtrapolationSpace S hS) :
    complexResolventEquiv S hS hlam z - complexResolventEquiv S hS hmu z =
      (mu - lam) • LinearPMap.resolvent (S.complexGenerator hS) mu
        (complexResolventEquiv S hS hlam z) := by
  have hfun : (complexResolventEquiv S hS hlam).toContinuousLinearMap -
        (complexResolventEquiv S hS hmu).toContinuousLinearMap =
      (mu - lam) •
        ((LinearPMap.resolvent (S.complexGenerator hS) mu).comp
          (complexResolventEquiv S hS hlam).toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (denseRange_embedCLM S hS).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
    simp only [Function.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, complexResolventEquiv_apply_embedCLM]
    rw [LinearPMap.resolvent_sub_resolvent_apply hlam hmu x]
    congr 1
    exact DFunLike.congr_fun (LinearPMap.resolvent_comm hlam hmu) x
  exact DFunLike.congr_fun hfun z

/-! ### 3. Extended complex semigroup `extSemigroup` and its complex generator -/

private def canonicalResolventLiReal : ComplexExtrapolationSpace S hS ≃ₗᵢ[ℝ] X where
  toFun := canonicalResolventLiComplex S hS
  invFun := (canonicalResolventLiComplex S hS).symm
  left_inv := (canonicalResolventLiComplex S hS).left_inv
  right_inv := (canonicalResolventLiComplex S hS).right_inv
  map_add' := (canonicalResolventLiComplex S hS).map_add
  map_smul' c z := by
    change canonicalResolventLiComplex S hS ((c : ℂ) • z) =
      (c : ℂ) • canonicalResolventLiComplex S hS z
    exact (canonicalResolventLiComplex S hS).map_smul (c : ℂ) z
  norm_map' := (canonicalResolventLiComplex S hS).norm_map

/-- Extended strongly continuous semigroup on `ComplexExtrapolationSpace S hS`, conjugated from `S`
along the `ℂ`-linear isometry `canonicalResolventLiComplex S hS`. -/
def extSemigroup : StronglyContinuousSemigroup (ComplexExtrapolationSpace S hS) :=
  S.similar (canonicalResolventLiReal S hS).symm.toContinuousLinearEquiv

/-- Pointwise action of `extSemigroup S hS t` via conjugation by `canonicalResolventLiComplex`. -/
theorem extSemigroup_apply (t : ℝ≥0) (z : ComplexExtrapolationSpace S hS) :
    extSemigroup S hS t z =
      (canonicalResolventLiComplex S hS).symm (S t (canonicalResolventLiComplex S hS z)) := by
  rw [extSemigroup, StronglyContinuousSemigroup.similar_apply_apply]; rfl

/-- Pointwise action of `(extSemigroup S hS).realOperator t` via conjugation by
`canonicalResolventLiComplex`. -/
theorem extSemigroup_realOperator_apply (t : ℝ) (z : ComplexExtrapolationSpace S hS) :
    (extSemigroup S hS).realOperator t z =
      (canonicalResolventLiComplex S hS).symm
        (S.realOperator t (canonicalResolventLiComplex S hS z)) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    extSemigroup_apply]

/-- `extSemigroup S hS` is complex linear. -/
theorem extSemigroup_isComplexLinear : (extSemigroup S hS).IsComplexLinear :=
  (extSemigroup S hS).isComplexLinear_iff.mpr fun t c z ↦ by
    rw [extSemigroup_apply, extSemigroup_apply, map_smul, hS.map_smul, map_smul]

/-- `extSemigroup S hS` intertwines `embedCLM S hS` with `S`. -/
@[simp, grind =]
theorem extSemigroup_apply_embedCLM (t : ℝ≥0) (x : X) :
    extSemigroup S hS t (embedCLM S hS x) = embedCLM S hS (S t x) := by
  apply (canonicalResolventLiComplex S hS).injective
  rw [extSemigroup_apply, LinearIsometryEquiv.apply_symm_apply,
    canonicalResolventLiComplex_apply_embedCLM, canonicalResolventLiComplex_apply_embedCLM]
  exact S.apply_resolvent_complexGenerator_comm hS
    (S.extrapolationShift_mem_resolventSet_complexGenerator hS) t x

/-- `(extSemigroup S hS).realOperator t` intertwines `embedCLM S hS` with `S.realOperator t`. -/
theorem extSemigroup_realOperator_apply_embedCLM (t : ℝ) (x : X) :
    (extSemigroup S hS).realOperator t (embedCLM S hS x) =
      embedCLM S hS (S.realOperator t x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    extSemigroup_apply_embedCLM]

/-- `extSemigroup S hS` intertwines `embed S hS` with `S`. -/
theorem extSemigroup_apply_embed (t : ℝ≥0) (x : X) :
    extSemigroup S hS t (embed S hS x) = embed S hS (S t x) := by
  rw [embed_apply, embed_apply, extSemigroup_apply_embedCLM]

/-- `(extSemigroup S hS).realOperator t` intertwines `embed S hS` with `S.realOperator t`. -/
theorem extSemigroup_realOperator_apply_embed (t : ℝ) (x : X) :
    (extSemigroup S hS).realOperator t (embed S hS x) = embed S hS (S.realOperator t x) := by
  rw [embed_apply, embed_apply, extSemigroup_realOperator_apply_embedCLM]

/-- Operator norm preservation: `‖extSemigroup S hS t‖ = ‖S t‖`. -/
@[simp]
theorem norm_extSemigroup (t : ℝ≥0) : ‖extSemigroup S hS t‖ = ‖S t‖ := by
  have heq : extSemigroup S hS t =
      ((canonicalResolventLiReal S hS).symm : X →L[ℝ] ComplexExtrapolationSpace S hS).comp
        ((S t).comp (canonicalResolventLiReal S hS : ComplexExtrapolationSpace S hS →L[ℝ] X)) := by
    ext z; exact extSemigroup_apply S hS t z
  rw [heq, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Every exponential growth bound `(ω, M)` of `S` transfers unchanged to `extSemigroup S hS`. -/
theorem hasGrowthBound_extSemigroup {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    (extSemigroup S hS).HasGrowthBound ω M :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [(extSemigroup S hS).realOperator_def, norm_extSemigroup, ← S.realOperator_def]
    exact hb.bound t ht

/-- Equality of extended-real growth abscissas: `ω₀(S_{-1}) = ω₀(S)`. -/
theorem extSemigroup_growthBound : (extSemigroup S hS).growthBound = S.growthBound := by
  rw [extSemigroup]
  exact StronglyContinuousSemigroup.growthBound_similar S _

/-- Extended resolvent--semigroup intertwining:
`R_{-1}(μ)(S_{-1}(t) z) = S(t)(R_{-1}(μ) z)` for all `μ ∈ ρ(A_ℂ)`, `t ≥ 0`, and `z ∈ X_{-1}`. -/
theorem complexResolventEquiv_extSemigroup_comm {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (t : ℝ≥0) (z : ComplexExtrapolationSpace S hS) :
    complexResolventEquiv S hS hμ (extSemigroup S hS t z) =
      S t (complexResolventEquiv S hS hμ z) := by
  have hfun : (((complexResolventEquiv S hS hμ).toContinuousLinearMap.restrictScalars ℝ).comp
        (extSemigroup S hS t)) =
      (S t).comp
        ((complexResolventEquiv S hS hμ).toContinuousLinearMap.restrictScalars ℝ) := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (denseRange_embedCLM S hS).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      extSemigroup_apply_embedCLM, complexResolventEquiv_apply_embedCLM]
    exact (S.apply_resolvent_complexGenerator_comm hS hμ t x).symm
  exact DFunLike.congr_fun hfun z

/-- Real-time extended resolvent--semigroup intertwining:
`R_{-1}(μ)((S_{-1}).realOperator t z) = S.realOperator t (R_{-1}(μ) z)`. -/
theorem complexResolventEquiv_extSemigroup_realOperator_comm {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (t : ℝ) (z : ComplexExtrapolationSpace S hS) :
    complexResolventEquiv S hS hμ ((extSemigroup S hS).realOperator t z) =
      S.realOperator t (complexResolventEquiv S hS hμ z) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    complexResolventEquiv_extSemigroup_comm]

/-- Membership characterization for `(extSemigroup S hS).domain`: `z` lies in the extended
generator domain iff `canonicalResolventLiComplex S hS z ∈ S.domain`. -/
theorem mem_extSemigroup_domain_iff (z : ComplexExtrapolationSpace S hS) :
    z ∈ (extSemigroup S hS).domain ↔ canonicalResolventLiComplex S hS z ∈ S.domain := by
  rw [extSemigroup, StronglyContinuousSemigroup.mem_similar_domain_iff]; rfl

/-- Every embedded vector `embedCLM S hS x` belongs to the domain of the extended complex
generator. -/
theorem embedCLM_mem_complexGenerator_extSemigroup_domain (x : X) :
    embedCLM S hS x ∈
      ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)).domain := by
  rw [StronglyContinuousSemigroup.complexGenerator_domain,
    StronglyContinuousSemigroup.mem_complexDomain_iff, mem_extSemigroup_domain_iff,
    canonicalResolventLiComplex_apply_embedCLM, ← S.mem_complexDomain_iff hS,
    ← S.complexGenerator_domain hS]
  exact LinearPMap.resolvent_mem_domain
    (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x

/-- **Domain of the extended complex generator:**
`D(A_{-1}) = range (embedCLM S hS)` ($D(\mathcal{A}) = X$). -/
theorem complexGenerator_extSemigroup_domain :
    LinearMap.range (embedCLM S hS).toLinearMap =
      ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)).domain := by
  ext z
  rw [LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ embedCLM_mem_complexGenerator_extSemigroup_domain S hS x, fun hz ↦ ?_⟩
  rw [StronglyContinuousSemigroup.complexGenerator_domain,
    StronglyContinuousSemigroup.mem_complexDomain_iff, mem_extSemigroup_domain_iff,
    ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS] at hz
  let y' : (S.complexGenerator hS).domain := ⟨canonicalResolventLiComplex S hS z, hz⟩
  refine ⟨((S.extrapolationShift : ℝ) : ℂ) • (y' : X) - S.complexGenerator hS y', ?_⟩
  apply (canonicalResolventLiComplex S hS).injective
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [canonicalResolventLiComplex_apply_embedCLM,
    LinearPMap.resolvent_smul_sub_apply
      (S.extrapolationShift_mem_resolventSet_complexGenerator hS) y']

/-- Action of the extended complex generator on `embedCLM S hS x` (`x : X`), expressed via the
conjugated action on `R(λ₀, A_ℂ) x`. -/
theorem complexGenerator_extSemigroup_apply_embedCLM (x : X) :
    (extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)
      ⟨embedCLM S hS x, embedCLM_mem_complexGenerator_extSemigroup_domain S hS x⟩ =
      (canonicalResolventLiComplex S hS).symm
        (S.complexGenerator hS
          ⟨LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x,
            LinearPMap.resolvent_mem_domain
              (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x⟩) := by
  let e := (canonicalResolventLiReal S hS).symm.toContinuousLinearEquiv
  have hmem0 : embedCLM S hS x ∈ (extSemigroup S hS).domain := by
    have h1 := embedCLM_mem_complexGenerator_extSemigroup_domain S hS x
    rwa [StronglyContinuousSemigroup.complexGenerator_domain,
      StronglyContinuousSemigroup.mem_complexDomain_iff] at h1
  have hmem : embedCLM S hS x ∈ (S.similar e).domain := by rwa [← extSemigroup]
  rw [StronglyContinuousSemigroup.complexGenerator_apply]
  change (S.similar e).generator
      ⟨embedCLM S hS x, by rw [(S.similar e).generator_domain]; exact hmem⟩ = _
  rw [S.similar_generator_apply e hmem, StronglyContinuousSemigroup.complexGenerator_apply]
  change (canonicalResolventLiComplex S hS).symm (S.generator _) =
    (canonicalResolventLiComplex S hS).symm (S.generator _)
  congr 2
  exact Subtype.ext (canonicalResolventLiComplex_apply_embedCLM S hS x)

/-- **Extension of `A_ℂ` along `embedCLM`:** for every `x : (S.complexGenerator hS).domain`, the
extended complex generator maps `embedCLM S hS x` to `embedCLM S hS (S.complexGenerator hS x)`. -/
theorem complexGenerator_extSemigroup_apply_embedCLM_of_mem_domain
    (x : (S.complexGenerator hS).domain) :
    (extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)
      ⟨embedCLM S hS (x : X), embedCLM_mem_complexGenerator_extSemigroup_domain S hS (x : X)⟩ =
      embedCLM S hS (S.complexGenerator hS x) := by
  rw [complexGenerator_extSemigroup_apply_embedCLM]
  apply (canonicalResolventLiComplex S hS).injective
  rw [LinearIsometryEquiv.apply_symm_apply, canonicalResolventLiComplex_apply_embedCLM]
  exact (LinearPMap.resolvent_apply_comm
    (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x).symm

/-- For every `μ ∈ ρ(A_ℂ)` and `z : ComplexExtrapolationSpace S hS`, the extended complex generator
evaluates on `embedCLM S hS (complexResolventEquiv S hS hμ z)` to
`μ • embedCLM S hS (complexResolventEquiv S hS hμ z) - z`. -/
theorem complexGenerator_extSemigroup_apply_embedCLM_complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (z : ComplexExtrapolationSpace S hS) :
    (extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)
      ⟨embedCLM S hS (complexResolventEquiv S hS hμ z),
        embedCLM_mem_complexGenerator_extSemigroup_domain S hS
          (complexResolventEquiv S hS hμ z)⟩ =
      μ • embedCLM S hS (complexResolventEquiv S hS hμ z) - z := by
  rw [complexGenerator_extSemigroup_apply_embedCLM]
  apply (canonicalResolventLiComplex S hS).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sub, map_smul,
    canonicalResolventLiComplex_apply_embedCLM]
  have hint := resolvent_canonical_comp_complexResolventEquiv S hS hμ z
  have hdom : (⟨LinearPMap.resolvent (S.complexGenerator hS)
        ((S.extrapolationShift : ℝ) : ℂ) (complexResolventEquiv S hS hμ z),
      LinearPMap.resolvent_mem_domain
        (S.extrapolationShift_mem_resolventSet_complexGenerator hS) _⟩ :
      (S.complexGenerator hS).domain) =
      ⟨LinearPMap.resolvent (S.complexGenerator hS) μ (canonicalResolventLiComplex S hS z),
        LinearPMap.resolvent_mem_domain hμ (canonicalResolventLiComplex S hS z)⟩ :=
    Subtype.ext hint
  rw [hdom, hint, LinearPMap.apply_resolvent hμ]

/-- For every `μ ∈ ρ(A_ℂ)`, `embedCLM S hS ∘L complexResolventEquiv S hS hμ` is the complex
resolvent of `(extSemigroup S hS).complexGenerator` at `μ`. -/
theorem isResolventAt_embedCLM_comp_complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    LinearPMap.IsResolventAt
      ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)) μ
      ((embedCLM S hS).comp (complexResolventEquiv S hS hμ).toContinuousLinearMap) where
  mem_domain _ := embedCLM_mem_complexGenerator_extSemigroup_domain S hS _
  smul_sub_apply z := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [complexGenerator_extSemigroup_apply_embedCLM_complexResolventEquiv S hS hμ z,
      sub_sub_cancel]
  apply_smul_sub w := by
    have hw_range : (w : ComplexExtrapolationSpace S hS) ∈
        LinearMap.range (embedCLM S hS).toLinearMap := by
      rw [complexGenerator_extSemigroup_domain]; exact w.property
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hw_range
    have hw_eq : w = ⟨embedCLM S hS x,
        embedCLM_mem_complexGenerator_extSemigroup_domain S hS x⟩ := Subtype.ext hx.symm
    rw [hw_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1
    apply S.resolvent_complexGenerator_injective hS
      (S.extrapolationShift_mem_resolventSet_complexGenerator hS)
    rw [resolvent_canonical_comp_complexResolventEquiv S hS hμ,
      map_sub, map_smul, canonicalResolventLiComplex_apply_embedCLM,
      complexGenerator_extSemigroup_apply_embedCLM, LinearIsometryEquiv.apply_symm_apply]
    exact LinearPMap.resolvent_smul_sub_apply hμ
      ⟨LinearPMap.resolvent (S.complexGenerator hS) ((S.extrapolationShift : ℝ) : ℂ) x,
        LinearPMap.resolvent_mem_domain
          (S.extrapolationShift_mem_resolventSet_complexGenerator hS) x⟩

/-- Every `μ ∈ ρ(A_ℂ)` lies in the complex resolvent set of
`(extSemigroup S hS).complexGenerator`. -/
theorem mem_resolventSet_complexGenerator_extSemigroup {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    μ ∈ LinearPMap.continuousResolventSet
      ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)) :=
  (isResolventAt_embedCLM_comp_complexResolventEquiv S hS hμ).mem_continuousResolventSet

/-- **Extended resolvent identification:** for every `μ ∈ ρ(A_ℂ)`,
`embedCLM S hS ∘L complexResolventEquiv S hS hμ` equals `R(μ, A_{-1})`. -/
theorem embedCLM_comp_complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    (embedCLM S hS).comp (complexResolventEquiv S hS hμ).toContinuousLinearMap =
      LinearPMap.resolvent
        ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)) μ :=
  (LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_embedCLM_comp_complexResolventEquiv S hS hμ)).symm

/-- Pointwise form of `embedCLM_comp_complexResolventEquiv`. -/
theorem embedCLM_complexResolventEquiv {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (z : ComplexExtrapolationSpace S hS) :
    embedCLM S hS (complexResolventEquiv S hS hμ z) =
      LinearPMap.resolvent
        ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)) μ z :=
  DFunLike.congr_fun (embedCLM_comp_complexResolventEquiv S hS hμ) z

/-- Fundamental generator-inverse identity
`(μ I - A_{-1})(J x) = R_{-1}(μ)^{-1} x` for every `μ ∈ ρ(A_ℂ)` and `x ∈ X`. -/
theorem smul_sub_complexGenerator_extSemigroup_embedCLM {μ : ℂ}
    (hμ : μ ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) (x : X) :
    μ • embedCLM S hS x -
        (extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)
          ⟨embedCLM S hS x, embedCLM_mem_complexGenerator_extSemigroup_domain S hS x⟩ =
      (complexResolventEquiv S hS hμ).symm x := by
  have hgen := complexGenerator_extSemigroup_apply_embedCLM_complexResolventEquiv S hS hμ
    ((complexResolventEquiv S hS hμ).symm x)
  have heq : complexResolventEquiv S hS hμ ((complexResolventEquiv S hS hμ).symm x) = x :=
    (complexResolventEquiv S hS hμ).apply_symm_apply x
  have hdom : (⟨embedCLM S hS (complexResolventEquiv S hS hμ
        ((complexResolventEquiv S hS hμ).symm x)),
      embedCLM_mem_complexGenerator_extSemigroup_domain S hS _⟩ :
      ((extSemigroup S hS).complexGenerator (extSemigroup_isComplexLinear S hS)).domain) =
      ⟨embedCLM S hS x, embedCLM_mem_complexGenerator_extSemigroup_domain S hS x⟩ :=
    Subtype.ext (congrArg (embedCLM S hS) heq)
  rw [hdom, heq] at hgen
  rw [hgen]
  abel

end ComplexExtrapolationSpace
end ComplexExtrapolationDef

end OperatorSemigroup

end
