module

public import PaperLib.Topology.GeometricManifolds.RigidAction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Circle.AddCircle

import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.Topology.Covering.Clopen

/-!
# Similarity Structures, Hopf Manifolds, and Incomplete Compact Quotients

Similarity equivalences on real normed spaces, punctured cones `V \ {0}`, Hopf quotients
`HopfManifold V lam hlam`, fundamental shells and quotient covering maps, `(G_hom(V), V)` and
`(G_sim(V), V)` similarity atlases, the polar homeomorphism `HopfManifold V lam hlam ≃ₜ S(V) × S¹`,
connectedness and Riesz compactness criteria, and Ehresmann–Thurston incompleteness for `d ≥ 3`.

## Main declarations

- `TauCeti.SimilarityEquiv`, `TauCeti.posHomothetySubgroup`, `TauCeti.SimilarityEquiv.dilation`:
  similarity group, open-set analytical rigidity, positive homotheties, and pure dilations.
- `TauCeti.PuncturedNormed`, `TauCeti.HopfManifold`, `TauCeti.hopfProj`: punctured cone, cyclic
  dilation action, and Hopf manifold `V^\times / λ^ℤ`.
- `TauCeti.hopfFundamentalShell`, `TauCeti.hopfOpenShell`, `TauCeti.isQuotientCoveringMap_hopfProj`,
  `TauCeti.instHasGroupoidHopfManifoldSimilarity`: fundamental shells, quotient covering, and atlas.
- `TauCeti.hopfPolarHomeomorph`, `TauCeti.hopfProdAddCircleHomeomorph`,
  `TauCeti.compactSpace_hopfManifold_iff_finiteDimensional`: polar product homeomorphism,
  Hausdorffness, connectedness, and Riesz compactness criteria.
- `TauCeti.simplyConnectedSpace_puncturedNormed`, `TauCeti.hopfFundamentalGroupMulEquiv`,
  `TauCeti.hopfDevelopingMap`, `TauCeti.not_isCoveringMap_hopfDevelopingMap`: universal cover,
  `π₁ ≃* Multiplicative ℤ`, developing map, and Ehresmann–Thurston incompleteness.
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti

/-! ### 1. Similarity Equivalences and Positive Homothety-Translations -/

section SimilarityEquiv

/-- Similarity equivalence `v ↦ c • L v + v₀` (`c > 0`, `L : V ≃ₗᵢ[ℝ] V`, `v₀ : V`) on `V`. -/
@[ext] structure SimilarityEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Positive dilation factor `c > 0`. -/ scale : ℝ
  /-- Strict positivity of the dilation factor. -/ scale_pos : 0 < scale
  /-- Linear isometric component `L : V ≃ₗᵢ[ℝ] V`. -/ linearIsom : V ≃ₗᵢ[ℝ] V
  /-- Translation vector `v₀ : V`. -/ transVec : V

namespace SimilarityEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Evaluation map `v ↦ S.scale • S.linearIsom v + S.transVec`. -/
def toFun (S : SimilarityEquiv V) (v : V) : V := S.scale • S.linearIsom v + S.transVec

/-- Coercion of a similarity equivalence to a self-map of `V`. -/
instance instCoeFun : CoeFun (SimilarityEquiv V) (fun _ ↦ V → V) := ⟨toFun⟩

/-- Definitional evaluation formula for a similarity equivalence. -/
theorem toFun_def (S : SimilarityEquiv V) (v : V) :
    S v = S.scale • S.linearIsom v + S.transVec := rfl

/-- Evaluation of an explicitly constructed similarity equivalence. -/
@[simp, grind =] theorem mk_apply (c : ℝ) (hc : 0 < c) (L : V ≃ₗᵢ[ℝ] V) (v₀ v : V) :
    (⟨c, hc, L, v₀⟩ : SimilarityEquiv V) v = c • L v + v₀ := rfl

/-- Evaluating a similarity equivalence at `0` yields its translation vector. -/
@[simp, grind =]
theorem apply_zero (S : SimilarityEquiv V) : S 0 = S.transVec := by simp [toFun_def]

/-- Similarity equivalences scale distances by `S.scale`. -/
theorem norm_sub_apply (S : SimilarityEquiv V) (v w : V) :
    ‖S v - S w‖ = S.scale * ‖v - w‖ := by
  rw [toFun_def, toFun_def, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_of_nonneg S.scale_pos.le]

/-- Pointwise equality of similarity equivalences on a nontrivial normed space implies equality. -/
theorem eq_of_forall_apply_eq [Nontrivial V] {S₁ S₂ : SimilarityEquiv V}
    (hall : ∀ v : V, S₁ v = S₂ v) : S₁ = S₂ := by
  have ht : S₁.transVec = S₂.transVec := by simpa only [apply_zero] using hall 0
  have hlin : ∀ v : V, S₁.scale • S₁.linearIsom v = S₂.scale • S₂.linearIsom v := fun v ↦ by
    have hv := hall v; rw [toFun_def, toFun_def, ht] at hv; exact add_right_cancel hv
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hn := congrArg norm (hlin v₀)
  simp only [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg S₁.scale_pos.le,
    Real.norm_of_nonneg S₂.scale_pos.le] at hn
  have hs : S₁.scale = S₂.scale := mul_right_cancel₀ (norm_pos_iff.mpr hv₀).ne' hn
  exact SimilarityEquiv.ext hs
    (LinearIsometryEquiv.ext fun v ↦ smul_right_injective V S₁.scale_pos.ne' (hs ▸ hlin v)) ht

/-- `FunLike` instance for `SimilarityEquiv V` when `V` is nontrivial. -/
instance instFunLike [Nontrivial V] : FunLike (SimilarityEquiv V) V V :=
  ⟨toFun, fun _ _ h ↦ eq_of_forall_apply_eq (congrFun h)⟩

/-- Identity similarity equivalence `v ↦ v`. -/
instance instOne : One (SimilarityEquiv V) := ⟨⟨1, one_pos, LinearIsometryEquiv.refl ℝ V, 0⟩⟩

/-- Composition of similarity equivalences `(S₁ * S₂)(v) = S₁(S₂(v))`. -/
instance instMul : Mul (SimilarityEquiv V) := ⟨fun S₁ S₂ ↦
  ⟨S₁.scale * S₂.scale, mul_pos S₁.scale_pos S₂.scale_pos, S₂.linearIsom.trans S₁.linearIsom,
    S₁.scale • S₁.linearIsom S₂.transVec + S₁.transVec⟩⟩

/-- Inverse similarity equivalence `S⁻¹(w) = S.scale⁻¹ • S.linearIsom.symm (w - S.transVec)`. -/
instance instInv : Inv (SimilarityEquiv V) := ⟨fun S ↦
  ⟨S.scale⁻¹, inv_pos.mpr S.scale_pos, S.linearIsom.symm,
    -(S.scale⁻¹ • S.linearIsom.symm S.transVec)⟩⟩

/-- The scale factor of the identity similarity equivalence is `1`. -/
@[simp, grind =] theorem one_scale : (1 : SimilarityEquiv V).scale = 1 := rfl

/-- The linear isometry part of the identity similarity equivalence is the identity. -/
@[simp, grind =] theorem one_linearIsom : (1 : SimilarityEquiv V).linearIsom = .refl ℝ V := rfl

/-- The translation vector of the identity similarity equivalence is `0`. -/
@[simp, grind =] theorem one_transVec : (1 : SimilarityEquiv V).transVec = 0 := rfl

/-- The scale factor of a composite similarity equivalence is the product of the scale factors. -/
@[simp, grind =] theorem mul_scale (S₁ S₂ : SimilarityEquiv V) :
    (S₁ * S₂).scale = S₁.scale * S₂.scale := rfl

/-- The linear isometry part of `S₁ * S₂` is `S₂.linearIsom.trans S₁.linearIsom`. -/
@[simp, grind =] theorem mul_linearIsom (S₁ S₂ : SimilarityEquiv V) :
    (S₁ * S₂).linearIsom = S₂.linearIsom.trans S₁.linearIsom := rfl

/-- The translation vector of `S₁ * S₂` is `S₁.scale • S₁.linearIsom S₂.transVec + S₁.transVec`. -/
@[simp, grind =] theorem mul_transVec (S₁ S₂ : SimilarityEquiv V) :
    (S₁ * S₂).transVec = S₁.scale • S₁.linearIsom S₂.transVec + S₁.transVec := rfl

/-- The scale factor of `S⁻¹` is `S.scale⁻¹`. -/
@[simp, grind =] theorem inv_scale (S : SimilarityEquiv V) : S⁻¹.scale = S.scale⁻¹ := rfl

/-- The linear isometry part of `S⁻¹` is `S.linearIsom.symm`. -/
@[simp, grind =] theorem inv_linearIsom (S : SimilarityEquiv V) :
    S⁻¹.linearIsom = S.linearIsom.symm := rfl

/-- The translation vector of `S⁻¹` is `-(S.scale⁻¹ • S.linearIsom.symm S.transVec)`. -/
@[simp, grind =] theorem inv_transVec (S : SimilarityEquiv V) :
    S⁻¹.transVec = -(S.scale⁻¹ • S.linearIsom.symm S.transVec) := rfl

/-- Similarity equivalences of `V` form a group under composition. -/
instance instGroup : Group (SimilarityEquiv V) where
  mul_assoc _ _ _ :=
    SimilarityEquiv.ext (mul_assoc _ _ _) rfl (by simp [mul_smul, smul_add, add_assoc])
  one_mul _ := SimilarityEquiv.ext (one_mul _) (by ext v; rfl) (by simp)
  mul_one _ := SimilarityEquiv.ext (mul_one _) (by ext v; rfl) (by simp)
  inv_mul_cancel S :=
    SimilarityEquiv.ext (inv_mul_cancel₀ S.scale_pos.ne') (by ext v; simp) (add_neg_cancel _)

/-- The identity similarity equivalence acts as the identity function. -/
@[simp, grind =] theorem one_apply (v : V) : (1 : SimilarityEquiv V) v = v := by simp [toFun_def]

/-- Multiplication of similarity equivalences corresponds to composition of functions. -/
@[simp, grind =]
theorem mul_apply (S₁ S₂ : SimilarityEquiv V) (v : V) : (S₁ * S₂) v = S₁ (S₂ v) := by
  simp [toFun_def, smul_add, mul_smul, add_assoc]

/-- Left inverse cancellation `S⁻¹ (S v) = v`. -/
@[simp, grind =] theorem inv_apply_self (S : SimilarityEquiv V) (v : V) : S⁻¹ (S v) = v := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

/-- Right inverse cancellation `S (S⁻¹ v) = v`. -/
@[simp, grind =] theorem apply_inv_self (S : SimilarityEquiv V) (v : V) : S (S⁻¹ v) = v := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

/-- Multiplicative action of `SimilarityEquiv V` on `V` by evaluation. -/
instance instMulAction : MulAction (SimilarityEquiv V) V where
  smul := toFun
  one_smul := one_apply
  mul_smul := mul_apply

/-- Scalar action of `SimilarityEquiv V` on `V` coincides with function evaluation. -/
@[simp, grind =] theorem smul_def (S : SimilarityEquiv V) (v : V) : S • v = S v := rfl

/-- Every similarity equivalence acts continuously on `V`. -/
@[continuity, fun_prop]
protected theorem continuous (S : SimilarityEquiv V) : Continuous (fun v : V ↦ S v) :=
  (continuous_const.smul S.linearIsom.continuous).add continuous_const

/-- `SimilarityEquiv V` acts continuously by constants on `V`. -/
instance instContinuousConstSMul : ContinuousConstSMul (SimilarityEquiv V) V := ⟨(·.continuous)⟩

/-- Reinterpret a similarity equivalence as a continuous affine equivalence `V ≃ᴬ[ℝ] V`. -/
def toContinuousAffineEquiv (S : SimilarityEquiv V) : V ≃ᴬ[ℝ] V :=
  let Lc : V ≃L[ℝ] V := S.linearIsom.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 S.scale S.scale_pos.ne'))
  Lc.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ V S.transVec)

/-- Evaluating `S.toContinuousAffineEquiv` at `v` agrees with `S v`. -/
@[simp, grind =] theorem toContinuousAffineEquiv_apply (S : SimilarityEquiv V) (v : V) :
    S.toContinuousAffineEquiv v = S v := add_comm S.transVec (S.scale • S.linearIsom v)

/-- Evaluating `S.toContinuousAffineEquiv.symm` at `v` agrees with `S⁻¹ v`. -/
@[simp, grind =] theorem toContinuousAffineEquiv_symm_apply (S : SimilarityEquiv V) (v : V) :
    S.toContinuousAffineEquiv.symm v = S⁻¹ v :=
  S.toContinuousAffineEquiv.injective <| by
    rw [ContinuousAffineEquiv.apply_symm_apply, toContinuousAffineEquiv_apply, apply_inv_self]

/-- `toContinuousAffineEquiv` sends `1` to `ContinuousAffineEquiv.refl ℝ V`. -/
@[simp] theorem toContinuousAffineEquiv_one :
    (1 : SimilarityEquiv V).toContinuousAffineEquiv = ContinuousAffineEquiv.refl ℝ V := by
  ext v; simp

/-- `toContinuousAffineEquiv` sends `S₁ * S₂` to `S₂.toContinuousAffineEquiv.trans ...`. -/
@[simp] theorem toContinuousAffineEquiv_mul (S₁ S₂ : SimilarityEquiv V) :
    (S₁ * S₂).toContinuousAffineEquiv =
      S₂.toContinuousAffineEquiv.trans S₁.toContinuousAffineEquiv := by ext v; simp

/-- Group homomorphism embedding `SimilarityEquiv V` into `V ≃ᵃ[ℝ] V`. -/
def toAffineEquivHom : SimilarityEquiv V →* (V ≃ᵃ[ℝ] V) :=
  ⟨⟨fun S ↦ S.toContinuousAffineEquiv, by ext v; simp⟩,
    fun S₁ S₂ ↦ by ext v; change (S₁ * S₂).toContinuousAffineEquiv v = _; simp⟩

/-- Evaluating `S.toAffineEquivHom` at `v` agrees with `S v`. -/
@[simp, grind =] theorem toAffineEquivHom_apply (S : SimilarityEquiv V) (v : V) :
    S.toAffineEquivHom v = S v := toContinuousAffineEquiv_apply S v

/-- Group homomorphism embedding `SimilarityEquiv V` into `V ≃ₜ V`. -/
def toHomeomorphHom : SimilarityEquiv V →* (V ≃ₜ V) :=
  ⟨⟨fun S ↦ S.toContinuousAffineEquiv.toHomeomorph,
      by ext v; change (1 : SimilarityEquiv V).toContinuousAffineEquiv v = v; simp⟩,
    fun S₁ S₂ ↦ by
      ext v
      change (S₁ * S₂).toContinuousAffineEquiv v =
        S₁.toContinuousAffineEquiv (S₂.toContinuousAffineEquiv v)
      simp⟩

/-- Evaluating `S.toHomeomorphHom` at `v` agrees with `S v`. -/
@[simp, grind =] theorem toHomeomorphHom_apply (S : SimilarityEquiv V) (v : V) :
    S.toHomeomorphHom v = S v := toContinuousAffineEquiv_apply S v

/-- Evaluating `S.toHomeomorphHom.symm` at `v` agrees with `S⁻¹ v`. -/
@[simp, grind =] theorem toHomeomorphHom_symm_apply (S : SimilarityEquiv V) (v : V) :
    (S.toHomeomorphHom).symm v = S⁻¹ v := toContinuousAffineEquiv_symm_apply S v

/-- On a nontrivial real normed space, `toContinuousAffineEquiv` is injective. -/
theorem toContinuousAffineEquiv_injective [Nontrivial V] :
    Injective (toContinuousAffineEquiv (V := V)) := fun _ _ h ↦
  eq_of_forall_apply_eq fun v ↦ by
    simpa only [toContinuousAffineEquiv_apply] using DFunLike.congr_fun h v

/-- `SimilarityEquiv V` acts analytically on any nontrivial real normed space `V`. -/
instance instIsAnalyticalSMul [Nontrivial V] : IsAnalyticalSMul (SimilarityEquiv V) V :=
  IsAnalyticalSMul.of_injective toContinuousAffineEquiv_injective fun S v ↦
    (toContinuousAffineEquiv_apply S v).symm

/-- Analytical rigidity: similarity equivalences agreeing on a nonempty open set coincide. -/
theorem eq_of_eqOn_isOpen [Nontrivial V] {S₁ S₂ : SimilarityEquiv V} {U : Set V}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn (fun v ↦ S₁ v) (fun v ↦ S₂ v) U) :
    S₁ = S₂ :=
  IsAnalyticalSMul.eq_of_eqOn_isOpen hU hne heq

/-- Pure positive dilation `v ↦ c • v` (`c > 0`) as a similarity equivalence. -/
def dilation {c : ℝ} (hc : 0 < c) : SimilarityEquiv V := ⟨c, hc, LinearIsometryEquiv.refl ℝ V, 0⟩

/-- The scale factor of `dilation hc` is `c`. -/
@[simp, grind =]
theorem dilation_scale {c : ℝ} (hc : 0 < c) : (dilation (V := V) hc).scale = c := rfl

/-- The linear isometry part of `dilation hc` is the identity. -/
@[simp, grind =] theorem dilation_linearIsom {c : ℝ} (hc : 0 < c) :
    (dilation (V := V) hc).linearIsom = LinearIsometryEquiv.refl ℝ V := rfl

/-- The translation vector of `dilation hc` is `0`. -/
@[simp, grind =]
theorem dilation_transVec {c : ℝ} (hc : 0 < c) : (dilation (V := V) hc).transVec = 0 := rfl

/-- Evaluating `dilation hc` at `v` yields `c • v`. -/
@[simp, grind =]
theorem dilation_apply {c : ℝ} (hc : 0 < c) (v : V) : dilation (V := V) hc v = c • v :=
  add_zero (c • v)

/-- Dilation by `1` is the identity similarity equivalence. -/
@[simp] theorem dilation_one : dilation (V := V) one_pos = 1 := rfl

/-- Dilation by a product `c₁ * c₂` splits as the product of the dilations. -/
@[simp] theorem dilation_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    dilation (V := V) (mul_pos hc₁ hc₂) = dilation hc₁ * dilation hc₂ := by ext <;> simp

/-- The inverse of `dilation hc` is dilation by `c⁻¹`. -/
@[simp] theorem dilation_inv {c : ℝ} (hc : 0 < c) :
    (dilation (V := V) hc)⁻¹ = dilation (inv_pos.mpr hc) :=
  SimilarityEquiv.ext rfl (by ext v; rfl) (by simp)

variable (V) in
/-- Cyclic similarity homomorphism `n ↦ dilation (λ^n)` (`0 < λ`). -/
def dilationZPowHom {lam : ℝ} (hlam : 0 < lam) : Multiplicative ℤ →* SimilarityEquiv V where
  toFun m := dilation (zpow_pos hlam m.toAdd)
  map_one' := by ext <;> simp
  map_mul' _ _ := SimilarityEquiv.ext (by simp [zpow_add₀ hlam.ne']) rfl (by simp)

/-- Evaluating `dilationZPowHom V hlam m` at `v` yields `(lam ^ m.toAdd) • v`. -/
@[simp, grind =]
theorem dilationZPowHom_apply {lam : ℝ} (hlam : 0 < lam) (m : Multiplicative ℤ) (v : V) :
    dilationZPowHom V hlam m v = (lam ^ m.toAdd) • v := dilation_apply _ v

/-- Integer powers of `dilation hc` equal dilation by `c ^ n`. -/
@[simp] theorem dilation_zpow {c : ℝ} (hc : 0 < c) (n : ℤ) :
    (dilation (V := V) hc) ^ n = dilation (zpow_pos hc n) := by
  have h1 : dilation (V := V) hc = dilationZPowHom V hc (Multiplicative.ofAdd 1) :=
    SimilarityEquiv.ext (zpow_one c).symm rfl rfl
  rw [h1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  exact SimilarityEquiv.ext (congrArg (c ^ ·) (ofAdd_toAdd _)) rfl rfl

end SimilarityEquiv

/-- Subgroup `G_hom(V) ≤ G_sim(V)` of positive homothety-translations `v ↦ c • v + v₀`. -/
def posHomothetySubgroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Subgroup (SimilarityEquiv V) where
  carrier := {S | S.linearIsom = LinearIsometryEquiv.refl ℝ V}
  one_mem' := rfl
  mul_mem' {S₁ S₂} h₁ h₂ := by
    change S₂.linearIsom.trans S₁.linearIsom = LinearIsometryEquiv.refl ℝ V; rw [h₁, h₂]; rfl
  inv_mem' {S} h := by
    change S.linearIsom.symm = LinearIsometryEquiv.refl ℝ V; rw [h]; ext v; rfl

/-- Membership criterion for `posHomothetySubgroup V`. -/
@[simp, grind =]
theorem mem_posHomothetySubgroup_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : SimilarityEquiv V} :
    S ∈ posHomothetySubgroup V ↔ S.linearIsom = LinearIsometryEquiv.refl ℝ V := Iff.rfl

/-- Every pure positive dilation belongs to `posHomothetySubgroup V`. -/
theorem dilation_mem_posHomothetySubgroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 < c) : SimilarityEquiv.dilation hc ∈ posHomothetySubgroup V := by
  rw [mem_posHomothetySubgroup_iff]; rfl

/-- Non-vacuity witness: `2 • · ∈ posHomothetySubgroup ℝ` while `- · ∉ posHomothetySubgroup ℝ`. -/
theorem exists_mem_and_notMem_posHomothetySubgroup_real :
    (∃ S : SimilarityEquiv ℝ, S ∈ posHomothetySubgroup ℝ ∧ S ≠ 1) ∧
      ∃ S : SimilarityEquiv ℝ, S ∉ posHomothetySubgroup ℝ := by
  refine ⟨⟨SimilarityEquiv.dilation two_pos, dilation_mem_posHomothetySubgroup two_pos,
    fun h ↦ by have hs := congrArg SimilarityEquiv.scale h; norm_num at hs⟩,
    ⟨⟨1, one_pos, LinearIsometryEquiv.neg ℝ, 0⟩, fun h ↦ by
      have h1 := congrArg (fun L : ℝ ≃ₗᵢ[ℝ] ℝ ↦ L 1) (mem_posHomothetySubgroup_iff.mp h)
      norm_num at h1⟩⟩

end SimilarityEquiv

/-! ### 2. Punctured Normed Space and Cyclic Dilation Action -/

section PuncturedNormed

/-- Punctured normed space (cone) `V^\times = {v : V // v ≠ 0}`. -/
abbrev PuncturedNormed (V : Type*) [NormedAddCommGroup V] : Type _ := {v : V // v ≠ 0}

namespace PuncturedNormed

variable {V : Type*} [NormedAddCommGroup V]
/-- Every element of `PuncturedNormed V` has strictly positive norm. -/
theorem norm_pos (v : PuncturedNormed V) : 0 < ‖v.val‖ := norm_pos_iff.mpr v.property

/-- Every element of `PuncturedNormed V` has nonzero norm. -/
theorem norm_ne_zero (v : PuncturedNormed V) : ‖v.val‖ ≠ 0 := (norm_pos v).ne'

/-- The subtype inclusion `PuncturedNormed V → V` is an open embedding with range `V \ {0}`. -/
theorem isOpenEmbedding_val : IsOpenEmbedding (Subtype.val : PuncturedNormed V → V) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal

/-- The range of `Subtype.val : PuncturedNormed V → V` is `{0}ᶜ`. -/
theorem range_val : Set.range (Subtype.val : PuncturedNormed V → V) = {0}ᶜ := by ext x; simp

/-- A nontrivial normed space has a nonempty punctured cone. -/
instance instNonempty [Nontrivial V] : Nonempty (PuncturedNormed V) :=
  let ⟨v, hv⟩ := exists_ne (0 : V); ⟨⟨v, hv⟩⟩

/-- Canonical `V`-charted space on `PuncturedNormed V` via `Subtype.val : PuncturedNormed V → V`. -/
instance instChartedSpace : ChartedSpace V (PuncturedNormed V) where
  atlas := {@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _ isOpenEmbedding_val ⟨x⟩ | x}
  chartAt x := @IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _ isOpenEmbedding_val ⟨x⟩
  mem_chart_source _ := mem_univ _
  chart_mem_atlas x := ⟨x, rfl⟩

/-- The canonical chart on `PuncturedNormed V` evaluates to subtype coercion. -/
@[simp] theorem chartAt_apply (x y : PuncturedNormed V) : chartAt V x y = y.val := rfl

/-- The source of the canonical chart on `PuncturedNormed V` is `Set.univ`. -/
@[simp] theorem chartAt_source (x : PuncturedNormed V) : (chartAt V x).source = univ := rfl

/-- The target of the canonical chart on `PuncturedNormed V` is the range of `Subtype.val`. -/
theorem chartAt_target (x : PuncturedNormed V) :
    (chartAt V x).target = Set.range (Subtype.val : PuncturedNormed V → V) :=
  @IsOpenEmbedding.toOpenPartialHomeomorph_target _ _ _ _ _ isOpenEmbedding_val ⟨x⟩

/-- The inverse canonical chart on `PuncturedNormed V` recovers `y` from `y.1`. -/
theorem chartAt_symm_apply (x y : PuncturedNormed V) : (chartAt V x).symm y.val = y :=
  @IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _ _ _ _ isOpenEmbedding_val ⟨x⟩ y

end PuncturedNormed

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Self-homeomorphism `v ↦ λ^n • v` of `PuncturedNormed V` (`1 < λ`, `n : ℤ`). -/
def hopfDilationHomeomorph {lam : ℝ} (hlam : 1 < lam) (n : ℤ) :
    PuncturedNormed V ≃ₜ PuncturedNormed V where
  toFun v := ⟨(lam ^ n) • v.val, smul_ne_zero (zpow_pos (zero_lt_one.trans hlam) n).ne' v.property⟩
  invFun v := ⟨(lam ^ (-n)) • v.val, smul_ne_zero (zpow_pos (zero_lt_one.trans hlam)
      (-n)).ne' v.property⟩
  left_inv v := Subtype.ext <| by
    dsimp; rw [smul_smul, ← zpow_add₀ (zero_lt_one.trans hlam).ne', neg_add_cancel, zpow_zero,
      one_smul]
  right_inv v := Subtype.ext <| by
    dsimp; rw [smul_smul, ← zpow_add₀ (zero_lt_one.trans hlam).ne', add_neg_cancel, zpow_zero,
      one_smul]
  continuous_toFun := (continuous_const.smul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtypeVal).subtype_mk _

variable {V}
/-- Coercion of `hopfDilationHomeomorph V hlam n v` to `V` is `(lam ^ n) • v.1`. -/
@[simp, grind =] theorem hopfDilationHomeomorph_coe_apply {lam : ℝ} (hlam : 1 < lam) (n : ℤ)
    (v : PuncturedNormed V) : (hopfDilationHomeomorph V hlam n v).val = (lam ^ n) • v.val := rfl

private lemma norm_hopfDilationHomeomorph {lam : ℝ} (hlam : 1 < lam) (n : ℤ)
    (v : PuncturedNormed V) : ‖(hopfDilationHomeomorph V hlam n v).val‖ = lam ^ n * ‖v.val‖ := by
  rw [hopfDilationHomeomorph_coe_apply, norm_smul,
    Real.norm_of_nonneg (zpow_pos (zero_lt_one.trans hlam) n).le]

/-- The inverse of `hopfDilationHomeomorph V hlam n` is `hopfDilationHomeomorph V hlam (-n)`. -/
@[simp, grind =] theorem hopfDilationHomeomorph_symm {lam : ℝ} (hlam : 1 < lam) (n : ℤ) :
    (hopfDilationHomeomorph V hlam n).symm = hopfDilationHomeomorph V hlam (-n) := by ext v; rfl

/-- The `0`-th Hopf dilation homeomorphism is the identity homeomorphism. -/
@[simp] theorem hopfDilationHomeomorph_zero {lam : ℝ} (hlam : 1 < lam) :
    hopfDilationHomeomorph V hlam 0 = Homeomorph.refl (PuncturedNormed V) := by ext v; simp

/-- Composition law for `hopfDilationHomeomorph`: adding exponents composes dilations. -/
theorem hopfDilationHomeomorph_add {lam : ℝ} (hlam : 1 < lam) (m n : ℤ) :
    hopfDilationHomeomorph V hlam (m + n) =
      (hopfDilationHomeomorph V hlam n).trans (hopfDilationHomeomorph V hlam m) := by
  ext v; simp [smul_smul, zpow_add₀ (zero_lt_one.trans hlam).ne']

variable (V) in
/-- Cyclic dilation homomorphism `Multiplicative ℤ →* (PuncturedNormed V ≃ₜ PuncturedNormed V)`. -/
def hopfDilationHom {lam : ℝ} (hlam : 1 < lam) :
    Multiplicative ℤ →* (PuncturedNormed V ≃ₜ PuncturedNormed V) :=
  ⟨⟨fun m ↦ hopfDilationHomeomorph V hlam m.toAdd, hopfDilationHomeomorph_zero hlam⟩, fun m₁ m₂ ↦ by
    ext v; change (lam ^ (m₁.toAdd + m₂.toAdd)) • v.val = _
    rw [zpow_add₀ (zero_lt_one.trans hlam).ne', ← smul_smul]; rfl⟩

/-- Evaluation of `hopfDilationHom V hlam m`. -/
@[simp, grind =] theorem hopfDilationHom_apply {lam : ℝ} (hlam : 1 < lam) (m : Multiplicative ℤ) :
    hopfDilationHom V hlam m = hopfDilationHomeomorph V hlam m.toAdd := rfl

/-- On a nontrivial real normed space, `hopfDilationHom V hlam` is injective. -/
theorem hopfDilationHom_injective [Nontrivial V] {lam : ℝ} (hlam : 1 < lam) :
    Injective (hopfDilationHom V hlam) := fun _ _ hm ↦ by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (PuncturedNormed V))
  have hnorm := congrArg (fun v : PuncturedNormed V ↦ ‖v.val‖) (DFunLike.congr_fun hm v₀)
  simp only [hopfDilationHom_apply, norm_hopfDilationHomeomorph] at hnorm
  exact Multiplicative.toAdd.injective
    (zpow_right_injective₀ (zero_lt_one.trans hlam) hlam.ne'
      (mul_right_cancel₀ (PuncturedNormed.norm_pos v₀).ne' hnorm))

section ExplicitCarrier
variable (V)
/-- The cyclic dilation subgroup `λ^ℤ ≤ (PuncturedNormed V ≃ₜ PuncturedNormed V)`. -/
def hopfDilationSubgroup {lam : ℝ} (hlam : 1 < lam) :
    Subgroup (PuncturedNormed V ≃ₜ PuncturedNormed V) := (hopfDilationHom V hlam).range

/-- Group isomorphism `Multiplicative ℤ ≃* hopfDilationSubgroup V hlam` when `V` is nontrivial. -/
def hopfDilationSubgroupMulEquiv [Nontrivial V] {lam : ℝ} (hlam : 1 < lam) :
    Multiplicative ℤ ≃* hopfDilationSubgroup V hlam :=
  MonoidHom.ofInjective (hopfDilationHom_injective (V := V) hlam)

/-- Hopf manifold `H_λ(V) = (V \ {0}) / λ^ℤ` for `1 < λ`. -/
def HopfManifold (lam : ℝ) (hlam : 1 < lam) : Type _ :=
  MulAction.orbitRel.Quotient (hopfDilationSubgroup V hlam) (PuncturedNormed V)

/-- Quotient topology on `HopfManifold V lam hlam`. -/
instance instTopologicalSpaceHopfManifold (lam : ℝ) (hlam : 1 < lam) :
    TopologicalSpace (HopfManifold V lam hlam) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient _ _))

/-- Canonical orbit projection `π_λ : PuncturedNormed V → HopfManifold V lam hlam`. -/
def hopfProj {lam : ℝ} (hlam : 1 < lam) : PuncturedNormed V → HopfManifold V lam hlam :=
  Quotient.mk (MulAction.orbitRel (hopfDilationSubgroup V hlam) (PuncturedNormed V))

end ExplicitCarrier

/-- Coercion of `hopfDilationSubgroupMulEquiv V hlam m` to a self-homeomorphism of
`PuncturedNormed V`. -/
@[simp, grind =]
theorem hopfDilationSubgroupMulEquiv_coe_apply [Nontrivial V] {lam : ℝ} (hlam : 1 < lam)
    (m : Multiplicative ℤ) :
    (hopfDilationSubgroupMulEquiv V hlam m : PuncturedNormed V ≃ₜ PuncturedNormed V) =
      hopfDilationHomeomorph V hlam m.toAdd := rfl

/-- Commutativity of `hopfDilationSubgroup V hlam`. -/
instance instIsMulCommutativeHopfDilationSubgroup {lam : ℝ} (hlam : 1 < lam) :
    IsMulCommutative (hopfDilationSubgroup V hlam) :=
  ⟨⟨fun ⟨_, m₁, hm₁⟩ ⟨_, m₂, hm₂⟩ ↦ Subtype.ext <| by
    subst hm₁ hm₂; rw [Subgroup.coe_mul, Subgroup.coe_mul, ← map_mul, ← map_mul, mul_comm]⟩⟩

/-- The Hopf orbit projection `hopfProj V hlam` is surjective. -/
theorem hopfProj_surjective {lam : ℝ} (hlam : 1 < lam) : Surjective (hopfProj V hlam) :=
  Quotient.mk_surjective

/-- The Hopf orbit projection `hopfProj V hlam` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hopfProj {lam : ℝ} (hlam : 1 < lam) : Continuous (hopfProj V hlam) :=
  continuous_quotient_mk'

/-- The Hopf orbit projection is invariant under `hopfDilationHomeomorph`. -/
@[simp, grind =]
theorem hopfProj_dilation {lam : ℝ} (hlam : 1 < lam) (n : ℤ) (v : PuncturedNormed V) :
    hopfProj V hlam (hopfDilationHomeomorph V hlam n v) = hopfProj V hlam v :=
  Quotient.sound ⟨⟨hopfDilationHomeomorph V hlam n, Multiplicative.ofAdd n, rfl⟩, rfl⟩

/-- Orbit-fiber criterion `hopfProj V hlam v = hopfProj V hlam w ↔ ∃ n : ℤ, v.1 = (λ^n) • w.1`. -/
@[simp, grind =] theorem hopfProj_eq_iff {lam : ℝ} (hlam : 1 < lam) {v w : PuncturedNormed V} :
    hopfProj V hlam v = hopfProj V hlam w ↔ ∃ n : ℤ, v.val = (lam ^ n) • w.val := by
  erw [Quotient.eq]; change (∃ g : hopfDilationSubgroup V hlam, g • w = v) ↔ _
  exact ⟨fun ⟨⟨_, m, rfl⟩, hgw⟩ ↦ ⟨m.toAdd, (congrArg Subtype.val hgw).symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨⟨hopfDilationHomeomorph V hlam n, .ofAdd n, rfl⟩, Subtype.ext hn.symm⟩⟩

end PuncturedNormed

/-! ### 3. Fundamental Spherical Shell, Quotient Covering Map, and Similarity Atlas -/

section FundamentalShellNormedGroup

variable {V : Type*} [NormedAddCommGroup V]
/-- Floor-logarithm exponent `k = ⌊log_λ ‖v‖⌋` for `v : PuncturedNormed V`. -/
def hopfExponent (lam : ℝ) (v : PuncturedNormed V) : ℤ := ⌊Real.logb lam ‖v.val‖⌋

variable (V) in
/-- The half-open fundamental spherical shell `A_λ(V) = {w ∈ V^\times | 1 ≤ ‖w‖ < λ}`. -/
def hopfFundamentalShell (lam : ℝ) : Set (PuncturedNormed V) :=
  {w | 1 ≤ ‖w.val‖ ∧ ‖w.val‖ < lam}

/-- Membership criterion for `hopfFundamentalShell V lam`. -/
@[simp, grind =] theorem mem_hopfFundamentalShell_iff {lam : ℝ} {w : PuncturedNormed V} :
    w ∈ hopfFundamentalShell V lam ↔ 1 ≤ ‖w.val‖ ∧ ‖w.val‖ < lam := Iff.rfl

/-- For `1 < λ`, `k = hopfExponent lam v` satisfies `λ^k ≤ ‖v‖ < λ^(k + 1)`. -/
theorem hopfExponent_spec {lam : ℝ} (hlam : 1 < lam) (v : PuncturedNormed V) :
    lam ^ hopfExponent lam v ≤ ‖v.val‖ ∧ ‖v.val‖ < lam ^ (hopfExponent lam v + 1) := by
  have hlam0 := zero_lt_one.trans hlam
  have hv0 := PuncturedNormed.norm_pos v
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_logb hlam0 hlam.ne' hv0]
    exact Real.rpow_le_rpow_of_exponent_le hlam.le (Int.floor_le _)
  · rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one, ← Real.rpow_logb hlam0 hlam.ne' hv0]
    exact Real.rpow_lt_rpow_of_exponent_lt hlam (Int.lt_floor_add_one _)

/-- Uniqueness of the integer exponent `k` with `λ^k ≤ ‖v‖ < λ^(k + 1)`. -/
theorem eq_hopfExponent_of_bounds {lam : ℝ} (hlam : 1 < lam) {v : PuncturedNormed V} {k : ℤ}
    (h₁ : lam ^ k ≤ ‖v.val‖) (h₂ : ‖v.val‖ < lam ^ (k + 1)) : k = hopfExponent lam v := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hv0 : 0 < ‖v.val‖ := PuncturedNormed.norm_pos v
  symm
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · rwa [← Real.rpow_le_rpow_left_iff hlam, Real.rpow_intCast, Real.rpow_logb hlam0 hlam.ne' hv0]
  · rwa [← Real.rpow_lt_rpow_left_iff hlam, Real.rpow_logb hlam0 hlam.ne' hv0,
      ← Int.cast_one, ← Int.cast_add, Real.rpow_intCast]

/-- Every `v ∈ V \ {0}` lies in a unique radial shell `λ^k ≤ ‖v‖ < λ^(k + 1)`. -/
theorem existsUnique_zpow_le_norm_lt {lam : ℝ} (hlam : 1 < lam) (v : PuncturedNormed V) :
    ∃! k : ℤ, lam ^ k ≤ ‖v.val‖ ∧ ‖v.val‖ < lam ^ (k + 1) :=
  ⟨hopfExponent lam v, hopfExponent_spec hlam v,
    fun _ hk ↦ eq_hopfExponent_of_bounds hlam hk.1 hk.2⟩

/-- Open shell `W_v = {w ∈ V^\times | λ^(-1/2) ‖v‖ < ‖w‖ < λ^(1/2) ‖v‖}` around `v`. -/
def hopfOpenShell (lam : ℝ) (v : PuncturedNormed V) : Set (PuncturedNormed V) :=
  {w | lam ^ (-(1 / 2 : ℝ)) * ‖v.val‖ < ‖w.val‖ ∧ ‖w.val‖ < lam ^ (1 / 2 : ℝ) * ‖v.val‖}

/-- Membership criterion for `hopfOpenShell lam v`. -/
@[simp, grind =] theorem mem_hopfOpenShell_iff {lam : ℝ} {v w : PuncturedNormed V} :
    w ∈ hopfOpenShell lam v ↔
      lam ^ (-(1 / 2 : ℝ)) * ‖v.val‖ < ‖w.val‖ ∧ ‖w.val‖ < lam ^ (1 / 2 : ℝ) * ‖v.val‖ := Iff.rfl

/-- `hopfOpenShell lam v` is open in `PuncturedNormed V`. -/
theorem isOpen_hopfOpenShell (lam : ℝ) (v : PuncturedNormed V) : IsOpen (hopfOpenShell lam v) :=
  (isOpen_lt continuous_const continuous_subtypeVal.norm).inter
    (isOpen_lt continuous_subtypeVal.norm continuous_const)

/-- For `1 < λ`, every `v : PuncturedNormed V` belongs to its open shell `hopfOpenShell lam v`. -/
theorem self_mem_hopfOpenShell {lam : ℝ} (hlam : 1 < lam) (v : PuncturedNormed V) :
    v ∈ hopfOpenShell lam v := by
  have hv0 : 0 < ‖v.val‖ := PuncturedNormed.norm_pos v
  refine ⟨?_, ?_⟩
  · simpa using mul_lt_mul_of_pos_right
      (Real.rpow_lt_one_of_one_lt_of_neg hlam (by norm_num)) hv0
  · simpa using mul_lt_mul_of_pos_right (Real.one_lt_rpow hlam (by norm_num)) hv0

end FundamentalShellNormedGroup

section CoveringAndAtlas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- `λ^(-k) • v ∈ hopfFundamentalShell V lam` iff `k = hopfExponent lam v`. -/
theorem mem_hopfFundamentalShell_iff_eq_hopfExponent {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed V) (k : ℤ) :
    hopfDilationHomeomorph V hlam (-k) v ∈ hopfFundamentalShell V lam ↔
      k = hopfExponent lam v := by
  have hlam0 := zero_lt_one.trans hlam
  have hpow := zpow_pos hlam0 k
  rw [mem_hopfFundamentalShell_iff, norm_hopfDilationHomeomorph, zpow_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ eq_hopfExponent_of_bounds hlam ?_ ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left h1 hpow.le
    rwa [mul_one, mul_inv_cancel_left₀ hpow.ne'] at h
  · have h := mul_lt_mul_of_pos_left h2 hpow
    rwa [mul_inv_cancel_left₀ hpow.ne', ← zpow_add_one₀ hlam0.ne'] at h
  · rintro rfl; obtain ⟨h1, h2⟩ := hopfExponent_spec hlam v
    rw [zpow_add_one₀ hlam0.ne'] at h2
    exact ⟨by simpa [inv_mul_cancel₀ hpow.ne'] using
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpow.le),
      (mul_lt_mul_of_pos_left h2 (inv_pos.mpr hpow)).trans_eq
        (inv_mul_cancel_left₀ hpow.ne' lam)⟩

/-- Nonzero `ℤ`-translates of `hopfOpenShell lam v` are disjoint from `hopfOpenShell lam v`. -/
theorem eq_zero_of_hopfOpenShell_inter {lam : ℝ} (hlam : 1 < lam) {v u : PuncturedNormed V}
    {n : ℤ} (hu : u ∈ hopfOpenShell lam v)
    (hnu : hopfDilationHomeomorph V hlam n u ∈ hopfOpenShell lam v) : n = 0 := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hv0 : 0 < ‖v.val‖ := PuncturedNormed.norm_pos v
  have hpow : 0 < lam ^ n := zpow_pos hlam0 n
  have hnorm := norm_hopfDilationHomeomorph hlam n u
  have hupper : lam ^ ((n : ℝ) - 1 / 2) * ‖v.val‖ < lam ^ (1 / 2 : ℝ) * ‖v.val‖ := by
    rw [sub_eq_add_neg, Real.rpow_add hlam0, Real.rpow_intCast, mul_assoc]
    exact (mul_lt_mul_of_pos_left hu.1 hpow).trans (hnorm ▸ hnu.2)
  have hlower : lam ^ (-(1 / 2 : ℝ)) * ‖v.val‖ < lam ^ ((n : ℝ) + 1 / 2) * ‖v.val‖ := by
    rw [Real.rpow_add hlam0, Real.rpow_intCast, mul_assoc]
    exact (hnorm ▸ hnu.1).trans (mul_lt_mul_of_pos_left hu.2 hpow)
  have hn_lt := (Real.rpow_lt_rpow_left_iff hlam).mp (lt_of_mul_lt_mul_right hupper hv0.le)
  have hn_gt := (Real.rpow_lt_rpow_left_iff hlam).mp (lt_of_mul_lt_mul_right hlower hv0.le)
  have hlt1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  have hgt1 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
  omega

/-- `hopfProj V hlam` is a quotient covering map for `hopfDilationSubgroup V hlam`. -/
theorem isQuotientCoveringMap_hopfProj {lam : ℝ} (hlam : 1 < lam) :
    IsQuotientCoveringMap (hopfProj V hlam) (hopfDilationSubgroup V hlam) := by
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun v ↦
    ⟨hopfOpenShell lam v, (isOpen_hopfOpenShell lam v).mem_nhds (self_mem_hopfOpenShell hlam v), ?_⟩
  rintro ⟨_, m, rfl⟩ ⟨w, ⟨u, hu, hmu⟩, hw⟩
  have hmu' : hopfDilationHomeomorph V hlam m.toAdd u = w := hmu
  have hn0 : m.toAdd = 0 := eq_zero_of_hopfOpenShell_inter hlam hu (hmu'.symm ▸ hw)
  apply Subtype.ext
  change hopfDilationHomeomorph V hlam m.toAdd = Homeomorph.refl (PuncturedNormed V)
  rw [hn0, hopfDilationHomeomorph_zero]

/-- The Hopf orbit projection `hopfProj V hlam` is a covering map. -/
theorem isCoveringMap_hopfProj {lam : ℝ} (hlam : 1 < lam) : IsCoveringMap (hopfProj V hlam) :=
  (isQuotientCoveringMap_hopfProj (V := V) hlam).isCoveringMap

/-- The Hopf orbit projection `hopfProj V hlam` is a local homeomorphism. -/
theorem isLocalHomeomorph_hopfProj {lam : ℝ} (hlam : 1 < lam) :
    IsLocalHomeomorph (hopfProj V hlam) :=
  (isQuotientCoveringMap_hopfProj (V := V) hlam).isLocalHomeomorph

private theorem hasGroupoid_smulGroupoid_of_puncturedDeck {W : Type*} [NormedAddCommGroup W]
    {G : Type*} [Group G] [MulAction G W] [ContinuousConstSMul G W] {M : Type*} [TopologicalSpace M]
    {f : PuncturedNormed W → M} (hf : IsLocalHomeomorph f) {s : M → PuncturedNormed W}
    (hs : RightInverse s f) (hdeck : ∀ z w : PuncturedNormed W, f z = f w →
      ∃ g : G, g • z.val = w.val ∧ ∀ y : PuncturedNormed W,
        ∃ u : PuncturedNormed W, u.val = g • y.val ∧ f u = f y) :
    let := hf.chartedSpaceOfRightInverse (H := W) hs
    HasGroupoid M (smulGroupoid G W) := by
  let _ := hf.chartedSpaceOfRightInverse (H := W) hs
  refine hasGroupoid_smulGroupoid_iff.2 fun _ ⟨p, hp⟩ _ ⟨q, hq⟩ x hx ↦ ?_
  subst hp hq
  set L1 := hf.localInverseAt (s p); set L2 := hf.localInverseAt (s q)
  obtain ⟨z, rfl⟩ : x ∈ Set.range (Subtype.val : PuncturedNormed W → W) := by
    simpa only [PuncturedNormed.chartAt_target] using hx.1.1
  have hzE1 := PuncturedNormed.chartAt_symm_apply (s p) z
  have hL1 := congrFun (hf.localInverseAt_symm (s p))
  have hL2 := congrFun (hf.localInverseAt_symm (s q))
  have hfzL2 : f z ∈ L2.source := by
    have h1 : L1.symm ((chartAt W (s p)).symm z.val) ∈ L2.source := hx.2.1; rwa [hzE1, hL1] at h1
  obtain ⟨g, hgz, hfg⟩ := hdeck z (L2 (f z)) (hf.apply_localInverseAt_of_mem hfzL2).symm
  have hU1 := PuncturedNormed.isOpenEmbedding_val.isOpenMap _ L1.open_target
  have hU2 := PuncturedNormed.isOpenEmbedding_val.isOpenMap _ L2.open_target
  refine ⟨g, ?_⟩
  filter_upwards [hU1.mem_nhds ⟨z, hzE1 ▸ hx.1.2, rfl⟩,
    (continuous_const_smul g).continuousAt.preimage_mem_nhds
      (hU2.mem_nhds ⟨L2 (f z), L2.map_source hfzL2, hgz.symm⟩)] with y' hy1 hy2
  obtain ⟨y, _, rfl⟩ := hy1; obtain ⟨u', hu', heq⟩ := hy2; obtain ⟨u, hu_val, hfu⟩ := hfg y
  have hL2u : L2 (f u) = u := hL2 u ▸ L2.right_inv (Subtype.ext (hu_val.trans heq.symm) ▸ hu')
  change chartAt W (s q) (L2 (L1.symm ((chartAt W (s p)).symm y.val))) = g • y.val
  rw [PuncturedNormed.chartAt_symm_apply, hL1, ← hfu, hL2u]; exact hu_val
variable (V)
/-- Canonical `V`-charted space structure on `HopfManifold V lam hlam`. -/
instance instChartedSpaceHopfManifold (lam : ℝ) (hlam : 1 < lam) :
    ChartedSpace V (HopfManifold V lam hlam) :=
  (isLocalHomeomorph_hopfProj (V := V) hlam).chartedSpace (hopfProj_surjective (V := V) hlam)

/-- `(posHomothetySubgroup V, V)`-manifold structure on `HopfManifold V lam hlam`. -/
instance instHasGroupoidHopfManifoldPosHomothety (lam : ℝ) (hlam : 1 < lam) :
    HasGroupoid (HopfManifold V lam hlam) (smulGroupoid (posHomothetySubgroup V) V) := by
  refine hasGroupoid_smulGroupoid_of_puncturedDeck (isLocalHomeomorph_hopfProj (V := V) hlam)
    (hopfProj_surjective (V := V) hlam).hasRightInverse.choose_spec fun z w hzw ↦ ?_
  obtain ⟨n, hn⟩ := (hopfProj_eq_iff hlam).mp hzw.symm
  have hpow := zpow_pos (zero_lt_one.trans hlam) n
  exact ⟨⟨SimilarityEquiv.dilation hpow, dilation_mem_posHomothetySubgroup hpow⟩,
    by simpa [MulAction.subgroup_smul_def] using hn.symm, fun y ↦
    ⟨hopfDilationHomeomorph V hlam n y, by simp [MulAction.subgroup_smul_def],
      hopfProj_dilation hlam n y⟩⟩

/-- `(SimilarityEquiv V, V)`-manifold structure on `HopfManifold V lam hlam`. -/
instance instHasGroupoidHopfManifoldSimilarity (lam : ℝ) (hlam : 1 < lam) :
    HasGroupoid (HopfManifold V lam hlam) (smulGroupoid (SimilarityEquiv V) V) :=
  hasGroupoid_of_le (instHasGroupoidHopfManifoldPosHomothety V lam hlam)
    (smulGroupoid_le fun g ↦ ⟨g.val, fun _ ↦ rfl⟩)

end CoveringAndAtlas

/-! ### 4. Polar Product Homeomorphism, Connectedness, and Compactness Criterion -/

section PolarAndTopology

private lemma inv_norm_smul_mem_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : V} (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Polar homeomorphism `S(V) × ℝ ≃ₜ PuncturedNormed V`, `(u, t) ↦ λ^t • u`. -/
def hopfPolarHomeomorph {lam : ℝ} (hlam : 1 < lam) :
    sphere (0 : V) 1 × ℝ ≃ₜ PuncturedNormed V where
  toFun p := ⟨(lam ^ p.2) • p.1.val, smul_ne_zero
    (Real.rpow_pos_of_pos (zero_lt_one.trans hlam) p.2).ne' (ne_zero_of_mem_unit_sphere p.1)⟩
  invFun v := (⟨‖v.val‖⁻¹ • v.val, by exact inv_norm_smul_mem_sphere v.property⟩, Real.logb lam
      ‖v.val‖)
  left_inv p := by
    have hlam0 := zero_lt_one.trans hlam; have hpow := Real.rpow_pos_of_pos hlam0 p.2
    have hnorm : ‖(lam ^ p.2) • p.1.val‖ = lam ^ p.2 := by
      rw [norm_smul, Real.norm_of_nonneg hpow.le, mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    ext
    · simp only [hnorm]; rw [smul_smul, inv_mul_cancel₀ hpow.ne', one_smul]
    · simp only [hnorm]; exact Real.logb_rpow hlam0 hlam.ne'
  right_inv v := Subtype.ext <| by
    have hv := PuncturedNormed.norm_pos v
    dsimp; rw [Real.rpow_logb (zero_lt_one.trans hlam) hlam.ne' hv, smul_smul,
      mul_inv_cancel₀ hv.ne', one_smul]
  continuous_toFun :=
    ((continuous_const.rpow continuous_snd (fun _ ↦ Or.inl (zero_lt_one.trans hlam).ne')).smul
      (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
  continuous_invFun := by
    refine (((continuous_subtypeVal.norm.inv₀ fun v ↦ PuncturedNormed.norm_ne_zero v).smul
      continuous_subtypeVal).subtype_mk _).prodMk ?_
    simp_rw [Real.logb]
    exact (continuous_subtypeVal.norm.log fun v ↦ PuncturedNormed.norm_ne_zero v).div_const _

variable {V}
/-- Coercion of `hopfPolarHomeomorph V hlam (u, t)` to `V` is `(lam ^ t) • u.1`. -/
@[simp, grind =]
theorem hopfPolarHomeomorph_coe_apply {lam : ℝ} (hlam : 1 < lam) (u : sphere (0 : V) 1) (t : ℝ) :
    (hopfPolarHomeomorph V hlam (u, t)).val = (lam ^ t) • u.val := rfl

/-- The unit-sphere coordinate of `(hopfPolarHomeomorph V hlam).symm v` is `‖v.1‖⁻¹ • v.1`. -/
@[simp, grind =]
theorem hopfPolarHomeomorph_symm_fst_coe {lam : ℝ} (hlam : 1 < lam) (v : PuncturedNormed V) :
    ((hopfPolarHomeomorph V hlam).symm v).1.val = ‖v.val‖⁻¹ • v.val := rfl

/-- The logarithmic radial coordinate of `(hopfPolarHomeomorph V hlam).symm v` is
`Real.logb lam ‖v.1‖`. -/
@[simp, grind =]
theorem hopfPolarHomeomorph_symm_snd {lam : ℝ} (hlam : 1 < lam) (v : PuncturedNormed V) :
    ((hopfPolarHomeomorph V hlam).symm v).2 = Real.logb lam ‖v.val‖ := rfl

/-- `ℤ`-equivariance `hopfPolarHomeomorph V hlam (u, t + n) = λ^n • hopfPolarHomeomorph(u, t)`. -/
theorem hopfPolarHomeomorph_add_intCast {lam : ℝ} (hlam : 1 < lam) (u : sphere (0 : V) 1)
    (t : ℝ) (n : ℤ) :
    hopfPolarHomeomorph V hlam (u, t + (n : ℝ)) =
      hopfDilationHomeomorph V hlam n (hopfPolarHomeomorph V hlam (u, t)) := by
  ext
  change (lam ^ (t + (n : ℝ))) • u.val = (lam ^ n) • ((lam ^ t) • u.val)
  rw [Real.rpow_add (zero_lt_one.trans hlam), mul_comm (lam ^ t), Real.rpow_intCast, smul_smul]

variable (V) in
/-- Polar product homeomorphism `HopfManifold V lam hlam ≃ₜ S(V) × AddCircle (1 : ℝ)`. -/
def hopfProdAddCircleHomeomorph {lam : ℝ} (hlam : 1 < lam) :
    HopfManifold V lam hlam ≃ₜ sphere (0 : V) 1 × AddCircle (1 : ℝ) where
  toFun := Quotient.lift (fun v ↦ Prod.map id QuotientAddGroup.mk
      ((hopfPolarHomeomorph V hlam).symm v)) fun v₁ v₂ ⟨⟨_, ⟨m, rfl⟩⟩, hv⟩ ↦ by
    subst hv; have hlam0 := zero_lt_one.trans hlam; have hv2 := PuncturedNormed.norm_pos v₂
    have hpow := zpow_pos hlam0 m.toAdd
    ext
    · change ‖(lam ^ m.toAdd) • v₂.val‖⁻¹ • ((lam ^ m.toAdd) • v₂.val) = ‖v₂.val‖⁻¹ • v₂.val
      rw [smul_smul, norm_smul, Real.norm_of_nonneg hpow.le]
      congr 1; field_simp
    · change (Real.logb lam ‖(lam ^ m.toAdd) • v₂.val‖ : AddCircle (1 : ℝ)) =
        (Real.logb lam ‖v₂.val‖ : AddCircle (1 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg hpow.le, Real.logb_mul hpow.ne' hv2.ne',
        ← Real.rpow_intCast lam m.toAdd, Real.logb_rpow hlam0 hlam.ne', add_comm,
        QuotientAddGroup.eq]
      simp [AddSubgroup.mem_zmultiples_iff]
  invFun p := Quotient.liftOn p.2 (fun t ↦ hopfProj V hlam (hopfPolarHomeomorph V hlam (p.1, t)))
    fun t₁ t₂ ht ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp ht)
      have hk' : (k : ℝ) = -t₁ + t₂ := by simpa [zsmul_one] using hk
      have ht1 : t₁ = t₂ + ((-k : ℤ) : ℝ) := by push_cast; linarith
      rw [ht1, hopfPolarHomeomorph_add_intCast, hopfProj_dilation]
  left_inv q := Quotient.inductionOn q fun v ↦
    congrArg (hopfProj V hlam) ((hopfPolarHomeomorph V hlam).apply_symm_apply v)
  right_inv := fun ⟨u, z⟩ ↦ Quotient.inductionOn z fun t ↦ by
    change Prod.map id QuotientAddGroup.mk
      ((hopfPolarHomeomorph V hlam).symm (hopfPolarHomeomorph V hlam (u, t))) = (u, _)
    rw [Homeomorph.symm_apply_apply]; rfl
  continuous_toFun := ((continuous_id.prodMap (AddCircle.continuous_mk' 1)).comp
    (hopfPolarHomeomorph V hlam).symm.continuous).quotient_lift _
  continuous_invFun := by
    have hq : IsOpenQuotientMap (Prod.map (id : sphere (0 : V) 1 → sphere (0 : V) 1)
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) :=
      .prodMap .id QuotientAddGroup.isOpenQuotientMap_mk
    exact hq.isQuotientMap.continuous_iff.mpr
      ((continuous_hopfProj hlam).comp (hopfPolarHomeomorph V hlam).continuous)

/-- The unit-sphere coordinate of `hopfProdAddCircleHomeomorph V hlam (hopfProj V hlam v)`. -/
@[simp, grind =] theorem hopfProdAddCircleHomeomorph_proj_fst_coe {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed V) :
    ((hopfProdAddCircleHomeomorph V hlam (hopfProj V hlam v)).1 : V) = ‖v.val‖⁻¹ • v.val := rfl

/-- The circle coordinate of `hopfProdAddCircleHomeomorph V hlam (hopfProj V hlam v)`. -/
@[simp, grind =] theorem hopfProdAddCircleHomeomorph_proj_snd {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed V) :
    (hopfProdAddCircleHomeomorph V hlam (hopfProj V hlam v)).2 =
      (Real.logb lam ‖v.val‖ : AddCircle (1 : ℝ)) := rfl

/-- Evaluating `(hopfProdAddCircleHomeomorph V hlam).symm` on `(u, t)`. -/
@[simp, grind =] theorem hopfProdAddCircleHomeomorph_symm_mk {lam : ℝ} (hlam : 1 < lam)
    (u : sphere (0 : V) 1) (t : ℝ) :
    (hopfProdAddCircleHomeomorph V hlam).symm (u, (t : AddCircle (1 : ℝ))) =
      hopfProj V hlam (hopfPolarHomeomorph V hlam (u, t)) := rfl

variable (V) in
/-- Every Hopf manifold `HopfManifold V lam hlam` is Hausdorff (`T2Space`). -/
instance instT2SpaceHopfManifold (lam : ℝ) (hlam : 1 < lam) :
    T2Space (HopfManifold V lam hlam) :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (hopfProdAddCircleHomeomorph V hlam).symm.t2Space

variable (V) in
/-- When `V` is nontrivial, `HopfManifold V lam hlam` is nontrivial. -/
instance instNontrivialHopfManifold [Nontrivial V] (lam : ℝ) (hlam : 1 < lam) :
    Nontrivial (HopfManifold V lam hlam) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let u₀ : sphere (0 : V) 1 := ⟨‖v‖⁻¹ • v, inv_norm_smul_mem_sphere hv⟩
  exact ⟨⟨(hopfProdAddCircleHomeomorph V hlam).symm (u₀, ((1 / 2 : ℝ) : AddCircle (1 : ℝ))),
    (hopfProdAddCircleHomeomorph V hlam).symm (u₀, 0), fun h ↦
    AddCircle.coe_half_period_ne_zero one_ne_zero
      (congrArg Prod.snd ((hopfProdAddCircleHomeomorph V hlam).symm.injective h))⟩⟩

/-- `HopfManifold V lam hlam` is path-connected when `1 < Module.rank ℝ V`. -/
theorem pathConnectedSpace_hopfManifold {lam : ℝ} (hlam : 1 < lam)
    (hrank : 1 < Module.rank ℝ V) : PathConnectedSpace (HopfManifold V lam hlam) := by
  have : PathConnectedSpace (sphere (0 : V) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  exact (hopfProdAddCircleHomeomorph V hlam).symm.surjective.pathConnectedSpace
    (hopfProdAddCircleHomeomorph V hlam).symm.continuous

/-- `HopfManifold V lam hlam` is connected when `1 < Module.rank ℝ V`. -/
theorem connectedSpace_hopfManifold {lam : ℝ} (hlam : 1 < lam)
    (hrank : 1 < Module.rank ℝ V) : ConnectedSpace (HopfManifold V lam hlam) :=
  let _ := pathConnectedSpace_hopfManifold hlam hrank; inferInstance

/-- Homeomorphism `sphere (0 : ℝ) 1 ≃ₜ Bool` (`false ↦ -1`, `true ↦ 1`). -/
def sphereRealHomeomorphBool : sphere (0 : ℝ) 1 ≃ₜ Bool where
  toFun u := decide (0 < u.val)
  invFun b := cond b ⟨1, by simp⟩ ⟨-1, by simp⟩
  left_inv u := Subtype.ext <| by
    change (cond (decide ((0 : ℝ) < u.val)) (⟨1, by simp⟩ : sphere
        (0 : ℝ) 1) ⟨-1, by simp⟩).val = u.val
    rcases (abs_eq (zero_le_one' ℝ)).mp
        (Real.norm_eq_abs u.val ▸ mem_sphere_zero_iff_norm.mp u.property) with hu | hu
    · rw [decide_eq_true_eq.mpr (hu.symm ▸ one_pos), Bool.cond_true, hu]
    · rw [decide_eq_false_iff_not.mpr (by linarith), Bool.cond_false, hu]
  right_inv b := by
    cases b; exacts [decide_eq_false_iff_not.mpr (by norm_num), decide_eq_true_eq.mpr one_pos]
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    rcases lt_trichotomy 0 u.val with hpos | hzero | hneg
    · refine ContinuousAt.congr (f := fun _ : sphere (0 : ℝ) 1 ↦ true) continuousAt_const ?_
      filter_upwards [(isOpen_lt continuous_const continuous_subtypeVal).mem_nhds hpos] with w hw
      exact (decide_eq_true_eq.mpr hw).symm
    · exact (ne_zero_of_mem_unit_sphere u hzero.symm).elim
    · refine ContinuousAt.congr (f := fun _ : sphere (0 : ℝ) 1 ↦ false) continuousAt_const ?_
      filter_upwards [(isOpen_lt continuous_subtypeVal continuous_const).mem_nhds hneg] with w hw
      exact (decide_eq_false_iff_not.mpr hw.not_gt).symm
  continuous_invFun := continuous_of_discreteTopology

/-- `sphereRealHomeomorphBool.symm` sends `true` to `1`. -/
@[simp, grind =]
theorem sphereRealHomeomorphBool_symm_true : (sphereRealHomeomorphBool.symm true : ℝ) = 1 := rfl

/-- `sphereRealHomeomorphBool.symm` sends `false` to `-1`. -/
@[simp, grind =]
theorem sphereRealHomeomorphBool_symm_false : (sphereRealHomeomorphBool.symm false : ℝ) = -1 := rfl

/-- Two-component decomposition `HopfManifold ℝ lam hlam ≃ₜ Bool × AddCircle (1 : ℝ)`. -/
def hopfRealEquivBoolProdAddCircle {lam : ℝ} (hlam : 1 < lam) :
    HopfManifold ℝ lam hlam ≃ₜ Bool × AddCircle (1 : ℝ) :=
  (hopfProdAddCircleHomeomorph ℝ hlam).trans
    (sphereRealHomeomorphBool.prodCongr (Homeomorph.refl (AddCircle (1 : ℝ))))

/-- `HopfManifold ℝ lam hlam` is disconnected. -/
theorem not_connectedSpace_hopfManifold_real {lam : ℝ} (hlam : 1 < lam) :
    ¬ ConnectedSpace (HopfManifold ℝ lam hlam) := fun _ ↦ by
  let f : HopfManifold ℝ lam hlam → Bool := Prod.fst ∘ hopfRealEquivBoolProdAddCircle hlam
  have hf_surj : Surjective f :=
    Prod.fst_surjective.comp (hopfRealEquivBoolProdAddCircle hlam).surjective
  have hpre : IsPreconnected (Set.univ : Set Bool) := by
    rw [← hf_surj.range_eq, ← image_univ]
    exact isPreconnected_univ.image f
      (continuous_fst.comp (hopfRealEquivBoolProdAddCircle hlam).continuous).continuousOn
  obtain ⟨_, -, hb_true, hb_false⟩ :=
    hpre {true} {false} (isOpen_discrete _) (isOpen_discrete _) (fun x _ ↦ by cases x <;> simp)
      ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
  exact Bool.false_ne_true (hb_false.symm.trans hb_true)

/-- The unit sphere `sphere (0 : V) 1` is compact iff `FiniteDimensional ℝ V` (Riesz). -/
theorem compactSpace_sphere_iff_finiteDimensional :
    CompactSpace (sphere (0 : V) 1) ↔ FiniteDimensional ℝ V := by
  refine ⟨fun _ ↦ FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos ?_, fun _ ↦
    let _ : ProperSpace V := FiniteDimensional.proper ℝ V
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)⟩
  cases subsingleton_or_nontrivial V with
  | inl _ => exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  | inr _ =>
    have himg : closedBall (0 : V) 1 =
        (fun p : Set.Icc (0 : ℝ) 1 × sphere (0 : V) 1 ↦ (p.1 : ℝ) • p.2.val) '' Set.univ := by
      ext x
      simp only [mem_closedBall_zero_iff, image_univ, mem_range, Prod.exists, Subtype.exists]
      refine ⟨fun hx ↦ ?_, fun ⟨r, ⟨hr0, hr1⟩, u, hu, hru⟩ ↦ ?_⟩
      · by_cases hx0 : x = 0
        · obtain ⟨v, hv⟩ := exists_ne (0 : V)
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, ‖v‖⁻¹ • v, inv_norm_smul_mem_sphere hv, by simp [hx0]⟩
        · exact ⟨‖x‖, ⟨norm_nonneg x, hx⟩, ‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx0,
            by rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx0).ne', one_smul]⟩
      · subst hru; rwa [norm_smul, Real.norm_of_nonneg hr0, mem_sphere_zero_iff_norm.mp hu, mul_one]
    rw [himg]
    exact isCompact_univ.image ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))

/-- `HopfManifold V lam hlam` is compact iff `sphere (0 : V) 1` is compact. -/
theorem compactSpace_hopfManifold_iff_sphere {lam : ℝ} (hlam : 1 < lam) :
    CompactSpace (HopfManifold V lam hlam) ↔ CompactSpace (sphere (0 : V) 1) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨fun _ ↦ ?_, fun _ ↦ (hopfProdAddCircleHomeomorph V hlam).symm.compactSpace⟩
  have _ : CompactSpace (sphere (0 : V) 1 × AddCircle (1 : ℝ)) :=
    (hopfProdAddCircleHomeomorph V hlam).compactSpace
  exact (Prod.fst_surjective (α := sphere (0 : V) 1) (β := AddCircle (1 : ℝ))).compactSpace
    continuous_fst

/-- `HopfManifold V lam hlam` is compact iff `FiniteDimensional ℝ V`. -/
theorem compactSpace_hopfManifold_iff_finiteDimensional {lam : ℝ} (hlam : 1 < lam) :
    CompactSpace (HopfManifold V lam hlam) ↔ FiniteDimensional ℝ V :=
  (compactSpace_hopfManifold_iff_sphere hlam).trans compactSpace_sphere_iff_finiteDimensional

/-- Every finite-dimensional real normed space has a compact Hopf manifold. -/
instance instCompactSpaceHopfManifold [FiniteDimensional ℝ V] (lam : ℝ) (hlam : 1 < lam) :
    CompactSpace (HopfManifold V lam hlam) :=
  (compactSpace_hopfManifold_iff_finiteDimensional hlam).mpr inferInstance

/-- Euclidean specialization `HopfManifold (EuclideanSpace ℝ (Fin d)) lam hlam ≃ₜ S^{d-1} × S¹`. -/
def hopfEuclideanHomeomorph (d : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    HopfManifold (EuclideanSpace ℝ (Fin d)) lam hlam ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Circle :=
  (hopfProdAddCircleHomeomorph (EuclideanSpace ℝ (Fin d)) hlam).trans
    ((Homeomorph.refl _).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

/-- The unit-sphere coordinate of `hopfEuclideanHomeomorph d hlam (hopfProj _ hlam v)`. -/
@[simp, grind =] theorem hopfEuclideanHomeomorph_proj_fst_coe (d : ℕ) {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed (EuclideanSpace ℝ (Fin d))) :
    ((hopfEuclideanHomeomorph d hlam (hopfProj _ hlam v)).1 : EuclideanSpace ℝ (Fin d)) =
      ‖v.val‖⁻¹ • v.val := rfl

/-- The circle coordinate of `hopfEuclideanHomeomorph d hlam (hopfProj _ hlam v)`. -/
@[simp, grind =] theorem hopfEuclideanHomeomorph_proj_snd (d : ℕ) {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed (EuclideanSpace ℝ (Fin d))) :
    (hopfEuclideanHomeomorph d hlam (hopfProj _ hlam v)).2 =
      AddCircle.toCircle (Real.logb lam ‖v.val‖ : AddCircle (1 : ℝ)) := by
  simp [hopfEuclideanHomeomorph, AddCircle.homeomorphCircle_apply]

end PolarAndTopology

/-! ### 5. Universal Cover and Ehresmann–Thurston Incompleteness in Dimension `≥ 3` -/

section DevelopingNormedGroup

variable {W : Type*} [NormedAddCommGroup W]
variable (W) in
/-- The open-inclusion developing map `D : PuncturedNormed W → W` of `HopfManifold W lam hlam`. -/
def hopfDevelopingMap : PuncturedNormed W → W := Subtype.val

/-- Evaluating `hopfDevelopingMap W` at `v` yields its subtype value `v.1`. -/
@[simp, grind =]
theorem hopfDevelopingMap_apply (v : PuncturedNormed W) : hopfDevelopingMap W v = v.val := rfl

/-- `hopfDevelopingMap W` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hopfDevelopingMap : Continuous (hopfDevelopingMap W) := continuous_subtypeVal

/-- The origin `0 : W` is omitted from the range of `hopfDevelopingMap W`. -/
theorem zero_notMem_range_hopfDevelopingMap : (0 : W) ∉ Set.range (hopfDevelopingMap W) :=
  fun ⟨v, hv⟩ ↦ v.property hv

/-- `hopfDevelopingMap W` is never surjective onto `W`. -/
theorem not_surjective_hopfDevelopingMap : ¬ Surjective (hopfDevelopingMap W) := fun hsurj ↦
  zero_notMem_range_hopfDevelopingMap ⟨(hsurj 0).choose, (hsurj 0).choose_spec⟩

end DevelopingNormedGroup

section UniversalCoverAndIncompleteness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- `PuncturedNormed V` is locally path-connected. -/
instance instLocallyPathConnectedSpacePuncturedNormed :
    LocallyPathConnectedSpace (PuncturedNormed V) :=
  PuncturedNormed.isOpenEmbedding_val.isLocalHomeomorph.locallyPathConnectedSpace

/-- `PuncturedNormed V` is simply connected when `2 < Module.rank ℝ V`. -/
theorem simplyConnectedSpace_puncturedNormed (hrank : 2 < Module.rank ℝ V) :
    SimplyConnectedSpace (PuncturedNormed V) :=
  let _ : SimplyConnectedSpace (sphere (0 : V) 1) :=
    simplyConnectedSpace_sphere hrank 0 zero_le_one
  (hopfPolarHomeomorph V one_lt_two).symm.toHomotopyEquiv.simplyConnectedSpace

/-- `PuncturedNormed (EuclideanSpace ℝ (Fin (n + 3)))` is simply connected. -/
instance instSimplyConnectedSpacePuncturedEuclidean (n : ℕ) :
    SimplyConnectedSpace (PuncturedNormed (EuclideanSpace ℝ (Fin (n + 3)))) := by
  refine simplyConnectedSpace_puncturedNormed ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 2 < n + 3)

/-- Canonical fundamental-group isomorphism `π₁(HopfManifold V lam hlam, x₀) ≃* Multiplicative ℤ`
when `2 < Module.rank ℝ V`. -/
def hopfFundamentalGroupMulEquiv {lam : ℝ} (hlam : 1 < lam) (hrank : 2 < Module.rank ℝ V)
    {x₀ : HopfManifold V lam hlam} (e₀ : hopfProj V hlam ⁻¹' {x₀}) :
    FundamentalGroup (HopfManifold V lam hlam) x₀ ≃* Multiplicative ℤ :=
  let _ : SimplyConnectedSpace (PuncturedNormed V) := simplyConnectedSpace_puncturedNormed hrank
  let _ : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact not_lt_zero (rank_subsingleton' ℝ V ▸ hrank)
  ((isQuotientCoveringMap_hopfProj (V := V) hlam).fundamentalGroupEquiv e₀).trans
    ((hopfDilationSubgroupMulEquiv V hlam).symm.op.trans MulOpposite.opMulEquiv.symm)

/-- Basepoint-lift independence of `hopfFundamentalGroupMulEquiv`. -/
theorem hopfFundamentalGroupMulEquiv_eq {lam : ℝ} (hlam : 1 < lam) (hrank : 2 < Module.rank ℝ V)
    {x₀ : HopfManifold V lam hlam} (e₀ e₁ : hopfProj V hlam ⁻¹' {x₀}) :
    hopfFundamentalGroupMulEquiv hlam hrank e₀ = hopfFundamentalGroupMulEquiv hlam hrank e₁ :=
  let _ : SimplyConnectedSpace (PuncturedNormed V) := simplyConnectedSpace_puncturedNormed hrank
  congrArg (fun φ : FundamentalGroup (HopfManifold V lam hlam) x₀ ≃*
      (hopfDilationSubgroup V hlam)ᵐᵒᵖ ↦ φ.trans _)
    ((isQuotientCoveringMap_hopfProj (V := V) hlam).fundamentalGroupEquiv_eq e₀ e₁)

/-- Holonomy equivariance `D(λ^n • v) = dilation(λ^n)(D(v))` of `hopfDevelopingMap V`. -/
theorem hopfDevelopingMap_dilation {lam : ℝ} (hlam : 1 < lam) (n : ℤ) (v : PuncturedNormed V) :
    hopfDevelopingMap V (hopfDilationHomeomorph V hlam n v) =
      SimilarityEquiv.dilation (zpow_pos (zero_lt_one.trans hlam) n) (hopfDevelopingMap V v) := by
  simp

/-- Local chart compatibility of `hopfDevelopingMap V` with `chartAt V _ ∘ hopfProj V hlam`. -/
theorem hopfDevelopingMap_eventuallyEq_chartAt_comp_hopfProj {lam : ℝ} (hlam : 1 < lam)
    (v : PuncturedNormed V) :
    ∃ n : ℤ, hopfDevelopingMap V =ᶠ[𝓝 v] fun y ↦
      SimilarityEquiv.dilation (zpow_pos (zero_lt_one.trans hlam) n)
        (chartAt V (hopfProj V hlam v) (hopfProj V hlam y)) := by
  set hf := isLocalHomeomorph_hopfProj (V := V) hlam
  have hs := (hopfProj_surjective (V := V) hlam).hasRightInverse.choose_spec
  set L := hf.localInverseAt ((hopfProj_surjective (V := V) hlam).hasRightInverse.choose
    (hopfProj V hlam v))
  have hfv : hopfProj V hlam v ∈ L.source :=
    hs (hopfProj V hlam v) ▸ hf.apply_self_mem_localInverseAt_source
  obtain ⟨n, hn⟩ := (hopfProj_eq_iff hlam).mp (hf.apply_localInverseAt_of_mem hfv).symm
  have hv_pre : hopfDilationHomeomorph V hlam (-n) v ∈ L.target := by
    convert L.map_source hfv using 1; apply Subtype.ext
    rw [hopfDilationHomeomorph_coe_apply, hn, smul_smul, ← zpow_add₀ (zero_lt_one.trans hlam).ne',
      neg_add_cancel, zpow_zero, one_smul]
  refine ⟨n, ?_⟩
  filter_upwards [(hopfDilationHomeomorph V hlam (-n)).continuous.continuousAt.preimage_mem_nhds
    (L.open_target.mem_nhds hv_pre)] with y hy
  have hLy : L (hopfProj V hlam y) = hopfDilationHomeomorph V hlam (-n) y := by
    rw [← hopfProj_dilation hlam (-n) y, ← congrFun (hf.localInverseAt_symm _) _]
    exact L.right_inv hy
  change y.val = SimilarityEquiv.dilation _ (L (hopfProj V hlam y)).val
  rw [hLy, hopfDilationHomeomorph_coe_apply, SimilarityEquiv.dilation_apply, smul_smul,
    ← zpow_add₀ (zero_lt_one.trans hlam).ne', add_neg_cancel, zpow_zero, one_smul]

/-- Ehresmann–Thurston incompleteness: `hopfDevelopingMap V` is not a covering map. -/
theorem not_isCoveringMap_hopfDevelopingMap [Nontrivial V] :
    ¬ IsCoveringMap (hopfDevelopingMap V) := fun hcov ↦
  not_surjective_hopfDevelopingMap hcov.surjective

/-- Euclidean Ehresmann–Thurston incompleteness summary in dimension `n + 3 ≥ 3`. -/
theorem compact_connected_incomplete_hopfManifold_euclideanSpace (n : ℕ) {lam : ℝ}
    (hlam : 1 < lam) :
    let E := EuclideanSpace ℝ (Fin (n + 3))
    CompactSpace (HopfManifold E lam hlam) ∧ ConnectedSpace (HopfManifold E lam hlam) ∧
      T2Space (HopfManifold E lam hlam) ∧ Nontrivial (HopfManifold E lam hlam) ∧
      SimplyConnectedSpace (PuncturedNormed E) ∧
      IsQuotientCoveringMap (hopfProj E hlam) (hopfDilationSubgroup E hlam) ∧
      ¬ Surjective (hopfDevelopingMap E) ∧ ¬ IsCoveringMap (hopfDevelopingMap E) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 3))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n + 3)
  exact ⟨inferInstance, connectedSpace_hopfManifold hlam hrank, inferInstance, inferInstance,
    inferInstance, isQuotientCoveringMap_hopfProj hlam, not_surjective_hopfDevelopingMap,
    not_isCoveringMap_hopfDevelopingMap⟩

end UniversalCoverAndIncompleteness

end TauCeti

end
