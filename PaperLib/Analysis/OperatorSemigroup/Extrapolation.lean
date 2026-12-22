module

public import PaperLib.Analysis.OperatorSemigroup.SunDual
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation

/-!
# Extrapolation Spaces and Positive Cones of Strongly Continuous Semigroups

Constructs the canonical first extrapolation Banach space $X_{-1}$ associated to any strongly
continuous semigroup `S` on a real Banach space `X`, establishes norm equivalence across all
resolvent points $\mu \in \rho(A)$, builds the dense continuous embedding
$X \hookrightarrow X_{-1}$, the extended $C_0$-semigroup $S_{-1}$, the extended resolvent
isomorphisms $(\mu - A_{-1})^{-1} : X_{-1} \xrightarrow{\sim} X$, Yosida strong convergence
$n (n - A_{-1})^{-1} z \to z$ in $X_{-1}$, the closed proper positive cone
$X_{-1,+} = \overline{X_+}^{X_{-1}}$ for positive semigroups on ordered Banach spaces with closed
cone (including $X_{-1,+} \cap X = X_+$ and positivity of $(\mu - A_{-1})^{-1}$ and $S_{-1}$), and
the continuous dual identification $(X_{-1})^* \simeq \mathcal{G}(A^*)$ with the graph of the dual
generator.

## Main declarations

- **Semigroup positivity**: `TauCeti.Semigroups.StronglyContinuousSemigroup.IsPositive`,
  `StronglyContinuousSemigroup.IsPositive.resolvent_nonneg`,
  `StronglyContinuousSemigroup.isPositive_of_resolvent_nonneg`,
  `StronglyContinuousSemigroup.isPositive_iff_resolvent_nonneg`.
- **Extrapolation norm & space**: `StronglyContinuousSemigroup.extrapolationShift`,
  `StronglyContinuousSemigroup.extrapolationNorm_le_mul`,
  `StronglyContinuousSemigroup.extrapolationNorm_equiv`,
  `TauCeti.Semigroups.ExtrapolationPre`, `TauCeti.Semigroups.ExtrapolationSpace`,
  `ExtrapolationSpace.embed`, `ExtrapolationSpace.norm_embed`,
  `ExtrapolationSpace.embed_injective`, `ExtrapolationSpace.denseRange_embed`.
- **Extended resolvent, semigroup, and Yosida convergence**:
  `ExtrapolationSpace.canonicalResolventLi`, `ExtrapolationSpace.resolventEquiv`,
  `ExtrapolationSpace.resolventEquiv_embed`, `ExtrapolationSpace.semigroup`,
  `ExtrapolationSpace.semigroup_apply_embed`, `ExtrapolationSpace.embed_comp_resolventEquiv`,
  `ExtrapolationSpace.tendsto_smul_resolvent_atTop`,
  `ExtrapolationSpace.tendsto_nat_smul_embed_resolventEquiv_atTop`.
- **Extrapolation cone & order structure**: `ExtrapolationSpace.nonnegCone`,
  `ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg`,
  `ExtrapolationSpace.mem_nonnegCone_iff_eventually_resolventEquiv_nonneg`,
  `ExtrapolationSpace.embed_mem_nonnegCone_iff`, `ExtrapolationSpace.instPartialOrder`,
  `ExtrapolationSpace.instIsOrderedAddMonoid`, `ExtrapolationSpace.instPosSMulMono`,
  `ExtrapolationSpace.instOrderClosedTopology`, `ExtrapolationSpace.embed_nonneg_iff`,
  `ExtrapolationSpace.resolventEquiv_nonneg`, `ExtrapolationSpace.semigroup_isPositive`.
- **Dual identification, reflexivity, and witnesses**:
  `ExtrapolationSpace.surjective_inclusionInDoubleDual_iff`,
  `ExtrapolationSpace.dualPrecompEmbed`, `ExtrapolationSpace.dualGraphEquiv`,
  `ExtrapolationSpace.dualPrecompEmbed_range`, `ExtrapolationSpace.dualPrecompEmbed_nonneg_iff`,
  `ExtrapolationSpace.dualPrecompEmbed_range_eq_dualSemigroup_domain`,
  `TauCeti.Semigroups.exists_positive_semigroup_extrapolation_witness_real`,
  `TauCeti.Semigroups.exists_not_isPositive_semigroup_finTwo`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace TauCeti.Semigroups

/-! ### 1. Positive strongly continuous semigroups and resolvent positivity -/

section Positivity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- A strongly continuous semigroup `S` on an ordered normed space `X` is **positive** if every
operator `S t` (`t : ℝ≥0`) maps nonnegative elements to nonnegative elements. -/
def IsPositive [PartialOrder X] (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ (t : ℝ≥0) (x : X), 0 ≤ x → 0 ≤ S t x

@[simp, grind =]
theorem isPositive_iff [PartialOrder X] (S : StronglyContinuousSemigroup X) :
    S.IsPositive ↔ ∀ (t : ℝ≥0) (x : X), 0 ≤ x → 0 ≤ S t x := Iff.rfl

theorem IsPositive.apply_nonneg [PartialOrder X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsPositive) (t : ℝ≥0) {x : X} (hx : 0 ≤ x) : 0 ≤ S t x :=
  hS t x hx

theorem IsPositive.realOperator_nonneg [PartialOrder X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsPositive) (t : ℝ) {x : X} (hx : 0 ≤ x) : 0 ≤ S.realOperator t x := by
  rw [S.realOperator_def]
  exact hS t.toNNReal x hx

section CompleteOrdered

variable [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- Bochner integrals of functions taking values in a closed positive cone stay in the cone. -/
private theorem integral_nonneg_of_isClosed_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hclosed : IsClosed {x : X | 0 ≤ x}) {f : α → X}
    (hf : Integrable f μ) (hnn : ∀ᵐ a ∂μ, 0 ≤ f a) :
    0 ≤ ∫ a, f a ∂μ := by
  by_contra hnot
  have hconv : Convex ℝ {x : X | 0 ≤ x} := fun x hx y hy a b ha hb _ ↦
    add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hφ_nonpos (y : X) (hy : 0 ≤ y) : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hu_pos : 0 < u := by
      have h0 := hφ_lt 0 (le_refl (0 : X))
      rwa [_root_.map_zero φ] at h0
    let c : ℝ := (u + 1) / φ y
    have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
    have hlt := hφ_lt (c • y) (smul_nonneg hc hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith
  have hint_nonpos : ∫ a, φ (f a) ∂μ ≤ 0 :=
    integral_nonpos_of_ae (hnn.mono fun a ha ↦ hφ_nonpos (f a) ha)
  have hu_pos : 0 < u := by
    have h0 := hφ_lt 0 (le_refl (0 : X))
    rwa [_root_.map_zero φ] at h0
  rw [φ.integral_comp_comm hf] at hint_nonpos
  linarith

/-- If `S` is positive and `{x : X | 0 ≤ x}` is closed, then `R(μ, A)` is positive for every
`μ > ω` above any growth exponent `ω` of `S`. -/
theorem IsPositive.resolvent_nonneg {S : StronglyContinuousSemigroup X}
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hS : S.IsPositive)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ)
    {x : X} (hx : 0 ≤ x) :
    0 ≤ S.generator.resolvent μ x := by
  rw [S.generator_resolvent_eq hb hμ, S.resolvent_apply]
  refine integral_nonneg_of_isClosed_nonneg hclosed
    (S.integrableOn_resolvent_integrand hb μ hμ x).integrable ?_
  exact Eventually.of_forall fun t ↦
    smul_nonneg (Real.exp_pos _).le (hS.realOperator_nonneg t hx)

private theorem exp_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) :
    NormedSpace.exp (c • (1 : E →L[ℝ] E)) = Real.exp c • (1 : E →L[ℝ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (algebraMap ℝ (E →L[ℝ] E))
    (continuous_algebraMap ℝ (E →L[ℝ] E)) c
  rw [Real.exp_eq_exp_ℝ]
  simpa [Algebra.algebraMap_eq_smul_one] using h.symm

omit [CompleteSpace X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
private theorem pow_nonneg_of_nonneg {T : X →L[ℝ] X}
    (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) :
    ∀ (k : ℕ) (x : X), 0 ≤ x → 0 ≤ (T ^ k) x := by
  intro k
  induction k with
  | zero => intro x hx; simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT _ (ih x hx)

private theorem exp_nonneg_of_nonneg (hclosed : IsClosed {x : X | 0 ≤ x})
    {T : X →L[ℝ] X} (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) {x : X} (hx : 0 ≤ x) :
    0 ≤ NormedSpace.exp T x := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (T ^ k) : X →L[ℝ] X))
      (NormedSpace.exp T) := by
    rw [NormedSpace.exp_eq_tsum ℚ]
    exact (NormedSpace.expSeries_summable' T).hasSum
  have htend : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (k.factorial : ℚ)⁻¹ • T ^ k) x)
      atTop (𝓝 (NormedSpace.exp T x)) :=
    ((ContinuousLinearMap.apply ℝ X x).continuous.tendsto _).comp hsum.tendsto_sum_nat
  refine hclosed.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  change 0 ≤ (∑ k ∈ Finset.range n, (k.factorial : ℚ)⁻¹ • T ^ k) x
  rw [sum_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [show ((k.factorial : ℚ)⁻¹ • T ^ k) x = ((k.factorial : ℝ)⁻¹ • (T ^ k) x) by
    rw [← Rat.cast_smul_eq_qsmul ℝ, smul_apply]; push_cast; rfl]
  exact smul_nonneg (by positivity) (pow_nonneg_of_nonneg hT k x hx)

/-- Conversely, if `{x : X | 0 ≤ x}` is closed and `R(μ, A)` is positive for every `μ > ω` above
some growth exponent `ω` of `S`, then `S` is positive. -/
theorem isPositive_of_resolvent_nonneg {S : StronglyContinuousSemigroup X}
    (hclosed : IsClosed {x : X | 0 ≤ x})
    {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hres_pos : ∀ μ : ℝ, ω < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x) :
    S.IsPositive := by
  intro t x hx
  have hM : 1 ≤ M := hb.one_le
  have hres : ∀ lam : ℝ, ω < lam → lam ∈ LinearPMap.continuousResolventSet S.generator :=
    fun lam hlam ↦ S.mem_continuousResolventSet_generator hb hlam
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, ω < lam →
      ‖LinearPMap.resolvent S.generator lam ^ n‖ ≤ M / (lam - ω) ^ n :=
    fun n _ lam hlam ↦ S.norm_generator_resolvent_pow_le hb hlam n
  have hdense : Dense (S.generator.domain : Set X) := by
    simpa only [S.generator_domain] using S.dense_domain
  have hS_eq : S = hilleYosidaSemigroup hM hres hpow hdense :=
    S.eq_of_generator_eq (hilleYosidaSemigroup_generator hM hres hpow hdense).symm
  have htend := tendsto_hilleYosidaSemigroup hM hres hpow hdense t x
  rw [← hS_eq] at htend
  refine hclosed.mem_of_tendsto htend ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [exp_yosidaApproximation, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hshift_res : LinearPMap.resolvent (LinearPMap.subScalar S.generator ω) lam =
      S.generator.resolvent (lam + ω) :=
    LinearPMap.resolvent_subScalar (hres (lam + ω) (by linarith))
  have hT_pos : ∀ y : X, 0 ≤ y →
      0 ≤ (((t : ℝ) * lam ^ 2) • LinearPMap.resolvent
        (LinearPMap.subScalar S.generator ω) lam) y := fun y hy ↦ by
    rw [smul_apply, hshift_res]
    exact smul_nonneg (mul_nonneg t.coe_nonneg (sq_nonneg lam))
      (hres_pos (lam + ω) (by linarith) y hy)
  have hexp_pos : 0 ≤ NormedSpace.exp (((t : ℝ) * lam ^ 2) •
      LinearPMap.resolvent (LinearPMap.subScalar S.generator ω) lam) x :=
    exp_nonneg_of_nonneg hclosed hT_pos hx
  rw [exp_smul_one, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  exact smul_nonneg (Real.exp_pos _).le (smul_nonneg (Real.exp_pos _).le hexp_pos)

/-- **Characterization of semigroup positivity via resolvents.** On an ordered real Banach space
with closed positive cone, `S` is positive if and only if `R(μ, A)` is positive for all `μ > ω`
above a growth exponent `ω` of `S`. -/
theorem isPositive_iff_resolvent_nonneg (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    S.IsPositive ↔ ∀ μ : ℝ, ω < μ → ∀ x : X, 0 ≤ x → 0 ≤ S.generator.resolvent μ x :=
  ⟨fun hS _ hμ _ hx ↦ hS.resolvent_nonneg hclosed hb hμ hx,
    isPositive_of_resolvent_nonneg hclosed hb⟩

end CompleteOrdered
end StronglyContinuousSemigroup
end Positivity

/-! ### 2. Canonical extrapolation norm and completion `ExtrapolationSpace` -/

section ExtrapolationDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

/-- Canonical growth exponent chosen from `S.existsGrowthBound`. -/
def canonicalGrowthOmega (S : StronglyContinuousSemigroup X) : ℝ :=
  S.existsGrowthBound.choose

/-- Canonical growth constant chosen from `S.existsGrowthBound`. -/
def canonicalGrowthConst (S : StronglyContinuousSemigroup X) : ℝ :=
  S.existsGrowthBound.choose_spec.choose

/-- The canonical pair `(S.canonicalGrowthOmega, S.canonicalGrowthConst)` is a growth bound
for `S`. -/
theorem canonicalGrowthBound (S : StronglyContinuousSemigroup X) :
    S.HasGrowthBound S.canonicalGrowthOmega S.canonicalGrowthConst :=
  S.existsGrowthBound.choose_spec.choose_spec

/-- Canonical resolvent point `λ₀ := S.canonicalGrowthOmega + 1` used to normalize the
extrapolation norm `‖x‖_{-1} := ‖R(λ₀, A) x‖`. -/
def extrapolationShift (S : StronglyContinuousSemigroup X) : ℝ :=
  S.canonicalGrowthOmega + 1

theorem canonicalGrowthOmega_lt_extrapolationShift (S : StronglyContinuousSemigroup X) :
    S.canonicalGrowthOmega < S.extrapolationShift :=
  lt_add_one _

theorem extrapolationShift_mem_resolventSet (S : StronglyContinuousSemigroup X) :
    S.extrapolationShift ∈ S.generator.continuousResolventSet :=
  S.mem_continuousResolventSet_generator S.canonicalGrowthBound
    S.canonicalGrowthOmega_lt_extrapolationShift

omit [CompleteSpace X] in
/-- Resolvent injectivity at any `μ ∈ ρ(A)`. -/
theorem resolvent_injective (S : StronglyContinuousSemigroup X) {μ : ℝ}
    (hμ : μ ∈ S.generator.continuousResolventSet) :
    Function.Injective (S.generator.resolvent μ) := by
  intro x y hxy
  have h1 := LinearPMap.smul_sub_apply_resolvent hμ x
  have h2 := LinearPMap.smul_sub_apply_resolvent hμ y
  have hdom : (⟨S.generator.resolvent μ x, LinearPMap.resolvent_mem_domain hμ x⟩ :
      S.generator.domain) =
      ⟨S.generator.resolvent μ y, LinearPMap.resolvent_mem_domain hμ y⟩ := Subtype.ext hxy
  rw [← h1, ← h2, hdom]
  simp only [hxy]

omit [CompleteSpace X] in
/-- One-sided comparison between extrapolation norms at any two resolvent points `μ, ν ∈ ρ(A)`. -/
theorem extrapolationNorm_le_mul (S : StronglyContinuousSemigroup X) {μ ν : ℝ}
    (hμ : μ ∈ S.generator.continuousResolventSet)
    (hν : ν ∈ S.generator.continuousResolventSet) (x : X) :
    ‖S.generator.resolvent μ x‖ ≤
      (1 + |ν - μ| * ‖S.generator.resolvent μ‖) * ‖S.generator.resolvent ν x‖ := by
  have heq : S.generator.resolvent μ x =
      S.generator.resolvent ν x +
        (ν - μ) • S.generator.resolvent μ (S.generator.resolvent ν x) := by
    rw [← LinearPMap.resolvent_sub_resolvent_apply hμ hν x]; abel
  rw [heq]
  calc ‖S.generator.resolvent ν x +
          (ν - μ) • S.generator.resolvent μ (S.generator.resolvent ν x)‖
      ≤ ‖S.generator.resolvent ν x‖ +
          |ν - μ| * (‖S.generator.resolvent μ‖ * ‖S.generator.resolvent ν x‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        gcongr; exact (S.generator.resolvent μ).le_opNorm _
    _ = (1 + |ν - μ| * ‖S.generator.resolvent μ‖) * ‖S.generator.resolvent ν x‖ := by ring

omit [CompleteSpace X] in
/-- **Norm independence of the extrapolation parameter.** For any two resolvent points
`μ, ν ∈ ρ(A)`, the norms `x ↦ ‖R(μ, A) x‖` and `x ↦ ‖R(ν, A) x‖` on `X` are equivalent. -/
theorem extrapolationNorm_equiv (S : StronglyContinuousSemigroup X) {μ ν : ℝ}
    (hμ : μ ∈ S.generator.continuousResolventSet) (hν : ν ∈ S.generator.continuousResolventSet) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X,
      c * ‖S.generator.resolvent ν x‖ ≤ ‖S.generator.resolvent μ x‖ ∧
        ‖S.generator.resolvent μ x‖ ≤ C * ‖S.generator.resolvent ν x‖ := by
  let K₁ : ℝ := 1 + |μ - ν| * ‖S.generator.resolvent ν‖
  let K₂ : ℝ := 1 + |ν - μ| * ‖S.generator.resolvent μ‖
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨K₁⁻¹, K₂, inv_pos.mpr hK₁, by positivity,
    fun x ↦ ⟨?_, S.extrapolationNorm_le_mul hμ hν x⟩⟩
  rw [inv_mul_le_iff₀ hK₁]
  exact S.extrapolationNorm_le_mul hν hμ x

/-- Every semigroup operator `S t` commutes with the resolvent `R(μ, A)` for `μ > ω`. -/
theorem apply_resolvent_comm (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) (t : ℝ≥0) (x : X) :
    S t (S.generator.resolvent μ x) = S.generator.resolvent μ (S t x) := by
  rw [S.generator_resolvent_eq hb hμ, S.resolvent_apply, S.resolvent_apply,
    ← (S t).integral_comp_comm (S.integrableOn_resolvent_integrand hb μ hμ x).integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul, S.realOperator_def, ← S.map_add_apply, add_comm, S.map_add_apply]

end StronglyContinuousSemigroup

/-- Pre-extrapolation space carrying `X` with the weaker extrapolation norm
`‖x‖_{-1} = ‖R(λ₀, A) x‖`. -/
@[ext]
structure ExtrapolationPre (S : StronglyContinuousSemigroup X) where
  /-- Underlying vector in `X`. -/
  toBase : X

namespace ExtrapolationPre

variable {S : StronglyContinuousSemigroup X}

/-- `ExtrapolationPre S` is a normed additive commutative group under `‖x‖_{-1} = ‖R(λ₀, A) x‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ExtrapolationPre S) where
  zero := ⟨0⟩
  add x y := ⟨x.toBase + y.toBase⟩
  neg x := ⟨-x.toBase⟩
  sub x y := ⟨x.toBase - y.toBase⟩
  nsmul n x := ⟨n • x.toBase⟩
  zsmul z x := ⟨z • x.toBase⟩
  add_assoc _ _ _ := ExtrapolationPre.ext (add_assoc _ _ _)
  zero_add _ := ExtrapolationPre.ext (zero_add _)
  add_zero _ := ExtrapolationPre.ext (add_zero _)
  nsmul_zero _ := ExtrapolationPre.ext (zero_nsmul _)
  nsmul_succ _ _ := ExtrapolationPre.ext (succ_nsmul _ _)
  zsmul_zero' _ := ExtrapolationPre.ext (zero_zsmul _)
  zsmul_succ' n x := ExtrapolationPre.ext (by
    change (Int.ofNat n.succ) • x.toBase = (Int.ofNat n) • x.toBase + x.toBase
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ExtrapolationPre.ext (by
    change (Int.negSucc n) • x.toBase = -((Int.ofNat n.succ) • x.toBase)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := ExtrapolationPre.ext (neg_add_cancel _)
  add_comm _ _ := ExtrapolationPre.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ExtrapolationPre.ext (sub_eq_add_neg _ _)
  norm x := ‖S.generator.resolvent S.extrapolationShift x.toBase‖
  dist x y := ‖S.generator.resolvent S.extrapolationShift (x.toBase - y.toBase)‖
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub, map_neg, norm_neg]
  dist_triangle x y z := by
    have h : x.toBase - z.toBase = (x.toBase - y.toBase) + (y.toBase - z.toBase) := by abel
    rw [h, map_add]; exact norm_add_le _ _
  dist_eq x y := by
    change ‖S.generator.resolvent S.extrapolationShift (x.toBase - y.toBase)‖ =
      ‖S.generator.resolvent S.extrapolationShift (-x.toBase + y.toBase)‖
    rw [show -x.toBase + y.toBase = -(x.toBase - y.toBase) by abel, map_neg, norm_neg]
  eq_of_dist_eq_zero {x y} h := by
    rw [norm_eq_zero] at h
    exact ExtrapolationPre.ext <| sub_eq_zero.mp <|
      S.resolvent_injective S.extrapolationShift_mem_resolventSet (h.trans (map_zero _).symm)

/-- `ExtrapolationPre S` is a real normed space under `‖x‖_{-1} = ‖R(λ₀, A) x‖`. -/
instance instNormedSpace : NormedSpace ℝ (ExtrapolationPre S) where
  smul c x := ⟨c • x.toBase⟩
  one_smul _ := ExtrapolationPre.ext (one_smul ℝ _)
  mul_smul a b _ := ExtrapolationPre.ext (mul_smul a b _)
  smul_zero a := ExtrapolationPre.ext (smul_zero a)
  smul_add a _ _ := ExtrapolationPre.ext (smul_add a _ _)
  add_smul a b _ := ExtrapolationPre.ext (add_smul a b _)
  zero_smul _ := ExtrapolationPre.ext (zero_smul ℝ _)
  norm_smul_le c x := by
    change ‖S.generator.resolvent S.extrapolationShift (c • x.toBase)‖ ≤
      ‖c‖ * ‖S.generator.resolvent S.extrapolationShift x.toBase‖
    rw [map_smul, norm_smul]

@[simp] theorem toBase_zero : (0 : ExtrapolationPre S).toBase = 0 := rfl

@[simp] theorem toBase_add (x y : ExtrapolationPre S) : (x + y).toBase = x.toBase + y.toBase := rfl

@[simp] theorem toBase_neg (x : ExtrapolationPre S) : (-x).toBase = -x.toBase := rfl

@[simp] theorem toBase_sub (x y : ExtrapolationPre S) : (x - y).toBase = x.toBase - y.toBase := rfl

@[simp] theorem toBase_smul (c : ℝ) (x : ExtrapolationPre S) :
    (c • x).toBase = c • x.toBase := rfl

theorem norm_def (x : ExtrapolationPre S) :
    ‖x‖ = ‖S.generator.resolvent S.extrapolationShift x.toBase‖ := rfl

/-- Continuous linear map `X →L[ℝ] ExtrapolationPre S` given by the identity on underlying
vectors. -/
def ofBase (S : StronglyContinuousSemigroup X) : X →L[ℝ] ExtrapolationPre S :=
  LinearMap.mkContinuous
    { toFun := ExtrapolationPre.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖S.generator.resolvent S.extrapolationShift‖
    fun x ↦ (S.generator.resolvent S.extrapolationShift).le_opNorm x

@[simp]
theorem ofBase_toBase (S : StronglyContinuousSemigroup X) (x : X) :
    (ofBase S x).toBase = x := rfl

end ExtrapolationPre

/-- The **first extrapolation Banach space** $X_{-1}$ of a strongly continuous semigroup `S`,
constructed as the completion of `X` under `‖x‖_{-1} = ‖R(λ₀, A) x‖`. -/
def ExtrapolationSpace (S : StronglyContinuousSemigroup X) : Type _ :=
  UniformSpace.Completion (ExtrapolationPre S)

namespace ExtrapolationSpace

variable (S : StronglyContinuousSemigroup X)

/-- `ExtrapolationSpace S` is a normed additive commutative group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ExtrapolationSpace S) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (ExtrapolationPre S)))

/-- `ExtrapolationSpace S` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (ExtrapolationSpace S) :=
  inferInstanceAs (NormedSpace ℝ (UniformSpace.Completion (ExtrapolationPre S)))

/-- `ExtrapolationSpace S` is a complete Banach space. -/
instance instCompleteSpace : CompleteSpace (ExtrapolationSpace S) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (ExtrapolationPre S)))

/-- Canonical dense continuous injection `X →L[ℝ] ExtrapolationSpace S`. -/
def embed : X →L[ℝ] ExtrapolationSpace S :=
  (UniformSpace.Completion.toComplL : ExtrapolationPre S →L[ℝ] ExtrapolationSpace S).comp
    (ExtrapolationPre.ofBase S)

theorem embed_def :
    embed S =
      (UniformSpace.Completion.toComplL : ExtrapolationPre S →L[ℝ] ExtrapolationSpace S).comp
        (ExtrapolationPre.ofBase S) := rfl

/-- The extrapolation norm of `embed S x` equals `‖R(λ₀, A) x‖`. -/
@[simp]
theorem norm_embed (x : X) :
    ‖embed S x‖ = ‖S.generator.resolvent S.extrapolationShift x‖ := by
  change ‖((ExtrapolationPre.ofBase S x : ExtrapolationPre S) :
    UniformSpace.Completion (ExtrapolationPre S))‖ =
    ‖S.generator.resolvent S.extrapolationShift x‖
  rw [UniformSpace.Completion.norm_coe]
  rfl

/-- `embed S` is injective. -/
theorem embed_injective : Function.Injective (embed S) := by
  intro x y hxy
  have h0 : embed S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : ‖S.generator.resolvent S.extrapolationShift (x - y)‖ = 0 := by
    rw [← norm_embed S (x - y), h0, norm_zero]
  exact sub_eq_zero.mp <| S.resolvent_injective S.extrapolationShift_mem_resolventSet
    ((norm_eq_zero.mp hnorm).trans (map_zero _).symm)

/-- `embed S` has dense range in `ExtrapolationSpace S`. -/
theorem denseRange_embed : DenseRange (embed S) := by
  have hrange : Set.range (embed S) =
      Set.range ((↑) : ExtrapolationPre S → UniformSpace.Completion (ExtrapolationPre S)) := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨ExtrapolationPre.ofBase S x, hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.toBase, hy⟩⟩
  change Dense (Set.range (embed S))
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

/-! ### 3. Extended resolvent equivalences, extended semigroup, and Yosida convergence -/

/-- Canonical linear isometry equivalence `R(λ₀, A_{-1}) : ExtrapolationSpace S ≃ₗᵢ[ℝ] X`
extending `R(λ₀, A)`. -/
def canonicalResolventLi : ExtrapolationSpace S ≃ₗᵢ[ℝ] X :=
  let R : ExtrapolationSpace S →ₗᵢ[ℝ] X :=
    (S.generator.resolvent S.extrapolationShift).toLinearMap.extendOfIsometry
      (e := (embed S).toLinearMap) (denseRange_embed S) (fun x ↦ (norm_embed S x).symm)
  LinearIsometryEquiv.ofSurjective R <| by
    have hclosed : IsClosed (Set.range R) := R.isometry.isClosedEmbedding.isClosed_range
    have hdense : Dense (Set.range R) := by
      refine S.dense_domain.mono fun y hy ↦ ?_
      let y' : S.generator.domain := ⟨y, S.generator_domain.symm ▸ hy⟩
      refine ⟨embed S (S.extrapolationShift • y - S.generator y'), ?_⟩
      change R ((embed S).toLinearMap (S.extrapolationShift • y - S.generator y')) = y
      rw [LinearMap.extendOfIsometry_eq]
      exact LinearPMap.resolvent_smul_sub_apply S.extrapolationShift_mem_resolventSet y'
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

@[simp, grind =]
theorem canonicalResolventLi_embed (x : X) :
    canonicalResolventLi S (embed S x) = S.generator.resolvent S.extrapolationShift x := by
  change (S.generator.resolvent S.extrapolationShift).toLinearMap.extendOfIsometry
      (e := (embed S).toLinearMap) (denseRange_embed S) (fun y ↦ (norm_embed S y).symm)
      ((embed S).toLinearMap x) = S.generator.resolvent S.extrapolationShift x
  rw [LinearMap.extendOfIsometry_eq]
  rfl

/-- Extended resolvent isomorphism `(μ - A_{-1})^{-1} : ExtrapolationSpace S ≃L[ℝ] X` for every
`μ ∈ S.generator.continuousResolventSet`. -/
def resolventEquiv (μ : ℝ) (hμ : μ ∈ S.generator.continuousResolventSet) :
    ExtrapolationSpace S ≃L[ℝ] X :=
  let lam0 : ℝ := S.extrapolationShift
  let hlam0 : lam0 ∈ S.generator.continuousResolventSet := S.extrapolationShift_mem_resolventSet
  let R0 : X →L[ℝ] X := S.generator.resolvent lam0
  let Rμ : X →L[ℝ] X := S.generator.resolvent μ
  let F : X →L[ℝ] X := ContinuousLinearMap.id ℝ X + (lam0 - μ) • Rμ
  let G : X →L[ℝ] X := ContinuousLinearMap.id ℝ X + (μ - lam0) • R0
  let transEquiv : X ≃L[ℝ] X :=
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
            rw [smul_sub] at h1
            rw [h2, h3, ← h1]; abel
          right_inv := fun x ↦ by
            have hid := LinearPMap.resolvent_sub_resolvent_apply hμ hlam0 x
            simp only [F, G, add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
              map_smul, smul_add]
            have h1 : (lam0 - μ) • (Rμ x - R0 x) =
                (lam0 - μ) • ((lam0 - μ) • Rμ (R0 x)) := congrArg ((lam0 - μ) • ·) hid
            have h2 : (μ - lam0) • R0 x = -((lam0 - μ) • R0 x) := by rw [← neg_smul, neg_sub]
            have h3 : (μ - lam0) • ((lam0 - μ) • Rμ (R0 x)) =
                -((lam0 - μ) • ((lam0 - μ) • Rμ (R0 x))) := by rw [← neg_smul, neg_sub]
            rw [smul_sub] at h1
            rw [h2, h3, ← h1]; abel }
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  (canonicalResolventLi S).toContinuousLinearEquiv.trans transEquiv

/-- On embedded vectors `embed S x`, `resolventEquiv S μ hμ` restricts to `R(μ, A) x`. -/
@[simp, grind =]
theorem resolventEquiv_embed (μ : ℝ) (hμ : μ ∈ S.generator.continuousResolventSet) (x : X) :
    resolventEquiv S μ hμ (embed S x) = S.generator.resolvent μ x := by
  have heval : resolventEquiv S μ hμ (embed S x) =
      canonicalResolventLi S (embed S x) +
        (S.extrapolationShift - μ) •
          S.generator.resolvent μ (canonicalResolventLi S (embed S x)) := by
    rw [resolventEquiv]; rfl
  rw [heval, canonicalResolventLi_embed]
  rw [← LinearPMap.resolvent_sub_resolvent_apply hμ S.extrapolationShift_mem_resolventSet x]
  abel

/-- Intertwining identity `R(λ₀, A) ∘ (μ - A_{-1})^{-1} = R(μ, A) ∘ (λ₀ - A_{-1})^{-1}`. -/
theorem resolvent_canonical_comp_resolventEquiv (μ : ℝ)
    (hμ : μ ∈ S.generator.continuousResolventSet) (z : ExtrapolationSpace S) :
    S.generator.resolvent S.extrapolationShift (resolventEquiv S μ hμ z) =
      S.generator.resolvent μ (canonicalResolventLi S z) := by
  have hfun : (S.generator.resolvent S.extrapolationShift).comp
        (resolventEquiv S μ hμ).toContinuousLinearMap =
      (S.generator.resolvent μ).comp
        (canonicalResolventLi S).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext <|
      congrFun <| (denseRange_embed S).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, resolventEquiv_embed,
      canonicalResolventLi_embed]
    exact congrArg (fun L : X →L[ℝ] X ↦ L x)
      (LinearPMap.resolvent_comm S.extrapolationShift_mem_resolventSet hμ)
  exact congrArg (fun L : ExtrapolationSpace S →L[ℝ] X ↦ L z) hfun

/-- Extended strongly continuous semigroup $S_{-1}$ on `ExtrapolationSpace S`, conjugated from `S`
along the canonical linear isometry `canonicalResolventLi S`. -/
def semigroup : StronglyContinuousSemigroup (ExtrapolationSpace S) where
  toFun t :=
    (canonicalResolventLi S).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((S t).comp (canonicalResolventLi S).toContinuousLinearEquiv.toContinuousLinearMap)
  map_zero' := by ext z; simp
  map_add' s t := by ext z; simp
  continuousAt_zero' z :=
    (canonicalResolventLi S).symm.continuous.continuousAt.comp
      (S.continuousAt_zero (canonicalResolventLi S z))

theorem semigroup_apply (t : ℝ≥0) (z : ExtrapolationSpace S) :
    semigroup S t z = (canonicalResolventLi S).symm (S t (canonicalResolventLi S z)) := by
  rw [semigroup]; rfl

/-- The extended semigroup `semigroup S` agrees with `S` on the dense subspace `embed S`. -/
@[simp, grind =]
theorem semigroup_apply_embed (t : ℝ≥0) (x : X) :
    semigroup S t (embed S x) = embed S (S t x) := by
  apply (canonicalResolventLi S).injective
  rw [semigroup_apply, LinearIsometryEquiv.apply_symm_apply, canonicalResolventLi_embed,
    canonicalResolventLi_embed]
  exact S.apply_resolvent_comm S.canonicalGrowthBound
    S.canonicalGrowthOmega_lt_extrapolationShift t x

/-- Operator norm preservation: `‖semigroup S t‖ = ‖S t‖`. -/
@[simp]
theorem norm_semigroup (t : ℝ≥0) : ‖semigroup S t‖ = ‖S t‖ := by
  have heq : semigroup S t =
      ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S).comp
        ((S t).comp (canonicalResolventLi S : ExtrapolationSpace S →L[ℝ] X)) := by
    rw [semigroup]; rfl
  rw [heq, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Any growth bound `(ω, M)` of `S` transfers unchanged to `semigroup S`. -/
theorem hasGrowthBound_semigroup {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    (semigroup S).HasGrowthBound ω M :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [(semigroup S).realOperator_def, norm_semigroup, ← S.realOperator_def]
    exact hb.bound t ht

/-- On the half-line `μ > ω`, `embed ∘ resolventEquiv S μ _ = R(μ, A_{-1})`. -/
theorem embed_comp_resolventEquiv {ω M : ℝ} (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) :
    (embed S).comp
        (resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ)).toContinuousLinearMap =
      (semigroup S).generator.resolvent μ := by
  have hb_ext := hasGrowthBound_semigroup S hb
  rw [(semigroup S).generator_resolvent_eq hb_ext hμ]
  refine ContinuousLinearMap.ext <|
    congrFun <| (denseRange_embed S).equalizer (by fun_prop) (by fun_prop) <| funext fun x ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    resolventEquiv_embed]
  rw [(semigroup S).resolvent_apply, S.generator_resolvent_eq hb hμ, S.resolvent_apply,
    ← (embed S).integral_comp_comm (S.integrableOn_resolvent_integrand hb μ hμ x).integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_smul, (semigroup S).realOperator_def, S.realOperator_def, semigroup_apply_embed]

/-- Pointwise form of `embed_comp_resolventEquiv`:
`embed (resolventEquiv μ _ z) = R(μ, A_{-1}) z`. -/
theorem embed_resolventEquiv {ω M : ℝ} (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ)
    (z : ExtrapolationSpace S) :
    embed S (resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ) z) =
      (semigroup S).generator.resolvent μ z :=
  congrArg (fun L : ExtrapolationSpace S →L[ℝ] ExtrapolationSpace S ↦ L z)
    (embed_comp_resolventEquiv S hb hμ)

/-- Strong Yosida convergence `μ • R(μ, A) x → x` as `μ → +∞` for any `C₀`-semigroup on `X`. -/
private theorem tendsto_smul_generator_resolvent_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : StronglyContinuousSemigroup E) (x : E) :
    Tendsto (fun μ : ℝ ↦ μ • T.generator.resolvent μ x) atTop (𝓝 x) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  set ωp : ℝ := max ω 0
  have hb' : T.HasGrowthBound ωp M := hb.mono_omega (le_max_left ω 0)
  have hres : ∀ lam : ℝ, 0 < lam →
      lam ∈ LinearPMap.continuousResolventSet (LinearPMap.subScalar T.generator ωp) := by
    intro lam hlam
    rw [LinearPMap.mem_continuousResolventSet_subScalar_iff]
    exact T.mem_continuousResolventSet_generator hb' (by linarith)
  have hbound : ∀ lam : ℝ, 0 < lam →
      ‖LinearPMap.resolvent (LinearPMap.subScalar T.generator ωp) lam‖ ≤ M / lam := fun lam _ ↦ by
    rw [LinearPMap.resolvent_subScalar (T.mem_continuousResolventSet_generator hb' (by linarith))]
    simpa [add_sub_cancel_right] using
      T.norm_generator_resolvent_le hb' (by linarith : ωp < lam + ωp)
  have hdense : Dense ((LinearPMap.subScalar T.generator ωp).domain : Set E) := by
    simpa [LinearPMap.subScalar_domain, T.generator_domain] using T.dense_domain
  have htend1 : Tendsto (fun μ : ℝ ↦ (μ - ωp) • T.generator.resolvent μ x) atTop (𝓝 x) := by
    have hcomp := (TauCeti.Semigroups.tendsto_smul_resolvent_apply_atTop hres hbound hdense x).comp
      (tendsto_atTop_add_const_right atTop (-ωp) tendsto_id)
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop ωp] with μ hμ
    simp only [Function.comp_apply, id_eq]
    have hsub_add : μ + -ωp + ωp = μ := by ring
    have hres_eq : LinearPMap.resolvent (LinearPMap.subScalar T.generator ωp) (μ + -ωp) =
        T.generator.resolvent μ := by
      have h := LinearPMap.resolvent_subScalar (A := T.generator) (lambda := μ + -ωp) (omega := ωp)
        (by rw [hsub_add]; exact T.mem_continuousResolventSet_generator hb' hμ)
      rwa [hsub_add] at h
    rw [hres_eq, sub_eq_add_neg]
  have htend2 : Tendsto (fun μ : ℝ ↦ ωp • T.generator.resolvent μ x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun μ : ℝ ↦ |ωp| * (M * ‖x‖) / (μ - ωp)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-ωp) tendsto_id))
    filter_upwards [eventually_gt_atTop ωp] with μ hμ
    rw [norm_smul, Real.norm_eq_abs]
    calc |ωp| * ‖T.generator.resolvent μ x‖
        ≤ |ωp| * ((M / (μ - ωp)) * ‖x‖) := by
          gcongr
          exact ((T.generator.resolvent μ).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (T.norm_generator_resolvent_le hb' hμ) (norm_nonneg x))
      _ = |ωp| * (M * ‖x‖) / (μ - ωp) := by ring
  have hfun : (fun μ : ℝ ↦ (μ - ωp) • T.generator.resolvent μ x +
        ωp • T.generator.resolvent μ x) = fun μ ↦ μ • T.generator.resolvent μ x :=
    funext fun μ ↦ by rw [← add_smul, sub_add_cancel]
  simpa [hfun] using htend1.add htend2

/-- **Yosida convergence on `ExtrapolationSpace S`**: `μ • R(μ, A_{-1}) z → z` as `μ → +∞`. -/
theorem tendsto_smul_resolvent_atTop (z : ExtrapolationSpace S) :
    Tendsto (fun μ : ℝ ↦ μ • (semigroup S).generator.resolvent μ z) atTop (𝓝 z) :=
  tendsto_smul_generator_resolvent_atTop (semigroup S) z

/-- **Discrete Yosida convergence on `ExtrapolationSpace S` via `embed ∘ resolventEquiv`**:
for any shift `N₀ : ℕ` with `S.canonicalGrowthOmega < N₀`,
`((n + N₀ : ℕ) : ℝ) • embed S (resolventEquiv S (n + N₀) _ z) → z` as `n → ∞`. -/
theorem tendsto_nat_smul_embed_resolventEquiv_atTop (N₀ : ℕ)
    (hN₀ : S.canonicalGrowthOmega < (N₀ : ℝ)) (z : ExtrapolationSpace S) :
    Tendsto
      (fun n : ℕ ↦ ((n + N₀ : ℕ) : ℝ) •
        embed S (resolventEquiv S ((n + N₀ : ℕ) : ℝ)
          (S.mem_continuousResolventSet_generator S.canonicalGrowthBound
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])) z))
      atTop (𝓝 z) := by
  have hcomp := (tendsto_smul_resolvent_atTop S z).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀))
  refine hcomp.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [embed_resolventEquiv S S.canonicalGrowthBound
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]

end ExtrapolationSpace
end ExtrapolationDef

/-! ### 4. Extrapolation positive cone and induced order structure -/

section ExtrapolationCone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

namespace ExtrapolationSpace

/-- The **extrapolation cone** $X_{-1,+} := \overline{X_+}^{X_{-1}}$ in `ExtrapolationSpace S`. -/
def nonnegCone (S : StronglyContinuousSemigroup X) : Set (ExtrapolationSpace S) :=
  closure (embed S '' {x : X | 0 ≤ x})

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
theorem nonnegCone_def (S : StronglyContinuousSemigroup X) :
    nonnegCone S = closure (embed S '' {x : X | 0 ≤ x}) := rfl

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
theorem isClosed_nonnegCone (S : StronglyContinuousSemigroup X) :
    IsClosed (nonnegCone S) :=
  isClosed_closure

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
theorem embed_mem_nonnegCone (S : StronglyContinuousSemigroup X) {x : X} (hx : 0 ≤ x) :
    embed S x ∈ nonnegCone S :=
  subset_closure ⟨x, hx, rfl⟩

/-- **Resolvent characterization of `nonnegCone` (Bátkai–Jacob–Voigt–Wintermayr)**:
`z ∈ nonnegCone S` if and only if `0 ≤ resolventEquiv S μ _ z` for all `μ > ω`. -/
theorem mem_nonnegCone_iff_forall_resolventEquiv_nonneg (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (z : ExtrapolationSpace S) :
    z ∈ nonnegCone S ↔
      ∀ (μ : ℝ) (hμ : ω < μ),
        0 ≤ resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ) z := by
  refine ⟨fun hz μ hμ ↦ ?_, fun hfor ↦ ?_⟩
  · have hcl : IsClosed ((resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ)) ⁻¹'
        {y : X | 0 ≤ y}) :=
      hclosed.preimage
        (resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ)).continuous
    refine (hcl.closure_subset_iff.mpr ?_) hz
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ) (embed S x)
    rw [resolventEquiv_embed]
    exact hpos.resolvent_nonneg hclosed hb hμ hx
  · let N₀ : ℕ := Nat.floor (max (max ω S.canonicalGrowthOmega) 0) + 1
    have hlt : max (max ω S.canonicalGrowthOmega) 0 < (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; exact Nat.lt_floor_add_one _
    have hN₀_ω : ω < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_left ω S.canonicalGrowthOmega).trans (le_max_left _ 0)) hlt
    have hN₀_can : S.canonicalGrowthOmega < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_right ω S.canonicalGrowthOmega).trans (le_max_left _ 0)) hlt
    refine mem_closure_of_tendsto (tendsto_nat_smul_embed_resolventEquiv_atTop S N₀ hN₀_can z) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hμ : ω < ((n + N₀ : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨((n + N₀ : ℕ) : ℝ) •
      resolventEquiv S ((n + N₀ : ℕ) : ℝ) (S.mem_continuousResolventSet_generator hb hμ) z,
      smul_nonneg (Nat.cast_nonneg _) (hfor _ hμ), by rw [map_smul]⟩

/-- Asymptotic resolvent characterization: `z ∈ nonnegCone S` if and only if
`0 ≤ resolventEquiv S μ _ z` holds eventually as `μ → +∞`. -/
theorem mem_nonnegCone_iff_eventually_resolventEquiv_nonneg (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive) (z : ExtrapolationSpace S) :
    z ∈ nonnegCone S ↔
      ∀ᶠ μ : ℝ in atTop, ∃ hμ : μ ∈ S.generator.continuousResolventSet,
        0 ≤ resolventEquiv S μ hμ z := by
  refine ⟨fun hz ↦ ?_, fun hev ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop S.canonicalGrowthOmega] with μ hμ
    exact ⟨S.mem_continuousResolventSet_generator S.canonicalGrowthBound hμ,
      (mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos
        S.canonicalGrowthBound z).mp hz μ hμ⟩
  · rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    let N₀ : ℕ := Nat.floor (max (max M₀ S.canonicalGrowthOmega) 0) + 1
    have hlt : max (max M₀ S.canonicalGrowthOmega) 0 < (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; exact Nat.lt_floor_add_one _
    have hN₀_M : M₀ ≤ (N₀ : ℝ) :=
      le_of_lt <| lt_of_le_of_lt
        ((le_max_left M₀ S.canonicalGrowthOmega).trans (le_max_left _ 0)) hlt
    have hN₀_can : S.canonicalGrowthOmega < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_right M₀ S.canonicalGrowthOmega).trans (le_max_left _ 0)) hlt
    refine mem_closure_of_tendsto (tendsto_nat_smul_embed_resolventEquiv_atTop S N₀ hN₀_can z) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hge : M₀ ≤ ((n + N₀ : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hμ, hnn⟩ := hM₀ ((n + N₀ : ℕ) : ℝ) hge
    exact ⟨((n + N₀ : ℕ) : ℝ) • resolventEquiv S ((n + N₀ : ℕ) : ℝ) hμ z,
      smul_nonneg (Nat.cast_nonneg _) hnn, by rw [map_smul]⟩

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
theorem zero_mem_nonnegCone (S : StronglyContinuousSemigroup X) :
    (0 : ExtrapolationSpace S) ∈ nonnegCone S := by
  simpa using embed_mem_nonnegCone S (le_refl (0 : X))

theorem add_mem_nonnegCone (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive)
    {z₁ z₂ : ExtrapolationSpace S} (h₁ : z₁ ∈ nonnegCone S) (h₂ : z₂ ∈ nonnegCone S) :
    z₁ + z₂ ∈ nonnegCone S := by
  rw [mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos S.canonicalGrowthBound]
    at h₁ h₂ ⊢
  intro μ hμ; rw [map_add]; exact add_nonneg (h₁ μ hμ) (h₂ μ hμ)

theorem smul_mem_nonnegCone (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive)
    {c : ℝ} (hc : 0 ≤ c) {z : ExtrapolationSpace S} (hz : z ∈ nonnegCone S) :
    c • z ∈ nonnegCone S := by
  rw [mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos S.canonicalGrowthBound]
    at hz ⊢
  intro μ hμ; rw [map_smul]; exact smul_nonneg hc (hz μ hμ)

/-- Properness (pointedness) of `nonnegCone S`: `z ∈ X_{-1,+}` and `-z ∈ X_{-1,+}` imply `z = 0`. -/
theorem eq_zero_of_mem_nonnegCone_of_neg_mem (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive)
    {z : ExtrapolationSpace S} (hz : z ∈ nonnegCone S) (hnz : -z ∈ nonnegCone S) :
    z = 0 := by
  have h1 := (mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos
    S.canonicalGrowthBound z).mp hz S.extrapolationShift
    S.canonicalGrowthOmega_lt_extrapolationShift
  have h2 := (mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos
    S.canonicalGrowthBound (-z)).mp hnz S.extrapolationShift
    S.canonicalGrowthOmega_lt_extrapolationShift
  rw [map_neg, neg_nonneg] at h2
  exact (resolventEquiv S S.extrapolationShift S.extrapolationShift_mem_resolventSet).injective
    ((le_antisymm h2 h1).trans (map_zero _).symm)

/-- **Bipositivity of `embed`**: `embed S x ∈ nonnegCone S ↔ 0 ≤ x` (`X_{-1,+} ∩ X = X_+`). -/
theorem embed_mem_nonnegCone_iff (S : StronglyContinuousSemigroup X)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hpos : S.IsPositive) (x : X) :
    embed S x ∈ nonnegCone S ↔ 0 ≤ x := by
  refine ⟨fun hx ↦ ?_, embed_mem_nonnegCone S⟩
  have hfor := (mem_nonnegCone_iff_forall_resolventEquiv_nonneg S hclosed hpos
    S.canonicalGrowthBound (embed S x)).mp hx
  refine hclosed.mem_of_tendsto (tendsto_smul_generator_resolvent_atTop S x) ?_
  filter_upwards [eventually_gt_atTop (max S.canonicalGrowthOmega 0)] with μ hμ
  have hR := hfor μ (lt_of_le_of_lt (le_max_left _ _) hμ)
  rw [resolventEquiv_embed] at hR
  exact smul_nonneg (lt_of_le_of_lt (le_max_right _ _) hμ).le hR

section ConeOrderInstances

variable (S : StronglyContinuousSemigroup X) [OrderClosedTopology X] [Fact S.IsPositive]

/-- Partial order on `ExtrapolationSpace S` induced by the closed proper cone `nonnegCone S`:
`z₁ ≤ z₂ ↔ z₂ - z₁ ∈ nonnegCone S`. -/
instance instPartialOrder : PartialOrder (ExtrapolationSpace S) where
  le z₁ z₂ := z₂ - z₁ ∈ nonnegCone S
  le_refl z := by rw [sub_self]; exact zero_mem_nonnegCone S
  le_trans z₁ z₂ z₃ h₁ h₂ := by
    have h : z₃ - z₁ = (z₃ - z₂) + (z₂ - z₁) := by abel
    rw [h]; exact add_mem_nonnegCone S isClosed_Ici Fact.out h₂ h₁
  le_antisymm z₁ z₂ h₁ h₂ := by
    have hneg : -(z₂ - z₁) = z₁ - z₂ := by abel
    exact (sub_eq_zero.mp (eq_zero_of_mem_nonnegCone_of_neg_mem S isClosed_Ici
      Fact.out h₁ (hneg.symm ▸ h₂))).symm

theorem le_iff_sub_mem_nonnegCone {z₁ z₂ : ExtrapolationSpace S} :
    z₁ ≤ z₂ ↔ z₂ - z₁ ∈ nonnegCone S := Iff.rfl

theorem nonneg_iff_mem_nonnegCone {z : ExtrapolationSpace S} :
    0 ≤ z ↔ z ∈ nonnegCone S := by
  change z - 0 ∈ nonnegCone S ↔ z ∈ nonnegCone S
  rw [sub_zero]

/-- Addition on `ExtrapolationSpace S` is monotone for the cone order. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ExtrapolationSpace S) where
  add_le_add_left z₁ z₂ h w := by
    change (z₂ + w) - (z₁ + w) ∈ nonnegCone S
    have heq : (z₂ + w) - (z₁ + w) = z₂ - z₁ := by abel
    rw [heq]; exact h

/-- Nonnegative scalar multiplication on `ExtrapolationSpace S` is monotone for the cone order. -/
instance instPosSMulMono : PosSMulMono ℝ (ExtrapolationSpace S) where
  smul_le_smul_of_nonneg_left _ hc _ _ h := by
    change _ - _ ∈ nonnegCone S
    rw [← smul_sub]
    exact smul_mem_nonnegCone S isClosed_Ici Fact.out hc h

/-- The cone order on `ExtrapolationSpace S` has closed graph. -/
instance instOrderClosedTopology : OrderClosedTopology (ExtrapolationSpace S) where
  isClosed_le' := by
    have hpre : {p : ExtrapolationSpace S × ExtrapolationSpace S | p.1 ≤ p.2} =
        (fun p : ExtrapolationSpace S × ExtrapolationSpace S ↦ p.2 - p.1) ⁻¹' nonnegCone S := rfl
    rw [hpre]
    exact (isClosed_nonnegCone S).preimage (continuous_snd.sub continuous_fst)

/-- The positive cone `{z : ExtrapolationSpace S | 0 ≤ z}` is closed. -/
theorem isClosed_nonneg : IsClosed {z : ExtrapolationSpace S | 0 ≤ z} :=
  isClosed_Ici

/-- `embed S` is bipositive: `0 ≤ embed S x ↔ 0 ≤ x`. -/
@[simp]
theorem embed_nonneg_iff (x : X) : 0 ≤ embed S x ↔ 0 ≤ x :=
  (nonneg_iff_mem_nonnegCone S).trans (embed_mem_nonnegCone_iff S isClosed_Ici Fact.out x)

/-- For every `μ > ω`, `resolventEquiv S μ _` is a positive continuous linear isomorphism
`ExtrapolationSpace S ≃L[ℝ] X`. -/
theorem resolventEquiv_nonneg {ω M : ℝ} (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ)
    {z : ExtrapolationSpace S} (hz : 0 ≤ z) :
    0 ≤ resolventEquiv S μ (S.mem_continuousResolventSet_generator hb hμ) z :=
  (mem_nonnegCone_iff_forall_resolventEquiv_nonneg S isClosed_Ici
    Fact.out hb z).mp ((nonneg_iff_mem_nonnegCone S).mp hz) μ hμ

/-- The extended semigroup `semigroup S` on `ExtrapolationSpace S` is positive. -/
theorem semigroup_isPositive : (semigroup S).IsPositive := by
  intro t z hz
  rw [nonneg_iff_mem_nonnegCone] at hz ⊢
  have hcl : IsClosed ((semigroup S t) ⁻¹' nonnegCone S) :=
    (isClosed_nonnegCone S).preimage (semigroup S t).continuous
  refine (hcl.closure_subset_iff.mpr ?_) hz
  rintro _ ⟨x, hx, rfl⟩
  change semigroup S t (embed S x) ∈ nonnegCone S
  rw [semigroup_apply_embed]
  exact embed_mem_nonnegCone S ((Fact.out : S.IsPositive) t x hx)

end ConeOrderInstances
end ExtrapolationSpace
end ExtrapolationCone

/-! ### 5. Reflexivity and dual identification with `S.dualDomain` -/

section DualIdentification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace ExtrapolationSpace

/-- `ExtrapolationSpace S` is reflexive if and only if `X` is reflexive. -/
theorem surjective_inclusionInDoubleDual_iff (S : StronglyContinuousSemigroup X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ExtrapolationSpace S)) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
  (canonicalResolventLi S).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff

/-- Precomposition with `embed S` as a continuous linear map
`StrongDual ℝ (ExtrapolationSpace S) →L[ℝ] StrongDual ℝ X`. -/
def dualPrecompEmbed (S : StronglyContinuousSemigroup X) :
    StrongDual ℝ (ExtrapolationSpace S) →L[ℝ] StrongDual ℝ X :=
  ContinuousLinearMap.precomp ℝ (embed S)

@[simp, grind =]
theorem dualPrecompEmbed_apply (S : StronglyContinuousSemigroup X)
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) (x : X) :
    dualPrecompEmbed S ψ x = ψ (embed S x) := rfl

theorem dualPrecompEmbed_injective (S : StronglyContinuousSemigroup X) :
    Function.Injective (dualPrecompEmbed S) := fun ψ₁ ψ₂ h ↦
  ContinuousLinearMap.ext <| congrFun <|
    (denseRange_embed S).equalizer ψ₁.continuous ψ₂.continuous <|
      funext fun x ↦ congrArg (fun φ : StrongDual ℝ X ↦ φ x) h

private theorem dualPrecompEmbed_eq_precomp_resolvent (S : StronglyContinuousSemigroup X)
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) :
    dualPrecompEmbed S ψ =
      ContinuousLinearMap.precomp ℝ (S.generator.resolvent S.extrapolationShift)
        (ψ.comp ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S)) := by
  ext x
  change ψ (embed S x) =
    ψ ((canonicalResolventLi S).symm (S.generator.resolvent S.extrapolationShift x))
  rw [← canonicalResolventLi_embed, LinearIsometryEquiv.symm_apply_apply]

theorem dualPrecompEmbed_mem_dualDomain (S : StronglyContinuousSemigroup X)
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) :
    dualPrecompEmbed S ψ ∈ S.dualDomain := by
  rw [dualPrecompEmbed_eq_precomp_resolvent, ← S.dualGenerator_domain]
  exact (S.isResolventAt_dualGenerator_precomp_resolvent S.canonicalGrowthBound
    S.canonicalGrowthOmega_lt_extrapolationShift).mem_domain _

theorem dualGenerator_dualPrecompEmbed (S : StronglyContinuousSemigroup X)
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) :
    S.dualGenerator ⟨dualPrecompEmbed S ψ,
        S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S ψ⟩ =
      S.extrapolationShift • dualPrecompEmbed S ψ -
        ψ.comp ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S) := by
  let η : StrongDual ℝ X :=
    ψ.comp ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S)
  have hpre : dualPrecompEmbed S ψ =
      ContinuousLinearMap.precomp ℝ (S.generator.resolvent S.extrapolationShift) η :=
    dualPrecompEmbed_eq_precomp_resolvent S ψ
  have hres := (S.isResolventAt_dualGenerator_precomp_resolvent S.canonicalGrowthBound
    S.canonicalGrowthOmega_lt_extrapolationShift).smul_sub_apply η
  have hdom : (⟨dualPrecompEmbed S ψ,
      S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S ψ⟩ :
      S.dualGenerator.domain) =
      ⟨ContinuousLinearMap.precomp ℝ (S.generator.resolvent S.extrapolationShift) η,
        (S.isResolventAt_dualGenerator_precomp_resolvent S.canonicalGrowthBound
          S.canonicalGrowthOmega_lt_extrapolationShift).mem_domain η⟩ := Subtype.ext hpre
  rw [hdom, hpre]
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hres).symm

/-- **Continuous linear equivalence between `(X_{-1})^*` and the graph of `A*`** (i.e.,
`S.dualDomain` equipped with the graph norm), mapping `ψ` to `(ψ ∘ embed, A* (ψ ∘ embed))`. -/
def dualGraphEquiv (S : StronglyContinuousSemigroup X) :
    StrongDual ℝ (ExtrapolationSpace S) ≃L[ℝ] S.dualGenerator.graph :=
  let lam0 : ℝ := S.extrapolationShift
  let toCLM : StrongDual ℝ (ExtrapolationSpace S) →L[ℝ] S.dualGenerator.graph :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦
          let φ' : S.dualGenerator.domain :=
            ⟨dualPrecompEmbed S ψ,
              S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S ψ⟩
          ⟨(φ', S.dualGenerator φ'), S.dualGenerator.mem_graph φ'⟩
        map_add' := fun ψ₁ ψ₂ ↦ by
          apply Subtype.ext; ext1
          · exact map_add (dualPrecompEmbed S) ψ₁ ψ₂
          · dsimp only [Submodule.coe_add, Prod.snd_add]
            rw [dualGenerator_dualPrecompEmbed, dualGenerator_dualPrecompEmbed,
              dualGenerator_dualPrecompEmbed]
            ext x; simp; ring
        map_smul' := fun c ψ ↦ by
          apply Subtype.ext; ext1
          · exact map_smul (dualPrecompEmbed S) c ψ
          · dsimp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Prod.smul_snd]
            rw [dualGenerator_dualPrecompEmbed, dualGenerator_dualPrecompEmbed]
            ext x; simp; ring }
      (max ‖embed S‖ (|lam0| * ‖embed S‖ + 1))
      fun ψ ↦ by
        have h1 : ‖dualPrecompEmbed S ψ‖ ≤ ‖embed S‖ * ‖ψ‖ := by
          simpa [dualPrecompEmbed, ContinuousLinearMap.norm_precomp] using
            (dualPrecompEmbed S).le_opNorm ψ
        have hη : ‖ψ.comp ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S)‖ = ‖ψ‖ :=
          ψ.opNorm_comp_linearIsometryEquiv (canonicalResolventLi S).symm
        have h2 : ‖S.dualGenerator ⟨dualPrecompEmbed S ψ,
            S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S ψ⟩‖ ≤
            (|lam0| * ‖embed S‖ + 1) * ‖ψ‖ := by
          rw [dualGenerator_dualPrecompEmbed]
          calc ‖lam0 • dualPrecompEmbed S ψ -
                  ψ.comp ((canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S)‖
              ≤ |lam0| * ‖dualPrecompEmbed S ψ‖ + ‖ψ‖ := by
                refine (norm_sub_le _ _).trans ?_
                rw [norm_smul, Real.norm_eq_abs, hη]
            _ ≤ (|lam0| * ‖embed S‖ + 1) * ‖ψ‖ := by
                have := mul_le_mul_of_nonneg_left h1 (abs_nonneg lam0); linarith
        change max ‖dualPrecompEmbed S ψ‖ ‖S.dualGenerator _‖ ≤
          max ‖embed S‖ (|lam0| * ‖embed S‖ + 1) * ‖ψ‖
        exact max_le
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let invCLM : S.dualGenerator.graph →L[ℝ] StrongDual ℝ (ExtrapolationSpace S) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦
          (lam0 • p.val.1 - p.val.2).comp (canonicalResolventLi S : ExtrapolationSpace S →L[ℝ] X)
        map_add' := fun p q ↦ by
          ext z
          simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, smul_add,
            ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply]
          ring
        map_smul' := fun c p ↦ by
          ext z
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd,
            ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_eq_mul]
          ring }
      (|lam0| + 1)
      fun p ↦ by
        change ‖(lam0 • p.val.1 - p.val.2).comp
            (canonicalResolventLi S : ExtrapolationSpace S →L[ℝ] X)‖ ≤ (|lam0| + 1) * ‖p‖
        rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
        calc ‖lam0 • p.val.1 - p.val.2‖ ≤ |lam0| * ‖p.val.1‖ + ‖p.val.2‖ := by
              refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |lam0| * max ‖p.val.1‖ ‖p.val.2‖ + max ‖p.val.1‖ ‖p.val.2‖ := by
              gcongr; exacts [le_max_left _ _, le_max_right _ _]
          _ = (|lam0| + 1) * ‖p‖ := by change _ = (|lam0| + 1) * max ‖p.val.1‖ ‖p.val.2‖; ring
  { toLinearEquiv :=
      { toFun := toCLM
        invFun := invCLM
        map_add' := toCLM.map_add
        map_smul' := toCLM.map_smul
        left_inv := fun ψ ↦ by
          ext z
          have heval : invCLM (toCLM ψ) z =
              (lam0 • dualPrecompEmbed S ψ - S.dualGenerator ⟨dualPrecompEmbed S ψ,
                S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S ψ⟩)
                (canonicalResolventLi S z) := rfl
          rw [heval, dualGenerator_dualPrecompEmbed, sub_sub_cancel]
          simp
        right_inv := fun p ↦ by
          obtain ⟨φ, h1, h2⟩ := S.dualGenerator.mem_graph_iff.mp p.property
          have hpre : dualPrecompEmbed S (invCLM p) = p.val.1 := by
            ext x
            have heval : dualPrecompEmbed S (invCLM p) x =
                (lam0 • p.val.1 - p.val.2) (canonicalResolventLi S (embed S x)) := rfl
            rw [heval, canonicalResolventLi_embed, ← h1, ← h2]
            exact congrArg (fun L : StrongDual ℝ X ↦ L x)
              ((S.isResolventAt_dualGenerator_precomp_resolvent S.canonicalGrowthBound
                S.canonicalGrowthOmega_lt_extrapolationShift).apply_smul_sub φ)
          apply Subtype.ext; ext1
          · exact hpre
          · change S.dualGenerator ⟨dualPrecompEmbed S (invCLM p),
                S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S (invCLM p)⟩ =
                    p.val.2
            have hdom : (⟨dualPrecompEmbed S (invCLM p),
                S.dualGenerator_domain.symm ▸ dualPrecompEmbed_mem_dualDomain S (invCLM p)⟩ :
                S.dualGenerator.domain) = φ := Subtype.ext (hpre.trans h1.symm)
            rw [hdom, h2] }
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

@[simp]
theorem dualGraphEquiv_fst (S : StronglyContinuousSemigroup X)
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) :
    ((dualGraphEquiv S ψ : StrongDual ℝ X × StrongDual ℝ X).1) = dualPrecompEmbed S ψ := rfl

/-- The range of `dualPrecompEmbed S` is precisely `S.dualDomain`. -/
theorem dualPrecompEmbed_range (S : StronglyContinuousSemigroup X) :
    LinearMap.range (dualPrecompEmbed S).toLinearMap = S.dualDomain := by
  ext φ
  rw [LinearMap.mem_range]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ dualPrecompEmbed_mem_dualDomain S ψ, fun hφ ↦ ?_⟩
  let φ' : S.dualGenerator.domain := ⟨φ, S.dualGenerator_domain.symm ▸ hφ⟩
  let p : S.dualGenerator.graph := ⟨(φ, S.dualGenerator φ'), S.dualGenerator.mem_graph φ'⟩
  refine ⟨(dualGraphEquiv S).symm p, ?_⟩
  exact congrArg (fun q : S.dualGenerator.graph ↦ (q : StrongDual ℝ X × StrongDual ℝ X).1)
    ((dualGraphEquiv S).apply_symm_apply p)

/-- When `X` is reflexive, `dualPrecompEmbed S` maps `StrongDual ℝ (ExtrapolationSpace S)` onto
the generator domain `(S.dualSemigroup hrefl).domain` of the dual semigroup. -/
theorem dualPrecompEmbed_range_eq_dualSemigroup_domain (S : StronglyContinuousSemigroup X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    LinearMap.range (dualPrecompEmbed S).toLinearMap = (S.dualSemigroup hrefl).domain := by
  rw [dualPrecompEmbed_range, ← S.dualGenerator_domain,
    ← S.dualSemigroup_generator_eq_dualGenerator hrefl,
    (S.dualSemigroup hrefl).generator_domain]

/-- Precomposition with `embed S` preserves positivity of continuous dual functionals:
`ψ` is positive on `ExtrapolationSpace S` if and only if `ψ ∘ embed S` is positive on `X`. -/
theorem dualPrecompEmbed_nonneg_iff [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [OrderClosedTopology X] (S : StronglyContinuousSemigroup X) [Fact S.IsPositive]
    (ψ : StrongDual ℝ (ExtrapolationSpace S)) :
    (∀ z : ExtrapolationSpace S, 0 ≤ z → 0 ≤ ψ z) ↔
      (∀ x : X, 0 ≤ x → 0 ≤ dualPrecompEmbed S ψ x) := by
  refine ⟨fun hψ x hx ↦ hψ (embed S x) ((embed_nonneg_iff S x).mpr hx), fun hφ z hz ↦ ?_⟩
  rw [nonneg_iff_mem_nonnegCone] at hz
  have hcl : IsClosed (ψ ⁻¹' Set.Ici (0 : ℝ)) := isClosed_Ici.preimage ψ.continuous
  refine (hcl.closure_subset_iff.mpr ?_) hz
  rintro _ ⟨x, hx, rfl⟩
  exact hφ x hx

end ExtrapolationSpace
end DualIdentification

/-! ### 6. Concrete witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: the contraction semigroup `S(t) x = exp (-t) * x` generated by `-id`
is positive, its extrapolation space is nontrivial and reflexive, and `embed S` separates positive
and negative elements. -/
theorem exists_positive_semigroup_extrapolation_witness_real :
    ∃ S : StronglyContinuousSemigroup ℝ,
      S.IsPositive ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ExtrapolationSpace S)) ∧
        ExtrapolationSpace.embed S 1 ≠ 0 ∧
        ExtrapolationSpace.embed S 1 ∈ ExtrapolationSpace.nonnegCone S ∧
        ExtrapolationSpace.embed S (-1) ∉ ExtrapolationSpace.nonnegCone S := by
  let S : StronglyContinuousSemigroup ℝ :=
    StronglyContinuousSemigroup.ofBounded (-ContinuousLinearMap.id ℝ ℝ)
  have hS_pos : S.IsPositive := by
    intro t x hx
    rw [StronglyContinuousSemigroup.ofBounded_apply, smul_neg, ← neg_smul,
      ← ContinuousLinearMap.one_def, StronglyContinuousSemigroup.exp_smul_one, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact smul_nonneg (Real.exp_pos _).le hx
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ExtrapolationSpace S)) :=
    (ExtrapolationSpace.surjective_inclusionInDoubleDual_iff S).mpr
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hne : ExtrapolationSpace.embed S 1 ≠ 0 := fun h0 ↦
    one_ne_zero (ExtrapolationSpace.embed_injective S (h0.trans (map_zero _).symm))
  have h1 : ExtrapolationSpace.embed S 1 ∈ ExtrapolationSpace.nonnegCone S :=
    (ExtrapolationSpace.embed_mem_nonnegCone_iff S isClosed_Ici hS_pos 1).mpr zero_le_one
  have hm1 : ExtrapolationSpace.embed S (-1) ∉ ExtrapolationSpace.nonnegCone S := by
    rw [ExtrapolationSpace.embed_mem_nonnegCone_iff S isClosed_Ici hS_pos (-1)]
    norm_num
  exact ⟨S, hS_pos, hrefl, hne, h1, hm1⟩

/-- Negative witness on `Fin 2 → ℝ`: the bounded-generator semigroup generated by the off-diagonal
skew matrix `B(x₀, x₁) = (-x₁, x₀)` is not positive. -/
theorem exists_not_isPositive_semigroup_finTwo :
    ∃ S : StronglyContinuousSemigroup (Fin 2 → ℝ), ¬ S.IsPositive := by
  let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v i ↦ if i = 0 then -v 1 else v 0
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  let S : StronglyContinuousSemigroup (Fin 2 → ℝ) := StronglyContinuousSemigroup.ofBounded B
  refine ⟨S, fun hpos ↦ ?_⟩
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have he₁ : 0 ≤ e₁ := fun i ↦ by fin_cases i <;> simp [e₁]
  have he₁_dom : e₁ ∈ S.domain := by
    rw [← S.generator_domain, StronglyContinuousSemigroup.ofBounded_generator]; trivial
  have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨e₁, he₁_dom⟩ le_rfl
  have hB : S.generator ⟨S.realOperator 0 e₁,
      S.generator_domain.symm ▸ S.realOperator_mem_domain he₁_dom⟩ = B e₁ := by
    have hdom : (⟨S.realOperator 0 e₁,
        S.generator_domain.symm ▸ S.realOperator_mem_domain he₁_dom⟩ : S.generator.domain) =
        ⟨e₁, S.generator_domain.symm ▸ he₁_dom⟩ := Subtype.ext (S.realOperator_zero_apply e₁)
    rw [hdom]
    exact (LinearPMap.ext_iff.mp (StronglyContinuousSemigroup.ofBounded_generator B)).2
      (hg := Submodule.mem_top)
  have hslope : Tendsto (slope (fun s ↦ S.realOperator s e₁) 0) (𝓝[>] 0) (𝓝 (B e₁)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp h1
    rw [hB] at hs
    exact hs.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ⟨ht.le, ht.ne'⟩)
  have hslope0 : Tendsto (fun t : ℝ ↦ (t⁻¹ • (S.realOperator t e₁ - e₁)) 0)
      (𝓝[>] 0) (𝓝 (B e₁ 0)) := by
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.tendsto
      (B e₁)).comp hslope
    exact hproj.congr fun t ↦ by simp [slope_def_module]
  have hnn : 0 ≤ B e₁ 0 := by
    refine ge_of_tendsto hslope0 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 0 ≤ t⁻¹ * (S.realOperator t e₁ 0 - e₁ 0)
    have h0 : e₁ 0 = 0 := rfl
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hpos.realOperator_nonneg t he₁ 0)
  have hneg : B e₁ 0 = -1 := by simp [B, e₁]
  linarith

end Witnesses

end TauCeti.Semigroups
