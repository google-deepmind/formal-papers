module

public import PaperLib.Analysis.UnconditionalBasisRigidity.GrothendieckLpOne
public import PaperLib.Analysis.UnconditionalBasisRigidity.Hilbert

import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Dual Transfer, Lindenstrauss–Pełczyński Rigidity of `C₀`, and the Classical Rigid Triad

Building on `PaperLib.Analysis.UnconditionalBasisRigidity.Hilbert` and
`PaperLib.Analysis.UnconditionalBasisRigidity.GrothendieckLpOne`, this module establishes
universal cofinite coordinate decay into `C₀(β, 𝕜)` for lower-bounded unconditional Schauder bases,
adjoint transfer across `C₀(γ, 𝕜)* ≃ₗᵢ[𝕜] ℓ^1(γ, 𝕜)` proving Lindenstrauss–Pełczyński unconditional
basis rigidity of `C₀(β, 𝕜)`, unified isomorphic transport across the classical rigid triad
`{C₀(β, 𝕜), ℓ^1(β, 𝕜), ℓ^2(β, 𝕜)}`, and pairwise topological non-isomorphism of `C₀(ℕ, 𝕜)`,
`ℓ^1(ℕ, 𝕜)`, and `ℓ^2(ℕ, 𝕜)`.

## Main declarations

- `UnconditionalSchauderBasis.tendsto_coord_cofinite`,
  `UnconditionalSchauderBasis.coordToZeroAtInfty`: universal cofinite coordinate decay into
  `C₀(β, 𝕜)` for lower-bounded unconditional Schauder bases of Banach spaces.
- `ZeroAtInftyContinuousMap.sum_norm_basis_apply_le`,
  `ZeroAtInftyContinuousMap.summable_smul_basis`,
  `ZeroAtInftyContinuousMap.norm_tsum_smul_basis_le`,
  `ZeroAtInftyContinuousMap.coordEquivZeroAtInfty`,
  `ZeroAtInftyContinuousMap.isEquivalent_unconditionalBasis`,
  `ZeroAtInftyContinuousMap.isEquivalent_of_isSeminormalized`,
  `ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis`,
  `ZeroAtInftyContinuousMap.hasPermutativelyUniqueUnconditionalBasis`:
  Lindenstrauss–Pełczyński unconditional basis rigidity of `C₀`.
- `lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one`,
  `lp.hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv_one`,
  `lp.isEquivalent_of_continuousLinearEquiv_one`,
  `lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two`,
  `lp.hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv_two`,
  `lp.isEquivalent_of_continuousLinearEquiv_two`,
  `ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv`,
  `ZeroAtInftyContinuousMap.hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv`,
  `ZeroAtInftyContinuousMap.isEquivalent_of_continuousLinearEquiv`,
  `NormedSpace.hasUniqueUnconditionalBasis_of_classical_triad`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_of_classical_triad`,
  `NormedSpace.isEquivalent_of_isSeminormalized_of_classical_triad`: unified unconditional basis
  rigidity across spaces topologically isomorphic to `C₀(β, 𝕜)`, `ℓ^1(β, 𝕜)`, or `ℓ^2(β, 𝕜)`.
- `ZeroAtInftyContinuousMap.isEmpty_continuousLinearEquiv_lp_two`,
  `lp.isEmpty_continuousLinearEquiv_one_two`,
  `ZeroAtInftyContinuousMap.isEmpty_continuousLinearEquiv_lp_one`: pairwise topological
  non-isomorphism of `C₀(ℕ, 𝕜)`, `ℓ^1(ℕ, 𝕜)`, and `ℓ^2(ℕ, 𝕜)`.
-/

public section

noncomputable section

open Finset Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### Section 1: Coordinate decay into `C₀(β, 𝕜)` -/

namespace UnconditionalSchauderBasis

section CofiniteDecay

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Cofinite coordinate decay.** For any unconditional Schauder basis `b` of a normed space `X`
satisfying a uniform lower norm bound `0 < δ ≤ ‖b i‖`, every `x ∈ X` has coordinate family
`i ↦ b.coord i x` tending to `0` along `cofinite`. -/
theorem tendsto_coord_cofinite (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) (x : X) : Tendsto (fun i ↦ b.coord i x) cofinite (𝓝 0) := by
  have hterm : Tendsto (fun i ↦ ‖b.coord i x • b i‖) cofinite (𝓝 0) := by
    simpa using (b.expansion x).summable.tendsto_cofinite_zero.norm
  refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hterm.const_mul δ⁻¹)
  rw [inv_mul_eq_div, le_div_iff₀ hδ, norm_smul]
  exact mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg (b.coord i x))

private lemma norm_coord_le_inv_mul_nnnormProjBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖)
    (i : β) (x : X) :
    ‖b.coord i x‖ ≤ δ⁻¹ * b.nnNormProjBound * ‖x‖ := by
  have hop : ‖b.coord i‖ ≤ δ⁻¹ * b.nnNormProjBound := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg (b.coord i))).trans
      (b.norm_coord_mul_norm_le_nnnormProjBound i)
  exact ((b.coord i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))

end CofiniteDecay

section CoordZeroAtInfty

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [TopologicalSpace β] [DiscreteTopology β]

/-- **Bundled `C₀` coordinate operator.** Under `0 < δ ≤ ‖b i‖`, the coordinate map
`x ↦ (b.coord i x)_{i ∈ β}` defines a continuous linear operator `X →L[𝕜] C₀(β, 𝕜)` of norm at most
`δ⁻¹ * b.nnnormProjBound`. -/
def coordToZeroAtInfty (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) : X →L[𝕜] C₀(β, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ b.coord i x)
        (b.tendsto_coord_cofinite hδ hlow x)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    (δ⁻¹ * b.nnNormProjBound) fun x ↦
      (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun i ↦ by
        simpa using b.norm_coord_le_inv_mul_nnnormProjBound hδ hlow i x

/-- Definitional formula for `b.coordToZeroAtInfty hδ hlow x` via
`ZeroAtInftyContinuousMap.mkOfDiscrete`. -/
theorem coordToZeroAtInfty_def (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) (x : X) :
    b.coordToZeroAtInfty hδ hlow x =
      ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ b.coord i x)
        (b.tendsto_coord_cofinite hδ hlow x) := (rfl)

/-- Evaluating `b.coordToZeroAtInfty hδ hlow x` at index `i` gives `b.coord i x`. -/
@[simp, grind =]
theorem coordToZeroAtInfty_apply (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) (x : X) (i : β) :
    b.coordToZeroAtInfty hδ hlow x i = b.coord i x := by simp [coordToZeroAtInfty_def]

/-- Operator norm bound `‖b.coordToZeroAtInfty hδ hlow‖ ≤ δ⁻¹ * b.nnnormProjBound`. -/
theorem norm_coordToZeroAtInfty_le (b : UnconditionalSchauderBasis β 𝕜 X) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) :
    ‖b.coordToZeroAtInfty hδ hlow‖ ≤ δ⁻¹ * b.nnNormProjBound :=
  (b.coordToZeroAtInfty hδ hlow).opNorm_le_bound (by positivity) fun x ↦
    (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun i ↦ by
      simpa using b.norm_coord_le_inv_mul_nnnormProjBound hδ hlow i x

/-- `coordToZeroAtInfty` maps each basis vector `b i` to `ZeroAtInftyContinuousMap.single i 1`. -/
@[simp, grind =]
theorem coordToZeroAtInfty_apply_basis [DecidableEq β] (b : UnconditionalSchauderBasis β 𝕜 X)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (i : β) :
    b.coordToZeroAtInfty hδ hlow (b i) = ZeroAtInftyContinuousMap.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp [b.ortho]
  · simp [b.ortho, hj]

end CoordZeroAtInfty

end UnconditionalSchauderBasis

/-! ### Section 2: Lindenstrauss–Pełczyński rigidity of `C₀` -/

namespace ZeroAtInftyContinuousMap

section PointwiseLpOneBound

variable {β γ 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace γ] [DiscreteTopology γ]

/-- **Pointwise `ℓ^1` bound on unconditional bases of `C₀(γ, 𝕜)`.** For any unconditional Schauder
basis `b` of `C₀(γ, 𝕜)` over `ℝ` or `ℂ` satisfying `‖b i‖ ≤ M`, every finite subset `A ⊆ β` and
coordinate `η ∈ γ` satisfy `∑ i ∈ A, ‖b i η‖ ≤ 256 * √2 * M * K_u(b)^2`. -/
theorem sum_norm_basis_apply_le (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (A : Finset β) (η : γ) :
    ∑ i ∈ A, ‖b i η‖ ≤ 256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hK0 : b.nnNormProjBound = 0 := by
      rw [UnconditionalSchauderBasis.nnNormProjBound]
      have huniv : ∀ B : Finset β, B = ∅ := fun B ↦ Subsingleton.elim B ∅
      simp [huniv]
    simp [Subsingleton.elim A ∅, hK0]
  · obtain ⟨i₀⟩ := hβ
    have hM_pos : 0 < M := (b.norm_pos i₀).trans_le (hupp i₀)
    let D := dualEquiv 𝕜 γ
    let g : β → ℓ^1(γ, 𝕜) := fun i ↦ D.symm (b.coord i)
    let φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜) := fun i ↦
      (ContinuousLinearMap.apply 𝕜 𝕜 (b i)).comp D.toContinuousLinearEquiv.toContinuousLinearMap
    have hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ 𝕜) _ (Classical.decEq β) j 1) i := by
      intro i j; change (D (D.symm (b.coord j))) (b i) = _
      rw [D.apply_symm_apply, b.ortho]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hlow : ∀ i, M⁻¹ ≤ ‖g i‖ := fun i ↦ by
      rw [D.symm.norm_map, inv_le_iff_one_le_mul₀' hM_pos, mul_comm]
      exact (b.one_le_norm_coord_mul_norm i).trans
        (mul_le_mul_of_nonneg_left (hupp i) (norm_nonneg (b.coord i)))
    have hmult : ∀ (B : Finset β) (t : β → 𝕜), (∀ i ∈ B, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
        ‖∑ i ∈ B, t i • φ i w • g i‖ ≤ (4 * (b.nnNormProjBound : ℝ)) * ‖w‖ := by
      intro B t ht w; rw [← D.norm_map]
      refine (D (∑ i ∈ B, t i • φ i w • g i)).opNorm_le_bound (by positivity) fun f ↦ ?_
      have heval : D (∑ i ∈ B, t i • φ i w • g i) f =
          D w (∑ i ∈ B, t i • b.coord i f • b i) := by
        have hlhs : D (∑ i ∈ B, t i • φ i w • g i) f =
            ∑ i ∈ B, t i * D w (b i) * b.coord i f := by
          change D.toLinearEquiv (∑ i ∈ B, t i • φ i w • g i) f = _
          rw [map_sum D.toLinearEquiv, FunLike.coe_sum, Finset.sum_apply]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, map_smul]
          change (t i • (D w (b i) • D (D.symm (b.coord i)))) f = _
          rw [D.apply_symm_apply]
          simp only [_root_.smul_apply, smul_eq_mul, mul_assoc]
        have hrhs : D w (∑ i ∈ B, t i • b.coord i f • b i) =
            ∑ i ∈ B, t i * D w (b i) * b.coord i f := by
          rw [map_sum]
          exact sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        exact hlhs.trans hrhs.symm
      rw [heval]
      have hmult_f : ‖∑ i ∈ B, t i • b.coord i f • b i‖ ≤
          4 * (b.nnNormProjBound : ℝ) * ‖f‖ := by
        simpa [one_mul, mul_assoc] using
          b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound B zero_le_one ht f
      calc ‖D w (∑ i ∈ B, t i • b.coord i f • b i)‖
          ≤ ‖D w‖ * ‖∑ i ∈ B, t i • b.coord i f • b i‖ := (D w).le_opNorm _
        _ = ‖w‖ * ‖∑ i ∈ B, t i • b.coord i f • b i‖ := by rw [D.norm_map]
        _ ≤ ‖w‖ * (4 * (b.nnNormProjBound : ℝ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hmult_f (norm_nonneg w)
        _ = 4 * (b.nnNormProjBound : ℝ) * ‖w‖ * ‖f‖ := by ring
    have hgroth := lp.sum_norm_apply_le_of_biorthogonal_lp_one hortho (inv_pos.mpr hM_pos) hlow
      (K := 4 * (b.nnNormProjBound : ℝ)) (by positivity) hmult A (lp.single 1 η 1)
    have hφ_single (i : β) : φ i (lp.single 1 η 1) = b i η := by
      change D (lp.single 1 η 1) (b i) = b i η
      rw [dualEquiv_apply, tsum_eq_single η]
      · simp
      · intro ω hω; simp [lp.single_apply, hω]
    simp_rw [hφ_single, lp.norm_single one_pos, norm_one, mul_one] at hgroth
    calc ∑ i ∈ A, ‖b i η‖
        ≤ 16 * √2 * (4 * (b.nnNormProjBound : ℝ)) ^ 2 / M⁻¹ := hgroth
      _ = 256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2 := by rw [div_inv_eq_mul]; ring

private lemma norm_sum_smul_basis_le (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (B : Finset β) (a : β → 𝕜) {C : ℝ} (hC0 : 0 ≤ C)
    (ha : ∀ i ∈ B, ‖a i‖ ≤ C) :
    ‖∑ i ∈ B, a i • b i‖ ≤ (256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2) * C := by
  have hK0 : 0 ≤ 256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2 := by
    rcases isEmpty_or_nonempty β with hβ | hβ
    · have hKb : b.nnNormProjBound = 0 := by
        rw [UnconditionalSchauderBasis.nnNormProjBound]
        have huniv : ∀ S : Finset β, S = ∅ := fun S ↦ Subsingleton.elim S ∅
        simp [huniv]
      simp [hKb]
    · obtain ⟨i₀⟩ := hβ
      have hM_pos : 0 < M := (b.norm_pos i₀).trans_le (hupp i₀)
      positivity
  refine (norm_le (mul_nonneg hK0 hC0)).2 fun η ↦ ?_
  rw [FunLike.coe_sum]
  calc ‖(∑ i ∈ B, ⇑(a i • b i)) η‖
      = ‖∑ i ∈ B, a i * b i η‖ := by simp [Finset.sum_apply, smul_eq_mul]
    _ ≤ ∑ i ∈ B, ‖a i * b i η‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ B, C * ‖b i η‖ := sum_le_sum fun i hi ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)
    _ = C * ∑ i ∈ B, ‖b i η‖ := (mul_sum B _ C).symm
    _ ≤ C * (256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_basis_apply_le b hupp B η) hC0
    _ = (256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2) * C := mul_comm _ _

end PointwiseLpOneBound

section LindenstraussPelczynskiZeroAtInfty

variable {β γ 𝕜 : Type*} [RCLike 𝕜]
  [TopologicalSpace β] [DiscreteTopology β]
  [TopologicalSpace γ] [DiscreteTopology γ]

/-- **Unconditional synthesis summability in `C₀(γ, 𝕜)`.** Under `‖b i‖ ≤ M`, every
`a ∈ C₀(β, 𝕜)` induces an unconditionally summable series `∑ i, a i • b i` in `C₀(γ, 𝕜)`. -/
theorem summable_smul_basis (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : C₀(β, 𝕜)) :
    Summable (fun i ↦ a i • b i) := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact summable_empty
  · obtain ⟨i₀⟩ := hβ
    have hM_pos : 0 < M := (b.norm_pos i₀).trans_le (hupp i₀)
    set C₀ : ℝ := 256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2
    have hC₀_nonneg : 0 ≤ C₀ := by positivity
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    have hrad : 0 < ε / (C₀ + 1) := div_pos hε (by positivity)
    have hfin : {i : β | ¬ ‖a i‖ < ε / (C₀ + 1)}.Finite := by
      have htend := a.tendsto_cofinite.norm
      rw [norm_zero] at htend
      exact eventually_cofinite.1 (htend.eventually (gt_mem_nhds hrad))
    refine ⟨hfin.toFinset, fun B hB ↦ ?_⟩
    have haB : ∀ i ∈ B, ‖a i‖ ≤ ε / (C₀ + 1) := fun i hi ↦ by
      by_contra! hgt
      exact Finset.disjoint_left.1 hB hi (hfin.mem_toFinset.2 (not_lt_of_ge hgt.le))
    calc ‖∑ i ∈ B, a i • b i‖
        ≤ C₀ * (ε / (C₀ + 1)) := norm_sum_smul_basis_le b hupp B a hrad.le haB
      _ = ε * (C₀ / (C₀ + 1)) := by ring
      _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).2 (lt_add_one C₀)
      _ = ε := mul_one ε

/-- **Synthesis norm bound in `C₀(γ, 𝕜)`.** Under `‖b i‖ ≤ M`, every `a ∈ C₀(β, 𝕜)` satisfies
`‖∑' i, a i • b i‖ ≤ 256 * √2 * M * K_u(b)^2 * ‖a‖`. -/
theorem norm_tsum_smul_basis_le (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : C₀(β, 𝕜)) :
    ‖∑' i, a i • b i‖ ≤ 256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2 * ‖a‖ :=
  le_of_tendsto' (summable_smul_basis b hupp a).hasSum.norm fun B ↦
    norm_sum_smul_basis_le b hupp B a (norm_nonneg a) fun i _ ↦ norm_coe_le_norm a i

/-- **Lindenstrauss–Pełczyński coordinate isomorphism on `C₀`.** Every semi-normalized unconditional
Schauder basis `b` of `C₀(γ, 𝕜)` indexed by `β` induces a topological linear isomorphism
`coordEquivZeroAtInfty b hb : C₀(γ, 𝕜) ≃L[𝕜] C₀(β, 𝕜)` sending `f ↦ (b.coord i f)_{i ∈ β}` with
inverse `a ↦ ∑' i, a i • b i`. -/
def coordEquivZeroAtInfty (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜))
    (hb : b.IsSeminormalized) : C₀(γ, 𝕜) ≃L[𝕜] C₀(β, 𝕜) := by
  have hb' := b.isSeminormalized_iff.mp hb
  let hlow : ∀ i, hb'.1.choose ≤ ‖b i‖ := hb'.1.choose_spec.2
  let M := max hb'.2.choose 0
  have hupp : ∀ i, ‖b i‖ ≤ M := fun i ↦ (hb'.2.choose_spec i).trans (le_max_left _ _)
  let Θ := b.coordToZeroAtInfty hb'.1.choose_spec.1 hlow
  let Ψ : C₀(β, 𝕜) →L[𝕜] C₀(γ, 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ ∑' i, a i • b i
        map_add' := fun a₁ a₂ ↦ by
          have hadd : (fun i ↦ (a₁ + a₂) i • b i) = fun i ↦ a₁ i • b i + a₂ i • b i := by
            ext i η; simp [add_mul]
          rw [hadd]
          exact (summable_smul_basis b hupp a₁).tsum_add (summable_smul_basis b hupp a₂)
        map_smul' := fun c a ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact (summable_smul_basis b hupp a).tsum_const_smul c }
      (256 * √2 * M * (b.nnNormProjBound : ℝ) ^ 2) (fun a ↦ norm_tsum_smul_basis_le b hupp a)
  refine ContinuousLinearEquiv.ofContinuousLinearMap Θ Ψ
    (ContinuousLinearMap.ext fun a ↦ ?_) (ContinuousLinearMap.ext fun f ↦ ?_)
  · ext j
    change Θ (Ψ a) j = a j
    rw [UnconditionalSchauderBasis.coordToZeroAtInfty_apply]
    exact b.coord_eq_of_hasSum (summable_smul_basis b hupp a).hasSum j
      (by simp [SummationFilter.support_eq_univ])
  · have hΘ : (fun i ↦ (Θ f) i • b i) = fun i ↦ b.coord i f • b i := by
      ext i η; rw [UnconditionalSchauderBasis.coordToZeroAtInfty_apply]
    change ∑' i, (Θ f) i • b i = f
    exact (summable_smul_basis b hupp (Θ f)).hasSum.unique (hΘ.symm ▸ b.expansion f)

/-- Evaluating `coordEquivZeroAtInfty b hb f` at index `i` equals `b.coord i f`. -/
@[simp, grind =]
theorem coordEquivZeroAtInfty_apply (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜))
    (hb : b.IsSeminormalized) (f : C₀(γ, 𝕜)) (i : β) :
    coordEquivZeroAtInfty b hb f i = b.coord i f := by simp [coordEquivZeroAtInfty]

/-- The inverse of `coordEquivZeroAtInfty b hb` sends `a : C₀(β, 𝕜)` to `∑' i, a i • b i`. -/
@[simp, grind =]
theorem coordEquivZeroAtInfty_symm_apply (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜))
    (hb : b.IsSeminormalized) (a : C₀(β, 𝕜)) :
    (coordEquivZeroAtInfty b hb).symm a = ∑' i, a i • b i := by simp [coordEquivZeroAtInfty]

/-- `coordEquivZeroAtInfty b hb` maps each basis vector `b i` to
`ZeroAtInftyContinuousMap.single i 1`. -/
@[simp, grind =]
theorem coordEquivZeroAtInfty_apply_basis [DecidableEq β]
    (b : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)) (hb : b.IsSeminormalized) (i : β) :
    coordEquivZeroAtInfty b hb (b i) = single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp [b.ortho]
  · simp [b.ortho, hj]

/-- Every semi-normalized unconditional Schauder basis of `C₀(β, 𝕜)` is equivalent to the canonical
unit coordinate basis `ZeroAtInftyContinuousMap.unconditionalBasis`. -/
theorem isEquivalent_unconditionalBasis [DecidableEq β]
    (b : UnconditionalSchauderBasis β 𝕜 C₀(β, 𝕜)) (hb : b.IsSeminormalized) :
    b.IsEquivalent unconditionalBasis :=
  (b.isEquivalent_def unconditionalBasis).mpr ⟨coordEquivZeroAtInfty b hb, fun i ↦ by
    rw [unconditionalBasis_apply, coordEquivZeroAtInfty_apply_basis]⟩

/-- Any two semi-normalized unconditional Schauder bases of `C₀(γ, 𝕜)` and `C₀(γ', 𝕜)` indexed by
the same discrete type `β` are equivalent (with no `[DecidableEq]` assumption). -/
theorem isEquivalent_of_isSeminormalized {γ' : Type*}
    [TopologicalSpace γ'] [DiscreteTopology γ']
    {b₁ : UnconditionalSchauderBasis β 𝕜 C₀(γ, 𝕜)}
    {b₂ : UnconditionalSchauderBasis β 𝕜 C₀(γ', 𝕜)}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) :
    b₁.IsEquivalent b₂ := by
  classical
  refine (b₁.isEquivalent_def b₂).mpr
    ⟨(coordEquivZeroAtInfty b₁ hb₁).trans (coordEquivZeroAtInfty b₂ hb₂).symm, fun i ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, coordEquivZeroAtInfty_apply_basis,
    ContinuousLinearEquiv.symm_apply_eq, coordEquivZeroAtInfty_apply_basis]

/-- **Lindenstrauss–Pełczyński theorem for `C₀`.** Every discrete `C₀(β, 𝕜)` space over `ℝ` or `ℂ`
has a unique normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis : HasUniqueUnconditionalBasis β 𝕜 C₀(β, 𝕜) :=
  hasUniqueUnconditionalBasis_def.mpr fun _ _ hb₁ hb₂ ↦
    isEquivalent_of_isSeminormalized hb₁.isSeminormalized hb₂.isSeminormalized

/-- Every discrete `C₀(β, 𝕜)` space over `ℝ` or `ℂ` has a permutatively unique normalized
unconditional basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 C₀(β, 𝕜) :=
  hasUniqueUnconditionalBasis.hasPermutativelyUniqueUnconditionalBasis

end LindenstraussPelczynskiZeroAtInfty

end ZeroAtInftyContinuousMap

/-! ### Section 3: Isomorphic transport and non-isomorphism -/

namespace lp

section TriadTransport

variable {β 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any normed space topologically linearly isomorphic to `ℓ^1(β, 𝕜)` over `ℝ` or `ℂ` has a unique
normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one (e : ℓ^1(β, 𝕜) ≃L[𝕜] X) :
    HasUniqueUnconditionalBasis β 𝕜 X :=
  hasUniqueUnconditionalBasis_one.of_continuousLinearEquiv e

/-- Any normed space topologically linearly isomorphic to `ℓ^1(β, 𝕜)` over `ℝ` or `ℂ` has a
permutatively unique normalized unconditional basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv_one
    (e : ℓ^1(β, 𝕜) ≃L[𝕜] X) : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X :=
  hasPermutativelyUniqueUnconditionalBasis_one.of_continuousLinearEquiv e

/-- In a Banach space topologically linearly isomorphic to `ℓ^1(β, 𝕜)` over `ℝ` or `ℂ`, any two
semi-normalized unconditional Schauder bases indexed by `β` are equivalent. -/
theorem isEquivalent_of_continuousLinearEquiv_one [CompleteSpace X] (e : ℓ^1(β, 𝕜) ≃L[𝕜] X)
    {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ :=
  (hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one e).isEquivalent_of_isSeminormalized
    hb₁ hb₂

end TriadTransport

/-- **`ℓ^1(ℕ, 𝕜)` and `ℓ^2(ℕ, 𝕜)` are topologically non-isomorphic.** `ℓ^2(ℕ, 𝕜)` is reflexive
whereas `ℓ^1(ℕ, 𝕜)` is not. -/
theorem isEmpty_continuousLinearEquiv_one_two {𝕜 : Type*} [RCLike 𝕜] :
    IsEmpty (ℓ^1(ℕ, 𝕜) ≃L[𝕜] ℓ^2(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_surjective_inclusionInDoubleDual_one
    (e.surjective_inclusionInDoubleDual_iff.mpr
      (surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top))⟩

end lp

namespace ZeroAtInftyContinuousMap

section TriadTransport

variable {β 𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace β] [DiscreteTopology β]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any normed space topologically linearly isomorphic to `C₀(β, 𝕜)` over `ℝ` or `ℂ` has a unique
normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_of_continuousLinearEquiv (e : C₀(β, 𝕜) ≃L[𝕜] X) :
    HasUniqueUnconditionalBasis β 𝕜 X :=
  hasUniqueUnconditionalBasis.of_continuousLinearEquiv e

/-- Any normed space topologically linearly isomorphic to `C₀(β, 𝕜)` over `ℝ` or `ℂ` has a
permutatively unique normalized unconditional basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv
    (e : C₀(β, 𝕜) ≃L[𝕜] X) : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X :=
  hasPermutativelyUniqueUnconditionalBasis.of_continuousLinearEquiv e

/-- In a Banach space topologically linearly isomorphic to `C₀(β, 𝕜)` over `ℝ` or `ℂ`, any two
semi-normalized unconditional Schauder bases indexed by `β` are equivalent. -/
theorem isEquivalent_of_continuousLinearEquiv [CompleteSpace X] (e : C₀(β, 𝕜) ≃L[𝕜] X)
    {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ :=
  (hasUniqueUnconditionalBasis_of_continuousLinearEquiv e).isEquivalent_of_isSeminormalized
    hb₁ hb₂

end TriadTransport

section PairwiseNonIso

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **`C₀(ℕ, 𝕜)` and `ℓ^2(ℕ, 𝕜)` are topologically non-isomorphic.** `ℓ^2(ℕ, 𝕜)` is reflexive
whereas `C₀(ℕ, 𝕜)` is not. -/
theorem isEmpty_continuousLinearEquiv_lp_two : IsEmpty (C₀(ℕ, 𝕜) ≃L[𝕜] ℓ^2(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_surjective_inclusionInDoubleDual
    (e.surjective_inclusionInDoubleDual_iff.mpr
      (lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top))⟩

/-- **`C₀(ℕ, 𝕜)` and `ℓ^1(ℕ, 𝕜)` are topologically non-isomorphic.** Any isomorphism
`C₀(ℕ, 𝕜) ≃L[𝕜] ℓ^1(ℕ, 𝕜)` would map the canonical basis of `C₀(ℕ, 𝕜)` to a semi-normalized
unconditional basis of `ℓ^1(ℕ, 𝕜)`, which by Lindenstrauss–Pełczyński rigidity is equivalent to the
boundedly complete canonical basis of `ℓ^1(ℕ, 𝕜)`, contradicting the failure of bounded
completeness on `C₀(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_lp_one : IsEmpty (C₀(ℕ, 𝕜) ≃L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  refine ⟨fun U ↦ ?_⟩
  let u₀ : UnconditionalSchauderBasis ℕ 𝕜 C₀(ℕ, 𝕜) := unconditionalBasis
  let u₁ : UnconditionalSchauderBasis ℕ 𝕜 ℓ^1(ℕ, 𝕜) := lp.unconditionalBasis ENNReal.one_ne_top
  have hu₀_semi : (u₀.map U).IsSeminormalized :=
    isNormalized_unconditionalBasis.isSeminormalized.map U
  have hequiv_u : u₀.IsEquivalent u₁ :=
    (u₀.isEquivalent_map_right U).trans (lp.isEquivalent_unconditionalBasis_one (u₀.map U) hu₀_semi)
  have hequiv_schauder : u₀.toSchauderBasis.IsEquivalent u₁.toSchauderBasis :=
    (u₀.toSchauderBasis.isEquivalent_def u₁.toSchauderBasis).mpr ⟨hequiv_u.equiv, fun n ↦ by
      rw [UnconditionalSchauderBasis.coe_toSchauderBasis,
        UnconditionalSchauderBasis.coe_toSchauderBasis]
      exact hequiv_u.equiv_apply_basis n⟩
  exact not_isBoundedlyComplete_toSchauderBasis_unconditionalBasis
    ((SchauderBasis.IsEquivalent.isBoundedlyComplete_iff hequiv_schauder).mpr
      (lp.isBoundedlyComplete_toSchauderBasis_unconditionalBasis ENNReal.one_ne_top))

end PairwiseNonIso

end ZeroAtInftyContinuousMap

namespace lp

section TriadTwoTransport

variable {β 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any normed space topologically linearly isomorphic to `ℓ^2(β, 𝕜)` over `ℝ` or `ℂ` has a unique
normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two (e : ℓ^2(β, 𝕜) ≃L[𝕜] X) :
    HasUniqueUnconditionalBasis β 𝕜 X :=
  hasUniqueUnconditionalBasis_two.of_continuousLinearEquiv e

/-- Any normed space topologically linearly isomorphic to `ℓ^2(β, 𝕜)` over `ℝ` or `ℂ` has a
permutatively unique normalized unconditional basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_of_continuousLinearEquiv_two
    (e : ℓ^2(β, 𝕜) ≃L[𝕜] X) : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X :=
  hasPermutativelyUniqueUnconditionalBasis_two.of_continuousLinearEquiv e

/-- In a Banach space topologically linearly isomorphic to `ℓ^2(β, 𝕜)` over `ℝ` or `ℂ`, any two
semi-normalized unconditional Schauder bases indexed by `β` are equivalent. -/
theorem isEquivalent_of_continuousLinearEquiv_two [CompleteSpace X] (e : ℓ^2(β, 𝕜) ≃L[𝕜] X)
    {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ :=
  (hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two e).isEquivalent_of_isSeminormalized
    hb₁ hb₂

end TriadTwoTransport

end lp

namespace NormedSpace

section ClassicalTriadUnified

variable {β 𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace β] [DiscreteTopology β]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Unconditional basis rigidity of the classical triad (`{c_0, ℓ^1, ℓ^2}`).** Every normed space
`X` over `ℝ` or `ℂ` that is topologically `𝕜`-linearly isomorphic to `C₀(β, 𝕜)`, `ℓ^1(β, 𝕜)`, or
`ℓ^2(β, 𝕜)` has a unique normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_of_classical_triad
    (h : Nonempty (X ≃L[𝕜] C₀(β, 𝕜)) ∨ Nonempty (X ≃L[𝕜] ℓ^1(β, 𝕜)) ∨
      Nonempty (X ≃L[𝕜] ℓ^2(β, 𝕜))) :
    HasUniqueUnconditionalBasis β 𝕜 X := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv e.symm
  · exact lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one e.symm
  · exact lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two e.symm

/-- Every normed space `X` over `ℝ` or `ℂ` topologically `𝕜`-linearly isomorphic to `C₀(β, 𝕜)`,
`ℓ^1(β, 𝕜)`, or `ℓ^2(β, 𝕜)` has a permutatively unique normalized unconditional basis indexed by
`β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_of_classical_triad
    (h : Nonempty (X ≃L[𝕜] C₀(β, 𝕜)) ∨ Nonempty (X ≃L[𝕜] ℓ^1(β, 𝕜)) ∨
      Nonempty (X ≃L[𝕜] ℓ^2(β, 𝕜))) :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 X :=
  (hasUniqueUnconditionalBasis_of_classical_triad h).hasPermutativelyUniqueUnconditionalBasis

/-- In any Banach space `X` over `ℝ` or `ℂ` topologically `𝕜`-linearly isomorphic to `C₀(β, 𝕜)`,
`ℓ^1(β, 𝕜)`, or `ℓ^2(β, 𝕜)`, any two semi-normalized unconditional Schauder bases indexed by `β`
are equivalent. -/
theorem isEquivalent_of_isSeminormalized_of_classical_triad [CompleteSpace X]
    (h : Nonempty (X ≃L[𝕜] C₀(β, 𝕜)) ∨ Nonempty (X ≃L[𝕜] ℓ^1(β, 𝕜)) ∨
      Nonempty (X ≃L[𝕜] ℓ^2(β, 𝕜)))
    {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ :=
  (hasUniqueUnconditionalBasis_of_classical_triad h).isEquivalent_of_isSeminormalized hb₁ hb₂

end ClassicalTriadUnified

end NormedSpace

end

end
