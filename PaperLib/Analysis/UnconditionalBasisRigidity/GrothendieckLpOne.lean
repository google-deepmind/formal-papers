module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

import PaperLib.Analysis.BanachLocalTheory.Kahane
import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Cotype `2` of `ℓ^1`, Grothendieck Multiplier Inequality, and Lindenstrauss–Pełczyński Rigidity

This module establishes the sharp Rademacher cotype `2` of `ℓ^1(γ, 𝕜)` with constant `√2`, the
Grothendieck biorthogonal multiplier inequality on `ℓ^1(γ, 𝕜)`, complemented `ℓ^1(β, 𝕜)` subspaces
spanned by ambient uniformly unconditional biorthogonal systems, and the Lindenstrauss–Pełczyński
unconditional basis rigidity theorem for `ℓ^1(β, 𝕜)` over real or complex scalars.

## Main declarations

- `TauCeti.norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one`,
  `TauCeti.sqrt_two_mul_rademacherMoment_one_le_sqrt_two_mul_rademacherSecondMoment`,
  `TauCeti.norm_toLp_two_le_sqrt_two_mul_rademacherSecondMoment_lp_one`,
  `TauCeti.hasCotype_lp_one_sqrt_two`: sharp Rademacher cotype `2` of `ℓ^1(γ, 𝕜)` with constant
  `√2`.
- `lp.sum_norm_apply_le_of_biorthogonal_lp_one`,
  `lp.sum_abs_apply_le_of_biorthogonal_lp_one_real`: Grothendieck biorthogonal multiplier
  inequality on `ℓ^1(γ, 𝕜)` (constant `16 √2 K^2 / δ` over `ℝ` or `ℂ`, `8 √2 K^2 / δ` over `ℝ`).
- `lp.memℓp_one_of_biorthogonal`, `lp.biorthogonalSynthesisLpOne`,
  `lp.biorthogonalAnalysisLpOne`, `lp.biorthogonalProjectionLpOne`,
  `lp.biorthogonalRangeEquivLpOne`: complemented `ℓ^1(β, 𝕜)` subspaces spanned by ambient
  uniformly unconditional biorthogonal systems in `ℓ^1(γ, 𝕜)`.
- `lp.memℓp_coord_one`, `lp.norm_coord_lp_one_le`, `lp.summable_norm_smul_basis_lp_one`,
  `lp.summable_smul_basis_lp_one`,
  `lp.norm_tsum_smul_basis_lp_one_le`, `lp.coordEquivLpOne`,
  `lp.isEquivalent_unconditionalBasis_one`, `lp.isEquivalent_of_isSeminormalized_lp_one`,
  `lp.hasUniqueUnconditionalBasis_one`, `lp.hasPermutativelyUniqueUnconditionalBasis_one`:
  Lindenstrauss–Pełczyński unconditional basis rigidity of `ℓ^1`.
-/

public section

noncomputable section

open Finset Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp ZeroAtInfty

/-! ### Section 1: Rademacher cotype `2` of `ℓ^1(γ, 𝕜)` -/

namespace TauCeti

section LpOneCotypeTwo

variable {𝕜 γ I : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- **Sharp `L^1` Rademacher cotype `2` bound on `ℓ^1(γ, 𝕜)`.** For every finite family
`z : I → ℓ^1(γ, 𝕜)` over `ℝ` or `ℂ`,
`(∑ i, ‖z i‖^2)^(1/2) ≤ √2 * rademacherMomentKhintchine 1 z`. -/
theorem norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one (z : I → ℓ^1(γ, 𝕜)) :
    ‖WithLp.toLp 2 z‖ ≤ √2 * rademacherMomentKhintchine 1 z := by
  classical
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have htrunc (F : Finset γ) :
      ‖WithLp.toLp 2 (fun i ↦ ∑ η ∈ F, ‖z i η‖)‖ ≤ √2 * rademacherMomentKhintchine 1 z := by
    let u : γ → PiLp 2 (fun _ : I ↦ ℝ) := fun η ↦ WithLp.toLp 2 (fun i ↦ ‖z i η‖)
    have hsum_eq : WithLp.toLp 2 (fun i ↦ ∑ η ∈ F, ‖z i η‖) = ∑ η ∈ F, u η := by ext i; simp [u]
    calc ‖WithLp.toLp 2 (fun i ↦ ∑ η ∈ F, ‖z i η‖)‖
        = ‖∑ η ∈ F, u η‖ := by rw [hsum_eq]
      _ ≤ ∑ η ∈ F, ‖u η‖ := norm_sum_le F u
      _ ≤ ∑ η ∈ F, √2 * rademacherMomentKhintchine 1 (fun i ↦ z i η) := sum_le_sum fun η _ ↦ by
          have hnorm_u : ‖u η‖ = ‖WithLp.toLp 2 (fun i ↦ z i η)‖ := by
            simpa [u] using PiLp.norm_norm (WithLp.toLp 2 (fun i ↦ z i η))
          have hkh :=
            PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
              (fun i ↦ z i η)
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2, mul_comm] at hkh
          rwa [hnorm_u]
      _ = √2 * ∑ η ∈ F, 𝔼 ε : I → ℤˣ, ‖∑ i, ε i • z i η‖ := by
          rw [← mul_sum]; congr 1; refine sum_congr rfl fun η _ ↦ ?_
          rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]; simp_rw [Real.rpow_one]
      _ = √2 * 𝔼 ε : I → ℤˣ, ∑ η ∈ F, ‖(∑ i, ε i • z i : ℓ^1(γ, 𝕜)) η‖ := by
          rw [← expect_sum_comm]
          congr 1; refine expect_congr rfl fun ε _ ↦ sum_congr rfl fun η _ ↦ ?_
          have happly : (∑ i, ε i • z i : ℓ^1(γ, 𝕜)) η = ∑ i, ε i • z i η := by
            rw [← lp.evalCLM_apply (𝕜 := 𝕜) η, map_sum]; simp [Units.smul_def]
          rw [happly]
      _ ≤ √2 * 𝔼 ε : I → ℤˣ, ‖∑ i, ε i • z i‖ := by
          gcongr with ε; simpa using lp.sum_rpow_le_norm_rpow one_pos (∑ i, ε i • z i) F
      _ = √2 * rademacherMomentKhintchine 1 z := by
          rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]; simp_rw [Real.rpow_one]
  have htend_sq : Tendsto
      (fun F : Finset γ ↦ ‖WithLp.toLp 2 (fun i ↦ ∑ η ∈ F, ‖z i η‖)‖ ^ 2)
      atTop (𝓝 (‖WithLp.toLp 2 z‖ ^ 2)) := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    refine tendsto_finsetSum univ fun i _ ↦ ?_
    have hnorm_sum (F : Finset γ) :
        ‖(WithLp.toLp 2 (fun j ↦ ∑ η ∈ F, ‖z j η‖)).ofLp i‖ = ∑ η ∈ F, ‖z i η‖ :=
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
    simp_rw [hnorm_sum]
    exact Filter.Tendsto.pow (lp.hasSum_norm_one (z i)) 2
  have htend : Tendsto
      (fun F : Finset γ ↦ ‖WithLp.toLp 2 (fun i ↦ ∑ η ∈ F, ‖z i η‖)‖)
      atTop (𝓝 ‖WithLp.toLp 2 z‖) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
    rw [Real.sqrt_sq (PiLp.norm_nonneg' _)] at h
    exact h.congr fun F ↦ Real.sqrt_sq (PiLp.norm_nonneg' _)
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-- Cauchy–Schwarz comparison
`√2 * rademacherMomentKhintchine 1 z ≤ √2 * rademacherSecondMoment z` on `ℓ^1(γ, 𝕜)`. -/
theorem sqrt_two_mul_rademacherMoment_one_le_sqrt_two_mul_rademacherSecondMoment
    (z : I → ℓ^1(γ, 𝕜)) :
    √2 * rademacherMomentKhintchine 1 z ≤ √2 * rademacherSecondMoment z :=
  mul_le_mul_of_nonneg_left (rademacherMoment_one_le_rademacherSecondMoment z)
    (Real.sqrt_nonneg 2)

/-- **Sharp `L^2` Rademacher cotype `2` bound on `ℓ^1(γ, 𝕜)`.** For every finite family
`z : I → ℓ^1(γ, 𝕜)`, `‖WithLp.toLp 2 z‖ ≤ √2 * rademacherSecondMoment z`. -/
theorem norm_toLp_two_le_sqrt_two_mul_rademacherSecondMoment_lp_one (z : I → ℓ^1(γ, 𝕜)) :
    ‖WithLp.toLp 2 z‖ ≤ √2 * rademacherSecondMoment z :=
  (norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one z).trans
    (sqrt_two_mul_rademacherMoment_one_le_sqrt_two_mul_rademacherSecondMoment z)

end LpOneCotypeTwo

/-- Every sequence space `ℓ^1(γ, 𝕜)` over `ℝ` or `ℂ` has Rademacher cotype `2` with sharp constant
`√2`. -/
theorem hasCotype_lp_one_sqrt_two {𝕜 γ : Type*} [RCLike 𝕜] :
    HasCotype ℓ^1(γ, 𝕜) 2 (Real.toNNReal √2) := by
  rw [hasCotype_iff]; intro n z
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
  exact norm_toLp_two_le_sqrt_two_mul_rademacherSecondMoment_lp_one z

end TauCeti

/-! ### Section 2: Grothendieck biorthogonal multiplier inequality -/

namespace lp

private lemma grothendieck_biorthogonal_core {β γ 𝕜 : Type*} [RCLike 𝕜]
    {g : β → ℓ^1(γ, 𝕜)} {φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜)}
    (hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ 𝕜) _ (Classical.decEq β) j 1) i)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {K : ℝ} (hK : 0 ≤ K)
    (hmult : ∀ (A : Finset β) (t : β → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
      ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)
    {κ : ℝ}
    (hgroth : ∀ [DecidableEq β] [DecidableEq γ] (A : Finset β) (F : Finset γ)
      (M : Matrix A F 𝕜) (C : ℝ),
      (∀ (s : A → 𝕜) (r : F → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖r j‖ ≤ 1) →
        ‖∑ i, ∑ j, M i j * s i * r j‖ ≤ C) →
      ∀ (u : A → EuclideanSpace 𝕜 A) (v : F → EuclideanSpace 𝕜 A),
        (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
        ‖∑ i, ∑ j, M i j * ⟪u i, v j⟫_𝕜‖ ≤ κ * C)
    (A : Finset β) (w : ℓ^1(γ, 𝕜)) :
    ∑ i ∈ A, ‖φ i w‖ ≤ (κ * √2 * K ^ 2 / δ) * ‖w‖ := by
  classical
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hzero (i : β) : φ i w = 0 := by
      have h1 := hmult {i} (fun _ ↦ 1) (by simp) w
      simp only [sum_singleton, one_smul, zero_mul, norm_smul] at h1
      have h2 : ‖φ i w‖ * δ ≤ 0 :=
        (mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg _)).trans h1
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left h2 hδ) (norm_nonneg _))
    simp [hzero]
  · have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have hsqrt2K : 0 < √2 * K := mul_pos hsqrt2 hK_pos
    have hc_pos : 0 < δ / (√2 * K) := div_pos hδ hsqrt2K
    let v : γ → EuclideanSpace 𝕜 A := fun η ↦
      WithLp.toLp 2 (fun i : A ↦ (((δ / (√2 * K) : ℝ) : 𝕜) * φ i.val (lp.single 1 η 1)))
    have hv_norm (η : γ) : ‖v η‖ ≤ 1 := by
      let z : A → ℓ^1(γ, 𝕜) := fun i ↦ φ i.val (lp.single 1 η 1) • g i.val
      have hcot := TauCeti.norm_toLp_two_le_sqrt_two_mul_rademacherMoment_one_lp_one z
      have hrad : TauCeti.rademacherMomentKhintchine 1 z ≤ K := by
        rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
        simp_rw [Real.rpow_one]
        refine expect_le univ_nonempty fun ε _ ↦ ?_
        let t : β → 𝕜 := fun i ↦ if hi : i ∈ A then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 0
        have ht : ∀ i ∈ A, ‖t i‖ ≤ 1 := fun i hi ↦ by
          rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [t, hi, h]
        have hsum_eq : ∑ i : A, ε i • z i = ∑ i ∈ A, t i • φ i (lp.single 1 η 1) • g i := by
          rw [← Finset.sum_attach A (fun i ↦ t i • φ i (lp.single 1 η 1) • g i)]
          exact sum_congr rfl fun i _ ↦ by simp [z, t, Units.smul_def, Int.cast_smul_eq_zsmul]
        rw [hsum_eq]; simpa [lp.norm_single one_pos] using hmult A t ht (lp.single 1 η 1)
      have hlp_le : δ * ‖WithLp.toLp 2 (fun i : A ↦ φ i.val (lp.single 1 η 1))‖ ≤ √2 * K := by
        calc δ * ‖WithLp.toLp 2 (fun i : A ↦ φ i.val (lp.single 1 η 1))‖
            = ‖δ • WithLp.toLp 2 (fun i : A ↦ ‖φ i.val (lp.single 1 η 1)‖)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hδ.le,
                PiLp.norm_norm (WithLp.toLp 2 (fun i : A ↦ φ i.val (lp.single 1 η 1)))]
          _ ≤ ‖WithLp.toLp 2 z‖ := PiLp.norm_mono fun i ↦ by
              change ‖δ * ‖φ i.val (lp.single 1 η 1)‖‖ ≤ ‖φ i.val (lp.single 1 η 1) • g i.val‖
              rw [Real.norm_of_nonneg (mul_nonneg hδ.le (norm_nonneg _)), norm_smul, mul_comm δ]
              exact mul_le_mul_of_nonneg_left (hlow i.val) (norm_nonneg _)
          _ ≤ √2 * TauCeti.rademacherMomentKhintchine 1 z := hcot
          _ ≤ √2 * K := mul_le_mul_of_nonneg_left hrad hsqrt2.le
      have hv_eq : v η = ((δ / (√2 * K) : ℝ) : 𝕜) •
          WithLp.toLp 2 (fun i : A ↦ φ i.val (lp.single 1 η 1)) := by ext i; simp [v]
      rw [hv_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos,
        div_mul_eq_mul_div, div_le_one hsqrt2K]
      exact hlp_le
    let u : A → EuclideanSpace 𝕜 A := fun i ↦ EuclideanSpace.single i 1
    have hu_norm (i : A) : ‖u i‖ ≤ 1 := by
      have hsq : ‖u i‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, sum_eq_single i]
        · simp [u]
        · intro j _ hj; simp [u, hj]
        · intro hi; exact (hi (mem_univ i)).elim
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq.le
    have hinner (i : A) (η : γ) :
        ⟪u i, v η⟫_𝕜 = ((δ / (√2 * K) : ℝ) : 𝕜) * φ i.val (lp.single 1 η 1) := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hθ_ex (i : β) : ∃ θ : 𝕜, ‖θ‖ = 1 ∧ θ * φ i w = ‖φ i w‖ := by
      obtain ⟨ω, hω, hmul⟩ := RCLike.exists_norm_eq_mul_self (φ i w)
      exact ⟨ω, hω, hmul.symm⟩
    choose θ hθ_norm hθ_mul using hθ_ex
    have htrunc (F : Finset γ) :
        (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖ ≤
          κ * (K * ‖w‖) := by
      let M : Matrix A F 𝕜 := Matrix.of fun i η ↦ θ i.val * φ i.val w * g i.val η.val
      have hM_bound : ∀ (s : A → 𝕜) (r : F → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖r j‖ ≤ 1) →
          ‖∑ i : A, ∑ j : F, M i j * s i * r j‖ ≤ K * ‖w‖ := by
        intro s r hs hr
        let t : β → 𝕜 := fun i ↦ if hi : i ∈ A then s ⟨i, hi⟩ * θ i else 0
        have ht : ∀ i ∈ A, ‖t i‖ ≤ 1 := fun i hi ↦ by
          simp only [t, hi, ↓reduceDIte, norm_mul, hθ_norm i, mul_one]; exact hs ⟨i, hi⟩
        let y : ℓ^1(γ, 𝕜) := ∑ i ∈ A, t i • φ i w • g i
        have hy_apply (η : F) : ∑ i : A, M i η * s i * r η = r η * y η.val := by
          have hy_coord : y η.val = ∑ i ∈ A, t i * φ i w * g i η.val := by
            rw [← lp.evalCLM_apply (𝕜 := 𝕜) η.val y, map_sum]
            exact sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
          rw [hy_coord, mul_sum, ← Finset.sum_attach A (fun i ↦ r η * (t i * φ i w * g i η.val))]
          exact sum_congr rfl fun i _ ↦ by
            simp only [M, Matrix.of_apply, t, i.property, ↓reduceDIte]
            ring
        calc ‖∑ i : A, ∑ j : F, M i j * s i * r j‖
            = ‖∑ j : F, r j * y j.val‖ := by rw [sum_comm]; simp_rw [hy_apply]
          _ ≤ ∑ j : F, ‖r j * y j.val‖ := norm_sum_le _ _
          _ ≤ ∑ j : F, ‖y j.val‖ := sum_le_sum fun j _ ↦ by
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hr j)
          _ = ∑ η ∈ F, ‖y η‖ := Finset.sum_attach F (fun η ↦ ‖y η‖)
          _ ≤ ‖y‖ := by simpa using lp.sum_rpow_le_norm_rpow one_pos y F
          _ ≤ K * ‖w‖ := hmult A t ht w
      have hG := hgroth A F M (K * ‖w‖) hM_bound u (fun j ↦ v j.val) hu_norm (fun j ↦ hv_norm j.val)
      have hlhs : ‖∑ i : A, ∑ j : F, M i j * ⟪u i, v j.val⟫_𝕜‖ =
          (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖ := by
        have hsum1 : ∑ i : A, ∑ j : F, M i j * ⟪u i, v j.val⟫_𝕜 =
            ((δ / (√2 * K) : ℝ) : 𝕜) *
              ∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1) := by
          rw [mul_sum, ← Finset.sum_attach A]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, mul_sum, ← Finset.sum_attach F, mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [hinner i j.val]; simp only [M, Matrix.of_apply]; ring
        rw [hsum1, norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos]
      rwa [hlhs] at hG
    have htend : Tendsto
        (fun F : Finset γ ↦
          (δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * ∑ η ∈ F, g i η * φ i (lp.single 1 η 1)‖)
        atTop (𝓝 ((δ / (√2 * K)) * ‖∑ i ∈ A, (θ i * φ i w) * (1 : 𝕜)‖)) := by
      refine Tendsto.const_mul _ (Continuous.tendsto continuous_norm _ |>.comp ?_)
      refine tendsto_finsetSum A fun i _ ↦ Tendsto.const_mul _ ?_
      have hsingle : HasSum (fun η : γ ↦ g i η • lp.single (E := fun _ : γ ↦ 𝕜) 1 η 1) (g i) := by
        simpa [← lp.single_smul, smul_eq_mul, mul_one] using
          lp.hasSum_single ENNReal.one_ne_top (g i)
      have hφ_sum := hsingle.mapL (φ i)
      have hdiag : φ i (g i) = 1 := (hortho i i).trans
        (@Pi.single_eq_same β (fun _ ↦ 𝕜) _ (Classical.decEq β) i 1)
      rw [hdiag] at hφ_sum
      have hφ_sum' : HasSum (fun η : γ ↦ g i η * φ i (lp.single 1 η 1)) 1 := by
        simpa only [map_smul, smul_eq_mul] using hφ_sum
      exact hφ_sum'
    have hlim := le_of_tendsto htend (Eventually.of_forall htrunc)
    have hsum_norm : ‖∑ i ∈ A, (θ i * φ i w) * (1 : 𝕜)‖ = ∑ i ∈ A, ‖φ i w‖ := by
      simp_rw [mul_one, hθ_mul]
      rw [← RCLike.ofReal_sum, RCLike.norm_ofReal,
        abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    rw [hsum_norm] at hlim
    calc ∑ i ∈ A, ‖φ i w‖
        = (√2 * K / δ) * ((δ / (√2 * K)) * ∑ i ∈ A, ‖φ i w‖) := by
          field_simp [hδ.ne', hsqrt2K.ne']
      _ ≤ (√2 * K / δ) * (κ * (K * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hlim (div_nonneg hsqrt2K.le hδ.le)
      _ = (κ * √2 * K ^ 2 / δ) * ‖w‖ := by ring

/-- **Grothendieck biorthogonal multiplier inequality on `ℓ^1(γ, 𝕜)` (`RCLike` scalars).** Given a
biorthogonal system `(g, φ)` in `ℓ^1(γ, 𝕜) × ℓ^1(γ, 𝕜)*` with lower norm bound `0 < δ ≤ ‖g i‖` and
uniform finite scalar multiplier bound `K ≥ 0`, every finite subset `A ⊆ β` and `w ∈ ℓ^1(γ, 𝕜)`
satisfy `∑ i ∈ A, ‖φ i w‖ ≤ (16 * √2 * K^2 / δ) * ‖w‖`. -/
theorem sum_norm_apply_le_of_biorthogonal_lp_one {β γ 𝕜 : Type*} [RCLike 𝕜]
    {g : β → ℓ^1(γ, 𝕜)} {φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜)}
    (hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ 𝕜) _ (Classical.decEq β) j 1) i)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {K : ℝ} (hK : 0 ≤ K)
    (hmult : ∀ (A : Finset β) (t : β → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
      ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)
    (A : Finset β) (w : ℓ^1(γ, 𝕜)) :
    ∑ i ∈ A, ‖φ i w‖ ≤ (16 * √2 * K ^ 2 / δ) * ‖w‖ :=
  grothendieck_biorthogonal_core hortho hδ hlow hK hmult
    (fun _ _ M _ hM _ _ hu hv ↦ Matrix.norm_sum_sum_mul_inner_le_sixteen_mul M hM hu hv) A w

/-- **Grothendieck biorthogonal multiplier inequality on `ℓ^1(γ, ℝ)` (real scalars).** Over `ℝ`,
Grothendieck's real matrix constant `8` sharpens the biorthogonal coordinate bound to
`∑ i ∈ A, ‖φ i w‖ ≤ (8 * √2 * K^2 / δ) * ‖w‖`. -/
theorem sum_abs_apply_le_of_biorthogonal_lp_one_real {β γ : Type*}
    {g : β → ℓ^1(γ, ℝ)} {φ : β → StrongDual ℝ ℓ^1(γ, ℝ)}
    (hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ ℝ) _ (Classical.decEq β) j 1) i)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {K : ℝ} (hK : 0 ≤ K)
    (hmult : ∀ (A : Finset β) (t : β → ℝ), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, ℝ),
      ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)
    (A : Finset β) (w : ℓ^1(γ, ℝ)) :
    ∑ i ∈ A, ‖φ i w‖ ≤ (8 * √2 * K ^ 2 / δ) * ‖w‖ :=
  grothendieck_biorthogonal_core hortho hδ hlow hK hmult
    (fun _ _ M _ hM _ _ hu hv ↦ by
      simpa only [Real.norm_eq_abs] using Matrix.abs_sum_sum_mul_inner_le_eight_mul M
        (fun s r hs hr ↦ by
          simpa only [Real.norm_eq_abs] using hM s r
            (fun i ↦ by simpa only [Real.norm_eq_abs] using hs i)
            (fun j ↦ by simpa only [Real.norm_eq_abs] using hr j)) hu hv) A w

/-! ### Section 3: Complemented `ℓ^1` subspaces -/

section SynthesisOnly

variable {β γ 𝕜 : Type*} [RCLike 𝕜] {g : β → ℓ^1(γ, 𝕜)} {M : ℝ}

private lemma summable_smul_of_norm_le (hupp : ∀ i, ‖g i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    Summable (fun i ↦ a i • g i) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact summable_empty
  · exact .of_norm_bounded ((lp.hasSum_norm_one a).summable.mul_left M) fun i ↦ by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hupp i) (norm_nonneg (a i))

private lemma norm_tsum_smul_le_of_norm_le (hupp : ∀ i, ‖g i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    ‖∑' i, a i • g i‖ ≤ M * ‖a‖ := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [Subsingleton.elim a 0]
  · exact tsum_of_norm_bounded ((lp.hasSum_norm_one a).mul_left M) fun i ↦ by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hupp i) (norm_nonneg (a i))

/-- The **synthesis operator** `S : ℓ^1(β, 𝕜) →L[𝕜] ℓ^1(γ, 𝕜)` sending `a ↦ ∑' i, a i • g i` for a
uniformly bounded family `g : β → ℓ^1(γ, 𝕜)` (`‖g i‖ ≤ M`, `0 ≤ M`). -/
def biorthogonalSynthesisLpOne (hM0 : 0 ≤ M) (hupp : ∀ i, ‖g i‖ ≤ M) :
    ℓ^1(β, 𝕜) →L[𝕜] ℓ^1(γ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' i, a i • g i
      map_add' := fun a b ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_smul_of_norm_le hupp a).tsum_add (summable_smul_of_norm_le hupp b)
      map_smul' := fun c a ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_smul_of_norm_le hupp a).tsum_const_smul c }
    (max M 0) fun a ↦ (norm_tsum_smul_le_of_norm_le hupp a).trans (by rw [max_eq_left hM0])

/-- Evaluating `biorthogonalSynthesisLpOne hM0 hupp` at `a : ℓ^1(β, 𝕜)` gives `∑' i, a i • g i`. -/
@[simp, grind =]
theorem biorthogonalSynthesisLpOne_apply (hM0 : 0 ≤ M) (hupp : ∀ i, ‖g i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    biorthogonalSynthesisLpOne hM0 hupp a = ∑' i, a i • g i := (rfl)

/-- Operator norm bound `‖S‖ ≤ M` for `biorthogonalSynthesisLpOne`. -/
theorem norm_biorthogonalSynthesisLpOne_le (hM0 : 0 ≤ M) (hupp : ∀ i, ‖g i‖ ≤ M) :
    ‖biorthogonalSynthesisLpOne hM0 hupp‖ ≤ M :=
  (biorthogonalSynthesisLpOne hM0 hupp).opNorm_le_bound hM0 (norm_tsum_smul_le_of_norm_le hupp)

end SynthesisOnly

section AnalysisOnly

variable {β γ 𝕜 : Type*} [RCLike 𝕜] {g : β → ℓ^1(γ, 𝕜)} {φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜)}
  (hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ 𝕜) _ (Classical.decEq β) j 1) i)
  {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {K : ℝ} (hK : 0 ≤ K)
  (hmult : ∀ (A : Finset β) (t : β → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
    ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)

include hortho hδ hlow hK hmult

/-- Coordinate summability into `ℓ^1(β, 𝕜)` for an ambient uniformly unconditional biorthogonal
system `(g, φ)` in `ℓ^1(γ, 𝕜)`. -/
theorem memℓp_one_of_biorthogonal (w : ℓ^1(γ, 𝕜)) : Memℓp (fun i ↦ φ i w) 1 := by
  refine (memℓp_gen_iff one_pos).2
    (summable_of_sum_le (c := (16 * √2 * K ^ 2 / δ) * ‖w‖) (fun _ ↦ by positivity) fun A ↦ ?_)
  simpa using sum_norm_apply_le_of_biorthogonal_lp_one hortho hδ hlow hK hmult A w

/-- The **analysis operator** `R : ℓ^1(γ, 𝕜) →L[𝕜] ℓ^1(β, 𝕜)` sending `w ↦ (φ i w)_{i ∈ β}` for an
ambient uniformly unconditional biorthogonal system `(g, φ)` in `ℓ^1(γ, 𝕜)`. -/
def biorthogonalAnalysisLpOne : ℓ^1(γ, 𝕜) →L[𝕜] ℓ^1(β, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun i ↦ φ i w, memℓp_one_of_biorthogonal hortho hδ hlow hK hmult w⟩
      map_add' := fun x y ↦ by ext i; exact map_add (φ i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (φ i) c x }
    (16 * √2 * K ^ 2 / δ) fun w ↦
      lp.norm_le_of_forall_sum_le one_pos (by positivity) fun A ↦ by
        simpa using sum_norm_apply_le_of_biorthogonal_lp_one hortho hδ hlow hK hmult A w

/-- Definitional formula for `biorthogonalAnalysisLpOne` as an element of `ℓ^1(β, 𝕜)`. -/
theorem biorthogonalAnalysisLpOne_def (w : ℓ^1(γ, 𝕜)) :
    biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w =
      ⟨fun i ↦ φ i w, memℓp_one_of_biorthogonal hortho hδ hlow hK hmult w⟩ := (rfl)

/-- The `i`-th coordinate of `biorthogonalAnalysisLpOne` applied to `w` equals `φ i w`. -/
@[simp, grind =]
theorem biorthogonalAnalysisLpOne_apply (w : ℓ^1(γ, 𝕜)) (i : β) :
    biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w i = φ i w := (rfl)

/-- Operator norm bound `‖R‖ ≤ 16 * √2 * K^2 / δ` for `biorthogonalAnalysisLpOne`. -/
theorem norm_biorthogonalAnalysisLpOne_le :
    ‖biorthogonalAnalysisLpOne hortho hδ hlow hK hmult‖ ≤ 16 * √2 * K ^ 2 / δ :=
  (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult).opNorm_le_bound (by positivity) fun w ↦
    lp.norm_le_of_forall_sum_le one_pos (by positivity) fun A ↦ by
      simpa using sum_norm_apply_le_of_biorthogonal_lp_one hortho hδ hlow hK hmult A w

end AnalysisOnly

section ComplementedProjection

variable {β γ 𝕜 : Type*} [RCLike 𝕜] {g : β → ℓ^1(γ, 𝕜)} {φ : β → StrongDual 𝕜 ℓ^1(γ, 𝕜)}
  (hortho : ∀ i j, φ i (g j) = (@Pi.single β (fun _ ↦ 𝕜) _ (Classical.decEq β) j 1) i)
  {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖g i‖) {M : ℝ} (hM0 : 0 ≤ M) (hupp : ∀ i, ‖g i‖ ≤ M)
  {K : ℝ} (hK : 0 ≤ K)
  (hmult : ∀ (A : Finset β) (t : β → 𝕜), (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ w : ℓ^1(γ, 𝕜),
    ‖∑ i ∈ A, t i • φ i w • g i‖ ≤ K * ‖w‖)

include hortho hδ hlow hM0 hupp hK hmult

/-- Left-inverse identity `R ∘ S = id` on `ℓ^1(β, 𝕜)`. -/
@[simp, grind =]
theorem biorthogonalAnalysisLpOne_comp_biorthogonalSynthesisLpOne :
    (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult).comp
        (biorthogonalSynthesisLpOne hM0 hupp) = ContinuousLinearMap.id 𝕜 ℓ^1(β, 𝕜) := by
  classical
  ext a j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    biorthogonalAnalysisLpOne_apply, biorthogonalSynthesisLpOne_apply]
  rw [(φ j).map_tsum (summable_smul_of_norm_le hupp a), tsum_eq_single j]
  · have hdiag : φ j (g j) = 1 := by simpa using hortho j j
    simp [hdiag]
  · intro i hij
    have hoff : φ j (g i) = 0 := by simpa [Ne.symm hij] using hortho j i
    simp [hoff]

/-- The bounded idempotent projection `P = S ∘ R : ℓ^1(γ, 𝕜) →L[𝕜] ℓ^1(γ, 𝕜)` onto the closed
`ℓ^1(β, 𝕜)`-subspace spanned by `(g i)_{i ∈ β}`. -/
def biorthogonalProjectionLpOne : ℓ^1(γ, 𝕜) →L[𝕜] ℓ^1(γ, 𝕜) :=
  (biorthogonalSynthesisLpOne hM0 hupp).comp (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult)

/-- Definitional factorization of `biorthogonalProjectionLpOne` as synthesis composed with
analysis. -/
theorem biorthogonalProjectionLpOne_def :
    biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult =
      (biorthogonalSynthesisLpOne hM0 hupp).comp
        (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult) := (rfl)

/-- Evaluating `biorthogonalProjectionLpOne` at `w` gives the series `∑' i, φ i w • g i`. -/
@[simp, grind =]
theorem biorthogonalProjectionLpOne_apply (w : ℓ^1(γ, 𝕜)) :
    biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult w = ∑' i, φ i w • g i := (rfl)

/-- Idempotence `P ∘ P = P` of `biorthogonalProjectionLpOne`. -/
@[simp, grind =]
theorem biorthogonalProjectionLpOne_comp_self :
    (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult).comp
        (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult) =
      biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult := by
  ext w η
  have hRS := DFunLike.congr_fun
    (biorthogonalAnalysisLpOne_comp_biorthogonalSynthesisLpOne hortho hδ hlow hM0 hupp hK hmult)
    (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w)
  simp only [biorthogonalProjectionLpOne_def, ContinuousLinearMap.comp_apply]
  rw [show biorthogonalAnalysisLpOne hortho hδ hlow hK hmult
      (biorthogonalSynthesisLpOne hM0 hupp (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w)) =
    biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w from hRS]

/-- Unconditional expansion `HasSum (fun i ↦ φ i w • g i) (P w)` for every `w ∈ ℓ^1(γ, 𝕜)`. -/
theorem hasSum_biorthogonalProjectionLpOne (w : ℓ^1(γ, 𝕜)) :
    HasSum (fun i ↦ φ i w • g i)
      (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult w) :=
  (summable_smul_of_norm_le hupp (biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w)).hasSum

/-- The range of `P` equals the range of the synthesis map `S`. -/
theorem range_biorthogonalProjectionLpOne_eq_range_synthesis :
    LinearMap.range (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult).toLinearMap =
      LinearMap.range (biorthogonalSynthesisLpOne hM0 hupp).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩; exact ⟨biorthogonalAnalysisLpOne hortho hδ hlow hK hmult w, rfl⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨biorthogonalSynthesisLpOne hM0 hupp a, ?_⟩
    have hRS := DFunLike.congr_fun
      (biorthogonalAnalysisLpOne_comp_biorthogonalSynthesisLpOne hortho hδ hlow hM0 hupp hK hmult) a
    exact congrArg (biorthogonalSynthesisLpOne hM0 hupp) hRS

/-- The range of `biorthogonalProjectionLpOne` is a closed subspace of `ℓ^1(γ, 𝕜)`. -/
theorem isClosed_range_biorthogonalProjectionLpOne :
    IsClosed (LinearMap.range
      (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult).toLinearMap :
      Set ℓ^1(γ, 𝕜)) := by
  let P := biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult
  have hrange : (LinearMap.range P.toLinearMap : Set ℓ^1(γ, 𝕜)) =
      (LinearMap.ker (ContinuousLinearMap.id 𝕜 ℓ^1(γ, 𝕜) - P).toLinearMap : Set ℓ^1(γ, 𝕜)) := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (DFunLike.congr_fun
      (biorthogonalProjectionLpOne_comp_self hortho hδ hlow hM0 hupp hK hmult) w).symm,
      fun hz ↦ ⟨z, hz.symm⟩⟩
  rw [hrange]; exact (ContinuousLinearMap.id 𝕜 ℓ^1(γ, 𝕜) - P).isClosed_ker

/-- Topological linear isomorphism `ℓ^1(β, 𝕜) ≃L[𝕜] ran(P)` onto the complemented subspace spanned
by `(g i)_{i ∈ β}`. -/
def biorthogonalRangeEquivLpOne :
    ℓ^1(β, 𝕜) ≃L[𝕜] LinearMap.range
      (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult).toLinearMap := by
  let S := biorthogonalSynthesisLpOne hM0 hupp
  let R := biorthogonalAnalysisLpOne hortho hδ hlow hK hmult
  let P := biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult
  have hcomp :=
    biorthogonalAnalysisLpOne_comp_biorthogonalSynthesisLpOne hortho hδ hlow hM0 hupp hK hmult
  refine ContinuousLinearEquiv.ofContinuousLinearMap
    (S.codRestrict (LinearMap.range P.toLinearMap) fun a ↦ by
      rw [range_biorthogonalProjectionLpOne_eq_range_synthesis hortho hδ hlow hM0 hupp hK hmult]
      exact ⟨a, rfl⟩)
    (R.comp (LinearMap.range P.toLinearMap).subtypeL)
    (ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
      obtain ⟨w, hw⟩ := z.property
      change P z.val = z.val
      rw [← hw]
      exact DFunLike.congr_fun
        (biorthogonalProjectionLpOne_comp_self hortho hδ hlow hM0 hupp hK hmult) w)
    (ContinuousLinearMap.ext fun a ↦ DFunLike.congr_fun hcomp a)

/-- The underlying `ℓ^1(γ, 𝕜)` vector of `biorthogonalRangeEquivLpOne` at `a` equals
`biorthogonalSynthesisLpOne hM0 hupp a`. -/
@[simp, grind =]
theorem biorthogonalRangeEquivLpOne_coe_apply (a : ℓ^1(β, 𝕜)) :
    (biorthogonalRangeEquivLpOne hortho hδ hlow hM0 hupp hK hmult a : ℓ^1(γ, 𝕜)) =
      biorthogonalSynthesisLpOne hM0 hupp a := (rfl)

/-- The inverse of `biorthogonalRangeEquivLpOne` restricts `biorthogonalAnalysisLpOne` to the
projection range. -/
@[simp, grind =]
theorem biorthogonalRangeEquivLpOne_symm_apply
    (z : LinearMap.range
      (biorthogonalProjectionLpOne hortho hδ hlow hM0 hupp hK hmult).toLinearMap) :
    (biorthogonalRangeEquivLpOne hortho hδ hlow hM0 hupp hK hmult).symm z =
      biorthogonalAnalysisLpOne hortho hδ hlow hK hmult z.val := (rfl)

end ComplementedProjection

/-! ### Section 4: Lindenstrauss–Pełczyński rigidity of `ℓ^1` -/

section LindenstraussPelczynskiLpOne

variable {β γ 𝕜 : Type*} [RCLike 𝕜]

private lemma finite_multiplier_bound_of_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (b : UnconditionalSchauderBasis β 𝕜 X) (A : Finset β) (t : β → 𝕜)
    (ht : ∀ i ∈ A, ‖t i‖ ≤ 1) (w : X) :
    ‖∑ i ∈ A, t i • b.coord i w • b i‖ ≤ (4 * (b.nnNormProjBound : ℝ)) * ‖w‖ := by
  simpa [one_mul, mul_assoc] using
    b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound A zero_le_one ht w

/-- **Lindenstrauss–Pełczyński `ℓ^1` coordinate summability.** For any lower-bounded unconditional
Schauder basis `b` of `ℓ^1(γ, 𝕜)` (`0 < δ ≤ ‖b i‖`), every `x ∈ ℓ^1(γ, 𝕜)` has coordinate family
`(b.coord i x)_{i ∈ β}` in `ℓ^1(β, 𝕜)`. -/
theorem memℓp_coord_one (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) (x : ℓ^1(γ, 𝕜)) :
    Memℓp (fun i ↦ b.coord i x) 1 :=
  memℓp_one_of_biorthogonal b.ortho hδ hlow (by positivity)
    (finite_multiplier_bound_of_basis b) x

/-- **Lindenstrauss–Pełczyński `ℓ^1` coordinate norm bound.** Under `0 < δ ≤ ‖b i‖`, the `ℓ^1(β, 𝕜)`
norm of `(b.coord i x)_{i ∈ β}` is bounded by `(256 * √2 * K_u(b)^2 / δ) * ‖x‖`. -/
theorem norm_coord_lp_one_le (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ i, δ ≤ ‖b i‖) (x : ℓ^1(γ, 𝕜)) :
    ‖(⟨fun i ↦ b.coord i x, memℓp_coord_one b hδ hlow x⟩ : ℓ^1(β, 𝕜))‖ ≤
      (256 * √2 * (b.nnNormProjBound : ℝ) ^ 2 / δ) * ‖x‖ := by
  refine lp.norm_le_of_forall_sum_le one_pos (by positivity) fun A ↦ ?_
  have h := sum_norm_apply_le_of_biorthogonal_lp_one b.ortho hδ hlow
    (K := 4 * (b.nnNormProjBound : ℝ)) (by positivity) (finite_multiplier_bound_of_basis b) A x
  rw [ENNReal.toReal_one, Real.rpow_one]
  calc ∑ i ∈ A, ‖b.coord i x‖ ^ (1 : ℝ)
      = ∑ i ∈ A, ‖b.coord i x‖ := by simp
    _ ≤ (16 * √2 * (4 * (b.nnNormProjBound : ℝ)) ^ 2 / δ) * ‖x‖ := h
    _ = (256 * √2 * (b.nnNormProjBound : ℝ) ^ 2 / δ) * ‖x‖ := by ring

/-- **Absolute synthesis summability in `ℓ^1`.** Under an upper norm bound `‖b i‖ ≤ M`, every
`a ∈ ℓ^1(β, 𝕜)` satisfies `Summable (fun i ↦ ‖a i • b i‖)`. -/
theorem summable_norm_smul_basis_lp_one (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    Summable (fun i ↦ ‖a i • b i‖) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact summable_empty
  · exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hupp i) (norm_nonneg (a i)))
      ((lp.hasSum_norm_one a).summable.mul_left M)

/-- **Unconditional synthesis summability in `ℓ^1`.** Under an upper norm bound `‖b i‖ ≤ M`, every
`a ∈ ℓ^1(β, 𝕜)` gives an unconditionally summable series `∑ i, a i • b i` in `ℓ^1(γ, 𝕜)`. -/
theorem summable_smul_basis_lp_one (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    Summable (fun i ↦ a i • b i) :=
  (summable_norm_smul_basis_lp_one b hupp a).of_norm

/-- **Synthesis norm bound in `ℓ^1`.** Under `‖b i‖ ≤ M`, `‖∑' i, a i • b i‖ ≤ M * ‖a‖` for every
`a ∈ ℓ^1(β, 𝕜)` (including when `β` is empty and `M < 0`, since `‖a‖ = 0`). -/
theorem norm_tsum_smul_basis_lp_one_le (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : ℓ^1(β, 𝕜)) :
    ‖∑' i, a i • b i‖ ≤ M * ‖a‖ :=
  norm_tsum_smul_le_of_norm_le hupp a

/-- **Lindenstrauss–Pełczyński coordinate isomorphism on `ℓ^1`.** Every semi-normalized
unconditional Schauder basis `b` of `ℓ^1(γ, 𝕜)` indexed by `β` induces a topological linear
isomorphism `coordEquivLpOne b hb : ℓ^1(γ, 𝕜) ≃L[𝕜] ℓ^1(β, 𝕜)` sending `x ↦ (b.coord i x)_{i ∈ β}`
with inverse `a ↦ ∑' i, a i • b i`. -/
def coordEquivLpOne (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)) (hb : b.IsSeminormalized) :
    ℓ^1(γ, 𝕜) ≃L[𝕜] ℓ^1(β, 𝕜) := by
  have hb' := b.isSeminormalized_iff.mp hb
  let hlow : ∀ i, hb'.1.choose ≤ ‖b i‖ := hb'.1.choose_spec.2
  let hupp : ∀ i, ‖b i‖ ≤ max hb'.2.choose 0 :=
    fun i ↦ (hb'.2.choose_spec i).trans (le_max_left _ _)
  let R := biorthogonalAnalysisLpOne b.ortho hb'.1.choose_spec.1 hlow (by positivity)
    (finite_multiplier_bound_of_basis b)
  let S := biorthogonalSynthesisLpOne (le_max_right hb'.2.choose 0) hupp
  exact ContinuousLinearEquiv.ofContinuousLinearMap R S
    (biorthogonalAnalysisLpOne_comp_biorthogonalSynthesisLpOne b.ortho hb'.1.choose_spec.1 hlow
      (le_max_right _ _) hupp (by positivity) (finite_multiplier_bound_of_basis b))
    (ContinuousLinearMap.ext fun x ↦
      (summable_smul_of_norm_le hupp (R x)).hasSum.unique (b.expansion x))

/-- The `i`-th coordinate of `coordEquivLpOne b hb x` equals `b.coord i x`. -/
@[simp, grind =]
theorem coordEquivLpOne_apply (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜))
    (hb : b.IsSeminormalized) (x : ℓ^1(γ, 𝕜)) (i : β) :
    coordEquivLpOne b hb x i = b.coord i x := by simp [coordEquivLpOne]

/-- The inverse of `coordEquivLpOne b hb` sends `a : ℓ^1(β, 𝕜)` to `∑' i, a i • b i`. -/
@[simp, grind =]
theorem coordEquivLpOne_symm_apply (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜))
    (hb : b.IsSeminormalized) (a : ℓ^1(β, 𝕜)) :
    (coordEquivLpOne b hb).symm a = ∑' i, a i • b i := by simp [coordEquivLpOne]

/-- `coordEquivLpOne b hb` maps each basis vector `b i` to `lp.single 1 i 1`. -/
@[simp, grind =]
theorem coordEquivLpOne_apply_basis [DecidableEq β] (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜))
    (hb : b.IsSeminormalized) (i : β) :
    coordEquivLpOne b hb (b i) = lp.single 1 i 1 := by
  ext j; rw [coordEquivLpOne_apply, b.ortho, lp.single_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Every semi-normalized unconditional Schauder basis of `ℓ^1(β, 𝕜)` is equivalent to the
canonical unit coordinate basis `lp.unconditionalBasis ENNReal.one_ne_top`. -/
theorem isEquivalent_unconditionalBasis_one [DecidableEq β]
    (b : UnconditionalSchauderBasis β 𝕜 ℓ^1(β, 𝕜)) (hb : b.IsSeminormalized) :
    b.IsEquivalent (lp.unconditionalBasis ENNReal.one_ne_top) :=
  b.isEquivalent_def _ |>.mpr ⟨coordEquivLpOne b hb, fun i ↦ by
    rw [lp.unconditionalBasis_apply, coordEquivLpOne_apply_basis]⟩

/-- Any two semi-normalized unconditional Schauder bases of `ℓ^1(γ, 𝕜)` and `ℓ^1(γ', 𝕜)` indexed by
the same type `β` are equivalent (with no `[DecidableEq]` assumption). -/
theorem isEquivalent_of_isSeminormalized_lp_one {γ' : Type*}
    {b₁ : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ, 𝕜)}
    {b₂ : UnconditionalSchauderBasis β 𝕜 ℓ^1(γ', 𝕜)}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) :
    b₁.IsEquivalent b₂ := by
  classical
  refine (b₁.isEquivalent_def b₂).mpr
    ⟨(coordEquivLpOne b₁ hb₁).trans (coordEquivLpOne b₂ hb₂).symm, fun i ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, coordEquivLpOne_apply_basis,
    ContinuousLinearEquiv.symm_apply_eq, coordEquivLpOne_apply_basis]

/-- **Lindenstrauss–Pełczyński theorem for `ℓ^1`.** Every `ℓ^1(β, 𝕜)` space over `ℝ` or `ℂ` has a
unique normalized unconditional basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_one :
    HasUniqueUnconditionalBasis β 𝕜 ℓ^1(β, 𝕜) :=
  hasUniqueUnconditionalBasis_def.mpr fun _ _ hb₁ hb₂ ↦
    isEquivalent_of_isSeminormalized_lp_one hb₁.isSeminormalized hb₂.isSeminormalized

/-- Every `ℓ^1(β, 𝕜)` space over `ℝ` or `ℂ` has a permutatively unique normalized unconditional
basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_one :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 ℓ^1(β, 𝕜) :=
  hasUniqueUnconditionalBasis_one.hasPermutativelyUniqueUnconditionalBasis

end LindenstraussPelczynskiLpOne

end lp

end

end
