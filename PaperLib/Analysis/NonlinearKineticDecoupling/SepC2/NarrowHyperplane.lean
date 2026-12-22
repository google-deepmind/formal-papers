module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.NarrowMaps

/-!
# Narrow Hyperplane Decoupling for Model Phases

Proves `MeasureTheory.narrowHyperplane_decoupling`: for any `(k + 1)`-dimensional model phase
`modelPhase η σ` and any unit vector `H ∈ ℝ^{k + 2}`, caps in a partial `K⁻¹`-cube tiling whose
unit normals lie in the `C_ang K⁻¹`-neighborhood of `Hᗮ` decouple at the critical exponent
`critExp k` with constant `C_nar * K ^ ((k + 1) * (1 / 2 - 1 / critExp k) + ε / 2)`, assuming
`ModelDecouplingProp m` for all `m < k`.

## Main declarations

- Higher-dimensional narrow regimes (`k = m + 2`): `MeasureTheory.narrow_case2_eigenvector_v`
  (eigenvector tail `diagSignLM σ (modelTail H) = ±modelTail H`) and
  `MeasureTheory.narrow_case3_null_plane_v` (non-eigenvector null-plane tail).
- Main narrow decoupling theorem: `MeasureTheory.narrowHyperplane_decoupling` (combining base
  cases `k = 0, 1` from `NarrowGeometry.lean`, Case 1 from `NarrowMaps.lean`, and Cases 2–3).
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Eigenvector and Null-Plane Regimes (`k = m + 2`) -/

section NarrowCasesTwoThree

/-- **Case 2 (`‖modelTail H‖ > K ^ (-γ)` and `diagSignLM σ (modelTail H) = s_eig • modelTail H`
with `s_eig ∈ {±1}`)**: assuming `ModelDecouplingProp m` and
`γ = min (1 / 16) (ε / (16 * (m + 4)))`, 1D flat-slab slicing in `ξ 0`, `orthQuadSliceCLE`
(`r_flat = 2`) at scale `K ^ (γ - 1)`, and box-packing on fibers yield the critical-exponent
narrow decoupling bound. -/
lemma narrow_case2_eigenvector_v {m : ℕ} (hIH : ModelDecouplingProp m)
    {ε M c_eta A C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hA : 1 ≤ A)
    (hCang : 0 ≤ C_ang) :
    let γ : ℝ := min (1 / 16 : ℝ) (ε / (16 * (m + 4 : ℝ)))
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin (m + 2) → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin (m + 4))), ‖H‖ = 1 → K ^ (-γ) < ‖modelTail H‖ →
              ∀ (s_eig : ℝ), (s_eig = 1 ∨ s_eig = -1) →
                diagSignLM σ (modelTail H) = s_eig • modelTail H →
                ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 3)))),
                  IsPartialCubeTiling (m + 3) K⁻¹ 𝓣 →
                  (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                  ∀ (f : EuclideanSpace ℝ (Fin (m + 3)) →
                    𝓢(EuclideanSpace ℝ (Fin (m + 4)), ℂ)),
                    (∀ c ∈ 𝓣,
                      tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 4)) → ℂ)) ⊆
                        hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
                          (hypersurfaceCube c (A * K⁻¹))) →
                    HypersurfaceDecouplingBound 𝓣 f (critExp (m + 2)) (critExp (m + 2))
                      (C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) *
                        ((1 : ℝ) / 2 - 1 / critExp (m + 2)) + ε / 2)) := by
  intro γ
  let p : ℝ := critExp (m + 2)
  have hp2 : 2 ≤ p := (critExp_gt_two (m + 2)).le
  have hp_pos : 0 < p := by linarith
  have hp_le_m : p ≤ critExp m := critExp_anti (by omega)
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  have hEp_nn : 0 ≤ E_p := by
    dsimp [E_p]; rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le16 : γ ≤ 1 / 16 := min_le_left _ _
  have hγ_le_eps : (m + 3 : ℝ) * γ ≤ ε / 4 := by
    have h1 : γ ≤ ε / (16 * (m + 4 : ℝ)) := min_le_right _ _
    have h2 : (m + 3 : ℝ) * γ ≤ (m + 3 : ℝ) * (ε / (16 * (m + 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (m + 3 : ℝ) / (16 * (m + 4 : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (m + 3 : ℝ) * γ ≤ (m + 3 : ℝ) / (16 * (m + 4 : ℝ)) * ε := by
          simpa [mul_div_assoc, div_mul_eq_mul_div] using h2
      _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = ε / 4 := by ring
  let C₁ : ℝ := (1 + 2 * (M + 1) * ((m + 2 : ℕ) + 1 : ℝ)) * C_ang
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let M_w : ℝ := A + 1
  have hMw_ge1 : 1 ≤ M_w := by linarith
  let R₀ : ℝ := 4 * Real.sqrt (m + 2 : ℝ) + 1
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp [R₀]; linarith [Real.sqrt_nonneg (m + 2 : ℝ)]
  have hR₀_pos : 0 < R₀ := by linarith
  let C_b : ℝ := 2 * C₁ + M + A * Real.sqrt (m + 2 : ℝ)
  have hCb_nn : 0 ≤ C_b := by positivity
  let C_v : ℝ := 1 + (M / 2) * (A / 2 + 1) ^ 2 + (1 / 2 : ℝ) * C_b ^ 2
  have hCv_ge1 : 1 ≤ C_v := by dsimp [C_v]; nlinarith [sq_nonneg (A / 2 + 1), sq_nonneg C_b]
  obtain ⟨B, hB_pos, hB⟩ := decouple_affine_subspace_quad hIH 2 rfl (ε := ε / 4)
    (A := A + 1) (C_v := C_v) (by positivity) (by linarith) hCv_ge1
  let R_fib : ℝ := max 1 (2 * (2 * C₁ + M) + (m + 1 : ℝ) * R₀)
  have hRfib_ge1 : 1 ≤ R_fib := le_max_left _ _
  let C_slab_const : ℝ := (⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
    (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (5 : ℝ) ^ (1 - 2 / p))
  let C_nar : ℝ := C_slab_const * (B * (2 * R_fib + 1) ^ (m + 3))
  have hL1_pos : 0 < cubeCutoffL1Norm 1 := cubeCutoffL1Norm_pos 1
  have hCslab_pos : 0 < C_slab_const := by
    have hceil_pos : (0 : ℝ) < (⌈M_w⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
    positivity
  have hCnar_pos : 0 < C_nar := by positivity
  refine ⟨C_nar, hCnar_pos, fun {K} hK2 η hη σ hσ H hH hv_gt s_eig hs_eig heig 𝓣 h𝓣 hnar f
      hsupp ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hs_abs : |s_eig| = 1 := by rcases hs_eig with rfl | rfl <;> norm_num
  have hv_ne : modelTail H ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_gt
    exact not_lt.mpr (Real.rpow_nonneg hK_pos.le (-γ)) hv_gt
  obtain ⟨b₁, e, τ, hb₁_norm, he_on, horth, hτ, hexp, hDv, hquad⟩ :=
    exists_eigenvector_splitting hσ hv_ne heig
  have hnar1 : ∀ c ∈ 𝓣,
      |H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ -
        H (Fin.last (m + 3))| ≤ C₁ * K⁻¹ := fun c hc ↦ by
    simpa [C₁] using narrow_inner_bound hη hσ h𝓣 hc (hnar c hc)
  let ρ : ℝ := K ^ (γ - 1)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hK_pos _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hKinv_le_ρ : K⁻¹ ≤ ρ := by
    rw [← Real.rpow_neg_one K]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- Uniform fiber constant for each `ξ 0`-slab of width `K⁻¹`.
  let C_fib : ℝ := B * K ^ ((m + 1 : ℝ) * E_p + ε / 4) *
    ((2 * R_fib + 1) ^ (m + 3) * K ^ (ε / 4))
  -- Step 1: 1D flat-slab repartition along `e_0`.
  let u₀ : EuclideanSpace ℝ (Fin (m + 4)) := EuclideanSpace.single (0 : Fin (m + 4)) 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hinner_u₀ : ∀ ξ : EuclideanSpace ℝ (Fin (m + 4)), ⟪ξ, u₀⟫ = ξ 0 := fun ξ ↦ by
    simp [u₀, EuclideanSpace.inner_single_right]
  have hslab := flat_slab_repartition u₀ hu₀_norm (a_lo := -2) (a_hi := 2) (r := K⁻¹)
    (M_w := M_w) (p := p) (C_fib := C_fib) (inv_pos.mpr hK_pos) hMw_ge1 hp2
    𝓣 (fun c ↦ c 0)
    (fun c hc ↦ abs_le.mp (abs_le_two_of_mem_partialCubeTiling h𝓣 hc 0)) f
    (fun c hc ξ hξ ↦ by
      rw [hinner_u₀]
      have h1 := mem_hypersurfaceCube_iff.mp ((mem_hypersurfaceVerticalNbhd_iff.mp
        (hsupp c hc hξ)).1) 0
      simpa [M_w] using h1)
    -- Step 2 & 3 on each slab `T`:
    (fun T hTsub hT0 ↦ by
      by_cases hTe : T = ∅
      · rw [hTe]; exact decouplingBound_empty_of_one_lt (by linarith) (by positivity) f
      obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hTe
      -- Bound `|⟪b₁, capTail c - capTail c₀⟫|` for `c ∈ T`.
      have hb₁_cap : ∀ c ∈ T, |⟪b₁, capTail c - capTail c₀⟫| ≤ (2 * C₁ + M) * ρ := fun c hc ↦ by
        have hdiff := narrow_diff_identity (hnar1 c (hTsub hc)) (hnar1 c₀ (hTsub hc₀))
        have hH0_le : |H 0| ≤ 1 := by
          have : |H 0| ≤ ‖H‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le H (0 : Fin (m + 4))
          linarith
        have hd_diff : |H 0 * (deriv η (c 0) - deriv η (c₀ 0))| ≤ M * K⁻¹ := by
          rw [abs_mul]
          calc |H 0| * |deriv η (c 0) - deriv η (c₀ 0)|
              ≤ 1 * (M * |c 0 - c₀ 0|) :=
                mul_le_mul hH0_le (modelCurve_deriv_bounds hη (c₀ 0) (c 0)).2
                  (abs_nonneg _) zero_le_one
            _ ≤ M * K⁻¹ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hT0 c hc c₀ hc₀) hM
        have hDv_le : ‖modelTail H‖ * |⟪b₁, capTail c - capTail c₀⟫| ≤ (2 * C₁ + M) * K⁻¹ := by
          have hlhs : ‖modelTail H‖ * |⟪b₁, capTail c - capTail c₀⟫| =
              |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| := by
            rw [hDv, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (norm_pos_iff.mpr hv_ne)]
          rw [hlhs]
          calc |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫|
              = |(H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
                    ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫) -
                  H 0 * (deriv η (c 0) - deriv η (c₀ 0))| := by congr 1; ring
            _ ≤ |H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
                    ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| +
                  |H 0 * (deriv η (c 0) - deriv η (c₀ 0))| := abs_sub _ _
            _ ≤ 2 * (C₁ * K⁻¹) + M * K⁻¹ := add_le_add hdiff hd_diff
            _ = (2 * C₁ + M) * K⁻¹ := by ring
        have hKγ_mul : K ^ (-γ) * |⟪b₁, capTail c - capTail c₀⟫| ≤ (2 * C₁ + M) * K⁻¹ :=
          (mul_le_mul_of_nonneg_right hv_gt.le (abs_nonneg _)).trans hDv_le
        have hρ_eq : K⁻¹ / K ^ (-γ) = ρ := by
          dsimp [ρ]; rw [← Real.rpow_neg_one K, ← Real.rpow_sub hK_pos]; congr 1; ring
        rw [← hρ_eq, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hK_pos (-γ))]
        linarith
      -- Map `T` into `[-1, 1]^{m + 1}` via `e` and snap to scale `ρ`.
      let u_map : EuclideanSpace ℝ (Fin (m + 3)) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun c ↦ WithLp.toLp 2 fun j : Fin (m + 1) ↦ R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫
      let π : EuclideanSpace ℝ (Fin (m + 3)) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun c ↦ snapGrid ρ (u_map c)
      have himg : T.image π = (T.image u_map).image (snapGrid ρ) := by ext q; simp [π, u_map]
      have htil : IsPartialCubeTiling (m + 1) ρ (T.image π) := by
        rw [himg]
        refine isPartialCubeTiling_image_snapGrid hρ_pos hρ_le1 (T.image u_map) fun u hu j ↦ ?_
        obtain ⟨c, hcT, rfl⟩ := Finset.mem_image.mp hu
        change |R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hR₀_pos), inv_mul_le_iff₀ hR₀_pos, mul_one]
        calc |⟪e j, capTail c - capTail c₀⟫|
            ≤ ‖e j‖ * ‖capTail c - capTail c₀‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖capTail c‖ + ‖capTail c₀‖) := by
              rw [he_on.1 j]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
          _ ≤ 2 * Real.sqrt (m + 2 : ℝ) + 2 * Real.sqrt (m + 2 : ℝ) := by
              rw [one_mul]
              exact add_le_add
                (by simpa using norm_capTail_le_of_mem_partialCubeTiling h𝓣 (hTsub hcT))
                (by simpa using norm_capTail_le_of_mem_partialCubeTiling h𝓣 (hTsub hc₀))
          _ ≤ R₀ := by dsimp [R₀]; linarith
      -- Outer decoupling via `orthQuadSliceCLE`.
      let T_cle := orthQuadSliceCLE b₁ e hb₁_norm he_on horth hexp s_eig τ (capTail c₀)
        (deriv η (c₀ 0)) hR₀_pos.ne'
      let b_vec := (splitEuclideanCLE (m + 2) 2).symm
        (WithLp.toLp 2 (Fin.snoc
          (fun j : Fin (m + 1) ↦ -R₀⁻¹ * ⟪e j, capTail c₀⟫)
          ((R₀ ^ 2)⁻¹ * (-η (c₀ 0) + deriv η (c₀ 0) * c₀ 0 +
            (1 / 2 : ℝ) * s_eig * ⟪b₁, capTail c₀⟫ ^ 2 +
            (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, capTail c₀⟫ ^ 2))),
         0)
      have houter_raw := hB hp2 hp_le_m hρ_pos hρ_le1 τ hτ T_cle b_vec (T.image π) htil
        (fun q ↦ ∑ c ∈ T.filter fun c ↦ π c = q, f c)
        (fun q _hq ξ hξ ↦ by
          obtain ⟨c, hc_filt, hξc⟩ :=
            Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub (T.filter fun c ↦ π c = q) f hξ)
          obtain ⟨hcT, hπc⟩ := Finset.mem_filter.mp hc_filt
          have hmem := mem_hypersurfaceVerticalNbhd_iff.mp (hsupp c (hTsub hcT) hξc)
          have hvert := orthQuadSlice_vertical_sub η σ b₁ e hb₁_norm he_on horth hexp s_eig τ
            hquad (c₀ 0) (capTail c₀) (deriv η (c₀ 0)) hR₀_pos.ne' ξ
          have htail_norm : ‖modelTail ξ - capTail c‖ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := by
            simpa using norm_modelTail_sub_capTail_le (by linarith) hK_pos hmem.1
          rw [mem_hypersurfaceVerticalNbhd_iff]
          constructor
          · rw [mem_hypersurfaceCube_iff]
            intro j
            rw [hvert.1 j]
            have hsnap := mem_hypersurfaceCube_iff.mp
              (mem_hypersurfaceCube_snapGrid hρ_pos (u_map c)) j
            change |R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - π c j| ≤ ρ / 2 at hsnap
            rw [hπc] at hsnap
            have he_err : |R₀⁻¹ * ⟪e j, modelTail ξ - capTail c⟫| ≤ A * ρ / 2 := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hR₀_pos)]
              have h1 : |⟪e j, modelTail ξ - capTail c⟫| ≤
                  Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := by
                calc |⟪e j, modelTail ξ - capTail c⟫|
                    ≤ ‖e j‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
                  _ = ‖modelTail ξ - capTail c‖ := by rw [he_on.1 j, one_mul]
                  _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := htail_norm
              have hsq_le_R₀ : Real.sqrt (m + 2 : ℝ) ≤ R₀ := by
                dsimp [R₀]; linarith [Real.sqrt_nonneg (m + 2 : ℝ)]
              calc R₀⁻¹ * |⟪e j, modelTail ξ - capTail c⟫|
                  ≤ R₀⁻¹ * (R₀ * (A * ρ / 2)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR₀_pos.le)
                    exact h1.trans (mul_le_mul hsq_le_R₀ (by gcongr) (by positivity) hR₀_pos.le)
                _ = A * ρ / 2 := by field_simp [hR₀_pos.ne']
            have hsplit : R₀⁻¹ * ⟪e j, modelTail ξ - capTail c₀⟫ =
                R₀⁻¹ * ⟪e j, modelTail ξ - capTail c⟫ + R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ := by
              rw [← mul_add, ← inner_add_right]; congr 2; abel
            rw [hsplit]
            calc |R₀⁻¹ * ⟪e j, modelTail ξ - capTail c⟫ +
                    R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j|
                = |R₀⁻¹ * ⟪e j, modelTail ξ - capTail c⟫ +
                    (R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j)| := by congr 1; ring
              _ ≤ |R₀⁻¹ * ⟪e j, modelTail ξ - capTail c⟫| +
                    |R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j| := abs_add_le _ _
              _ ≤ A * ρ / 2 + ρ / 2 := add_le_add he_err hsnap
              _ = (A + 1) * ρ / 2 := by ring
          · rw [hvert.2, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hR₀_pos))]
            have hξ0 : |ξ 0 - c₀ 0| ≤ (A / 2 + 1) * ρ := by
              have h1 := mem_hypersurfaceCube_iff.mp hmem.1 0
              have h2 := hT0 c hcT c₀ hc₀
              calc |ξ 0 - c₀ 0| = |(ξ 0 - c 0) + (c 0 - c₀ 0)| := by congr 1; ring
                _ ≤ |ξ 0 - c 0| + |c 0 - c₀ 0| := abs_add_le _ _
                _ ≤ A * K⁻¹ / 2 + K⁻¹ := add_le_add h1 h2
                _ = (A / 2 + 1) * K⁻¹ := by ring
                _ ≤ (A / 2 + 1) * ρ := mul_le_mul_of_nonneg_left hKinv_le_ρ (by positivity)
            have htay : |η (ξ 0) - η (c₀ 0) - deriv η (c₀ 0) * (ξ 0 - c₀ 0)| ≤
                (M / 2) * ((A / 2 + 1) * ρ) ^ 2 := by
              refine (abs_modelCurve_taylor_error_le hη (c₀ 0) (ξ 0)).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ0 2
            have hb₁_ξ : |⟪b₁, modelTail ξ - capTail c₀⟫| ≤ C_b * ρ := by
              have h1 : |⟪b₁, modelTail ξ - capTail c⟫| ≤ A * Real.sqrt (m + 2 : ℝ) * ρ := by
                calc |⟪b₁, modelTail ξ - capTail c⟫|
                    ≤ ‖b₁‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
                  _ = ‖modelTail ξ - capTail c‖ := by rw [hb₁_norm, one_mul]
                  _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := htail_norm
                  _ ≤ Real.sqrt (m + 2 : ℝ) * (A * ρ) :=
                      mul_le_mul_of_nonneg_left
                        (le_trans (half_le_self (by positivity))
                          (mul_le_mul_of_nonneg_left hKinv_le_ρ (by linarith)))
                        (Real.sqrt_nonneg _)
                  _ = A * Real.sqrt (m + 2 : ℝ) * ρ := by ring
              have hsplit : ⟪b₁, modelTail ξ - capTail c₀⟫ =
                  ⟪b₁, modelTail ξ - capTail c⟫ + ⟪b₁, capTail c - capTail c₀⟫ := by
                rw [← inner_add_right]; congr 1; abel
              rw [hsplit]
              calc |⟪b₁, modelTail ξ - capTail c⟫ + ⟪b₁, capTail c - capTail c₀⟫|
                  ≤ |⟪b₁, modelTail ξ - capTail c⟫| + |⟪b₁, capTail c - capTail c₀⟫| :=
                    abs_add_le _ _
                _ ≤ A * Real.sqrt (m + 2 : ℝ) * ρ + (2 * C₁ + M) * ρ :=
                    add_le_add h1 (hb₁_cap c hcT)
                _ = C_b * ρ := by dsimp [C_b]; ring
            have hb₁_sq : |(1 / 2 : ℝ) * s_eig * ⟪b₁, modelTail ξ - capTail c₀⟫ ^ 2| ≤
                (1 / 2 : ℝ) * (C_b * ρ) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hs_abs, mul_one,
                abs_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) hb₁_ξ 2) (by norm_num)
            have hR₀_inv_le1 : (R₀ ^ 2)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_pow₀ hR₀_ge1)
            have hK_sq : K⁻¹ ^ 2 ≤ ρ ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hK_pos.le) hKinv_le_ρ 2
            calc (R₀ ^ 2)⁻¹ *
                  |(ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
                    (η (ξ 0) - η (c₀ 0) - deriv η (c₀ 0) * (ξ 0 - c₀ 0)) +
                    (1 / 2 : ℝ) * s_eig * ⟪b₁, modelTail ξ - capTail c₀⟫ ^ 2|
                ≤ 1 * (K⁻¹ ^ 2 + (M / 2) * ((A / 2 + 1) * ρ) ^ 2 +
                    (1 / 2 : ℝ) * (C_b * ρ) ^ 2) := by
                  refine mul_le_mul hR₀_inv_le1 ?_ (abs_nonneg _) zero_le_one
                  exact (abs_add_le _ _).trans (add_le_add
                    ((abs_add_le _ _).trans (add_le_add hmem.2 htay)) hb₁_sq)
              _ ≤ 1 * (ρ ^ 2 + (M / 2) * ((A / 2 + 1) * ρ) ^ 2 +
                    (1 / 2 : ℝ) * (C_b * ρ) ^ 2) := by gcongr
              _ = C_v * ρ ^ 2 := by dsimp [C_v]; ring)
      have houter : HypersurfaceDecouplingBound (T.image π)
          (fun q ↦ ∑ c ∈ T.filter fun c ↦ π c = q, f c) p p
          (B * K ^ ((m + 1 : ℝ) * E_p + ε / 4)) := by
        refine hypersurfaceDecouplingBound_mono ?_ houter_raw
        rw [mul_assoc, ← Real.rpow_add hρ_pos]
        refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
        have hexp_nn : 0 ≤ (m + 1 : ℝ) * E_p + ε / 4 := by positivity
        have heq_e : -(ε / 4) + -((m + 1 : ℝ) * E_p) = -((m + 1 : ℝ) * E_p + ε / 4) := by ring
        rw [show (1 : ℝ) / 2 - 1 / p = E_p from rfl, heq_e]
        have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hK_pos) hKinv_le_ρ
          (neg_nonpos.mpr hexp_nn)
        rwa [Real.inv_rpow hK_pos.le, Real.rpow_neg hK_pos.le, inv_inv] at h1
      -- Step 3: Box packing on each fiber `T_q`.
      have hinner : ∀ q ∈ T.image π,
          HypersurfaceDecouplingBound (T.filter fun c ↦ π c = q) f p p
            ((2 * R_fib + 1) ^ (m + 3) * K ^ (ε / 4)) := fun q hq ↦ by
        obtain ⟨c₁, hc₁T, hπ₁⟩ := Finset.mem_image.mp hq
        have hbox : ∀ c ∈ T.filter fun c ↦ π c = q, ∀ i : Fin (m + 3),
            |c i - c₁ i| ≤ R_fib * ρ := fun c hc i ↦ by
          obtain ⟨hcT, hπc⟩ := Finset.mem_filter.mp hc
          refine Fin.cases ?_ (fun idx ↦ ?_) i
          · exact (hT0 c hcT c₁ hc₁T).trans (hKinv_le_ρ.trans
              (by simpa using mul_le_mul_of_nonneg_right hRfib_ge1 hρ_pos.le))
          · have hnorm_diff : ‖capTail c - capTail c₁‖ ≤ R_fib * ρ := by
              have hb1 : |⟪b₁, capTail c - capTail c₁⟫| ≤ 2 * (2 * C₁ + M) * ρ := by
                have hsplit : ⟪b₁, capTail c - capTail c₁⟫ =
                    ⟪b₁, capTail c - capTail c₀⟫ - ⟪b₁, capTail c₁ - capTail c₀⟫ := by
                  rw [← inner_sub_right]; congr 1; abel
                rw [hsplit]
                calc |⟪b₁, capTail c - capTail c₀⟫ - ⟪b₁, capTail c₁ - capTail c₀⟫|
                    ≤ |⟪b₁, capTail c - capTail c₀⟫| + |⟪b₁, capTail c₁ - capTail c₀⟫| :=
                      abs_sub _ _
                  _ ≤ (2 * C₁ + M) * ρ + (2 * C₁ + M) * ρ :=
                      add_le_add (hb₁_cap c hcT) (hb₁_cap c₁ hc₁T)
                  _ = 2 * (2 * C₁ + M) * ρ := by ring
              have he_diff : ∀ j : Fin (m + 1), |⟪e j, capTail c - capTail c₁⟫| ≤ R₀ * ρ :=
                fun j ↦ by
                have h1 := mem_hypersurfaceCube_iff.mp
                  (mem_hypersurfaceCube_snapGrid hρ_pos (u_map c)) j
                have h2 := mem_hypersurfaceCube_iff.mp
                  (mem_hypersurfaceCube_snapGrid hρ_pos (u_map c₁)) j
                change |R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - π c j| ≤ ρ / 2 at h1
                change |R₀⁻¹ * ⟪e j, capTail c₁ - capTail c₀⟫ - π c₁ j| ≤ ρ / 2 at h2
                rw [hπc] at h1; rw [hπ₁] at h2
                have hsub : |R₀⁻¹ * ⟪e j, capTail c - capTail c₁⟫| ≤ ρ := by
                  have heq : R₀⁻¹ * ⟪e j, capTail c - capTail c₁⟫ =
                      (R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j) -
                      (R₀⁻¹ * ⟪e j, capTail c₁ - capTail c₀⟫ - q j) := by
                    have : ⟪e j, capTail c - capTail c₁⟫ =
                        ⟪e j, capTail c - capTail c₀⟫ - ⟪e j, capTail c₁ - capTail c₀⟫ := by
                      rw [← inner_sub_right]; congr 1; abel
                    rw [this]; ring
                  rw [heq]
                  calc |(R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j) -
                          (R₀⁻¹ * ⟪e j, capTail c₁ - capTail c₀⟫ - q j)|
                      ≤ |R₀⁻¹ * ⟪e j, capTail c - capTail c₀⟫ - q j| +
                          |R₀⁻¹ * ⟪e j, capTail c₁ - capTail c₀⟫ - q j| := abs_sub _ _
                    _ ≤ ρ / 2 + ρ / 2 := add_le_add h1 h2
                    _ = ρ := by ring
                rw [abs_mul, abs_of_pos (inv_pos.mpr hR₀_pos), inv_mul_le_iff₀ hR₀_pos] at hsub
                exact hsub
              conv_lhs => rw [hexp (capTail c - capTail c₁)]
              calc ‖⟪b₁, capTail c - capTail c₁⟫ • b₁ +
                      ∑ j : Fin (m + 1), ⟪e j, capTail c - capTail c₁⟫ • e j‖
                  ≤ ‖⟪b₁, capTail c - capTail c₁⟫ • b₁‖ +
                      ∑ j : Fin (m + 1), ‖⟪e j, capTail c - capTail c₁⟫ • e j‖ :=
                    (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
                _ = |⟪b₁, capTail c - capTail c₁⟫| +
                      ∑ j : Fin (m + 1), |⟪e j, capTail c - capTail c₁⟫| := by
                    simp [norm_smul, hb₁_norm, he_on.1]
                _ ≤ 2 * (2 * C₁ + M) * ρ + ∑ _ : Fin (m + 1), R₀ * ρ :=
                    add_le_add hb1 (Finset.sum_le_sum fun j _ ↦ he_diff j)
                _ = (2 * (2 * C₁ + M) + (m + 1 : ℝ) * R₀) * ρ := by simp; ring
                _ ≤ R_fib * ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ_pos.le
            have hcoord : |c idx.succ - c₁ idx.succ| ≤ ‖capTail c - capTail c₁‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (capTail c - capTail c₁) idx
            exact hcoord.trans hnorm_diff
        have hbd := decouplingBound_of_box_radius h𝓣 ((Finset.filter_subset _ _).trans hTsub)
          (by positivity) (by linarith : 1 ≤ p) c₁ hbox f
        refine hypersurfaceDecouplingBound_mono ?_ hbd
        have hdiv : 2 * (R_fib * ρ) / K⁻¹ + 1 = 2 * R_fib * K ^ γ + 1 := by
          dsimp [ρ]; rw [div_inv_eq_mul, mul_assoc, mul_assoc]
          have hmul : K ^ (γ - 1) * K = K ^ γ := by
            conv_lhs => rhs; rw [← Real.rpow_one K]
            rw [← Real.rpow_add hK_pos]; congr 1; ring
          rw [hmul]; ring
        rw [hdiv]
        have hKγ_ge1 : (1 : ℝ) ≤ K ^ γ := Real.one_le_rpow (by linarith) hγ_pos.le
        calc (2 * R_fib * K ^ γ + 1) ^ (m + 3)
            ≤ ((2 * R_fib + 1) * K ^ γ) ^ (m + 3) :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) _
          _ = (2 * R_fib + 1) ^ (m + 3) * (K ^ γ) ^ (m + 3) := mul_pow _ _ _
          _ = (2 * R_fib + 1) ^ (m + 3) * K ^ ((m + 3 : ℝ) * γ) := by
              rw [← Real.rpow_natCast (K ^ γ), ← Real.rpow_mul hK_pos.le]
              congr 2; push_cast; ring
          _ ≤ (2 * R_fib + 1) ^ (m + 3) * K ^ (ε / 4) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith) hγ_le_eps) (by positivity)
      exact hypersurfaceDecouplingBound_repartition (T.image π) T π
        (fun c hc ↦ Finset.mem_image_of_mem π hc) f hp_pos (by positivity) houter hinner)
  -- Combine slab bound with `C_fib`.
  refine hypersurfaceDecouplingBound_mono ?_ hslab
  have hN_le : ((⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * K := by
    have hfl : (⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ : ℝ) ≤ 4 * K := by
      calc (⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ : ℝ)
          ≤ ((2 : ℝ) - (-2)) / K⁻¹ := Nat.floor_le (by positivity)
        _ = 4 * K := by field_simp [hK_pos.ne']; ring
    push_cast; linarith
  have h12p : 1 - 2 / p = 2 * E_p := by dsimp [E_p]; ring
  have hN_pow : ((⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ^ (1 - 2 / p) ≤
      (5 : ℝ) ^ (1 - 2 / p) * K ^ (2 * E_p) := by
    rw [← h12p, ← Real.mul_rpow (by norm_num) hK_pos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by rw [h12p]; linarith)
  have hK_comb : K ^ (2 * E_p) * (K ^ ((m + 1 : ℝ) * E_p + ε / 4) * K ^ (ε / 4)) =
      K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) := by
    rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
    congr 1; push_cast; ring
  calc ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
          (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
            ((⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ^ (1 - 2 / p))) * C_fib
      ≤ ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
          (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
            ((5 : ℝ) ^ (1 - 2 / p) * K ^ (2 * E_p)))) * C_fib := by
        have hL1 : 0 ≤ cubeCutoffL1Norm 1 := hL1_pos.le
        gcongr
    _ = C_nar * (K ^ (2 * E_p) * (K ^ ((m + 1 : ℝ) * E_p + ε / 4) * K ^ (ε / 4))) := by
        dsimp [C_nar, C_slab_const, C_fib]; ring
    _ = C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) := by rw [hK_comb]

/-- **Case 3 (`‖modelTail H‖ > K ^ (-γ)` and `diagSignLM σ (modelTail H) ≠ ±modelTail H`)**:
assuming `ModelDecouplingProp m` and `γ = min (1 / 16) (ε / (16 * (m + 4)))`, 1D flat-slab
slicing along the null vector `n₂`, geometric-doubling backward refinement via `nullPlaneModelCLE`
(`r_flat = 2`), and box-packing at the bottom yield the critical-exponent narrow decoupling
bound. -/
lemma narrow_case3_null_plane_v {m : ℕ} (hIH : ModelDecouplingProp m)
    {ε M c_eta A C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc_eta : 0 < c_eta) (hA : 1 ≤ A)
    (hCang : 0 ≤ C_ang) :
    let γ : ℝ := min (1 / 16 : ℝ) (ε / (16 * (m + 4 : ℝ)))
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin (m + 2) → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin (m + 4))), ‖H‖ = 1 → K ^ (-γ) < ‖modelTail H‖ →
              diagSignLM σ (modelTail H) ≠ modelTail H →
              diagSignLM σ (modelTail H) ≠ -modelTail H →
              ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 3)))),
                IsPartialCubeTiling (m + 3) K⁻¹ 𝓣 →
                (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                ∀ (f : EuclideanSpace ℝ (Fin (m + 3)) →
                  𝓢(EuclideanSpace ℝ (Fin (m + 4)), ℂ)),
                  (∀ c ∈ 𝓣,
                    tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 4)) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
                        (hypersurfaceCube c (A * K⁻¹))) →
                  HypersurfaceDecouplingBound 𝓣 f (critExp (m + 2)) (critExp (m + 2))
                    (C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) *
                      ((1 : ℝ) / 2 - 1 / critExp (m + 2)) + ε / 2)) := by
  intro γ
  let p : ℝ := critExp (m + 2)
  have hp2 : 2 ≤ p := (critExp_gt_two (m + 2)).le
  have hp_pos : 0 < p := by linarith
  have hp_le_m : p ≤ critExp m := critExp_anti (by omega)
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  have hEp_nn : 0 ≤ E_p := by
    dsimp [E_p]; rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le16 : γ ≤ 1 / 16 := min_le_left _ _
  have h3γ_le_eps : 3 * (m + 3 : ℝ) * γ ≤ ε / 4 := by
    have h1 : γ ≤ ε / (16 * (m + 4 : ℝ)) := min_le_right _ _
    have h2 : 3 * (m + 3 : ℝ) * γ ≤ 3 * (m + 3 : ℝ) * (ε / (16 * (m + 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 3 * (m + 3 : ℝ) / (16 * (m + 4 : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc 3 * (m + 3 : ℝ) * γ ≤ 3 * (m + 3 : ℝ) * (ε / (16 * (m + 4 : ℝ))) := h2
      _ = 3 * (m + 3 : ℝ) / (16 * (m + 4 : ℝ)) * ε := by ring
      _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = ε / 4 := by ring
  let C₁ : ℝ := (1 + 2 * (M + 1) * ((m + 2 : ℕ) + 1 : ℝ)) * C_ang
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (m + 2 : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  let B_tail : ℝ := 2 * Real.sqrt (m + 2 : ℝ)
  have hBtail_nn : 0 ≤ B_tail := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  let M_w : ℝ := A * Real.sqrt (m + 2 : ℝ) + 1
  have hMw_ge1 : 1 ≤ M_w :=
    le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hA) (Real.sqrt_nonneg _))
  let R₀ : ℝ := 4 * Real.sqrt (m + 2 : ℝ) + 4
  have hR₀_ge4 : 4 ≤ R₀ := by dsimp only [R₀]; linarith [Real.sqrt_nonneg (m + 2 : ℝ)]
  have hR₀_pos : 0 < R₀ := by linarith
  let J : ℕ := ⌈γ⁻¹⌉₊
  let C_prod : ℝ := (A * Real.sqrt (m + 2 : ℝ) + 2 * (2 * C₁ + M + 1)) *
    (A * Real.sqrt (m + 2 : ℝ) + 1)
  have hCprod_nn : 0 ≤ C_prod := by positivity
  let A_mod : ℝ := A * Real.sqrt (m + 2 : ℝ) + 1
  have hAmod_ge1 : 1 ≤ A_mod := hMw_ge1
  obtain ⟨B, hB_pos, hB⟩ := decouple_affine_subspace_model hIH 2 rfl (ε := ε / 4)
    (M := M) (c_eta := c_eta) (A := A_mod) (C_v := 1 + C_prod)
    (by positivity) hM hc_eta hAmod_ge1 (by linarith)
  let R_end : ℝ := max R₀ (2 * (2 * C₁ + M + 1) * R₀ + 1 + (m : ℝ) * R₀)
  have hRend_nn : 0 ≤ R_end := le_trans hR₀_pos.le (le_max_left _ _)
  let e_step : ℝ := ((m : ℝ) + 1) * E_p + ε / 4
  have hestep_nn : 0 ≤ e_step := by positivity
  let C_slab_const : ℝ := (⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
    (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (2 * B_tail + 1) ^ (1 - 2 / p))
  let C_nar : ℝ := C_slab_const * (B ^ J * (2 * R_end + 1) ^ (m + 3))
  have hL1_pos : 0 < cubeCutoffL1Norm 1 := cubeCutoffL1Norm_pos 1
  have hCslab_pos : 0 < C_slab_const := by
    have hceil_pos : (0 : ℝ) < (⌈M_w⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
    have hBtail_pos : 0 < 2 * B_tail + 1 := by linarith
    positivity
  have hCnar_pos : 0 < C_nar := by positivity
  refine ⟨C_nar, hCnar_pos, fun {K} hK2 η hη σ hσ H hH hv_gt hne_p hne_n 𝓣 h𝓣 hnar f hsupp ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hv_ne : modelTail H ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_gt
    exact not_lt.mpr (Real.rpow_nonneg hK_pos.le (-γ)) hv_gt
  have hH0_le : |H 0| ≤ 1 := by
    have h1 : |H 0| ≤ ‖H‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le H (0 : Fin (m + 4))
    linarith
  have hv_le1 : ‖modelTail H‖ ≤ 1 := by
    have hnorm := norm_sq_decomp_head_tail_last H
    rw [hH, one_pow] at hnorm
    have hsq : ‖modelTail H‖ ^ 2 ≤ 1 ^ 2 := by
      have h0 := sq_nonneg (H 0)
      have hL := sq_nonneg (H (Fin.last (m + 3)))
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  obtain ⟨n₁, n₂, e, τ, α, β, hn₁_norm, hn₂_norm, hn₁₂, he_on, horth₁, horth₂, hτ,
      hα_ge, _hα_le, hβ_le, hexp, hDv, hquad⟩ :=
    exists_null_plane_splitting hσ hv_ne hne_p hne_n
  have hnar1 : ∀ c ∈ 𝓣,
      |H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ -
        H (Fin.last (m + 3))| ≤ C₁ * K⁻¹ := fun c hc ↦ by
    simpa only [C₁] using narrow_inner_bound hη hσ h𝓣 hc (hnar c hc)
  -- Geometric-doubling scale sequence `r j = R₀ * K ^ (-((1 - γ) * (1 - 2 ^ (-j))))`.
  let r : ℕ → ℝ := fun j ↦ R₀ * K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ)))))
  have hr0 : r 0 = R₀ := by simp [r]
  have hr_pos : ∀ j, 0 < r j := fun j ↦ mul_pos hR₀_pos (Real.rpow_pos_of_pos hK_pos _)
  have hr_mono : ∀ j, r (j + 1) ≤ r j := fun j ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hR₀_pos.le
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have h2 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hmul : (1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ))) ≤
        (1 - γ) * (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hr_exp_ge : ∀ j : ℕ, -1 ≤ -((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ)))) := fun j ↦ by
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    have h2_le1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg j))
    have hmul : (1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ))) ≤ 1 * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    linarith
  have hr_ge_Kinv : ∀ j, K⁻¹ ≤ r j := fun j ↦ by
    have hK_pow : K⁻¹ ≤ K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ))))) := by
      rw [← Real.rpow_neg_one K]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hr_exp_ge j)
    calc K⁻¹ = 1 * K⁻¹ := (one_mul _).symm
      _ ≤ R₀ * K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ))))) :=
          mul_le_mul (by linarith) hK_pow (inv_nonneg.mpr hK_pos.le) hR₀_pos.le
  have hr_id : ∀ j, K ^ γ * r j * K⁻¹ = R₀⁻¹ * (r (j + 1)) ^ 2 := fun j ↦ by
    dsimp only [r]
    have hpow_sq : (R₀ * K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)))))) ^ 2 =
        R₀ ^ 2 * K ^ (2 * (-((1 - γ) * (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)))))) := by
      rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK_pos.le]
      congr 2; push_cast; ring
    rw [hpow_sq, ← mul_assoc R₀⁻¹, show R₀⁻¹ * R₀ ^ 2 = R₀ by field_simp [hR₀_pos.ne']]
    rw [show K ^ γ * (R₀ * K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ)))))) * K⁻¹ =
        R₀ * (K ^ γ * K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(j : ℝ))))) * K ^ (-(1 : ℝ))) by
      rw [Real.rpow_neg_one]; ring]
    congr 1
    rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
    congr 1
    have h2succ : (2 : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    have heq : 2 * (-((1 - γ) * (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))) =
        -(1 - γ) * (2 - 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) := by ring
    rw [heq, h2succ]; ring
  have hrJ_le : r J ≤ R₀ * K ^ (2 * γ - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hR₀_pos.le
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have h2J : (2 : ℝ) ^ (-(J : ℝ)) ≤ γ := by
      have hlt : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self (n := J)
      have hceil : γ⁻¹ ≤ (J : ℝ) := Nat.le_ceil _
      have hle : γ⁻¹ ≤ (2 : ℝ) ^ J := hceil.trans hlt.le
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ J) hγ_pos).mpr hle
    have hmul : (1 - γ) * (1 - γ) ≤ (1 - γ) * (1 - (2 : ℝ) ^ (-(J : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [sq_nonneg γ, show (1 - γ) * (1 - γ) = 1 - 2 * γ + γ ^ 2 by ring]
  -- Uniform fiber constant for each `n₂`-slab of width `K⁻¹`.
  let C_fib : ℝ := B ^ J * K ^ e_step * ((2 * R_end + 1) ^ (m + 3) * K ^ (ε / 4))
  -- Step 0: 1D flat-slab repartition along `liftTailVec n₂`.
  let u₂ : EuclideanSpace ℝ (Fin (m + 4)) := liftTailVec n₂
  have hu₂_norm : ‖u₂‖ = 1 := by simp [u₂, hn₂_norm]
  have hslab := flat_slab_repartition u₂ hu₂_norm (a_lo := -B_tail) (a_hi := B_tail) (r := K⁻¹)
    (M_w := M_w) (p := p) (C_fib := C_fib) (inv_pos.mpr hK_pos) hMw_ge1 hp2
    𝓣 (fun c ↦ ⟪n₂, capTail c⟫)
    (fun c hc ↦ abs_le.mp <| by
      calc |⟪n₂, capTail c⟫| ≤ ‖n₂‖ * ‖capTail c‖ := abs_real_inner_le_norm _ _
        _ = ‖capTail c‖ := by rw [hn₂_norm, one_mul]
        _ ≤ B_tail := by
            simpa only [B_tail, Nat.cast_add, Nat.cast_ofNat] using
              norm_capTail_le_of_mem_partialCubeTiling h𝓣 hc) f
    (fun c hc ξ hξ ↦ by
      rw [show ⟪ξ, u₂⟫ = ⟪n₂, modelTail ξ⟫ from inner_liftTailVec ξ n₂, ← inner_sub_right]
      have hmem := mem_hypersurfaceVerticalNbhd_iff.mp (hsupp c hc hξ)
      calc |⟪n₂, modelTail ξ - capTail c⟫|
          ≤ ‖n₂‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
        _ = ‖modelTail ξ - capTail c‖ := by rw [hn₂_norm, one_mul]
        _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              norm_modelTail_sub_capTail_le (zero_le_one.trans hA) hK_pos hmem.1
        _ = (M_w - 1) * K⁻¹ / 2 := by dsimp only [M_w]; ring)
    -- Step 1 & 2 on each `n₂`-slab `T`:
    (fun T hTsub hTn₂ ↦ by
      by_cases hTe : T = ∅
      · rw [hTe]; exact decouplingBound_empty_of_one_lt (by linarith) (by positivity) f
      obtain ⟨c_init, hc_init⟩ := Finset.ne_empty_iff_nonempty.mp hTe
      let proj_y : EuclideanSpace ℝ (Fin (m + 3)) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun c ↦ WithLp.toLp 2 (Fin.cons (c 0) fun i : Fin m ↦ ⟪e i, capTail c⟫)
      -- Helper: bound `|⟪n₁, capTail c - capTail c₀⟫|` when `|c 0 - c₀ 0| ≤ s` (`K⁻¹ ≤ s`).
      have hn₁_bound : ∀ {c c₀ : EuclideanSpace ℝ (Fin (m + 3))}, c ∈ T → c₀ ∈ T →
          ∀ {s : ℝ}, K⁻¹ ≤ s → |c 0 - c₀ 0| ≤ s →
          |⟪n₁, capTail c - capTail c₀⟫| ≤ 2 * (2 * C₁ + M + 1) * K ^ γ * s := by
        intro c c₀ hc hc₀ s hKinv_s hdt
        have hdiff := narrow_diff_identity (hnar1 c (hTsub hc)) (hnar1 c₀ (hTsub hc₀))
        have hd_diff : |H 0 * (deriv η (c 0) - deriv η (c₀ 0))| ≤ M * s := by
          rw [abs_mul]
          calc |H 0| * |deriv η (c 0) - deriv η (c₀ 0)|
              ≤ 1 * (M * |c 0 - c₀ 0|) :=
                mul_le_mul hH0_le (modelCurve_deriv_bounds hη (c₀ 0) (c 0)).2
                  (abs_nonneg _) zero_le_one
            _ ≤ M * s := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdt hM
        have hβ_term : |‖modelTail H‖ * β * ⟪n₂, capTail c - capTail c₀⟫| ≤ K⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), inner_sub_right]
          have h1 : |β| * |⟪n₂, capTail c⟫ - ⟪n₂, capTail c₀⟫| ≤ 1 * K⁻¹ :=
            mul_le_mul hβ_le (hTn₂ c hc c₀ hc₀) (abs_nonneg _) zero_le_one
          calc ‖modelTail H‖ * |β| * |⟪n₂, capTail c⟫ - ⟪n₂, capTail c₀⟫|
              = ‖modelTail H‖ * (|β| * |⟪n₂, capTail c⟫ - ⟪n₂, capTail c₀⟫|) := by ring
            _ ≤ 1 * K⁻¹ := mul_le_mul hv_le1 (by linarith) (by positivity) zero_le_one
            _ = K⁻¹ := one_mul _
        have hα_term : ‖modelTail H‖ * |α| * |⟪n₁, capTail c - capTail c₀⟫| ≤
            (2 * C₁ + M + 1) * s := by
          have hlhs : ‖modelTail H‖ * |α| * |⟪n₁, capTail c - capTail c₀⟫| =
              |‖modelTail H‖ * α * ⟪n₁, capTail c - capTail c₀⟫| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
          rw [hlhs]
          have hDv_eq : ‖modelTail H‖ * α * ⟪n₁, capTail c - capTail c₀⟫ =
              ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫ -
                ‖modelTail H‖ * β * ⟪n₂, capTail c - capTail c₀⟫ := by
            rw [hDv]; ring
          rw [hDv_eq]
          calc |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫ -
                  ‖modelTail H‖ * β * ⟪n₂, capTail c - capTail c₀⟫|
              = |(H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
                    ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫) -
                  H 0 * (deriv η (c 0) - deriv η (c₀ 0)) -
                  ‖modelTail H‖ * β * ⟪n₂, capTail c - capTail c₀⟫| := by congr 1; ring
            _ ≤ |H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
                    ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| +
                  |H 0 * (deriv η (c 0) - deriv η (c₀ 0))| +
                  |‖modelTail H‖ * β * ⟪n₂, capTail c - capTail c₀⟫| :=
                (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
            _ ≤ 2 * (C₁ * K⁻¹) + M * s + K⁻¹ := add_le_add (add_le_add hdiff hd_diff) hβ_term
            _ ≤ 2 * (C₁ * s) + M * s + s := by
                have h1 : 2 * (C₁ * K⁻¹) ≤ 2 * (C₁ * s) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKinv_s hC₁_nn) (by norm_num)
                linarith
            _ = (2 * C₁ + M + 1) * s := by ring
        have hlow : K ^ (-γ) * (1 / 2 : ℝ) * |⟪n₁, capTail c - capTail c₀⟫| ≤
            (2 * C₁ + M + 1) * s := by
          have hmul : K ^ (-γ) * (1 / 2 : ℝ) ≤ ‖modelTail H‖ * |α| :=
            mul_le_mul hv_gt.le hα_ge (by norm_num) (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_right hmul (abs_nonneg _)).trans hα_term
        have hmul_pos : 0 < 2 * K ^ γ := by positivity
        have h1 := mul_le_mul_of_nonneg_left hlow hmul_pos.le
        have hcancel : (2 * K ^ γ) * (K ^ (-γ) * (1 / 2 : ℝ)) = 1 := by
          rw [show (2 * K ^ γ) * (K ^ (-γ) * (1 / 2 : ℝ)) = K ^ γ * K ^ (-γ) by ring,
            ← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
        rw [← mul_assoc, hcancel, one_mul] at h1
        calc |⟪n₁, capTail c - capTail c₀⟫| ≤ 2 * K ^ γ * ((2 * C₁ + M + 1) * s) := h1
          _ = 2 * (2 * C₁ + M + 1) * K ^ γ * s := by ring
      -- Backward refinement on `T` using `nullPlaneModelCLE`.
      let C_step : ℕ → ℝ := fun j ↦ B * (r (j + 1) / r j) ^ (-e_step)
      have href := backward_cube_refinement_decoupling J r (fun j _ ↦ hr_pos j)
        proj_y hp_pos T f C_step
        (C_end := (2 * R_end + 1) ^ (m + 3) * K ^ (ε / 4))
        (fun j _ ↦ by have := hr_pos j; have := hr_pos (j + 1); positivity)
        -- End step at `j = J`:
        (fun S hS ⟨c₀, hc₀, hbox⟩ ↦ by
          have hK3γ_ge : K ^ (2 * γ - 1) ≤ K ^ (3 * γ - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hKinv_le3 : K⁻¹ ≤ K ^ (3 * γ - 1) := by
            rw [← Real.rpow_neg_one K]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hrJ_le3 : r J ≤ R₀ * K ^ (3 * γ - 1) :=
            hrJ_le.trans (mul_le_mul_of_nonneg_left hK3γ_ge hR₀_pos.le)
          have hbox_full : ∀ c ∈ S, ∀ i : Fin (m + 3),
              |c i - c₀ i| ≤ R_end * K ^ (3 * γ - 1) := fun c hc i ↦ by
            refine Fin.cases ?_ (fun idx ↦ ?_) i
            · have h0 : |c 0 - c₀ 0| ≤ r J := by simpa [proj_y] using hbox c hc 0
              exact h0.trans (hrJ_le3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg hK_pos.le _)))
            · have h0 : |c 0 - c₀ 0| ≤ r J := by simpa [proj_y] using hbox c hc 0
              have hn1 : |⟪n₁, capTail c - capTail c₀⟫| ≤
                  2 * (2 * C₁ + M + 1) * R₀ * K ^ (3 * γ - 1) := by
                have h1 := hn₁_bound (hS hc) (hS hc₀) (hr_ge_Kinv J) h0
                have hpow : K ^ γ * K ^ (2 * γ - 1) = K ^ (3 * γ - 1) := by
                  rw [← Real.rpow_add hK_pos]; congr 1; ring
                calc |⟪n₁, capTail c - capTail c₀⟫|
                    ≤ 2 * (2 * C₁ + M + 1) * K ^ γ * (R₀ * K ^ (2 * γ - 1)) :=
                      h1.trans (mul_le_mul_of_nonneg_left hrJ_le (by positivity))
                  _ = 2 * (2 * C₁ + M + 1) * R₀ * (K ^ γ * K ^ (2 * γ - 1)) := by ring
                  _ = 2 * (2 * C₁ + M + 1) * R₀ * K ^ (3 * γ - 1) := by rw [hpow]
              have hn2 : |⟪n₂, capTail c - capTail c₀⟫| ≤ K ^ (3 * γ - 1) := by
                rw [inner_sub_right]; exact (hTn₂ c (hS hc) c₀ (hS hc₀)).trans hKinv_le3
              have he_j : ∀ j : Fin m, |⟪e j, capTail c - capTail c₀⟫| ≤ R₀ * K ^ (3 * γ - 1) :=
                fun j ↦ by
                  have hj : |⟪e j, capTail c - capTail c₀⟫| ≤ r J := by
                    rw [inner_sub_right]; simpa [proj_y] using hbox c hc j.succ
                  exact hj.trans hrJ_le3
              have hnorm_diff : ‖capTail c - capTail c₀‖ ≤ R_end * K ^ (3 * γ - 1) := by
                conv_lhs => rw [hexp (capTail c - capTail c₀)]
                calc ‖⟪n₁, capTail c - capTail c₀⟫ • n₁ + ⟪n₂, capTail c - capTail c₀⟫ • n₂ +
                        ∑ j : Fin m, ⟪e j, capTail c - capTail c₀⟫ • e j‖
                    ≤ ‖⟪n₁, capTail c - capTail c₀⟫ • n₁‖ + ‖⟪n₂, capTail c - capTail c₀⟫ • n₂‖ +
                        ∑ j : Fin m, ‖⟪e j, capTail c - capTail c₀⟫ • e j‖ :=
                      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
                  _ = |⟪n₁, capTail c - capTail c₀⟫| + |⟪n₂, capTail c - capTail c₀⟫| +
                        ∑ j : Fin m, |⟪e j, capTail c - capTail c₀⟫| := by
                      simp [norm_smul, hn₁_norm, hn₂_norm, he_on.1]
                  _ ≤ 2 * (2 * C₁ + M + 1) * R₀ * K ^ (3 * γ - 1) + K ^ (3 * γ - 1) +
                        ∑ _ : Fin m, R₀ * K ^ (3 * γ - 1) :=
                      add_le_add (add_le_add hn1 hn2) (Finset.sum_le_sum fun j _ ↦ he_j j)
                  _ = (2 * (2 * C₁ + M + 1) * R₀ + 1 + (m : ℝ) * R₀) * K ^ (3 * γ - 1) := by
                      simp; ring
                  _ ≤ R_end * K ^ (3 * γ - 1) :=
                      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hK_pos.le _)
              have hcoord : |c idx.succ - c₀ idx.succ| ≤ ‖capTail c - capTail c₀‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (capTail c - capTail c₀) idx
              exact hcoord.trans hnorm_diff
          have hbd := decouplingBound_of_box_radius h𝓣 (hS.trans hTsub) (by positivity)
            (by linarith : 1 ≤ p) c₀ hbox_full f
          refine hypersurfaceDecouplingBound_mono ?_ hbd
          have hdiv : 2 * (R_end * K ^ (3 * γ - 1)) / K⁻¹ + 1 = 2 * R_end * K ^ (3 * γ) + 1 := by
            rw [div_inv_eq_mul, mul_assoc, mul_assoc]
            have hmul : K ^ (3 * γ - 1) * K = K ^ (3 * γ) := by
              conv_lhs => rhs; rw [← Real.rpow_one K]
              rw [← Real.rpow_add hK_pos]; congr 1; ring
            rw [hmul]; ring
          rw [hdiv]
          have hK3γ_ge1 : (1 : ℝ) ≤ K ^ (3 * γ) := Real.one_le_rpow (by linarith) (by positivity)
          have hlin_K3γ : 2 * R_end * K ^ (3 * γ) + 1 ≤ (2 * R_end + 1) * K ^ (3 * γ) := by
            rw [add_mul, one_mul]; linarith
          calc (2 * R_end * K ^ (3 * γ) + 1) ^ (m + 3)
              ≤ ((2 * R_end + 1) * K ^ (3 * γ)) ^ (m + 3) :=
                pow_le_pow_left₀ (by positivity) hlin_K3γ _
            _ = (2 * R_end + 1) ^ (m + 3) * (K ^ (3 * γ)) ^ (m + 3) := mul_pow _ _ _
            _ = (2 * R_end + 1) ^ (m + 3) * K ^ (3 * (m + 3 : ℝ) * γ) := by
                rw [← Real.rpow_natCast (K ^ (3 * γ)), ← Real.rpow_mul hK_pos.le]
                congr 2; push_cast; ring
            _ ≤ (2 * R_end + 1) ^ (m + 3) * K ^ (ε / 4) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) h3γ_le_eps) (by positivity))
        -- Inductive step `j → j + 1`:
        (fun j _ S hS c₀ hc₀ hbox ↦ by
          intro ρ π
          have hs_pos : 0 < r j := hr_pos j
          have hr1_pos : 0 < r (j + 1) := hr_pos (j + 1)
          have hρ_pos : 0 < ρ := div_pos hr1_pos hs_pos
          have hρ_le1 : ρ ≤ 1 := (div_le_one hs_pos).mpr (hr_mono j)
          have hρs : ρ * r j = r (j + 1) := div_mul_cancel₀ _ hs_pos.ne'
          let u_map : EuclideanSpace ℝ (Fin (m + 3)) → EuclideanSpace ℝ (Fin (m + 1)) :=
            fun c ↦ (r j)⁻¹ • (proj_y c - proj_y c₀)
          have himg : S.image π = (S.image u_map).image (snapGrid ρ) := by ext q; simp [π, u_map]
          have htil : IsPartialCubeTiling (m + 1) ρ (S.image π) := by
            rw [himg]
            refine isPartialCubeTiling_image_snapGrid hρ_pos hρ_le1 (S.image u_map) fun u hu i ↦ ?_
            obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hu
            change |(r j)⁻¹ * (proj_y c i - proj_y c₀ i)| ≤ 1
            rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_le_iff₀ hs_pos, mul_one]
            exact hbox c hcS i
          let T_cle := nullPlaneModelCLE n₁ n₂ e hn₁_norm hn₂_norm hn₁₂ he_on horth₁ horth₂ hexp
            τ (capTail c₀) (deriv η (c₀ 0)) hs_pos.ne'
          let b_vec := (splitEuclideanCLE (m + 2) 2).symm
            (WithLp.toLp 2 (Fin.snoc
              (Fin.cons (-(r j)⁻¹ * c₀ 0) fun i : Fin m ↦ -(r j)⁻¹ * ⟪e i, capTail c₀⟫)
              (((r j) ^ 2)⁻¹ * (-η (c₀ 0) + deriv η (c₀ 0) * c₀ 0 +
                ⟪n₁, capTail c₀⟫ * ⟪n₂, capTail c₀⟫ +
                (1 / 2 : ℝ) * ∑ i : Fin m, τ i * ⟪e i, capTail c₀⟫ ^ 2))),
             0)
          have hdec := hB hp2 hp_le_m hρ_pos hρ_le1 (parabolicRescaleCurve η (c₀ 0) (r j))
            (parabolicRescaleCurve_isModelCurve hη (c₀ 0) hs_pos) τ hτ T_cle b_vec (S.image π)
            htil (fun q ↦ ∑ c ∈ S.filter fun c ↦ π c = q, f c)
            (fun q _hq ξ hξ ↦ by
              obtain ⟨c, hc_filt, hξc⟩ :=
                Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub (S.filter fun c ↦ π c = q) f hξ)
              obtain ⟨hcS, hπc⟩ := Finset.mem_filter.mp hc_filt
              have hmem := mem_hypersurfaceVerticalNbhd_iff.mp (hsupp c (hTsub (hS hcS)) hξc)
              have hvert := nullPlaneModel_vertical_sub η σ n₁ n₂ e hn₁_norm hn₂_norm hn₁₂ he_on
                horth₁ horth₂ hexp τ hquad (c₀ 0) (capTail c₀) hs_pos.ne' ξ
              have htail_norm :
                  ‖modelTail ξ - capTail c‖ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := by
                simpa only [Nat.cast_add, Nat.cast_ofNat] using
                  norm_modelTail_sub_capTail_le (zero_le_one.trans hA) hK_pos hmem.1
              have hK_le_ρs : K⁻¹ ≤ ρ * r j := by rw [hρs]; exact hr_ge_Kinv (j + 1)
              rw [mem_hypersurfaceVerticalNbhd_iff]
              constructor
              · rw [mem_hypersurfaceCube_iff]
                intro idx
                refine Fin.cases ?_ (fun i ↦ ?_) idx
                · rw [hvert.1]
                  have hsnap := mem_hypersurfaceCube_iff.mp
                    (mem_hypersurfaceCube_snapGrid hρ_pos (u_map c)) 0
                  change |(r j)⁻¹ * (c 0 - c₀ 0) - π c 0| ≤ ρ / 2 at hsnap
                  rw [hπc] at hsnap
                  have hξ0 : |(r j)⁻¹ * (ξ 0 - c 0)| ≤ A * Real.sqrt (m + 2 : ℝ) * ρ / 2 := by
                    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
                    have h1 := mem_hypersurfaceCube_iff.mp hmem.1 0
                    calc (r j)⁻¹ * |ξ 0 - c 0|
                        ≤ (r j)⁻¹ * (A * (ρ * r j) / 2) :=
                          mul_le_mul_of_nonneg_left (h1.trans (by gcongr))
                            (inv_nonneg.mpr hs_pos.le)
                      _ = A * 1 * ρ / 2 := by field_simp [hs_pos.ne']
                      _ ≤ A * Real.sqrt (m + 2 : ℝ) * ρ / 2 := by gcongr
                  calc |(r j)⁻¹ * (ξ 0 - c₀ 0) - q 0|
                      = |(r j)⁻¹ * (ξ 0 - c 0) + ((r j)⁻¹ * (c 0 - c₀ 0) - q 0)| := by
                          congr 1; ring
                    _ ≤ |(r j)⁻¹ * (ξ 0 - c 0)| + |(r j)⁻¹ * (c 0 - c₀ 0) - q 0| := abs_add_le _ _
                    _ ≤ A * Real.sqrt (m + 2 : ℝ) * ρ / 2 + ρ / 2 := add_le_add hξ0 hsnap
                    _ = A_mod * ρ / 2 := by dsimp only [A_mod]; ring
                · rw [hvert.2.1 i]
                  have hsnap := mem_hypersurfaceCube_iff.mp
                    (mem_hypersurfaceCube_snapGrid hρ_pos (u_map c)) i.succ
                  change |(r j)⁻¹ * (⟪e i, capTail c⟫ - ⟪e i, capTail c₀⟫) - π c i.succ| ≤
                    ρ / 2 at hsnap
                  rw [hπc, ← inner_sub_right] at hsnap
                  have he_err : |(r j)⁻¹ * ⟪e i, modelTail ξ - capTail c⟫| ≤
                      A * Real.sqrt (m + 2 : ℝ) * ρ / 2 := by
                    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
                    have h1 : |⟪e i, modelTail ξ - capTail c⟫| ≤
                        Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := by
                      calc |⟪e i, modelTail ξ - capTail c⟫|
                          ≤ ‖e i‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
                        _ = ‖modelTail ξ - capTail c‖ := by rw [he_on.1 i, one_mul]
                        _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := htail_norm
                    calc (r j)⁻¹ * |⟪e i, modelTail ξ - capTail c⟫|
                        ≤ (r j)⁻¹ * (Real.sqrt (m + 2 : ℝ) * (A * (ρ * r j) / 2)) :=
                          mul_le_mul_of_nonneg_left (h1.trans (by gcongr))
                            (inv_nonneg.mpr hs_pos.le)
                      _ = A * Real.sqrt (m + 2 : ℝ) * ρ / 2 := by field_simp [hs_pos.ne']
                  have hsplit : (r j)⁻¹ * ⟪e i, modelTail ξ - capTail c₀⟫ =
                      (r j)⁻¹ * ⟪e i, modelTail ξ - capTail c⟫ +
                        (r j)⁻¹ * ⟪e i, capTail c - capTail c₀⟫ := by
                    rw [← mul_add, ← inner_add_right]; congr 2; abel
                  rw [hsplit]
                  calc |(r j)⁻¹ * ⟪e i, modelTail ξ - capTail c⟫ +
                          (r j)⁻¹ * ⟪e i, capTail c - capTail c₀⟫ - q i.succ|
                      = |(r j)⁻¹ * ⟪e i, modelTail ξ - capTail c⟫ +
                          ((r j)⁻¹ * ⟪e i, capTail c - capTail c₀⟫ - q i.succ)| := by congr 1; ring
                    _ ≤ |(r j)⁻¹ * ⟪e i, modelTail ξ - capTail c⟫| +
                          |(r j)⁻¹ * ⟪e i, capTail c - capTail c₀⟫ - q i.succ| := abs_add_le _ _
                    _ ≤ A * Real.sqrt (m + 2 : ℝ) * ρ / 2 + ρ / 2 := add_le_add he_err hsnap
                    _ = A_mod * ρ / 2 := by dsimp only [A_mod]; ring
              · rw [hvert.2.2, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos))]
                have hdt : |c 0 - c₀ 0| ≤ r j := by simpa [proj_y] using hbox c hcS 0
                have hKγ_ge1 : (1 : ℝ) ≤ K ^ γ := Real.one_le_rpow (by linarith) hγ_pos.le
                have hn1_ξ : |⟪n₁, modelTail ξ - capTail c₀⟫| ≤
                    (A * Real.sqrt (m + 2 : ℝ) + 2 * (2 * C₁ + M + 1)) * K ^ γ * r j := by
                  have h1 : |⟪n₁, modelTail ξ - capTail c⟫| ≤
                      A * Real.sqrt (m + 2 : ℝ) * K ^ γ * r j := by
                    have hK_le : K⁻¹ ≤ K ^ γ * r j :=
                      (hr_ge_Kinv j).trans
                        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKγ_ge1 hs_pos.le)
                    calc |⟪n₁, modelTail ξ - capTail c⟫|
                        ≤ ‖n₁‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
                      _ = ‖modelTail ξ - capTail c‖ := by rw [hn₁_norm, one_mul]
                      _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := htail_norm
                      _ ≤ Real.sqrt (m + 2 : ℝ) * (A * (K ^ γ * r j)) :=
                          mul_le_mul_of_nonneg_left
                            ((half_le_self (by positivity)).trans
                              (mul_le_mul_of_nonneg_left hK_le (zero_le_one.trans hA)))
                            (Real.sqrt_nonneg _)
                      _ = A * Real.sqrt (m + 2 : ℝ) * K ^ γ * r j := by ring
                  have h2 := hn₁_bound (hS hcS) (hS hc₀) (hr_ge_Kinv j) hdt
                  have hsplit : ⟪n₁, modelTail ξ - capTail c₀⟫ =
                      ⟪n₁, modelTail ξ - capTail c⟫ + ⟪n₁, capTail c - capTail c₀⟫ := by
                    rw [← inner_add_right]; congr 1; abel
                  rw [hsplit]
                  calc |⟪n₁, modelTail ξ - capTail c⟫ + ⟪n₁, capTail c - capTail c₀⟫|
                      ≤ |⟪n₁, modelTail ξ - capTail c⟫| + |⟪n₁, capTail c - capTail c₀⟫| :=
                        abs_add_le _ _
                    _ ≤ A * Real.sqrt (m + 2 : ℝ) * K ^ γ * r j +
                          2 * (2 * C₁ + M + 1) * K ^ γ * r j := add_le_add h1 h2
                    _ = (A * Real.sqrt (m + 2 : ℝ) + 2 * (2 * C₁ + M + 1)) * K ^ γ * r j := by ring
                have hn2_ξ : |⟪n₂, modelTail ξ - capTail c₀⟫| ≤
                    (A * Real.sqrt (m + 2 : ℝ) + 1) * K⁻¹ := by
                  have h1 : |⟪n₂, modelTail ξ - capTail c⟫| ≤
                      A * Real.sqrt (m + 2 : ℝ) * K⁻¹ := by
                    calc |⟪n₂, modelTail ξ - capTail c⟫|
                        ≤ ‖n₂‖ * ‖modelTail ξ - capTail c‖ := abs_real_inner_le_norm _ _
                      _ = ‖modelTail ξ - capTail c‖ := by rw [hn₂_norm, one_mul]
                      _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹ / 2) := htail_norm
                      _ ≤ Real.sqrt (m + 2 : ℝ) * (A * K⁻¹) :=
                          mul_le_mul_of_nonneg_left (half_le_self (by positivity))
                            (Real.sqrt_nonneg _)
                      _ = A * Real.sqrt (m + 2 : ℝ) * K⁻¹ := by ring
                  have h2 : |⟪n₂, capTail c - capTail c₀⟫| ≤ K⁻¹ := by
                    rw [inner_sub_right]; exact hTn₂ c (hS hcS) c₀ (hS hc₀)
                  have hsplit : ⟪n₂, modelTail ξ - capTail c₀⟫ =
                      ⟪n₂, modelTail ξ - capTail c⟫ + ⟪n₂, capTail c - capTail c₀⟫ := by
                    rw [← inner_add_right]; congr 1; abel
                  rw [hsplit]
                  calc |⟪n₂, modelTail ξ - capTail c⟫ + ⟪n₂, capTail c - capTail c₀⟫|
                      ≤ |⟪n₂, modelTail ξ - capTail c⟫| + |⟪n₂, capTail c - capTail c₀⟫| :=
                        abs_add_le _ _
                    _ ≤ A * Real.sqrt (m + 2 : ℝ) * K⁻¹ + K⁻¹ := add_le_add h1 h2
                    _ = (A * Real.sqrt (m + 2 : ℝ) + 1) * K⁻¹ := by ring
                have hprod_ξ : |⟪n₁, modelTail ξ - capTail c₀⟫ * ⟪n₂, modelTail ξ - capTail c₀⟫| ≤
                    C_prod * (ρ * r j) ^ 2 := by
                  rw [abs_mul]
                  have hR₀_inv_le1 : R₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                  calc |⟪n₁, modelTail ξ - capTail c₀⟫| * |⟪n₂, modelTail ξ - capTail c₀⟫|
                      ≤ ((A * Real.sqrt (m + 2 : ℝ) + 2 * (2 * C₁ + M + 1)) * K ^ γ * r j) *
                          ((A * Real.sqrt (m + 2 : ℝ) + 1) * K⁻¹) :=
                        mul_le_mul hn1_ξ hn2_ξ (abs_nonneg _) (by positivity)
                    _ = C_prod * (K ^ γ * r j * K⁻¹) := by dsimp only [C_prod]; ring
                    _ = C_prod * (R₀⁻¹ * (r (j + 1)) ^ 2) := by rw [hr_id j]
                    _ ≤ C_prod * (1 * (r (j + 1)) ^ 2) := by gcongr
                    _ = C_prod * (ρ * r j) ^ 2 := by rw [one_mul, hρs]
                have hK_sq : K⁻¹ ^ 2 ≤ (ρ * r j) ^ 2 :=
                  pow_le_pow_left₀ (inv_nonneg.mpr hK_pos.le) hK_le_ρs 2
                calc ((r j) ^ 2)⁻¹ *
                      |(ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
                        ⟪n₁, modelTail ξ - capTail c₀⟫ * ⟪n₂, modelTail ξ - capTail c₀⟫|
                    ≤ ((r j) ^ 2)⁻¹ * (K⁻¹ ^ 2 + C_prod * (ρ * r j) ^ 2) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      exact (abs_add_le _ _).trans (add_le_add hmem.2 hprod_ξ)
                  _ ≤ ((r j) ^ 2)⁻¹ * ((ρ * r j) ^ 2 + C_prod * (ρ * r j) ^ 2) := by gcongr
                  _ = (1 + C_prod) * ρ ^ 2 := by field_simp [hs_pos.ne'])
          have hCeq : B * ρ ^ (-(ε / 4)) * ρ ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) =
              C_step j := by
            dsimp only [C_step, e_step, E_p]
            rw [mul_assoc, ← Real.rpow_add hρ_pos]
            congr 2; ring
          rwa [hCeq] at hdec)
        T (Finset.Subset.refl _) ⟨c_init, hc_init, fun c hc idx ↦ by
          rw [hr0]
          refine Fin.cases ?_ (fun i ↦ ?_) idx
          · change |c 0 - c_init 0| ≤ R₀
            have h1 := abs_le_two_of_mem_partialCubeTiling h𝓣 (hTsub hc) 0
            have h2 := abs_le_two_of_mem_partialCubeTiling h𝓣 (hTsub hc_init) 0
            calc |c 0 - c_init 0| ≤ |c 0| + |c_init 0| := abs_sub _ _
              _ ≤ 2 + 2 := add_le_add h1 h2
              _ ≤ R₀ := by linarith [hR₀_ge4]
          · change |⟪e i, capTail c⟫ - ⟪e i, capTail c_init⟫| ≤ R₀
            rw [← inner_sub_right]
            calc |⟪e i, capTail c - capTail c_init⟫|
                ≤ ‖e i‖ * ‖capTail c - capTail c_init‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (‖capTail c‖ + ‖capTail c_init‖) := by
                  rw [he_on.1 i]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
              _ ≤ 2 * Real.sqrt (m + 2 : ℝ) + 2 * Real.sqrt (m + 2 : ℝ) := by
                  rw [one_mul]; exact add_le_add
                    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
                      norm_capTail_le_of_mem_partialCubeTiling h𝓣 (hTsub hc))
                    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
                      norm_capTail_le_of_mem_partialCubeTiling h𝓣 (hTsub hc_init))
              _ ≤ R₀ := by dsimp only [R₀]; linarith⟩
      -- Collapse telescoping product on `T`.
      have hprod : ∏ j ∈ Finset.range J, C_step j = B ^ J * (r J / r 0) ^ (-e_step) :=
        prod_range_step_rpow B e_step r J (fun j _ ↦ hr_pos j)
      rw [hprod, hr0] at href
      refine hypersurfaceDecouplingBound_mono ?_ href
      have hrat : K⁻¹ ≤ r J / R₀ := by
        have h1 : r J / R₀ = K ^ (-((1 - γ) * (1 - (2 : ℝ) ^ (-(J : ℝ))))) := by
          dsimp only [r]; field_simp [hR₀_pos.ne']
        rw [h1, ← Real.rpow_neg_one K]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hr_exp_ge J)
      have hrpow_le : (r J / R₀) ^ (-e_step) ≤ K ^ e_step := by
        have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hK_pos) hrat (neg_nonpos.mpr hestep_nn)
        rwa [Real.inv_rpow hK_pos.le, Real.rpow_neg hK_pos.le, inv_inv] at h1
      dsimp only [C_fib]
      gcongr)
  -- Combine slab bound with `C_fib`.
  refine hypersurfaceDecouplingBound_mono ?_ hslab
  have hN_le : ((⌊(B_tail - -B_tail) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * B_tail + 1) * K := by
    have hfl : (⌊(B_tail - -B_tail) / K⁻¹⌋₊ : ℝ) ≤ 2 * B_tail * K := by
      calc (⌊(B_tail - -B_tail) / K⁻¹⌋₊ : ℝ)
          ≤ (B_tail - -B_tail) / K⁻¹ :=
            Nat.floor_le (div_nonneg (by linarith [hBtail_nn]) (inv_nonneg.mpr hK_pos.le))
        _ = 2 * B_tail * K := by field_simp [hK_pos.ne']; ring
    have hmul : (2 * B_tail + 1) * K = 2 * B_tail * K + K := by ring
    push_cast; linarith
  have h12p : 1 - 2 / p = 2 * E_p := by dsimp only [E_p]; ring
  have hN_pow : ((⌊(B_tail - -B_tail) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ^ (1 - 2 / p) ≤
      (2 * B_tail + 1) ^ (1 - 2 / p) * K ^ (2 * E_p) := by
    rw [← h12p, ← Real.mul_rpow (by linarith) hK_pos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by rw [h12p]; linarith)
  have hK_comb : K ^ (2 * E_p) * (K ^ e_step * K ^ (ε / 4)) =
      K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) := by
    rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
    congr 1; dsimp only [e_step]; push_cast; ring
  calc ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
          (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
            ((⌊(B_tail - -B_tail) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ^ (1 - 2 / p))) * C_fib
      ≤ ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
          (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
            ((2 * B_tail + 1) ^ (1 - 2 / p) * K ^ (2 * E_p)))) * C_fib := by
        have hL1 : 0 ≤ cubeCutoffL1Norm 1 := hL1_pos.le
        gcongr
    _ = C_nar * (K ^ (2 * E_p) * (K ^ e_step * K ^ (ε / 4))) := by
        dsimp only [C_nar, C_slab_const, C_fib]; ring
    _ = C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) := by rw [hK_comb]

end NarrowCasesTwoThree

/-! ### Section 2: Main Narrow Hyperplane Decoupling Theorem -/

section MainTheorem

/-- **Bourgain–Demeter narrow hyperplane decoupling** for all dimensions `k : ℕ`:
assuming `ModelDecouplingProp m` for all `m < k`, for every `2 ≤ K`, model curve `η`, sign tuple
`σ`, unit vector `H ∈ ℝ^{k + 2}`, and partial `K⁻¹`-cube tiling `𝓣` whose unit normals lie in the
`C_ang * K⁻¹`-neighborhood of `Hᗮ`, aperture-`A` vertical caps of thickness `K⁻¹ ^ 2` decouple at
`critExp k` with constant `C_nar * K ^ ((k + 1) * (1 / 2 - 1 / critExp k) + ε / 2)`. -/
theorem narrowHyperplane_decoupling (k : ℕ) (hIH : ∀ m < k, ModelDecouplingProp m)
    {ε M c_eta A C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc_eta : 0 < c_eta) (hA : 1 ≤ A)
    (hCang : 0 ≤ C_ang) :
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin (k + 2))), ‖H‖ = 1 →
              ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
                IsPartialCubeTiling (k + 1) K⁻¹ 𝓣 →
                (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) →
                  𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                  (∀ c ∈ 𝓣,
                    tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
                        (hypersurfaceCube c (A * K⁻¹))) →
                  HypersurfaceDecouplingBound 𝓣 f (critExp k) (critExp k)
                    (C_nar * K ^ ((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp k) + ε / 2)) := by
  match k with
  | 0 =>
    obtain ⟨C_nar, hC_pos, h0⟩ := narrow_k0_decoupling hε hM hc_eta hCang
    exact ⟨C_nar, hC_pos, fun hK2 η hη σ hσ H hH 𝓣 h𝓣 hnar f _ ↦ by
      simpa only [Nat.cast_zero] using h0 hK2 η hη σ hσ H hH 𝓣 h𝓣 hnar f⟩
  | 1 => simpa only [Nat.cast_one] using narrow_k1_decoupling hε hM hc_eta hA hCang
  | m + 2 =>
    obtain ⟨C₁, hC₁, hcase1⟩ := narrow_case1_small_v (hIH (m + 1) (by omega))
      hε hM hc_eta hA hCang
    obtain ⟨C₂, hC₂, hcase2⟩ := narrow_case2_eigenvector_v (hIH m (by omega))
      hε hM hA hCang
    obtain ⟨C₃, hC₃, hcase3⟩ := narrow_case3_null_plane_v (hIH m (by omega))
      hε hM hc_eta hA hCang
    let C_nar : ℝ := max C₁ (max C₂ C₃)
    have hCnar_pos : 0 < C_nar := lt_of_lt_of_le hC₁ (le_max_left _ _)
    refine ⟨C_nar, hCnar_pos, fun {K} hK2 η hη σ hσ H hH 𝓣 h𝓣 hnar f hsupp ↦ ?_⟩
    have hK_pos : 0 < K := by linarith
    have hKpow_nn : 0 ≤ K ^ (((m + 2 : ℕ) + 1 : ℝ) *
        ((1 : ℝ) / 2 - 1 / critExp (m + 2)) + ε / 2) :=
      Real.rpow_nonneg hK_pos.le _
    let γ : ℝ := min (1 / 16 : ℝ) (ε / (16 * (m + 4 : ℝ)))
    by_cases hsmall : ‖modelTail H‖ ≤ K ^ (-γ)
    · exact hypersurfaceDecouplingBound_mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hKpow_nn)
        (hcase1 hK2 η hη σ hσ H hH hsmall 𝓣 h𝓣 hnar f hsupp)
    · push Not at hsmall
      by_cases hpos : diagSignLM σ (modelTail H) = modelTail H
      · exact hypersurfaceDecouplingBound_mono
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hKpow_nn)
          (hcase2 hK2 η hη σ hσ H hH hsmall 1 (Or.inl rfl) (by simpa using hpos)
            𝓣 h𝓣 hnar f hsupp)
      · by_cases hneg : diagSignLM σ (modelTail H) = -modelTail H
        · exact hypersurfaceDecouplingBound_mono
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hKpow_nn)
            (hcase2 hK2 η hη σ hσ H hH hsmall (-1) (Or.inr rfl) (by simpa using hneg)
              𝓣 h𝓣 hnar f hsupp)
        · exact hypersurfaceDecouplingBound_mono
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hKpow_nn)
            (hcase3 hK2 η hη σ hσ H hH hsmall hpos hneg 𝓣 h𝓣 hnar f hsupp)

end MainTheorem

end MeasureTheory
