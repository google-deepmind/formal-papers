module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.HyperplaneDecoupling
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzSlicing

/-!
# Flat 1D Slab Slicing and Subspace Hyperplane Decoupling

Combines the affine-frequency coordinate slicing and `J`-invariant orthonormal diagonalization from
`HyperplaneDecoupling` with 1D flat `ℓ^p(L^p)` decoupling (`flat_ellp_lp_decoupling 1`) to prove
flat slab slicing and lower-dimensional hyperplane decoupling.

## Main declarations

* `MeasureTheory.grid_card_le_of_dist`: cardinality bound for `L⁻¹`-grid index sets of bounded
  Euclidean diameter.
* `MeasureTheory.hyperplane_flat_slice_1d`: 1D flat slab decoupling along any unit direction
  `u ∈ ℝ^m` with sharp factor `C * L ^ (2 * (1 / 2 - 1 / p))` and zero `L ^ ε` loss.
* `MeasureTheory.hyperplane_subspace_decoupling`: reduction of any `C_U * L⁻¹`-neighborhood of a
  translate of a `J`-invariant `d`-dimensional subspace `W ⊆ ℝ^m` to `ModelQuadDecouplingDim d`.
* `MeasureTheory.hyperplane_decoupling_step`: unified narrow hyperplane decoupling step in
  dimension `m ≥ 1` assuming `ModelQuadDecouplingDim d` for all `1 ≤ d < m`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section HyperplaneSlicing

/-- A finite set `𝒯` of level-`L` grid indices whose centers all lie within Euclidean distance
`R * L⁻¹` of one another has cardinality at most `(2 * ⌈R⌉₊ + 1) ^ m`. -/
lemma grid_card_le_of_dist {m L : ℕ} (hL : 1 ≤ L) {R : ℝ}
    (𝒯 : Finset (Fin m → Fin (2 * L)))
    (hdist : ∀ τ₁ ∈ 𝒯, ∀ τ₂ ∈ 𝒯, ‖gridCenter m L τ₁ - gridCenter m L τ₂‖ ≤ R * (L : ℝ)⁻¹) :
    𝒯.card ≤ (2 * ⌈R⌉₊ + 1) ^ m := by
  classical
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · simp
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set N : ℕ := ⌈R⌉₊
  let ψ : (Fin m → Fin (2 * L)) → (Fin m → ℤ) := fun τ i ↦ ((τ i).val : ℤ)
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    ext i
    have hi : ((a i).val : ℤ) = ((b i).val : ℤ) := congrArg (fun f : Fin m → ℤ ↦ f i) hab
    exact Int.ofNat.inj hi
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦
      Finset.Icc (((τ₀ i).val : ℤ) - (N : ℤ)) (((τ₀ i).val : ℤ) + (N : ℤ))
  have hsub : 𝒯.image ψ ⊆ box := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨τ, hτ, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hd : |gridCenter m L τ i - gridCenter m L τ₀ i| ≤ R * (L : ℝ)⁻¹ :=
      (PiLp.norm_apply_le (gridCenter m L τ - gridCenter m L τ₀) i).trans (hdist τ hτ τ₀ hτ₀)
    have hdiff : gridCenter m L τ i - gridCenter m L τ₀ i =
        (((τ i).val : ℝ) - ((τ₀ i).val : ℝ)) * (L : ℝ)⁻¹ := by
      simp only [gridCenter_apply]; field_simp [hLr.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hLr)] at hd
    have h1 : |((τ i).val : ℝ) - ((τ₀ i).val : ℝ)| ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hd hLr.le
      rw [mul_assoc, inv_mul_cancel₀ hLr.ne', mul_one, mul_assoc, inv_mul_cancel₀ hLr.ne',
        mul_one] at hmul
      exact hmul.trans (Nat.le_ceil R)
    rcases abs_le.mp h1 with ⟨hlo, hhi⟩
    constructor
    · change ((τ₀ i).val : ℤ) - (N : ℤ) ≤ ((τ i).val : ℤ)
      exact Int.cast_le (R := ℝ).mp (by push_cast; linarith)
    · change ((τ i).val : ℤ) ≤ ((τ₀ i).val : ℤ) + (N : ℤ)
      exact Int.cast_le (R := ℝ).mp (by push_cast; linarith)
  calc 𝒯.card = (𝒯.image ψ).card := (Finset.card_image_of_injective 𝒯 hψ_inj).symm
    _ ≤ box.card := Finset.card_le_card hsub
    _ = ∏ i : Fin m, (Finset.Icc (((τ₀ i).val : ℤ) - (N : ℤ)) (((τ₀ i).val : ℤ) + (N : ℤ))).card :=
        Fintype.card_piFinset _
    _ = (2 * N + 1) ^ m := by
        have hcard : ∀ i : Fin m,
            (Finset.Icc (((τ₀ i).val : ℤ) - (N : ℤ)) (((τ₀ i).val : ℤ) + (N : ℤ))).card =
              2 * N + 1 := fun i ↦ by
          rw [Int.card_Icc]
          have h : (((τ₀ i).val : ℤ) + (N : ℤ) + 1 - (((τ₀ i).val : ℤ) - (N : ℤ))) =
              ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h, Int.toNat_natCast]
        simp [hcard]

private lemma norm_liftHoriz_zero {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖liftHoriz u 0‖ = ‖u‖ := by
  have hsq : ‖liftHoriz u 0‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp
  nlinarith [norm_nonneg (liftHoriz u 0), norm_nonneg u]

private lemma inner_liftHoriz_zero {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1)))
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪ξ, liftHoriz u 0⟫ = ⟪hypersurfaceHorizProj ξ, u⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  simp

/-- **1D flat slab slicing along any unit direction `u ∈ ℝ^m`**: partitions a family of level-`L`
cap pieces `g τ` into `O(L)` slabs indexed by `⌊⟪gridCenter m L τ, u⟫ * L⌋` and decouples the
slabs via `flat_ellp_lp_decoupling 1` with sharp factor `C * L ^ (2 * (1 / 2 - 1 / p))`. -/
theorem hyperplane_flat_slice_1d (m : ℕ) {B_h : ℝ} (hBh : 1 ≤ B_h) :
    ∃ C_flat : ℝ, 0 < C_flat ∧ ∀ {p : ℝ}, 2 ≤ p →
      ∀ {L : ℕ}, 1 ≤ L → ∀ (u : EuclideanSpace ℝ (Fin m)), ‖u‖ = 1 →
        ∀ (𝒯 : Finset (Fin m → Fin (2 * L)))
          (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
          (∀ τ ∈ 𝒯, ∀ ξ ∈ tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
            hypersurfaceHorizProj ξ ∈ hypersurfaceCube (gridCenter m L τ) (B_h * (L : ℝ)⁻¹)) →
          (∫⁻ x, ‖∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
              (∑ k ∈ 𝒯.image (fun τ ↦ ⌊⟪gridCenter m L τ, u⟫ * (L : ℝ)⌋),
                ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ ⌊⟪gridCenter m L τ, u⟫ * (L : ℝ)⌋ = k),
                  (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  obtain ⟨C₁, hC₁_pos, hflat1⟩ := flat_ellp_lp_decoupling 1
  set R_sl : ℝ := Real.sqrt (m : ℝ) * B_h / 2 + 1
  have hRsl_pos : 0 < R_sl := by positivity
  set M_u : ℕ := ⌈Real.sqrt (m : ℝ)⌉₊ + 1
  set B_ov : ℕ := 2 * ⌈2 * R_sl⌉₊ + 1
  have hBov_ge1 : 1 ≤ B_ov := by omega
  have hMu_ge1 : 1 ≤ M_u := by omega
  set C_flat : ℝ := C₁ * (B_ov : ℝ) * (2 * (M_u : ℝ) + 1)
  have hCflat_pos : 0 < C_flat := by positivity
  refine ⟨C_flat, hCflat_pos, fun {p} hp {L} hL u hu 𝒯 g hsupp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let slabIdx : (Fin m → Fin (2 * L)) → ℤ := fun τ ↦ ⌊⟪gridCenter m L τ, u⟫ * (L : ℝ)⌋
  let slabs : Finset ℤ := 𝒯.image slabIdx
  let H : ℤ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun k ↦ ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k), g τ
  have hsum_eq : ∀ x, (∑ k ∈ slabs, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) =
      ∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
    have hH_app : ∀ k, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
          (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun k ↦ by simp [H]
    simp_rw [hH_app]
    exact Finset.sum_fiberwise_of_maps_to (fun _ hτ ↦ Finset.mem_image_of_mem slabIdx hτ) _
  have hslabs_card : slabs.card ≤ (2 * M_u + 1) * L := by
    have hsub : slabs ⊆ Finset.Icc (-((M_u * L : ℕ) : ℤ)) ((M_u * L : ℕ) : ℤ) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨τ, _, rfl⟩
      rw [Finset.mem_Icc]
      have hc_norm : ‖gridCenter m L τ‖ ≤ Real.sqrt (m : ℝ) := by
        have hsq : ‖gridCenter m L τ‖ ^ 2 ≤ (m : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin m, ‖gridCenter m L τ i‖ ^ 2
              ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                have h1 := mem_unitFreqCube_iff_abs_le.mp (gridCenter_mem_unitFreqCube hL_pos τ) i
                rw [Real.norm_eq_abs, sq_abs]
                nlinarith [abs_le.mp h1]
            _ = (m : ℝ) := by simp
        calc ‖gridCenter m L τ‖ = Real.sqrt (‖gridCenter m L τ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
      have hinner : |⟪gridCenter m L τ, u⟫| ≤ (M_u : ℝ) := by
        calc |⟪gridCenter m L τ, u⟫| ≤ ‖gridCenter m L τ‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (m : ℝ) * 1 := by
              rw [hu]; exact mul_le_mul_of_nonneg_right hc_norm zero_le_one
          _ ≤ (M_u : ℝ) := by
            have hceil := Nat.le_ceil (Real.sqrt (m : ℝ))
            dsimp [M_u]; push_cast; linarith
      have hprod : |⟪gridCenter m L τ, u⟫ * (L : ℝ)| ≤ ((M_u * L : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_pos hLr_pos, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hinner hLr_pos.le
      rcases abs_le.mp hprod with ⟨hlo, hhi⟩
      constructor
      · refine Int.le_floor.mpr ?_
        simpa using hlo
      · refine Int.floor_le_iff.mpr ?_
        have h1 : (((M_u * L : ℕ) : ℤ) : ℝ) + 1 = ((M_u * L : ℕ) : ℝ) + 1 := by push_cast; rfl
        linarith
    calc slabs.card ≤ (Finset.Icc (-((M_u * L : ℕ) : ℤ)) ((M_u * L : ℕ) : ℤ)).card :=
          Finset.card_le_card hsub
      _ = 2 * (M_u * L) + 1 := by
          rw [Int.card_Icc]
          have h1 : ((M_u * L : ℕ) : ℤ) + 1 - -((M_u * L : ℕ) : ℤ) =
              ((2 * (M_u * L) + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, Int.toNat_natCast]
      _ ≤ (2 * M_u + 1) * L := by nlinarith
  -- Construct orthogonal rotation sending the 1D slice coordinate to `⟪x, u⟫`.
  have hu_lift : ‖liftHoriz u 0‖ = 1 := by rw [norm_liftHoriz_zero, hu]
  let swapLE : EuclideanSpace ℝ (Fin (1 + m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun ζ ↦ liftHoriz (euclidSplitCLE 1 m ζ).2 ((euclidSplitCLE 1 m ζ).1 0)
      invFun := fun ξ ↦ (euclidSplitCLE 1 m).symm
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ (Fin.last m)), hypersurfaceHorizProj ξ)
      map_add' := fun a b ↦ by
        rw [map_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, liftHoriz_add]
      map_smul' := fun r a ↦ by
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      left_inv := fun ζ ↦ by
        dsimp only
        have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦
              liftHoriz (euclidSplitCLE 1 m ζ).2 ((euclidSplitCLE 1 m ζ).1 0) (Fin.last m)),
            hypersurfaceHorizProj
              (liftHoriz (euclidSplitCLE 1 m ζ).2 ((euclidSplitCLE 1 m ζ).1 0))) =
            euclidSplitCLE 1 m ζ := by
          refine Prod.ext ?_ (hypersurfaceHorizProj_liftHoriz _ _)
          ext i; rw [Fin.eq_zero i]; simp
        rw [h1, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun ξ ↦ by
        dsimp only
        rw [ContinuousLinearEquiv.apply_symm_apply]
        simp }
  let A_rot : EuclideanSpace ℝ (Fin (1 + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    swapLE.toContinuousLinearEquiv.trans
      (tubeFrame (liftHoriz u 0) hu_lift).toContinuousLinearEquiv
  let ξ₀ : ℤ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ) * (L : ℝ)⁻¹
  set r_sl : ℝ := R_sl * (L : ℝ)⁻¹
  have hrsl_pos : 0 < r_sl := by positivity
  let S : ℤ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦ Metric.closedBall (ξ₀ k) r_sl
  have hH_slice_supp : ∀ k ∈ slabs, ∀ ξ ∈ tsupport (𝓕 (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
      ∃ z ∈ S k, ∃ w : EuclideanSpace ℝ (Fin m),
        A_rot ((euclidSplitCLE 1 m).symm (z, w)) + 0 = ξ := by
    intro k _ ξ hξ
    have hcont_proj : Continuous (hypersurfaceHorizProj (m := m)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun i : Fin m ↦
          PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i.castSucc)
    have hcl_slab : IsClosed {η : EuclideanSpace ℝ (Fin (m + 1)) |
        |⟪hypersurfaceHorizProj η, u⟫ - (k : ℝ) * (L : ℝ)⁻¹| ≤ r_sl} :=
      isClosed_le ((continuous_inner.comp (hcont_proj.prodMk continuous_const)).sub
        continuous_const).abs continuous_const
    have hξ_in : |⟪hypersurfaceHorizProj ξ, u⟫ - (k : ℝ) * (L : ℝ)⁻¹| ≤ r_sl := by
      refine hpTsupport_fourierSumSubset _ g hcl_slab (fun τ hτ η hη ↦ ?_) hξ
      rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hk_eq⟩
      have hx_cube := hsupp τ hτ_mem η hη
      have hxc_norm : ‖hypersurfaceHorizProj η - gridCenter m L τ‖ ≤
          Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
        have hsq : ‖hypersurfaceHorizProj η - gridCenter m L τ‖ ^ 2 ≤
            (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin m, ‖(hypersurfaceHorizProj η - gridCenter m L τ) i‖ ^ 2
              ≤ ∑ _i : Fin m, (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs, PiLp.sub_apply]
                exact pow_le_pow_left₀ (abs_nonneg _) (hx_cube i) 2
            _ = (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := by simp
        calc ‖hypersurfaceHorizProj η - gridCenter m L τ‖
            = Real.sqrt (‖hypersurfaceHorizProj η - gridCenter m L τ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      have h1 : |⟪hypersurfaceHorizProj η, u⟫ - ⟪gridCenter m L τ, u⟫| ≤
          Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
        rw [← inner_sub_left]
        calc |⟪hypersurfaceHorizProj η - gridCenter m L τ, u⟫|
            ≤ ‖hypersurfaceHorizProj η - gridCenter m L τ‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by rw [hu, mul_one]; exact hxc_norm
      have h2 : |⟪gridCenter m L τ, u⟫ - (k : ℝ) * (L : ℝ)⁻¹| ≤ (L : ℝ)⁻¹ := by
        have hfl_le : (k : ℝ) ≤ ⟪gridCenter m L τ, u⟫ * (L : ℝ) := by
          rw [← hk_eq]; exact Int.floor_le _
        have hfl_lt : ⟪gridCenter m L τ, u⟫ * (L : ℝ) < (k : ℝ) + 1 := by
          rw [← hk_eq]; exact Int.lt_floor_add_one _
        have hdiff : ⟪gridCenter m L τ, u⟫ - (k : ℝ) * (L : ℝ)⁻¹ =
            (⟪gridCenter m L τ, u⟫ * (L : ℝ) - (k : ℝ)) * (L : ℝ)⁻¹ := by
          field_simp [hLr_pos.ne']
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hLr_pos), abs_of_nonneg (by linarith)]
        nlinarith [inv_pos.mpr hLr_pos]
      have htri : |⟪hypersurfaceHorizProj η, u⟫ - (k : ℝ) * (L : ℝ)⁻¹| ≤
          |⟪hypersurfaceHorizProj η, u⟫ - ⟪gridCenter m L τ, u⟫| +
            |⟪gridCenter m L τ, u⟫ - (k : ℝ) * (L : ℝ)⁻¹| := by
        have heq : ⟪hypersurfaceHorizProj η, u⟫ - (k : ℝ) * (L : ℝ)⁻¹ =
            (⟪hypersurfaceHorizProj η, u⟫ - ⟪gridCenter m L τ, u⟫) +
              (⟪gridCenter m L τ, u⟫ - (k : ℝ) * (L : ℝ)⁻¹) := by ring
        rw [heq]; exact abs_add_le _ _
      dsimp [r_sl, R_sl]; linarith
    let q := (tubeFrame (liftHoriz u 0) hu_lift).symm ξ
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ q (Fin.last m)
    let w : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj q
    refine ⟨z, ?_, w, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      have hz0 : z 0 = ⟪hypersurfaceHorizProj ξ, u⟫ := by
        dsimp [z, q]
        rw [tubeFrame_symm_last, inner_liftHoriz_zero]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
        hz0, ξ₀]
      exact hξ_in
    · rw [add_zero]
      have hA_rot_app : A_rot ((euclidSplitCLE 1 m).symm (z, w)) =
          tubeFrame (liftHoriz u 0) hu_lift (liftHoriz w (z 0)) := by
        change (tubeFrame (liftHoriz u 0) hu_lift)
          (swapLE.toFun ((euclidSplitCLE 1 m).symm (z, w))) = _
        congr 1
        dsimp only [swapLE]
        rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hA_rot_app]
      have hzw : liftHoriz w (z 0) = q := liftHoriz_proj q
      rw [hzw]
      exact (tubeFrame (liftHoriz u 0) hu_lift).apply_symm_apply ξ
  have hdec_slice : (∫⁻ x, ‖∑ k ∈ slabs, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
        (1 / p) ≤
      ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
        (∑ k ∈ slabs, ∫⁻ x, ‖(H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    refine decoupling_slice_affine (by omega : 1 + m = m + 1) A_rot 0 (by linarith) slabs H S
      (fun _ _ ↦ Metric.isClosed_closedBall) hH_slice_supp fun g₁ hg₁ ↦ ?_
    let A1 : ℤ → EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 r_sl hrsl_pos.ne')
    have hA1_symm : ∀ (k : ℤ) (v : EuclideanSpace ℝ (Fin 1)), (A1 k).symm v = r_sl⁻¹ • v :=
      fun _ _ ↦ rfl
    have hflat := hflat1 hp B_ov slabs A1 ξ₀ g₁
      (fun k hk z hz ↦ by
        have hmem := Metric.mem_closedBall.mp (hg₁ k hk hz)
        rw [dist_eq_norm] at hmem
        rw [hA1_symm k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrsl_pos)]
        calc r_sl⁻¹ * ‖z - ξ₀ k‖ ≤ r_sl⁻¹ * r_sl := mul_le_mul_of_nonneg_left hmem (by positivity)
          _ = 1 := inv_mul_cancel₀ hrsl_pos.ne')
      (fun z ↦ by
        let N := ⌈2 * R_sl⌉₊
        let t := slabs.filter fun k ↦ k ∈ Finset.Icc (⌊z 0 * (L : ℝ)⌋ - (N : ℤ))
          (⌊z 0 * (L : ℝ)⌋ + (N : ℤ))
        refine ⟨t, Finset.filter_subset _ _, ?_, fun k hk h2 ↦ ?_⟩
        · calc t.card ≤ (Finset.Icc (⌊z 0 * (L : ℝ)⌋ - (N : ℤ))
                (⌊z 0 * (L : ℝ)⌋ + (N : ℤ))).card :=
                Finset.card_le_card fun k hk ↦ (Finset.mem_filter.mp hk).2
            _ = B_ov := by
                rw [Int.card_Icc]
                have h1 : ⌊z 0 * (L : ℝ)⌋ + (N : ℤ) + 1 - (⌊z 0 * (L : ℝ)⌋ - (N : ℤ)) =
                    ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
                rw [h1, Int.toNat_natCast]
        · rw [Finset.mem_filter]
          refine ⟨hk, Finset.mem_Icc.mpr ?_⟩
          rw [hA1_symm k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrsl_pos),
            EuclideanSpace.norm_eq] at h2
          simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
            Real.sqrt_sq_eq_abs, ξ₀] at h2
          have h3 : |z 0 - (k : ℝ) * (L : ℝ)⁻¹| ≤ 2 * r_sl := by
            have hmul := mul_le_mul_of_nonneg_left h2 hrsl_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hrsl_pos.ne', one_mul] at hmul
            linarith
          have h4 : |z 0 * (L : ℝ) - (k : ℝ)| ≤ (N : ℝ) := by
            have hdiff : z 0 * (L : ℝ) - (k : ℝ) = (z 0 - (k : ℝ) * (L : ℝ)⁻¹) * (L : ℝ) := by
              field_simp [hLr_pos.ne']
            rw [hdiff, abs_mul, abs_of_pos hLr_pos]
            calc |z 0 - (k : ℝ) * (L : ℝ)⁻¹| * (L : ℝ)
                ≤ (2 * r_sl) * (L : ℝ) := mul_le_mul_of_nonneg_right h3 hLr_pos.le
              _ = 2 * R_sl := by dsimp [r_sl]; field_simp [hLr_pos.ne']
              _ ≤ (N : ℝ) := Nat.le_ceil _
          rcases abs_le.mp h4 with ⟨hlo, hhi⟩
          have hfl_le : (⌊z 0 * (L : ℝ)⌋ : ℝ) ≤ z 0 * (L : ℝ) := Int.floor_le _
          have hfl_lt : z 0 * (L : ℝ) < (⌊z 0 * (L : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          constructor
          · have hlt : (((⌊z 0 * (L : ℝ)⌋ - (N : ℤ) - 1 : ℤ) : ℝ)) < (k : ℝ) := by
              push_cast; linarith
            have hlt_int : ⌊z 0 * (L : ℝ)⌋ - (N : ℤ) - 1 < k := by exact_mod_cast hlt
            omega
          · have hlt : (k : ℝ) < (((⌊z 0 * (L : ℝ)⌋ + (N : ℤ) + 1 : ℤ) : ℝ)) := by
              push_cast; linarith
            have hlt_int : k < ⌊z 0 * (L : ℝ)⌋ + (N : ℤ) + 1 := by exact_mod_cast hlt
            omega)
    have hconst : C₁ * (B_ov : ℝ) ^ (1 / p) * (slabs.card : ℝ) ^ (1 - 2 / p) ≤
        C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p)) := by
      have hexp : 1 - 2 / p = 2 * (1 / 2 - 1 / p) := by ring
      have h1m2p_nn : 0 ≤ 1 - 2 / p := by
        have : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp
        linarith
      have h1m2p_le1 : 1 - 2 / p ≤ 1 := by
        have : 0 ≤ 2 / p := by positivity
        linarith
      have hB_le : (B_ov : ℝ) ^ (1 / p) ≤ (B_ov : ℝ) := by
        calc (B_ov : ℝ) ^ (1 / p) ≤ (B_ov : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hBov_ge1)
                (by rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith))
          _ = (B_ov : ℝ) := Real.rpow_one _
      have hM_le : (2 * (M_u : ℝ) + 1) ^ (1 - 2 / p) ≤ 2 * (M_u : ℝ) + 1 := by
        calc (2 * (M_u : ℝ) + 1) ^ (1 - 2 / p) ≤ (2 * (M_u : ℝ) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (by linarith [Nat.cast_nonneg (α := ℝ) M_u] : (1 : ℝ) ≤ 2 * (M_u : ℝ) + 1)
                h1m2p_le1
          _ = 2 * (M_u : ℝ) + 1 := Real.rpow_one _
      have hcard_r : (slabs.card : ℝ) ≤ (2 * (M_u : ℝ) + 1) * (L : ℝ) := by
        exact_mod_cast hslabs_card
      calc C₁ * (B_ov : ℝ) ^ (1 / p) * (slabs.card : ℝ) ^ (1 - 2 / p)
          ≤ C₁ * (B_ov : ℝ) * ((2 * (M_u : ℝ) + 1) * (L : ℝ)) ^ (1 - 2 / p) := by
            have h1 : C₁ * (B_ov : ℝ) ^ (1 / p) ≤ C₁ * (B_ov : ℝ) :=
              mul_le_mul_of_nonneg_left hB_le hC₁_pos.le
            have h2 : (slabs.card : ℝ) ^ (1 - 2 / p) ≤
                ((2 * (M_u : ℝ) + 1) * (L : ℝ)) ^ (1 - 2 / p) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_r h1m2p_nn
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C₁ * (B_ov : ℝ) * ((2 * (M_u : ℝ) + 1) ^ (1 - 2 / p) * (L : ℝ) ^ (1 - 2 / p)) := by
            rw [Real.mul_rpow (by positivity) hLr_pos.le]
        _ ≤ C₁ * (B_ov : ℝ) * ((2 * (M_u : ℝ) + 1) * (L : ℝ) ^ (1 - 2 / p)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_le (by positivity)) (by positivity)
        _ = C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p)) := by
            rw [hexp]; dsimp [C_flat]; ring
    exact hflat.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _)
  calc (∫⁻ x, ‖∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
      = (∫⁻ x, ‖∑ k ∈ slabs, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        congr 1; exact lintegral_congr fun x ↦ by rw [hsum_eq x]
    _ ≤ ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
          (∑ k ∈ slabs, ∫⁻ x, ‖(H k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) :=
        hdec_slice
    _ = ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
          (∑ k ∈ slabs, ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
            (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ lintegral_congr fun x ↦ by simp [H]

/-- Overlap cardinality bound for projected grid centers in `hyperplane_subspace_decoupling`. -/
private lemma hyperplane_subspace_overlap_le {m d r L R_rot : ℕ} (hL : 1 ≤ L) (hR : 0 < R_rot)
    {C_U : ℝ} (hCU : 0 ≤ C_U)
    (eProj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (e_U : Fin r → EuclideanSpace ℝ (Fin m)) (u₀ : EuclideanSpace ℝ (Fin m))
    (hpyth : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖x‖ ^ 2 = ‖eProj x‖ ^ 2 + ∑ j : Fin r, ⟪x, e_U j⟫ ^ 2)
    (𝒯₀ : Finset (Fin m → Fin (2 * L)))
    (hstrip : ∀ τ ∈ 𝒯₀, ∀ j : Fin r, |⟪gridCenter m L τ, e_U j⟫ - ⟪u₀, e_U j⟫| ≤ C_U * (L : ℝ)⁻¹)
    (hy_cube : ∀ τ ∈ 𝒯₀, (R_rot : ℝ)⁻¹ • eProj (gridCenter m L τ) ∈ unitFreqCube d)
    (a : Fin d → Fin (2 * (R_rot * L))) :
    (𝒯₀.filter fun τ ↦ gridIdx d (R_rot * L) (mul_pos hR (by omega : 0 < L))
      ((R_rot : ℝ)⁻¹ • eProj (gridCenter m L τ)) = a).card ≤
      (2 * ⌈Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U⌉₊ + 1) ^ m := by
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hRr_pos : (0 : ℝ) < (R_rot : ℝ) := Nat.cast_pos.mpr hR
  let M' : ℕ := R_rot * L
  have hM'_pos : 0 < M' := mul_pos hR hL_pos
  have hM'r : (M' : ℝ) = (R_rot : ℝ) * (L : ℝ) := Nat.cast_mul R_rot L
  let y : (Fin m → Fin (2 * L)) → EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ (R_rot : ℝ)⁻¹ • eProj (gridCenter m L τ)
  refine grid_card_le_of_dist hL _ fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
  rcases Finset.mem_filter.mp hτ₁ with ⟨hτ₁_mem, ha₁⟩
  rcases Finset.mem_filter.mp hτ₂ with ⟨hτ₂_mem, ha₂⟩
  have hW_dist : ‖eProj (gridCenter m L τ₁ - gridCenter m L τ₂)‖ ≤
      Real.sqrt (d : ℝ) * (L : ℝ)⁻¹ := by
    have hy_diff : ‖y τ₁ - y τ₂‖ ≤ Real.sqrt (d : ℝ) * (M' : ℝ)⁻¹ := by
      have hsq : ‖y τ₁ - y τ₂‖ ^ 2 ≤ (d : ℝ) * ((M' : ℝ)⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(y τ₁ - y τ₂) i‖ ^ 2
            ≤ ∑ _i : Fin d, ((M' : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have h1 : |y τ₁ i - gridCenter d M' a i| ≤ (M' : ℝ)⁻¹ / 2 := by
                have h := mem_gridCube_gridIdx (mul_pos hR hL_pos) (hy_cube τ₁ hτ₁_mem) i
                rwa [ha₁] at h
              have h2 : |y τ₂ i - gridCenter d M' a i| ≤ (M' : ℝ)⁻¹ / 2 := by
                have h := mem_gridCube_gridIdx (mul_pos hR hL_pos) (hy_cube τ₂ hτ₂_mem) i
                rwa [ha₂] at h
              have htri : |y τ₁ i - y τ₂ i| ≤ (M' : ℝ)⁻¹ := by
                have heq : y τ₁ i - y τ₂ i =
                    (y τ₁ i - gridCenter d M' a i) + (-(y τ₂ i - gridCenter d M' a i)) := by ring
                rw [heq]
                have h3 := abs_add_le (y τ₁ i - gridCenter d M' a i)
                  (-(y τ₂ i - gridCenter d M' a i))
                rw [abs_neg] at h3; linarith
              rw [Real.norm_eq_abs, PiLp.sub_apply]
              exact pow_le_pow_left₀ (abs_nonneg _) htri 2
          _ = (d : ℝ) * ((M' : ℝ)⁻¹) ^ 2 := by simp
      calc ‖y τ₁ - y τ₂‖ = Real.sqrt (‖y τ₁ - y τ₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((d : ℝ) * ((M' : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (d : ℝ) * (M' : ℝ)⁻¹ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    have heq : eProj (gridCenter m L τ₁ - gridCenter m L τ₂) = (R_rot : ℝ) • (y τ₁ - y τ₂) := by
      dsimp [y]; rw [map_sub, ← smul_sub, smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hRr_pos]
    calc (R_rot : ℝ) * ‖y τ₁ - y τ₂‖ ≤ (R_rot : ℝ) * (Real.sqrt (d : ℝ) * (M' : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hy_diff hRr_pos.le
      _ = Real.sqrt (d : ℝ) * (L : ℝ)⁻¹ := by rw [hM'r]; field_simp [hRr_pos.ne', hLr_pos.ne']
  have hU_dist : ∑ j : Fin r, ⟪gridCenter m L τ₁ - gridCenter m L τ₂, e_U j⟫ ^ 2 ≤
      (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) ^ 2 := by
    calc ∑ j : Fin r, ⟪gridCenter m L τ₁ - gridCenter m L τ₂, e_U j⟫ ^ 2
        ≤ ∑ _j : Fin r, (2 * C_U * (L : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have h1 := hstrip τ₁ hτ₁_mem j
          have h2 := hstrip τ₂ hτ₂_mem j
          have htri : |⟪gridCenter m L τ₁ - gridCenter m L τ₂, e_U j⟫| ≤
              2 * C_U * (L : ℝ)⁻¹ := by
            rw [inner_sub_left]
            have heq : ⟪gridCenter m L τ₁, e_U j⟫ - ⟪gridCenter m L τ₂, e_U j⟫ =
                (⟪gridCenter m L τ₁, e_U j⟫ - ⟪u₀, e_U j⟫) +
                  (-(⟪gridCenter m L τ₂, e_U j⟫ - ⟪u₀, e_U j⟫)) := by ring
            rw [heq]
            have h3 := abs_add_le (⟪gridCenter m L τ₁, e_U j⟫ - ⟪u₀, e_U j⟫)
              (-(⟪gridCenter m L τ₂, e_U j⟫ - ⟪u₀, e_U j⟫))
            rw [abs_neg] at h3; linarith
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ = (r : ℝ) * (2 * C_U * (L : ℝ)⁻¹) ^ 2 := by simp
      _ = (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
  have htot_sq : ‖gridCenter m L τ₁ - gridCenter m L τ₂‖ ^ 2 ≤
      ((Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹) ^ 2 := by
    rw [hpyth]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hW_dist 2
    have hnn : 0 ≤ 2 * (Real.sqrt (d : ℝ) * (L : ℝ)⁻¹) *
        (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) := by positivity
    have hsq_exp : ((Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹) ^ 2 =
        (Real.sqrt (d : ℝ) * (L : ℝ)⁻¹) ^ 2 + (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) ^ 2 +
          2 * (Real.sqrt (d : ℝ) * (L : ℝ)⁻¹) * (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) := by
      ring
    calc ‖eProj (gridCenter m L τ₁ - gridCenter m L τ₂)‖ ^ 2 +
          ∑ j : Fin r, ⟪gridCenter m L τ₁ - gridCenter m L τ₂, e_U j⟫ ^ 2
        ≤ (Real.sqrt (d : ℝ) * (L : ℝ)⁻¹) ^ 2 + (2 * Real.sqrt (r : ℝ) * C_U * (L : ℝ)⁻¹) ^ 2 :=
          add_le_add h1 hU_dist
      _ ≤ ((Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹) ^ 2 := by linarith
  have hbound_nn : 0 ≤ (Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹ := by
    positivity
  calc ‖gridCenter m L τ₁ - gridCenter m L τ₂‖
      = Real.sqrt (‖gridCenter m L τ₁ - gridCenter m L τ₂‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt htot_sq
    _ = (Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U) * (L : ℝ)⁻¹ :=
          Real.sqrt_sq hbound_nn

/-- **Subspace hyperplane decoupling**: if every cap center `gridCenter m L τ` (`τ ∈ 𝒯₀`) lies
within `C_U * L⁻¹` in the orthogonal directions `e_U : Fin r → Wᗮ` of a translate `u₀ + W` of a
`J`-invariant `d`-dim subspace `W ⊆ ℝ^m` (`d + r = m`, `1 ≤ d`), then `ModelQuadDecouplingDim d`
yields decoupling with factor `C_sub * L ^ ε * L ^ (d * (1 / 2 - 1 / p))`. -/
theorem hyperplane_subspace_decoupling {m d r : ℕ} (hd : 1 ≤ d) (hdr : d + r = m)
    (hdim : ModelQuadDecouplingDim d) {ε p B_h B_v C_U : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hp_le : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) (hBh : 1 ≤ B_h) (hCU : 0 ≤ C_U) :
    ∃ C_sub : ℝ, 0 < C_sub ∧ ∀ {s L : ℕ}, 1 ≤ L →
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      (∀ x ∈ W, modelQuadInvolution m s x ∈ W) →
      Module.finrank ℝ W = d →
      ∀ (e_U : Fin r → EuclideanSpace ℝ (Fin m)),
        Orthonormal ℝ e_U → (∀ j : Fin r, e_U j ∈ Wᗮ) →
        ∀ (u₀ : EuclideanSpace ℝ (Fin m)), u₀ ∈ Wᗮ →
          ∀ (𝒯₀ : Finset (Fin m → Fin (2 * L)))
            (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
            (∀ τ ∈ 𝒯₀, ∀ j : Fin r,
              |⟪gridCenter m L τ, e_U j⟫ - ⟪u₀, e_U j⟫| ≤ C_U * (L : ℝ)⁻¹) →
            (∀ τ ∈ 𝒯₀, tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelQuadPhase m s) (B_v * ((L : ℝ)⁻¹) ^ 2)
                (hypersurfaceCube (gridCenter m L τ) (B_h * (L : ℝ)⁻¹))) →
            (∫⁻ x, ‖∑ τ ∈ 𝒯₀, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
              ENNReal.ofReal (C_sub * (L : ℝ) ^ ε * (L : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p))) *
                (∑ τ ∈ 𝒯₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                  (1 / p) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_pos : 0 < p := by linarith
  have hp_le_d : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) := by
    refine hp_le.trans ?_
    rw [div_le_div_iff₀ hm_pos hd_pos]
    have hdm : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : d ≤ m)
    nlinarith
  set R_rot : ℕ := ⌈Real.sqrt (m : ℝ) * (1 + B_h / 2)⌉₊ + 1
  have hR_pos : 0 < R_rot := by omega
  have hRr_pos : (0 : ℝ) < (R_rot : ℝ) := Nat.cast_pos.mpr hR_pos
  have hR_ge : Real.sqrt (m : ℝ) * (1 + B_h / 2) ≤ (R_rot : ℝ) := by
    have hceil := Nat.le_ceil (Real.sqrt (m : ℝ) * (1 + B_h / 2))
    dsimp [R_rot]; push_cast; linarith
  set B_h' : ℝ := max 1 (Real.sqrt (m : ℝ) * B_h)
  set B_v' : ℝ := max 1 (B_v + (1 / 2 : ℝ) * (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2)
  set B_ov : ℕ := (2 * ⌈Real.sqrt (d : ℝ) + 2 * Real.sqrt (r : ℝ) * C_U⌉₊ + 1) ^ m
  have hBov_ge1 : 1 ≤ B_ov := Nat.one_le_pow m _ (by omega)
  obtain ⟨C_d, hCd_pos, hdec_d⟩ := modelQuad_decoupling_of_bounded_overlap
    hdim (B_h := B_h') (B_v := B_v') hε hp hp_le_d (le_max_left _ _)
  set C_sub : ℝ :=
    C_d * (B_ov : ℝ) * (R_rot : ℝ) ^ ε * (R_rot : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p))
  have hCsub_pos : 0 < C_sub := by positivity
  refine ⟨C_sub, hCsub_pos,
    fun {s L} hL W hW_inv hd_W e_U he_U he_U_orth u₀ hu₀ 𝒯₀ g hstrip hsupp ↦ ?_⟩
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨s', e, _, hrange, he_J, he_phase⟩ := involution_orthonormal_diag W hW_inv hd_W
  let u_W : Fin d → EuclideanSpace ℝ (Fin m) := fun i ↦ e (EuclideanSpace.single i 1)
  have huW_mem : ∀ i, u_W i ∈ W := fun i ↦ by
    rw [← hrange]; exact ⟨EuclideanSpace.single i 1, rfl⟩
  have huW_orth : Orthonormal ℝ u_W := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [u_W]
    rw [e.inner_map_map, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hW_orth_U : ∀ i j, ⟪u_W i, e_U j⟫ = 0 := fun i j ↦
    (Submodule.mem_orthogonal W (e_U j)).mp (he_U_orth j) (u_W i) (huW_mem i)
  have he_sum : ∀ z : EuclideanSpace ℝ (Fin d), e z = ∑ i : Fin d, z i • u_W i := fun z ↦ by
    have hz : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  let eProj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ ⟪x, u_W i⟫
      map_add' := fun x y ↦ by ext i; simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; simp [inner_smul_left] }
  have heProj_e : ∀ z : EuclideanSpace ℝ (Fin d), eProj (e z) = z := fun z ↦ by
    ext i
    change ⟪e z, e (EuclideanSpace.single i 1)⟫ = z i
    rw [e.inner_map_map, EuclideanSpace.inner_single_right]; simp
  have heProj_orth : ∀ y ∈ Wᗮ, eProj y = 0 := fun y hy ↦ by
    ext i
    change ⟪y, u_W i⟫ = 0
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W y).mp hy (u_W i) (huW_mem i)
  have hspan_U : Submodule.span ℝ (Set.range e_U) = Wᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact he_U_orth j
    · have hadd := Submodule.finrank_add_finrank_orthogonal W
      rw [hd_W, finrank_euclideanSpace_fin] at hadd
      rw [finrank_span_eq_card he_U.linearIndependent, Fintype.card_fin]
      omega
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin m),
      x = e (eProj x) + ∑ j : Fin r, ⟪x, e_U j⟫ • e_U j := fun x ↦ by
    set y := x - (e (eProj x) + ∑ j : Fin r, ⟪x, e_U j⟫ • e_U j)
    have hy_W : y ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [← hrange] at hw
      rcases hw with ⟨z, rfl⟩
      rw [real_inner_comm, inner_sub_left, inner_add_left, he_sum (eProj x), sum_inner, sum_inner]
      have h1 : ⟪x, e z⟫ = ∑ i : Fin d, ⟪x, u_W i⟫ * z i := by
        rw [he_sum z, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right]; ring
      have h2 : ∑ i : Fin d, ⟪eProj x i • u_W i, e z⟫ = ∑ i : Fin d, ⟪x, u_W i⟫ * z i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, conj_trivial, show eProj x i = ⟪x, u_W i⟫ from rfl,
          show ⟪u_W i, e z⟫ = z i by
            dsimp [u_W]; rw [e.inner_map_map, EuclideanSpace.inner_single_left]; simp]
      have h3 : ∑ j : Fin r, ⟪⟪x, e_U j⟫ • e_U j, e z⟫ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [inner_smul_left, conj_trivial,
          show ⟪e_U j, e z⟫ = ⟪e z, e_U j⟫ from real_inner_comm _ _,
          (Submodule.mem_orthogonal W (e_U j)).mp (he_U_orth j) (e z) (hrange ▸ ⟨z, rfl⟩),
          mul_zero]
      change ⟪x, e z⟫ -
        (∑ i : Fin d, ⟪eProj x i • u_W i, e z⟫ + ∑ j : Fin r, ⟪⟪x, e_U j⟫ • e_U j, e z⟫) = 0
      rw [h1, h2, h3, add_zero, sub_self]
    have hy_U : y ∈ (Wᗮ)ᗮ := by
      rw [← hspan_U, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha ↦ by
        rw [inner_smul_left, conj_trivial, ha, mul_zero]) hu
      rintro _ ⟨j, rfl⟩
      rw [real_inner_comm, inner_sub_left, inner_add_left, sum_inner]
      have h1 : ⟪e (eProj x), e_U j⟫ = 0 :=
        (Submodule.mem_orthogonal W (e_U j)).mp (he_U_orth j) (e (eProj x))
          (hrange ▸ ⟨eProj x, rfl⟩)
      have h2 : ∑ k : Fin r, ⟪⟪x, e_U k⟫ • e_U k, e_U j⟫ = ⟪x, e_U j⟫ := by
        rw [Finset.sum_eq_single j]
        · have h1j := (orthonormal_iff_ite.mp he_U) j j
          simp only [↓reduceIte] at h1j
          rw [inner_smul_left, conj_trivial, h1j, mul_one]
        · intro k _ hkj
          have h0 := (orthonormal_iff_ite.mp he_U) k j
          simp only [hkj, ↓reduceIte] at h0
          rw [inner_smul_left, conj_trivial, h0, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, zero_add, h2, sub_self]
    have hy0 : y = 0 := by
      have hsq : ⟪y, y⟫ = 0 := (Submodule.mem_orthogonal Wᗮ y).mp hy_U y hy_W
      exact inner_self_eq_zero.mp hsq
    exact sub_eq_zero.mp hy0
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖x‖ ^ 2 = ‖eProj x‖ ^ 2 + ∑ j : Fin r, ⟪x, e_U j⟫ ^ 2 := fun x ↦ by
    have hv_U_sq : ‖∑ j : Fin r, ⟪x, e_U j⟫ • e_U j‖ ^ 2 = ∑ j : Fin r, ⟪x, e_U j⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · have h1 := (orthonormal_iff_ite.mp he_U) j j
        simp only [↓reduceIte] at h1
        rw [inner_smul_left, inner_smul_right, conj_trivial, h1, mul_one, sq]
      · intro k _ hkj
        have h0 := (orthonormal_iff_ite.mp he_U) j k
        simp only [hkj.symm, ↓reduceIte] at h0
        rw [inner_smul_left, inner_smul_right, conj_trivial, h0, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have horth_WU : ⟪e (eProj x), ∑ j : Fin r, ⟪x, e_U j⟫ • e_U j⟫ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, (Submodule.mem_orthogonal W (e_U j)).mp (he_U_orth j)
        (e (eProj x)) (hrange ▸ ⟨eProj x, rfl⟩), mul_zero]
    conv_lhs => rw [hdecomp x]
    rw [norm_add_sq_real, horth_WU, e.norm_map, hv_U_sq]
    ring
  have hproj_norm_le : ∀ x : EuclideanSpace ℝ (Fin m), ‖eProj x‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖eProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hpyth x]
      have hnn : 0 ≤ ∑ j : Fin r, ⟪x, e_U j⟫ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    nlinarith [norm_nonneg (eProj x), norm_nonneg x]
  -- Build the affine equivalence `A_sub : ℝ^((d + 1) + r) ≃L[ℝ] ℝ^(m + 1)` and shift `b`.
  let J := modelQuadInvolution m s
  let A_le : EuclideanSpace ℝ (Fin ((d + 1) + r)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun ζ ↦
        let q := (euclidSplitCLE (d + 1) r ζ).1
        let t := (euclidSplitCLE (d + 1) r ζ).2
        let v_U := ∑ j : Fin r, t j • e_U j
        liftHoriz (e ((R_rot : ℝ) • hypersurfaceHorizProj q) + v_U)
          ((R_rot : ℝ) ^ 2 * q (Fin.last d) + ⟪J u₀, v_U⟫)
      invFun := fun ξ ↦
        let x := hypersurfaceHorizProj ξ
        let t : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j : Fin r ↦ ⟪x, e_U j⟫
        let v_U := ∑ j : Fin r, t j • e_U j
        (euclidSplitCLE (d + 1) r).symm
          (liftHoriz ((R_rot : ℝ)⁻¹ • eProj x)
            (((R_rot : ℝ) ^ 2)⁻¹ * (ξ (Fin.last m) - ⟪J u₀, v_U⟫)), t)
      map_add' := fun a b ↦ by
        simp only [map_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul,
          Finset.sum_add_distrib, smul_add, inner_add_right, liftHoriz_add]
        congr 1
        · abel
        · ring
      map_smul' := fun c a ↦ by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          smul_comm (R_rot : ℝ) c, ← smul_smul, ← Finset.smul_sum, inner_smul_right,
          RingHom.id_apply]
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp; ring
        · simp [PiLp.add_apply, PiLp.smul_apply]; ring
      left_inv := fun ζ ↦ by
        dsimp only
        set q := (euclidSplitCLE (d + 1) r ζ).1
        set t := (euclidSplitCLE (d + 1) r ζ).2
        set v_U := ∑ j : Fin r, t j • e_U j
        have hv_mem : v_U ∈ Wᗮ := Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (he_U_orth j)
        have hproj : eProj (e ((R_rot : ℝ) • hypersurfaceHorizProj q) + v_U) =
            (R_rot : ℝ) • hypersurfaceHorizProj q := by
          rw [map_add, heProj_e, heProj_orth v_U hv_mem, add_zero]
        have ht_eq : (WithLp.toLp 2 fun j : Fin r ↦
            ⟪e ((R_rot : ℝ) • hypersurfaceHorizProj q) + v_U, e_U j⟫) = t := by
          ext j
          dsimp only
          rw [inner_add_left, (Submodule.mem_orthogonal W (e_U j)).mp (he_U_orth j)
            (e _) (hrange ▸ ⟨_, rfl⟩), zero_add, sum_inner, Finset.sum_eq_single j]
          · have h1 := (orthonormal_iff_ite.mp he_U) j j
            simp only [↓reduceIte] at h1
            rw [inner_smul_left, conj_trivial, h1, mul_one]
          · intro k _ hkj
            have h0 := (orthonormal_iff_ite.mp he_U) k j
            simp only [hkj, ↓reduceIte] at h0
            rw [inner_smul_left, conj_trivial, h0, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hv_eq : ∑ j : Fin r,
            ⟪e ((R_rot : ℝ) • hypersurfaceHorizProj q) + v_U, e_U j⟫ • e_U j = v_U := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          exact congrArg (fun u : EuclideanSpace ℝ (Fin r) ↦ u j) ht_eq
        simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last, hproj, ht_eq, hv_eq, smul_smul,
          inv_mul_cancel₀ hRr_pos.ne', one_smul, add_sub_cancel_right, ← mul_assoc,
          inv_mul_cancel₀ (sq_pos_of_pos hRr_pos).ne', one_mul, liftHoriz_proj]
        exact (euclidSplitCLE (d + 1) r).symm_apply_apply ζ
      right_inv := fun ξ ↦ by
        dsimp only
        simp only [ContinuousLinearEquiv.apply_symm_apply, hypersurfaceHorizProj_liftHoriz,
          liftHoriz_last, smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul, ← mul_assoc,
          mul_inv_cancel₀ (sq_pos_of_pos hRr_pos).ne', one_mul, sub_add_cancel]
        have hx := (hdecomp (hypersurfaceHorizProj ξ)).symm
        simp [hx, liftHoriz_proj] }
  let A_sub : EuclideanSpace ℝ (Fin ((d + 1) + r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    A_le.toContinuousLinearEquiv
  let b : EuclideanSpace ℝ (Fin (m + 1)) := liftHoriz u₀ (modelQuadPhase m s u₀)
  let M' : ℕ := R_rot * L
  have hM'_pos : 0 < M' := mul_pos hR_pos hL_pos
  have hM'r : (M' : ℝ) = (R_rot : ℝ) * (L : ℝ) := by dsimp [M']; push_cast; ring
  let y : (Fin m → Fin (2 * L)) → EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ (R_rot : ℝ)⁻¹ • eProj (gridCenter m L τ)
  let S_d : (Fin m → Fin (2 * L)) → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun τ ↦
    hypersurfaceVerticalNbhd (modelQuadPhase d s') (B_v' * ((M' : ℝ)⁻¹) ^ 2)
      (unitFreqCube d ∩ hypersurfaceCube (y τ) (B_h' * (M' : ℝ)⁻¹))
  have hS_closed : ∀ τ ∈ 𝒯₀, IsClosed (S_d τ) := fun τ _ ↦ by
    refine isClosed_hypersurfaceVerticalNbhd ?_
      ((isClosed_unitFreqCube d).inter (isClosed_hypersurfaceCube (y τ) (B_h' * (M' : ℝ)⁻¹)))
    refine Continuous.mul continuous_const (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    exact continuous_const.mul ((PiLp.continuous_apply 2 _ i).pow 2)
  have hhc_norm : ∀ τ : Fin m → Fin (2 * L), ‖gridCenter m L τ‖ ≤ Real.sqrt (m : ℝ) := fun τ ↦ by
    have hsq : ‖gridCenter m L τ‖ ^ 2 ≤ (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖gridCenter m L τ i‖ ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := mem_unitFreqCube_iff_abs_le.mp (gridCenter_mem_unitFreqCube hL_pos τ) i
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [abs_le.mp h1]
        _ = (m : ℝ) := by simp
    calc ‖gridCenter m L τ‖ = Real.sqrt (‖gridCenter m L τ‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
  have hslice_supp : ∀ τ ∈ 𝒯₀, ∀ ξ ∈ tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
      ∃ z ∈ S_d τ, ∃ w : EuclideanSpace ℝ (Fin r),
        A_sub ((euclidSplitCLE (d + 1) r).symm (z, w)) + b = ξ := by
    intro τ hτ ξ hξ
    have hξ_in := hsupp τ hτ hξ
    set x := hypersurfaceHorizProj ξ
    set c := gridCenter m L τ
    set z' : EuclideanSpace ℝ (Fin d) := (R_rot : ℝ)⁻¹ • eProj x
    set w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j : Fin r ↦ ⟪x - u₀, e_U j⟫
    set v_U : EuclideanSpace ℝ (Fin m) := ∑ j : Fin r, w j • e_U j
    set η' : ℝ := ((R_rot : ℝ) ^ 2)⁻¹ * (ξ (Fin.last m) - modelQuadPhase m s u₀ - ⟪J u₀, v_U⟫)
    refine ⟨liftHoriz z' η', ?_, w, ?_⟩
    · have hxc_norm : ‖x - c‖ ≤ Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
        have hsq : ‖x - c‖ ^ 2 ≤ (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin m, ‖(x - c) i‖ ^ 2
              ≤ ∑ _i : Fin m, (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs, PiLp.sub_apply]
                exact pow_le_pow_left₀ (abs_nonneg _) (hξ_in.1 i) 2
            _ = (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2 := by simp
        calc ‖x - c‖ = Real.sqrt (‖x - c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      have hx_norm : ‖x‖ ≤ Real.sqrt (m : ℝ) * (1 + B_h / 2) := by
        have hinv_le : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLr_ge1
        calc ‖x‖ = ‖c + (x - c)‖ := by rw [add_sub_cancel]
          _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
          _ ≤ Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) :=
              add_le_add (hhc_norm τ) hxc_norm
          _ ≤ Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ) * (B_h * 1 / 2) := by
              gcongr
          _ = Real.sqrt (m : ℝ) * (1 + B_h / 2) := by ring
      have hz'_cube : z' ∈ unitFreqCube d := by
        rw [mem_unitFreqCube_iff_abs_le]
        intro i
        have hnorm : ‖z'‖ ≤ 1 := by
          dsimp [z']
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRr_pos)]
          calc (R_rot : ℝ)⁻¹ * ‖eProj x‖ ≤ (R_rot : ℝ)⁻¹ * ‖x‖ :=
                mul_le_mul_of_nonneg_left (hproj_norm_le x) (by positivity)
            _ ≤ (R_rot : ℝ)⁻¹ * (R_rot : ℝ) :=
                mul_le_mul_of_nonneg_left (hx_norm.trans hR_ge) (by positivity)
            _ = 1 := inv_mul_cancel₀ hRr_pos.ne'
        exact (PiLp.norm_apply_le z' i).trans hnorm
      have hz'_near : z' ∈ hypersurfaceCube (y τ) (B_h' * (M' : ℝ)⁻¹) := by
        intro i
        have hdiff : z' - y τ = (R_rot : ℝ)⁻¹ • eProj (x - c) := by
          dsimp [z', y]; rw [map_sub, smul_sub]
        have hnorm : ‖z' - y τ‖ ≤ B_h' * (M' : ℝ)⁻¹ / 2 := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRr_pos)]
          calc (R_rot : ℝ)⁻¹ * ‖eProj (x - c)‖ ≤ (R_rot : ℝ)⁻¹ * ‖x - c‖ :=
                mul_le_mul_of_nonneg_left (hproj_norm_le _) (by positivity)
            _ ≤ (R_rot : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2)) :=
                mul_le_mul_of_nonneg_left hxc_norm (by positivity)
            _ = (Real.sqrt (m : ℝ) * B_h) * ((R_rot : ℝ) * (L : ℝ))⁻¹ / 2 := by
                rw [mul_inv]; ring
            _ ≤ B_h' * (M' : ℝ)⁻¹ / 2 := by
                rw [hM'r]; gcongr; exact le_max_right _ _
        exact (PiLp.norm_apply_le (z' - y τ) i).trans hnorm
      have hvert : |η' - modelQuadPhase d s' z'| ≤ B_v' * ((M' : ℝ)⁻¹) ^ 2 := by
        have hx_split : x = e ((R_rot : ℝ) • z') + (u₀ + v_U) := by
          have h1 := hdecomp (x - u₀)
          have h2 : eProj (x - u₀) = eProj x := by
            rw [map_sub, heProj_orth u₀ hu₀, sub_zero]
          have h3 : e ((R_rot : ℝ) • z') = e (eProj x) := by
            dsimp [z']; rw [smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul]
          rw [h3, ← h2]
          calc x = (x - u₀) + u₀ := by abel
            _ = (e (eProj (x - u₀)) + v_U) + u₀ := by rw [← h1]
            _ = e (eProj (x - u₀)) + (u₀ + v_U) := by abel
        have hv_mem : v_U ∈ Wᗮ := Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (he_U_orth j)
        have hcross : ⟪J (e ((R_rot : ℝ) • z')), u₀ + v_U⟫ = 0 := by
          have hJw : J (e ((R_rot : ℝ) • z')) ∈ W :=
            hW_inv _ (hrange ▸ ⟨_, rfl⟩)
          exact (Submodule.mem_orthogonal W (u₀ + v_U)).mp (Submodule.add_mem _ hu₀ hv_mem) _ hJw
        have hphase_x : modelQuadPhase m s x =
            (R_rot : ℝ) ^ 2 * modelQuadPhase d s' z' + modelQuadPhase m s u₀ +
              ⟪J u₀, v_U⟫ + modelQuadPhase m s v_U := by
          conv_lhs => rw [hx_split]
          rw [modelQuadPhase_add, hcross, add_zero, he_phase, modelQuadPhase_smul,
            modelQuadPhase_add]
          ring
        have hdiff_v : η' - modelQuadPhase d s' z' =
            ((R_rot : ℝ) ^ 2)⁻¹ *
              ((ξ (Fin.last m) - modelQuadPhase m s x) + modelQuadPhase m s v_U) := by
          dsimp [η']
          rw [hphase_x]
          field_simp [hRr_pos.ne']
          ring
        have hvU_sq : ‖v_U‖ ^ 2 ≤ (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2 *
            ((L : ℝ)⁻¹) ^ 2 := by
          have hv_norm : ‖v_U‖ ^ 2 = ∑ j : Fin r, (w j) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sum, Finset.sum_eq_single j]
            · have h1 := (orthonormal_iff_ite.mp he_U) j j
              simp only [↓reduceIte] at h1
              rw [inner_smul_left, inner_smul_right, conj_trivial, h1, mul_one, sq]
            · intro k _ hkj
              have h0 := (orthonormal_iff_ite.mp he_U) j k
              simp only [hkj.symm, ↓reduceIte] at h0
              rw [inner_smul_left, inner_smul_right, conj_trivial, h0, mul_zero, mul_zero]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hv_norm]
          calc ∑ j : Fin r, (w j) ^ 2
              ≤ ∑ _j : Fin r, ((Real.sqrt (m : ℝ) * B_h / 2 + C_U) * (L : ℝ)⁻¹) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  have hwj : |w j| ≤ (Real.sqrt (m : ℝ) * B_h / 2 + C_U) * (L : ℝ)⁻¹ := by
                    change |⟪x - u₀, e_U j⟫| ≤ _
                    have heq : ⟪x - u₀, e_U j⟫ = ⟪x - c, e_U j⟫ + (⟪c, e_U j⟫ - ⟪u₀, e_U j⟫) := by
                      rw [inner_sub_left, inner_sub_left]; ring
                    rw [heq]
                    have h1 : |⟪x - c, e_U j⟫| ≤ Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := by
                      calc |⟪x - c, e_U j⟫| ≤ ‖x - c‖ * ‖e_U j‖ := abs_real_inner_le_norm _ _
                        _ = ‖x - c‖ := by rw [he_U.1 j, mul_one]
                        _ ≤ Real.sqrt (m : ℝ) * (B_h * (L : ℝ)⁻¹ / 2) := hxc_norm
                    have h2 := hstrip τ hτ j
                    have htri := abs_add_le ⟪x - c, e_U j⟫ (⟪c, e_U j⟫ - ⟪u₀, e_U j⟫)
                    linarith
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) hwj 2
            _ = (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2 * ((L : ℝ)⁻¹) ^ 2 := by
                simp; ring
        rw [hdiff_v, abs_mul, abs_of_pos (by positivity : 0 < ((R_rot : ℝ) ^ 2)⁻¹)]
        calc ((R_rot : ℝ) ^ 2)⁻¹ *
              |(ξ (Fin.last m) - modelQuadPhase m s x) + modelQuadPhase m s v_U|
            ≤ ((R_rot : ℝ) ^ 2)⁻¹ *
              (|ξ (Fin.last m) - modelQuadPhase m s x| + |modelQuadPhase m s v_U|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
          _ ≤ ((R_rot : ℝ) ^ 2)⁻¹ *
              (B_v * ((L : ℝ)⁻¹) ^ 2 + (1 / 2 : ℝ) * ‖v_U‖ ^ 2) := by
              gcongr
              · exact hξ_in.2
              · exact abs_modelQuadPhase_le m s v_U
          _ ≤ ((R_rot : ℝ) ^ 2)⁻¹ *
              ((B_v + (1 / 2 : ℝ) * (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2) *
                ((L : ℝ)⁻¹) ^ 2) := by
              gcongr; nlinarith
          _ ≤ B_v' * ((M' : ℝ)⁻¹) ^ 2 := by
              rw [hM'r, mul_inv, mul_pow]
              have hBv_le : B_v + (1 / 2 : ℝ) * (r : ℝ) *
                  (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2 ≤ B_v' := le_max_right _ _
              have heq : ((R_rot : ℝ) ^ 2)⁻¹ *
                  ((B_v + (1 / 2 : ℝ) * (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2) *
                    ((L : ℝ)⁻¹) ^ 2) =
                  (B_v + (1 / 2 : ℝ) * (r : ℝ) * (Real.sqrt (m : ℝ) * B_h / 2 + C_U) ^ 2) *
                    (((R_rot : ℝ)⁻¹) ^ 2 * ((L : ℝ)⁻¹) ^ 2) := by rw [inv_pow]; ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hBv_le (by positivity)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa using hz'_cube
      · simpa using hz'_near
      · simpa using hvert
    · -- Verify `A_sub ((euclidSplitCLE (d + 1) r).symm (liftHoriz z' η', w)) + b = ξ`.
      have h1 := hdecomp (x - u₀)
      have h2 : eProj (x - u₀) = eProj x := by rw [map_sub, heProj_orth u₀ hu₀, sub_zero]
      have hx_eq : e ((R_rot : ℝ) • z') + v_U + u₀ = x := by
        dsimp [z']
        rw [smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul, ← h2]
        calc e (eProj (x - u₀)) + v_U + u₀ = (x - u₀) + u₀ := by rw [← h1]
          _ = x := sub_add_cancel x u₀
      have hlast : (R_rot : ℝ) ^ 2 * η' + ⟪J u₀, v_U⟫ + modelQuadPhase m s u₀ = ξ (Fin.last m) := by
        dsimp [η']; field_simp [hRr_pos.ne']; ring
      have hA_sub_app : A_sub ((euclidSplitCLE (d + 1) r).symm (liftHoriz z' η', w)) =
          liftHoriz (e ((R_rot : ℝ) • z') + v_U) ((R_rot : ℝ) ^ 2 * η' + ⟪J u₀, v_U⟫) := by
        change A_le.toFun ((euclidSplitCLE (d + 1) r).symm (liftHoriz z' η', w)) = _
        dsimp only [A_le]
        rw [ContinuousLinearEquiv.apply_symm_apply, hypersurfaceHorizProj_liftHoriz, liftHoriz_last]
      rw [hA_sub_app]
      dsimp only [b]
      rw [liftHoriz_add, hx_eq, hlast]
      exact liftHoriz_proj ξ
  -- Apply `decoupling_slice_affine` + `modelQuad_decoupling_of_bounded_overlap`.
  refine decoupling_slice_affine (by omega : (d + 1) + r = m + 1) A_sub b hp_pos 𝒯₀ g S_d
    hS_closed hslice_supp fun g_d hg_d ↦ ?_
  have hy_cube : ∀ τ ∈ 𝒯₀, y τ ∈ unitFreqCube d := fun τ _ ↦ by
    rw [mem_unitFreqCube_iff_abs_le]; intro i
    have hnorm : ‖y τ‖ ≤ 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRr_pos)]
      have h1 : Real.sqrt (m : ℝ) ≤ (R_rot : ℝ) :=
        (by nlinarith [Real.sqrt_nonneg (m : ℝ)] :
          Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) * (1 + B_h / 2)).trans hR_ge
      calc (R_rot : ℝ)⁻¹ * ‖eProj (gridCenter m L τ)‖
          ≤ (R_rot : ℝ)⁻¹ * ‖gridCenter m L τ‖ :=
            mul_le_mul_of_nonneg_left (hproj_norm_le _) (by positivity)
        _ ≤ (R_rot : ℝ)⁻¹ * (R_rot : ℝ) :=
            mul_le_mul_of_nonneg_left ((hhc_norm τ).trans h1) (by positivity)
        _ = 1 := inv_mul_cancel₀ hRr_pos.ne'
    exact (PiLp.norm_apply_le (y τ) i).trans hnorm
  have hov : ∀ a : Fin d → Fin (2 * M'),
      (𝒯₀.filter fun τ ↦ gridIdx d M' hM'_pos (y τ) = a).card ≤ B_ov :=
    hyperplane_subspace_overlap_le hL hR_pos hCU eProj e_U u₀ hpyth 𝒯₀ hstrip hy_cube
  have hres := hdec_d s' M' B_ov hM'_pos hBov_ge1 𝒯₀ y g_d hy_cube hov hg_d
  have hconst_eq : C_d * (B_ov : ℝ) * (M' : ℝ) ^ ε * (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p)) =
      C_sub * (L : ℝ) ^ ε * (L : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p)) := by
    rw [hM'r, Real.mul_rpow hRr_pos.le hLr_pos.le, Real.mul_rpow hRr_pos.le hLr_pos.le]
    dsimp [C_sub]; ring
  rwa [hconst_eq] at hres

/-- **Hyperplane decoupling step** in dimension `m ≥ 1`: assuming `ModelQuadDecouplingDim d` for
every `1 ≤ d < m`, any family of level-`L` cap pieces `g τ` whose cap centers lie in a
`C_v * L⁻¹`-neighborhood of a hyperplane `⟪x, v⟫ = t` (`‖v‖ = 1`) decouples with factor
`C_hyp * L ^ ε * L ^ (m * (1 / 2 - 1 / p))`. -/
theorem hyperplane_decoupling_step {m : ℕ} (hm : 1 ≤ m)
    (hdim : ∀ d : ℕ, 1 ≤ d → d < m → ModelQuadDecouplingDim d)
    {ε p B_h B_v C_v : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hp_le : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) (hBh : 1 ≤ B_h) (hCv : 0 ≤ C_v) :
    ∃ C_hyp : ℝ, 0 < C_hyp ∧ ∀ {s L : ℕ}, 1 ≤ L → ∀ (v : EuclideanSpace ℝ (Fin m)), ‖v‖ = 1 →
      ∀ (t : ℝ) (𝒯 : Finset (Fin m → Fin (2 * L)))
        (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ τ ∈ 𝒯, |⟪gridCenter m L τ, v⟫ - t| ≤ C_v * (L : ℝ)⁻¹) →
        (∀ τ ∈ 𝒯, tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
          hypersurfaceVerticalNbhd (modelQuadPhase m s) (B_v * ((L : ℝ)⁻¹) ^ 2)
            (hypersurfaceCube (gridCenter m L τ) (B_h * (L : ℝ)⁻¹))) →
        (∫⁻ x, ‖∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C_hyp * (L : ℝ) ^ ε * (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
            (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  -- Helper: bound an `ℓ^p(L^p)` sum via `ennreal_lintegral_sum_rpow_le`.
  have htriv : ∀ {L B : ℕ}, 1 ≤ B → ∀ (𝒯₀ : Finset (Fin m → Fin (2 * L)))
      (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      𝒯₀.card ≤ B →
      (∫⁻ x, ‖∑ τ ∈ 𝒯₀, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (B : ℝ) *
          (∑ τ ∈ 𝒯₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    intro L B hB 𝒯₀ g hcard
    have h1 := ennreal_lintegral_sum_rpow_le (p := p) 𝒯₀ (by linarith) g
    have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
    refine h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hBr : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hcr : (𝒯₀.card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcard
    have hexp_nn : 0 ≤ (p - 1) * (1 / p) := mul_nonneg (by linarith) (by positivity)
    have hexp_le : (p - 1) * (1 / p) ≤ 1 := by rw [mul_one_div, div_le_one hp_pos]; linarith
    calc (𝒯₀.card : ℝ) ^ ((p - 1) * (1 / p))
        ≤ (B : ℝ) ^ ((p - 1) * (1 / p)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcr hexp_nn
      _ ≤ (B : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBr hexp_le
      _ = (B : ℝ) := Real.rpow_one _
  -- Helper: `J`-invariance of `(ℝ ∙ v)ᗮ` when `w = J v - ⟪J v, v⟫ • v = 0`.
  have hcase_w0_sub : ∀ {s : ℕ} (v : EuclideanSpace ℝ (Fin m)), ‖v‖ = 1 →
      modelQuadInvolution m s v - ⟪modelQuadInvolution m s v, v⟫ • v = 0 →
      (∀ x ∈ (ℝ ∙ v)ᗮ, modelQuadInvolution m s x ∈ (ℝ ∙ v)ᗮ) ∧
        Module.finrank ℝ (ℝ ∙ v)ᗮ = m - 1 := by
    intro s v hv hw0
    have hJv : modelQuadInvolution m s v = ⟪modelQuadInvolution m s v, v⟫ • v :=
      sub_eq_zero.mp hw0
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Submodule.mem_orthogonal]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [inner_smul_left, conj_trivial, real_inner_comm, modelQuadInvolution_selfAdj, hJv,
        inner_smul_right, show ⟪x, v⟫ = ⟪v, x⟫ from real_inner_comm _ _,
        (Submodule.mem_orthogonal _ _).mp hx v (Submodule.mem_span_singleton_self v)]
      ring
    · have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hv
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hadd
      omega
  -- Helper: orthonormal pair `![v, u₂]` and `J`-invariance of `(span {v, u₂})ᗮ` when `w ≠ 0`.
  have hcase_wne_sub : ∀ {s : ℕ} (v : EuclideanSpace ℝ (Fin m)), ‖v‖ = 1 →
      let w := modelQuadInvolution m s v - ⟪modelQuadInvolution m s v, v⟫ • v
      w ≠ 0 →
      let u₂ := ‖w‖⁻¹ • w
      let U := Submodule.span ℝ (Set.range (![v, u₂] : Fin 2 → EuclideanSpace ℝ (Fin m)))
      Orthonormal ℝ (![v, u₂] : Fin 2 → EuclideanSpace ℝ (Fin m)) ∧
        (∀ x ∈ Uᗮ, modelQuadInvolution m s x ∈ Uᗮ) ∧
        Module.finrank ℝ Uᗮ = m - 2 ∧
        U ≤ Uᗮᗮ := by
    intro s v hv w hw u₂ U
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu₂_norm : ‖u₂‖ = 1 := by
      dsimp [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have hvu₂ : ⟪v, u₂⟫ = 0 := by
      dsimp [u₂, w]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv,
        one_pow, mul_one, real_inner_comm v (modelQuadInvolution m s v), sub_self, mul_zero]
    have horth2 : Orthonormal ℝ (![v, u₂] : Fin 2 → EuclideanSpace ℝ (Fin m)) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [hv]
      · simp [hvu₂]
      · simp [real_inner_comm, hvu₂]
      · simp [hu₂_norm]
    have hU_inv : ∀ y ∈ U, modelQuadInvolution m s y ∈ U := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [map_add]; exact U.add_mem ha hb) (fun c a _ ha ↦ by
        rw [map_smul]; exact U.smul_mem c ha) hy
      rintro _ ⟨i, rfl⟩
      have hv_mem : v ∈ U := Submodule.subset_span ⟨0, rfl⟩
      have hu₂_mem : u₂ ∈ U := Submodule.subset_span ⟨1, rfl⟩
      have hJv_eq : modelQuadInvolution m s v =
          ⟪modelQuadInvolution m s v, v⟫ • v + ‖w‖ • u₂ := by
        dsimp [u₂, w]
        rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        abel
      fin_cases i
      · change modelQuadInvolution m s v ∈ U
        rw [hJv_eq]
        exact U.add_mem (U.smul_mem _ hv_mem) (U.smul_mem _ hu₂_mem)
      · change modelQuadInvolution m s u₂ ∈ U
        have hJu₂_eq : modelQuadInvolution m s u₂ =
            ‖w‖⁻¹ • (v - ⟪modelQuadInvolution m s v, v⟫ • modelQuadInvolution m s v) := by
          dsimp [u₂, w]
          rw [map_smul, map_sub, map_smul, modelQuadInvolution_involutive]
        rw [hJu₂_eq, hJv_eq]
        exact U.smul_mem _ (U.sub_mem hv_mem
          (U.smul_mem _ (U.add_mem (U.smul_mem _ hv_mem) (U.smul_mem _ hu₂_mem))))
    have hW_inv : ∀ x ∈ Uᗮ, modelQuadInvolution m s x ∈ Uᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm, modelQuadInvolution_selfAdj, real_inner_comm]
      exact (Submodule.mem_orthogonal U x).mp hx _ (hU_inv y hy)
    have hdim_W : Module.finrank ℝ Uᗮ = m - 2 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal U
      have hdim_U : Module.finrank ℝ U = 2 := by
        rw [finrank_span_eq_card horth2.linearIndependent, Fintype.card_fin]
      rw [hdim_U, finrank_euclideanSpace_fin] at hadd
      omega
    exact ⟨horth2, hW_inv, hdim_W, Submodule.le_orthogonal_orthogonal U⟩
  -- Dispatch by dimension: `m = 1`, `m = 2`, or `m ≥ 3`.
  by_cases hm1 : m = 1
  · subst hm1
    set B₁ : ℕ := 2 * ⌈2 * C_v⌉₊ + 1
    have hB₁_ge1 : 1 ≤ B₁ := by omega
    refine ⟨(B₁ : ℝ), by positivity, fun {s L} hL v hv t 𝒯 g hstrip _ ↦ ?_⟩
    have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hcard : 𝒯.card ≤ B₁ := by
      have h1 := grid_card_le_of_dist hL (R := 2 * C_v) 𝒯 fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
        have hv0 : |v 0| = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
            Real.sqrt_sq_eq_abs] at hv
          exact hv
        have hinner : |⟪gridCenter 1 L τ₁ - gridCenter 1 L τ₂, v⟫| ≤ 2 * C_v * (L : ℝ)⁻¹ := by
          rw [inner_sub_left]
          have h1 := hstrip τ₁ hτ₁
          have h2 := hstrip τ₂ hτ₂
          have heq : ⟪gridCenter 1 L τ₁, v⟫ - ⟪gridCenter 1 L τ₂, v⟫ =
              (⟪gridCenter 1 L τ₁, v⟫ - t) + (-(⟪gridCenter 1 L τ₂, v⟫ - t)) := by ring
          rw [heq]
          have htri := abs_add_le (⟪gridCenter 1 L τ₁, v⟫ - t) (-(⟪gridCenter 1 L τ₂, v⟫ - t))
          rw [abs_neg] at htri; linarith
        have hnorm_eq : ‖gridCenter 1 L τ₁ - gridCenter 1 L τ₂‖ =
            |⟪gridCenter 1 L τ₁ - gridCenter 1 L τ₂, v⟫| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
            Real.sqrt_sq_eq_abs, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
            conj_trivial, abs_mul, hv0, one_mul]
        rwa [hnorm_eq]
      simpa [B₁] using h1
    refine (htriv hB₁_ge1 𝒯 g hcard).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ ε := Real.one_le_rpow hLr_ge1 hε.le
    have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ (((1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) :=
      Real.one_le_rpow hLr_ge1 (by positivity)
    have hB1_pos : (0 : ℝ) < (B₁ : ℝ) := by positivity
    have hB1_le : (B₁ : ℝ) ≤ (B₁ : ℝ) * (L : ℝ) ^ ε := by nlinarith
    nlinarith
  · by_cases hm2 : m = 2
    · subst hm2
      obtain ⟨C_sub1, hCsub1_pos, hsub1⟩ := hyperplane_subspace_decoupling (m := 2) (d := 1)
        (r := 1) le_rfl rfl (hdim 1 le_rfl (by omega)) (B_v := B_v) hε hp hp_le hBh hCv
      obtain ⟨C_flat, hCflat_pos, hflat⟩ := hyperplane_flat_slice_1d 2 hBh
      set B₂ : ℕ := (2 * ⌈2 * Real.sqrt 2 * max C_v 1⌉₊ + 1) ^ 2
      have hB₂_ge1 : 1 ≤ B₂ := Nat.one_le_pow 2 _ (by omega)
      set C_hyp : ℝ := max C_sub1 (C_flat * (B₂ : ℝ))
      have hChyp_pos : 0 < C_hyp := lt_of_lt_of_le hCsub1_pos (le_max_left _ _)
      refine ⟨C_hyp, hChyp_pos, fun {s L} hL v hv t 𝒯 g hstrip hsupp ↦ ?_⟩
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      set w := modelQuadInvolution 2 s v - ⟪modelQuadInvolution 2 s v, v⟫ • v
      by_cases hw : w = 0
      · obtain ⟨hW_inv, hd_W⟩ := hcase_w0_sub v hv hw
        have horth1 : Orthonormal ℝ (fun _ : Fin 1 ↦ v) := by
          rw [orthonormal_iff_ite]; intro i j
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp [hv]
        have hu₀_mem : t • v ∈ (ℝ ∙ v)ᗮᗮ :=
          Submodule.le_orthogonal_orthogonal (ℝ ∙ v)
            (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v))
        have heU_mem : ∀ j : Fin 1, (fun _ : Fin 1 ↦ v) j ∈ (ℝ ∙ v)ᗮᗮ := fun _ ↦
          Submodule.le_orthogonal_orthogonal (ℝ ∙ v) (Submodule.mem_span_singleton_self v)
        have hres := hsub1 hL (ℝ ∙ v)ᗮ hW_inv hd_W (fun _ ↦ v) horth1 heU_mem (t • v) hu₀_mem 𝒯 g
          (fun τ hτ _ ↦ by
            rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
            exact hstrip τ hτ) hsupp
        refine hres.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have hC_le : C_sub1 ≤ C_hyp := le_max_left _ _
        have hL_le : (L : ℝ) ^ ((1 : ℕ) * (1 / 2 - 1 / p)) ≤
            (L : ℝ) ^ ((2 : ℕ) * (1 / 2 - 1 / p)) :=
          Real.rpow_le_rpow_of_exponent_le hLr_ge1 (by push_cast; nlinarith)
        have h1 : C_sub1 * (L : ℝ) ^ ε ≤ C_hyp * (L : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
        exact mul_le_mul h1 hL_le (by positivity) (by positivity)
      · set u₂ := ‖w‖⁻¹ • w
        obtain ⟨horth2, _, _, _⟩ := hcase_wne_sub v hv hw
        have hu₂_norm : ‖u₂‖ = 1 := horth2.1 1
        have hslice := hflat hp hL u₂ hu₂_norm 𝒯 g (fun τ hτ ξ hξ ↦ (hsupp τ hτ hξ).1)
        let slabIdx : (Fin 2 → Fin (2 * L)) → ℤ := fun τ ↦ ⌊⟪gridCenter 2 L τ, u₂⟫ * (L : ℝ)⌋
        have hslab_le : ∀ k ∈ 𝒯.image slabIdx,
            ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
              (g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p ≤
            ENNReal.ofReal ((B₂ : ℝ) ^ p) *
              ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p := by
          intro k _
          have hcard_k : (𝒯.filter (fun τ ↦ slabIdx τ = k)).card ≤ B₂ := by
            refine grid_card_le_of_dist hL _ fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
            rcases Finset.mem_filter.mp hτ₁ with ⟨hτ₁_mem, hk₁⟩
            rcases Finset.mem_filter.mp hτ₂ with ⟨hτ₂_mem, hk₂⟩
            let dvec := gridCenter 2 L τ₁ - gridCenter 2 L τ₂
            have hd1 : |⟪dvec, v⟫| ≤ 2 * max C_v 1 * (L : ℝ)⁻¹ := by
              rw [inner_sub_left]
              have h1 := hstrip τ₁ hτ₁_mem; have h2 := hstrip τ₂ hτ₂_mem
              have heq : ⟪gridCenter 2 L τ₁, v⟫ - ⟪gridCenter 2 L τ₂, v⟫ =
                  (⟪gridCenter 2 L τ₁, v⟫ - t) + (-(⟪gridCenter 2 L τ₂, v⟫ - t)) := by ring
              rw [heq]
              have htri := abs_add_le (⟪gridCenter 2 L τ₁, v⟫ - t) (-(⟪gridCenter 2 L τ₂, v⟫ - t))
              rw [abs_neg] at htri
              have hCv_le : C_v ≤ max C_v 1 := le_max_left _ _
              nlinarith [inv_pos.mpr hLr_pos]
            have hd2 : |⟪dvec, u₂⟫| ≤ 2 * max C_v 1 * (L : ℝ)⁻¹ := by
              rw [inner_sub_left]
              have hfl1_le : (k : ℝ) ≤ ⟪gridCenter 2 L τ₁, u₂⟫ * (L : ℝ) := by
                rw [← hk₁]; exact Int.floor_le _
              have hfl1_lt : ⟪gridCenter 2 L τ₁, u₂⟫ * (L : ℝ) < (k : ℝ) + 1 := by
                rw [← hk₁]; exact Int.lt_floor_add_one _
              have hfl2_le : (k : ℝ) ≤ ⟪gridCenter 2 L τ₂, u₂⟫ * (L : ℝ) := by
                rw [← hk₂]; exact Int.floor_le _
              have hfl2_lt : ⟪gridCenter 2 L τ₂, u₂⟫ * (L : ℝ) < (k : ℝ) + 1 := by
                rw [← hk₂]; exact Int.lt_floor_add_one _
              have hdiff : (⟪gridCenter 2 L τ₁, u₂⟫ - ⟪gridCenter 2 L τ₂, u₂⟫) =
                  (⟪gridCenter 2 L τ₁, u₂⟫ * (L : ℝ) - ⟪gridCenter 2 L τ₂, u₂⟫ * (L : ℝ)) *
                    (L : ℝ)⁻¹ := by field_simp [hLr_pos.ne']
              rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hLr_pos)]
              have habs : |⟪gridCenter 2 L τ₁, u₂⟫ * (L : ℝ) -
                  ⟪gridCenter 2 L τ₂, u₂⟫ * (L : ℝ)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              have h1_le : (1 : ℝ) ≤ max C_v 1 := le_max_right _ _
              nlinarith [inv_pos.mpr hLr_pos]
            have hbasis : ∀ x : EuclideanSpace ℝ (Fin 2),
                ‖x‖ ^ 2 = ⟪x, v⟫ ^ 2 + ⟪x, u₂⟫ ^ 2 := fun x ↦ by
              let b2 : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
                OrthonormalBasis.mkOfOrthogonalEqBot horth2 (by
                  rw [Submodule.orthogonal_eq_bot_iff]
                  refine Submodule.eq_top_of_finrank_eq ?_
                  rw [finrank_span_eq_card horth2.linearIndependent, Fintype.card_fin,
                    finrank_euclideanSpace_fin])
              have hrepr : ‖x‖ ^ 2 = ∑ i : Fin 2, ⟪b2 i, x⟫ ^ 2 := by
                rw [← b2.repr.norm_map x, EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              rw [hrepr, Fin.sum_univ_two]
              simp only [b2, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Matrix.cons_val_zero,
                Matrix.cons_val_one, real_inner_comm _ x]
              rfl
            have hsq : ‖dvec‖ ^ 2 ≤ (2 * Real.sqrt 2 * max C_v 1 * (L : ℝ)⁻¹) ^ 2 := by
              rw [hbasis dvec]
              have h1 : ⟪dvec, v⟫ ^ 2 ≤ (2 * max C_v 1 * (L : ℝ)⁻¹) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
              have h2 : ⟪dvec, u₂⟫ ^ 2 ≤ (2 * max C_v 1 * (L : ℝ)⁻¹) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
              have hsq2 : (2 * Real.sqrt 2 * max C_v 1 * (L : ℝ)⁻¹) ^ 2 =
                  2 * (2 * max C_v 1 * (L : ℝ)⁻¹) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
              linarith
            nlinarith [norm_nonneg dvec,
              (by positivity : 0 ≤ 2 * Real.sqrt 2 * max C_v 1 * (L : ℝ)⁻¹)]
          have hpow := ENNReal.rpow_le_rpow (htriv hB₂_ge1 _ g hcard_k) hp_pos.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
          exact hpow
        have hrhs_le : (∑ k ∈ 𝒯.image slabIdx,
              ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                (g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (B₂ : ℝ) *
              (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          have hsum_le : ∑ k ∈ 𝒯.image slabIdx,
                ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                  (g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p ≤
              ENNReal.ofReal ((B₂ : ℝ) ^ p) *
                ∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p := by
            calc _ ≤ ∑ k ∈ 𝒯.image slabIdx, ENNReal.ofReal ((B₂ : ℝ) ^ p) *
                    ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                      ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p :=
                  Finset.sum_le_sum hslab_le
              _ = ENNReal.ofReal ((B₂ : ℝ) ^ p) *
                    ∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p := by
                  rw [← Finset.mul_sum]
                  congr 1
                  exact Finset.sum_fiberwise_of_maps_to
                    (fun _ hτ ↦ Finset.mem_image_of_mem slabIdx hτ) _
          have hr := ENNReal.rpow_le_rpow hsum_le (by positivity : (0 : ℝ) ≤ 1 / p)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
          exact hr
        calc (∫⁻ x, ‖∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p)
            ≤ ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
                (ENNReal.ofReal (B₂ : ℝ) *
                  (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
              hslice.trans (mul_le_mul_right hrhs_le _)
          _ = ENNReal.ofReal ((C_flat * (B₂ : ℝ)) * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
                (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal (C_hyp * (L : ℝ) ^ ε * (L : ℝ) ^ ((2 : ℕ) * (1 / 2 - 1 / p))) *
                (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hC_le : C_flat * (B₂ : ℝ) ≤ C_hyp := le_max_right _ _
              have hL_eps : (1 : ℝ) ≤ (L : ℝ) ^ ε := Real.one_le_rpow hLr_ge1 hε.le
              have h1 : C_flat * (B₂ : ℝ) ≤ C_hyp * (L : ℝ) ^ ε := by nlinarith
              push_cast
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · -- Case `m ≥ 3`.
      have hm3 : 3 ≤ m := by omega
      obtain ⟨C_sub1, hCsub1_pos, hsub1⟩ := hyperplane_subspace_decoupling (m := m) (d := m - 1)
        (r := 1) (by omega) (by omega) (hdim (m - 1) (by omega) (by omega))
        (B_v := B_v) hε hp hp_le hBh hCv
      obtain ⟨C_sub2, hCsub2_pos, hsub2⟩ := hyperplane_subspace_decoupling (m := m) (d := m - 2)
        (r := 2) (by omega) (by omega) (hdim (m - 2) (by omega) (by omega))
        (B_v := B_v) hε hp hp_le hBh (le_trans zero_le_one (le_max_right C_v 1))
      obtain ⟨C_flat, hCflat_pos, hflat⟩ := hyperplane_flat_slice_1d m hBh
      set C_hyp : ℝ := max C_sub1 (C_flat * C_sub2)
      have hChyp_pos : 0 < C_hyp := lt_of_lt_of_le hCsub1_pos (le_max_left _ _)
      refine ⟨C_hyp, hChyp_pos, fun {s L} hL v hv t 𝒯 g hstrip hsupp ↦ ?_⟩
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      set w := modelQuadInvolution m s v - ⟪modelQuadInvolution m s v, v⟫ • v
      by_cases hw : w = 0
      · obtain ⟨hW_inv, hd_W⟩ := hcase_w0_sub v hv hw
        have horth1 : Orthonormal ℝ (fun _ : Fin 1 ↦ v) := by
          rw [orthonormal_iff_ite]; intro i j
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp [hv]
        have hu₀_mem : t • v ∈ (ℝ ∙ v)ᗮᗮ :=
          Submodule.le_orthogonal_orthogonal (ℝ ∙ v)
            (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v))
        have heU_mem : ∀ j : Fin 1, (fun _ : Fin 1 ↦ v) j ∈ (ℝ ∙ v)ᗮᗮ := fun _ ↦
          Submodule.le_orthogonal_orthogonal (ℝ ∙ v) (Submodule.mem_span_singleton_self v)
        have hres := hsub1 hL (ℝ ∙ v)ᗮ hW_inv hd_W (fun _ ↦ v) horth1 heU_mem (t • v) hu₀_mem 𝒯 g
          (fun τ hτ _ ↦ by
            rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
            exact hstrip τ hτ) hsupp
        refine hres.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have hC_le : C_sub1 ≤ C_hyp := le_max_left _ _
        have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
        have hL_le : (L : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) ≤
            (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) :=
          Real.rpow_le_rpow_of_exponent_le hLr_ge1 (mul_le_mul_of_nonneg_right hm_sub h12p_nn)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity)) hL_le
          (by positivity) (by positivity)
      · set u₂ := ‖w‖⁻¹ • w
        let e_U : Fin 2 → EuclideanSpace ℝ (Fin m) := ![v, u₂]
        let U := Submodule.span ℝ (Set.range e_U)
        obtain ⟨horth2, hW_inv, hd_W, hU_le⟩ := hcase_wne_sub v hv hw
        have hu₂_norm : ‖u₂‖ = 1 := horth2.1 1
        have hvu₂ : ⟪v, u₂⟫ = 0 := by
          have h0 := (orthonormal_iff_ite.mp horth2) 0 1
          simpa [e_U] using h0
        have hslice := hflat hp hL u₂ hu₂_norm 𝒯 g (fun τ hτ ξ hξ ↦ (hsupp τ hτ hξ).1)
        let slabIdx : (Fin m → Fin (2 * L)) → ℤ := fun τ ↦ ⌊⟪gridCenter m L τ, u₂⟫ * (L : ℝ)⌋
        set D₂ : ℝ := C_sub2 * (L : ℝ) ^ ε * (L : ℝ) ^ (((m - 2 : ℕ) : ℝ) * (1 / 2 - 1 / p))
        have hD₂_pos : 0 < D₂ := by positivity
        have hslab_le : ∀ k ∈ 𝒯.image slabIdx,
            ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
              (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
            ENNReal.ofReal (D₂ ^ p) *
              ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          intro k _
          let u₀ : EuclideanSpace ℝ (Fin m) := t • v + ((k : ℝ) * (L : ℝ)⁻¹) • u₂
          have hu₀_mem : u₀ ∈ Uᗮᗮ := hU_le (U.add_mem
            (U.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (U.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
          have heU_mem : ∀ j : Fin 2, e_U j ∈ Uᗮᗮ := fun j ↦
            hU_le (Submodule.subset_span ⟨j, rfl⟩)
          have hsub_k := hsub2 hL Uᗮ hW_inv hd_W e_U horth2 heU_mem u₀ hu₀_mem
            (𝒯.filter fun τ ↦ slabIdx τ = k) g
            (fun τ hτ j ↦ by
              rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hk_eq⟩
              fin_cases j
              · change |⟪gridCenter m L τ, v⟫ - ⟪u₀, v⟫| ≤ max C_v 1 * (L : ℝ)⁻¹
                have hu₀v : ⟪u₀, v⟫ = t := by
                  dsimp [u₀]
                  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
                    real_inner_self_eq_norm_sq, hv,
                    show ⟪u₂, v⟫ = ⟪v, u₂⟫ from real_inner_comm _ _, hvu₂]; ring
                rw [hu₀v]
                exact (hstrip τ hτ_mem).trans
                  (mul_le_mul_of_nonneg_right (le_max_left C_v 1) (by positivity))
              · change |⟪gridCenter m L τ, u₂⟫ - ⟪u₀, u₂⟫| ≤ max C_v 1 * (L : ℝ)⁻¹
                have hu₀u : ⟪u₀, u₂⟫ = (k : ℝ) * (L : ℝ)⁻¹ := by
                  dsimp [u₀]
                  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
                    hvu₂, real_inner_self_eq_norm_sq, hu₂_norm]; ring
                rw [hu₀u]
                have hfl_le : (k : ℝ) ≤ ⟪gridCenter m L τ, u₂⟫ * (L : ℝ) := by
                  rw [← hk_eq]; exact Int.floor_le _
                have hfl_lt : ⟪gridCenter m L τ, u₂⟫ * (L : ℝ) < (k : ℝ) + 1 := by
                  rw [← hk_eq]; exact Int.lt_floor_add_one _
                have hdiff : ⟪gridCenter m L τ, u₂⟫ - (k : ℝ) * (L : ℝ)⁻¹ =
                    (⟪gridCenter m L τ, u₂⟫ * (L : ℝ) - (k : ℝ)) * (L : ℝ)⁻¹ := by
                  field_simp [hLr_pos.ne']
                rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hLr_pos), abs_of_nonneg (by linarith)]
                have h1_le : (1 : ℝ) ≤ max C_v 1 := le_max_right C_v 1
                nlinarith [inv_pos.mpr hLr_pos])
            (fun τ hτ ↦ hsupp τ (Finset.mem_filter.mp hτ).1)
          have hpow := ENNReal.rpow_le_rpow hsub_k hp_pos.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hD₂_pos.le hp_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
          exact hpow
        have hrhs_le : (∑ k ∈ 𝒯.image slabIdx,
              ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal D₂ *
              (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          have hsum_le : ∑ k ∈ 𝒯.image slabIdx,
                ∫⁻ x, ‖∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                  (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
              ENNReal.ofReal (D₂ ^ p) *
                ∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            calc _ ≤ ∑ k ∈ 𝒯.image slabIdx, ENNReal.ofReal (D₂ ^ p) *
                    ∑ τ ∈ 𝒯.filter (fun τ ↦ slabIdx τ = k),
                      ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
                  Finset.sum_le_sum hslab_le
              _ = ENNReal.ofReal (D₂ ^ p) *
                    ∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
                  rw [← Finset.mul_sum]
                  congr 1
                  exact Finset.sum_fiberwise_of_maps_to
                    (fun _ hτ ↦ Finset.mem_image_of_mem slabIdx hτ) _
          have hr := ENNReal.rpow_le_rpow hsum_le (by positivity : (0 : ℝ) ≤ 1 / p)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul hD₂_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
          exact hr
        calc (∫⁻ x, ‖∑ τ ∈ 𝒯, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
            ≤ ENNReal.ofReal (C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p))) *
                (ENNReal.ofReal D₂ *
                  (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
              hslice.trans (mul_le_mul_right hrhs_le _)
          _ = ENNReal.ofReal ((C_flat * C_sub2) * (L : ℝ) ^ ε *
                (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
                (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              dsimp [D₂]
              have hL_add : (L : ℝ) ^ (2 * (1 / 2 - 1 / p)) *
                  (L : ℝ) ^ (((m - 2 : ℕ) : ℝ) * (1 / 2 - 1 / p)) =
                  (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
                rw [← Real.rpow_add hLr_pos]
                congr 1
                rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]; ring
              calc C_flat * (L : ℝ) ^ (2 * (1 / 2 - 1 / p)) *
                    (C_sub2 * (L : ℝ) ^ ε * (L : ℝ) ^ (((m - 2 : ℕ) : ℝ) * (1 / 2 - 1 / p)))
                  = (C_flat * C_sub2) * (L : ℝ) ^ ε *
                      ((L : ℝ) ^ (2 * (1 / 2 - 1 / p)) *
                        (L : ℝ) ^ (((m - 2 : ℕ) : ℝ) * (1 / 2 - 1 / p))) := by ring
                _ = (C_flat * C_sub2) * (L : ℝ) ^ ε * (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
                    rw [hL_add]
          _ ≤ ENNReal.ofReal (C_hyp * (L : ℝ) ^ ε * (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
                (∑ τ ∈ 𝒯, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hC_le : C_flat * C_sub2 ≤ C_hyp := le_max_right _ _
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)

end HyperplaneSlicing

end MeasureTheory
