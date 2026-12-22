module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.BroadNarrow

/-!
# Full `ℓ^p(L^p)` Decoupling for Nondegenerate Model Quadratic Hypersurfaces

Combines `modelQuad_broad_narrow_step` (single-scale broad–narrow propagation at
`p₁ = 2(m + 2)/m`), full level-`⌈(√δ)⁻¹⌉₊` grid decomposition, `shearEllipsoidCLE`, and
`decoupling_interpolate_ellp_lp` to prove `ModelQuadDecouplingDim m` for all `m ≥ 1` and all
exponents `2 ≤ p ≤ 2(m + 2)/m`.

## Main declarations

* `MeasureTheory.shearEllipsoidCLE`: linear shear-ellipsoid equivalence mapping the unit ball to a
  quadratic cap plate.
* `MeasureTheory.modelQuad_decoupling_crit`: critical-exponent decoupling at `p = 2(m + 2)/m`
  assuming `ModelQuadDecouplingDim d` for all `1 ≤ d < m`.
* `MeasureTheory.modelQuad_decoupling_of_crit`: interpolation from `p = 2` and `p₁ = 2(m + 2)/m` to
  all `2 ≤ p ≤ 2(m + 2)/m`, assuming `ModelQuadDecouplingDim d` for all `1 ≤ d < m`.
* `MeasureTheory.bourgainDemeter_modelQuadratic_lp`: strong induction proving
  `ModelQuadDecouplingDim m` for every `m ≥ 1`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section ModelDecoupling

/-- Linear shear-ellipsoid equivalence `(u, τ) ↦ (r_h • u, ⟪J c₀, r_h • u⟫ + r_v * τ)` mapping
the unit ball in `ℝ^(m+1)` to a quadratic cap plate centered at `(c₀, Q(c₀))`. -/
noncomputable def shearEllipsoidCLE (m s : ℕ) (c₀ : EuclideanSpace ℝ (Fin m))
    {r_h r_v : ℝ} (hrh : 0 < r_h) (hrv : 0 < r_v) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  let J := modelQuadInvolution m s
  let le : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun ξ ↦
        let u := hypersurfaceHorizProj ξ
        liftHoriz (r_h • u) (⟪J c₀, r_h • u⟫ + r_v * ξ (Fin.last m))
      invFun := fun η ↦
        let u := hypersurfaceHorizProj η
        liftHoriz (r_h⁻¹ • u) (r_v⁻¹ * (η (Fin.last m) - ⟪J c₀, u⟫))
      map_add' := fun a b ↦ by
        have hproj : hypersurfaceHorizProj (a + b) =
            hypersurfaceHorizProj a + hypersurfaceHorizProj b := rfl
        simp only [hproj, smul_add, inner_add_right, PiLp.add_apply, mul_add, liftHoriz_add]
        congr 1; ring
      map_smul' := fun c a ↦ by
        have hproj : hypersurfaceHorizProj (c • a) = c • hypersurfaceHorizProj a := rfl
        simp only [hproj, smul_comm r_h c, inner_smul_right, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, liftHoriz_smul]
        congr 1; ring
      left_inv := fun ξ ↦ by
        dsimp only
        simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last, smul_smul,
          inv_mul_cancel₀ hrh.ne', one_smul, add_sub_cancel_left, ← mul_assoc,
          inv_mul_cancel₀ hrv.ne', one_mul, liftHoriz_proj]
      right_inv := fun η ↦ by
        dsimp only
        simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last, smul_smul,
          mul_inv_cancel₀ hrh.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hrv.ne', one_mul,
          add_sub_cancel, liftHoriz_proj] }
  le.toContinuousLinearEquiv

/-- Evaluation formula for the linear shear-ellipsoid equivalence `shearEllipsoidCLE`. -/
@[simp]
lemma shearEllipsoidCLE_apply (m s : ℕ) (c₀ : EuclideanSpace ℝ (Fin m))
    {r_h r_v : ℝ} (hrh : 0 < r_h) (hrv : 0 < r_v) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    shearEllipsoidCLE m s c₀ hrh hrv ξ =
      liftHoriz (r_h • hypersurfaceHorizProj ξ)
        (⟪modelQuadInvolution m s c₀, r_h • hypersurfaceHorizProj ξ⟫ + r_v * ξ (Fin.last m)) :=
  rfl

/-- Inverse evaluation formula for `(shearEllipsoidCLE m s c₀ hrh hrv).symm`. -/
@[simp]
lemma shearEllipsoidCLE_symm_apply (m s : ℕ) (c₀ : EuclideanSpace ℝ (Fin m))
    {r_h r_v : ℝ} (hrh : 0 < r_h) (hrv : 0 < r_v) (η : EuclideanSpace ℝ (Fin (m + 1))) :
    (shearEllipsoidCLE m s c₀ hrh hrv).symm η =
      liftHoriz (r_h⁻¹ • hypersurfaceHorizProj η)
        (r_v⁻¹ * (η (Fin.last m) - ⟪modelQuadInvolution m s c₀, hypersurfaceHorizProj η⟫)) :=
  rfl

/-- **Critical-exponent decoupling** for `modelQuadPhase m s` at `p = 2(m + 2)/m`, assuming
`ModelQuadDecouplingDim d` for all `1 ≤ d < m`. -/
theorem modelQuad_decoupling_crit {m : ℕ} (hm : 1 ≤ m)
    (hdim : ∀ d : ℕ, 1 ≤ d → d < m → ModelQuadDecouplingDim d)
    {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (𝓢 : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ) 𝓢 →
        ∀ (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
          IsQuadSupported m s δ A 𝓢 f →
          (∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp2 : 2 ≤ p := by dsimp [p]; rw [le_div_iff₀ hm_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  obtain ⟨L, steps, hL_ge2, hstep⟩ := modelQuad_broad_narrow_step hm hdim hε hA
  let K : ℕ := transversalScaleMult m L * L
  have hK_pos : 0 < K := mul_pos (transversalScaleMult_pos m L) (by omega)
  let S_term : ℕ := levelScale K steps
  have hS_pos : 0 < S_term := levelScale_pos hK_pos steps
  let C_base : ℝ := (12 * A * (S_term : ℝ)) ^ m
  have hCbase_pos : 0 < C_base := by dsimp [C_base]; positivity
  -- Trivial bound whenever `δ ≥ ((2 * A * S_term)⁻¹)^2` (so `#𝓢 ≤ (12 * A * S_term)^m`).
  have htriv_large : ∀ (s : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (S_term : ℝ)⁻¹ ≤ 2 * A * Real.sqrt δ →
      ∀ (𝓢 : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ) 𝓢 →
        ∀ (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
          (∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_base * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    intro s δ hδ hδ1 hlarge 𝓢 hpack f
    have hsqrt_le2 : Real.sqrt δ ≤ 2 := by
      have h1 : Real.sqrt δ ≤ 1 := by
        calc Real.sqrt δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hδ1
          _ = 1 := Real.sqrt_one
      linarith
    have hcard : (𝓢.card : ℝ) ≤ C_base := by
      have h1 := hpack.card_le hsqrt_le2
      have hinv : 6 / Real.sqrt δ ≤ 12 * A * (S_term : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hδ)]
        have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : (0 : ℝ) ≤ 6 * (S_term : ℝ))
        have hSr : (0 : ℝ) < (S_term : ℝ) := Nat.cast_pos.mpr hS_pos
        rw [mul_assoc, mul_inv_cancel₀ hSr.ne', mul_one] at hmul
        linarith
      exact h1.trans (pow_le_pow_left₀ (by positivity) hinv m)
    have h1 := ennreal_lintegral_sum_rpow_le (p := p) 𝓢 (by linarith) f
    have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
    refine h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hexp_nn : 0 ≤ (p - 1) * (1 / p) := mul_nonneg (by linarith) (by positivity)
    have hexp_le1 : (p - 1) * (1 / p) ≤ 1 := by rw [mul_one_div, div_le_one hp_pos]; linarith
    have hCbase_ge1 : 1 ≤ C_base := by
      dsimp [C_base]
      exact one_le_pow₀ (by
        have hS1 : (1 : ℝ) ≤ (S_term : ℝ) := by exact_mod_cast hS_pos
        nlinarith)
    have hcard_pow : (𝓢.card : ℝ) ^ ((p - 1) * (1 / p)) ≤ C_base := by
      calc (𝓢.card : ℝ) ^ ((p - 1) * (1 / p))
          ≤ C_base ^ ((p - 1) * (1 / p)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn
        _ ≤ C_base ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCbase_ge1 hexp_le1
        _ = C_base := Real.rpow_one _
    have hδε : 1 ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ.le]
      exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hδ.le hδ1 hε.le)
    have hδp : 1 ≤ δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) := by
      rw [Real.rpow_neg hδ.le]
      exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hδ.le hδ1 (by positivity))
    have hstep1 : C_base ≤ C_base * δ ^ (-ε) := by nlinarith
    have hstep2 : C_base * δ ^ (-ε) ≤
        C_base * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) := by
      nlinarith
    exact hcard_pow.trans (hstep1.trans hstep2)
  -- Induct on `n : ℕ` for `(((L : ℝ)^2)⁻¹)^n ≤ δ ≤ 1`.
  have hind : ∀ n : ℕ, ∀ (s : ℕ) (δ : ℝ), (((L : ℝ) ^ 2)⁻¹) ^ n ≤ δ → δ ≤ 1 →
      ∀ (𝓢 : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ) 𝓢 →
        ∀ (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
          IsQuadSupported m s δ A 𝓢 f →
          (∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_base * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    intro n
    induction n with
    | zero =>
      intro s δ hδ1_ge hδ1_le 𝓢 hpack f _
      simp only [pow_zero] at hδ1_ge
      have hδeq : δ = 1 := le_antisymm hδ1_le hδ1_ge
      subst hδeq
      have hS1 : (1 : ℝ) ≤ (S_term : ℝ) := by exact_mod_cast hS_pos
      have hlarge : (S_term : ℝ)⁻¹ ≤ 2 * A * Real.sqrt 1 := by
        rw [Real.sqrt_one, mul_one]
        exact (inv_le_one_of_one_le₀ hS1).trans (by linarith)
      exact htriv_large s 1 zero_lt_one le_rfl hlarge 𝓢 hpack f
    | succ n ih =>
      intro s δ hδ_ge hδ1 𝓢 hpack f hf
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hδ_pos : 0 < δ := lt_of_lt_of_le (pow_pos (inv_pos.mpr (sq_pos_of_pos hLr_pos)) _) hδ_ge
      rcases le_or_gt (2 * A * Real.sqrt δ) (S_term : ℝ)⁻¹ with hsmall | hlarge
      · refine hstep hδ_pos hCbase_pos hsmall hpack hf fun δ' hδ'_ge hδ'_lt1 𝓢' hpack' g hg ↦ ?_
        have hδ'_ih : (((L : ℝ) ^ 2)⁻¹) ^ n ≤ δ' := by
          have hmul : (((L : ℝ) ^ 2)⁻¹) ^ (n + 1) * (L : ℝ) ^ 2 = (((L : ℝ) ^ 2)⁻¹) ^ n := by
            rw [pow_succ, mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hLr_pos).ne', mul_one]
          calc (((L : ℝ) ^ 2)⁻¹) ^ n = (((L : ℝ) ^ 2)⁻¹) ^ (n + 1) * (L : ℝ) ^ 2 := hmul.symm
            _ ≤ δ * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hδ_ge (sq_nonneg _)
            _ ≤ δ' := hδ'_ge
        exact ih s δ' hδ'_ih hδ'_lt1.le 𝓢' hpack' g hg
      · exact htriv_large s δ hδ_pos hδ1 hlarge.le 𝓢 hpack f
  -- Conclude for every `0 < δ ≤ 1` by choosing `n = ⌈δ⁻¹⌉₊`.
  refine ⟨C_base, hCbase_pos, fun s δ hδ hδ1 𝓢 hpack f hf ↦ ?_⟩
  let n : ℕ := ⌈δ⁻¹⌉₊
  have hLr_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
  have hL2_ge2 : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hδ_ge : (((L : ℝ) ^ 2)⁻¹) ^ n ≤ δ := by
    have h1 : δ⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h3 : (2 : ℝ) ^ n ≤ ((L : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) hL2_ge2 n
    have hinv_le : δ⁻¹ ≤ ((L : ℝ) ^ 2) ^ n := h1.trans (h2.trans h3)
    rw [inv_pow]
    exact (inv_anti₀ (inv_pos.mpr hδ) hinv_le).trans_eq (inv_inv δ)
  exact hind n s δ hδ_ge hδ1 𝓢 hpack f hf

/-- Bounded overlap of the doubled shear ellipsoids `‖(T a).symm (ξ - ξ₀ a)‖ ≤ 2` over the full
level-`M` grid `Fin m → Fin (2 * M)`. -/
private lemma modelQuad_shear_overlap {m s M : ℕ} (hM : 1 ≤ M) {A : ℝ}
    {r_h r_v : ℝ} (hrh : 0 < r_h) (hrv : 0 < r_v)
    (hrh_eq : r_h = 5 * Real.sqrt (m : ℝ) * A * (M : ℝ)⁻¹)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ t ⊆ (Finset.univ : Finset (Fin m → Fin (2 * M))),
      t.card ≤ (2 * ⌈20 * Real.sqrt (m : ℝ) * A⌉₊ + 1) ^ m ∧
      ∀ a ∈ (Finset.univ : Finset (Fin m → Fin (2 * M))),
        ‖(shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
            (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a)))‖ ≤ 2 →
          a ∈ t := by
  classical
  let s_grid : Finset (Fin m → Fin (2 * M)) := Finset.univ
  let t := s_grid.filter fun a ↦
    ‖(shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
        (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a)))‖ ≤ 2
  refine ⟨t, Finset.filter_subset _ _, ?_, fun a ha hle ↦ Finset.mem_filter.mpr ⟨ha, hle⟩⟩
  refine grid_card_le_of_dist hM t fun a₁ ha₁ a₂ ha₂ ↦ ?_
  have hnorm_u : ∀ a ∈ t, ‖hypersurfaceHorizProj ξ - gridCenter m M a‖ ≤ 2 * r_h := by
    intro a ha
    have h2 := (Finset.mem_filter.mp ha).2
    have hsub_h : hypersurfaceHorizProj
        (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a))) =
        hypersurfaceHorizProj ξ - gridCenter m M a := by
      rw [map_sub, hypersurfaceHorizProj_liftHoriz]
    have hsym : (shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
          (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a))) =
        liftHoriz (r_h⁻¹ • (hypersurfaceHorizProj ξ - gridCenter m M a))
          (r_v⁻¹ * ((ξ - liftHoriz (gridCenter m M a)
            (modelQuadPhase m s (gridCenter m M a))) (Fin.last m) -
            ⟪modelQuadInvolution m s (gridCenter m M a),
              hypersurfaceHorizProj ξ - gridCenter m M a⟫)) := by
      rw [shearEllipsoidCLE_symm_apply, hsub_h]
    have hproj_le : ‖r_h⁻¹ • (hypersurfaceHorizProj ξ - gridCenter m M a)‖ ≤ 2 := by
      have hsq : ‖r_h⁻¹ • (hypersurfaceHorizProj ξ - gridCenter m M a)‖ ^ 2 ≤
          ‖(shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
            (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a)))‖ ^ 2 := by
        rw [hsym, norm_sq_liftHoriz]
        linarith [sq_nonneg (r_v⁻¹ * ((ξ - liftHoriz (gridCenter m M a)
          (modelQuadPhase m s (gridCenter m M a))) (Fin.last m) -
          ⟪modelQuadInvolution m s (gridCenter m M a),
            hypersurfaceHorizProj ξ - gridCenter m M a⟫))]
      have h2sq := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [norm_nonneg (r_h⁻¹ • (hypersurfaceHorizProj ξ - gridCenter m M a))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrh)] at hproj_le
    have hmul := mul_le_mul_of_nonneg_left hproj_le hrh.le
    rw [← mul_assoc, mul_inv_cancel₀ hrh.ne', one_mul] at hmul
    linarith
  have h1 := hnorm_u a₁ ha₁
  have h2 := hnorm_u a₂ ha₂
  have htri : ‖gridCenter m M a₁ - gridCenter m M a₂‖ ≤
      ‖hypersurfaceHorizProj ξ - gridCenter m M a₁‖ +
        ‖hypersurfaceHorizProj ξ - gridCenter m M a₂‖ := by
    have heq : gridCenter m M a₁ - gridCenter m M a₂ =
        -(hypersurfaceHorizProj ξ - gridCenter m M a₁) +
          (hypersurfaceHorizProj ξ - gridCenter m M a₂) := by abel
    rw [heq]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hr_eq : 4 * r_h = 20 * Real.sqrt (m : ℝ) * A * (M : ℝ)⁻¹ := by rw [hrh_eq]; ring
  linarith

/-- Rescaled level-`M` grid centers `a ↦ R_dil⁻¹ • gridCenter m M a` form a `√δ_dil`-packing
for `δ_dil = ((R_dil * M)⁻¹)^2` whenever `1 ≤ R_dil` and `1 ≤ M`. -/
private lemma modelQuad_dilated_packing {m M : ℕ} (hM : 1 ≤ M) {R_dil : ℝ} (hR1 : 1 ≤ R_dil) :
    let centerMap : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin m) :=
      fun a ↦ R_dil⁻¹ • gridCenter m M a
    Function.Injective centerMap ∧
    IsQuadPacking m (Real.sqrt (((R_dil * (M : ℝ))⁻¹) ^ 2))
      ((Finset.univ : Finset (Fin m → Fin (2 * M))).image centerMap) := by
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hR_pos : 0 < R_dil := by linarith
  let centerMap : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin m) :=
    fun a ↦ R_dil⁻¹ • gridCenter m M a
  have hcmap_inj : Function.Injective centerMap := by
    intro a₁ a₂ h
    have hsc : gridCenter m M a₁ = gridCenter m M a₂ :=
      smul_right_injective _ (inv_ne_zero hR_pos.ne') h
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) hsc
    simp only [gridCenter_apply] at hi
    have h1 : (((a₁ i).val : ℝ) + 1 / 2) / (M : ℝ) = (((a₂ i).val : ℝ) + 1 / 2) / (M : ℝ) := by
      linarith
    have h2 := congrArg (· * (M : ℝ)) h1
    rw [div_mul_cancel₀ _ hMr_pos.ne', div_mul_cancel₀ _ hMr_pos.ne'] at h2
    have hnat : ((a₁ i).val : ℝ) = ((a₂ i).val : ℝ) := by linarith
    exact_mod_cast hnat
  have hsqrt : Real.sqrt (((R_dil * (M : ℝ))⁻¹) ^ 2) = (R_dil * (M : ℝ))⁻¹ :=
    Real.sqrt_sq (by positivity)
  refine ⟨hcmap_inj, Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
    intro i
    simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hR_pos)]
    have ha1 := mem_unitFreqCube_iff_abs_le.mp (gridCenter_mem_unitFreqCube hM_pos a) i
    have hinv1 : R_dil⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hmul : R_dil⁻¹ * |(gridCenter m M a) i| ≤ 1 :=
      (mul_le_mul hinv1 ha1 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    linarith
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a₂, _, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (h ▸ rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha_ne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [interior_hypersurfaceCube_eq] at hx₁ hx₂
    have h1 : |x i - centerMap a₁ i| < Real.sqrt (((R_dil * (M : ℝ))⁻¹) ^ 2) / 2 := hx₁ i
    have h2 : |x i - centerMap a₂ i| < Real.sqrt (((R_dil * (M : ℝ))⁻¹) ^ 2) / 2 := hx₂ i
    have hdist : Real.sqrt (((R_dil * (M : ℝ))⁻¹) ^ 2) ≤ |centerMap a₁ i - centerMap a₂ i| := by
      have hdiff : centerMap a₁ i - centerMap a₂ i =
          (((a₁ i).val : ℝ) - ((a₂ i).val : ℝ)) * (R_dil * (M : ℝ))⁻¹ := by
        simp only [centerMap, PiLp.smul_apply, smul_eq_mul, gridCenter_apply]
        field_simp [hR_pos.ne', hMr_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hR_pos hMr_pos)), hsqrt]
      have hge1 : (1 : ℝ) ≤ |((a₁ i).val : ℝ) - ((a₂ i).val : ℝ)| := by
        have hne_val : (a₁ i).val ≠ (a₂ i).val := fun h ↦ hi (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (((a₁ i).val : ℝ) + 1) ≤ ((a₂ i).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (((a₂ i).val : ℝ) + 1) ≤ ((a₁ i).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      calc (R_dil * (M : ℝ))⁻¹ = 1 * (R_dil * (M : ℝ))⁻¹ := (one_mul _).symm
        _ ≤ |((a₁ i).val : ℝ) - ((a₂ i).val : ℝ)| * (R_dil * (M : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)
    have htri : |centerMap a₁ i - centerMap a₂ i| ≤
        |x i - centerMap a₁ i| + |x i - centerMap a₂ i| := by
      have heq : centerMap a₁ i - centerMap a₂ i =
          -(x i - centerMap a₁ i) + (x i - centerMap a₂ i) := by ring
      rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith

/-- Any grid family `g` whose Fourier transforms are supported in the doubled shear ellipsoids
`‖(T a).symm (ξ - ξ₀ a)‖ ≤ 2` maps under parabolic dilation `P_dil.symm` to an `IsQuadSupported`
family at scale `δ_dil = ((R_dil * M)⁻¹)^2` and aperture `A₁ = max 1 (20 A + 100 m A^2)`. -/
private lemma modelQuad_dilated_supported {m s M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {A r_h r_v : ℝ} (hA : 1 ≤ A) (hrh : 0 < r_h) (hrv : 0 < r_v)
    (hrh_eq : r_h = 5 * Real.sqrt (m : ℝ) * A * (M : ℝ)⁻¹)
    (hrv_eq : r_v = (10 * A + 25 * (m : ℝ) * A ^ 2) * ((M : ℝ)⁻¹) ^ 2)
    {g : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hg_supp : ∀ a : Fin m → Fin (2 * M),
      ∀ ξ ∈ tsupport (𝓕 (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
        ‖(shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
          (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a)))‖ ≤ 2)
    {R_dil : ℝ} (hRdil_eq : R_dil = 1 + 10 * Real.sqrt (m : ℝ) * A)
    (hRdil_pos : 0 < R_dil)
    {g_dil : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hg_dil_eq : ∀ a : Fin m → Fin (2 * M),
      g_dil (R_dil⁻¹ • gridCenter m M a) =
        schwartzFreqAffine (hpParabolicRescCLE1 m s 0 hRdil_pos).symm 0 (g a)) :
    IsQuadSupported m s (((R_dil * (M : ℝ))⁻¹) ^ 2) (max 1 (20 * A + 100 * (m : ℝ) * A ^ 2))
      ((Finset.univ : Finset (Fin m → Fin (2 * M))).image
        (fun a ↦ R_dil⁻¹ • gridCenter m M a)) g_dil := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let P_dil := hpParabolicRescCLE1 m s 0 hRdil_pos
  let A₁ : ℝ := max 1 (20 * A + 100 * (m : ℝ) * A ^ 2)
  let δ_dil : ℝ := ((R_dil * (M : ℝ))⁻¹) ^ 2
  have hsqrt_δdil : Real.sqrt δ_dil = (R_dil * (M : ℝ))⁻¹ := Real.sqrt_sq (by positivity)
  intro c hc η hη
  rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
  rw [hg_dil_eq a, tsupport_fourier_schwartzFreqAffine] at hη
  rcases hη with ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [add_zero]
  have h2 := hg_supp a ξ hξ
  set c_a := gridCenter m M a
  set ξ₀_a := liftHoriz c_a (modelQuadPhase m s c_a)
  set u := hypersurfaceHorizProj ξ - c_a
  set v := ξ (Fin.last m) - modelQuadPhase m s c_a - ⟪modelQuadInvolution m s c_a, u⟫
  have hsym_eq : (shearEllipsoidCLE m s c_a hrh hrv).symm (ξ - ξ₀_a) =
      liftHoriz (r_h⁻¹ • u) (r_v⁻¹ * v) := by
    have hsub_h : hypersurfaceHorizProj (ξ - ξ₀_a) = u := by
      rw [map_sub]; dsimp [ξ₀_a, u]; rw [hypersurfaceHorizProj_liftHoriz]
    have hsub_v : (ξ - ξ₀_a) (Fin.last m) = ξ (Fin.last m) - modelQuadPhase m s c_a := by
      simp [ξ₀_a]
    rw [shearEllipsoidCLE_symm_apply, hsub_h, hsub_v]
  have hu_norm : ‖u‖ ≤ 2 * r_h := by
    have hsq : ‖r_h⁻¹ • u‖ ^ 2 ≤ 2 ^ 2 := by
      have h1 : ‖r_h⁻¹ • u‖ ^ 2 ≤
          ‖(shearEllipsoidCLE m s c_a hrh hrv).symm (ξ - ξ₀_a)‖ ^ 2 := by
        rw [hsym_eq, norm_sq_liftHoriz]; linarith [sq_nonneg (r_v⁻¹ * v)]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    have hle2 : ‖r_h⁻¹ • u‖ ≤ 2 := by nlinarith [norm_nonneg (r_h⁻¹ • u)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrh)] at hle2
    have hmul := mul_le_mul_of_nonneg_left hle2 hrh.le
    rw [← mul_assoc, mul_inv_cancel₀ hrh.ne', one_mul] at hmul; linarith
  have hv_abs : |v| ≤ 2 * r_v := by
    have hsq : (r_v⁻¹ * v) ^ 2 ≤ 2 ^ 2 := by
      have h1 : (r_v⁻¹ * v) ^ 2 ≤
          ‖(shearEllipsoidCLE m s c_a hrh hrv).symm (ξ - ξ₀_a)‖ ^ 2 := by
        rw [hsym_eq, norm_sq_liftHoriz]; linarith [sq_nonneg ‖r_h⁻¹ • u‖]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    have hle2 : |r_v⁻¹ * v| ≤ 2 := by
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (r_v⁻¹ * v)]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hrv)] at hle2
    have hmul := mul_le_mul_of_nonneg_left hle2 hrv.le
    rw [← mul_assoc, mul_inv_cancel₀ hrv.ne', one_mul] at hmul; linarith
  have hP_h : hypersurfaceHorizProj (P_dil.symm ξ) = R_dil⁻¹ • hypersurfaceHorizProj ξ := by
    dsimp [P_dil]; rw [parabolicRescaleCLE_symm_apply, hypersurfaceHorizProj_liftHoriz]
  have hP_v : (P_dil.symm ξ) (Fin.last m) -
        modelQuadPhase m s (hypersurfaceHorizProj (P_dil.symm ξ)) =
      (R_dil ^ 2)⁻¹ * (ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ)) := by
    have h0 : parabolicRescaleShift m s 0 = 0 := by
      change liftHoriz (0 : EuclideanSpace ℝ (Fin m)) (modelQuadPhase m s 0) = 0
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [modelQuadPhase_eq_half_inner]
      · simp
    simpa [P_dil, h0] using parabolicRescale_vertical_eq m s 0 hRdil_pos ξ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hP_h, mem_unitFreqCube_iff_abs_le]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hRdil_pos)]
    have hui : |u i| ≤ 2 * r_h :=
      (show |u i| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i).trans hu_norm
    have hci : |c_a i| ≤ 1 :=
      mem_unitFreqCube_iff_abs_le.mp (gridCenter_mem_unitFreqCube hM_pos a) i
    have hxi : |hypersurfaceHorizProj ξ i| ≤ R_dil := by
      have heq : hypersurfaceHorizProj ξ i = u i + c_a i := by dsimp [u]; simp
      have htri := (heq ▸ abs_add_le (u i) (c_a i))
      have hMinv_le1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
      have h2rh : 2 * r_h ≤ 10 * Real.sqrt (m : ℝ) * A := by
        rw [hrh_eq]
        have hnn : 0 ≤ 10 * Real.sqrt (m : ℝ) * A := by positivity
        nlinarith
      rw [hRdil_eq]; linarith
    calc R_dil⁻¹ * |hypersurfaceHorizProj ξ i| ≤ R_dil⁻¹ * R_dil :=
          mul_le_mul_of_nonneg_left hxi (by positivity)
      _ = 1 := inv_mul_cancel₀ hRdil_pos.ne'
  · rw [hP_h]
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hRdil_pos)]
    have hui : |hypersurfaceHorizProj ξ i - c_a i| ≤ 2 * r_h :=
      (show |u i| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i).trans hu_norm
    rw [hsqrt_δdil]
    have hA₁_h : 20 * Real.sqrt (m : ℝ) * A ≤ A₁ := by
      have hrt : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ)]
      have hle : 20 * Real.sqrt (m : ℝ) * A ≤ 20 * A + 100 * (m : ℝ) * A ^ 2 := by nlinarith
      exact hle.trans (le_max_right _ _)
    calc R_dil⁻¹ * |hypersurfaceHorizProj ξ i - c_a i|
        ≤ R_dil⁻¹ * (2 * r_h) := mul_le_mul_of_nonneg_left hui (by positivity)
      _ = (20 * Real.sqrt (m : ℝ) * A) * (R_dil * (M : ℝ))⁻¹ / 2 := by
          rw [hrh_eq]; field_simp [hRdil_pos.ne', hMr_pos.ne']; ring
      _ ≤ A₁ * (R_dil * (M : ℝ))⁻¹ / 2 := by
          have hnn : 0 ≤ (R_dil * (M : ℝ))⁻¹ / 2 := by positivity
          nlinarith
  · rw [hP_v, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hRdil_pos))]
    have hv_diff : ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ) =
        v - modelQuadPhase m s u := by
      dsimp [v, u]; rw [modelQuadPhase_taylor m s c_a (hypersurfaceHorizProj ξ)]; ring
    have hvert_orig : |ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ)| ≤
        A₁ * ((M : ℝ)⁻¹) ^ 2 := by
      rw [hv_diff]
      have htri : |v - modelQuadPhase m s u| ≤ |v| + |modelQuadPhase m s u| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le v (-modelQuadPhase m s u)
      have hq : |modelQuadPhase m s u| ≤ (1 / 2 : ℝ) * (2 * r_h) ^ 2 :=
        (abs_modelQuadPhase_le m s u).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (by norm_num))
      have h2rh2 : (1 / 2 : ℝ) * (2 * r_h) ^ 2 = 50 * (m : ℝ) * A ^ 2 * ((M : ℝ)⁻¹) ^ 2 := by
        rw [hrh_eq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      have hA₁_v : 20 * A + 100 * (m : ℝ) * A ^ 2 ≤ A₁ := le_max_right _ _
      have hsum_eq : 2 * r_v + (1 / 2 : ℝ) * (2 * r_h) ^ 2 =
          (20 * A + 100 * (m : ℝ) * A ^ 2) * ((M : ℝ)⁻¹) ^ 2 := by
        rw [h2rh2, hrv_eq]; ring
      have hM2_nn : 0 ≤ ((M : ℝ)⁻¹) ^ 2 := sq_nonneg _
      nlinarith
    calc (R_dil ^ 2)⁻¹ * |ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ)|
        ≤ (R_dil ^ 2)⁻¹ * (A₁ * ((M : ℝ)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hvert_orig (by positivity)
      _ = A₁ * δ_dil := by dsimp [δ_dil]; field_simp [hRdil_pos.ne', hMr_pos.ne']

/-- Every level-`M` grid piece `gridPiece m M` of an `IsQuadSupported` family at scale `δ` with
`√δ ≤ 2 * M⁻¹` has Fourier support inside the unit shear ellipsoid `‖(T a).symm (ξ - ξ₀ a)‖ ≤ 1`. -/
private lemma modelQuad_gridPiece_shear_supported {m s M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {δ A r_h r_v : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hrh : 0 < r_h) (hrv : 0 < r_v)
    (hsqrt_le : Real.sqrt δ ≤ 2 * (M : ℝ)⁻¹)
    (hrh_eq : r_h = 5 * Real.sqrt (m : ℝ) * A * (M : ℝ)⁻¹)
    (hrv_eq : r_v = (10 * A + 25 * (m : ℝ) * A ^ 2) * ((M : ℝ)⁻¹) ^ 2)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f) (a : Fin m → Fin (2 * M))
    (ξ : EuclideanSpace ℝ (Fin (m + 1)))
    (hξ : ξ ∈ tsupport (𝓕 (gridPiece m M (by omega : 0 < M) (A * Real.sqrt δ) 𝓢 f a :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ))) :
    ‖(shearEllipsoidCLE m s (gridCenter m M a) hrh hrv).symm
      (ξ - liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a)))‖ ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδ_le_4M2 : δ ≤ 4 * ((M : ℝ)⁻¹) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg δ) hsqrt_le 2
    rw [Real.sq_sqrt hδ.le, mul_pow] at hsq
    linarith
  set c_a := gridCenter m M a
  set ξ₀_a := liftHoriz c_a (modelQuadPhase m s c_a)
  have hcl : IsClosed {η : EuclideanSpace ℝ (Fin (m + 1)) |
      ‖(shearEllipsoidCLE m s c_a hrh hrv).symm (η - ξ₀_a)‖ ≤ 1} :=
    isClosed_le ((((shearEllipsoidCLE m s c_a hrh hrv).symm).continuous.comp
      (continuous_id.sub continuous_const)).norm) continuous_const
  refine hpTsupport_fourierSumSubset (gridBucket m M hM_pos (A * Real.sqrt δ) 𝓢 a) f hcl
    (fun c hc η hη ↦ ?_) hξ
  have hη_supp := hf c (Finset.mem_filter.mp hc).1 hη
  have hne : (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
    ⟨hypersurfaceHorizProj η, hη_supp.1⟩
  set x₀ := cubeAnchor m (A * Real.sqrt δ) c
  have hx₀_uc : x₀ ∈ unitFreqCube m := cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c
  have hx₀_cube : x₀ ∈ hypersurfaceCube c (A * Real.sqrt δ) := cubeAnchor_mem_cube hne
  have hidx : gridIdx m M hM_pos x₀ = a := (Finset.mem_filter.mp hc).2
  have hx₀_grid : x₀ ∈ hypersurfaceCube c_a (M : ℝ)⁻¹ := by
    have h := mem_gridCube_gridIdx hM_pos hx₀_uc
    rwa [hidx] at h
  set x := hypersurfaceHorizProj η
  have hxc : ∀ i : Fin m, |x i - c_a i| ≤ (5 / 2 : ℝ) * A * (M : ℝ)⁻¹ := fun i ↦ by
    have h1 := hη_supp.1.2 i
    have h2 := hx₀_cube i
    have h3 := hx₀_grid i
    have htri1 : |x i - x₀ i| ≤ |x i - c i| + |x₀ i - c i| := by
      have heq : x i - x₀ i = (x i - c i) + (-(x₀ i - c i)) := by ring
      rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have htri2 : |x i - c_a i| ≤ |x i - x₀ i| + |x₀ i - c_a i| := by
      have heq : x i - c_a i = (x i - x₀ i) + (x₀ i - c_a i) := by ring
      rw [heq]; exact abs_add_le _ _
    have hA_sqrt : A * Real.sqrt δ ≤ 2 * A * (M : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left hsqrt_le (by linarith)).trans_eq (by ring)
    have hMinv_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hMr_pos.le
    nlinarith
  set u := x - c_a
  have hu_norm : ‖u‖ ≤ r_h / 2 := by
    have hsq : ‖u‖ ^ 2 ≤ (r_h / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖u i‖ ^ 2
          ≤ ∑ _i : Fin m, ((5 / 2 : ℝ) * A * (M : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxc i) 2
        _ = (m : ℝ) * ((5 / 2 : ℝ) * A * (M : ℝ)⁻¹) ^ 2 := by simp
        _ = (r_h / 2) ^ 2 := by
            simp only [hrh_eq, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    nlinarith [norm_nonneg u, (by positivity : 0 ≤ r_h / 2)]
  set v := η (Fin.last m) - modelQuadPhase m s c_a - ⟪modelQuadInvolution m s c_a, u⟫
  have hv_abs : |v| ≤ r_v / 2 := by
    have hv_eq : v = (η (Fin.last m) - modelQuadPhase m s x) + modelQuadPhase m s u := by
      dsimp [v, u]; rw [modelQuadPhase_taylor m s c_a x]; ring
    rw [hv_eq]
    have htri := abs_add_le (η (Fin.last m) - modelQuadPhase m s x) (modelQuadPhase m s u)
    have hvert : |η (Fin.last m) - modelQuadPhase m s x| ≤ 4 * A * ((M : ℝ)⁻¹) ^ 2 :=
      hη_supp.2.trans ((mul_le_mul_of_nonneg_left hδ_le_4M2 (by linarith)).trans_eq (by ring))
    have hquad : |modelQuadPhase m s u| ≤ (1 / 2 : ℝ) * (r_h / 2) ^ 2 :=
      (abs_modelQuadPhase_le m s u).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (by norm_num))
    have hrh2 : (1 / 2 : ℝ) * (r_h / 2) ^ 2 =
        (25 / 8 : ℝ) * (m : ℝ) * A ^ 2 * ((M : ℝ)⁻¹) ^ 2 := by
      simp only [hrh_eq, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hM2_nn : 0 ≤ ((M : ℝ)⁻¹) ^ 2 := sq_nonneg _
    have hmA2_nn : 0 ≤ (m : ℝ) * A ^ 2 * ((M : ℝ)⁻¹) ^ 2 := by positivity
    have hA_M2_nn : 0 ≤ A * ((M : ℝ)⁻¹) ^ 2 := by positivity
    rw [hrv_eq]
    linarith
  have hsym_eq : (shearEllipsoidCLE m s c_a hrh hrv).symm (η - ξ₀_a) =
      liftHoriz (r_h⁻¹ • u) (r_v⁻¹ * v) := by
    have hsub_h : hypersurfaceHorizProj (η - ξ₀_a) = u := by
      rw [map_sub]; dsimp [ξ₀_a, u, x]; rw [hypersurfaceHorizProj_liftHoriz]
    have hsub_v : (η - ξ₀_a) (Fin.last m) = η (Fin.last m) - modelQuadPhase m s c_a := by
      simp [ξ₀_a]
    rw [shearEllipsoidCLE_symm_apply, hsub_h, hsub_v]
  change ‖(shearEllipsoidCLE m s c_a hrh hrv).symm (η - ξ₀_a)‖ ≤ 1
  rw [hsym_eq]
  calc ‖liftHoriz (r_h⁻¹ • u) (r_v⁻¹ * v)‖
      ≤ ‖r_h⁻¹ • u‖ + |r_v⁻¹ * v| := norm_liftHoriz_le _ _
    _ = r_h⁻¹ * ‖u‖ + r_v⁻¹ * |v| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrh),
          abs_mul, abs_of_pos (inv_pos.mpr hrv)]
    _ ≤ r_h⁻¹ * (r_h / 2) + r_v⁻¹ * (r_v / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hu_norm (by positivity))
          (mul_le_mul_of_nonneg_left hv_abs (by positivity))
    _ = 1 := by field_simp [hrh.ne', hrv.ne']; ring

/-- **Interpolation to the full range `2 ≤ p ≤ 2(m + 2)/m`**: using `modelQuad_decoupling_crit`
at `p₁ = 2(m + 2)/m`, full level-`⌈(√δ)⁻¹⌉₊` grid decomposition, `shearEllipsoidCLE`, and
`decoupling_interpolate_ellp_lp`, establishes `ModelQuadDecouplingDim m` assuming
`ModelQuadDecouplingDim d` for all `1 ≤ d < m`. -/
theorem modelQuad_decoupling_of_crit {m : ℕ} (hm : 1 ≤ m)
    (hdim : ∀ d : ℕ, 1 ≤ d → d < m → ModelQuadDecouplingDim d) :
    ModelQuadDecouplingDim m := by
  classical
  intro ε p A hε hp2 hpp₁ hA
  let p₁ : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by linarith
  have hp₁_ge2 : 2 ≤ p₁ := by dsimp [p₁]; rw [le_div_iff₀ hm_pos]; linarith
  have hp₁_pos : 0 < p₁ := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h12p₁_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p₁ := by
    have : 1 / p₁ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp₁_ge2
    linarith
  let R_dil : ℝ := 1 + 10 * Real.sqrt (m : ℝ) * A
  have hRdil_ge1 : 1 ≤ R_dil := by
    dsimp [R_dil]; linarith [show 0 ≤ 10 * Real.sqrt (m : ℝ) * A by positivity]
  have hRdil_pos : 0 < R_dil := by linarith
  let A₁ : ℝ := max 1 (20 * A + 100 * (m : ℝ) * A ^ 2)
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left _ _
  obtain ⟨C_crit, hCcrit_pos, hcrit⟩ := modelQuad_decoupling_crit hm hdim hε hA₁_ge1
  obtain ⟨C_int, hCint_pos, hint⟩ := decoupling_interpolate_ellp_lp (m + 1)
  let B_ov : ℕ := (2 * ⌈20 * Real.sqrt (m : ℝ) * A⌉₊ + 1) ^ m
  let B_buck : ℕ := ⌈A + 2⌉₊ ^ m
  have hBbuck_ge1 : 1 ≤ B_buck := by
    dsimp [B_buck]
    exact one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne')
  let D₁_pref : ℝ := C_crit * (4 * R_dil ^ 2) ^ ε * R_dil ^ ((m : ℝ) * (1 / 2 - 1 / p₁))
  let C_tot : ℝ := C_int * (B_ov : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁_pref *
    (4 : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) * (B_buck : ℝ)
  have hCtot_pos : 0 < C_tot := by
    have hBov_pos : 0 < B_ov := pow_pos (by omega) m
    have hmax_pos : 0 < max 1 D₁_pref := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hBbuck_pos : (0 : ℝ) < (B_buck : ℝ) := by exact_mod_cast (by omega : 0 < B_buck)
    dsimp [C_tot]; positivity
  refine ⟨C_tot, hCtot_pos, fun s δ hδ hδ1 𝓢 hpack f hf ↦ ?_⟩
  let M : ℕ := ⌈(Real.sqrt δ)⁻¹⌉₊
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrt_le1 : Real.sqrt δ ≤ 1 := by
    calc Real.sqrt δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hδ1
      _ = 1 := Real.sqrt_one
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (inv_pos.mpr hsqrt_pos)).ne'
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMr_ge_inv : (Real.sqrt δ)⁻¹ ≤ (M : ℝ) := Nat.le_ceil _
  have hMr_le_2inv : (M : ℝ) ≤ 2 * (Real.sqrt δ)⁻¹ := by
    have h1 : (M : ℝ) < (Real.sqrt δ)⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hsqrt_pos.le)
    have h2 : (1 : ℝ) ≤ (Real.sqrt δ)⁻¹ := (one_le_inv₀ hsqrt_pos).mpr hsqrt_le1
    linarith
  have hMinv_le_sqrt : (M : ℝ)⁻¹ ≤ Real.sqrt δ :=
    (inv_anti₀ (inv_pos.mpr hsqrt_pos) hMr_ge_inv).trans_eq (inv_inv _)
  have hsqrt_le_2Minv : Real.sqrt δ ≤ 2 * (M : ℝ)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hMr_le_2inv hsqrt_pos.le
    rw [← mul_assoc, mul_comm (Real.sqrt δ) 2, mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne',
      mul_one] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hMr_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hMr_pos.ne', mul_one] at hmul2
  have hδ_le_4M2 : δ ≤ 4 * ((M : ℝ)⁻¹) ^ 2 := by
    have hsq := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2Minv 2
    rw [Real.sq_sqrt hδ.le, mul_pow] at hsq
    linarith
  let r_h : ℝ := 5 * Real.sqrt (m : ℝ) * A * (M : ℝ)⁻¹
  let r_v : ℝ := (10 * A + 25 * (m : ℝ) * A ^ 2) * ((M : ℝ)⁻¹) ^ 2
  have hrh_pos : 0 < r_h := by dsimp [r_h]; positivity
  have hrv_pos : 0 < r_v := by dsimp [r_v]; positivity
  let s_grid : Finset (Fin m → Fin (2 * M)) := Finset.univ
  have hcard_grid : s_grid.card = (2 * M) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let T : (Fin m → Fin (2 * M)) →
      EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fun a ↦ shearEllipsoidCLE m s (gridCenter m M a) hrh_pos hrv_pos
  let ξ₀ : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun a ↦ liftHoriz (gridCenter m M a) (modelQuadPhase m s (gridCenter m M a))
  let gM := gridPiece m M hM_pos (A * Real.sqrt δ) 𝓢 f
  have hov : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ∃ t ⊆ s_grid, t.card ≤ B_ov ∧
      ∀ a ∈ s_grid, ‖(T a).symm (ξ - ξ₀ a)‖ ≤ 2 → a ∈ t :=
    fun ξ ↦ modelQuad_shear_overlap hM_ge1 hrh_pos hrv_pos rfl ξ
  let D₁ : ℝ := max 1 D₁_pref * δ ^ (-ε)
  have hD₁_pos : 0 < D₁ := by
    have hmax : 0 < max 1 D₁_pref := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [D₁]; positivity
  have hD₁_ge1 : 1 ≤ D₁ := by
    have hmax : 1 ≤ max 1 D₁_pref := le_max_left _ _
    have hδε : 1 ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ.le]
      exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hδ.le hδ1 hε.le)
    dsimp [D₁]; nlinarith
  have hdec_p₁ : ∀ g : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
      (∀ a ∈ s_grid, ∀ ξ ∈ tsupport (𝓕 (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
        ‖(T a).symm (ξ - ξ₀ a)‖ ≤ 2) →
      (∫⁻ x, ‖∑ a ∈ s_grid, (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) ≤
        ENNReal.ofReal (D₁ * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁)) *
          (∑ a ∈ s_grid, ∫⁻ x, ‖(g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁) ^
            (1 / p₁) := by
    intro g hg_supp
    let P_dil : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      hpParabolicRescCLE1 m s 0 hRdil_pos
    let centerMap : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin m) :=
      fun a ↦ R_dil⁻¹ • gridCenter m M a
    let δ_dil : ℝ := ((R_dil * (M : ℝ))⁻¹) ^ 2
    have hδdil_pos : 0 < δ_dil := by dsimp [δ_dil]; positivity
    have hδdil_le1 : δ_dil ≤ 1 := by
      have hge1 : 1 ≤ R_dil * (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
        nlinarith
      have hinv1 : (R_dil * (M : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      dsimp [δ_dil]; nlinarith [inv_nonneg.mpr (mul_pos hRdil_pos hMr_pos).le]
    let 𝓢_dil : Finset (EuclideanSpace ℝ (Fin m)) := s_grid.image centerMap
    obtain ⟨hcmap_inj, hpack_dil⟩ := modelQuad_dilated_packing (m := m) hM_ge1 hRdil_ge1
    let g_dil : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun c ↦ if h : ∃ a : Fin m → Fin (2 * M), centerMap a = c then
        schwartzFreqAffine P_dil.symm 0 (g (Classical.choose h)) else 0
    have hg_dil_eq : ∀ a : Fin m → Fin (2 * M),
        g_dil (centerMap a) = schwartzFreqAffine P_dil.symm 0 (g a) := fun a ↦ by
      change (if h : ∃ b : Fin m → Fin (2 * M), centerMap b = centerMap a then
        schwartzFreqAffine P_dil.symm 0 (g (Classical.choose h)) else 0) = _
      split_ifs with h
      · rw [hcmap_inj (Classical.choose_spec h)]
      · exact absurd ⟨a, rfl⟩ h
    have hsupp_dil : IsQuadSupported m s δ_dil A₁ 𝓢_dil g_dil :=
      modelQuad_dilated_supported hm hM_ge1 hA hrh_pos hrv_pos rfl rfl
        (fun a ξ hξ ↦ hg_supp a (Finset.mem_univ a) ξ hξ) rfl hRdil_pos hg_dil_eq
    have hcrit_app := hcrit s δ_dil hδdil_pos hδdil_le1 𝓢_dil hpack_dil g_dil hsupp_dil
    have hconst_le : C_crit * δ_dil ^ (-ε) * δ_dil ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p₁))) ≤
        D₁ * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁) := by
      have hδdil_ge : δ / (4 * R_dil ^ 2) ≤ δ_dil := by
        dsimp [δ_dil]
        rw [div_le_iff₀ (by positivity : 0 < 4 * R_dil ^ 2)]
        calc δ ≤ 4 * ((M : ℝ)⁻¹) ^ 2 := hδ_le_4M2
          _ = ((R_dil * (M : ℝ))⁻¹) ^ 2 * (4 * R_dil ^ 2) := by
              field_simp [hRdil_pos.ne', hMr_pos.ne']
      have h1 : δ_dil ^ (-ε) ≤ (4 * R_dil ^ 2) ^ ε * δ ^ (-ε) := by
        rw [Real.rpow_neg hδdil_pos.le, Real.rpow_neg hδ.le]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity : 0 < δ / (4 * R_dil ^ 2)) ε)
          (Real.rpow_le_rpow (by positivity) hδdil_ge hε.le)
        rw [Real.div_rpow hδ.le (by positivity), inv_div, div_eq_mul_inv] at hinv
        exact hinv
      have h2 : δ_dil ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p₁))) ≤
          R_dil ^ ((m : ℝ) * (1 / 2 - 1 / p₁)) * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁) := by
        have hδdil_eq : δ_dil ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p₁))) =
            (R_dil * (M : ℝ)) ^ ((m : ℝ) * (1 / 2 - 1 / p₁)) := by
          dsimp [δ_dil]
          rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
            ← Real.rpow_natCast (R_dil * (M : ℝ)) 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hδdil_eq, Real.mul_rpow hRdil_pos.le hMr_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hM_le_2M : (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p₁)) ≤
            ((2 * (M : ℝ)) ^ m) ^ ((1 : ℝ) / 2 - 1 / p₁) := by
          rw [← Real.rpow_natCast (2 * (M : ℝ)) m, ← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow hMr_pos.le (by linarith) (by positivity)
        rw [hcard_grid]
        simpa [Nat.cast_pow, Nat.cast_mul] using hM_le_2M
      have hpref_le : D₁_pref ≤ max 1 D₁_pref := le_max_right _ _
      calc C_crit * δ_dil ^ (-ε) * δ_dil ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p₁)))
          ≤ C_crit * ((4 * R_dil ^ 2) ^ ε * δ ^ (-ε)) *
              (R_dil ^ ((m : ℝ) * (1 / 2 - 1 / p₁)) *
                (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCcrit_pos.le) h2
              (by positivity) (by positivity)
        _ = D₁_pref * δ ^ (-ε) * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁) := by
            dsimp [D₁_pref]; ring
        _ ≤ D₁ * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁) := by
            dsimp [D₁]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpref_le (by positivity)) (by positivity)
    have hcrit_grid : (∫⁻ x, ‖∑ a ∈ s_grid,
          (schwartzFreqAffine P_dil.symm 0 (g a) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁) ^
            (1 / p₁) ≤
        ENNReal.ofReal (D₁ * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁)) *
          (∑ a ∈ s_grid, ∫⁻ x, ‖(schwartzFreqAffine P_dil.symm 0 (g a) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) := by
      have hsum_img : ∀ x, ∑ c ∈ 𝓢_dil, (g_dil c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
          ∑ a ∈ s_grid,
            (schwartzFreqAffine P_dil.symm 0 (g a) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := by
        intro x
        rw [Finset.sum_image (fun a _ b _ hab ↦ hcmap_inj hab)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hg_dil_eq a]
      have hrhs_img : ∑ c ∈ 𝓢_dil,
            ∫⁻ x, ‖(g_dil c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ =
          ∑ a ∈ s_grid, ∫⁻ x, ‖(schwartzFreqAffine P_dil.symm 0 (g a) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hcmap_inj hab)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hg_dil_eq a]
      have hlhs_img : ∫⁻ x, ‖∑ c ∈ 𝓢_dil,
            (g_dil c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ =
          ∫⁻ x, ‖∑ a ∈ s_grid, (schwartzFreqAffine P_dil.symm 0 (g a) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ :=
        lintegral_congr fun x ↦ by rw [hsum_img x]
      rw [hlhs_img, hrhs_img] at hcrit_app
      exact hcrit_app.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst_le) _)
    have hp₁_ne0 : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁_pos).ne'
    have hp₁_ne_top : ENNReal.ofReal p₁ ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    have htoReal : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁_pos.le
    have hconv_sum : ∀ h : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        eLpNorm (∑ a ∈ s_grid, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
          (ENNReal.ofReal p₁) volume =
        (∫⁻ x, ‖∑ a ∈ s_grid, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁) ^ (1 / p₁) := by
      intro h
      have hfun : (∑ a ∈ s_grid, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
          ((∑ a ∈ s_grid, h a : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext x; simp
      rw [hfun, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁_ne0 hp₁_ne_top
        (∑ a ∈ s_grid, h a).continuous.aestronglyMeasurable, htoReal]
      congr 1
      exact lintegral_congr fun x ↦ by simp
    have hconv_term : ∀ (f₀ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        eLpNorm (f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p₁) volume ^ p₁ =
          ∫⁻ x, ‖(f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ := by
      intro f₀
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁_ne0 hp₁_ne_top
        f₀.continuous.aestronglyMeasurable, htoReal, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one]
    have hiff := decoupling_schwartzFreqAffine_iff P_dil.symm 0 (ENNReal.ofReal p₁) hp₁_pos
      (ENNReal.ofReal (D₁ * (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p₁))) s_grid g
    rw [hconv_sum (fun a ↦ schwartzFreqAffine P_dil.symm 0 (g a)), hconv_sum g] at hiff
    have hr1 : ∑ c ∈ s_grid, eLpNorm (schwartzFreqAffine P_dil.symm 0 (g c) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p₁) volume ^ p₁ =
        ∑ c ∈ s_grid, ∫⁻ x, ‖(schwartzFreqAffine P_dil.symm 0 (g c) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ :=
      Finset.sum_congr rfl fun c _ ↦ hconv_term _
    have hr2 : ∑ c ∈ s_grid, eLpNorm (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p₁) volume ^ p₁ =
        ∑ c ∈ s_grid, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p₁ :=
      Finset.sum_congr rfl fun c _ ↦ hconv_term _
    rw [hr1, hr2] at hiff
    exact hiff.mp hcrit_grid
  have hsupp_gM : ∀ a ∈ s_grid, ∀ ξ ∈ tsupport (𝓕 (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
      ‖(T a).symm (ξ - ξ₀ a)‖ ≤ 1 :=
    fun a _ ξ hξ ↦ modelQuad_gridPiece_shear_supported hm hM_ge1 hδ hA hrh_pos hrv_pos
      hsqrt_le_2Minv rfl rfl hf a ξ hξ
  have hint_res := hint hp2 hpp₁ hD₁_pos B_ov s_grid T ξ₀ hov hdec_p₁ gM hsupp_gM
  have hbuck_le : ∀ a : Fin m → Fin (2 * M),
      ∫⁻ x, ‖(gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal ((B_buck : ℝ) ^ p) *
          ∑ c ∈ gridBucket m M hM_pos (A * Real.sqrt δ) 𝓢 a,
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
    intro a
    let B := gridBucket m M hM_pos (A * Real.sqrt δ) 𝓢 a
    let B₀ := B.filter fun c ↦ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty
    have hzero : ∀ c ∈ B, c ∉ B₀ → f c = 0 := fun c hc hnot ↦ by
      have hempty : ¬ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
        fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hc, hne⟩)
      have hF0 : 𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) = 0 := by
        ext ξ
        refine image_eq_zero_of_notMem_tsupport fun hξ ↦ hempty ?_
        exact ⟨hypersurfaceHorizProj ξ, (hf c (Finset.mem_filter.mp hc).1 hξ).1⟩
      have hsch0 : 𝓕 (f c) = 0 := by ext ξ; rw [SchwartzMap.fourier_coe, hF0]; rfl
      have hinv := congrArg 𝓕⁻ hsch0
      simpa using hinv
    have hsum_eq : ∀ x, (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ c ∈ B₀, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
      have hcoe : (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
          ∑ c ∈ B, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := by
        change (∑ c ∈ B, f c : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) x = _
        simp
      rw [hcoe]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ by
        rw [hzero c hc hnot]; rfl).symm
    have hcard_B₀ : B₀.card ≤ B_buck := by
      have hA12 : A + 1 + 1 = A + 2 := by ring
      dsimp [B_buck]; rw [← hA12]
      refine hpack.overlap_card_le (by linarith : 0 ≤ A + 1) (gridCenter m M a)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun c hc ↦ ?_
      rcases Finset.mem_filter.mp hc with ⟨hcB, hne⟩
      have hx₀_uc := cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c
      have hx₀_c := cubeAnchor_mem_cube hne
      have hx₀_grid : cubeAnchor m (A * Real.sqrt δ) c ∈
          hypersurfaceCube (gridCenter m M a) (M : ℝ)⁻¹ :=
        (Finset.mem_filter.mp hcB).2 ▸ mem_gridCube_gridIdx hM_pos hx₀_uc
      intro i
      have h1 := hx₀_c i
      have h2 := hx₀_grid i
      have htri : |gridCenter m M a i - c i| ≤
          |cubeAnchor m (A * Real.sqrt δ) c i - gridCenter m M a i| +
            |cubeAnchor m (A * Real.sqrt δ) c i - c i| := by
        have heq : gridCenter m M a i - c i =
            -(cubeAnchor m (A * Real.sqrt δ) c i - gridCenter m M a i) +
              (cubeAnchor m (A * Real.sqrt δ) c i - c i) := by ring
        rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith
    have h1 := ennreal_lintegral_sum_rpow_le (p := p) B₀ (by linarith) f
    calc ∫⁻ x, ‖(gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
        = ∫⁻ x, ‖∑ c ∈ B₀, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          lintegral_congr fun x ↦ by rw [hsum_eq x]
      _ ≤ ENNReal.ofReal ((B₀.card : ℝ) ^ (p - 1)) *
            ∑ c ∈ B₀, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := h1
      _ ≤ ENNReal.ofReal ((B_buck : ℝ) ^ p) *
            ∑ c ∈ B, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          have hBr : (1 : ℝ) ≤ (B_buck : ℝ) := by exact_mod_cast hBbuck_ge1
          have hcr : (B₀.card : ℝ) ≤ (B_buck : ℝ) := by exact_mod_cast hcard_B₀
          calc (B₀.card : ℝ) ^ (p - 1) ≤ (B_buck : ℝ) ^ (p - 1) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hcr (by linarith)
            _ ≤ (B_buck : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hBr (by linarith)
  have hsum_gM_eq : ∀ x, ∑ a ∈ s_grid, (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
      ∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
    have h := congrArg (fun F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) ↦ F x)
      (sum_gridPiece hM_pos (A * Real.sqrt δ) 𝓢 f)
    simpa [s_grid, gM] using h
  have hrhs_buck : (∑ a ∈ s_grid, ∫⁻ x, ‖(gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
        (1 / p) ≤
      ENNReal.ofReal (B_buck : ℝ) *
        (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    have hsum_le : ∑ a ∈ s_grid, ∫⁻ x, ‖(gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal ((B_buck : ℝ) ^ p) *
          ∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
      calc _ ≤ ∑ a ∈ s_grid, ENNReal.ofReal ((B_buck : ℝ) ^ p) *
              ∑ c ∈ gridBucket m M hM_pos (A * Real.sqrt δ) 𝓢 a,
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
            Finset.sum_le_sum fun a _ ↦ hbuck_le a
        _ = ENNReal.ofReal ((B_buck : ℝ) ^ p) *
              ∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            rw [← Finset.mul_sum]; congr 1
            exact sum_gridBucket_add hM_pos (A * Real.sqrt δ) 𝓢 _
    have hr := ENNReal.rpow_le_rpow hsum_le (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    exact hr
  have hcard_upper : (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) ≤
      (4 : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) := by
    have hcard_le : (s_grid.card : ℝ) ≤ (4 * (Real.sqrt δ)⁻¹) ^ m := by
      rw [hcard_grid]; push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    calc (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)
        ≤ ((4 * (Real.sqrt δ)⁻¹) ^ m) ^ ((1 : ℝ) / 2 - 1 / p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le h12p_nn
      _ = (4 : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
            ((Real.sqrt δ)⁻¹) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
          rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (4 : ℝ) m, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (Real.sqrt δ)⁻¹ m, ← Real.rpow_mul (by positivity)]
      _ = (4 : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le, ← Real.rpow_mul hδ.le]
          congr 1; ring
  have hlhs_eq : ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
      ∫⁻ x, ‖∑ a ∈ s_grid, (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
    lintegral_congr fun x ↦ by rw [hsum_gM_eq x]
  rw [hlhs_eq]
  calc (∫⁻ x, ‖∑ a ∈ s_grid, (gM a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal (C_int * (B_ov : ℝ) ^ ((1 : ℝ) / 2) * max 1 D₁ *
            (s_grid.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
          (ENNReal.ofReal (B_buck : ℝ) *
            (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
        hint_res.trans (mul_le_mul_right hrhs_buck _)
    _ ≤ ENNReal.ofReal (C_tot * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
          (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [max_eq_right hD₁_ge1]
        have h1 := mul_le_mul_of_nonneg_left hcard_upper
          (by positivity : 0 ≤ C_int * (B_ov : ℝ) ^ ((1 : ℝ) / 2) * D₁)
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg B_buck)
        refine h2.trans_eq ?_
        dsimp [C_tot, D₁]; ring

/-- **Bourgain–Demeter `ℓ^p(L^p)` decoupling for all nondegenerate model quadratic hypersurfaces**
`modelQuadPhase m s` in every dimension `m ≥ 1` and for every `2 ≤ p ≤ 2(m + 2)/m`. -/
theorem bourgainDemeter_modelQuadratic_lp : ∀ {m : ℕ}, 1 ≤ m → ModelQuadDecouplingDim m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    exact modelQuad_decoupling_of_crit hm fun d hd hdm ↦ ih d hdm hd

end ModelDecoupling

end MeasureTheory
