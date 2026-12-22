module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.TubeDiscretization
public import PaperLib.Analysis.HarmonicAnalysis.PolynomialWeight

/-!
# Single-Step Multilinear Ball Inflation

This module establishes the single-step multilinear ball-inflation inequality
`ball_inflation_step` for the model nondegenerate quadratic hypersurface `modelQuadPhase m s` at
the critical decoupling exponent `p = 2(m + 2)/m`, elevating `hardBallMultiPow` from spatial scale
`M = levelScale K lvl` to `M^2 = levelScale K (lvl + 1)`.

## Main declarations

* `MeasureTheory.ball_inflation_step`: single-step multilinear ball-inflation inequality at the
  critical exponent `p = 2(m + 2)/m`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section BallInflationStep

/-- Pointwise-in-`z₀` multilinear Kakeya + `(2, p)` Hölder core of one ball-inflation step at
dyadic level `lvl` (`M = levelScale K lvl`, `R₂ = (M * M : ℕ)`). -/
private lemma ball_inflation_z0_sum_le {m s K lvl N₁ N₃ : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hN₁_gt : (m : ℝ) < (N₁ : ℝ) / (m : ℝ)) (hN₃_gt : (1 : ℝ) < (N₃ : ℝ))
    (hN_gt : ((m + 1 : ℕ) : ℝ) < ((N₁ + N₃ : ℕ) : ℝ))
    {ν ε_mk δ A C_aniso C_mk : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A)
    (hCan : 0 < C_aniso) (hCmk : 0 < C_mk)
    (hscale : 2 * A * Real.sqrt δ ≤ (levelScale K lvl : ℝ)⁻¹)
    (haniso : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      ∀ (n ξ₀ x₀ : EuclideanSpace ℝ (Fin (m + 1))), ‖n‖ = 1 →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
        ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ modelQuadPlateConst m A 3 * ρ ∧
        |⟪ξ - ξ₀, n⟫| ≤ modelQuadPlateConst m A 3 * ρ ^ 2) →
      (ρ ^ (m + 1) / hpPolyWtMass14 (m + 1) (2 * ((N₁ + N₃ : ℕ) : ℝ))) *
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            ‖f x‖ ^ 2 * hpPolyWt10 (2 * ((N₁ + N₃ : ℕ) : ℝ)) ρ⁻¹ x₀ x ≤
        C_aniso * ρ ^ (m + 2) *
          ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖f z‖ ^ 2 * tubeWeight ((N₁ + N₃ : ℕ) : ℝ) ρ n x₀ z)
    (hmk : ∀ (S : ℕ), 1 ≤ S →
      ∀ {ι : Fin (m + 1) → Type} (T : ∀ j, Finset (ι j))
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (m + 1)))
        (w : ∀ j, ι j → ℝ),
        (∀ j, ∀ p ∈ T j, 0 ≤ w j p) →
        (∀ j, ∀ p ∈ T j, ‖v j p‖ = 1) →
        (∀ (p : ∀ j, ι j), (∀ j, p j ∈ T j) →
          ν ≤ |(Matrix.of fun i j ↦ v j (p j) i).det|) →
        ∑ k : Fin (m + 1) → Fin S,
          (∏ j : Fin (m + 1),
            ∑ p ∈ T j, hitsIndicator (Real.sqrt (m : ℝ)) (a j p) (v j p)
              (fun i ↦ (k i : ℤ)) (w j p)) ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ≤
          C_mk * (S : ℝ) ^ ε_mk *
            ∏ j : Fin (m + 1),
              (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)))
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (αc : Fin (m + 1) → (Fin m → Fin (2 * K)))
    (htrans : ∀ θ : Fin (m + 1) → (Fin m → Fin (2 * levelScale K lvl)),
      (∀ j, θ j ∈ levelChildren m K lvl (αc j)) →
      ν ≤ |(Matrix.of fun i j ↦
        modelQuadNormal m s (gridCenter m (levelScale K lvl) (θ j)) i).det|)
    (z₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    let M : ℕ := levelScale K lvl
    let hM : 0 < M := levelScale_pos hK lvl
    let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
    let γ : ℝ := p / (2 * ((m + 1 : ℕ) : ℝ))
    let r : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1)
    let α : ℝ := ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))
    let R₂ : ℝ := ((M * M : ℕ) : ℝ)
    let g := fun θ ↦ (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    let C_t : ℝ :=
      2 ^ (2 * ((N₁ + N₃ : ℕ) : ℝ)) * hpPolyWtMass14 (m + 1) (2 * ((N₁ + N₃ : ℕ) : ℝ)) *
        C_aniso * ((1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) *
          (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (N₃ : ℝ))
    let M_h1 : ℝ := (1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) * hpPolyWtMass14 m (N₁ : ℝ)
    let M_hm : ℝ := (1 + Real.sqrt (m : ℝ)) ^ ((N₁ : ℝ) / (m : ℝ)) *
      hpPolyWtMass14 m ((N₁ : ℝ) / (m : ℝ))
    let C_z0 : ℝ :=
      C_t ^ (((m + 1 : ℕ) : ℝ) * γ) * M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) *
        M_hm ^ (m + 1) * C_mk *
        hpPolyWtMass14 1 (N₃ : ℝ) ^ ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ))
    ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
        ∑ k : Fin (m + 1) → Fin M,
          (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
            ballL2Avg (M : ℝ)
              (z₀ + (M : ℝ)⁻¹⁻¹ • WithLp.toLp 2 (fun i : Fin (m + 1) ↦ ((k i : ℕ) : ℝ)) + v j)
              (g θ)) ^ γ ≤
      ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
        (∏ j : Fin (m + 1), ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
          ∑ θ ∈ levelChildren m K lvl (αc j),
            ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^
          (γ / 2) *
        (∏ j : Fin (m + 1), ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
          ∑ θ ∈ levelChildren m K lvl (αc j),
            ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^
          (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
  intro M hM p γ r α R₂ g C_t M_h1 M_hm C_z0
  set ρ : ℝ := (M : ℝ)⁻¹
  set β : ℝ := (m : ℝ) / (2 * ((m : ℝ) + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hρ : 0 < ρ := inv_pos.mpr hM_pos
  have hR₂_eq : ρ⁻¹ ^ 2 = R₂ := by dsimp [ρ, R₂]; rw [inv_inv]; push_cast; ring
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hr_ge1 : 1 ≤ r := by
    dsimp [r]; rw [le_div_iff₀ (by positivity)]; linarith
  have hr_pos : 0 < r := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have hγ_eq_rm : γ = r / (m : ℝ) := by
    dsimp [γ, r, p]; push_cast
    field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  have h1m_eq : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) = (1 : ℝ) / (m : ℝ) := by
    push_cast; ring_nf
  have hN₁_gt_m : (m : ℝ) < (N₁ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hN₁_gt hm_pos
    rw [div_mul_cancel₀ _ hm_pos.ne'] at h1
    nlinarith
  have hMh1_pos : 0 < M_h1 := mul_pos (by positivity) (hpPolyWtMass14_pos hN₁_gt_m)
  have hMhm_pos : 0 < M_hm := mul_pos (by positivity) (hpPolyWtMass14_pos hN₁_gt)
  have hCt_pos : 0 < C_t := by
    have h2N : ((m + 1 : ℕ) : ℝ) < 2 * ((N₁ + N₃ : ℕ) : ℝ) := by linarith
    have := hpPolyWtMass14_pos h2N
    dsimp [C_t]; positivity
  have hpm1_pos : 0 < hpPolyWtMass14 1 (N₃ : ℝ) := hpPolyWtMass14_pos (by exact_mod_cast hN₃_gt)
  -- Shorthands for tube normals, floor indices, and shifted cells.
  let nOf : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun θ ↦ modelQuadNormal m s (gridCenter m M θ)
  let hnOf : ∀ θ, ‖nOf θ‖ = 1 := fun θ ↦ norm_modelQuadNormal m s (gridCenter m M θ)
  let kVec : (Fin (m + 1) → Fin M) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ)
  let q₀ : (Fin m → Fin (2 * M)) → (Fin (m + 1) → Fin M) → (Fin m → ℤ) :=
    fun θ k i ↦ ⌊((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc⌋
  let aT : Fin (m + 1) → (Fin m → Fin (2 * M)) → (Fin m → ℤ) → ℝ≥0∞ :=
    fun j θ q ↦ tubeL2 ρ (N₃ : ℝ) (nOf θ) (hnOf θ) (z₀ + v j) (g θ) q
  -- Finite box `B₀ ⊆ ℤ^m` containing `q₀ θ k` for every `θ` and `k`.
  let Lbox : ℕ := ⌈Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ)⌉₊ + 1
  let B₀ : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(Lbox : ℤ)) (Lbox : ℤ)
  have hq₀_mem : ∀ θ k, q₀ θ k ∈ B₀ := fun θ k ↦ by
    rw [Fintype.mem_piFinset]
    intro i
    have hk_le : ‖kVec k‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ l : Fin (m + 1), ‖kVec k l‖ ^ 2)
          ≤ Real.sqrt (∑ _l : Fin (m + 1), (M : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ ?_)
            have hl : ((k l : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (k l).isLt.le
            simp only [kVec, Real.norm_eq_abs]
            rw [abs_of_nonneg (Nat.cast_nonneg (k l : ℕ))]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
        _ = Real.sqrt (((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2) := by simp
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_pos.le]
    have hcoord_le : |((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc| ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
      calc |((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc|
          = ‖((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)‖ := PiLp.norm_apply_le _ _
        _ = ‖kVec k‖ := (tubeFrame (nOf θ) (hnOf θ)).symm.norm_map _
        _ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) := hk_le
    have hceil : Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) ≤
        (⌈Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have habs := abs_le.mp (hcoord_le.trans hceil)
    have hlo : -((Lbox : ℤ) : ℝ) ≤ (q₀ θ k i : ℝ) := by
      have h1 := Int.lt_floor_add_one (((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc)
      have h2 : ((Lbox : ℤ) : ℝ) = (⌈Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ)⌉₊ : ℝ) + 1 := by
        dsimp [Lbox]; push_cast; ring
      linarith
    have hhi : (q₀ θ k i : ℝ) ≤ ((Lbox : ℤ) : ℝ) := by
      have h1 := Int.floor_le (((tubeFrame (nOf θ) (hnOf θ)).symm (kVec k)) i.castSucc)
      have h2 : ((Lbox : ℤ) : ℝ) = (⌈Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ)⌉₊ : ℝ) + 1 := by
        dsimp [Lbox]; push_cast; ring
      linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  -- Step 1: Pointwise bound per `k` via tube sum, `h`-Hölder, `θ`-Hölder, and `H`-subadditivity.
  have hWh1 : ∑' h : Fin m → ℤ, ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) ≤
      ENNReal.ofReal M_h1 := tsum_intVec_one_add_norm_rpow_le hN₁_gt_m
  have hWhm : ∑' h : Fin m → ℤ, ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-((N₁ : ℝ) / (m : ℝ)))) ≤
      ENNReal.ofReal M_hm := tsum_intVec_one_add_norm_rpow_le hN₁_gt
  let WH : (Fin (m + 1) → (Fin m → ℤ)) → ℝ≥0∞ :=
    fun H ↦ ∏ j : Fin (m + 1), ENNReal.ofReal ((1 + ‖intVec (H j)‖) ^ (-(N₁ : ℝ)))
  have hWH_m : ∑' H : Fin (m + 1) → (Fin m → ℤ), WH H ^ ((1 : ℝ) / (m : ℝ)) ≤
      ENNReal.ofReal (M_hm ^ (m + 1)) := by
    have hterm : ∀ H : Fin (m + 1) → (Fin m → ℤ),
        WH H ^ ((1 : ℝ) / (m : ℝ)) =
          ∏ j : Fin (m + 1), ENNReal.ofReal ((1 + ‖intVec (H j)‖) ^ (-((N₁ : ℝ) / (m : ℝ)))) :=
      fun H ↦ by
        dsimp [WH]
        rw [hpEnnreal_finsetProdRpow _ _ (by positivity)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (1 + ‖intVec (H j)‖) ^ (-(N₁ : ℝ))),
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
    simp_rw [hterm]
    rw [← ennreal_prod_tsum_fin (fun (_ : Fin (m + 1)) (h : Fin m → ℤ) ↦
        ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-((N₁ : ℝ) / (m : ℝ))))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hMhm_pos.le]
    exact pow_le_pow_left hWhm (m + 1)
  have hcard_prod : (∏ j : Fin (m + 1),
        ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1)) ^ ((1 : ℝ) / (m : ℝ)) =
      ENNReal.ofReal (levelRatio K lvl : ℝ) := by
    simp_rw [card_levelChildren hK]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrat_pos : (0 : ℝ) < (levelRatio K lvl : ℝ) := Nat.cast_pos.mpr (levelRatio_pos hK lvl)
    have hcast : (((levelRatio K lvl) ^ m : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((levelRatio K lvl : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow hrat_pos.le, ENNReal.ofReal_natCast, Nat.cast_pow]
    rw [hcast, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hrat_pos.le,
      ← Real.rpow_mul hrat_pos.le, ← Real.rpow_mul hrat_pos.le]
    have hexp : (m : ℝ) * (r - 1) * ((m + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 := by
      dsimp [r]; push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    rw [hexp, Real.rpow_one]
  -- Define the per-`(H, k)` Kakeya product in `ℝ≥0∞`.
  let P_Hk : (Fin (m + 1) → (Fin m → ℤ)) → (Fin (m + 1) → Fin M) → ℝ≥0∞ := fun H k ↦
    ∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + H j) ^ r
  have hk_bound : ∀ k : Fin (m + 1) → Fin M,
      (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
        ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ γ ≤
      ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
          M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
        ∑' H : Fin (m + 1) → (Fin m → ℤ),
          WH H ^ ((1 : ℝ) / (m : ℝ)) * P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) := fun k ↦ by
    have hj_r : ∀ j : Fin (m + 1),
        (∑ θ ∈ levelChildren m K lvl (αc j),
          ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ r ≤
        ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
          ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1) *
          ∑' h : Fin m → ℤ,
            ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
              ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + h) ^ r := fun j ↦ by
      have hcomm : z₀ + ρ⁻¹ • kVec k + v j = (z₀ + v j) + ρ⁻¹ • kVec k := by abel
      have hθ_r : ∀ θ ∈ levelChildren m K lvl (αc j),
          ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ) ^ r ≤
            ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
              ∑' h : Fin m → ℤ,
                ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                  aT j θ (q₀ θ k + h) ^ r := fun θ _ ↦ by
        rw [hcomm]
        have htb := ballL2Avg_le_tube_sum hM hN_gt hδ hA hscale hCan haniso hf θ (z₀ + v j) k
        have hpow := ENNReal.rpow_le_rpow htb hr_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ENNReal.ofReal_rpow_of_pos hCt_pos] at hpow
        have hhol := ennreal_tsum_mul_rpow_le hr_ge1
          (fun h : Fin m → ℤ ↦ ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))))
          (fun h : Fin m → ℤ ↦ aT j θ (q₀ θ k + h))
        have hW_r : (∑' h : Fin m → ℤ, ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ)))) ^ (r - 1) ≤
            ENNReal.ofReal (M_h1 ^ (r - 1)) := by
          rw [← ENNReal.ofReal_rpow_of_pos hMh1_pos]
          exact ENNReal.rpow_le_rpow hWh1 (by linarith)
        calc ballL2Avg (M : ℝ) ((z₀ + v j) + ρ⁻¹ • kVec k) (g θ) ^ r
            ≤ ENNReal.ofReal (C_t ^ r) *
                (∑' h : Fin m → ℤ,
                  ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) * aT j θ (q₀ θ k + h)) ^ r := hpow
          _ ≤ ENNReal.ofReal (C_t ^ r) *
                ((∑' h : Fin m → ℤ,
                    ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ)))) ^ (r - 1) *
                  ∑' h : Fin m → ℤ,
                    ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                      aT j θ (q₀ θ k + h) ^ r) := mul_le_mul_right hhol _
          _ ≤ ENNReal.ofReal (C_t ^ r) *
                (ENNReal.ofReal (M_h1 ^ (r - 1)) *
                  ∑' h : Fin m → ℤ,
                    ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                      aT j θ (q₀ θ k + h) ^ r) :=
              mul_le_mul_right (mul_le_mul_left hW_r _) _
          _ = ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
                ∑' h : Fin m → ℤ,
                  ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                    aT j θ (q₀ θ k + h) ^ r := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc (∑ θ ∈ levelChildren m K lvl (αc j),
              ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ r
          ≤ ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1) *
              ∑ θ ∈ levelChildren m K lvl (αc j),
                ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ) ^ r :=
            ennreal_sum_rpow_le_card_mul_sum_rpow _ hr_ge1 _
        _ ≤ ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1) *
              ∑ θ ∈ levelChildren m K lvl (αc j),
                ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
                  ∑' h : Fin m → ℤ,
                    ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                      aT j θ (q₀ θ k + h) ^ r :=
            mul_le_mul_right (Finset.sum_le_sum hθ_r) _
        _ = ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
              ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1) *
              ∑' h : Fin m → ℤ,
                ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                  ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + h) ^ r := by
            rw [← Finset.mul_sum, ennreal_sum_tsum]
            have hsw : ∑' h : Fin m → ℤ, ∑ θ ∈ levelChildren m K lvl (αc j),
                  ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) * aT j θ (q₀ θ k + h) ^ r =
                ∑' h : Fin m → ℤ, ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                  ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + h) ^ r :=
              tsum_congr fun h ↦ (Finset.mul_sum _ _ _).symm
            rw [hsw]; ring
    have hprod_r : (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
          ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ r ≤
        ENNReal.ofReal ((C_t ^ r * M_h1 ^ (r - 1)) ^ (m + 1)) *
          (∏ j : Fin (m + 1), ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1)) *
          ∑' H : Fin (m + 1) → (Fin m → ℤ), WH H * P_Hk H k := by
      rw [hpEnnreal_finsetProdRpow _ _ hr_pos.le]
      calc ∏ j : Fin (m + 1), (∑ θ ∈ levelChildren m K lvl (αc j),
              ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ r
          ≤ ∏ j : Fin (m + 1), (ENNReal.ofReal (C_t ^ r * M_h1 ^ (r - 1)) *
              ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1) *
              ∑' h : Fin m → ℤ, ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + h) ^ r) :=
            Finset.prod_le_prod fun j _ ↦ hj_r j
        _ = ENNReal.ofReal ((C_t ^ r * M_h1 ^ (r - 1)) ^ (m + 1)) *
              (∏ j : Fin (m + 1), ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1)) *
              ∏ j : Fin (m + 1), ∑' h : Fin m → ℤ,
                ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                  ∑ θ ∈ levelChildren m K lvl (αc j), aT j θ (q₀ θ k + h) ^ r := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal ((C_t ^ r * M_h1 ^ (r - 1)) ^ (m + 1)) *
              (∏ j : Fin (m + 1), ((levelChildren m K lvl (αc j)).card : ℝ≥0∞) ^ (r - 1)) *
              ∑' H : Fin (m + 1) → (Fin m → ℤ), WH H * P_Hk H k := by
            congr 1
            rw [ennreal_prod_tsum_fin]
            refine tsum_congr fun H ↦ ?_
            dsimp [WH, P_Hk]; rw [Finset.prod_mul_distrib]
    have hpow_m := ENNReal.rpow_le_rpow hprod_r (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [← ENNReal.rpow_mul, show r * (1 / (m : ℝ)) = γ by rw [hγ_eq_rm]; ring] at hpow_m
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hcard_prod] at hpow_m
    have hpref : ENNReal.ofReal ((C_t ^ r * M_h1 ^ (r - 1)) ^ (m + 1)) ^ ((1 : ℝ) / (m : ℝ)) *
          ENNReal.ofReal (levelRatio K lvl : ℝ) =
        ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
          M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (C_t ^ r * M_h1 ^ (r - 1)) ^ (m + 1)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hCt_pos.le, ← Real.rpow_mul hMh1_pos.le]
      congr 1; congr 1
      · congr 1; rw [hγ_eq_rm]; ring
      · congr 1; ring
    rw [hpref] at hpow_m
    have hsubH : (∑' H : Fin (m + 1) → (Fin m → ℤ), WH H * P_Hk H k) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ∑' H : Fin (m + 1) → (Fin m → ℤ),
          WH H ^ ((1 : ℝ) / (m : ℝ)) * P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) := by
      calc (∑' H, WH H * P_Hk H k) ^ ((1 : ℝ) / (m : ℝ))
          ≤ ∑' H, (WH H * P_Hk H k) ^ ((1 : ℝ) / (m : ℝ)) :=
            ennreal_tsum_rpow_le_tsum_rpow (by positivity)
              ((div_le_one hm_pos).mpr hm_ge1) _
        _ = ∑' H, WH H ^ ((1 : ℝ) / (m : ℝ)) * P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) :=
            tsum_congr fun H ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    exact hpow_m.trans (mul_le_mul_right hsubH _)
  -- Step 2: Apply `multilinearKakeya_transversal` for each fixed shift tuple `H`.
  have hkakeya_H : ∀ H : Fin (m + 1) → (Fin m → ℤ),
      ∑ k : Fin (m + 1) → Fin M, P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) ≤
        ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
          ∏ j : Fin (m + 1),
            (∑ θ ∈ levelChildren m K lvl (αc j),
              ∑' q : Fin m → ℤ, aT j θ q ^ r) ^ ((1 : ℝ) / (m : ℝ)) := fun H ↦ by
    let ι := fun (_ : Fin (m + 1)) ↦ (Fin m → Fin (2 * M)) × (Fin m → ℤ)
    let T : ∀ j : Fin (m + 1), Finset (ι j) := fun j ↦ (levelChildren m K lvl (αc j)) ×ˢ B₀
    let aLine : ∀ j : Fin (m + 1), ι j → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun _ p ↦ tubeFrame (nOf p.1) (hnOf p.1) (liftHoriz (intVec p.2) 0)
    let vLine : ∀ j : Fin (m + 1), ι j → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun _ p ↦ nOf p.1
    let wReal : ∀ j : Fin (m + 1), ι j → ℝ :=
      fun j p ↦ (aT j p.1 (p.2 + H j) ^ r).toReal
    have haT_ne_top : ∀ j θ q, aT j θ q ^ r ≠ ⊤ := fun j θ q ↦
      ENNReal.rpow_ne_top_of_nonneg hr_pos.le
        (tubeL2_ne_top hρ (Nat.cast_nonneg N₃) (nOf θ) (hnOf θ) (z₀ + v j)
          (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ) q)
    have hmk_app := hmk M hM T aLine vLine wReal
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      (fun _ p _ ↦ hnOf p.1)
      (fun p hp ↦ htrans (fun j ↦ (p j).1) (fun j ↦ (Finset.mem_product.mp (hp j)).1))
    rw [h1m_eq] at hmk_app
    have hpt_k : ∀ k : Fin (m + 1) → Fin M,
        P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) ≤
          ENNReal.ofReal ((∏ j : Fin (m + 1),
            ∑ p ∈ T j, hitsIndicator (Real.sqrt (m : ℝ)) (aLine j p) (vLine j p)
              (fun i ↦ (k i : ℤ)) (wReal j p)) ^ ((1 : ℝ) / (m : ℝ))) := fun k ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦
          hitsIndicator_nonneg ENNReal.toReal_nonneg) (by positivity)]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦
        hitsIndicator_nonneg ENNReal.toReal_nonneg]
      refine Finset.prod_le_prod fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hitsIndicator_nonneg ENNReal.toReal_nonneg,
        Finset.sum_product]
      refine Finset.sum_le_sum fun θ hθ ↦ ?_
      have hhit := hitsUnitCube_of_floor (nOf θ) (hnOf θ) k
      have hsingle := Finset.single_le_sum
        (f := fun u : Fin m → ℤ ↦ ENNReal.ofReal (hitsIndicator (Real.sqrt (m : ℝ))
          (aLine j (θ, u)) (vLine j (θ, u)) (fun i ↦ (k i : ℤ)) (wReal j (θ, u))))
        (fun _ _ ↦ bot_le) (hq₀_mem θ k)
      have heq : ENNReal.ofReal (hitsIndicator (Real.sqrt (m : ℝ))
            (aLine j (θ, q₀ θ k)) (vLine j (θ, q₀ θ k)) (fun i ↦ (k i : ℤ))
              (wReal j (θ, q₀ θ k))) =
          aT j θ (q₀ θ k + H j) ^ r := by
        rw [hitsIndicator_of_hits hhit]
        exact ENNReal.ofReal_toReal (haT_ne_top j θ (q₀ θ k + H j))
      exact heq.symm.trans_le hsingle
    have hrhs_le : ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk *
          ∏ j : Fin (m + 1), (∑ p ∈ T j, wReal j p) ^ ((1 : ℝ) / (m : ℝ))) ≤
        ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
          ∏ j : Fin (m + 1),
            (∑ θ ∈ levelChildren m K lvl (αc j),
              ∑' q : Fin m → ℤ, aT j θ q ^ r) ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) _]
      refine mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ ?_) _
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (by positivity)]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, Finset.sum_product]
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      have hconv : ∑ u ∈ B₀, ENNReal.ofReal (wReal j (θ, u)) =
          ∑ u ∈ B₀, aT j θ (u + H j) ^ r :=
        Finset.sum_congr rfl fun u _ ↦ ENNReal.ofReal_toReal (haT_ne_top j θ (u + H j))
      rw [hconv]
      calc ∑ u ∈ B₀, aT j θ (u + H j) ^ r
          ≤ ∑' u : Fin m → ℤ, aT j θ (u + H j) ^ r := sum_le_tsum B₀
        _ = ∑' q : Fin m → ℤ, aT j θ q ^ r :=
            (Equiv.addRight (H j)).tsum_eq (fun q ↦ aT j θ q ^ r)
    calc ∑ k : Fin (m + 1) → Fin M, P_Hk H k ^ ((1 : ℝ) / (m : ℝ))
        ≤ ∑ k : Fin (m + 1) → Fin M,
            ENNReal.ofReal ((∏ j : Fin (m + 1),
              ∑ p ∈ T j, hitsIndicator (Real.sqrt (m : ℝ)) (aLine j p) (vLine j p)
                (fun i ↦ (k i : ℤ)) (wReal j p)) ^ ((1 : ℝ) / (m : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hpt_k k
      _ = ENNReal.ofReal (∑ k : Fin (m + 1) → Fin M,
            (∏ j : Fin (m + 1),
              ∑ p ∈ T j, hitsIndicator (Real.sqrt (m : ℝ)) (aLine j p) (vLine j p)
                (fun i ↦ (k i : ℤ)) (wReal j p)) ^ ((1 : ℝ) / (m : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg
            (Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦
              hitsIndicator_nonneg ENNReal.toReal_nonneg) _).symm
      _ ≤ ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk *
            ∏ j : Fin (m + 1), (∑ p ∈ T j, wReal j p) ^ ((1 : ℝ) / (m : ℝ))) :=
          ENNReal.ofReal_le_ofReal hmk_app
      _ ≤ ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
            ∏ j : Fin (m + 1),
              (∑ θ ∈ levelChildren m K lvl (αc j),
                ∑' q : Fin m → ℤ, aT j θ q ^ r) ^ ((1 : ℝ) / (m : ℝ)) := hrhs_le
  -- Step 3: Split each `∑ θ, ∑' q, aT j θ q ^ r` via `tsum_tubeL2_rpow_le` + `(α, β)` Hölder.
  let L2j : Fin (m + 1) → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  let Lpj : Fin (m + 1) → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  have hρ_M : ENNReal.ofReal (ρ ^ (m + 2)) =
      ENNReal.ofReal ((M : ℝ) ^ m) * ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [ρ, R₂]
    push_cast
    rw [inv_pow]
    have h1 : (M : ℝ) ^ m * (((M : ℝ) * (M : ℝ)) ^ (m + 1))⁻¹ =
        (M : ℝ) ^ m * ((M : ℝ) ^ (2 * (m + 1)))⁻¹ := by
      congr 2; rw [← sq, ← pow_mul]
    rw [h1]
    have h2 : (M : ℝ) ^ (2 * (m + 1)) = (M : ℝ) ^ m * (M : ℝ) ^ (m + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsplit_j : ∀ j : Fin (m + 1),
      ∑ θ ∈ levelChildren m K lvl (αc j), ∑' q : Fin m → ℤ, aT j θ q ^ r ≤
        ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p)) * (M : ℝ) ^ m) *
          (L2j j ^ α * Lpj j ^ β) := fun j ↦ by
    have hθ_le : ∀ θ ∈ levelChildren m K lvl (αc j),
        ∑' q : Fin m → ℤ, aT j θ q ^ r ≤
          ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
            (ENNReal.ofReal (ρ ^ (m + 2)) *
              ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ α *
            (ENNReal.ofReal (ρ ^ (m + 2)) *
              ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ β :=
      fun θ _ ↦ by
        have h1 := tsum_tubeL2_rpow_le hm hρ hN₃_gt (nOf θ) (hnOf θ) (z₀ + v j) (g θ)
          (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.measurable
        simpa only [hR₂_eq, aT] using h1
    calc ∑ θ ∈ levelChildren m K lvl (αc j), ∑' q : Fin m → ℤ, aT j θ q ^ r
        ≤ ∑ θ ∈ levelChildren m K lvl (αc j),
            ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
              ((ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ α *
              (ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ β) := by
          refine Finset.sum_le_sum fun θ hθ ↦ ?_
          simpa only [mul_assoc] using hθ_le θ hθ
      _ = ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
            ∑ θ ∈ levelChildren m K lvl (αc j),
              (ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ α *
              (ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ β :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
            ((∑ θ ∈ levelChildren m K lvl (αc j), ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ α *
              (∑ θ ∈ levelChildren m K lvl (αc j), ENNReal.ofReal (ρ ^ (m + 2)) *
                ∫⁻ z, ‖g θ z‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ β) :=
          mul_le_mul_right (ennreal_sum_rpow_mul_rpow_le _ hα_pos hβ_pos hαβ _ _) _
      _ = ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p)) * (M : ℝ) ^ m) *
            (L2j j ^ α * Lpj j ^ β) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hρ_M, mul_assoc, mul_assoc]
          change ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
              ((ENNReal.ofReal ((M : ℝ) ^ m) * L2j j) ^ α *
                (ENNReal.ofReal ((M : ℝ) ^ m) * Lpj j) ^ β) = _
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le]
          have hMm : ENNReal.ofReal ((M : ℝ) ^ m) ^ α * ENNReal.ofReal ((M : ℝ) ^ m) ^ β =
              ENNReal.ofReal ((M : ℝ) ^ m) := by
            rw [← ENNReal.rpow_add_of_nonneg α β hα_pos.le hβ_pos.le, hαβ, ENNReal.rpow_one]
          rw [ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
                (ENNReal.ofReal ((M : ℝ) ^ m) ^ α * L2j j ^ α *
                  (ENNReal.ofReal ((M : ℝ) ^ m) ^ β * Lpj j ^ β))
              = ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
                  (ENNReal.ofReal ((M : ℝ) ^ m) ^ α * ENNReal.ofReal ((M : ℝ) ^ m) ^ β) *
                  (L2j j ^ α * Lpj j ^ β) := by ring
            _ = ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p))) *
                  ENNReal.ofReal ((M : ℝ) ^ m) * (L2j j ^ α * Lpj j ^ β) := by rw [hMm]
  have hprod_split : ∏ j : Fin (m + 1),
        (∑ θ ∈ levelChildren m K lvl (αc j),
          ∑' q : Fin m → ℤ, aT j θ q ^ r) ^ ((1 : ℝ) / (m : ℝ)) ≤
      ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
          ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) *
        (∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
        (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
    have hαm : α * (1 / (m : ℝ)) = γ / 2 := by
      dsimp [α, γ, p]; push_cast
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
    have hβm : β * (1 / (m : ℝ)) = 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp [β]; push_cast
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
    calc ∏ j : Fin (m + 1),
          (∑ θ ∈ levelChildren m K lvl (αc j),
            ∑' q : Fin m → ℤ, aT j θ q ^ r) ^ ((1 : ℝ) / (m : ℝ))
        ≤ ∏ j : Fin (m + 1),
            (ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p)) * (M : ℝ) ^ m) *
              (L2j j ^ α * Lpj j ^ β)) ^ ((1 : ℝ) / (m : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hsplit_j j) (by positivity)
      _ = ∏ j : Fin (m + 1),
            (ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p)) * (M : ℝ) ^ m) ^
                ((1 : ℝ) / (m : ℝ)) *
              (L2j j ^ (γ / 2) * Lpj j ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))))) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hαm, hβm]
      _ = ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
              ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) *
            (∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
            (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin,
            ← hpEnnreal_finsetProdRpow _ _ (by positivity),
            ← hpEnnreal_finsetProdRpow _ _ (by positivity), mul_assoc]
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos (by positivity :
              0 < hpPolyWtMass14 1 (N₃ : ℝ) ^ (α * (1 - 2 / p)) * (M : ℝ) ^ m),
            ← ENNReal.ofReal_pow (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpm1_pos.le,
            ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul hM_pos.le,
            mul_one_div_cancel hm_pos.ne', Real.rpow_one, mul_pow,
            ← Real.rpow_natCast (hpPolyWtMass14 1 (N₃ : ℝ) ^ _),
            ← Real.rpow_mul hpm1_pos.le]
          congr 1; congr 1; ring
  -- Step 4: Combine everything and cancel `((M : ℝ)^(m + 1))⁻¹ * (M : ℝ)^(m + 1) = 1`.
  let RHS_L := (∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
    (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ)))
  calc ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
        ∑ k : Fin (m + 1) → Fin M,
          (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
            ballL2Avg (M : ℝ) (z₀ + ρ⁻¹ • kVec k + v j) (g θ)) ^ γ
      ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ∑ k : Fin (m + 1) → Fin M,
            ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
                M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
              ∑' H : Fin (m + 1) → (Fin m → ℤ),
                WH H ^ ((1 : ℝ) / (m : ℝ)) * P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hk_bound k) _
    _ = ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
              M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
          ∑' H : Fin (m + 1) → (Fin m → ℤ),
            WH H ^ ((1 : ℝ) / (m : ℝ)) *
              ∑ k : Fin (m + 1) → Fin M, P_Hk H k ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← Finset.mul_sum, ← mul_assoc, ennreal_sum_tsum]
        congr 1
        refine tsum_congr fun H ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
              M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
          ∑' H : Fin (m + 1) → (Fin m → ℤ),
            WH H ^ ((1 : ℝ) / (m : ℝ)) *
              (ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
                (ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
                    ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) *
                  RHS_L)) := by
        refine mul_le_mul_right (tsum_le_tsum fun H ↦ mul_le_mul_right ?_ _) _
        exact (hkakeya_H H).trans (mul_le_mul_right
          (by simpa only [mul_assoc] using hprod_split) _)
    _ = ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
              M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
          ((∑' H : Fin (m + 1) → (Fin m → ℤ), WH H ^ ((1 : ℝ) / (m : ℝ))) *
            (ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
              (ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
                  ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) *
                RHS_L))) := by
        rw [ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
              M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
          (ENNReal.ofReal (M_hm ^ (m + 1)) *
            (ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
              (ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
                  ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) *
                RHS_L))) :=
        mul_le_mul_right (mul_le_mul_left hWH_m _) _
    _ = ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
          (∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
          (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
        dsimp [RHS_L]
        have hpref_all : ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
              ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
                  M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
              ENNReal.ofReal (M_hm ^ (m + 1)) *
              ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
              ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
                  ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1)) =
            ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [C_z0]
          have hMne : (M : ℝ) ^ (m + 1) ≠ 0 := by positivity
          field_simp [hMne]
        calc _ = (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
                ENNReal.ofReal (C_t ^ (((m + 1 : ℕ) : ℝ) * γ) *
                    M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) * (levelRatio K lvl : ℝ)) *
                ENNReal.ofReal (M_hm ^ (m + 1)) *
                ENNReal.ofReal (C_mk * (M : ℝ) ^ ε_mk) *
                ENNReal.ofReal (hpPolyWtMass14 1 (N₃ : ℝ) ^
                    ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ)) * (M : ℝ) ^ (m + 1))) *
              ((∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
                (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ)))) := by ring
          _ = ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
                (∏ j : Fin (m + 1), L2j j) ^ (γ / 2) *
                (∏ j : Fin (m + 1), Lpj j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
              rw [hpref_all, ← mul_assoc]

private lemma measurable_lintegral_enorm_polyWeight {d : ℕ} {r R q : ℝ} (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin d)) (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Measurable fun z₀ : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ z, ‖(h : EuclideanSpace ℝ (Fin d) → ℂ) z‖ₑ ^ q *
        ENNReal.ofReal (hpPolyWt10 r R (z₀ + w) z) := by
  have hcont_pw : Continuous fun p0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hpPolyWt10 r R (p0.1 + w) p0.2 := by
    simp_rw [hpPolyWt10_def]
    refine Continuous.rpow (continuous_const.add
      ((continuous_snd.sub (continuous_fst.add continuous_const)).norm.div_const R))
      continuous_const ?_
    intro p0; left; positivity
  have hm1 : Measurable fun p0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖(h : EuclideanSpace ℝ (Fin d) → ℂ) p0.2‖ₑ ^ q :=
    ((h.continuous.comp continuous_snd).measurable.eNorm).pow_const q
  exact (hm1.mul hcont_pw.measurable.ennreal_ofReal).lintegral_prod_right'

private lemma ball_inflation_step_L2 {m s K lvl N₃ : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {δ A C_orth C_wm : ℝ} (hCorth : 0 < C_orth) (hCwm : 0 < C_wm)
    (hscale_next : 2 * A * Real.sqrt δ ≤ (levelScale K (lvl + 1) : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (horth : ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1)))
      (s₀ : Finset (Fin m → Fin (2 * (levelScale K lvl * levelScale K lvl))))
      (h : (Fin m → Fin (2 * (levelScale K lvl * levelScale K lvl))) →
        𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ∃ t ⊆ s₀, t.card ≤ 7 ^ m ∧
        ∀ c ∈ s₀, ξ ∈ tsupport (𝓕 (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) +
          Metric.closedBall 0 (((levelScale K lvl * levelScale K lvl : ℕ) : ℝ))⁻¹ → c ∈ t) →
      ∫⁻ x, ‖∑ c ∈ s₀, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) ((levelScale K lvl * levelScale K lvl : ℕ) : ℝ)
            x₀ x) ≤
        ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
          ∑ c ∈ s₀, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) ((levelScale K lvl * levelScale K lvl : ℕ) : ℝ)
              x₀ x))
    (hwm : ∀ (I : Fin (m + 1) → Finset (Fin m → Fin (2 * (levelScale K lvl * levelScale K lvl))))
      (h : (Fin m → Fin (2 * (levelScale K lvl * levelScale K lvl))) →
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ),
      (∀ i, Measurable (h i)) → ∀ v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)),
      ∫⁻ y, (∏ j : Fin (m + 1), ∑ i ∈ I j,
          ENNReal.ofReal ((((levelScale K lvl * levelScale K lvl : ℕ) : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ z, ‖h i z‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) ((levelScale K lvl * levelScale K lvl : ℕ) : ℝ)
                (y + v j) z)) ^
            ((2 * ((m : ℝ) + 2) / (m : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal C_wm *
          hardBallMultiPow (2 * ((m : ℝ) + 2) / (m : ℝ))
            ((levelScale K lvl * levelScale K lvl : ℕ) : ℝ) I h)
    (αc : Fin (m + 1) → (Fin m → Fin (2 * K)))
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
    let γ : ℝ := p / (2 * ((m + 1 : ℕ) : ℝ))
    let M : ℕ := levelScale K lvl
    let hM : 0 < M := levelScale_pos (by omega : 0 < K) lvl
    let R₂ : ℝ := ((M * M : ℕ) : ℝ)
    let g := fun θ ↦ (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    let g₂ := fun τ ↦ (gridPiece m (M * M) (mul_pos hM hM) (A * Real.sqrt δ) 𝓢 f τ :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (∫⁻ z₀, (∏ j : Fin (m + 1),
        ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
          ∑ θ ∈ levelChildren m K lvl (αc j),
            ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ) * C_wm) ^
          (1 / 2 : ℝ)) *
        (hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂) ^
          (1 / 2 : ℝ) := by
  intro p γ M hM R₂ g g₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hγ_pos : 0 < γ := by dsimp [γ, p]; positivity
  let L2j : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ≥0∞ := fun z₀ j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  have hpt_L2 : ∀ z₀ j, L2j z₀ j ≤
      ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
        ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
          ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
            ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) := by
    intro z₀ j
    have hθ_orth : ∀ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) ≤
          ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
            ∑ τ ∈ gridChildren m M M θ,
              ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) := by
      intro θ _
      have hsum_eq : ∀ z, g θ z = ∑ τ ∈ gridChildren m M M θ, g₂ τ z := fun z ↦ by
        change (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z = _
        rw [gridPiece_eq_sum_children hM hM (A * Real.sqrt δ) 𝓢 f θ]
        simp [g₂]
      simp_rw [hsum_eq]
      exact horth (z₀ + v j) (gridChildren m M M θ)
        (fun τ ↦ gridPiece m (M * M) (mul_pos hM hM) (A * Real.sqrt δ) 𝓢 f τ)
        (fun ξ ↦ gridPiece_thickened_overlap (mul_pos hM hM) hscale_next hf
          (gridChildren m M M θ) ξ)
    calc L2j z₀ j
        ≤ ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
            ∑ θ ∈ levelChildren m K lvl (αc j),
              ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
                ∑ τ ∈ gridChildren m M M θ,
                  ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                    ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) :=
          mul_le_mul_right (Finset.sum_le_sum hθ_orth) _
      _ = ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
            ∑ θ ∈ levelChildren m K lvl (αc j),
              ∑ τ ∈ gridChildren m M M θ,
                ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                  ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                    ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹)),
            mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun θ _ ↦ Finset.mul_sum _ _ _
      _ = ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
            ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
              ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) := by
          congr 1
          change _ = ∑ τ ∈ (levelChildren m K lvl (αc j)).biUnion (gridChildren m M M), _
          symm
          exact Finset.sum_biUnion fun θ₁ _ θ₂ _ hne ↦ by
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro τ hτ₁ hτ₂
            exact hne ((mem_gridChildren_iff.mp hτ₁).symm.trans (mem_gridChildren_iff.mp hτ₂))
  have hint_L2 : ∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ ≤
      ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ) * C_wm) *
        hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂ := by
    have hwm_app := hwm (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂
      (fun τ ↦
        (gridPiece m (M * M) (mul_pos hM hM) (A * Real.sqrt δ) 𝓢 f τ).continuous.measurable)
      v
    have hprod_le : ∀ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ ≤
        ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ)) *
          (∏ j : Fin (m + 1), ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
            ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
              ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ := fun z₀ ↦ by
      calc (∏ j : Fin (m + 1), L2j z₀ j) ^ γ
          ≤ (∏ j : Fin (m + 1), ENNReal.ofReal (C_orth * ((7 ^ m : ℕ) : ℝ)) *
              ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
                ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                  ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                    ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ :=
            ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hpt_L2 z₀ j) hγ_pos.le
        _ = ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ)) *
              (∏ j : Fin (m + 1), ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
                ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                  ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                    ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.mul_rpow_of_nonneg _ _ hγ_pos.le,
              ← ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity :
                0 < (C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (m + 1)),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc ∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ
        ≤ ∫⁻ z₀, ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ)) *
            (∏ j : Fin (m + 1), ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
              ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ :=
          lintegral_mono hprod_le
      _ = ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ)) *
            ∫⁻ z₀, (∏ j : Fin (m + 1), ∑ τ ∈ levelChildren m K (lvl + 1) (αc j),
              ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
                ∫⁻ z, ‖g₂ τ z‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^ γ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ)) *
            (ENNReal.ofReal C_wm *
              hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂) :=
          mul_le_mul_right hwm_app _
      _ = ENNReal.ofReal ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ) * C_wm) *
            hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow := ENNReal.rpow_le_rpow hint_L2 (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
  exact hpow

private lemma ball_inflation_step_Lp {m s K lvl N₃ : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hN₃_d : ((m + 1 : ℕ) : ℝ) < (N₃ : ℝ)) {δ A D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (hscale : 2 * A * Real.sqrt δ ≤ (levelScale K lvl : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))} (hpack : IsQuadPacking m (Real.sqrt δ) 𝓢)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (αc : Fin (m + 1) → (Fin m → Fin (2 * K)))
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    (hdec : let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
      ∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))),
        IsQuadPacking m (Real.sqrt (δ * (levelScale K lvl : ℝ) ^ 2)) 𝓢' →
        ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsQuadSupported m s (δ * (levelScale K lvl : ℝ) ^ 2) A 𝓢' g →
          (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal D *
              (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :
    let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
    let M : ℕ := levelScale K lvl
    let hM : 0 < M := levelScale_pos (by omega : 0 < K) lvl
    let R₂ : ℝ := ((M * M : ℕ) : ℝ)
    let g := fun θ ↦ (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (∫⁻ z₀, (∏ j : Fin (m + 1),
        ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
          ∑ θ ∈ levelChildren m K lvl (αc j),
            ∫⁻ z, ‖g θ z‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)) ^
                (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) ^ (1 / 2 : ℝ) * D ^ (p / 2)) *
        (∏ j : Fin (m + 1),
          (∑ c ∈ gridBucket m K (by omega : 0 < K) (A * Real.sqrt δ) 𝓢 (αc j),
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
              (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by
  intro p M hM R₂ g
  have hK_pos : 0 < K := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hpm_d_pos : 0 < hpPolyWtMass14 (m + 1) (N₃ : ℝ) := hpPolyWtMass14_pos hN₃_d
  let Lpj : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ≥0∞ := fun z₀ j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  have hLp_meas : ∀ j, Measurable fun z₀ ↦ Lpj z₀ j := fun j ↦
    (Finset.measurable_sum _ fun θ _ ↦
      measurable_lintegral_enorm_polyWeight hR₂_pos (v j)
        (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ)).const_mul _
  have hhol_m1 := ennreal_lintegral_prod_rpow_inv_le (μ := volume) Finset.univ
    Finset.univ_nonempty (fun j z₀ ↦ Lpj z₀ j) (fun j _ ↦ (hLp_meas j).aemeasurable)
  simp only [Finset.card_univ, Fintype.card_fin] at hhol_m1
  have hj_int : ∀ j : Fin (m + 1), ∫⁻ z₀, Lpj z₀ j ≤
      ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) * D ^ p) *
        ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
          ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun j ↦ by
    have heval : ∫⁻ z₀, Lpj z₀ j =
        ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ)) *
          ∑ θ ∈ levelChildren m K lvl (αc j), ∫⁻ z, ‖g θ z‖ₑ ^ p := by
      dsimp [Lpj]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ fun θ _ ↦ measurable_lintegral_enorm_polyWeight hR₂_pos (v j)
          (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ)]
      have hθ_avg : ∀ θ ∈ levelChildren m K lvl (αc j),
          ∫⁻ z₀, ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z) =
            ENNReal.ofReal (R₂ ^ (m + 1) * hpPolyWtMass14 (m + 1) (N₃ : ℝ)) *
              ∫⁻ z, ‖g θ z‖ₑ ^ p := fun θ _ ↦ by
        rw [lintegral_add_right_eq_self (fun y ↦
          ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ y z)) (v j)]
        exact lintegral_eq_avg_polyWeight hN₃_d hR₂_pos
          ((gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.measurable.eNorm.pow_const
            p).aemeasurable
      rw [Finset.sum_congr rfl hθ_avg, ← Finset.mul_sum, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hne : R₂ ^ (m + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hθ_dec : ∀ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ p ≤ ENNReal.ofReal (D ^ p) *
          ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 θ,
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun θ _ ↦ by
      have hd := gridPiece_eLpNorm_le_of_decoupling hM hδ hp_pos hscale hpack hf θ hdec
      have hpow := ENNReal.rpow_le_rpow hd hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hD hp_pos.le] at hpow
      exact hpow
    calc ∫⁻ z₀, Lpj z₀ j
        = ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ)) *
            ∑ θ ∈ levelChildren m K lvl (αc j), ∫⁻ z, ‖g θ z‖ₑ ^ p := heval
      _ ≤ ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ)) *
            ∑ θ ∈ levelChildren m K lvl (αc j), ENNReal.ofReal (D ^ p) *
              ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 θ,
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          mul_le_mul_right (Finset.sum_le_sum hθ_dec) _
      _ = ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) * D ^ p) *
            ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            sum_levelChildren_bucket hK_pos (A * Real.sqrt δ) 𝓢 (αc j) _ lvl]
  have hprod_Lp : ∫⁻ z₀, (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
      ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) * D ^ p) *
        ∏ j : Fin (m + 1),
          (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
              (1 / ((m + 1 : ℕ) : ℝ)) := by
    calc ∫⁻ z₀, (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ))
        ≤ ∏ j : Fin (m + 1), (∫⁻ z₀, Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ)) := hhol_m1
      _ ≤ ∏ j : Fin (m + 1),
            (ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) * D ^ p) *
              ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                  (1 / ((m + 1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hj_int j) (by positivity)
      _ = ENNReal.ofReal (hpPolyWtMass14 (m + 1) (N₃ : ℝ) * D ^ p) *
            ∏ j : Fin (m + 1),
              (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                  (1 / ((m + 1 : ℕ) : ℝ)) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity :
            (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            one_div_mul_cancel (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one]
  have hpow := ENNReal.rpow_le_rpow hprod_Lp (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
  refine hpow.trans_eq ?_
  congr 2
  rw [Real.mul_rpow hpm_d_pos.le (by positivity), ← Real.rpow_mul hD,
    show p * (1 / 2 : ℝ) = p / 2 by ring]

/-- **Single-step multilinear ball inflation** at the critical exponent `p = 2(m + 2)/m`:
elevates `hardBallMultiPow` from dyadic level `lvl` (ball radius `M = levelScale K lvl`) to
level `lvl + 1` (ball radius `M^2`), paying `M^ε_mk * levelRatio K lvl * D^(p/2)` where `D` is the
decoupling constant at the parabolically rescaled scale `δ * M^2`. -/
theorem ball_inflation_step {m : ℕ} (hm : 1 ≤ m) {ν ε_mk A : ℝ}
    (hν : 0 < ν) (hε_mk : 0 < ε_mk) (hA : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ {s K lvl : ℕ} (hK : 1 ≤ K),
      ∀ {δ D : ℝ}, 0 < δ → 0 ≤ D →
      2 * A * Real.sqrt δ ≤ (levelScale K (lvl + 1) : ℝ)⁻¹ →
      ∀ {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}, IsQuadPacking m (Real.sqrt δ) 𝓢 →
      ∀ {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)},
        IsQuadSupported m s δ A 𝓢 f →
      ∀ (αc : Fin (m + 1) → (Fin m → Fin (2 * K))),
        (∀ θ : Fin (m + 1) → (Fin m → Fin (2 * levelScale K lvl)),
          (∀ j, θ j ∈ levelChildren m K lvl (αc j)) →
          ν ≤ |(Matrix.of fun i j ↦
            modelQuadNormal m s (gridCenter m (levelScale K lvl) (θ j)) i).det|) →
      let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
      (∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))),
        IsQuadPacking m (Real.sqrt (δ * (levelScale K lvl : ℝ) ^ 2)) 𝓢' →
        ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsQuadSupported m s (δ * (levelScale K lvl : ℝ) ^ 2) A 𝓢' g →
          (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal D *
              (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) →
      hardBallMultiPow p (levelScale K lvl : ℝ)
          (fun j ↦ levelChildren m K lvl (αc j))
          (fun θ ↦ (gridPiece m (levelScale K lvl) (levelScale_pos (by omega : 0 < K) lvl)
            (A * Real.sqrt δ) 𝓢 f θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ≤
        ENNReal.ofReal (C_step * (levelScale K lvl : ℝ) ^ ε_mk *
            (levelRatio K lvl : ℝ) * D ^ (p / 2)) *
          (hardBallMultiPow p (levelScale K (lvl + 1) : ℝ)
            (fun j ↦ levelChildren m K (lvl + 1) (αc j))
            (fun τ ↦ (gridPiece m (levelScale K (lvl + 1))
              (levelScale_pos (by omega : 0 < K) (lvl + 1))
              (A * Real.sqrt δ) 𝓢 f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))) ^ (1 / 2 : ℝ) *
          (∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K (by omega : 0 < K) (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by
  let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  let γ : ℝ := p / (2 * ((m + 1 : ℕ) : ℝ))
  let r : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1)
  let α : ℝ := ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))
  let N₁ : ℕ := m ^ 2 + 1
  let N₃ : ℕ := (m + 1) * (m + 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hN₁_gt : (m : ℝ) < (N₁ : ℝ) / (m : ℝ) := by
    rw [lt_div_iff₀ hm_pos]; dsimp [N₁]; push_cast; nlinarith
  have hN₃_gt : (1 : ℝ) < (N₃ : ℝ) := by dsimp [N₃]; push_cast; nlinarith
  have hN₃_d : ((m + 1 : ℕ) : ℝ) < (N₃ : ℝ) := by dsimp [N₃]; push_cast; nlinarith
  have hN₃_γ : ((m + 1 : ℕ) : ℝ) < (N₃ : ℝ) * γ := by
    dsimp [N₃, γ, p]; push_cast
    rw [show ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * ((m : ℝ) + 2) / (m : ℝ) /
        (2 * ((m : ℝ) + 1))) = ((m : ℝ) + 2) ^ 2 / (m : ℝ) by
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]]
    rw [lt_div_iff₀ hm_pos]
    nlinarith
  have hN_gt : ((m + 1 : ℕ) : ℝ) < ((N₁ + N₃ : ℕ) : ℝ) := by
    dsimp [N₁, N₃]; push_cast; nlinarith
  have hN₁_gt_m : (m : ℝ) < (N₁ : ℝ) := by dsimp [N₁]; push_cast; nlinarith
  have h2N : ((m + 1 : ℕ) : ℝ) < 2 * ((N₁ + N₃ : ℕ) : ℝ) := by linarith
  obtain ⟨C_aniso, hCan, haniso⟩ := anisotropic_l2_constancy (d := m + 1) (N := N₁ + N₃) hN_gt
    (modelQuadPlateConst_pos m (by linarith : 0 ≤ A) (by norm_num : (0 : ℝ) ≤ 3))
  obtain ⟨C_mk, hCmk, hmk⟩ := multilinearKakeya_transversal (d := m + 1) (by omega) hν hε_mk
    (Real.sqrt_pos.mpr hm_pos)
  obtain ⟨C_orth, hCorth, horth⟩ := weighted_l2_orthogonality (d := m + 1) (N := N₃) hN₃_d
  obtain ⟨C_wm, hCwm, hwm⟩ := weighted_multi_le_hardBallMultiPow (d := m + 1) (by omega)
    hN₃_d hp_pos hN₃_γ
  let C_t : ℝ :=
    2 ^ (2 * ((N₁ + N₃ : ℕ) : ℝ)) * hpPolyWtMass14 (m + 1) (2 * ((N₁ + N₃ : ℕ) : ℝ)) *
      C_aniso * ((1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) *
        (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (N₃ : ℝ))
  let M_h1 : ℝ := (1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) * hpPolyWtMass14 m (N₁ : ℝ)
  let M_hm : ℝ := (1 + Real.sqrt (m : ℝ)) ^ ((N₁ : ℝ) / (m : ℝ)) *
    hpPolyWtMass14 m ((N₁ : ℝ) / (m : ℝ))
  let C_z0 : ℝ :=
    C_t ^ (((m + 1 : ℕ) : ℝ) * γ) * M_h1 ^ ((((m + 1 : ℕ) : ℝ) * (r - 1)) / (m : ℝ)) *
      M_hm ^ (m + 1) * C_mk *
      hpPolyWtMass14 1 (N₃ : ℝ) ^ ((((m + 1 : ℕ) : ℝ) * α * (1 - 2 / p)) / (m : ℝ))
  let C_L2 : ℝ := ((C_orth * ((7 ^ m : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * γ) * C_wm) ^ (1 / 2 : ℝ)
  let C_Lp : ℝ := hpPolyWtMass14 (m + 1) (N₃ : ℝ) ^ (1 / 2 : ℝ)
  let C_step : ℝ := C_z0 * C_L2 * C_Lp
  have hCt_pos : 0 < C_t := by
    have := hpPolyWtMass14_pos h2N; dsimp [C_t]; positivity
  have hMh1_pos : 0 < M_h1 := mul_pos (by positivity) (hpPolyWtMass14_pos hN₁_gt_m)
  have hMhm_pos : 0 < M_hm := mul_pos (by positivity) (hpPolyWtMass14_pos hN₁_gt)
  have hpm1_pos : 0 < hpPolyWtMass14 1 (N₃ : ℝ) := hpPolyWtMass14_pos (by exact_mod_cast hN₃_gt)
  have hpm_d_pos : 0 < hpPolyWtMass14 (m + 1) (N₃ : ℝ) := hpPolyWtMass14_pos hN₃_d
  have hCz0_pos : 0 < C_z0 := by dsimp [C_z0]; positivity
  have hCL2_pos : 0 < C_L2 := by dsimp [C_L2]; positivity
  have hCLp_pos : 0 < C_Lp := by dsimp [C_Lp]; positivity
  refine ⟨C_step, by dsimp [C_step]; positivity, ?_⟩
  intro s K lvl hK δ D hδ hD hscale_next 𝓢 hpack f hf αc htrans p' hdec
  have hK_pos : 0 < K := by omega
  set M : ℕ := levelScale K lvl
  have hM : 0 < M := levelScale_pos hK_pos lvl
  have hscale : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹ :=
    hscale_next.trans (inv_anti₀ (Nat.cast_pos.mpr hM)
      (by exact_mod_cast levelScale_mono hK (Nat.le_succ lvl)))
  set R₂ : ℝ := ((M * M : ℕ) : ℝ)
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  let g := fun θ ↦ (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
    EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
  let g₂ := fun τ ↦ (gridPiece m (M * M) (mul_pos hM hM) (A * Real.sqrt δ) 𝓢 f τ :
    EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
  refine iSup_le fun v ↦ ?_
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun y ↦
    (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j), ballL2Avg (M : ℝ) (y + v j) (g θ)) ^ γ
  have hF_meas : Measurable F := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦
      Finset.measurable_sum _ fun θ _ ↦ ?_).pow_const γ
    exact measurable_ballL2Avg (M : ℝ) (v j)
      (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.measurable
  let L2j : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ≥0∞ := fun z₀ j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  let Lpj : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ≥0∞ := fun z₀ j ↦
    ENNReal.ofReal ((R₂ ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ z, ‖g θ z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) R₂ (z₀ + v j) z)
  have hL2_meas : ∀ j, Measurable fun z₀ ↦ L2j z₀ j := fun j ↦
    (Finset.measurable_sum _ fun θ _ ↦
      measurable_lintegral_enorm_polyWeight hR₂_pos (v j)
        (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ)).const_mul _
  have hLp_meas : ∀ j, Measurable fun z₀ ↦ Lpj z₀ j := fun j ↦
    (Finset.measurable_sum _ fun θ _ ↦
      measurable_lintegral_enorm_polyWeight hR₂_pos (v j)
        (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ)).const_mul _
  have havg : ∫⁻ y, F y ≤
      ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
        (∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ) ^ (1 / 2 : ℝ) *
        (∫⁻ z₀, (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [lintegral_eq_avg_grid_sum (d := m + 1) (S := M) hM (ρ := (M : ℝ)⁻¹) F hF_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∀ z₀ : EuclideanSpace ℝ (Fin (m + 1)),
        ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∑ k : Fin (m + 1) → Fin M,
              F (z₀ + (M : ℝ)⁻¹⁻¹ • WithLp.toLp 2 (fun i : Fin (m + 1) ↦ ((k i : ℕ) : ℝ))) ≤
          ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
            ((∏ j : Fin (m + 1), L2j z₀ j) ^ (γ / 2) *
              (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ)))) := fun z₀ ↦ by
      have hz := ball_inflation_z0_sum_le hm hK hN₁_gt hN₃_gt hN_gt hδ hA hCan hCmk
        hscale haniso hmk hf αc htrans z₀ v
      dsimp only [C_z0, C_t, M_h1, M_hm, r, α, γ, p, M, R₂, g, F, L2j, Lpj]
      simpa only [mul_assoc] using hz
    have hcs := ennreal_lintegral_mul_le_sqrt_mul_sqrt (μ := volume)
      ((Finset.measurable_prod Finset.univ fun j _ ↦ hL2_meas j).pow_const (γ / 2)).aemeasurable
      ((Finset.measurable_prod Finset.univ fun j _ ↦ hLp_meas j).pow_const
        (1 / (2 * ((m + 1 : ℕ) : ℝ)))).aemeasurable
    have hsq1 : (fun z₀ ↦ ((∏ j : Fin (m + 1), L2j z₀ j) ^ (γ / 2)) ^ (2 : ℝ)) =
        fun z₀ ↦ (∏ j : Fin (m + 1), L2j z₀ j) ^ γ := by
      ext z₀; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    have hsq2 : (fun z₀ ↦
          ((∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ)))) ^ (2 : ℝ)) =
        fun z₀ ↦ (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
      ext z₀; rw [← ENNReal.rpow_mul]; congr 1
      field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
    rw [hsq1, hsq2] at hcs
    calc ∫⁻ z₀, ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∑ k : Fin (m + 1) → Fin M,
              F (z₀ + (M : ℝ)⁻¹⁻¹ • WithLp.toLp 2 (fun i : Fin (m + 1) ↦ ((k i : ℕ) : ℝ)))
        ≤ ∫⁻ z₀, ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
            ((∏ j : Fin (m + 1), L2j z₀ j) ^ (γ / 2) *
              (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ)))) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
            ∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ (γ / 2) *
              (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
            ((∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ) ^ (1 / 2 : ℝ) *
              (∫⁻ z₀, (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_right hcs _
      _ = _ := (mul_assoc _ _ _).symm
  have hL2_bound := ball_inflation_step_L2 hm hK hCorth hCwm hscale_next hf
    (fun x₀ s₀ h hov ↦ horth hR₂_pos (7 ^ m) x₀ s₀ h hov)
    (fun I h hm_h v₀ ↦ hwm hR₂_pos I h hm_h v₀) αc v
  have hLp_bound := ball_inflation_step_Lp hm hK hN₃_d hδ hD hscale hpack hf αc v hdec
  have hconst : ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
        ENNReal.ofReal C_L2 * ENNReal.ofReal (C_Lp * D ^ (p / 2)) =
      ENNReal.ofReal (C_step * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ) * D ^ (p / 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [C_step]; ring
  calc ∫⁻ y, F y
      ≤ ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
          (∫⁻ z₀, (∏ j : Fin (m + 1), L2j z₀ j) ^ γ) ^ (1 / 2 : ℝ) *
          (∫⁻ z₀, (∏ j : Fin (m + 1), Lpj z₀ j) ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := havg
    _ ≤ ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
          (ENNReal.ofReal C_L2 *
            (hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂) ^
              (1 / 2 : ℝ)) *
          (ENNReal.ofReal (C_Lp * D ^ (p / 2)) *
            (∏ j : Fin (m + 1),
              (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                  (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' (mul_le_mul_right hL2_bound _) hLp_bound
    _ = (ENNReal.ofReal (C_z0 * (M : ℝ) ^ ε_mk * (levelRatio K lvl : ℝ)) *
            ENNReal.ofReal C_L2 * ENNReal.ofReal (C_Lp * D ^ (p / 2))) *
          (hardBallMultiPow p R₂ (fun j ↦ levelChildren m K (lvl + 1) (αc j)) g₂) ^
            (1 / 2 : ℝ) *
          (∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [hconst]; rfl

end BallInflationStep

end MeasureTheory
