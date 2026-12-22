module

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational

/-!
# Dilation-Isoperimetric Lower Bounds and Strict Sub-Fission Two-Part Binding

Elementary algebraic and variational proof (under standard Lean axioms) of strict two-part binding
subadditivity for Gamow's three-dimensional liquid-drop ground-state energy curve
`liquidDropGroundState` throughout the sub-fission regime:

1. **Dilation-isoperimetric lower bound**: `dilation_isoperimetric_le_liquidDropGroundState` scales
   any competitor of volume `θ * V` (`θ ∈ (0, 1)`) up to volume `V` by `θ ^ (-1 / 3) > 1` and bounds
   the excess perimeter term from below via three-dimensional Euclidean isoperimetry.
2. **Exact two-part binding deficit lower bound**: `sub_liquidDropGroundState_ge_ball_deficit`
   combines the dilation-isoperimetric bound at `θ` and `1 - θ` into a lower bound on
   `liquidDropGroundState (θ * V) + liquidDropGroundState ((1 - θ) * V) - liquidDropGroundState V`
   as the sum of the spherical binary-splitting surplus and `(1 - θ ^ (5 / 3) - (1 - θ) ^ (5 / 3))`
   times the spherical energy gap `ballLiquidDropOfVolume V - liquidDropGroundState V`.
3. **Exact polynomial factorization and strict sub-fission subadditivity**: factoring the spherical
   splitting surplus in `u = θ ^ (1 / 3)`, `v = (1 - θ) ^ (1 / 3)`, and `q = 2 ^ (1 / 3)` yields
   nonnegativity for all `0 < V ≤ ballFissionMass` (with strict positivity whenever `V <
   ballFissionMass` or `θ ≠ 1 / 2`), implying strict binding `E(V) < E(m) + E(V - m)` for every
   `m ∈ (0, V)` whenever either `0 < V < ballFissionMass` or `V = ballFissionMass` with
   `liquidDropGroundState ballFissionMass < ballLiquidDropOfVolume ballFissionMass`.

## Main declarations

- `PaperLib.LiquidDrop.dilation_isoperimetric_le_liquidDropGroundState`
- `PaperLib.LiquidDrop.sub_liquidDropGroundState_ge_ball_deficit`
- `PaperLib.LiquidDrop.ballLiquidDropOfVolume_le_add_of_le_ballFissionMass`
- `PaperLib.LiquidDrop.liquidDropGroundState_lt_add_of_lt_ballFissionMass`
- `PaperLib.LiquidDrop.liquidDropGroundState_ballFissionMass_lt_add_of_lt_ball`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open MeasureTheory Metric Module Set TauCeti
open scoped ENNReal Pointwise

/-! ### 1. Dilation-Isoperimetric Ground-State Lower Bound -/

section DilationIsoperimetric

private lemma ballPerimeterOfVolume_mul_pos {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ) :
    ballPerimeterOfVolume (θ * V) = θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V := by
  have hθV : 0 < θ * V := mul_pos hθ hV
  rw [ballPerimeterOfVolume_def, ballPerimeterOfVolume_def,
    max_eq_left hθV.le, max_eq_left hV.le, Real.mul_rpow hθ.le hV.le]
  ring

private lemma ballCoulombOfVolume_mul_pos {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ) :
    ballCoulombOfVolume (θ * V) = θ ^ (5 / 3 : ℝ) * ballCoulombOfVolume V := by
  have hθV : 0 < θ * V := mul_pos hθ hV
  rw [ballCoulombOfVolume_def, ballCoulombOfVolume_def,
    max_eq_left hθV.le, max_eq_left hV.le, Real.mul_rpow hθ.le hV.le]
  ring

/-- **Dilation-Isoperimetric Ground-State Lower Bound**: for every `V > 0` and volume fraction
`θ ∈ (0, 1)`, rescaling competitors of volume `θ * V` by `θ ^ (-1 / 3)` and bounding the residual
perimeter via three-dimensional isoperimetry yields
`θ ^ (5 / 3) * E(V) + (1 - θ) * θ ^ (2 / 3) * P_ball(V) ≤ E(θ * V)`. -/
theorem dilation_isoperimetric_le_liquidDropGroundState
    {V θ : ℝ} (hV : 0 < V) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    θ ^ (5 / 3 : ℝ) * liquidDropGroundState V +
      (1 - θ) * θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V ≤
      liquidDropGroundState (θ * V) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθV : 0 < θ * V := mul_pos hθ0 hV
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set u : ℝ := θ ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ0 _
  have hu2 : u ^ 2 = θ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hu3 : u ^ 3 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hu5 : u ^ 5 = θ ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  let r : ℝ := u⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hu_pos
  have hr3 : r ^ 3 = θ⁻¹ := by
    dsimp only [r]
    rw [inv_pow, hu3]
  refine (ENNReal.ofReal_le_iff_le_toReal (liquidDropGroundStateENNReal_ne_top (θ * V))).mp ?_
  rw [liquidDropGroundStateENNReal_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_
  rcases eq_or_ne (liquidDropEnergy Ω) ⊤ with htop | hEfin
  · rw [htop]
    exact le_top
  · have hfin : volume Ω ≠ ⊤ := hv ▸ ENNReal.ofReal_ne_top
    have hPfin : perimeter volume ⊤ Ω ≠ ⊤ := fun hp ↦
      hEfin (by rw [liquidDropEnergy_def, hp, top_add])
    have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
    have hv_smul : volume (r • Ω) = ENNReal.ofReal V := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr_pos.le,
        finrank_euclideanSpace, Fintype.card_fin, hv,
        ← ENNReal.ofReal_mul (by positivity), hr3, inv_mul_cancel_left₀ hθ0.ne']
    have hcomp_enn : liquidDropGroundStateENNReal V ≤ liquidDropEnergy (r • Ω) := by
      rw [liquidDropGroundStateENNReal_def]
      exact iInf_le_of_le (r • Ω)
        (iInf_le_of_le (measurableSet_smul_of_pos hr_pos hΩ) (iInf_le _ hv_smul))
    have hsmul_fin : liquidDropEnergy (r • Ω) ≠ ⊤ := by
      rw [liquidDropEnergy_smul hr_pos]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin⟩
    have hcomp_real :
        liquidDropGroundState V ≤
          r ^ 2 * (perimeter volume ⊤ Ω).toReal + r ^ 5 * coulombEnergyReal Ω := by
      have hle := ENNReal.toReal_mono hsmul_fin hcomp_enn
      rwa [← liquidDropGroundState_def, ← liquidDropEnergyReal_def,
        liquidDropEnergyReal_smul hr_pos hPfin hDfin,
        finrank_euclideanSpace, Fintype.card_fin] at hle
    have hu5_mul :
        θ ^ (5 / 3 : ℝ) * liquidDropGroundState V ≤
          θ * (perimeter volume ⊤ Ω).toReal + coulombEnergyReal Ω := by
      rw [← hu5]
      have hmul := mul_le_mul_of_nonneg_left hcomp_real (pow_nonneg hu_pos.le 5)
      have hcalc :
          u ^ 5 * (r ^ 2 * (perimeter volume ⊤ Ω).toReal + r ^ 5 * coulombEnergyReal Ω) =
            θ * (perimeter volume ⊤ Ω).toReal + coulombEnergyReal Ω := by
        dsimp only [r]
        rw [← hu3]
        field_simp [hu_pos.ne']
      exact hmul.trans_eq hcalc
    have hv_real : volume.real Ω = θ * V := by
      rw [measureReal_def, hv, ENNReal.toReal_ofReal hθV.le]
    have hiso :
        θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V ≤ (perimeter volume ⊤ Ω).toReal := by
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hPfin).mp
        (ballPerimeterOfVolume_le_perimeter hΩ.nullMeasurableSet hfin)
      rwa [hv_real, ballPerimeterOfVolume_mul_pos hV hθ0] at h1
    have hiso_mul :
        (1 - θ) * θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V ≤
          (1 - θ) * (perimeter volume ⊤ Ω).toReal := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hiso h1θ.le
    have hsum_le :
        θ ^ (5 / 3 : ℝ) * liquidDropGroundState V +
            (1 - θ) * θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V ≤
          liquidDropEnergyReal Ω := by
      rw [liquidDropEnergyReal_eq_add hPfin hDfin]
      linarith
    rw [← ofReal_liquidDropEnergyReal hEfin]
    exact ENNReal.ofReal_le_ofReal hsum_le

/-- **Two-Part Binding Deficit Lower Bound**: for every `V > 0` and `θ ∈ (0, 1)`, the binary
splitting surplus `E(θ * V) + E((1 - θ) * V) - E(V)` is bounded below by the spherical binary
splitting surplus plus `(1 - θ ^ (5 / 3) - (1 - θ) ^ (5 / 3)) * (E_ball(V) - E(V))`. -/
theorem sub_liquidDropGroundState_ge_ball_deficit
    {V θ : ℝ} (hV : 0 < V) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (ballLiquidDropOfVolume (θ * V) + ballLiquidDropOfVolume ((1 - θ) * V) -
        ballLiquidDropOfVolume V) +
      (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) *
        (ballLiquidDropOfVolume V - liquidDropGroundState V) ≤
      liquidDropGroundState (θ * V) + liquidDropGroundState ((1 - θ) * V) -
        liquidDropGroundState V := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ1, sub_lt_self 1 hθ0⟩
  have hlb1 := dilation_isoperimetric_le_liquidDropGroundState hV ⟨hθ0, hθ1⟩
  have hlb2 := dilation_isoperimetric_le_liquidDropGroundState hV h1θ
  have ha23 : θ ^ (5 / 3 : ℝ) = θ * θ ^ (2 / 3 : ℝ) := by
    calc θ ^ (5 / 3 : ℝ) = θ ^ ((1 : ℝ) + 2 / 3) := by norm_num
      _ = θ ^ (1 : ℝ) * θ ^ (2 / 3 : ℝ) := Real.rpow_add hθ0 1 (2 / 3)
      _ = θ * θ ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
  have hb23 : (1 - θ) ^ (5 / 3 : ℝ) = (1 - θ) * (1 - θ) ^ (2 / 3 : ℝ) := by
    calc (1 - θ) ^ (5 / 3 : ℝ) = (1 - θ) ^ ((1 : ℝ) + 2 / 3) := by norm_num
      _ = (1 - θ) ^ (1 : ℝ) * (1 - θ) ^ (2 / 3 : ℝ) := Real.rpow_add h1θ.1 1 (2 / 3)
      _ = (1 - θ) * (1 - θ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
  have hball1 :
      ballLiquidDropOfVolume (θ * V) =
        θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V +
          θ ^ (5 / 3 : ℝ) * ballCoulombOfVolume V := by
    rw [ballLiquidDropOfVolume_def, ballPerimeterOfVolume_mul_pos hV hθ0,
      ballCoulombOfVolume_mul_pos hV hθ0]
  have hball2 :
      ballLiquidDropOfVolume ((1 - θ) * V) =
        (1 - θ) ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V +
          (1 - θ) ^ (5 / 3 : ℝ) * ballCoulombOfVolume V := by
    rw [ballLiquidDropOfVolume_def, ballPerimeterOfVolume_mul_pos hV h1θ.1,
      ballCoulombOfVolume_mul_pos hV h1θ.1]
  rw [hball1, hball2, ballLiquidDropOfVolume_def]
  have hring :
      (θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V + θ ^ (5 / 3 : ℝ) * ballCoulombOfVolume V +
          ((1 - θ) ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V +
            (1 - θ) ^ (5 / 3 : ℝ) * ballCoulombOfVolume V) -
          (ballPerimeterOfVolume V + ballCoulombOfVolume V)) +
        (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) *
          (ballPerimeterOfVolume V + ballCoulombOfVolume V - liquidDropGroundState V) =
        (θ ^ (5 / 3 : ℝ) * liquidDropGroundState V +
            (1 - θ) * θ ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V) +
          ((1 - θ) ^ (5 / 3 : ℝ) * liquidDropGroundState V +
            (1 - (1 - θ)) * (1 - θ) ^ (2 / 3 : ℝ) * ballPerimeterOfVolume V) -
          liquidDropGroundState V := by
    rw [ha23, hb23]
    ring
  linarith

end DilationIsoperimetric

/-! ### 2. Exact Polynomial Factorization and Strict Sub-Fission Binding -/

section SubfissionPolynomial

private lemma one_sub_rpow_five_thirds_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ1 : 1 - θ < 1 := sub_lt_self 1 hθ0
  have ha : θ ^ (5 / 3 : ℝ) < θ := by
    have hlt : θ ^ (2 / 3 : ℝ) < 1 := Real.rpow_lt_one hθ0.le hθ1 (by norm_num)
    calc θ ^ (5 / 3 : ℝ) = θ ^ ((1 : ℝ) + 2 / 3) := by norm_num
      _ = θ ^ (1 : ℝ) * θ ^ (2 / 3 : ℝ) := Real.rpow_add hθ0 1 (2 / 3)
      _ = θ * θ ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ < θ * 1 := mul_lt_mul_of_pos_left hlt hθ0
      _ = θ := mul_one θ
  have hb : (1 - θ) ^ (5 / 3 : ℝ) < 1 - θ := by
    have hlt : (1 - θ) ^ (2 / 3 : ℝ) < 1 := Real.rpow_lt_one h1θ0.le h1θ1 (by norm_num)
    calc (1 - θ) ^ (5 / 3 : ℝ) = (1 - θ) ^ ((1 : ℝ) + 2 / 3) := by norm_num
      _ = (1 - θ) ^ (1 : ℝ) * (1 - θ) ^ (2 / 3 : ℝ) := Real.rpow_add h1θ0 1 (2 / 3)
      _ = (1 - θ) * (1 - θ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ < (1 - θ) * 1 := mul_lt_mul_of_pos_left hlt h1θ0
      _ = 1 - θ := mul_one (1 - θ)
  linarith

private lemma fission_polynomial_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ 5 * (θ ^ (2 / 3 : ℝ) + (1 - θ) ^ (2 / 3 : ℝ) - 1) -
      ballFissionMass * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  set u : ℝ := θ ^ (1 / 3 : ℝ)
  set v : ℝ := (1 - θ) ^ (1 / 3 : ℝ)
  set q : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ0 _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos h1θ0 _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hu2 : θ ^ (2 / 3 : ℝ) = u ^ 2 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hv2 : (1 - θ) ^ (2 / 3 : ℝ) = v ^ 2 := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1θ0.le]
    norm_num
  have hu3 : u ^ 3 = θ := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hv3 : v ^ 3 = 1 - θ := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1θ0.le]
    norm_num
  have hu5 : θ ^ (5 / 3 : ℝ) = u ^ 5 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hv5 : (1 - θ) ^ (5 / 3 : ℝ) = v ^ 5 := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1θ0.le]
    norm_num
  have hq2 : (2 : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hq3 : q ^ 3 = 2 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hu3v3 : u ^ 3 + v ^ 3 = 1 := by linarith
  set s : ℝ := u + v
  set p : ℝ := u * v
  have hs_pos : 0 < s := add_pos hu_pos hv_pos
  have hps : 3 * p * s = s ^ 3 - 1 := by
    dsimp only [s, p]
    linear_combination -hu3v3
  have hterm2 : 3 * s * (u ^ 2 + v ^ 2 - 1) = (s - 1) ^ 2 * (s + 2) := by
    have h1 : 3 * s * (u ^ 2 + v ^ 2 - 1) = 3 * s ^ 3 - 2 * (3 * p * s) - 3 * s := by
      dsimp only [s, p]
      ring
    rw [h1, hps]
    ring
  have hterm5 :
      9 * s * (1 - u ^ 5 - v ^ 5) =
        (s - 1) ^ 2 * (s ^ 4 + 2 * s ^ 3 + 3 * s ^ 2 - s - 5) := by
    have h1 :
        9 * s * (1 - u ^ 5 - v ^ 5) =
          9 * s - 9 * s ^ 6 + 15 * s ^ 3 * (3 * p * s) - 5 * (3 * p * s) ^ 2 := by
      dsimp only [s, p]
      ring
    rw [h1, hps]
    ring
  have hq2_sub_s_mul : (q ^ 2 - s) * (q ^ 4 + q ^ 2 * s + s ^ 2) = 3 * s * (u - v) ^ 2 := by
    dsimp only [s]
    linear_combination (q ^ 3 + 2) * hq3 - 4 * hu3v3
  have hq2_sub_s_nn : 0 ≤ q ^ 2 - s := by
    have hprod_nn : 0 ≤ (q ^ 2 - s) * (q ^ 4 + q ^ 2 * s + s ^ 2) := by
      rw [hq2_sub_s_mul]
      positivity
    exact nonneg_of_mul_nonneg_left hprod_nn (by positivity)
  have hpoly :
      15 * (q + 1) * (s + 2) - 5 * q ^ 2 * (s ^ 4 + 2 * s ^ 3 + 3 * s ^ 2 - s - 5) =
        5 * (q ^ 2 - s) *
          (q ^ 2 * s ^ 3 + (2 * q ^ 2 + 2 * q) * s ^ 2 +
            (3 * q ^ 2 + 4 * q + 4) * s + (3 * q ^ 2 + 3 * q + 5)) := by
    linear_combination
      -5 * ((s ^ 3 + 2 * s ^ 2 + 3 * s + 3) * q + (2 * s ^ 2 + 4 * s + 3)) * hq3
  rw [hu2, hv2, hu5, hv5, ballFissionMass_def, hq2]
  have hden_pos : 0 < 9 * s * (q + 1) := by positivity
  have hscaled :
      9 * s * (q + 1) *
          (5 * (u ^ 2 + v ^ 2 - 1) - 5 * q ^ 2 / (q + 1) * (1 - u ^ 5 - v ^ 5)) =
        (s - 1) ^ 2 *
          (5 * (q ^ 2 - s) *
            (q ^ 2 * s ^ 3 + (2 * q ^ 2 + 2 * q) * s ^ 2 +
              (3 * q ^ 2 + 4 * q + 4) * s + (3 * q ^ 2 + 3 * q + 5))) := by
    have hclear :
        9 * s * (q + 1) *
            (5 * (u ^ 2 + v ^ 2 - 1) - 5 * q ^ 2 / (q + 1) * (1 - u ^ 5 - v ^ 5)) =
          15 * (q + 1) * (3 * s * (u ^ 2 + v ^ 2 - 1)) -
            5 * q ^ 2 * (9 * s * (1 - u ^ 5 - v ^ 5)) := by
      have hq1_ne : q + 1 ≠ 0 := by positivity
      field_simp [hq1_ne]
      ring
    rw [hclear, hterm2, hterm5, ← hpoly]
    ring
  refine nonneg_of_mul_nonneg_right ?_ hden_pos
  rw [hscaled]
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hq2_sub_s_nn) (by positivity))

private lemma ball_splitting_surplus_eq {V θ : ℝ} (hV : 0 < V) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ballLiquidDropOfVolume (θ * V) + ballLiquidDropOfVolume ((1 - θ) * V) -
        ballLiquidDropOfVolume V =
      ballPerimeterOfVolume V / 5 *
        (5 * (θ ^ (2 / 3 : ℝ) + (1 - θ) ^ (2 / 3 : ℝ) - 1) -
          V * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ))) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [ballLiquidDropOfVolume_def, ballLiquidDropOfVolume_def, ballLiquidDropOfVolume_def,
    ballPerimeterOfVolume_mul_pos hV hθ0, ballPerimeterOfVolume_mul_pos hV h1θ0,
    ballCoulombOfVolume_mul_pos hV hθ0, ballCoulombOfVolume_mul_pos hV h1θ0,
    ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume V, max_eq_left hV.le]
  ring

/-- **Spherical Binary-Splitting Nonnegativity Below Fission**: for every `0 < V ≤ ballFissionMass`
and every `m ∈ (0, V)`, splitting a ball of volume `V` into two infinitely separated balls of
volumes `m` and `V - m` never strictly lowers energy:
`ballLiquidDropOfVolume V ≤ ballLiquidDropOfVolume m + ballLiquidDropOfVolume (V - m)`. -/
theorem ballLiquidDropOfVolume_le_add_of_le_ballFissionMass
    {V m : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass) (hm : m ∈ Set.Ioo 0 V) :
    ballLiquidDropOfVolume V ≤ ballLiquidDropOfVolume m + ballLiquidDropOfVolume (V - m) := by
  let θ : ℝ := m / V
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hm.1 hV₀, (div_lt_one hV₀).mpr hm.2⟩
  have hm_eq : θ * V = m := div_mul_cancel₀ m hV₀.ne'
  have hVm_eq : (1 - θ) * V = V - m := by
    rw [sub_mul, one_mul, hm_eq]
  have hsurp := ball_splitting_surplus_eq hV₀ hθ
  rw [hm_eq, hVm_eq] at hsurp
  have hpos_coeff : 0 < 1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ) :=
    one_sub_rpow_five_thirds_pos hθ
  have hpoly_fis := fission_polynomial_nonneg hθ
  have hpoly_V :
      0 ≤ 5 * (θ ^ (2 / 3 : ℝ) + (1 - θ) ^ (2 / 3 : ℝ) - 1) -
        V * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) := by
    have hmul_le :
        V * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) ≤
          ballFissionMass * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hV hpos_coeff.le
    linarith
  have hP_nn : 0 ≤ ballPerimeterOfVolume V / 5 :=
    div_nonneg (ballPerimeterOfVolume_nonneg V) (by norm_num)
  have hnn : 0 ≤ ballLiquidDropOfVolume m + ballLiquidDropOfVolume (V - m) -
      ballLiquidDropOfVolume V := by
    rw [hsurp]
    exact mul_nonneg hP_nn hpoly_V
  linarith

/-- **Strict Sub-Fission Two-Part Binding Inequality**: for every volume `0 < V < ballFissionMass`
and every `m ∈ (0, V)`, `liquidDropGroundState V < liquidDropGroundState m +
liquidDropGroundState (V - m)`. -/
theorem liquidDropGroundState_lt_add_of_lt_ballFissionMass
    {V m : ℝ} (hV₀ : 0 < V) (hV : V < ballFissionMass) (hm : m ∈ Set.Ioo 0 V) :
    liquidDropGroundState V <
      liquidDropGroundState m + liquidDropGroundState (V - m) := by
  let θ : ℝ := m / V
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hm.1 hV₀, (div_lt_one hV₀).mpr hm.2⟩
  have hm_eq : θ * V = m := div_mul_cancel₀ m hV₀.ne'
  have hVm_eq : (1 - θ) * V = V - m := by
    rw [sub_mul, one_mul, hm_eq]
  have hdef := sub_liquidDropGroundState_ge_ball_deficit hV₀ hθ
  rw [hm_eq, hVm_eq] at hdef
  have hsurp := ball_splitting_surplus_eq hV₀ hθ
  rw [hm_eq, hVm_eq] at hsurp
  have hpos_coeff : 0 < 1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ) :=
    one_sub_rpow_five_thirds_pos hθ
  have hpoly_fis := fission_polynomial_nonneg hθ
  have hpoly_pos :
      0 < 5 * (θ ^ (2 / 3 : ℝ) + (1 - θ) ^ (2 / 3 : ℝ) - 1) -
        V * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) := by
    have hmul_lt :
        V * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) <
          ballFissionMass * (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) :=
      mul_lt_mul_of_pos_right hV hpos_coeff
    linarith
  have hP_pos : 0 < ballPerimeterOfVolume V / 5 := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV₀.le]
    positivity
  have hball_pos :
      0 < ballLiquidDropOfVolume m + ballLiquidDropOfVolume (V - m) -
        ballLiquidDropOfVolume V := by
    rw [hsurp]
    exact mul_pos hP_pos hpoly_pos
  have hgap_nn : 0 ≤ (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) *
      (ballLiquidDropOfVolume V - liquidDropGroundState V) :=
    mul_nonneg hpos_coeff.le
      (sub_nonneg.mpr (liquidDropGroundState_le_ballLiquidDropOfVolume V))
  linarith

/-- **Endpoint Strict Binding at `ballFissionMass` Under Non-Spherical Ground State**: if
`liquidDropGroundState ballFissionMass < ballLiquidDropOfVolume ballFissionMass`, then strict
two-part binding `E(m_fis) < E(m) + E(m_fis - m)` holds for ALL `m ∈ (0, ballFissionMass)`. -/
theorem liquidDropGroundState_ballFissionMass_lt_add_of_lt_ball
    (hlt : liquidDropGroundState ballFissionMass < ballLiquidDropOfVolume ballFissionMass)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 ballFissionMass) :
    liquidDropGroundState ballFissionMass <
      liquidDropGroundState m + liquidDropGroundState (ballFissionMass - m) := by
  have hV₀ : 0 < ballFissionMass := ballFissionMass_pos
  let θ : ℝ := m / ballFissionMass
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hm.1 hV₀, (div_lt_one hV₀).mpr hm.2⟩
  have hm_eq : θ * ballFissionMass = m := div_mul_cancel₀ m hV₀.ne'
  have hVm_eq : (1 - θ) * ballFissionMass = ballFissionMass - m := by
    rw [sub_mul, one_mul, hm_eq]
  have hdef := sub_liquidDropGroundState_ge_ball_deficit hV₀ hθ
  rw [hm_eq, hVm_eq] at hdef
  have hball_nn :
      0 ≤ ballLiquidDropOfVolume m + ballLiquidDropOfVolume (ballFissionMass - m) -
        ballLiquidDropOfVolume ballFissionMass := by
    linarith [ballLiquidDropOfVolume_le_add_of_le_ballFissionMass hV₀ le_rfl hm]
  have hpos_coeff : 0 < 1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ) :=
    one_sub_rpow_five_thirds_pos hθ
  have hgap_pos : 0 < (1 - θ ^ (5 / 3 : ℝ) - (1 - θ) ^ (5 / 3 : ℝ)) *
      (ballLiquidDropOfVolume ballFissionMass - liquidDropGroundState ballFissionMass) :=
    mul_pos hpos_coeff (sub_pos.mpr hlt)
  linarith

end SubfissionPolynomial

end PaperLib.LiquidDrop
