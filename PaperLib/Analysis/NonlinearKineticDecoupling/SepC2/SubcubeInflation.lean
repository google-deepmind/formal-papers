module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.SubcubeGrid

/-!
# Single-Scale Multilinear Kakeya Ball Inflation

Pure-proof under standard Lean axioms of the single-scale multilinear Kakeya ball inflation
inequality at the intermediate
exponent `midExp k`, combining the body/tail polynomial weight decomposition with anisotropic
dual-box covering and localization (`dualBox_cover_and_loc`), pointwise shifted tube domination
(`pointwise_body_tube_bound`), affine-cube integration (`sum_setLIntegral_affine_intCubes_le`),
and rescaled transverse Multilinear Kakeya (`multilinearKakeya_radius`).

## Main declarations

* `MeasureTheory.ballInflation_q_pow`: single-scale multilinear Kakeya ball inflation inequality at
  exponent `midExp k` relating scale-`N` subcube averages over `subGridCenter c_Q N b` to the
  scale-`N^2` parent cube average at `c_Q` with `N^ε` loss.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

private lemma sum_subtype_finset_prod {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α → β → ℝ≥0∞) :
    (∑ p : {a // a ∈ s} × {b // b ∈ t}, g p.1.val p.2.val) = ∑ a ∈ s, ∑ b ∈ t, g a b := by
  rw [Fintype.sum_prod_type]
  trans ∑ a : ↥s, ∑ b : ↥t, g a b
  · rfl
  · rw [Finset.sum_coe_sort s (fun a ↦ ∑ b : ↥t, g a b)]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_coe_sort t (fun b ↦ g a b)

/-- Small-scale regime `N < R_tube` of `ballInflation_q_pow`, proved directly from
`weightedCubeAvg_subcube_le`. -/
private lemma ballInflation_small_N {k N : ℕ} {R_tube : ℝ} (hN : 0 < N)
    (hsmall : (N : ℝ) < R_tube)
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (c_Q : EuclideanSpace ℝ (Fin (k + 2))) :
    let E : ℝ := ballDecayExp k
    let q : ℝ := midExp k
    let α : ℝ := 1 / (k + 1 : ℝ)
    let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
    let C_triv : ℝ := (C_sub * R_tube ^ (k + 2)) ^ ((k + 2 : ℝ) / (k + 1 : ℝ))
    ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
      ∑ b : Fin (k + 2) → Fin N,
        ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j,
            weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α ≤
    ENNReal.ofReal C_triv * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
      ∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
  intro E q α C_sub C_triv
  have hE0 : 0 ≤ E := (ballDecayExp_pos k).le
  have hq_pos : 0 < q := midExp_pos k
  have hα0 : 0 < α := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hR_pos : 0 < R_tube := lt_trans hN_pos hsmall
  have hsub_j : ∀ (b : Fin (k + 2) → Fin N) (j : Fin (k + 2)),
      (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α ≤
        ENNReal.ofReal ((C_sub * R_tube ^ (k + 2)) ^ α) *
          (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := fun b j ↦ by
    have hsum : ∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q ≤
        ENNReal.ofReal (C_sub * R_tube ^ (k + 2)) *
          ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      have h1 := weightedCubeAvg_subcube_le (n := k + 2) hE0 hN_pos
        (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)
        hq_pos (subGridCenter_mem_cube c_Q b) (f j θ)
      have hdiv : ((N : ℝ) ^ 2 / (N : ℝ)) ^ (k + 2) ≤ R_tube ^ (k + 2) := by
        rw [show (N : ℝ) ^ 2 / (N : ℝ) = (N : ℝ) by field_simp [hN_pos.ne']]
        exact pow_le_pow_left₀ hN_pos.le hsmall.le _
      refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    calc (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α
        ≤ (ENNReal.ofReal (C_sub * R_tube ^ (k + 2)) *
            ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α :=
          ENNReal.rpow_le_rpow hsum hα0.le
      _ = ENNReal.ofReal ((C_sub * R_tube ^ (k + 2)) ^ α) *
            (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le]
  have hprod_b : ∀ b : Fin (k + 2) → Fin N,
      ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α ≤
        ENNReal.ofReal C_triv *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := fun b ↦ by
    calc ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α
        ≤ ∏ j : Fin (k + 2),
            (ENNReal.ofReal ((C_sub * R_tube ^ (k + 2)) ^ α) *
              (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α) :=
          Finset.prod_le_prod fun j _ ↦ hsub_j b j
      _ = ENNReal.ofReal C_triv *
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          congr 3; dsimp [α]; push_cast; ring
  have hcard_b : (Fintype.card (Fin (k + 2) → Fin N) : ℝ≥0∞) =
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) := by
    simp [Fintype.card_pi, ENNReal.ofReal_pow hN_pos.le]
  have hvol_eq : ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal ((N : ℝ) ^ (k + 2)) =
      ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N,
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α
      ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ _ : Fin (k + 2) → Fin N,
            ENNReal.ofReal C_triv *
              ∏ j : Fin (k + 2),
                (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α :=
        mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hprod_b b) _
    _ = ENNReal.ofReal C_triv * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
          ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_b, ← hvol_eq]; ring

/-- Helper bounding any boolean body/tail mask containing at least one tail coordinate (`false`).
Because `E = ballDecayExp k` satisfies `(k + 2 - E) * α + (k + 2) ≤ 0`, all `N` powers cancel. -/
private lemma ballInflation_tail_mask {k N : ℕ} (hN : 0 < N)
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (c_Q : EuclideanSpace ℝ (Fin (k + 2)))
    (mask : Fin (k + 2) → Bool) (hfalse : ∃ j₀, mask j₀ = false) :
    let E : ℝ := ballDecayExp k
    let q : ℝ := midExp k
    let α : ℝ := 1 / (k + 1 : ℝ)
    let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
    let C_tail : ℝ := (2 ^ E) ^ α * C_sub ^ ((k + 1 : ℝ) * α)
    let Q_cut : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
    let G : Bool → (Fin (k + 2) → Fin N) → Fin (k + 2) → ℝ≥0∞ := fun flag b j ↦
      if flag then
        ∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y in Q_cut, ‖f j θ y‖ₑ ^ q *
            ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)
      else
        ∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y in Q_cutᶜ, ‖f j θ y‖ₑ ^ q *
            ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)
    ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
      ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α ≤
    ENNReal.ofReal C_tail * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
      ∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
  intro E q α C_sub C_tail Q_cut G
  have hE0 : 0 ≤ E := (ballDecayExp_pos k).le
  have hq_pos : 0 < q := midExp_pos k
  have hα0 : 0 < α := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hQ_meas : MeasurableSet Q_cut := (isClosed_hypersurfaceCube _ _).measurableSet
  let RHS_prod : ℝ≥0∞ :=
    ∏ j : Fin (k + 2),
      (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α
  have hG_split : ∀ b j,
      ∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q =
        G true b j + G false b j := fun b j ↦ by
    simp only [G, ↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [weightedCubeAvg_rpow E _ _ hq_pos, ← mul_add]
    congr 1
    rw [← lintegral_add_compl _ hQ_meas]
  have hG_le_any : ∀ flag b j,
      G flag b j ≤ ENNReal.ofReal (C_sub * (N : ℝ) ^ (k + 2)) *
        ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q := fun flag b j ↦ by
    have hle_tot : G flag b j ≤
        ∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q := by
      rw [hG_split b j]; cases flag <;> simp
    refine hle_tot.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    have h1 := weightedCubeAvg_subcube_le (n := k + 2) hE0 hN_pos
      (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2) hq_pos (subGridCenter_mem_cube c_Q b) (f j θ)
    simpa [C_sub, show (N : ℝ) ^ 2 / (N : ℝ) = (N : ℝ) by field_simp [hN_pos.ne']] using h1
  have hG_tail : ∀ b j,
      G false b j ≤ ENNReal.ofReal (2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) *
        ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q := fun b j ↦ by
    simp only [G, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    rw [weightedCubeAvg_rpow E c_Q ((N : ℝ) ^ 2) hq_pos]
    have hpw : ∀ y ∈ Q_cutᶜ,
        ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y) ≤
          ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
            (‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) := fun y hy ↦ by
      have hy' : y ∉ hypersurfaceCube c_Q (4 * ((k + 2 : ℕ) : ℝ) * (N : ℝ) ^ 2) := by
        simpa [Q_cut, Nat.cast_add, Nat.cast_ofNat] using hy
      have h1 := ENNReal.ofReal_le_ofReal
        (polyWeight_subcube_tail_le (by omega) hE0 hN_ge1 (subGridCenter_mem_cube c_Q b) hy')
      rw [ENNReal.ofReal_mul (by positivity)] at h1
      calc ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)
          ≤ ‖f j θ y‖ₑ ^ q * (ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) := mul_le_mul_right h1 _
        _ = ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              (‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) := by ring
    have hint : ∫⁻ y in Q_cutᶜ,
          ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y) ≤
        ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
          ∫⁻ y, ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y) := by
      calc ∫⁻ y in Q_cutᶜ, _
          ≤ ∫⁻ y in Q_cutᶜ, ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              (‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) :=
            setLIntegral_mono' hQ_meas.compl hpw
        _ = ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              ∫⁻ y in Q_cutᶜ, ‖f j θ y‖ₑ ^ q *
                ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              ∫⁻ y, ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y) :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    have hpow_eq : (N : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * (2 / (N : ℝ)) ^ E =
        (2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) * ((N : ℝ) ^ 2) ^ (-((k + 2 : ℕ) : ℝ)) := by
      rw [Real.div_rpow (by positivity) hN_pos.le, Real.rpow_sub hN_pos,
        ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le, div_eq_mul_inv, div_eq_mul_inv]
      have hN_id : (N : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * ((N : ℝ) ^ E)⁻¹ =
          (N : ℝ) ^ (k + 2 : ℝ) * ((N : ℝ) ^ E)⁻¹ *
            (N : ℝ) ^ ((2 : ℕ) * (-((k + 2 : ℕ) : ℝ))) := by
        rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos,
          ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; push_cast; ring
      calc (N : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * (2 ^ E * ((N : ℝ) ^ E)⁻¹)
          = 2 ^ E * ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * ((N : ℝ) ^ E)⁻¹) := by ring
        _ = 2 ^ E * ((N : ℝ) ^ (k + 2 : ℝ) * ((N : ℝ) ^ E)⁻¹ *
              (N : ℝ) ^ ((2 : ℕ) * (-((k + 2 : ℕ) : ℝ)))) := by rw [hN_id]
        _ = 2 ^ E * ((N : ℝ) ^ (k + 2 : ℝ) * ((N : ℝ) ^ E)⁻¹) *
              (N : ℝ) ^ ((2 : ℕ) * (-((k + 2 : ℕ) : ℝ))) := by ring
    calc ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) * ∫⁻ y in Q_cutᶜ, _
        ≤ ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
            (ENNReal.ofReal ((2 / (N : ℝ)) ^ E) *
              ∫⁻ y, ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) :=
          mul_le_mul_right hint _
      _ = ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * (2 / (N : ℝ)) ^ E) *
            ∫⁻ y, ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) *
            (ENNReal.ofReal (((N : ℝ) ^ 2) ^ (-((k + 2 : ℕ) : ℝ))) *
              ∫⁻ y, ‖f j θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) y)) := by
          rw [hpow_eq, ENNReal.ofReal_mul (by positivity), mul_assoc]
  obtain ⟨j₀, hj₀⟩ := hfalse
  have hprod_b : ∀ b : Fin (k + 2) → Fin N,
      ∏ j : Fin (k + 2), G (mask j) b j ^ α ≤ ENNReal.ofReal C_tail * RHS_prod := fun b ↦ by
    have hfactor : ∀ j : Fin (k + 2),
        G (mask j) b j ^ α ≤
          (if j = j₀ then ENNReal.ofReal ((2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α)
           else ENNReal.ofReal ((C_sub * (N : ℝ) ^ (k + 2)) ^ α)) *
          (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := fun j ↦ by
      split_ifs with hjj
      · subst hjj; rw [hj₀]
        calc G false b j ^ α
            ≤ (ENNReal.ofReal (2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) *
                ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α :=
              ENNReal.rpow_le_rpow (hG_tail b j) hα0.le
          _ = ENNReal.ofReal ((2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α) *
                (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le]
      · calc G (mask j) b j ^ α
            ≤ (ENNReal.ofReal (C_sub * (N : ℝ) ^ (k + 2)) *
                ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α :=
              ENNReal.rpow_le_rpow (hG_le_any (mask j) b j) hα0.le
          _ = ENNReal.ofReal ((C_sub * (N : ℝ) ^ (k + 2)) ^ α) *
                (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le]
    have hcoef : ∏ j : Fin (k + 2),
          (if j = j₀ then ENNReal.ofReal ((2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α)
           else ENNReal.ofReal ((C_sub * (N : ℝ) ^ (k + 2)) ^ α)) ≤
        ENNReal.ofReal C_tail := by
      simp only [Finset.prod_ite, Finset.filter_eq' _ j₀, Finset.mem_univ, ↓reduceIte,
        Finset.prod_const, Finset.card_singleton, pow_one]
      have hcard_ne : (Finset.univ.filter (fun j : Fin (k + 2) ↦ ¬j = j₀)).card = k + 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
          Fintype.card_fin]
        omega
      rw [hcard_ne, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), mul_pow]
      have hCsub_pow : (C_sub ^ α) ^ (k + 1) = C_sub ^ ((k + 1 : ℝ) * α) := by
        rw [← Real.rpow_natCast (C_sub ^ α), ← Real.rpow_mul (by positivity), mul_comm α]
        push_cast; rfl
      have hN1_pow : ((N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α =
          (N : ℝ) ^ (((k + 2 : ℝ) - E) * α) := by
        rw [← Real.rpow_mul hN_pos.le]
      have hN2_pow : (((N : ℝ) ^ (k + 2)) ^ α) ^ (k + 1) =
          (N : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (α * ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (((N : ℝ) ^ (k + 2)) ^ α), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (N : ℝ) (k + 2), ← Real.rpow_mul hN_pos.le]
      rw [hCsub_pow, hN1_pow, hN2_pow]
      have hN_pow_le : (N : ℝ) ^ (((k + 2 : ℝ) - E) * α) *
          (N : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (α * ((k + 1 : ℕ) : ℝ))) ≤ 1 := by
        rw [← Real.rpow_add hN_pos]
        refine Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 ?_
        have hexp : ((k + 2 : ℝ) - E) * α + ((k + 2 : ℕ) : ℝ) * (α * ((k + 1 : ℕ) : ℝ)) =
            -(k + 2 : ℝ) ^ 2 / (k + 1 : ℝ) := by
          have hE_eq : E = 2 * ((k + 2 : ℝ) ^ 2) := rfl
          rw [hE_eq]; dsimp [α]; push_cast; field_simp; ring
        rw [hexp]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      calc (2 ^ E) ^ α * (N : ℝ) ^ (((k + 2 : ℝ) - E) * α) *
            (C_sub ^ ((k + 1 : ℝ) * α) *
              (N : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (α * ((k + 1 : ℕ) : ℝ))))
          = C_tail *
              ((N : ℝ) ^ (((k + 2 : ℝ) - E) * α) *
                (N : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (α * ((k + 1 : ℕ) : ℝ)))) := by
            dsimp [C_tail]; ring
        _ ≤ C_tail * 1 := mul_le_mul_of_nonneg_left hN_pow_le (by positivity)
        _ = C_tail := mul_one _
    calc ∏ j : Fin (k + 2), G (mask j) b j ^ α
        ≤ ∏ j : Fin (k + 2),
            ((if j = j₀ then ENNReal.ofReal ((2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α)
              else ENNReal.ofReal ((C_sub * (N : ℝ) ^ (k + 2)) ^ α)) *
              (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α) :=
          Finset.prod_le_prod fun j _ ↦ hfactor j
      _ = (∏ j : Fin (k + 2),
            if j = j₀ then ENNReal.ofReal ((2 ^ E * (N : ℝ) ^ ((k + 2 : ℝ) - E)) ^ α)
            else ENNReal.ofReal ((C_sub * (N : ℝ) ^ (k + 2)) ^ α)) * RHS_prod :=
          Finset.prod_mul_distrib
      _ ≤ ENNReal.ofReal C_tail * RHS_prod := mul_le_mul_left hcoef _
  have hcard_b : (Fintype.card (Fin (k + 2) → Fin N) : ℝ≥0∞) =
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) := by
    simp [Fintype.card_pi, ENNReal.ofReal_pow hN_pos.le]
  have hvol_eq : ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal ((N : ℝ) ^ (k + 2)) =
      ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α
      ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ _ : Fin (k + 2) → Fin N, ENNReal.ofReal C_tail * RHS_prod :=
        mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hprod_b b) _
    _ = ENNReal.ofReal C_tail * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_b, ← hvol_eq]; ring

/-- Helper bounding the total shifted dual-box weight for a single cap `θ` against the parent
scale-`N^2` weighted cube average. -/
private lemma ballInflation_tube_weight_sum_single {k N : ℕ} {A C_t C_z : ℝ}
    {η : ℝ → ℝ} {σ : Fin k → ℝ} (hA : 1 ≤ A) (hN : 0 < N) (hC_t : 0 < C_t) (hC_z : 0 < C_z)
    (c_Q : EuclideanSpace ℝ (Fin (k + 2))) (M_fin : Finset (Fin (k + 2) → ℤ))
    (θ : EuclideanSpace ℝ (Fin (k + 1))) (g : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hr : A * (N : ℝ)⁻¹ ≠ 0) (ht : C_t * (N : ℝ)⁻¹ ^ 2 ≠ 0)
    (hloc_θ : ∀ m ∈ M_fin, ∀ (u : Fin (k + 2) → ℤ),
      ∀ z ∈ (fun w ↦ c_Q + adjointCLE (capAffineCLE (modelGrad η σ θ) hr ht) w) ''
        hypersurfaceCube (sepIV (m + u)) 1,
        1 + ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤ C_z * (1 + ‖sepIV u‖))
    (u : Fin (k + 2) → ℤ) :
    let E : ℝ := ballDecayExp k
    let q : ℝ := midExp k
    let L := capAffineCLE (modelGrad η σ θ) hr ht
    ∑ m ∈ M_fin,
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
        ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
          ‖g z‖ₑ ^ q ≤
    ENNReal.ofReal (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
      (1 + ‖sepIV u‖) ^ E) *
      weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q g ^ q := by
  intro E q L
  have hE0 : 0 ≤ E := (ballDecayExp_pos k).le
  have hq_pos : 0 < q := midExp_pos k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < C_t * (N : ℝ)⁻¹ ^ 2 := by positivity
  have hdet_eq : |LinearMap.det L.toLinearMap|⁻¹ =
      A ^ (k + 1) * C_t * (N : ℝ) ^ (-(k + 3 : ℝ)) := by
    dsimp [L]
    rw [det_capAffineCLE, abs_mul, abs_pow, abs_inv, abs_inv, abs_of_pos hr_pos,
      abs_of_pos ht_pos, mul_inv, inv_pow, inv_inv, inv_inv,
      mul_pow, ← Real.rpow_natCast (N : ℝ)⁻¹ (k + 1), ← Real.rpow_natCast (N : ℝ)⁻¹ 2,
      Real.inv_rpow hN_pos.le, Real.inv_rpow hN_pos.le,
      ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg hN_pos.le]
    have hexp : (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (-(2 : ℝ)) =
        (N : ℝ) ^ (-(k + 3 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    calc A ^ (k + 1) * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (C_t * (N : ℝ) ^ (-(2 : ℝ)))
        = A ^ (k + 1) * C_t * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (-(2 : ℝ))) := by
          ring
      _ = A ^ (k + 1) * C_t * (N : ℝ) ^ (-(k + 3 : ℝ)) := by rw [hexp]
  have hbox_w : ∀ m ∈ M_fin,
      ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
          ‖g z‖ₑ ^ q ≤
        ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
          ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
            ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z) := by
    intro m hm
    have hS_meas : MeasurableSet ((fun w ↦ c_Q + adjointCLE L w) ''
        hypersurfaceCube (sepIV (m + u)) 1) :=
      ((adjointCLE L).toHomeomorph.trans
        (Homeomorph.addLeft c_Q)).measurableEmbedding.measurableSet_image.mpr
        (isClosed_hypersurfaceCube _ _).measurableSet
    calc ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
            ‖g z‖ₑ ^ q
        ≤ ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
            ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
              (‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) := by
          refine setLIntegral_mono' hS_meas fun z hz ↦ ?_
          have hle := hloc_θ m hm u z hz
          have h1 : (1 : ℝ) ≤ (C_z * (1 + ‖sepIV u‖)) ^ E *
              sepPolyWt E c_Q ((N : ℝ) ^ 2) z := by
            rw [sepPolyWt_apply]
            have hrp : (C_z * (1 + ‖sepIV u‖)) ^ (-E) ≤
                (1 + ‖z - c_Q‖ / (N : ℝ) ^ 2) ^ (-E) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hE0)
            have hcan : (C_z * (1 + ‖sepIV u‖)) ^ E *
                (C_z * (1 + ‖sepIV u‖)) ^ (-E) = 1 := by
              rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
            calc (1 : ℝ) = (C_z * (1 + ‖sepIV u‖)) ^ E * (C_z * (1 + ‖sepIV u‖)) ^ (-E) :=
                  hcan.symm
              _ ≤ (C_z * (1 + ‖sepIV u‖)) ^ E * (1 + ‖z - c_Q‖ / (N : ℝ) ^ 2) ^ (-E) :=
                  mul_le_mul_of_nonneg_left hrp (by positivity)
          have h1e := ENNReal.ofReal_le_ofReal h1
          rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)] at h1e
          calc ‖g z‖ₑ ^ q = ‖g z‖ₑ ^ q * 1 := (mul_one _).symm
            _ ≤ ‖g z‖ₑ ^ q * (ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
                  ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) :=
                mul_le_mul_right h1e _
            _ = ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
                  (‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) := by ring
      _ = ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
            ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
              ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmeas_int : Measurable (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦
      ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) :=
    (g.continuous.eNorm.measurable.pow_const q).mul
      (measurable_ofReal_polyWeight (pow_pos hN_pos 2) c_Q)
  have hsum_boxes := sum_setLIntegral_affine_intCubes_le L c_Q M_fin u hmeas_int
  rw [weightedCubeAvg_rpow E c_Q ((N : ℝ) ^ 2) hq_pos]
  have hpow_N : A ^ (k + 1) * C_t * (N : ℝ) ^ (-(k + 3 : ℝ)) * (C_z * (1 + ‖sepIV u‖)) ^ E =
      (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) * (1 + ‖sepIV u‖) ^ E) *
        ((N : ℝ) ^ 2) ^ (-((k + 2 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow hC_z.le (by positivity), ← Real.rpow_natCast (N : ℝ) (k + 1),
      ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]
    have hN_id : (N : ℝ) ^ (-(k + 3 : ℝ)) =
        (N : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((2 : ℕ) * (-((k + 2 : ℕ) : ℝ))) := by
      rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    rw [hN_id]; ring
  calc ∑ m ∈ M_fin, ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
          ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
            ‖g z‖ₑ ^ q
      ≤ ∑ m ∈ M_fin, ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
          (ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
            ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
              ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_right (hbox_w m hm) _
    _ = ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
          ENNReal.ofReal ((C_z * (1 + ‖sepIV u‖)) ^ E) *
          ∑ m ∈ M_fin, ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) ''
            hypersurfaceCube (sepIV (m + u)) 1,
              ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ENNReal.ofReal (A ^ (k + 1) * C_t * (N : ℝ) ^ (-(k + 3 : ℝ)) *
            (C_z * (1 + ‖sepIV u‖)) ^ E) *
          ∫⁻ z, ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z) := by
        rw [hdet_eq, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right hsum_boxes _
    _ = ENNReal.ofReal (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
            (1 + ‖sepIV u‖) ^ E) *
          (ENNReal.ofReal (((N : ℝ) ^ 2) ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ z, ‖g z‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q ((N : ℝ) ^ 2) z)) := by
        rw [hpow_N, ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Pointwise shifted-tube domination of the single-direction body sum raised to `1 / (k + 1)`. -/
private lemma ballInflation_body_pt_bound {k N : ℕ} {M c_eta A C_loc : ℝ}
    {η : ℝ → ℝ} {σ : Fin k → ℝ} (hA : 1 ≤ A) (hN : 0 < N)
    (hη : IsModelCurve η M c_eta) (hσ : IsSignTuple σ) (hC_loc : 0 < C_loc)
    (c_Q c_B : EuclideanSpace ℝ (Fin (k + 2)))
    (M_fin : Finset (Fin (k + 2) → ℤ))
    (S : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : ∀ θ ∈ S,
      tsupport (𝓕 (g θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
          (hypersurfaceCube θ (A * (N : ℝ)⁻¹)))
    (hr : A * (N : ℝ)⁻¹ ≠ 0)
    (ht : (2 + (M + 1) * (k + 1 : ℝ) * A ^ 2) * (N : ℝ)⁻¹ ^ 2 ≠ 0)
    (hcov : ∀ θ ∈ S, ∀ y ∈ hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2),
      ∃ m ∈ M_fin,
        y ∈ (fun w ↦ c_Q + adjointCLE (capAffineCLE (modelGrad η σ θ) hr ht) w) ''
          hypersurfaceCube (sepIV m) 1)
    (hloc : ∀ (L : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
      (b : EuclideanSpace ℝ (Fin (k + 2))) (h : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
      tsupport (𝓕 (h : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        {ξ | L ξ + b ∈ hypersurfaceCube 0 1} →
      ∀ (x₀ y : EuclideanSpace ℝ (Fin (k + 2))),
        y ∈ (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube 0 1 →
        ‖h y‖ₑ ^ (midExp k) ≤ ENNReal.ofReal C_loc *
          ∑' u : Fin (k + 2) → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV u‖) ^
              (-(ballDecayExp k + ((k + 1 : ℝ) * (k + 3 : ℝ))))) *
              (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
                ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV u) 1,
                  ‖h z‖ₑ ^ (midExp k)))
    {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ hypersurfaceCube c_B (N : ℝ)) :
    let E : ℝ := ballDecayExp k
    let E_loc : ℝ := E + ((k + 1 : ℝ) * (k + 3 : ℝ))
    let q : ℝ := midExp k
    let α : ℝ := 1 / (k + 1 : ℝ)
    let R_tube : ℝ := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
    let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
    let Q_cut : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
    let L_of := fun θ ↦ capAffineCLE (modelGrad η σ θ) hr ht
    (∑ θ ∈ S, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
      ∫⁻ y in Q_cut, ‖g θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y)) ^ α ≤
    ENNReal.ofReal ((C_sub * C_loc) ^ α) *
      ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
        ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E * α)) *
          ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc * α)) *
            (∑ p : {θ // θ ∈ S} × {m // m ∈ M_fin},
              (ENNReal.ofReal |LinearMap.det (L_of p.1.val).toLinearMap|⁻¹ *
                ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of p.1.val) w) ''
                  hypersurfaceCube (sepIV (p.2.val + lu.2)) 1, ‖g p.1.val z‖ₑ ^ q) *
              (infTube (c_Q + adjointCLE (L_of p.1.val) (sepIV p.2.val) - (N : ℝ) • sepIV lu.1)
                (modelUnitNormal η σ p.1.val) (R_tube * (N : ℝ))).indicator 1 x) ^ α := by
  intro E E_loc q α R_tube C_sub Q_cut L_of
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ)) (by positivity)
  let T_ind : (Fin (k + 2) → ℤ) → (Fin (k + 2) → ℤ) → ℝ≥0∞ := fun l u ↦
    ∑ p : {θ // θ ∈ S} × {m // m ∈ M_fin},
      (ENNReal.ofReal |LinearMap.det (L_of p.1.val).toLinearMap|⁻¹ *
        ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of p.1.val) w) ''
          hypersurfaceCube (sepIV (p.2.val + u)) 1, ‖g p.1.val z‖ₑ ^ q) *
      (infTube (c_Q + adjointCLE (L_of p.1.val) (sepIV p.2.val) - (N : ℝ) • sepIV l)
        (modelUnitNormal η σ p.1.val) (R_tube * (N : ℝ))).indicator 1 x
  have hsum_le : ∑ θ ∈ S, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
        ∫⁻ y in Q_cut, ‖g θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) ≤
      ENNReal.ofReal (C_sub * C_loc) *
        ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
          ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E)) *
            ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc)) * T_ind lu.1 lu.2 := by
    calc ∑ θ ∈ S, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ y in Q_cut, ‖g θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y)
        ≤ ∑ θ ∈ S, ENNReal.ofReal (C_sub * C_loc) *
            ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ,
              ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
                ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) *
                  ∑ m ∈ M_fin,
                    (ENNReal.ofReal |LinearMap.det (L_of θ).toLinearMap|⁻¹ *
                      ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of θ) w) ''
                        hypersurfaceCube (sepIV (m + u)) 1, ‖g θ z‖ₑ ^ q) *
                    (infTube (c_Q + adjointCLE (L_of θ) (sepIV m) - (N : ℝ) • sepIV l)
                      (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x :=
          Finset.sum_le_sum fun θ hθ ↦
            pointwise_body_tube_bound hη hσ hA hN (g θ) (hsupp θ hθ) (hcov θ hθ) hC_loc hloc x hx
      _ = ENNReal.ofReal (C_sub * C_loc) *
            ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
              ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E)) *
                ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc)) * T_ind lu.1 lu.2 := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← sepC2_tsum_finset_sum]
          conv_lhs =>
            arg 1; ext l
            rw [← sepC2_tsum_finset_sum]
          conv_rhs => rw [tsum_prod']
          refine tsum_congr fun l ↦ tsum_congr fun u ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          exact (sum_subtype_finset_prod S M_fin (fun θ m ↦
            (ENNReal.ofReal |LinearMap.det (L_of θ).toLinearMap|⁻¹ *
              ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of θ) w) ''
                hypersurfaceCube (sepIV (m + u)) 1, ‖g θ z‖ₑ ^ q) *
            (infTube (c_Q + adjointCLE (L_of θ) (sepIV m) - (N : ℝ) • sepIV l)
              (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x)).symm
  calc (∑ θ ∈ S, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y in Q_cut, ‖g θ y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y)) ^ α
      ≤ (ENNReal.ofReal (C_sub * C_loc) *
          ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E)) *
              ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc)) * T_ind lu.1 lu.2) ^ α :=
        ENNReal.rpow_le_rpow hsum_le hα0.le
    _ = ENNReal.ofReal ((C_sub * C_loc) ^ α) *
          (∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E)) *
              ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc)) * T_ind lu.1 lu.2) ^ α := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le]
    _ ≤ ENNReal.ofReal ((C_sub * C_loc) ^ α) *
          ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            (ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E)) *
              ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc)) * T_ind lu.1 lu.2) ^ α :=
        mul_le_mul_right (ennreal_rpow_tsum_le_tsum_rpow hα0 hα1 _) _
    _ = ENNReal.ofReal ((C_sub * C_loc) ^ α) *
          ∑' lu : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            ENNReal.ofReal ((1 + ‖sepIV lu.1‖) ^ (-E * α)) *
              ENNReal.ofReal ((1 + ‖sepIV lu.2‖) ^ (-E_loc * α)) * T_ind lu.1 lu.2 ^ α := by
        congr 1; refine tsum_congr fun ⟨l, u⟩ ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]

/-- Single-shift Multilinear Kakeya evaluation for a fixed tuple `lu` of lattice shifts. -/
private lemma ballInflation_body_lu_bound {k N : ℕ} {ε A C_t C_z C_MK ν : ℝ}
    {η : ℝ → ℝ} {σ : Fin k → ℝ} (hε : 0 < ε) (hA : 1 ≤ A) (hN : 0 < N)
    (hC_t : 0 < C_t) (hC_z : 0 < C_z) (hC_MK : 0 < C_MK)
    (hbig : Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ) ≤ (N : ℝ))
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hdet : ∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
      (∀ j, θ j ∈ Θ j) →
      ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|)
    (c_Q : EuclideanSpace ℝ (Fin (k + 2)))
    (M_fin : Finset (Fin (k + 2) → ℤ))
    (a₀ : ∀ j : Fin (k + 2),
      ({θ // θ ∈ Θ j} × {m // m ∈ M_fin}) → EuclideanSpace ℝ (Fin (k + 2)))
    (W : ∀ j : Fin (k + 2), (Fin (k + 2) → ℤ) →
      ({θ // θ ∈ Θ j} × {m // m ∈ M_fin}) → ℝ≥0∞)
    (RHS : Fin (k + 2) → ℝ≥0∞)
    (hW_sum_le : ∀ (j : Fin (k + 2)) (u : Fin (k + 2) → ℤ),
      ∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin}, W j u p ≤
        ENNReal.ofReal (C_z ^ (ballDecayExp k) * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
          (1 + ‖sepIV u‖) ^ (ballDecayExp k)) * RHS j)
    (hMK : ∀ (R S : ℝ), 0 < R → R ≤ S →
      ∀ (ι : Fin (k + 2) → Type) [∀ j, Fintype (ι j)]
        (a : ∀ j, ι j → EuclideanSpace ℝ (Fin (k + 2)))
        (v : ∀ j, ι j → EuclideanSpace ℝ (Fin (k + 2)))
        (w : ∀ j, ι j → ℝ≥0∞),
        (∀ j i, ‖v j i‖ = 1) →
        (∀ κ : ∀ j, ι j, ν ≤ |(Matrix.of fun m j ↦ v j (κ j) m).det|) →
        ∀ c : EuclideanSpace ℝ (Fin (k + 2)),
          ∫⁻ x in hypersurfaceCube c S,
            ∏ j : Fin (k + 2),
              (∑ i : ι j, w j i * (infTube (a j i) (v j i) R).indicator 1 x) ^
                (1 / (k + 1 : ℝ)) ≤
            ENNReal.ofReal (C_MK * R ^ (k + 2) * (S / R) ^ ε) *
              ∏ j : Fin (k + 2), (∑ i : ι j, w j i) ^ (1 / (k + 1 : ℝ)))
    (lu : Fin (k + 2) → (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ)) :
    let E : ℝ := ballDecayExp k
    let E_loc : ℝ := E + ((k + 1 : ℝ) * (k + 3 : ℝ))
    let α : ℝ := 1 / (k + 1 : ℝ)
    let R_tube : ℝ := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
    ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2),
      ∏ j : Fin (k + 2),
        (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) *
            (∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin},
              W j (lu j).2 p *
                (infTube (a₀ j p - (N : ℝ) • sepIV (lu j).1)
                  (modelUnitNormal η σ p.1.val) (R_tube * (N : ℝ))).indicator 1 x) ^ α) ≤
    ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
      ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
      (∏ j : Fin (k + 2),
        (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
          ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α))) *
      ∏ j : Fin (k + 2), RHS j ^ α := by
  intro E E_loc α R_tube
  have hα0 : 0 < α := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR_tube_ge1 : 1 ≤ R_tube := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k + 1 : ℝ) :=
      Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ))
    have h2 : 0 ≤ Real.sqrt (k + 2 : ℝ) := Real.sqrt_nonneg _
    dsimp [R_tube]; linarith
  let T_j : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun j x ↦
    ∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin},
      W j (lu j).2 p *
        (infTube (a₀ j p - (N : ℝ) • sepIV (lu j).1)
          (modelUnitNormal η σ p.1.val) (R_tube * (N : ℝ))).indicator 1 x
  have hRS : R_tube * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hMK_app := hMK (R_tube * (N : ℝ)) ((N : ℝ) ^ 2) (by positivity) hRS
    (fun j ↦ {θ // θ ∈ Θ j} × {m // m ∈ M_fin})
    (fun j p ↦ a₀ j p - (N : ℝ) • sepIV (lu j).1)
    (fun j p ↦ modelUnitNormal η σ p.1.val)
    (fun j p ↦ W j (lu j).2 p)
    (fun j p ↦ norm_modelUnitNormal η σ p.1.val)
    (fun κ ↦ hdet (fun j ↦ (κ j).1.val) (fun j ↦ (κ j).1.property))
    c_Q
  have hSR_le : ((N : ℝ) ^ 2 / (R_tube * (N : ℝ))) ^ ε ≤ (N : ℝ) ^ ε := by
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hMK_clean : ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2),
        ∏ j : Fin (k + 2), T_j j x ^ α ≤
      ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ (k + 2) * (N : ℝ) ^ ε) *
        ∏ j : Fin (k + 2), (∑ p, W j (lu j).2 p) ^ α := by
    refine hMK_app.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [mul_pow]
    have hnn : 0 ≤ C_MK * (R_tube ^ (k + 2) * (N : ℝ) ^ (k + 2)) := by positivity
    nlinarith
  have hprod_W : ∏ j : Fin (k + 2), (∑ p, W j (lu j).2 p) ^ α ≤
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
        (∏ j : Fin (k + 2),
          (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))) *
        ∏ j : Fin (k + 2), RHS j ^ α := by
    calc ∏ j : Fin (k + 2), (∑ p, W j (lu j).2 p) ^ α
        ≤ ∏ j : Fin (k + 2),
            ((ENNReal.ofReal (N : ℝ) *
              (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
                ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))) * RHS j ^ α) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have h1 := ENNReal.rpow_le_rpow (hW_sum_le j (lu j).2) hα0.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le] at h1
          refine h1.trans_eq ?_
          congr 1
          rw [show C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
                (1 + ‖sepIV (lu j).2‖) ^ E =
              (N : ℝ) ^ (k + 1) * ((C_z ^ E * A ^ (k + 1) * C_t) *
                (1 + ‖sepIV (lu j).2‖) ^ E) by ring,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (N : ℝ) (k + 1), ← Real.rpow_mul hN_pos.le,
            show ((k + 1 : ℕ) : ℝ) * α = 1 by dsimp [α]; push_cast; field_simp,
            Real.rpow_one, ← Real.rpow_mul (by positivity),
            ENNReal.ofReal_mul hN_pos.le, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
            (∏ j : Fin (k + 2),
              (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
                ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))) *
            ∏ j : Fin (k + 2), RHS j ^ α := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hN_pos.le]
  have hmerge : (∏ j : Fin (k + 2),
        (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) *
      (∏ j : Fin (k + 2),
        (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))) =
      ∏ j : Fin (k + 2),
        (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
          ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hl_exp : -E * α = -(E / (k + 1 : ℝ)) := by dsimp [α]; ring
    have hu_exp : -E_loc * α + E * α = -((k + 3 : ℝ)) := by
      dsimp [E_loc, α]; field_simp; ring
    have hu_mul : ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) *
        ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)) =
        ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), hu_exp]
    rw [hl_exp]
    calc ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) *
          (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))
        = ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
            (ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) *
              ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α))) *
            ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) := by ring
      _ = _ := by rw [hu_mul]
  have hvol_merge : ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ (k + 2) * (N : ℝ) ^ ε) *
        ENNReal.ofReal ((N : ℝ) ^ (k + 2)) =
      ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hconst_ne_top : (∏ j : Fin (k + 2),
      (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
        ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2),
          ∏ j : Fin (k + 2),
            (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
              ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) * T_j j x ^ α)
      = (∏ j : Fin (k + 2),
          (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) *
        ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), ∏ j : Fin (k + 2), T_j j x ^ α := by
          have hfac : ∀ x,
              ∏ j : Fin (k + 2),
                (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
                  ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) * T_j j x ^ α) =
              (∏ j : Fin (k + 2),
                (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
                  ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) *
              ∏ j : Fin (k + 2), T_j j x ^ α := fun x ↦ Finset.prod_mul_distrib
          simp_rw [hfac]
          exact lintegral_const_mul' _ _ hconst_ne_top
    _ ≤ (∏ j : Fin (k + 2),
          (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) *
        (ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ (k + 2) * (N : ℝ) ^ ε) *
          (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
            (∏ j : Fin (k + 2),
              (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
                ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α)))) *
            ∏ j : Fin (k + 2), RHS j ^ α)) :=
        mul_le_mul_right (hMK_clean.trans (mul_le_mul_right hprod_W _)) _
    _ = (ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ (k + 2) * (N : ℝ) ^ ε) *
          ENNReal.ofReal ((N : ℝ) ^ (k + 2))) *
        ((∏ j : Fin (k + 2),
            (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
              ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)))) *
          (∏ j : Fin (k + 2),
            (ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) *
              ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (E * α))))) *
        ∏ j : Fin (k + 2), RHS j ^ α := by ring
    _ = ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
          (∏ j : Fin (k + 2),
            (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
              ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
              ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α))) *
          ∏ j : Fin (k + 2), RHS j ^ α := by
        rw [hvol_merge, hmerge]

/-- Product-lattice tail sum helper for `ballInflation_body_mask`. -/
private lemma ballInflation_lat_prod_bound {k : ℕ} {A C_t C_z C_lat1 C_lat2 : ℝ}
    (hA : 1 ≤ A) (hC_t : 0 < C_t) (hC_z : 0 < C_z) (hC_lat1 : 0 < C_lat1) (hC_lat2 : 0 < C_lat2)
    (hlat1_0 : ∑' l : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-(ballDecayExp k / (k + 1 : ℝ)))) ≤
        ENNReal.ofReal C_lat1)
    (hlat2_0 : ∑' u : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-((k + 3 : ℝ)))) ≤ ENNReal.ofReal C_lat2) :
    let E : ℝ := ballDecayExp k
    let α : ℝ := 1 / (k + 1 : ℝ)
    ∑' lu : Fin (k + 2) → (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
      ∏ j : Fin (k + 2),
        (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
          ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α)) ≤
    ENNReal.ofReal ((C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) ^ (k + 2)) := by
  intro E α
  let latTerm : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((1 + ‖sepIV p.1‖) ^ (-(E / (k + 1 : ℝ)))) *
      ENNReal.ofReal ((1 + ‖sepIV p.2‖) ^ (-((k + 3 : ℝ)))) *
      ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α)
  change ∑' lu : Fin (k + 2) → (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
      ∏ j : Fin (k + 2), latTerm (lu j) ≤ _
  rw [ennreal_tsum_pi_prod (fun _ p ↦ latTerm p)]
  calc ∏ _ : Fin (k + 2), ∑' p : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ), latTerm p
      ≤ ∏ _ : Fin (k + 2),
          ENNReal.ofReal (C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) := by
        refine Finset.prod_le_prod fun _ _ ↦ ?_
        rw [tsum_prod']
        have hstep : ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ, latTerm (l, u) =
            (∑' l : Fin (k + 2) → ℤ,
                ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-(E / (k + 1 : ℝ))))) *
              (∑' u : Fin (k + 2) → ℤ,
                ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-((k + 3 : ℝ))))) *
              ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α) := by
          simp_rw [latTerm, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]
        rw [hstep, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (mul_le_mul' hlat1_0 hlat2_0) _
    _ = ENNReal.ofReal ((C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) ^ (k + 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]

/-- Abstract subgrid integration lemma: if `G b ≤ C * ∑' i, F i x` on every subcube
`Q(subGridCenter c_Q N b, N)` of `Q(c_Q, N^2)`, then
`N^{k + 2} * ∑ b, G b ≤ C * ∑' i, ∫⁻ x in Q(c_Q, N^2), F i x`. -/
private lemma subgrid_lintegral_tsum_le {k N : ℕ} {ι : Type*} [Countable ι]
    (hN : 0 < N) (c_Q : EuclideanSpace ℝ (Fin (k + 2))) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (G : (Fin (k + 2) → Fin N) → ℝ≥0∞)
    (F : ι → EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i))
    (hpt : ∀ b : Fin (k + 2) → Fin N,
      ∀ x ∈ hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ),
        G b ≤ C * ∑' i, F i x) :
    ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ∑ b : Fin (k + 2) → Fin N, G b ≤
      C * ∑' i, ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), F i x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub : ∀ b : Fin (k + 2) → Fin N,
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * G b ≤
        C * ∫⁻ x in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
          ∑' i, F i x := fun b ↦ by
    calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * G b
        = ∫⁻ _ in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)), G b := by
            rw [setLIntegral_const, volume_interior_hypersurfaceCube _ hN_pos.le, mul_comm]
      _ ≤ ∫⁻ x in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
            C * ∑' i, F i x :=
            setLIntegral_mono' isOpen_interior.measurableSet fun x hx ↦ hpt b x (interior_subset hx)
      _ = C * ∫⁻ x in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
            ∑' i, F i x :=
            lintegral_const_mul' _ _ hC
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 2) → Fin N))
      (fun b ↦ interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ))) := fun b₁ _ b₂ _ hne ↦
    pairwiseDisjoint_interior_subGrid c_Q hN (Set.mem_univ _) (Set.mem_univ _) hne
  have hunion_sub : (⋃ b ∈ (Finset.univ : Finset (Fin (k + 2) → Fin N)),
      interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ))) ⊆
      hypersurfaceCube c_Q ((N : ℝ) ^ 2) :=
    Set.iUnion₂_subset fun b _ ↦
      interior_subset.trans (hypersurfaceCube_subGridCenter_subset c_Q b)
  calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ∑ b : Fin (k + 2) → Fin N, G b
      = ∑ b : Fin (k + 2) → Fin N, ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * G b :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ b : Fin (k + 2) → Fin N,
          C * ∫⁻ x in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
            ∑' i, F i x := Finset.sum_le_sum fun b _ ↦ hsub b
    _ = C * ∑ b ∈ (Finset.univ : Finset (Fin (k + 2) → Fin N)),
          ∫⁻ x in interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
            ∑' i, F i x := (Finset.mul_sum _ _ _).symm
    _ = C * ∫⁻ x in ⋃ b ∈ (Finset.univ : Finset (Fin (k + 2) → Fin N)),
          interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ)),
          ∑' i, F i x := by
        congr 1
        exact (lintegral_biUnion_finset hdisj (fun _ _ ↦ isOpen_interior.measurableSet) _).symm
    _ ≤ C * ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), ∑' i, F i x :=
        mul_le_mul_right (lintegral_mono_set hunion_sub) _
    _ = C * ∑' i, ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), F i x := by
        congr 1; exact lintegral_tsum fun i ↦ (hF i).aemeasurable

/-- Helper bounding the all-body mask `fun _ ↦ true` in the large-`N` regime `R_tube ≤ N` via
`subgrid_lintegral_tsum_le`, `ballInflation_body_pt_bound`, `ballInflation_tube_weight_sum_single`,
`ballInflation_body_lu_bound`, and `ballInflation_lat_prod_bound`. -/
private lemma ballInflation_body_mask {k N : ℕ} {ε M c_eta A ν C_z C_loc C_MK C_lat1 C_lat2 : ℝ}
    {η : ℝ → ℝ} {σ : Fin k → ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) (hN : 0 < N)
    (hη : IsModelCurve η M c_eta) (hσ : IsSignTuple σ)
    (hC_z : 0 < C_z) (hC_loc : 0 < C_loc) (hC_MK : 0 < C_MK)
    (hC_lat1 : 0 < C_lat1) (hC_lat2 : 0 < C_lat2)
    (hbig : Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ) ≤ (N : ℝ))
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hΘ : ∀ j, IsPartialCubeTiling (k + 1) (N : ℝ)⁻¹ (Θ j))
    (hdet : ∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
      (∀ j, θ j ∈ Θ j) →
      ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|)
    (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : ∀ j, ∀ θ ∈ Θ j,
      tsupport (𝓕 (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
          (hypersurfaceCube θ (A * (N : ℝ)⁻¹)))
    (c_Q : EuclideanSpace ℝ (Fin (k + 2)))
    (M_fin : Finset (Fin (k + 2) → ℤ))
    (hM_fin : ∀ (θ : EuclideanSpace ℝ (Fin (k + 1))), (∀ i, |θ i| ≤ 2) →
      let C_t : ℝ := 2 + (M + 1) * (k + 1 : ℝ) * A ^ 2
      let L := capAffineCLE (modelGrad η σ θ)
        (mul_pos (lt_of_lt_of_le zero_lt_one hA) (inv_pos.mpr (Nat.cast_pos.mpr hN))).ne'
        (mul_pos (by have := hη.1; positivity : 0 < C_t)
          (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2)).ne'
      (∀ y ∈ hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2),
        ∃ m ∈ M_fin, y ∈ (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1) ∧
      (∀ m ∈ M_fin, ∀ (u : Fin (k + 2) → ℤ),
        ∀ z ∈ (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
          1 + ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤ C_z * (1 + ‖sepIV u‖)))
    (hloc : ∀ (L : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
      (b : EuclideanSpace ℝ (Fin (k + 2))) (g : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
      tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        {ξ | L ξ + b ∈ hypersurfaceCube 0 1} →
      ∀ (x₀ y : EuclideanSpace ℝ (Fin (k + 2))),
        y ∈ (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube 0 1 →
        ‖g y‖ₑ ^ (midExp k) ≤ ENNReal.ofReal C_loc *
          ∑' u : Fin (k + 2) → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV u‖) ^
              (-(ballDecayExp k + ((k + 1 : ℝ) * (k + 3 : ℝ))))) *
              (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
                ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV u) 1,
                  ‖g z‖ₑ ^ (midExp k)))
    (hMK : ∀ (R S : ℝ), 0 < R → R ≤ S →
      ∀ (ι : Fin (k + 2) → Type) [∀ j, Fintype (ι j)]
        (a : ∀ j, ι j → EuclideanSpace ℝ (Fin (k + 2)))
        (v : ∀ j, ι j → EuclideanSpace ℝ (Fin (k + 2)))
        (w : ∀ j, ι j → ℝ≥0∞),
        (∀ j i, ‖v j i‖ = 1) →
        (∀ κ : ∀ j, ι j, ν ≤ |(Matrix.of fun m j ↦ v j (κ j) m).det|) →
        ∀ c : EuclideanSpace ℝ (Fin (k + 2)),
          ∫⁻ x in hypersurfaceCube c S,
            ∏ j : Fin (k + 2),
              (∑ i : ι j, w j i * (infTube (a j i) (v j i) R).indicator 1 x) ^
                (1 / (k + 1 : ℝ)) ≤
            ENNReal.ofReal (C_MK * R ^ (k + 2) * (S / R) ^ ε) *
              ∏ j : Fin (k + 2), (∑ i : ι j, w j i) ^ (1 / (k + 1 : ℝ)))
    (hlat1_0 : ∑' l : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-(ballDecayExp k / (k + 1 : ℝ)))) ≤
        ENNReal.ofReal C_lat1)
    (hlat2_0 : ∑' u : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-((k + 3 : ℝ)))) ≤ ENNReal.ofReal C_lat2) :
    let E : ℝ := ballDecayExp k
    let q : ℝ := midExp k
    let α : ℝ := 1 / (k + 1 : ℝ)
    let C_t : ℝ := 2 + (M + 1) * (k + 1 : ℝ) * A ^ 2
    let R_tube : ℝ := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
    let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
    let C_body : ℝ :=
      ((C_sub * C_loc) ^ α * C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) ^ (k + 2) *
        (C_MK * R_tube ^ (k + 2))
    let Q_cut : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
    ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
      ∑ b : Fin (k + 2) → Fin N,
        ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ y in Q_cut, ‖f j θ y‖ₑ ^ q *
              ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)) ^ α ≤
    ENNReal.ofReal (C_body * (N : ℝ) ^ ε) * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
      ∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α := by
  intro E q α C_t R_tube C_sub C_body Q_cut
  let E_loc : ℝ := E + ((k + 1 : ℝ) * (k + 3 : ℝ))
  have hM : 0 ≤ M := hη.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC_t_pos : 0 < C_t := by positivity
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < (2 + (M + 1) * (k + 1 : ℝ) * A ^ 2) * (N : ℝ)⁻¹ ^ 2 := by positivity
  let L_of := fun θ : EuclideanSpace ℝ (Fin (k + 1)) ↦
    capAffineCLE (modelGrad η σ θ) hr_pos.ne' ht_pos.ne'
  have hθ_bd : ∀ j, ∀ θ ∈ Θ j, ∀ i : Fin (k + 1), |θ i| ≤ 2 := fun j θ hθ i ↦
    (hΘ j).2.1 θ hθ
      (mem_hypersurfaceCube_iff.mpr fun l ↦ by rw [sub_self, abs_zero]; positivity) i
  let RHS_j : Fin (k + 2) → ℝ≥0∞ := fun j ↦
    ∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q
  let a₀ : ∀ j : Fin (k + 2),
      ({θ // θ ∈ Θ j} × {m // m ∈ M_fin}) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun _ p ↦ c_Q + adjointCLE (L_of p.1.val) (sepIV p.2.val)
  let W : ∀ (j : Fin (k + 2)), (Fin (k + 2) → ℤ) →
      ({θ // θ ∈ Θ j} × {m // m ∈ M_fin}) → ℝ≥0∞ := fun j u p ↦
    ENNReal.ofReal |LinearMap.det (L_of p.1.val).toLinearMap|⁻¹ *
      ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of p.1.val) w) ''
        hypersurfaceCube (sepIV (p.2.val + u)) 1, ‖f j p.1.val z‖ₑ ^ q
  have hW_sum_le : ∀ (j : Fin (k + 2)) (u : Fin (k + 2) → ℤ),
      ∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin}, W j u p ≤
        ENNReal.ofReal (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
          (1 + ‖sepIV u‖) ^ E) * RHS_j j := fun j u ↦ by
    calc ∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin}, W j u p
        = ∑ θ ∈ Θ j, ∑ m ∈ M_fin,
            ENNReal.ofReal |LinearMap.det (L_of θ).toLinearMap|⁻¹ *
              ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of θ) w) ''
                hypersurfaceCube (sepIV (m + u)) 1, ‖f j θ z‖ₑ ^ q :=
          sum_subtype_finset_prod (Θ j) M_fin fun θ m ↦
            ENNReal.ofReal |LinearMap.det (L_of θ).toLinearMap|⁻¹ *
              ∫⁻ z in (fun w ↦ c_Q + adjointCLE (L_of θ) w) ''
                hypersurfaceCube (sepIV (m + u)) 1, ‖f j θ z‖ₑ ^ q
      _ ≤ ∑ θ ∈ Θ j,
            ENNReal.ofReal (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
              (1 + ‖sepIV u‖) ^ E) *
              weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q :=
          Finset.sum_le_sum fun θ hθ ↦
            ballInflation_tube_weight_sum_single hA hN hC_t_pos hC_z c_Q M_fin θ (f j θ)
              hr_pos.ne' ht_pos.ne' (hM_fin θ (hθ_bd j θ hθ)).2 u
      _ = ENNReal.ofReal (C_z ^ E * A ^ (k + 1) * C_t * (N : ℝ) ^ (k + 1) *
            (1 + ‖sepIV u‖) ^ E) * RHS_j j := (Finset.mul_sum _ _ _).symm
  let F_lu : (Fin (k + 2) → (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ)) →
      EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun lu x ↦
    ∏ j : Fin (k + 2),
      (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-E * α)) *
        ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-E_loc * α)) *
        (∑ p : {θ // θ ∈ Θ j} × {m // m ∈ M_fin},
          W j (lu j).2 p *
          (infTube (a₀ j p - (N : ℝ) • sepIV (lu j).1)
            (modelUnitNormal η σ p.1.val) (R_tube * (N : ℝ))).indicator 1 x) ^ α)
  have hF_meas : ∀ lu, Measurable (F_lu lu) := fun lu ↦ by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    refine measurable_const.mul (Measurable.pow_const ?_ α)
    refine Finset.measurable_sum _ fun p _ ↦ ?_
    exact measurable_const.mul
      (measurable_const.indicator (measurableSet_infTube (norm_modelUnitNormal η σ p.1.val)))
  have hpt_all : ∀ b : Fin (k + 2) → Fin N,
      ∀ x ∈ hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ),
        (∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ y in Q_cut, ‖f j θ y‖ₑ ^ q *
              ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)) ^ α) ≤
        ENNReal.ofReal (((C_sub * C_loc) ^ α) ^ (k + 2)) * ∑' lu, F_lu lu x := fun b x hx ↦ by
    have hpt : ∀ j : Fin (k + 2),
        (∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y in Q_cut, ‖f j θ y‖ₑ ^ q *
            ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)) ^ α ≤
        ENNReal.ofReal ((C_sub * C_loc) ^ α) *
          ∑' p : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            ENNReal.ofReal ((1 + ‖sepIV p.1‖) ^ (-E * α)) *
              ENNReal.ofReal ((1 + ‖sepIV p.2‖) ^ (-E_loc * α)) *
              (∑ r : {θ // θ ∈ Θ j} × {m // m ∈ M_fin},
                W j p.2 r *
                (infTube (a₀ j r - (N : ℝ) • sepIV p.1)
                  (modelUnitNormal η σ r.1.val) (R_tube * (N : ℝ))).indicator 1 x) ^ α := fun j ↦
      ballInflation_body_pt_bound hA hN hη hσ hC_loc c_Q (subGridCenter c_Q N b)
        M_fin (Θ j) (f j) (hsupp j) hr_pos.ne' ht_pos.ne'
        (fun θ hθ ↦ (hM_fin θ (hθ_bd j θ hθ)).1) hloc hx
    refine (Finset.prod_le_prod fun j _ ↦ hpt j).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    exact (ennreal_tsum_pi_prod (fun j (p : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ)) ↦
      ENNReal.ofReal ((1 + ‖sepIV p.1‖) ^ (-E * α)) *
        ENNReal.ofReal ((1 + ‖sepIV p.2‖) ^ (-E_loc * α)) *
        (∑ r : {θ // θ ∈ Θ j} × {m // m ∈ M_fin},
          W j p.2 r *
          (infTube (a₀ j r - (N : ℝ) • sepIV p.1)
            (modelUnitNormal η σ r.1.val) (R_tube * (N : ℝ))).indicator 1 x) ^ α)).symm
  have hsum_int := subgrid_lintegral_tsum_le hN c_Q ENNReal.ofReal_ne_top _ F_lu hF_meas hpt_all
  have hlat_prod := ballInflation_lat_prod_bound hA hC_t_pos hC_z hC_lat1 hC_lat2 hlat1_0 hlat2_0
  have hlu_bd : ∀ lu, ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), F_lu lu x ≤
      ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
        (∏ j : Fin (k + 2),
          (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
            ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
            ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α))) *
        ∏ j : Fin (k + 2), RHS_j j ^ α := fun lu ↦
    ballInflation_body_lu_bound hε hA hN hC_t_pos hC_z hC_MK hbig Θ hdet
      c_Q M_fin a₀ W RHS_j hW_sum_le hMK lu
  have htsum_bd :
      ∑' lu, ∫⁻ x in hypersurfaceCube c_Q ((N : ℝ) ^ 2), F_lu lu x ≤
        ENNReal.ofReal (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
          (∑' lu : Fin (k + 2) → (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ),
            ∏ j : Fin (k + 2),
              (ENNReal.ofReal ((1 + ‖sepIV (lu j).1‖) ^ (-(E / (k + 1 : ℝ)))) *
                ENNReal.ofReal ((1 + ‖sepIV (lu j).2‖) ^ (-((k + 3 : ℝ)))) *
                ENNReal.ofReal ((C_z ^ E * A ^ (k + 1) * C_t) ^ α))) *
          ∏ j : Fin (k + 2), RHS_j j ^ α := by
    refine (tsum_le_tsum hlu_bd).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hC_body_eq :
      ((C_sub * C_loc) ^ α) ^ (k + 2) *
        (C_MK * R_tube ^ (k + 2) * (N : ℝ) ^ ε) *
        (C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) ^ (k + 2) =
      C_body * (N : ℝ) ^ ε := by
    dsimp [C_body]; rw [mul_pow, mul_pow, mul_pow]; ring
  have hreassoc : ∀ (a b c d e : ℝ≥0∞), a * (b * c * d * e) = a * b * d * c * e :=
    fun a b c d e ↦ by ring
  refine hsum_int.trans ?_
  refine (mul_le_mul_right htsum_bd _).trans ?_
  rw [hreassoc]
  refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hlat_prod _) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hC_body_eq]

/-- **Single-scale multilinear Kakeya ball inflation** at exponent `midExp k`: for any `k + 2`
`ν`-transverse families of `N⁻¹`-caps `Θ j` on a model hypersurface `modelPhase η σ` (`IsModelCurve
η M c_eta`, `IsSignTuple σ`) and cap-supported Schwartz functions `f j θ`, the `N^{k + 2}`-weighted
sum over side-`N` subcubes `subGridCenter c_Q N b` is bounded by `C * N ^ ε` times the parent
scale-`N^2` weighted cube average at `c_Q` with polynomial decay exponent `ballDecayExp k`. -/
theorem ballInflation_q_pow (k : ℕ) {ε M c_eta A ν : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (_hc : 0 < c_eta) (hA : 1 ≤ A) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1)))),
              (∀ j, IsPartialCubeTiling (k + 1) (N : ℝ)⁻¹ (Θ j)) →
              (∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
                (∀ j, θ j ∈ Θ j) →
                ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|) →
              ∀ (f : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                (∀ j, ∀ θ ∈ Θ j,
                  tsupport (𝓕 (f j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
                      (hypersurfaceCube θ (A * (N : ℝ)⁻¹))) →
                ∀ c_Q : EuclideanSpace ℝ (Fin (k + 2)),
                  ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
                    ∑ b : Fin (k + 2) → Fin N,
                      ∏ j : Fin (k + 2),
                        (∑ θ ∈ Θ j,
                          weightedCubeAvg (ballDecayExp k) (subGridCenter c_Q N b) (N : ℝ)
                            (midExp k) (f j θ) ^ (midExp k)) ^ (1 / (k + 1 : ℝ)) ≤
                  ENNReal.ofReal (C * (N : ℝ) ^ ε) *
                    ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
                      ∏ j : Fin (k + 2),
                        (∑ θ ∈ Θ j,
                          weightedCubeAvg (ballDecayExp k) c_Q ((N : ℝ) ^ 2)
                            (midExp k) (f j θ) ^ (midExp k)) ^ (1 / (k + 1 : ℝ)) := by
  let E : ℝ := ballDecayExp k
  let E_loc : ℝ := E + ((k + 1 : ℝ) * (k + 3 : ℝ))
  let q : ℝ := midExp k
  let α : ℝ := 1 / (k + 1 : ℝ)
  let C_t : ℝ := 2 + (M + 1) * (k + 1 : ℝ) * A ^ 2
  let R_tube : ℝ := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
  have hE0 : 0 ≤ E := (ballDecayExp_pos k).le
  have hEloc0 : 0 ≤ E_loc := by positivity
  have hq1 : 1 ≤ q := by linarith [midExp_gt_two k]
  have hq_pos : 0 < q := midExp_pos k
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ)) (by positivity)
  have hR_tube_pos : 0 < R_tube := by positivity
  have hC_t_pos : 0 < C_t := by positivity
  obtain ⟨C_z, hC_z, hcover_all⟩ := dualBox_cover_and_loc k (c_eta := c_eta) hM hA
  obtain ⟨C_loc, hC_loc, hloc⟩ := norm_rpow_le_tsum_box_average (n := k + 2) hq1 hEloc0
  obtain ⟨C_MK, hC_MK, hMK⟩ := multilinearKakeya_radius k hε hν
  obtain ⟨C_lat1, hC_lat1, hlat1⟩ :=
    tsum_polyWeight_intLattice_le (n := k + 2) (E := E / (k + 1 : ℝ))
      (by simpa [E] using dim_lt_ballDecayExp_div k)
  obtain ⟨C_lat2, hC_lat2, hlat2⟩ :=
    tsum_polyWeight_intLattice_le (n := k + 2) (E := (k + 3 : ℝ)) (by push_cast; linarith)
  have hlat1_0 : ∑' l : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-(E / (k + 1 : ℝ)))) ≤ ENNReal.ofReal C_lat1 := by
    simpa only [zero_sub, norm_neg] using hlat1 0
  have hlat2_0 : ∑' u : Fin (k + 2) → ℤ,
      ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-((k + 3 : ℝ)))) ≤ ENNReal.ofReal C_lat2 := by
    simpa only [zero_sub, norm_neg] using hlat2 0
  let C_sub : ℝ := (1 + Real.sqrt (k + 2 : ℕ)) ^ E
  let C_triv : ℝ := (C_sub * R_tube ^ (k + 2)) ^ ((k + 2 : ℝ) / (k + 1 : ℝ))
  let C_tail : ℝ := (2 ^ E) ^ α * C_sub ^ ((k + 1 : ℝ) * α)
  let C_body : ℝ :=
    ((C_sub * C_loc) ^ α * C_lat1 * C_lat2 * (C_z ^ E * A ^ (k + 1) * C_t) ^ α) ^ (k + 2) *
      (C_MK * R_tube ^ (k + 2))
  let C : ℝ := max C_triv (C_body + (2 : ℝ) ^ (k + 2) * C_tail)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_triv) (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN η hη σ hσ Θ hΘ hdet f hsupp c_Q ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_eps_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε.le
  by_cases hsmall : (N : ℝ) < R_tube
  · have hC_ge : C_triv ≤ C * (N : ℝ) ^ ε :=
      (le_max_left _ _).trans (le_mul_of_one_le_right hC_pos.le hN_eps_ge1)
    exact (ballInflation_small_N hN hsmall Θ f c_Q).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC_ge) _) _)
  push Not at hsmall
  let Q_cut : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
    hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
  have hQ_meas : MeasurableSet Q_cut := (isClosed_hypersurfaceCube _ _).measurableSet
  let G : Bool → (Fin (k + 2) → Fin N) → Fin (k + 2) → ℝ≥0∞ := fun flag b j ↦
    if flag then
      ∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
        ∫⁻ y in Q_cut, ‖f j θ y‖ₑ ^ q *
          ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)
    else
      ∑ θ ∈ Θ j, ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
        ∫⁻ y in Q_cutᶜ, ‖f j θ y‖ₑ ^ q *
          ENNReal.ofReal (sepPolyWt E (subGridCenter c_Q N b) (N : ℝ) y)
  have hG_split : ∀ b j,
      ∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q =
        G true b j + G false b j := fun b j ↦ by
    simp only [G, ↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [weightedCubeAvg_rpow E _ _ hq_pos, ← mul_add]
    congr 1
    rw [← lintegral_add_compl _ hQ_meas]
  have hprod_mask : ∀ b : Fin (k + 2) → Fin N,
      ∏ j : Fin (k + 2),
          (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α ≤
        ∑ mask : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), G (mask j) b j ^ α := fun b ↦ by
    calc ∏ j : Fin (k + 2),
            (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α
        ≤ ∏ j : Fin (k + 2), (G true b j ^ α + G false b j ^ α) :=
          Finset.prod_le_prod fun j _ ↦ by
            rw [hG_split b j]
            exact ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1
      _ = ∏ j : Fin (k + 2), ∑ flag : Bool, G flag b j ^ α := by
          refine Finset.prod_congr rfl fun j _ ↦ by simp
      _ = ∑ mask : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), G (mask j) b j ^ α :=
          Fintype.prod_sum fun j flag ↦ G flag b j ^ α
  let RHS_prod : ℝ≥0∞ :=
    ∏ j : Fin (k + 2),
      (∑ θ ∈ Θ j, weightedCubeAvg E c_Q ((N : ℝ) ^ 2) q (f j θ) ^ q) ^ α
  obtain ⟨M_fin, hM_fin_all⟩ := hcover_all N hN
  have hmask_body :
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
        ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G true b j ^ α ≤
      ENNReal.ofReal (C_body * (N : ℝ) ^ ε) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
    simpa only [G, ↓reduceIte] using
      ballInflation_body_mask hε hA hN hη hσ hC_z hC_loc hC_MK hC_lat1 hC_lat2 hsmall
        Θ hΘ hdet f hsupp c_Q M_fin (fun θ hθ ↦ hM_fin_all η hη σ hσ θ hθ c_Q) hloc hMK
        hlat1_0 hlat2_0
  let m_all : Fin (k + 2) → Bool := fun _ ↦ true
  have hrest : ∑ mask ∈ Finset.univ.erase m_all,
        ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k + 2) * C_tail * (N : ℝ) ^ ε) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
    have hterm : ∀ mask ∈ Finset.univ.erase m_all,
        ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α ≤
        ENNReal.ofReal C_tail * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
      intro mask hmask
      have hne : mask ≠ m_all := (Finset.mem_erase.mp hmask).1
      have hex : ∃ j₀, mask j₀ = false := by
        by_contra hall; push Not at hall
        exact hne (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
      exact ballInflation_tail_mask hN Θ f c_Q mask hex
    have hcard_le : ((Finset.univ.erase m_all).card : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have h1 : (Finset.univ.erase m_all).card ≤ Fintype.card (Fin (k + 2) → Bool) :=
        Finset.card_le_univ _
      have h2 : Fintype.card (Fin (k + 2) → Bool) = 2 ^ (k + 2) := by simp
      rw [h2] at h1
      exact_mod_cast h1
    calc ∑ mask ∈ Finset.univ.erase m_all, _
        ≤ ∑ _ ∈ Finset.univ.erase m_all,
            ENNReal.ofReal C_tail * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((Finset.univ.erase m_all).card : ℝ) * C_tail) *
            ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2) * C_tail * (N : ℝ) ^ ε) *
            ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
          refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
          have h1 : ((Finset.univ.erase m_all).card : ℝ) * C_tail ≤ (2 : ℝ) ^ (k + 2) * C_tail :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          exact h1.trans (le_mul_of_one_le_right (by positivity) hN_eps_ge1)
  have hsum_masks : ∑ mask : Fin (k + 2) → Bool,
        ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α ≤
      ENNReal.ofReal ((C_body + (2 : ℝ) ^ (k + 2) * C_tail) * (N : ℝ) ^ ε) *
        ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m_all)]
    calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
            ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G true b j ^ α +
          ∑ mask ∈ Finset.univ.erase m_all, _
        ≤ ENNReal.ofReal (C_body * (N : ℝ) ^ ε) * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) *
            RHS_prod +
          ENNReal.ofReal ((2 : ℝ) ^ (k + 2) * C_tail * (N : ℝ) ^ ε) *
            ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
          add_le_add hmask_body hrest
      _ = ENNReal.ofReal ((C_body + (2 : ℝ) ^ (k + 2) * C_tail) * (N : ℝ) ^ ε) *
            ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 3; ring
  have hC_ge : (C_body + (2 : ℝ) ^ (k + 2) * C_tail) * (N : ℝ) ^ ε ≤ C * (N : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N,
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ j, weightedCubeAvg E (subGridCenter c_Q N b) (N : ℝ) q (f j θ) ^ q) ^ α
      ≤ ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
          ∑ b : Fin (k + 2) → Fin N,
            ∑ mask : Fin (k + 2) → Bool, ∏ j : Fin (k + 2), G (mask j) b j ^ α :=
        mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hprod_mask b) _
    _ = ∑ mask : Fin (k + 2) → Bool,
          ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
            ∑ b : Fin (k + 2) → Fin N, ∏ j : Fin (k + 2), G (mask j) b j ^ α := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((C_body + (2 : ℝ) ^ (k + 2) * C_tail) * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod := hsum_masks
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (k + 2)) * RHS_prod :=
        mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC_ge) _) _

end MeasureTheory
