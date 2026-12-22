module

public import PaperLib.Probability.RandomMatrixUniversality.StrongLawBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.FluctuationAverage

/-!
# Strong Entrywise, Averaged, and Exterior Local Semicircle Laws

Pure-proof under standard Lean axioms of:
1. `exists_N0_strong_local_law_event`: strong entrywise and quadratic-averaged local law on
   `localLawDomain N τ τ⁻¹ τ⁻¹` via the Erdős--Yau--Yin fluctuation-averaging bootstrap.
2. `isAsymptoticallyDominated_averaged_local_law` (Clause 2): averaged trace local law
   `N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ (N Im z)⁻¹` on `localLawDomain N τ τ⁻¹ τ⁻¹`.
3. `isAsymptoticallyDominated_exterior_local_law` (Clause 3): exterior averaged local law
   `N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ exteriorLocalLawControl N z` on
   `exteriorLocalLawDomain`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 3: Unified probabilistic improvement pass (`strong_pass_of_prior`) -/

section StrongPassProb

/-- Per-point probability bound for (G1)--(G5) and (G6) in `strong_pass_of_prior`. -/
private theorem strong_pass_point_prob {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ τ δ K_p K_q D_good : ℝ} {p q : ℕ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN256 : 256 ≤ N)
    (hτ0 : 0 < τ) (hδ0 : 0 < δ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hKp1 : 1 ≤ K_p) (hKq1 : 1 ≤ K_q)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    (hLp_p : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom_p : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_p ^ m)
    (hLp_q : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) ((4 * q : ℕ) : ℝ≥0∞) P)
    (hmom_q : ∀ a b : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 4 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_q ^ m)
    {w : ℂ} (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹)
    {Bc Bn : ℝ} (hBc_nn : 0 ≤ Bc) (hΨ_le : localLawControl N w ≤ Bn)
    (hBc_hi : Bc ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hstep : Real.sqrt (Bc / ((N : ℝ) * w.im)) ≤ Bn)
    (hsmall_prior : 3 * (N : ℝ) ^ (δ - τ / 4) ≤
      min ((2 * (1 + 2 * τ⁻¹))⁻¹) (min (c₁ / 96) (1 / 2)))
    (hconst_off : 6 * (5 + 2 * τ⁻¹) ≤ (N : ℝ) ^ (3 * δ / 2))
    (hinvN_Φ : (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (3 * δ) * Bn) ^ 2)
    (hΦ_le1 : (N : ℝ) ^ (3 * δ) * Bn ≤ 1)
    (hweak_c_lo :
      (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) ≤ (2 * (1 + 2 * τ⁻¹))⁻¹ / 4)
    (hsmall_T :
      ((2 * p + 2 : ℕ) : ℝ) *
        (8 * ((N : ℝ) ^ (3 * δ) * Bn) ^ 2 / (2 * (1 + 2 * τ⁻¹))⁻¹) ≤
        min ((2 * (1 + 2 * τ⁻¹))⁻¹ / 2) ((N : ℝ) ^ (3 * δ) * Bn))
    (hDgood_ge : (4 * p * (10 * p + 8) + 4 * p * (2 * p + 2) + 4 : ℝ) ≤ D_good)
    (hCraw_le : (2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p) ≤ (N : ℝ) ^ 2)
    (hBq_le :
      let B_q := max K_q (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
      (5 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-D_good) / 2)
    (hprior_w :
      P.real {ω | ∃ i : Fin N,
        (N : ℝ) ^ δ * Bc <
          ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖} ≤
        (N : ℝ) ^ (-D_good) / 4)
    (hweak_w :
      P.real {ω |
        (∃ i : Fin N,
          (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 4) <
            ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖) ∨
        (∃ i j : Fin N, i ≠ j ∧
          (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) <
            ‖minorResolvent (H ω) ∅ w i j‖)} ≤
        (N : ℝ) ^ (-D_good) / 4) :
    let c_lo : ℝ := (2 * (1 + 2 * τ⁻¹))⁻¹
    let Φ : ℝ := (N : ℝ) ^ (3 * δ) * Bn
    P.real {ω |
      (∃ i : Fin N, (N : ℝ) ^ δ * Bc <
        ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ c_lo / 4 < ‖minorResolvent (H ω) ∅ w i j‖) ∨
      (∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ δ *
        Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖diagFluct H P ∅ w i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖offDiagBilinear H ∅ w i j ω‖) ∨
      ((N : ℝ) ^ δ * Φ ^ 2 <
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω)‖)} ≤
      (N : ℝ) ^ (-D_good) + fluctAvgConst p c_lo * (N : ℝ) ^ (-((2 * p : ℕ) : ℝ) * δ) := by
  intro c_lo Φ
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₁ : 0 < c₁ := hWd.1
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hWd.2.1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hw_dom := mem_localLawDomain_iff.mp hw
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hw_dom.2.1
  have hc_lo_pos : 0 < c_lo := by positivity
  have hΦ_pos : 0 < Φ :=
    lt_of_lt_of_le (by positivity)
      (mul_le_mul_of_nonneg_left
        ((inv_sqrt_mul_le_localLawControl (hN := Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
          hw_im).trans hΨ_le)
        (Real.rpow_nonneg hN_pos.le _))
  set B_q : ℝ := max K_q (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
  have hBq_nn : 0 ≤ B_q := le_trans (by positivity) (le_max_left _ _)
  -- Sets for (G1)--(G5)
  let S1 : Set Ω := {ω | ∃ i : Fin N, (N : ℝ) ^ δ * Bc <
    ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖}
  let S2 : Set Ω :=
    {ω | ∃ i j : Fin N, i ≠ j ∧ c_lo / 4 < ‖minorResolvent (H ω) ∅ w i j‖}
  let S3 : Set Ω := {ω | ∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖}
  let S4 : Set Ω := {ω | ∃ i : Fin N,
    (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
      ((N : ℝ) ^ 2 * w.im)) < ‖diagFluct H P ∅ w i ω‖}
  let S5 : Set Ω := {ω | ∃ i j : Fin N, i ≠ j ∧
    (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) w).trace.im /
      ((N : ℝ) ^ 2 * w.im)) < ‖offDiagBilinear H ∅ w i j ω‖}
  let S6 : Set Ω := {ω | (N : ℝ) ^ δ * Φ ^ 2 <
    ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω)‖}
  have hP2 : P.real S2 ≤ (N : ℝ) ^ (-D_good) / 4 := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans hweak_w
    rcases hω with ⟨i, j, hij, hgt⟩
    exact Or.inr ⟨i, j, hij, lt_of_le_of_lt hweak_c_lo hgt⟩
  have hP3 : P.real S3 ≤ (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S3 ⊆ ⋃ p : Fin N × Fin N,
        {ω | (N : ℝ) ^ δ / Real.sqrt N < ‖H ω p.1 p.2‖} := by
      intro ω ⟨i, j, h⟩; exact Set.mem_iUnion.mpr ⟨(i, j), h⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (ij : Fin N × Fin N) :
        P.real {ω | (N : ℝ) ^ δ / Real.sqrt N < ‖H ω ij.1 ij.2‖} ≤
          (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      have hLp2q : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω ij.1 ij.2)
          ((2 * q : ℕ) : ℝ≥0∞) P :=
        (hLp_q ij.1 ij.2).mono_exponent (by exact_mod_cast (by omega : 2 * q ≤ 4 * q))
      have hbd := measureReal_norm_entry_gt_le hN1 q hq1 (Real.rpow_pos_of_pos hN_pos δ)
        hLp2q (hmom_q ij.1 ij.2 (2 * q) (by omega) (by omega))
      exact hbd.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)) _)
    calc ∑ ij : Fin N × Fin N, P.real {ω | (N : ℝ) ^ δ / Real.sqrt N < ‖H ω ij.1 ij.2‖}
        ≤ ∑ _ : Fin N × Fin N, (B_q / (N : ℝ) ^ δ) ^ (2 * q) :=
          Finset.sum_le_sum fun ij _ ↦ hpt ij
      _ = (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
  have hP4 : P.real S4 ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S4 ⊆ ⋃ i : Fin N, {ω |
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖diagFluct H P ∅ w i ω‖} := by
      intro ω ⟨i, h⟩; exact Set.mem_iUnion.mpr ⟨i, h⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (i : Fin N) :
        P.real {ω | (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
            ((N : ℝ) ^ 2 * w.im)) < ‖diagFluct H P ∅ w i ω‖} ≤
          2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      have hbd := measureReal_norm_diagFluct_gt_le hW hN1 ∅ hw_im i q hq1 hKq1
        (Real.rpow_pos_of_pos hN_pos δ) (fun a ↦ hLp_q a i) (fun a ↦ hmom_q a i)
      have h1 : 16 * (q : ℝ) * (K_q ^ 2 + c₂) ≤ B_q :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : 2 * ((4 * q : ℝ) * K_q) ^ 2 ≤ B_q :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h1p := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
      have h2p := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
      linarith
    calc ∑ i : Fin N, _
        ≤ ∑ _ : Fin N, (2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * (N : ℝ) * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right hN_pos.le hN_ge1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_le (by norm_num)) (by positivity)
  have hP5 : P.real S5 ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S5 ⊆ ⋃ p : Fin N × Fin N, if p.1 ≠ p.2 then {ω |
        (N : ℝ) ^ δ *
          Real.sqrt ((minorResolvent (H ω) (insert p.2 (insert p.1 ∅)) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖offDiagBilinear H ∅ w p.1 p.2 ω‖} else ∅ := by
      intro ω ⟨i, j, hij, h⟩
      refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
      simpa [hij] using h
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (ij : Fin N × Fin N) :
        P.real (if ij.1 ≠ ij.2 then {ω |
            (N : ℝ) ^ δ * Real.sqrt
              ((minorResolvent (H ω) (insert ij.2 (insert ij.1 ∅)) w).trace.im /
                ((N : ℝ) ^ 2 * w.im)) < ‖offDiagBilinear H ∅ w ij.1 ij.2 ω‖} else ∅) ≤
          2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      split_ifs with hij
      · have hbd := measureReal_norm_offDiagBilinear_gt_le hW hN1 ∅ hw_im hij q hq1
          (by positivity) (Real.rpow_pos_of_pos hN_pos δ) (fun a ↦ hLp_q a ij.1)
          (fun b ↦ hLp_q b ij.2) (fun a ↦ hmom_q a ij.1) (fun b ↦ hmom_q b ij.2)
        have h2 : ((4 * q : ℝ) * K_q) ^ 2 ≤ B_q := by
          have h := (le_max_right (16 * (q : ℝ) * (K_q ^ 2 + c₂))
            (2 * ((4 * q : ℝ) * K_q) ^ 2)).trans (le_max_right K_q _)
          have hsq : 0 ≤ ((4 * q : ℝ) * K_q) ^ 2 := sq_nonneg _
          linarith
        have h2p := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
        have hnn : 0 ≤ (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by positivity
        linarith
      · rw [measureReal_empty]; positivity
    calc ∑ ij : Fin N × Fin N, _
        ≤ ∑ _ : Fin N × Fin N, (2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) :=
          Finset.sum_le_sum fun ij _ ↦ hpt ij
      _ = 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]; ring
  have hP15 : P.real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) ≤ (N : ℝ) ^ (-D_good) := by
    have hu : P.real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) ≤
        P.real S1 + P.real S2 + P.real S3 + P.real S4 + P.real S5 := by
      have h1 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4) S5
      have h2 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3) S4
      have h3 := measureReal_union_le (μ := P) (S1 ∪ S2) S3
      have h4 := measureReal_union_le (μ := P) S1 S2
      linarith
    linarith [hprior_w, hP2, hP3, hP4, hP5, hBq_le]
  -- Bound `μ.real (fluctGoodSet H P w 1 c_lo Φ)ᶜ ≤ N ^ (-D_good)`
  have hgood_compl :
      (Measure.pi (wignerEntryMeasures H P)).real (fluctGoodSet H P w 1 c_lo Φ)ᶜ ≤
        (N : ℝ) ^ (-D_good) := by
    refine (measureReal_fluctGoodSet_compl_le hW hw_im.ne' 1 c_lo Φ).trans ?_
    refine (measureReal_mono fun ω hω ↦ ?_).trans hP15
    by_contra hnot
    simp only [mem_union, not_or, S1, S2, S3, S4, S5, mem_ofPred_eq, not_exists, not_and,
      not_lt] at hnot
    have hpt := strong_pass_pointwise hW hN1 hδ0 hN_lo hw hBc_nn hΨ_le hBc_hi hstep
      (by simpa only [two_mul, add_assoc] using hsmall_prior)
      (by simpa only [two_mul, add_assoc] using hconst_off)
      hinvN_Φ hΦ_le1 ω hnot.1.1.1.1
      (fun i j hij ↦ by
        rw [show (2 * (1 + τ⁻¹ + τ⁻¹))⁻¹ / 4 = c_lo / 4 by dsimp only [c_lo]; ring]
        exact hnot.1.1.1.2 i j hij)
      hnot.1.1.2 hnot.1.2 hnot.2
    rw [show (2 * (1 + τ⁻¹ + τ⁻¹))⁻¹ = c_lo by dsimp only [c_lo]; ring] at hpt
    rcases hω with ⟨i, hi⟩ | ⟨i, j, hij, hgt⟩ | ⟨i, hi⟩
    · simp only [div_one] at hi; linarith [hpt.1 i]
    · simp only [one_pow, div_one] at hgt; linarith [hpt.2.2.1 i j hij]
    · linarith [hpt.2.2.2.1 i]
  -- Apply `measureReal_fluctuation_average_gt_le` to bound `P.real S6`
  have hP6 : P.real S6 ≤ fluctAvgConst p c_lo * (N : ℝ) ^ (-((2 * p : ℕ) : ℝ) * δ) := by
    have hδ_small :
        let μ := Measure.pi (wignerEntryMeasures H P)
        let M_inv : ℝ := ‖w‖ + K_p + ((N : ℝ) / |w.im|) * K_p ^ 2
        let M_raw : ℝ := (max 1 |w.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
        (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P w 1 c_lo Φ)ᶜ) ≤
          Φ ^ (2 * p * (2 * p + 2)) := by
      intro μ M_inv M_raw
      have hw_norm : ‖w‖ ≤ 2 * τ⁻¹ := by
        have h1 : ‖w‖ ≤ |w.re| + |w.im| := by
          calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
            _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |w.re| + |w.im| := by simp
        rw [abs_of_pos hw_im] at h1
        linarith [hw_dom.1, hw_dom.2.2]
      have hw_invN : (N : ℝ)⁻¹ ≤ |w.im| := by
        rw [abs_of_pos hw_im, ← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans hw_dom.2.1
      have hw_inv_le : |w.im|⁻¹ ≤ (N : ℝ) := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) hw_invN
      have hmax1 : max 1 |w.im|⁻¹ ≤ (N : ℝ) := max_le hN_ge1 hw_inv_le
      have hMinv_le : M_inv ≤ (2 * τ⁻¹ + K_p + K_p ^ 2) * (N : ℝ) ^ 2 := by
        dsimp only [M_inv]
        have hN_div : (N : ℝ) / |w.im| ≤ (N : ℝ) ^ 2 := by
          rw [div_eq_mul_inv, sq]; exact mul_le_mul_of_nonneg_left hw_inv_le hN_pos.le
        have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
        have h1 : 2 * τ⁻¹ + K_p ≤ (2 * τ⁻¹ + K_p) * (N : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hN2_ge1
        have h2 : (N : ℝ) / |w.im| * K_p ^ 2 ≤ K_p ^ 2 * (N : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hN_div (sq_nonneg K_p); linarith
        linarith
      have hmax2 : max 1 M_inv ≤ (2 * τ⁻¹ + K_p + K_p ^ 2) * (N : ℝ) ^ 2 := by
        refine max_le ?_ hMinv_le
        have h1 : (1 : ℝ) ≤ 2 * τ⁻¹ + K_p + K_p ^ 2 := by
          have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ0
          have hsq : 0 ≤ K_p ^ 2 := sq_nonneg K_p
          linarith
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN_ge1))
      have hMraw_le : M_raw ≤
          (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3) * (N : ℝ) ^ (10 * p + 8) := by
        dsimp only [M_raw]
        calc (max 1 |w.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
            ≤ (N : ℝ) ^ (2 * p + 2) *
                ((2 * τ⁻¹ + K_p + K_p ^ 2) * (N : ℝ) ^ 2) ^ (4 * p + 3) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hmax1 _)
                (pow_le_pow_left₀ (by positivity) hmax2 _) (by positivity) (by positivity)
          _ = (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3) * (N : ℝ) ^ (10 * p + 8) := by
              rw [mul_pow, ← pow_mul, ← mul_assoc, mul_comm ((N : ℝ) ^ (2 * p + 2)), mul_assoc,
                ← pow_add]
              congr 2; omega
      have h2M_le : (2 * M_raw) ^ (2 * p) ≤
          (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * p * (10 * p + 8)) := by
        calc (2 * M_raw) ^ (2 * p)
            ≤ (2 * ((2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3) * (N : ℝ) ^ (10 * p + 8))) ^
                (2 * p) :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hMraw_le (by norm_num)) _
          _ = (2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p) *
                (N : ℝ) ^ (2 * p * (10 * p + 8)) := by
              rw [← mul_assoc, mul_pow, ← pow_mul, mul_comm (10 * p + 8)]
          _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * p * (10 * p + 8)) :=
              mul_le_mul_of_nonneg_right hCraw_le (by positivity)
      have hsqrt_le : Real.sqrt (μ.real (fluctGoodSet H P w 1 c_lo Φ)ᶜ) ≤
          (N : ℝ) ^ (-(D_good / 2)) := by
        calc Real.sqrt (μ.real (fluctGoodSet H P w 1 c_lo Φ)ᶜ)
            ≤ Real.sqrt ((N : ℝ) ^ (-D_good)) := Real.sqrt_le_sqrt hgood_compl
          _ = (N : ℝ) ^ (-(D_good / 2)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      have hinvN_Φ1 : (N : ℝ)⁻¹ ≤ Φ :=
        hinvN_Φ.trans (by rw [sq]; exact mul_le_of_le_one_right hΦ_pos.le hΦ_le1)
      have hΦpow : (N : ℝ) ^ (-((2 * p * (2 * p + 2) : ℕ) : ℝ)) ≤
          Φ ^ (2 * p * (2 * p + 2)) := by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hinvN_Φ1 _
      calc (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P w 1 c_lo Φ)ᶜ)
          ≤ ((N : ℝ) ^ 2 * (N : ℝ) ^ (2 * p * (10 * p + 8))) * (N : ℝ) ^ (-(D_good / 2)) :=
            mul_le_mul h2M_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (N : ℝ) ^ ((2 : ℝ) + ((2 * p * (10 * p + 8) : ℕ) : ℝ) - D_good / 2) := by
            rw [← Real.rpow_natCast (N : ℝ) 2,
              ← Real.rpow_natCast (N : ℝ) (2 * p * (10 * p + 8)),
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1
        _ ≤ (N : ℝ) ^ (-((2 * p * (2 * p + 2) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; linarith)
        _ ≤ Φ ^ (2 * p * (2 * p + 2)) := hΦpow
    have hfl := measureReal_fluctuation_average_gt_le hW hN1 hKp1 hp1 hLp_p hmom_p
      hw_im.ne' (r := 1) (c_lo := c_lo) (Φ := Φ) (t := (N : ℝ) ^ δ * Φ ^ 2)
      le_rfl hc_lo_pos hΦ_pos hΦ_le1 (by positivity) hinvN_Φ hsmall_T hδ_small
    refine hfl.trans_eq ?_
    congr 1
    have hdiv : Φ ^ 2 / ((N : ℝ) ^ δ * Φ ^ 2) = (N : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg hN_pos.le]
      field_simp [hΦ_pos.ne', (Real.rpow_pos_of_pos hN_pos δ).ne']
    rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hsub_all : {ω |
      (∃ i : Fin N, (N : ℝ) ^ δ * Bc <
        ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ c_lo / 4 < ‖minorResolvent (H ω) ∅ w i j‖) ∨
      (∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ δ *
        Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖diagFluct H P ∅ w i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)) < ‖offDiagBilinear H ∅ w i j ω‖) ∨
      ((N : ℝ) ^ δ * Φ ^ 2 <
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω)‖)} ⊆
      (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) ∪ S6 := by
    intro ω hω
    rcases hω with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    · exact Or.inl (Or.inl (Or.inr h4))
    · exact Or.inl (Or.inr h5)
    · exact Or.inr h6
  exact ((measureReal_mono hsub_all).trans (measureReal_union_le _ _)).trans
    (add_le_add hP15 hP6)

/-- Fixed-`N` vertical-chain probability bound for one fluctuation-averaging improvement pass. -/
theorem strong_pass_chain_prob {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ τ ε δ D K_p K_q D_good : ℝ} {p q : ℕ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN256 : 256 ≤ N)
    (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / 16) (hδ0 : 0 < δ) (hδε : 16 * δ ≤ ε)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hKp1 : 1 ≤ K_p) (hKq1 : 1 ≤ K_q)
    (hp_exp : D + 10 ≤ ((2 * p : ℕ) : ℝ) * δ)
    (hDgood_ge : 4 * (p : ℝ) * (10 * p + 8) + 4 * (p : ℝ) * (2 * p + 2) + 4 ≤ D_good)
    (hD_le : D + 9 ≤ D_good)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    (hLp_p : ∀ a b : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
      ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom_p : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_p ^ m)
    (hLp_q : ∀ a b : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
      ((4 * q : ℕ) : ℝ≥0∞) P)
    (hmom_q : ∀ a b : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 4 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_q ^ m)
    (Bc Bn : ℂ → ℝ)
    (hB_lo : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹, localLawControl N w ≤ Bn w)
    (hB_curr_nn : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹, 0 ≤ Bc w)
    (hB_curr_hi : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹, Bc w ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hB_next_anti : ∀ E η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      (E : ℂ) + (η₁ : ℂ) * Complex.I ∈ localLawDomain N τ τ⁻¹ τ⁻¹ →
      (E : ℂ) + (η₂ : ℂ) * Complex.I ∈ localLawDomain N τ τ⁻¹ τ⁻¹ →
      Bn ((E : ℂ) + (η₂ : ℂ) * Complex.I) ≤ Bn ((E : ℂ) + (η₁ : ℂ) * Complex.I))
    (hB_step : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹, Real.sqrt (Bc w / ((N : ℝ) * w.im)) ≤ Bn w)
    (hsmall_prior : 3 * (N : ℝ) ^ (δ - τ / 4) ≤
      min ((2 * (1 + 2 * τ⁻¹))⁻¹) (min (c₁ / 96) (1 / 2)))
    (hconst_off : 6 * (5 + 2 * τ⁻¹) ≤ (N : ℝ) ^ (3 * δ / 2))
    (hinvN_Φ : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (3 * δ) * Bn w) ^ 2)
    (hΦ_le1 : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹, (N : ℝ) ^ (3 * δ) * Bn w ≤ 1)
    (hsmall_T : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      ((2 * p + 2 : ℕ) : ℝ) * (8 * ((N : ℝ) ^ (3 * δ) * Bn w) ^ 2 / (2 * (1 + 2 * τ⁻¹))⁻¹) ≤
        min ((2 * (1 + 2 * τ⁻¹))⁻¹ / 2) ((N : ℝ) ^ (3 * δ) * Bn w))
    (hweak_c_lo : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) ≤ (2 * (1 + 2 * τ⁻¹))⁻¹ / 4)
    (hCy_le : (40 / c₁) * (1 + 2 * c₂ + c₂ / (2 * (1 + 2 * τ⁻¹))⁻¹ + c₃) + 5 ≤
      (N : ℝ) ^ (ε / 2))
    (hCr_le : 2 * (1 + 2 * c₂ + c₂ / (2 * (1 + 2 * τ⁻¹))⁻¹) + 6 * c₃ +
      (40 / c₁) * (2 + 80 / c₁) *
        (1 + 2 * c₂ + c₂ / (2 * (1 + 2 * τ⁻¹))⁻¹ + c₃) ^ 2 ≤ (N : ℝ) ^ δ)
    (hCraw_le : (2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p) ≤ (N : ℝ) ^ 2)
    (hBq_le :
      let B_q : ℝ := max K_q
        (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
      (5 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-D_good) / 2)
    (hfl_le : fluctAvgConst p (2 * (1 + 2 * τ⁻¹))⁻¹ ≤ (N : ℝ))
    (hch_le : 2 * (τ⁻¹ + 2) ≤ (N : ℝ))
    (hpr : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      P.real {ω | ∃ i : Fin N, (N : ℝ) ^ δ * Bc w <
        ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖} ≤
        (N : ℝ) ^ (-(D_good + 1)))
    (hwk : ∀ w ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      P.real {ω |
          (∃ i : Fin N, (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 4) <
            ‖minorResolvent (H ω) ∅ w i i - resolventTransform (semicircleReal 0 1) w‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) <
            ‖minorResolvent (H ω) ∅ w i j‖)} ≤
        (N : ℝ) ^ (-(D_good + 1)))
    {z : ℂ} (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
    P.real {ω |
      (∃ i : Fin N, (N : ℝ) ^ ε * Bn z <
        ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ ε * Bn z < ‖minorResolvent (H ω) ∅ z i j‖) ∨
      (5 * (N : ℝ) ^ (ε / 2) * Bn z <
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖) ∨
      (4 * (N : ℝ) ^ (ε / 2) * Bn z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
        2 * ((N : ℝ) ^ (ε / 2) * Bn z) ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            (minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖)} ≤
      (N : ℝ) ^ (-D) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge256 : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  let c_lo : ℝ := (2 * (1 + 2 * τ⁻¹))⁻¹
  have hz_dom := mem_localLawDomain_iff.mp hz
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz_dom.2.1
  let M_ch : ℕ := Nat.ceil (τ⁻¹ * (N : ℝ) ^ 3)
  have hMch_ge : τ⁻¹ * (N : ℝ) ^ 3 ≤ (M_ch : ℝ) := Nat.le_ceil _
  have hMch_pos : (0 : ℝ) < M_ch := lt_of_lt_of_le (by positivity) hMch_ge
  let η_ch : Fin (M_ch + 1) → ℝ := fun k ↦
    τ⁻¹ - ((k : ℕ) : ℝ) / (M_ch : ℝ) * (τ⁻¹ - z.im)
  let z_ch : Fin (M_ch + 1) → ℂ := fun k ↦ (z.re : ℂ) + (η_ch k : ℂ) * Complex.I
  have hre_ch (k : Fin (M_ch + 1)) : (z_ch k).re = z.re := by simp [z_ch]
  have him_ch (k : Fin (M_ch + 1)) : (z_ch k).im = η_ch k := by simp [z_ch]
  have him0 : (z_ch 0).im = τ⁻¹ := by simp [z_ch, η_ch]
  have hz_last : z_ch (Fin.last M_ch) = z := by
    apply Complex.ext
    · simp [z_ch]
    · simp [z_ch, η_ch, div_self hMch_pos.ne']
  have hz_ch_dom (k : Fin (M_ch + 1)) : z_ch k ∈ localLawDomain N τ τ⁻¹ τ⁻¹ := by
    rw [mem_localLawDomain_iff, hre_ch, him_ch]
    dsimp only [η_ch]
    have hk_le : ((k : ℕ) : ℝ) / (M_ch : ℝ) ≤ 1 :=
      (div_le_one hMch_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
    have hdiff_nn : 0 ≤ τ⁻¹ - z.im := sub_nonneg.mpr hz_dom.2.2
    have hfrac_nn : 0 ≤ ((k : ℕ) : ℝ) / (M_ch : ℝ) := by positivity
    have hprod_le : ((k : ℕ) : ℝ) / (M_ch : ℝ) * (τ⁻¹ - z.im) ≤ τ⁻¹ - z.im :=
      mul_le_of_le_one_left hdiff_nn hk_le
    have hprod_nn : 0 ≤ ((k : ℕ) : ℝ) / (M_ch : ℝ) * (τ⁻¹ - z.im) :=
      mul_nonneg hfrac_nn hdiff_nn
    exact ⟨hz_dom.1, by linarith [hz_dom.2.1], by linarith⟩
  have him_anti (k : Fin M_ch) : (z_ch k.succ).im ≤ (z_ch k.castSucc).im := by
    rw [him_ch, him_ch]; dsimp only [η_ch]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hdiff_nn : 0 ≤ τ⁻¹ - z.im := sub_nonneg.mpr hz_dom.2.2
    have hdiv : ((k : ℕ) : ℝ) / (M_ch : ℝ) ≤ (((k : ℕ) : ℝ) + 1) / (M_ch : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hMch_pos.le
    have hmul := mul_le_mul_of_nonneg_right hdiv hdiff_nn
    linarith
  have him_step (k : Fin M_ch) :
      (z_ch k.castSucc).im - (z_ch k.succ).im ≤ ((N : ℝ) ^ 3)⁻¹ := by
    rw [him_ch, him_ch]; dsimp only [η_ch]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : (τ⁻¹ - ((k : ℕ) : ℝ) / (M_ch : ℝ) * (τ⁻¹ - z.im)) -
        (τ⁻¹ - (((k : ℕ) : ℝ) + 1) / (M_ch : ℝ) * (τ⁻¹ - z.im)) =
        (τ⁻¹ - z.im) / (M_ch : ℝ) := by ring
    rw [hsub]
    calc (τ⁻¹ - z.im) / (M_ch : ℝ)
        ≤ τ⁻¹ / (M_ch : ℝ) := div_le_div_of_nonneg_right (by linarith) hMch_pos.le
      _ ≤ τ⁻¹ / (τ⁻¹ * (N : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMch_ge
      _ = ((N : ℝ) ^ 3)⁻¹ := by field_simp [(inv_pos.mpr hτ0).ne', hN_pos.ne']
  let Bad (k : Fin (M_ch + 1)) : Set Ω :=
    {ω |
      (∃ i : Fin N, (N : ℝ) ^ δ * Bc (z_ch k) <
        ‖minorResolvent (H ω) ∅ (z_ch k) i i -
          resolventTransform (semicircleReal 0 1) (z_ch k)‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ c_lo / 4 < ‖minorResolvent (H ω) ∅ (z_ch k) i j‖) ∨
      (∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ δ *
          Real.sqrt ((minorResolvent (H ω) (insert i ∅) (z_ch k)).trace.im /
            ((N : ℝ) ^ 2 * (z_ch k).im)) < ‖diagFluct H P ∅ (z_ch k) i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ *
          Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) (z_ch k)).trace.im /
            ((N : ℝ) ^ 2 * (z_ch k).im)) < ‖offDiagBilinear H ∅ (z_ch k) i j ω‖) ∨
      ((N : ℝ) ^ δ * ((N : ℝ) ^ (3 * δ) * Bn (z_ch k)) ^ 2 <
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ (z_ch k) i ω)‖)}
  have hsub_chain : {ω |
      (∃ i : Fin N, (N : ℝ) ^ ε * Bn z <
        ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ ε * Bn z < ‖minorResolvent (H ω) ∅ z i j‖) ∨
      (5 * (N : ℝ) ^ (ε / 2) * Bn z <
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖) ∨
      (4 * (N : ℝ) ^ (ε / 2) * Bn z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
        2 * ((N : ℝ) ^ (ε / 2) * Bn z) ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            (minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖)} ⊆
      ⋃ k : Fin (M_ch + 1), Bad k := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Bad, mem_ofPred_eq, not_or, not_exists, not_and,
      not_lt] at hnot
    have hch := strong_pass_chain hW hN256 hτ0 hδ0 hδε hN_lo
      (E_max := τ⁻¹) (η_max := τ⁻¹)
      hB_lo hB_curr_nn hB_curr_hi hB_next_anti hB_step
      (by simpa only [two_mul, add_assoc] using hsmall_prior)
      (by simpa only [two_mul, add_assoc] using hconst_off)
      hinvN_Φ hΦ_le1
      (by simpa only [two_mul, add_assoc] using hCy_le)
      (by simpa only [two_mul, add_assoc] using hCr_le)
      z_ch hz_ch_dom hre_ch
      (by rw [him0]; exact (le_inv_comm₀ (by norm_num) hτ0).mpr (by simpa [one_div] using hτ_le))
      hz_last him_anti him_step ω
      (fun k ↦ (hnot k).1)
      (fun k i j hij ↦ by
        rw [show (2 * (1 + τ⁻¹ + τ⁻¹))⁻¹ / 4 = c_lo / 4 by dsimp only [c_lo]; ring]
        exact (hnot k).2.1 i j hij)
      (hnot 0).2.2.1 (fun k ↦ (hnot k).2.2.2.1)
      (fun k ↦ (hnot k).2.2.2.2.1) (fun k ↦ (hnot k).2.2.2.2.2)
    rcases hω with ⟨i, hi⟩ | ⟨i, j, hij, hgt⟩ | havg | ⟨hbig, hsharp⟩
    · linarith [hch.1 i]
    · linarith [hch.2.1 i j hij]
    · linarith [hch.2.2.1]
    · linarith [hch.2.2.2 hbig]
  have hbad_pt (k : Fin (M_ch + 1)) : P.real (Bad k) ≤ 2 * (N : ℝ) ^ (-(D + 9)) := by
    have hpr_k : P.real {ω | ∃ i : Fin N, (N : ℝ) ^ δ * Bc (z_ch k) <
        ‖minorResolvent (H ω) ∅ (z_ch k) i i -
          resolventTransform (semicircleReal 0 1) (z_ch k)‖} ≤ (N : ℝ) ^ (-D_good) / 4 := by
      refine (hpr (z_ch k) (hz_ch_dom k)).trans ?_
      rw [show -(D_good + 1) = -D_good + (-1 : ℝ) by ring, Real.rpow_add hN_pos,
        Real.rpow_neg_one, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le _)
      exact inv_anti₀ (by norm_num) (by linarith)
    have hwk_k : P.real {ω |
          (∃ i : Fin N, (N : ℝ) ^ δ * ((N : ℝ) * (z_ch k).im) ^ (-(1 : ℝ) / 4) <
            ‖minorResolvent (H ω) ∅ (z_ch k) i i -
              resolventTransform (semicircleReal 0 1) (z_ch k)‖) ∨
          (∃ i j : Fin N, i ≠ j ∧
            (N : ℝ) ^ δ * ((N : ℝ) * (z_ch k).im) ^ (-(1 : ℝ) / 2) <
            ‖minorResolvent (H ω) ∅ (z_ch k) i j‖)} ≤ (N : ℝ) ^ (-D_good) / 4 := by
      refine (hwk (z_ch k) (hz_ch_dom k)).trans ?_
      rw [show -(D_good + 1) = -D_good + (-1 : ℝ) by ring, Real.rpow_add hN_pos,
        Real.rpow_neg_one, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le _)
      exact inv_anti₀ (by norm_num) (by linarith)
    have hpt := strong_pass_point_prob hW hN256 hτ0 hδ0 hp1 hq1 hKp1 hKq1 hN_lo
      hLp_p hmom_p hLp_q hmom_q
      (hz_ch_dom k) (hB_curr_nn _ (hz_ch_dom k)) (hB_lo _ (hz_ch_dom k))
      (hB_curr_hi _ (hz_ch_dom k)) (hB_step _ (hz_ch_dom k))
      hsmall_prior hconst_off (hinvN_Φ _ (hz_ch_dom k)) (hΦ_le1 _ (hz_ch_dom k))
      (hweak_c_lo _ (hz_ch_dom k)) (hsmall_T _ (hz_ch_dom k)) hDgood_ge hCraw_le
      hBq_le hpr_k hwk_k
    have h1 : (N : ℝ) ^ (-D_good) ≤ (N : ℝ) ^ (-(D + 9)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have h2 : fluctAvgConst p c_lo * (N : ℝ) ^ (-((2 * p : ℕ) : ℝ) * δ) ≤
        (N : ℝ) ^ (-(D + 9)) := by
      calc fluctAvgConst p c_lo * (N : ℝ) ^ (-((2 * p : ℕ) : ℝ) * δ)
          ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((2 * p : ℕ) : ℝ) * δ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hfl_le (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (1 - ((2 * p : ℕ) : ℝ) * δ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(D + 9)) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    exact hpt.trans (by linarith)
  have hMch_le : ((M_ch + 1 : ℕ) : ℝ) ≤ (τ⁻¹ + 2) * (N : ℝ) ^ 3 := by
    have hlt : (M_ch : ℝ) < τ⁻¹ * (N : ℝ) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_ge1
    rw [Nat.cast_add, Nat.cast_one]; linarith
  calc P.real _
      ≤ P.real (⋃ k : Fin (M_ch + 1), Bad k) := measureReal_mono hsub_chain
    _ ≤ ∑ k : Fin (M_ch + 1), P.real (Bad k) := measureReal_iUnion_fintype_le Bad
    _ ≤ ∑ _ : Fin (M_ch + 1), (2 * (N : ℝ) ^ (-(D + 9))) :=
        Finset.sum_le_sum fun k _ ↦ hbad_pt k
    _ = ((M_ch + 1 : ℕ) : ℝ) * (2 * (N : ℝ) ^ (-(D + 9))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((τ⁻¹ + 2) * (N : ℝ) ^ 3) * (2 * (N : ℝ) ^ (-(D + 9))) :=
        mul_le_mul_of_nonneg_right hMch_le (by positivity)
    _ = (2 * (τ⁻¹ + 2)) * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(D + 9))) := by
        rw [show (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) by norm_cast]; ring
    _ ≤ (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(D + 9))) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = (N : ℝ) ^ (4 - (D + 9)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)

/-- **Unified fluctuation-averaging improvement pass**: given a prior entrywise diagonal bound
`‖G_{ii} - m_sc‖ ≺ B_curr`, delivers the improved strong entrywise AND quadratic averaged
bounds at scale `B_next` uniformly on `localLawDomain N τ τ⁻¹ τ⁻¹` (`0 < τ ≤ 1/16`). -/
theorem strong_pass_of_prior
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / 16)
    (B_curr B_next : ℕ → ℂ → ℝ)
    (hB_lo : ∀ N, 1 ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      localLawControl N z ≤ B_next N z)
    (hB_curr_nn : ∀ N, 1 ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      0 ≤ B_curr N z)
    (hB_curr_hi : ∀ N, 1 ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      B_curr N z ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hB_next_hi : ∀ N, 1 ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      B_next N z ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hB_next_anti : ∀ N, 1 ≤ N → ∀ E η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      ((E : ℂ) + (η₁ : ℂ) * Complex.I) ∈ localLawDomain N τ τ⁻¹ τ⁻¹ →
      ((E : ℂ) + (η₂ : ℂ) * Complex.I) ∈ localLawDomain N τ τ⁻¹ τ⁻¹ →
      B_next N ((E : ℂ) + (η₂ : ℂ) * Complex.I) ≤
        B_next N ((E : ℂ) + (η₁ : ℂ) * Complex.I))
    (hB_step : ∀ N, 1 ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      Real.sqrt (B_curr N z / ((N : ℝ) * z.im)) ≤ B_next N z)
    (hprior : ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
        (P N).real {ω | ∃ i : Fin N,
          (N : ℝ) ^ ε * B_curr N z <
            ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖} ≤
          (N : ℝ) ^ (-D))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (P N).real {ω |
        (∃ i : Fin N, (N : ℝ) ^ ε * B_next N z <
          ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
        (∃ i j : Fin N, i ≠ j ∧
          (N : ℝ) ^ ε * B_next N z < ‖minorResolvent (H N ω) ∅ z i j‖) ∨
        (5 * (N : ℝ) ^ (ε / 2) * B_next N z <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖) ∨
        (4 * (N : ℝ) ^ (ε / 2) * B_next N z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
          2 * ((N : ℝ) ^ (ε / 2) * B_next N z) ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ <
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              (minorResolvent (H N ω) ∅ z i i -
                resolventTransform (semicircleReal 0 1) z)‖)} ≤
        (N : ℝ) ^ (-D) := by
  have hWd1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  have hc₁ : 0 < c₁ := hWd1.1
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hWd1.2.1
  have hc₃ : 0 ≤ c₃ := hWd1.2.2.1
  have hτ_Ioo : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ0, by linarith⟩
  let δ : ℝ := min (ε / 16) (τ / 100)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : 16 * δ ≤ ε := by linarith [min_le_left (ε / 16) (τ / 100)]
  have hδτ : 100 * δ ≤ τ := by linarith [min_le_right (ε / 16) (τ / 100)]
  let c_lo : ℝ := (2 * (1 + 2 * τ⁻¹))⁻¹
  have hc_lo_pos : 0 < c_lo := by positivity
  obtain ⟨p, hp_gt⟩ := exists_nat_gt ((D + 10) / (2 * δ))
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < p := lt_trans (by positivity) hp_gt; simp [h] at this
  have hp_exp : D + 10 ≤ ((2 * p : ℕ) : ℝ) * δ := by
    have h1 := ((div_lt_iff₀ (by positivity)).mp hp_gt).le
    push_cast; linarith
  obtain ⟨K_p, hKp1, hKpmom⟩ :=
    hasUniformMoments_le_pow hmom (M := 8 * p * (4 * p + 3))
      (Nat.mul_pos (Nat.mul_pos (by omega) hp1) (by omega))
  let D_good : ℝ := max (4 * p * (10 * p + 8) + 4 * p * (2 * p + 2) + 4 : ℝ) (D + 9)
  have hDgood_pos : 0 < D_good := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨q, hq_gt⟩ := exists_nat_gt ((D_good + 10) / (2 * δ))
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < q := lt_trans (by positivity) hq_gt; simp [h] at this
  have hq_exp : D_good + 10 ≤ (2 * (q : ℝ)) * δ := by
    have h1 := ((div_lt_iff₀ (by positivity)).mp hq_gt).le
    linarith
  obtain ⟨K_q, hKq1, hKqmom⟩ := hasUniformMoments_le_pow hmom (M := 4 * q) (by omega)
  let B_q : ℝ := max K_q (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
  -- Prior and weak N₀ thresholds
  obtain ⟨N_pr, hN_pr⟩ := hprior hδ0 (show 0 < D_good + 1 by positivity)
  obtain ⟨N_wk, hN_wk⟩ := exists_N0_weak_resolvent_event hW hmom hτ_Ioo hδ0
    (show 0 < D_good + 1 by positivity)
  -- Explicit asymptotic thresholds via `exists_nat_mul_rpow_neg_le` and `exists_nat_gt`
  obtain ⟨N_lo, hN_lo_gt⟩ := exists_nat_gt (2 * (c₁ + c₂ + c₃) / min (c₁ / 16) 1)
  obtain ⟨N_sm, hN_sm⟩ := exists_nat_mul_rpow_neg_le (C := 3) (a := τ / 4 - δ)
    (b := min c_lo (min (c₁ / 96) (1 / 2))) (by linarith)
    (lt_min hc_lo_pos (lt_min (by positivity) (by norm_num)))
  obtain ⟨N_off, hN_off⟩ := exists_nat_mul_rpow_neg_le (C := 6 * (5 + 2 * τ⁻¹))
    (a := 3 * δ / 2) (b := 1) (by positivity) zero_lt_one
  obtain ⟨N_inv, hN_inv⟩ := exists_nat_mul_rpow_neg_le (C := 1 + 2 * τ⁻¹)
    (a := 3 * δ) (b := 1) (by positivity) zero_lt_one
  let C_T : ℝ := max 3 (3 * (((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) +
    ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2)))
  obtain ⟨N_T, hN_T⟩ := exists_nat_mul_rpow_neg_le (C := C_T) (a := τ / 5) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N_wkc, hN_wkc⟩ := exists_nat_mul_rpow_neg_le (C := 1)
    (a := τ / 2 - δ) (b := c_lo / 4) (by linarith) (by positivity)
  let C_y : ℝ := (40 / c₁) * (1 + 2 * c₂ + c₂ / c_lo + c₃) + 5
  let C_r : ℝ := 2 * (1 + 2 * c₂ + c₂ / c_lo) + 6 * c₃ +
    (40 / c₁) * (2 + 80 / c₁) * (1 + 2 * c₂ + c₂ / c_lo + c₃) ^ 2
  obtain ⟨N_Cy, hN_Cy⟩ := exists_nat_mul_rpow_neg_le (C := C_y) (a := ε / 2) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N_Cr, hN_Cr⟩ := exists_nat_mul_rpow_neg_le (C := C_r) (a := δ) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N_raw, hN_raw⟩ :=
    exists_nat_gt ((2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p))
  obtain ⟨N_Bq, hN_Bq⟩ := exists_nat_gt (10 * B_q ^ (2 * q))
  obtain ⟨N_fl, hN_fl⟩ := exists_nat_gt (fluctAvgConst p c_lo)
  obtain ⟨N_ch, hN_ch⟩ := exists_nat_gt (2 * (τ⁻¹ + 2))
  let N₀ : ℕ := max 256 (max N_pr (max N_wk (max N_lo (max N_sm (max N_off (max N_inv
    (max N_T (max N_wkc (max N_Cy (max N_Cr (max N_raw (max N_Bq (max N_fl N_ch)))))))))))))
  refine ⟨N₀, fun N hN z hz ↦ ?_⟩
  -- Unpack all N ≥ N_i
  have hN256 : 256 ≤ N := (le_max_left _ _).trans hN
  have h1 := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge256 : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hNpr : N_pr ≤ N := (le_max_left _ _).trans h1
  have h2 := (le_max_right _ _).trans h1
  have hNwk : N_wk ≤ N := (le_max_left _ _).trans h2
  have h3 := (le_max_right _ _).trans h2
  have hNlo_le : N_lo ≤ N := (le_max_left _ _).trans h3
  have h4 := (le_max_right _ _).trans h3
  have hNsm : N_sm ≤ N := (le_max_left _ _).trans h4
  have h5 := (le_max_right _ _).trans h4
  have hNoff : N_off ≤ N := (le_max_left _ _).trans h5
  have h6 := (le_max_right _ _).trans h5
  have hNinv : N_inv ≤ N := (le_max_left _ _).trans h6
  have h7 := (le_max_right _ _).trans h6
  have hNT : N_T ≤ N := (le_max_left _ _).trans h7
  have h8 := (le_max_right _ _).trans h7
  have hNwkc : N_wkc ≤ N := (le_max_left _ _).trans h8
  have h9 := (le_max_right _ _).trans h8
  have hNCy : N_Cy ≤ N := (le_max_left _ _).trans h9
  have h10 := (le_max_right _ _).trans h9
  have hNCr : N_Cr ≤ N := (le_max_left _ _).trans h10
  have h11 := (le_max_right _ _).trans h10
  have hNraw : N_raw ≤ N := (le_max_left _ _).trans h11
  have h12 := (le_max_right _ _).trans h11
  have hNBq : N_Bq ≤ N := (le_max_left _ _).trans h12
  have h13 := (le_max_right _ _).trans h12
  have hNfl : N_fl ≤ N := (le_max_left _ _).trans h13
  have hNch : N_ch ≤ N := (le_max_right _ _).trans h13
  -- Convert thresholds to exact inequalities
  have hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1 := by
    have hlt : 2 * (c₁ + c₂ + c₃) / min (c₁ / 16) 1 < (N : ℝ) :=
      lt_of_lt_of_le hN_lo_gt (Nat.cast_le.mpr hNlo_le)
    have hmin_pos : 0 < min (c₁ / 16) 1 := lt_min (by positivity) zero_lt_one
    rw [div_lt_iff₀ hmin_pos] at hlt; rw [div_le_iff₀ hN_pos]; linarith
  have hsmall_prior : 3 * (N : ℝ) ^ (δ - τ / 4) ≤ min c_lo (min (c₁ / 96) (1 / 2)) := by
    have h := hN_sm N hNsm
    rwa [show -(τ / 4 - δ) = δ - τ / 4 by ring] at h
  have hconst_off : 6 * (5 + 2 * τ⁻¹) ≤ (N : ℝ) ^ (3 * δ / 2) := by
    have h := hN_off N hNoff
    have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (3 * δ / 2))
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hmul
    exact hmul
  have hCy_le : C_y ≤ (N : ℝ) ^ (ε / 2) := by
    have h := hN_Cy N hNCy
    have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (ε / 2))
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hmul
    exact hmul
  have hCr_le : C_r ≤ (N : ℝ) ^ δ := by
    have h := hN_Cr N hNCr
    have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le δ)
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hmul
    exact hmul
  have hCraw_le :
      (2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p) ≤ (N : ℝ) ^ 2 := by
    have h1 : (2 * (2 * τ⁻¹ + K_p + K_p ^ 2) ^ (4 * p + 3)) ^ (2 * p) ≤ (N : ℝ) :=
      (lt_of_lt_of_le hN_raw (Nat.cast_le.mpr hNraw)).le
    exact h1.trans (by rw [sq]; exact le_mul_of_one_le_right hN_pos.le hN_ge1)
  have hBq_le :
      (5 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-D_good) / 2 := by
    have h1 : 10 * B_q ^ (2 * q) ≤ (N : ℝ) := (lt_of_lt_of_le hN_Bq (Nat.cast_le.mpr hNBq)).le
    have hpow : (B_q / (N : ℝ) ^ δ) ^ (2 * q) =
        B_q ^ (2 * q) * (N : ℝ) ^ (-(2 * (q : ℝ) * δ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((N : ℝ) ^ δ), ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_neg hN_pos.le]
      congr 2; push_cast; ring
    rw [hpow]
    have hmul : (5 * (B_q ^ (2 * q) * (N : ℝ) ^ (-(2 * (q : ℝ) * δ)))) * (N : ℝ) ^ 2 =
        (10 * B_q ^ (2 * q)) *
          ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 * (q : ℝ) * δ))) / 2 := by
      rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by norm_cast]; ring
    rw [hmul]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc (10 * B_q ^ (2 * q)) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 * (q : ℝ) * δ)))
        ≤ (N : ℝ) ^ (1 : ℝ) *
            ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 * (q : ℝ) * δ))) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (N : ℝ) ^ (3 - 2 * (q : ℝ) * δ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-D_good) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hinvN_Φ (w : ℂ) (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
      (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (3 * δ) * B_next N w) ^ 2 := by
    have hw_dom := mem_localLawDomain_iff.mp hw
    have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hw_dom.2.1
    have hw_norm : ‖w‖ ≤ 2 * τ⁻¹ := by
      have h : ‖w‖ ≤ |w.re| + |w.im| := by
        calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |w.re| + |w.im| := by simp
      rw [abs_of_pos hw_im] at h
      linarith [hw_dom.1, hw_dom.2.2]
    have h1 := inv_sqrt_mul_le_localLawControl
      (hN := Nat.lt_of_lt_of_le Nat.zero_lt_one hN1) hw_im
    have h2 : 1 + 2 * τ⁻¹ ≤ (N : ℝ) ^ (3 * δ) := by
      have h := hN_inv N hNinv
      have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (3 * δ))
      rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
        mul_one] at hm
      exact hm
    have h3 : (Real.sqrt N)⁻¹ ≤ (N : ℝ) ^ (3 * δ) * B_next N w := by
      have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      calc (Real.sqrt N)⁻¹
          = (1 + ‖w‖) * (Real.sqrt N * (1 + ‖w‖))⁻¹ := by
            have : 0 < 1 + ‖w‖ := by positivity
            field_simp [hspos.ne', this.ne']
        _ ≤ (N : ℝ) ^ (3 * δ) * B_next N w :=
            mul_le_mul (by linarith) (h1.trans (hB_lo N hN1 w hw)) (by positivity) (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) h3 2
    rwa [inv_pow, Real.sq_sqrt hN_pos.le] at hsq
  have hΦ_upper (w : ℂ) (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
      (N : ℝ) ^ (3 * δ) * B_next N w ≤ 3 * (N : ℝ) ^ (-(τ / 5)) := by
    calc (N : ℝ) ^ (3 * δ) * B_next N w
        ≤ (N : ℝ) ^ (3 * δ) * (3 * (N : ℝ) ^ (-(τ / 4))) :=
          mul_le_mul_of_nonneg_left (hB_next_hi N hN1 w hw) (Real.rpow_nonneg hN_pos.le _)
      _ = 3 * (N : ℝ) ^ (3 * δ - τ / 4) := by
          rw [← mul_assoc, mul_comm ((N : ℝ) ^ (3 * δ)) 3, mul_assoc, ← Real.rpow_add hN_pos,
            sub_eq_add_neg]
      _ ≤ 3 * (N : ℝ) ^ (-(τ / 5)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
  have hΦ_le1 (w : ℂ) (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
      (N : ℝ) ^ (3 * δ) * B_next N w ≤ 1 := by
    have hCT : (3 : ℝ) ≤ C_T := le_max_left _ _
    exact (hΦ_upper w hw).trans
      ((mul_le_mul_of_nonneg_right hCT (Real.rpow_nonneg hN_pos.le _)).trans (hN_T N hNT))
  have hsmall_T (w : ℂ) (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
      ((2 * p + 2 : ℕ) : ℝ) * (8 * ((N : ℝ) ^ (3 * δ) * B_next N w) ^ 2 / c_lo) ≤
        min (c_lo / 2) ((N : ℝ) ^ (3 * δ) * B_next N w) := by
    set Φ := (N : ℝ) ^ (3 * δ) * B_next N w
    have hΦ_nn : 0 ≤ Φ :=
      mul_nonneg (Real.rpow_nonneg hN_pos.le _)
        ((localLawControl_nonneg
          (lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _)
            (mem_localLawDomain_iff.mp hw).2.1).le).trans (hB_lo N hN1 w hw))
    have hΦ_1 : Φ ≤ 1 := hΦ_le1 w hw
    have hT_bd : (((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) +
        ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2)) * Φ ≤ 1 := by
      have hCT : 3 * (((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) +
          ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2)) ≤ C_T := le_max_right _ _
      calc _ * Φ
          ≤ _ * (3 * (N : ℝ) ^ (-(τ / 5))) :=
            mul_le_mul_of_nonneg_left (hΦ_upper w hw) (by positivity)
        _ = (3 * (((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) +
              ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2))) * (N : ℝ) ^ (-(τ / 5)) := by ring
        _ ≤ C_T * (N : ℝ) ^ (-(τ / 5)) :=
            mul_le_mul_of_nonneg_right hCT (Real.rpow_nonneg hN_pos.le _)
        _ ≤ 1 := hN_T N hNT
    rw [add_mul] at hT_bd
    refine le_min ?_ ?_
    · have h1 : ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2) * Φ ≤ 1 := by
        have hnn : 0 ≤ ((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) * Φ := by positivity
        linarith
      have h2 : Φ ^ 2 ≤ Φ := by rw [sq]; exact mul_le_of_le_one_right hΦ_nn hΦ_1
      calc ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo)
          = (c_lo / 2) * (((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2) * Φ ^ 2) := by
            field_simp [hc_lo_pos.ne']; ring
        _ ≤ (c_lo / 2) * (((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2) * Φ) := by gcongr
        _ ≤ (c_lo / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c_lo / 2 := mul_one _
    · have h1 : ((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) * Φ ≤ 1 := by
        have hnn : 0 ≤ ((2 * p + 2 : ℕ) : ℝ) * (16 / c_lo ^ 2) * Φ := by positivity
        linarith
      calc ((2 * p + 2 : ℕ) : ℝ) * (8 * Φ ^ 2 / c_lo)
          = (((2 * p + 2 : ℕ) : ℝ) * (8 / c_lo) * Φ) * Φ := by ring
        _ ≤ 1 * Φ := mul_le_mul_of_nonneg_right h1 hΦ_nn
        _ = Φ := one_mul _
  have hweak_c_lo (w : ℂ) (hw : w ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
      (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) ≤ c_lo / 4 := by
    have hw_im : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im := (mem_localLawDomain_iff.mp hw).2.1
    have hNη_ge : (N : ℝ) ^ τ ≤ (N : ℝ) * w.im := by
      calc (N : ℝ) ^ τ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_one]
        _ ≤ (N : ℝ) * w.im := mul_le_mul_of_nonneg_left hw_im hN_pos.le
    have hNη_pos : 0 < (N : ℝ) * w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos τ) hNη_ge
    have hpow_le : ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2) ≤ (N : ℝ) ^ (-(τ / 2)) := by
      have h1 : (N : ℝ) ^ (τ / 2) ≤ ((N : ℝ) * w.im) ^ ((1 : ℝ) / 2) := by
        rw [show τ / 2 = τ * (1 / 2 : ℝ) by ring, Real.rpow_mul hN_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos τ).le hNη_ge (by norm_num)
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hNη_pos.le,
        Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) h1
    calc (N : ℝ) ^ δ * ((N : ℝ) * w.im) ^ (-(1 : ℝ) / 2)
        ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (-(τ / 2)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hN_pos.le _)
      _ = 1 * (N : ℝ) ^ (-(τ / 2 - δ)) := by
          rw [one_mul, ← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ c_lo / 4 := hN_wkc N hNwkc
  have hfl_le : fluctAvgConst p c_lo ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN_fl (Nat.cast_le.mpr hNfl)).le
  have hch_le : 2 * (τ⁻¹ + 2) ≤ (N : ℝ) := (lt_of_lt_of_le hN_ch (Nat.cast_le.mpr hNch)).le
  exact strong_pass_chain_prob (hW N hN1) hN256 hτ0 hτ_le hδ0 hδε hp1 hq1 hKp1 hKq1 hp_exp
    (le_max_left _ _) (le_max_right _ _) hN_lo
    (fun a b ↦ (hKpmom N hN1 a b).1) (fun a b ↦ (hKpmom N hN1 a b).2)
    (fun a b ↦ (hKqmom N hN1 a b).1)
    (fun a b m hm2 hm4 ↦ (hKqmom N hN1 a b).2 m (by omega) hm4)
    (B_curr N) (B_next N) (hB_lo N hN1) (hB_curr_nn N hN1) (hB_curr_hi N hN1)
    (hB_next_anti N hN1) (hB_step N hN1) hsmall_prior hconst_off hinvN_Φ hΦ_le1 hsmall_T
    hweak_c_lo hCy_le hCr_le hCraw_le hBq_le hfl_le hch_le
    (hN_pr N hNpr) (hN_wk N hNwk) hz

end StrongPassProb

/-! ### Section 4: Bootstrap induction, strong entrywise law, Clause 2, and Clause 3 -/

section MainStrongLaws

/-- Induction on `k : ℕ`: `‖G_{ii}(z) - m_sc(z)‖ ≺ strongBootScale N z k` on
`localLawDomain N τ τ⁻¹ τ⁻¹` (`0 < τ ≤ 1/16`). -/
theorem exists_N0_strongBoot_event
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / 16) (k : ℕ) :
    ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
        (P N).real {ω | ∃ i : Fin N,
          (N : ℝ) ^ ε * strongBootScale N z k <
            ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖} ≤
          (N : ℝ) ^ (-D) := by
  induction k with
  | zero =>
    intro ε D hε hD
    obtain ⟨N₀, hN₀⟩ :=
      exists_N0_weak_resolvent_event hW hmom ⟨hτ0, by linarith⟩ hε hD
    refine ⟨max 1 N₀, fun N hN z hz ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hz_pos : 0 < z.im :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) (mem_localLawDomain_iff.mp hz).2.1
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₀ N ((le_max_right _ _).trans hN) z hz)
    rcases hω with ⟨i, hi⟩
    refine Or.inl ⟨i, lt_of_le_of_lt ?_ hi⟩
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le _)
    rw [strongBootScale_def, bootExp_zero, show -(1 / 4 : ℝ) = -(1 : ℝ) / 4 by ring]
    exact le_add_of_nonneg_left (localLawControl_nonneg hz_pos.le)
  | succ k ih =>
    intro ε D hε hD
    obtain ⟨N₀, hN₀⟩ := strong_pass_of_prior hW hmom hτ0 hτ_le
      (fun N z ↦ strongBootScale N z k) (fun N z ↦ strongBootScale N z (k + 1))
      (fun N hN z hz ↦ localLawControl_le_strongBootScale N
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
          (mem_localLawDomain_iff.mp hz).2.1).le (k + 1))
      (fun N hN z hz ↦ strongBootScale_nonneg N
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
          (mem_localLawDomain_iff.mp hz).2.1).le k)
      (fun N hN z hz ↦ strongBootScale_le_three_rpow hN hτ0 hz k)
      (fun N hN z hz ↦ strongBootScale_le_three_rpow hN hτ0 hz (k + 1))
      (fun N hN E η₁ η₂ hη₁ hη _ _ ↦
        strongBootScale_anti_im (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) E hη₁ hη (k + 1))
      (fun N hN z hz ↦ sqrt_strongBootScale_div_le hN
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
          (mem_localLawDomain_iff.mp hz).2.1) k)
      ih hε hD
    exact ⟨N₀, fun N hN z hz ↦
      (measureReal_mono fun ω hω ↦ Or.inl hω).trans (hN₀ N hN z hz)⟩

/-- **Strong entrywise diagonal prior**: `‖G_{ii}(z) - m_sc(z)‖ ≺ localLawControl N z`
uniformly on `localLawDomain N τ τ⁻¹ τ⁻¹` for `0 < τ ≤ 1/16`. -/
theorem exists_N0_strong_diag_event
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / 16)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (P N).real {ω | ∃ i : Fin N,
        (N : ℝ) ^ ε * localLawControl N z <
          ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖} ≤
        (N : ℝ) ^ (-D) := by
  -- Pick `k` with `1 - bootExp k ≤ ε / 4`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ ε / 4 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, by linarith⟩
  have h1_sub : 1 - bootExp k ≤ ε / 4 := by rw [one_sub_bootExp]; exact hk
  obtain ⟨N₁, hN₁⟩ :=
    exists_N0_strongBoot_event hW hmom hτ0 hτ_le k (ε := ε / 4) (D := D) (by positivity) hD
  obtain ⟨N₂, hN₂⟩ := exists_nat_mul_rpow_neg_le (C := 2) (a := ε / 4) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt τ⁻¹
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hz_dom := mem_localLawDomain_iff.mp hz
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz_dom.2.1
  have hNη_ge1 : (1 : ℝ) ≤ (N : ℝ) * z.im := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN_ge1 hτ0.le
    calc (1 : ℝ) ≤ (N : ℝ) ^ τ := h1
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz_dom.2.1 hN_pos.le
  have hNη_pos : 0 < (N : ℝ) * z.im := lt_of_lt_of_le zero_lt_one hNη_ge1
  have hτ_le_N : τ⁻¹ ≤ (N : ℝ) := (lt_of_lt_of_le hN₃ (Nat.cast_le.mpr hN₃_le)).le
  have hNη_le : (N : ℝ) * z.im ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hz_dom.2.2.trans hτ_le_N) hN_pos.le
  have hpow_ratio :
      ((N : ℝ) * z.im) ^ (-bootExp k) ≤ (N : ℝ) ^ (ε / 2) * ((N : ℝ) * z.im)⁻¹ := by
    have h1 : ((N : ℝ) * z.im) ^ (1 - bootExp k) ≤ (N : ℝ) ^ (ε / 2) := by
      calc ((N : ℝ) * z.im) ^ (1 - bootExp k)
          ≤ ((N : ℝ) * z.im) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le hNη_ge1 h1_sub
        _ ≤ ((N : ℝ) ^ 2) ^ (ε / 4) := Real.rpow_le_rpow hNη_pos.le hNη_le (by positivity)
        _ = (N : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
    have hsplit : ((N : ℝ) * z.im) ^ (-bootExp k) =
        ((N : ℝ) * z.im) ^ (1 - bootExp k) * ((N : ℝ) * z.im)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNη_pos]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hscale_le : (N : ℝ) ^ (ε / 4) * strongBootScale N z k ≤
      (N : ℝ) ^ ε * localLawControl N z := by
    have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ localLawControl N z := by
      rw [localLawControl_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hΨ_nn : 0 ≤ localLawControl N z := localLawControl_nonneg hz_pos.le
    have h1 : strongBootScale N z k ≤ 2 * (N : ℝ) ^ (ε / 2) * localLawControl N z := by
      rw [strongBootScale_def]
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := Real.one_le_rpow hN_ge1 (by positivity)
      have h2 : ((N : ℝ) * z.im) ^ (-bootExp k) ≤ (N : ℝ) ^ (ε / 2) * localLawControl N z :=
        hpow_ratio.trans (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hN_pos.le _))
      have h3 : localLawControl N z ≤ (N : ℝ) ^ (ε / 2) * localLawControl N z :=
        le_mul_of_one_le_left hΨ_nn hge1
      linarith
    have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (ε / 4) := by
      have h := hN₂ N hN₂_le
      have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (ε / 4))
      rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
        mul_one] at hm
      exact hm
    calc (N : ℝ) ^ (ε / 4) * strongBootScale N z k
        ≤ (N : ℝ) ^ (ε / 4) * (2 * (N : ℝ) ^ (ε / 2) * localLawControl N z) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le _)
      _ = (2 * ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2))) * localLawControl N z := by ring
      _ ≤ ((N : ℝ) ^ (ε / 4) * ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2))) *
            localLawControl N z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le (by positivity)) hΨ_nn
      _ = (N : ℝ) ^ ε * localLawControl N z := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le z hz)
  rcases hω with ⟨i, hi⟩
  exact ⟨i, lt_of_le_of_lt hscale_le hi⟩

/-- **Combined strong entrywise and quadratic-averaged local law event** for ANY `τ ∈ (0, 1)`. -/
theorem exists_N0_strong_local_law_event
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (P N).real {ω |
        (∃ i : Fin N, (N : ℝ) ^ ε * localLawControl N z <
          ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
        (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ ε * localLawControl N z <
          ‖minorResolvent (H N ω) ∅ z i j‖) ∨
        (5 * (N : ℝ) ^ (ε / 2) * localLawControl N z <
          ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
            resolventTransform (semicircleReal 0 1) z‖) ∨
        (4 * (N : ℝ) ^ (ε / 2) * localLawControl N z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
          2 * ((N : ℝ) ^ (ε / 2) * localLawControl N z) ^ 2 /
              ‖semicircleStabilityDenom 0 1 z‖ <
            ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
              resolventTransform (semicircleReal 0 1) z‖)} ≤
        (N : ℝ) ^ (-D) := by
  let τ' : ℝ := min τ (1 / 16)
  have hτ'0 : 0 < τ' := lt_min hτ.1 (by norm_num)
  have hτ'_le : τ' ≤ 1 / 16 := min_le_right _ _
  have hτ'_le_τ : τ' ≤ τ := min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := strong_pass_of_prior hW hmom hτ'0 hτ'_le
    localLawControl localLawControl
    (fun _ _ _ _ ↦ le_rfl)
    (fun N hN z hz ↦ localLawControl_nonneg
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
        (mem_localLawDomain_iff.mp hz).2.1).le)
    (fun N hN z hz ↦ localLawControl_le_three_rpow hN hτ'0 hz)
    (fun N hN z hz ↦ localLawControl_le_three_rpow hN hτ'0 hz)
    (fun N hN E η₁ η₂ hη₁ hη _ _ ↦
      localLawControl_anti_im (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) E hη₁ hη)
    (fun N hN z hz ↦ sqrt_localLawControl_div_le hN
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
        (mem_localLawDomain_iff.mp hz).2.1))
    (fun {ε' D'} hε' hD' ↦ exists_N0_strong_diag_event hW hmom hτ'0 hτ'_le hε' hD')
    hε hD
  refine ⟨max 1 N₀, fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hz' : z ∈ localLawDomain N τ' τ'⁻¹ τ'⁻¹ :=
    localLawDomain_subset_of_le hN1 hτ'_le_τ (inv_anti₀ hτ'0 hτ'_le_τ)
      (inv_anti₀ hτ'0 hτ'_le_τ) hz
  have hz_pos : 0 < z.im :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) (mem_localLawDomain_iff.mp hz).2.1
  have havg_eq (ω : Ω N) :
      (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z =
      (N : ℂ)⁻¹ * ∑ i : Fin N,
        (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z) := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    congr 2
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (congr_fun (congr_fun
      (minorResolvent_empty ((hW N hN1).isHermitian ω) hz_pos.ne') i) i).symm
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₀ N ((le_max_right _ _).trans hN) z hz')
  rw [mem_ofPred_eq] at hω ⊢
  rwa [← havg_eq ω]

/-- **Clause 2 (Averaged trace local semicircle law)**:
`N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ (N Im z)⁻¹` uniformly on
`localLawDomain N τ τ⁻¹ τ⁻¹`. -/
theorem isAsymptoticallyDominated_averaged_local_law
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
      (fun N z ω ↦
        (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
      (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₁, hN₁⟩ := exists_N0_strong_local_law_event hW hmom hτ (ε := ε / 2) (D := D)
    (by positivity) hD
  obtain ⟨N₂, hN₂⟩ := exists_nat_mul_rpow_neg_le (C := 20) (a := ε / 2) (b := 1)
    (by positivity) zero_lt_one
  refine ⟨max 1 (max N₁ N₂), fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hz_pos : 0 < z.im :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) (mem_localLawDomain_iff.mp hz).2.1
  have h20 : (20 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
    have h := hN₂ N hN₂_le
    have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (ε / 2))
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hm
    exact hm
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le z hz)
  by_contra hnot
  simp only [mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  set A : ℝ := (N : ℝ) ^ (ε / 2 / 2)
  set Ψ : ℝ := localLawControl N z
  set x : ℝ := ((N : ℝ) * z.im)⁻¹
  set y : ℝ := (resolventTransform (semicircleReal 0 1) z).im
  set normD : ℝ := ‖semicircleStabilityDenom 0 1 z‖
  set err : ℝ :=
    ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
      resolventTransform (semicircleReal 0 1) z‖
  have hA_ge1 : (1 : ℝ) ≤ A := Real.one_le_rpow hN_ge1 (by positivity)
  have hA_sq : A ^ 2 = (N : ℝ) ^ (ε / 2) := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos
  have hΨ_eq : Ψ = Real.sqrt (y * x) + x := by
    dsimp only [Ψ, y, x]; rw [localLawControl_def, div_eq_mul_inv]
  have hΨ_pos : 0 < Ψ := by rw [hΨ_eq]; positivity
  have hy_D : y ≤ normD / 2 := im_resolventTransform_semicircleReal_le_half_norm_denom hz_pos
  have hD_pos : 0 < normD := by linarith
  have herr_le : err ≤ 20 * A ^ 2 * x := by
    by_cases hbig : 4 * A * Ψ ≤ normD
    · have hsharp : err ≤ 2 * (A * Ψ) ^ 2 / normD := hnot.2.2.2 hbig
      have hΨ_sq : Ψ ^ 2 ≤ 2 * y * x + 2 * x ^ 2 := by
        rw [hΨ_eq]
        have h1 :
            (Real.sqrt (y * x) + x) ^ 2 ≤ 2 * (Real.sqrt (y * x)) ^ 2 + 2 * x ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (y * x) - x)]
        rw [Real.sq_sqrt (mul_pos hy_pos hx_pos).le] at h1
        linarith
      have h4x : 4 * x ≤ normD := by
        have hxΨ : x ≤ Ψ := by rw [hΨ_eq]; linarith [Real.sqrt_nonneg (y * x)]
        nlinarith
      have hfrac1 : y / normD ≤ 1 / 2 := (div_le_iff₀ hD_pos).mpr (by linarith)
      have hfrac2 : x / normD ≤ 1 / 4 := (div_le_iff₀ hD_pos).mpr (by linarith)
      have hnum : 2 * (A * Ψ) ^ 2 / normD ≤ 4 * A ^ 2 * (y / normD) * x +
          4 * A ^ 2 * (x / normD) * x := by
        have h1 : 2 * (A * Ψ) ^ 2 ≤ 4 * A ^ 2 * y * x + 4 * A ^ 2 * x ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg A]
        calc 2 * (A * Ψ) ^ 2 / normD
            ≤ (4 * A ^ 2 * y * x + 4 * A ^ 2 * x ^ 2) / normD :=
              div_le_div_of_nonneg_right h1 hD_pos.le
          _ = 4 * A ^ 2 * (y / normD) * x + 4 * A ^ 2 * (x / normD) * x := by ring
      have hsum : 4 * A ^ 2 * (y / normD) * x + 4 * A ^ 2 * (x / normD) * x ≤ 3 * A ^ 2 * x := by
        have h1 : 4 * A ^ 2 * (y / normD) * x ≤ 2 * A ^ 2 * x := by
          have : 0 ≤ 4 * A ^ 2 * x := by positivity
          nlinarith
        have h2 : 4 * A ^ 2 * (x / normD) * x ≤ A ^ 2 * x := by
          have : 0 ≤ 4 * A ^ 2 * x := by positivity
          nlinarith
        linarith
      have : 0 ≤ A ^ 2 * x := by positivity
      linarith
    · push Not at hbig
      have hy_lt : y ≤ 2 * A * Ψ := by linarith
      have hsqrt_le : Real.sqrt (y * x) ≤ Ψ / 2 + A * x := by
        have h1 : y * x ≤ (Ψ / 2 + A * x) ^ 2 := by
          have h2 : y * x ≤ 2 * A * Ψ * x := mul_le_mul_of_nonneg_right hy_lt hx_pos.le
          nlinarith [sq_nonneg (Ψ / 2 - A * x)]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hΨ_le : Ψ ≤ 4 * A * x := by
        have hxA : x ≤ A * x := le_mul_of_one_le_left hx_pos.le hA_ge1
        linarith
      have h1 : err ≤ 5 * A * Ψ := hnot.2.2.1
      calc err ≤ 5 * A * Ψ := h1
        _ ≤ 5 * A * (4 * A * x) := mul_le_mul_of_nonneg_left hΨ_le (by positivity)
        _ = 20 * A ^ 2 * x := by ring
  have hfinal : 20 * A ^ 2 * x ≤ (N : ℝ) ^ ε * x := by
    rw [hA_sq]
    have hpow : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc 20 * (N : ℝ) ^ (ε / 2) * x
        ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hN_pos.le _)) hx_pos.le
      _ = (N : ℝ) ^ ε * x := by rw [hpow]
  have hω_gt : (N : ℝ) ^ ε * x < err := hω
  linarith

/-- **Clause 3 (Exterior averaged local semicircle law)**:
`N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ exteriorLocalLawControl N z` uniformly on
`exteriorLocalLawDomain N τ`. -/
theorem isAsymptoticallyDominated_exterior_local_law
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {z : ℂ | 2 ≤ |z.re| ∧ |z.re| ≤ τ⁻¹ ∧
        (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹})
      (fun N z ω ↦
        (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
      (fun N z _ ↦ ((N : ℝ) * (|(|z.re| - 2)| + z.im))⁻¹ +
        (((N : ℝ) * z.im) ^ 2 * Real.sqrt (|(|z.re| - 2)| + z.im))⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  let ε₁ : ℝ := min (ε / 2) (τ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (div_pos hτ.1 zero_lt_two)
  have hε₁_le_ε : ε₁ ≤ ε / 2 := min_le_left _ _
  have hε₁_le_τ : ε₁ ≤ τ / 2 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := exists_N0_strong_local_law_event hW hmom hτ hε₁_pos hD
  obtain ⟨N₂, hN₂⟩ := exists_nat_mul_rpow_neg_le
    (C := max (128 * τ⁻¹) 8) (a := τ) (b := 1) hτ.1 zero_lt_one
  obtain ⟨N₃, hN₃⟩ := exists_nat_mul_rpow_neg_le
    (C := 2 * (4 * τ⁻¹ + 2)) (a := ε / 2) (b := 1) (by positivity) zero_lt_one
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rcases hz with ⟨hE2, hEhi, hηlo, hηhi⟩
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hηlo
  have hz_dom : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹ := by
    rw [mem_localLawDomain_iff]
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    exact ⟨hEhi, hpow.trans hηlo, hηhi⟩
  set κη : ℝ := |(|z.re| - 2)| + z.im
  have hκη_ge_η : z.im ≤ κη := by dsimp only [κη]; linarith [abs_nonneg (|z.re| - 2)]
  have hκη_pos : 0 < κη := lt_of_lt_of_le hz_pos hκη_ge_η
  have hsqrt_κη_pos : 0 < Real.sqrt κη := Real.sqrt_pos.mpr hκη_pos
  -- Lower bound `N^(3τ/2) ≤ N * z.im * √κη` and `N^(3τ/2) ≤ N * κη * √κη`
  have hNη_sqrt : (N : ℝ) ^ (3 * τ / 2) ≤ (N : ℝ) * z.im * Real.sqrt κη := by
    have hsq : ((N : ℝ) ^ (3 * τ / 2)) ^ 2 ≤ ((N : ℝ) * z.im * Real.sqrt κη) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, mul_pow, mul_pow,
        Real.sq_sqrt hκη_pos.le]
      have hcube : (N : ℝ) ^ (3 * τ / 2 * (2 : ℕ)) ≤ (N : ℝ) ^ 2 * z.im ^ 3 := by
        have h3 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hN_pos _).le hηlo 3
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / 3 + τ)) 3,
          ← Real.rpow_mul hN_pos.le] at h3
        have hcalc : (N : ℝ) ^ (3 * τ / 2 * (2 : ℕ)) =
            (N : ℝ) ^ 2 * (N : ℝ) ^ ((-(2 : ℝ) / 3 + τ) * (3 : ℕ)) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
          congr 1; push_cast; ring
        rw [hcalc]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc (N : ℝ) ^ (3 * τ / 2 * (2 : ℕ))
          ≤ (N : ℝ) ^ 2 * z.im ^ 3 := hcube
        _ = (N : ℝ) ^ 2 * z.im ^ 2 * z.im := by ring
        _ ≤ (N : ℝ) ^ 2 * z.im ^ 2 * κη :=
            mul_le_mul_of_nonneg_left hκη_ge_η (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hNκη_sqrt : (N : ℝ) ^ (3 * τ / 2) ≤ (N : ℝ) * κη * Real.sqrt κη :=
    hNη_sqrt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκη_ge_η hN_pos.le) hsqrt_κη_pos.le)
  have hNτ_ge : max (128 * τ⁻¹) 8 ≤ (N : ℝ) ^ τ := by
    have h := hN₂ N hN₂_le
    have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le τ)
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hm
    exact hm
  have hpow_ε₁ : ((N : ℝ) ^ (ε₁ / 2)) ^ 2 = (N : ℝ) ^ ε₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
  have hbig :
      4 * (N : ℝ) ^ (ε₁ / 2) * localLawControl N z ≤
        ‖semicircleStabilityDenom 0 1 z‖ := by
    have hD_ge : Real.sqrt κη ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
      sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom hz_pos
    refine le_trans ?_ hD_ge
    rw [localLawControl_def, mul_add]
    have hterm1 : 4 * (N : ℝ) ^ (ε₁ / 2) *
        Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤
        Real.sqrt κη / 2 := by
      have hsq :
          (4 * (N : ℝ) ^ (ε₁ / 2) * Real.sqrt
            ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))) ^ 2 ≤
          (Real.sqrt κη / 2) ^ 2 := by
        have hm_im := im_resolventTransform_semicircleReal_exterior_le hz_pos hE2
        have hrad_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) :=
          div_nonneg (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
            (by positivity)
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hrad_nn, Real.sq_sqrt hκη_pos.le, hpow_ε₁]
        have h1 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
            (2 * τ⁻¹) / ((N : ℝ) * Real.sqrt κη) := by
          have hm' : (resolventTransform (semicircleReal 0 1) z).im ≤
              (2 * τ⁻¹) * z.im / Real.sqrt κη :=
            hm_im.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hz_pos.le) hsqrt_κη_pos.le)
          calc (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)
              ≤ ((2 * τ⁻¹) * z.im / Real.sqrt κη) / ((N : ℝ) * z.im) :=
                div_le_div_of_nonneg_right hm' (by positivity)
            _ = (2 * τ⁻¹) / ((N : ℝ) * Real.sqrt κη) := by
                field_simp [hN_pos.ne', hz_pos.ne', hsqrt_κη_pos.ne']
        have h2 : 128 * τ⁻¹ * (N : ℝ) ^ ε₁ ≤ (N : ℝ) * κη * Real.sqrt κη := by
          calc 128 * τ⁻¹ * (N : ℝ) ^ ε₁
              ≤ (N : ℝ) ^ τ * (N : ℝ) ^ ε₁ :=
                mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hNτ_ge)
                  (Real.rpow_nonneg hN_pos.le _)
            _ = (N : ℝ) ^ (τ + ε₁) := (Real.rpow_add hN_pos _ _).symm
            _ ≤ (N : ℝ) ^ (3 * τ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
            _ ≤ (N : ℝ) * κη * Real.sqrt κη := hNκη_sqrt
        have h3 :
            (4 : ℝ) ^ 2 * (N : ℝ) ^ ε₁ * ((2 * τ⁻¹) / ((N : ℝ) * Real.sqrt κη)) ≤
              κη / (2 : ℝ) ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hterm2 : 4 * (N : ℝ) ^ (ε₁ / 2) * ((N : ℝ) * z.im)⁻¹ ≤ Real.sqrt κη / 2 := by
      have h1 : 8 * (N : ℝ) ^ (ε₁ / 2) ≤ (N : ℝ) * z.im * Real.sqrt κη := by
        calc 8 * (N : ℝ) ^ (ε₁ / 2)
            ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (ε₁ / 2) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hNτ_ge)
                (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (τ + ε₁ / 2) := (Real.rpow_add hN_pos _ _).symm
          _ ≤ (N : ℝ) ^ (3 * τ / 2) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          _ ≤ (N : ℝ) * z.im * Real.sqrt κη := hNη_sqrt
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hCext : 2 * (4 * τ⁻¹ + 2) ≤ (N : ℝ) ^ (ε / 2) := by
    have h := hN₃ N hN₃_le
    have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN_pos.le (ε / 2))
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hm
    exact hm
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le z hz_dom)
  by_contra hnot
  simp only [mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  have hsharp := hnot.2.2.2 hbig
  have hD_ge : Real.sqrt κη ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
    sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom hz_pos
  have hsq_ext := localLawControl_sq_div_sqrt_le_exterior
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1) hz_pos hE2 hEhi hηhi
  set extCtrl : ℝ := ((N : ℝ) * κη)⁻¹ + (((N : ℝ) * z.im) ^ 2 * Real.sqrt κη)⁻¹
  have hfinal : 2 * ((N : ℝ) ^ (ε₁ / 2) * localLawControl N z) ^ 2 /
        ‖semicircleStabilityDenom 0 1 z‖ ≤ (N : ℝ) ^ ε * extCtrl := by
    calc 2 * ((N : ℝ) ^ (ε₁ / 2) * localLawControl N z) ^ 2 /
            ‖semicircleStabilityDenom 0 1 z‖
        ≤ 2 * ((N : ℝ) ^ (ε₁ / 2) * localLawControl N z) ^ 2 / Real.sqrt κη :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_κη_pos hD_ge
      _ = 2 * (N : ℝ) ^ ε₁ * (localLawControl N z ^ 2 / Real.sqrt κη) := by
          rw [mul_pow, hpow_ε₁]; ring
      _ ≤ 2 * (N : ℝ) ^ ε₁ * ((4 * τ⁻¹ + 2) * extCtrl) :=
          mul_le_mul_of_nonneg_left hsq_ext (by positivity)
      _ = (2 * (4 * τ⁻¹ + 2) * (N : ℝ) ^ ε₁) * extCtrl := by ring
      _ ≤ ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) * extCtrl := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hCext (Real.rpow_le_rpow_of_exponent_le hN_ge1 hε₁_le_ε)
            (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ ε * extCtrl := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hω_gt : (N : ℝ) ^ ε * extCtrl <
      ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z‖ := hω
  linarith

end MainStrongLaws

end ProbabilityTheory
