module

public import PaperLib.Probability.RandomMatrixUniversality.WignerResolventLDI

/-!
# Weak Local Semicircle Law and Deterministic Multi-Minor Propagation

Under standard Lean axioms, weak local semicircle law for generalized Wigner matrices with uniform
moments:
1. Minor-indexed self-consistent stability (`minor_selfConsistent_stability`) reducing the diagonal
   Schur equations for `G^{(T)}(z)` to `generalized_wigner_selfConsistent_stability`.
2. Deterministic decreasing-`η` vertical-chain bootstrap yielding
   `‖G^{(T)}_{ii}(z) - m_sc(z)‖ ≤ C * (Λ₀ / √(N η))^{1/2}` for `T.card ≤ 1`.
3. Deterministic multi-minor propagation (`minorResolvent_sub_empty_le`) transferring entrywise
   control on `G(z)` to all minors `G^{(T)}(z)` with `O(|T| δ_o² / c_lo)` perturbation.
4. Weak local semicircle law (`exists_N0_weak_resolvent_event`,
   `isAsymptoticallyDominated_weak_diag`, `isAsymptoticallyDominated_weak_offDiag`) on
   `localLawDomain N τ τ⁻¹ τ⁻¹`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Minor-indexed self-consistent stability -/

section MinorStability

private lemma card_filter_notMem {N : ℕ} (T : Finset (Fin N)) :
    (Finset.univ.filter (fun i : Fin N ↦ i ∉ T)).card = N - T.card := by
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma sum_equiv_notMem {N M : ℕ} {T : Finset (Fin N)}
    (e : Fin M ≃ {a : Fin N // a ∉ T}) {E : Type*} [AddCommMonoid E] (f : Fin N → E) :
    ∑ a : Fin M, f (e a).val = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T), f i := by
  refine Finset.sum_bij (fun (a : Fin M) _ ↦ (e a).val)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).property⟩)
    (fun a b _ _ h ↦ e.injective (Subtype.ext h))
    (fun i hi ↦ ⟨e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

private lemma minor_vavg_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z m : ℂ) :
    ((N - T.card : ℕ) : ℂ)⁻¹ * ((minorResolvent A T z).trace - ((N - T.card : ℕ) : ℂ) * m) =
      ((N - T.card : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T), (minorResolvent A T z i i - m) := by
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_notMem, nsmul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i ∉ T)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i ∉ T), minorResolvent A T z i i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      minorResolvent_apply_of_mem_left A T z (not_not.mp (Finset.mem_filter.mp hi).2) i
  rw [h0, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
  {P : Measure Ω} {c₁ c₂ c₃ : ℝ}

/-- Transfer of `generalized_wigner_selfConsistent_stability` to any principal minor
`minorResolvent (H ω) T z` with `2 * T.card ≤ N`. -/
theorem minor_selfConsistent_stability (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) (hT : 2 * T.card ≤ N) (hM : 1 ≤ N - T.card)
    (hN_lo1 : (c₁ + c₃ + (T.card : ℝ) * c₂) / ((N - T.card : ℕ) : ℝ) ≤ c₁ / 4)
    (hN_lo2 : (c₃ + (T.card : ℝ) * c₂) / ((N - T.card : ℕ) : ℝ) ≤ c₁ / 16)
    (hN_lo3 : (c₃ + (T.card : ℝ) * c₂) / ((N - T.card : ℕ) : ℝ) ≤ 1)
    {z : ℂ} (hz : 0 < z.im) (ω : Ω) {E_Υ : ℝ} (hE_nn : 0 ≤ E_Υ)
    (hΥ_bd : ∀ i : Fin N, i ∉ T → ‖diagSchurError H P T z i ω‖ ≤ E_Υ)
    (hsmall : ∀ i : Fin N, i ∉ T →
      ‖minorResolvent (H ω) T z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (c₁ / 192) (1 / 2)) :
    let M : ℕ := N - T.card
    let m := resolventTransform (semicircleReal 0 1) z
    let D := semicircleStabilityDenom 0 1 z
    let vavg : ℂ := (M : ℂ)⁻¹ * ((minorResolvent (H ω) T z).trace - (M : ℂ) * m)
    let Υavg : ℂ :=
      (M : ℂ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T),
        diagSchurError H P T z i ω
    (∀ i : Fin N, i ∉ T →
      ‖minorResolvent (H ω) T z i i - (m + vavg)‖ ≤
        (80 / c₁) * (E_Υ + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ))) ∧
    ‖D * vavg + vavg ^ 2‖ ≤
      2 * ‖Υavg‖ + 6 * ((c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) +
        (80 / c₁) * (2 + 160 / c₁) * (E_Υ + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) ^ 2 := by
  intro M m D vavg Υavg
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₁ : 0 < c₁ := hWd.1
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hWd.2.1
  have hc₃ : 0 ≤ c₃ := hWd.2.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N T.card
  have hcard : Fintype.card {a : Fin N // a ∉ T} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : Fin M ≃ {a : Fin N // a ∉ T} := (Fintype.equivFinOfCardEq hcard).symm
  let S' : Fin M → Fin M → ℝ := fun a b ↦ wignerEntryVar H P (e a).val (e b).val
  let Gdiag : Fin M → ℂ := fun a ↦ minorResolvent (H ω) T z (e a).val (e a).val
  let Υ : Fin M → ℂ := fun a ↦ diagSchurError H P T z (e a).val ω
  have hS'_symm (a b : Fin M) : S' a b = S' b a := wignerEntryVar_symm hW (e a).val (e b).val
  have hS'_nn (a b : Fin M) : 0 ≤ S' a b := wignerEntryVar_nonneg H P (e a).val (e b).val
  have hS'_lo (a b : Fin M) (hab : a ≠ b) : (c₁ / 2) / (M : ℝ) ≤ S' a b := by
    have hne : (e a).val ≠ (e b).val := fun h ↦ hab (e.injective (Subtype.ext h))
    have hlo : c₁ / (N : ℝ) ≤ S' a b := by
      dsimp only [S']; rw [wignerEntryVar_def]
      exact hWd.2.2.2.2.2.2.2.2.2.1 (e a).val (e b).val hne
    have hN_le_2M : (N : ℝ) ≤ 2 * (M : ℝ) := by
      have : N ≤ 2 * M := by omega
      exact_mod_cast this
    have hfrac : (c₁ / 2) / (M : ℝ) ≤ c₁ / (N : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    exact hfrac.trans hlo
  have hS'_row (a : Fin M) : |∑ b : Fin M, S' a b - 1| ≤ (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) := by
    have hsplit : ∑ i : Fin N, wignerEntryVar H P (e a).val i =
        (∑ b : Fin M, S' a b) + ∑ i ∈ T, wignerEntryVar H P (e a).val i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i ∉ T)]
      congr 1
      · exact (sum_equiv_notMem e (fun i ↦ wignerEntryVar H P (e a).val i)).symm
      · congr 1; ext i; simp
    have hfull : |∑ i : Fin N, wignerEntryVar H P (e a).val i - 1| ≤ c₃ / (N : ℝ) := by
      simp_rw [wignerEntryVar_def]
      exact hWd.2.2.2.2.2.2.2.2.1 (e a).val
    have hTsum_nn : 0 ≤ ∑ i ∈ T, wignerEntryVar H P (e a).val i :=
      Finset.sum_nonneg fun i _ ↦ wignerEntryVar_nonneg H P (e a).val i
    have hTsum_le : ∑ i ∈ T, wignerEntryVar H P (e a).val i ≤ (T.card : ℝ) * c₂ / (N : ℝ) := by
      calc ∑ i ∈ T, wignerEntryVar H P (e a).val i
          ≤ ∑ _ ∈ T, (c₂ / (N : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
            rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 (e a).val i
        _ = (T.card : ℝ) * c₂ / (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hN_bd : |∑ b : Fin M, S' a b - 1| ≤ (c₃ + (T.card : ℝ) * c₂) / (N : ℝ) := by
      have hsub : ∑ b : Fin M, S' a b - 1 =
          (∑ i : Fin N, wignerEntryVar H P (e a).val i - 1) -
            ∑ i ∈ T, wignerEntryVar H P (e a).val i := by linarith
      rw [hsub]
      calc |(∑ i : Fin N, wignerEntryVar H P (e a).val i - 1) -
              ∑ i ∈ T, wignerEntryVar H P (e a).val i|
          ≤ |∑ i : Fin N, wignerEntryVar H P (e a).val i - 1| +
              |∑ i ∈ T, wignerEntryVar H P (e a).val i| := abs_sub _ _
        _ ≤ c₃ / (N : ℝ) + (T.card : ℝ) * c₂ / (N : ℝ) := by
            rw [abs_of_nonneg hTsum_nn]; exact add_le_add hfull hTsum_le
        _ = (c₃ + (T.card : ℝ) * c₂) / (N : ℝ) := by ring
    exact hN_bd.trans (div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_N)
  have hG_ne (a : Fin M) : Gdiag a ≠ 0 :=
    minorResolvent_self_ne_zero (hW.isHermitian ω) T hz.ne' (e a).property
  have hschur (a : Fin M) :
      (Gdiag a)⁻¹ = -z - ∑ b : Fin M, (S' a b : ℂ) * Gdiag b + Υ a := by
    rw [inv_minorResolvent_self_eq_selfConsistent hW T hz.ne' (e a).property ω]
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∉ T)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j ∉ T),
        (wignerEntryVar H P (e a).val j : ℂ) * minorResolvent (H ω) T z j j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [minorResolvent_apply_of_mem_left (H ω) T z
          (not_not.mp (Finset.mem_filter.mp hj).2) j, mul_zero]
    rw [h0, add_zero]
    exact (sum_equiv_notMem e (fun j ↦ (wignerEntryVar H P (e a).val j : ℂ) *
      minorResolvent (H ω) T z j j)).symm
  have hM_lo1' :
      (2 * (c₁ / 2) + (c₃ + (T.card : ℝ) * c₂)) / (M : ℝ) ≤ (c₁ / 2) / 2 := by
    rw [show 2 * (c₁ / 2) + (c₃ + (T.card : ℝ) * c₂) = c₁ + c₃ + (T.card : ℝ) * c₂ by ring,
      show (c₁ / 2) / 2 = c₁ / 4 by ring]
    exact hN_lo1
  have hM_lo2' : (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ (c₁ / 2) / 8 := by
    rw [show (c₁ / 2) / 8 = c₁ / 16 by ring]
    exact hN_lo2
  have hstab := generalized_wigner_selfConsistent_stability hM (half_pos hc₁) (by positivity)
    hS'_symm hS'_nn hS'_lo hS'_row hM_lo1' hM_lo2' hN_lo3 hz hE_nn hG_ne hschur
    (fun a ↦ hΥ_bd (e a).val (e a).property)
    (fun a ↦ by
      have h := hsmall (e a).val (e a).property
      have hmin : min (c₁ / 2 / 96) (1 / 2) = min (c₁ / 192) (1 / 2) := by
        congr 1; ring
      rwa [hmin])
  have hvavg_eq : (M : ℂ)⁻¹ * ∑ a : Fin M, (Gdiag a - m) = vavg := by
    dsimp only [vavg, Gdiag]
    rw [sum_equiv_notMem e (fun i ↦ minorResolvent (H ω) T z i i - m),
      ← minor_vavg_eq_sum (H ω) T z m]
  have hΥavg_eq : (M : ℂ)⁻¹ * ∑ a : Fin M, Υ a = Υavg := by
    dsimp only [Υavg, Υ]
    rw [sum_equiv_notMem e (fun i ↦ diagSchurError H P T z i ω)]
  have h80 : (40 : ℝ) / (c₁ / 2) = 80 / c₁ := by field_simp [hc₁.ne']; ring
  have h160 : (80 : ℝ) / (c₁ / 2) = 160 / c₁ := by field_simp [hc₁.ne']; ring
  dsimp only at hstab
  change (∀ i : Fin M, ‖Gdiag i - (m + (M : ℂ)⁻¹ * ∑ a : Fin M, (Gdiag a - m))‖ ≤
        40 / (c₁ / 2) * (E_Υ + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ))) ∧
      ‖D * ((M : ℂ)⁻¹ * ∑ a : Fin M, (Gdiag a - m)) +
          ((M : ℂ)⁻¹ * ∑ a : Fin M, (Gdiag a - m)) ^ 2‖ ≤
        2 * ‖(M : ℂ)⁻¹ * ∑ a : Fin M, Υ a‖ + 6 * ((c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) +
          40 / (c₁ / 2) * (2 + 80 / (c₁ / 2)) *
            (E_Υ + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) ^ 2 at hstab
  rw [hvavg_eq, hΥavg_eq, h80, h160] at hstab
  refine ⟨fun i hi ↦ ?_, hstab.2⟩
  have h := hstab.1 (e.symm ⟨i, hi⟩)
  simpa [Gdiag] using h

end MinorStability

/-! ### Deterministic vertical-chain weak bootstrap (internal helpers) -/

section DeterministicWeakBootstrap

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
  {P : Measure Ω} {c₁ c₂ c₃ : ℝ}

private def weakBootstrapConst (c₁ c₂ c₃ η_top : ℝ) : ℝ :=
  let E₁ : ℝ := 2 + Real.sqrt η_top + c₂ * ((3 / 2 : ℝ) * η_top + 1)
  let E₂ : ℝ := E₁ + 2 * (c₃ + c₂) * η_top
  let A₂ : ℝ := 2 * E₁ + 12 * (c₃ + c₂) * η_top + (80 / c₁) * (2 + 160 / c₁) * E₂
  max (4 * E₂) ((80 / c₁) * E₂ + 5 * Real.sqrt A₂)

private lemma weakBootstrapConst_pos {c₁ c₂ c₃ η_top : ℝ} (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hη : 0 ≤ η_top) : 0 < weakBootstrapConst c₁ c₂ c₃ η_top := by
  dsimp [weakBootstrapConst]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have h1 : 0 ≤ Real.sqrt η_top := Real.sqrt_nonneg _
  have h2 : 0 ≤ c₂ * ((3 / 2 : ℝ) * η_top + 1) := by positivity
  have h3 : 0 ≤ 2 * (c₃ + c₂) * η_top := by positivity
  linarith

private lemma wigner_params (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    0 < c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  exact ⟨hWd.1, le_trans hWd.1.le hWd.2.1, hWd.2.2.1⟩

private lemma weak_step_stability (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 256 ≤ N) (T : Finset (Fin N)) (hT : T.card ≤ 1)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    {η_top : ℝ} (hη_pos : 0 < η_top)
    {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ η_top)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (ω : Ω)
    (hHdiag : ∀ i : Fin N, i ∉ T → ‖H ω i i‖ ≤ Λ₀ / Real.sqrt N)
    (hfluct : ∀ i : Fin N, i ∉ T →
      ‖diagFluct H P T z i ω‖ ≤
        Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert i T) z).trace.im /
          ((N : ℝ) ^ 2 * z.im)))
    (hE₂u_le1 :
      (2 + Real.sqrt η_top + c₂ * ((3 / 2 : ℝ) * η_top + 1) + 2 * (c₃ + c₂) * η_top) *
        (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) ≤ 1)
    (hsmall : ∀ i : Fin N, i ∉ T →
      ‖minorResolvent (H ω) T z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (c₁ / 192) (1 / 2)) :
    let E₁ : ℝ := 2 + Real.sqrt η_top + c₂ * ((3 / 2 : ℝ) * η_top + 1)
    let E₂ : ℝ := E₁ + 2 * (c₃ + c₂) * η_top
    let A₂ : ℝ := 2 * E₁ + 12 * (c₃ + c₂) * η_top + (80 / c₁) * (2 + 160 / c₁) * E₂
    let u : ℝ := Λ₀ / Real.sqrt ((N : ℝ) * z.im)
    let M : ℕ := N - T.card
    let m := resolventTransform (semicircleReal 0 1) z
    let D := semicircleStabilityDenom 0 1 z
    let vavg : ℂ := (M : ℂ)⁻¹ * ((minorResolvent (H ω) T z).trace - (M : ℂ) * m)
    (∀ i : Fin N, i ∉ T →
      ‖minorResolvent (H ω) T z i i - (m + vavg)‖ ≤ (80 / c₁) * E₂ * u) ∧
    ‖D * vavg + vavg ^ 2‖ ≤ A₂ * u := by
  intro E₁ E₂ A₂ u M m D vavg
  obtain ⟨hc₁, hc₂, hc₃⟩ := wigner_params hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hz_lo
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz_pos
  have hNη_ge1 : 1 ≤ (N : ℝ) * z.im := by
    have := mul_le_mul_of_nonneg_left hz_lo hN_pos.le
    rwa [mul_inv_cancel₀ hN_pos.ne'] at this
  have hsqrt_Nη_pos : 0 < Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_pos.mpr hNη_pos
  have hu_pos : 0 < u := div_pos (by linarith) hsqrt_Nη_pos
  have hE₁_nn : 0 ≤ E₁ := by
    have : 0 ≤ Real.sqrt η_top := Real.sqrt_nonneg _
    have : 0 ≤ c₂ * ((3 / 2 : ℝ) * η_top + 1) := by positivity
    dsimp [E₁]; linarith
  have hE₂_nn : 0 ≤ E₂ := by
    have : 0 ≤ 2 * (c₃ + c₂) * η_top := by positivity
    dsimp [E₂]; linarith
  have h2T : 2 * T.card ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hinvM_le : (M : ℝ)⁻¹ ≤ 2 / (N : ℝ) := by
    have hN_le_2M : (N : ℝ) ≤ 2 * (M : ℝ) := by
      have : N ≤ 2 * M := by omega
      exact_mod_cast this
    rw [inv_eq_one_div, div_le_div_iff₀ hM_pos hN_pos]; linarith
  have hTc₂_le : (T.card : ℝ) * c₂ ≤ c₂ := by
    have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT
    nlinarith
  have hM_lo_base : (c₁ + c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ 2 * (c₁ + c₂ + c₃) / (N : ℝ) := by
    rw [div_eq_mul_inv, show 2 * (c₁ + c₂ + c₃) / (N : ℝ) = (c₁ + c₂ + c₃) * (2 / (N : ℝ)) by ring]
    exact mul_le_mul (by linarith) hinvM_le (by positivity) (by positivity)
  have hM_lo_c3 : (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ 2 * (c₁ + c₂ + c₃) / (N : ℝ) := by
    rw [div_eq_mul_inv, show 2 * (c₁ + c₂ + c₃) / (N : ℝ) = (c₁ + c₂ + c₃) * (2 / (N : ℝ)) by ring]
    exact mul_le_mul (by linarith) hinvM_le (by positivity) (by positivity)
  have hM_lo1 : (c₁ + c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ c₁ / 4 :=
    hM_lo_base.trans ((hN_lo.trans (min_le_left _ _)).trans (by linarith))
  have hM_lo2 : (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ c₁ / 16 :=
    hM_lo_c3.trans (hN_lo.trans (min_le_left _ _))
  have hM_lo3 : (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ 1 :=
    hM_lo_c3.trans (hN_lo.trans (min_le_right _ _))
  have hinv_Nη_le : ((N : ℝ) * z.im)⁻¹ ≤ u := by
    have h1 : Real.sqrt ((N : ℝ) * z.im) ≤ (N : ℝ) * z.im := by
      have := Real.sqrt_le_sqrt hNη_ge1
      rw [Real.sqrt_one] at this
      nlinarith [Real.mul_self_sqrt hNη_pos.le]
    calc ((N : ℝ) * z.im)⁻¹
        ≤ (Real.sqrt ((N : ℝ) * z.im))⁻¹ := inv_anti₀ hsqrt_Nη_pos h1
      _ = 1 / Real.sqrt ((N : ℝ) * z.im) := (one_div _).symm
      _ ≤ Λ₀ / Real.sqrt ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_right hΛ₀ hsqrt_Nη_pos.le
  have hinvN_le : (N : ℝ)⁻¹ ≤ η_top * u := by
    have h1 : (N : ℝ)⁻¹ = z.im * ((N : ℝ) * z.im)⁻¹ := by
      field_simp [hN_pos.ne', hz_pos.ne']
    rw [h1]
    exact mul_le_mul hz_hi hinv_Nη_le (by positivity) hη_pos.le
  have htr_im_le : (minorResolvent (H ω) T z).trace.im ≤ (3 / 2 : ℝ) * (N : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    calc ∑ a : Fin N, (minorResolvent (H ω) T z a a).im
        ≤ ∑ _ : Fin N, (3 / 2 : ℝ) := Finset.sum_le_sum fun a _ ↦ ?_
      _ = (3 / 2 : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    by_cases ha : a ∉ T
    · have habs := (le_abs_self _).trans (Complex.abs_im_le_norm (minorResolvent (H ω) T z a a - m))
      have hm_im : m.im ≤ 1 := im_resolventTransform_semicircleReal_zero_one_le_one hz_pos
      have hsm : ‖minorResolvent (H ω) T z a a - m‖ ≤ 1 / 2 :=
        (hsmall a ha).trans (min_le_right _ _)
      simp only [Complex.sub_im] at habs
      linarith
    · push Not at ha
      rw [minorResolvent_apply_of_mem_left (H ω) T z ha a, Complex.zero_im]
      norm_num
  have hΥ_bd (i : Fin N) (hi : i ∉ T) : ‖diagSchurError H P T z i ω‖ ≤ E₁ * u := by
    have hGii_le : ‖minorResolvent (H ω) T z i i‖ ≤ 3 / 2 := by
      have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
      have htri := norm_add_le m (minorResolvent (H ω) T z i i - m)
      rw [add_sub_cancel] at htri
      linarith [(hsmall i hi).trans (min_le_right _ _)]
    have hH_le : ‖H ω i i‖ ≤ Real.sqrt η_top * u := by
      refine (hHdiag i hi).trans ?_
      dsimp only [u]
      rw [Real.sqrt_mul hN_pos.le, mul_div_assoc',
        div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos)
          (mul_pos (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr hz_pos))]
      have hprod : Λ₀ * Real.sqrt z.im ≤ Λ₀ * Real.sqrt η_top :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_hi) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg N)
      linarith
    have hfluct_le : ‖diagFluct H P T z i ω‖ ≤ 2 * u := by
      refine (hfluct i hi).trans ?_
      have htr_diff := norm_trace_minorResolvent_sub_le_inv_im (hW.isHermitian ω) T hz_pos hi
      have him_diff : (minorResolvent (H ω) (insert i T) z).trace.im ≤
          (minorResolvent (H ω) T z).trace.im + z.im⁻¹ := by
        have h2 := (abs_le.mp ((Complex.abs_im_le_norm _).trans htr_diff)).1
        simp only [Complex.sub_im] at h2; linarith
      have hdiv_le : (minorResolvent (H ω) (insert i T) z).trace.im /
          ((N : ℝ) ^ 2 * z.im) ≤ 4 / ((N : ℝ) * z.im) := by
        rw [div_le_div_iff₀ (by positivity) hNη_pos]
        have h1 : z.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ hz_pos hN_pos]; exact hz_lo
        have h2 : (minorResolvent (H ω) (insert i T) z).trace.im ≤ (5 / 2 : ℝ) * (N : ℝ) := by
          linarith
        nlinarith [hN_pos, hz_pos]
      have hsq : Real.sqrt ((minorResolvent (H ω) (insert i T) z).trace.im /
          ((N : ℝ) ^ 2 * z.im)) ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
        calc Real.sqrt _
            ≤ Real.sqrt (4 / ((N : ℝ) * z.im)) := Real.sqrt_le_sqrt hdiv_le
          _ = 2 / Real.sqrt ((N : ℝ) * z.im) := by
              rw [Real.sqrt_div (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
      calc Λ₀ * Real.sqrt _
          ≤ Λ₀ * (2 / Real.sqrt ((N : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = 2 * u := by dsimp only [u]; ring
    have hrank_le : ‖rankOneError H P T z i ω‖ ≤ c₂ * ((3 / 2 : ℝ) * η_top + 1) * u := by
      have hr := norm_rankOneError_le hW (by omega) T hz_pos hi ω
      have h1 : (c₂ / (N : ℝ)) * ‖minorResolvent (H ω) T z i i‖ ≤
          c₂ * ((3 / 2 : ℝ) * η_top) * u := by
        calc (c₂ / (N : ℝ)) * ‖minorResolvent (H ω) T z i i‖
            ≤ (c₂ * (N : ℝ)⁻¹) * (3 / 2 : ℝ) := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hGii_le (by positivity)
          _ ≤ (c₂ * (η_top * u)) * (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinvN_le hc₂) (by norm_num)
          _ = c₂ * ((3 / 2 : ℝ) * η_top) * u := by ring
      have h2 : c₂ / ((N : ℝ) * z.im) ≤ c₂ * u := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_Nη_le hc₂
      linarith
    rw [diagSchurError_def]
    have htri := (norm_add_le (H ω i i - diagFluct H P T z i ω)
      (rankOneError H P T z i ω)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    dsimp only [E₁]; linarith
  have hstab := minor_selfConsistent_stability hW T h2T hM1 hM_lo1 hM_lo2 hM_lo3 hz_pos ω
    (mul_nonneg hE₁_nn hu_pos.le) hΥ_bd hsmall
  have hc3M_le : (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ 2 * (c₃ + c₂) * η_top * u := by
    calc (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)
        = (c₃ + (T.card : ℝ) * c₂) * (M : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (c₃ + c₂) * (2 * (N : ℝ)⁻¹) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          simpa [div_eq_mul_inv] using hinvM_le
      _ ≤ (c₃ + c₂) * (2 * (η_top * u)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinvN_le (by norm_num)) (by positivity)
      _ = 2 * (c₃ + c₂) * η_top * u := by ring
  have hEsum_le : E₁ * u + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) ≤ E₂ * u := by
    dsimp only [E₂]; linarith
  have hΥavg_le : ‖(M : ℂ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T),
        diagSchurError H P T z i ω‖ ≤ E₁ * u := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T),
            diagSchurError H P T z i ω‖
        ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T), (E₁ * u) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i hi ↦ hΥ_bd i (Finset.mem_filter.mp hi).2)) (by positivity)
      _ = E₁ * u := by
          rw [Finset.sum_const, card_filter_notMem, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hM_pos.ne', one_mul]
  refine ⟨fun i hi ↦ (hstab.1 i hi).trans ?_, hstab.2.trans ?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEsum_le (by positivity)
  · have hEsum_nn : 0 ≤ E₁ * u + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ) :=
      add_nonneg (mul_nonneg hE₁_nn hu_pos.le) (by positivity)
    have hsq_le : (E₁ * u + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) ^ 2 ≤ E₂ * u := by
      calc (E₁ * u + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) ^ 2
          ≤ (E₂ * u) ^ 2 := pow_le_pow_left₀ hEsum_nn hEsum_le 2
        _ = (E₂ * u) * (E₂ * u) := sq _
        _ ≤ 1 * (E₂ * u) := mul_le_mul_of_nonneg_right hE₂u_le1 (mul_nonneg hE₂_nn hu_pos.le)
        _ = E₂ * u := one_mul _
    have hquad_le : (80 / c₁) * (2 + 160 / c₁) *
        (E₁ * u + (c₃ + (T.card : ℝ) * c₂) / (M : ℝ)) ^ 2 ≤
          (80 / c₁) * (2 + 160 / c₁) * E₂ * u := by
      rw [mul_assoc (80 / c₁ * (2 + 160 / c₁)) E₂ u]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    dsimp only [A₂]; linarith

private lemma weak_chain_step_jumps {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 256 ≤ N) (T : Finset (Fin N)) (hT : T.card ≤ 1)
    {z₁ z₂ : ℂ} (hre : z₂.re = z₁.re)
    (hlo₁ : (N : ℝ)⁻¹ ≤ z₁.im) (hlo₂ : (N : ℝ)⁻¹ ≤ z₂.im)
    (hanti : z₂.im ≤ z₁.im) (hstep : z₁.im - z₂.im ≤ ((N : ℝ) ^ 3)⁻¹) :
    let M : ℕ := N - T.card
    let m₁ := resolventTransform (semicircleReal 0 1) z₁
    let m₂ := resolventTransform (semicircleReal 0 1) z₂
    let v₁ : ℂ := (M : ℂ)⁻¹ * ((minorResolvent A T z₁).trace - (M : ℂ) * m₁)
    let v₂ : ℂ := (M : ℂ)⁻¹ * ((minorResolvent A T z₂).trace - (M : ℂ) * m₂)
    (∀ i : Fin N, ‖(minorResolvent A T z₂ i i - m₂) - (minorResolvent A T z₁ i i - m₁)‖ ≤
      2 / (N : ℝ)) ∧
    ‖v₂ - v₁‖ ≤ 2 / (N : ℝ) ∧
    2 / (N : ℝ) ≤ ‖semicircleStabilityDenom 0 1 z₂‖ / 8 := by
  intro M m₁ m₂ v₁ v₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge256 : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have him₁ : 0 < z₁.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hlo₁
  have him₂ : 0 < z₂.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hlo₂
  have hdz : ‖z₂ - z₁‖ ≤ ((N : ℝ) ^ 3)⁻¹ := by
    have hsub : z₂ - z₁ = ((z₂.im - z₁.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre]
      · simp
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
    exact hstep
  have hG_jump (i : Fin N) :
      ‖minorResolvent A T z₂ i i - minorResolvent A T z₁ i i‖ ≤ (N : ℝ)⁻¹ := by
    refine (norm_minorResolvent_apply_sub_le hA T him₂.ne' him₁.ne' i i).trans ?_
    rw [abs_of_pos him₂, abs_of_pos him₁]
    have hinv₁ : z₁.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ him₁ hN_pos]; exact hlo₁
    have hinv₂ : z₂.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ him₂ hN_pos]; exact hlo₂
    calc z₂.im⁻¹ * ‖z₂ - z₁‖ * z₁.im⁻¹
        ≤ (N : ℝ) * ((N : ℝ) ^ 3)⁻¹ * (N : ℝ) := by
          refine mul_le_mul (mul_le_mul hinv₂ hdz (norm_nonneg _) hN_pos.le)
            hinv₁ (by positivity) (by positivity)
      _ = (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
  have hm_jump : ‖m₂ - m₁‖ ≤ (N : ℝ)⁻¹ := by
    refine (norm_resolventTransform_semicircleReal_sub_le him₂ him₁).trans ?_
    calc ‖z₂ - z₁‖ / z₂.im
        ≤ ((N : ℝ) ^ 3)⁻¹ / (N : ℝ)⁻¹ := div_le_div₀ (by positivity) hdz (by positivity) hlo₂
      _ = ((N : ℝ) ^ 2)⁻¹ := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ := by rw [inv_le_inv₀ (by positivity) hN_pos]; nlinarith
  have hdiff_jump (i : Fin N) :
      ‖(minorResolvent A T z₂ i i - m₂) - (minorResolvent A T z₁ i i - m₁)‖ ≤ 2 / (N : ℝ) := by
    have hrearr : (minorResolvent A T z₂ i i - m₂) - (minorResolvent A T z₁ i i - m₁) =
        (minorResolvent A T z₂ i i - minorResolvent A T z₁ i i) - (m₂ - m₁) := by ring
    rw [hrearr]
    have htri := (norm_sub_le _ _).trans (add_le_add (hG_jump i) hm_jump)
    have hsum : (N : ℝ)⁻¹ + (N : ℝ)⁻¹ = 2 / (N : ℝ) := by ring
    linarith
  have hv_jump : ‖v₂ - v₁‖ ≤ 2 / (N : ℝ) := by
    dsimp only [v₁, v₂]
    rw [minor_vavg_eq_sum A T z₂ m₂, minor_vavg_eq_sum A T z₁ m₁,
      ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T),
            ((minorResolvent A T z₂ i i - m₂) - (minorResolvent A T z₁ i i - m₁))‖
        ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T), (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hdiff_jump i)) (by positivity)
      _ = 2 / (N : ℝ) := by
          rw [Finset.sum_const, card_filter_notMem, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hδ_le_D8 : 2 / (N : ℝ) ≤ ‖semicircleStabilityDenom 0 1 z₂‖ / 8 := by
    have hsqrt16 : (16 : ℝ) ≤ Real.sqrt N := by
      rw [show (16 : ℝ) = Real.sqrt 256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num]; simp]
      exact Real.sqrt_le_sqrt hN_ge256
    have h2N : 2 / (N : ℝ) ≤ Real.sqrt ((N : ℝ)⁻¹) / 8 := by
      rw [Real.sqrt_inv, div_le_div_iff₀ hN_pos (by norm_num)]
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hmul : (N : ℝ) * (Real.sqrt N)⁻¹ = Real.sqrt N :=
        calc (N : ℝ) * (Real.sqrt N)⁻¹
            = (Real.sqrt N * Real.sqrt N) * (Real.sqrt N)⁻¹ := by rw [hsq]
          _ = Real.sqrt N * (Real.sqrt N * (Real.sqrt N)⁻¹) := mul_assoc _ _ _
          _ = Real.sqrt N := by
              rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne', mul_one]
      linarith
    have hD_lo : Real.sqrt ((N : ℝ)⁻¹) ≤ ‖semicircleStabilityDenom 0 1 z₂‖ :=
      ((Real.sqrt_le_sqrt hlo₂).trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (abs_nonneg _)))).trans
        (sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom him₂)
    linarith
  exact ⟨hdiff_jump, hv_jump, hδ_le_D8⟩

private lemma weak_diag_local_law_on_chain (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 256 ≤ N) (T : Finset (Fin N)) (hT : T.card ≤ 1)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    (hN_step : 4 / (N : ℝ) ≤ min (c₁ / 192) (1 / 2))
    {M_ch : ℕ} {E η_top : ℝ}
    (hη_top : max 10 (16 / min (c₁ / 192) (1 / 2)) ≤ η_top)
    {z : Fin (M_ch + 1) → ℂ}
    (hre : ∀ k, (z k).re = E)
    (him0 : (z 0).im = η_top)
    (him_lo : ∀ k, (N : ℝ)⁻¹ ≤ (z k).im)
    (him_anti : ∀ k : Fin M_ch, (z k.succ).im ≤ (z k.castSucc).im)
    (him_step : ∀ k : Fin M_ch, (z k.castSucc).im - (z k.succ).im ≤ ((N : ℝ) ^ 3)⁻¹)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (ω : Ω)
    (hHdiag : ∀ i : Fin N, i ∉ T → ‖H ω i i‖ ≤ Λ₀ / Real.sqrt N)
    (hfluct : ∀ k : Fin (M_ch + 1), ∀ i : Fin N, i ∉ T →
      ‖diagFluct H P T (z k) i ω‖ ≤
        Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert i T) (z k)).trace.im /
          ((N : ℝ) ^ 2 * (z k).im)))
    (hsmall_bot :
      weakBootstrapConst c₁ c₂ c₃ η_top *
        Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * (z (Fin.last M_ch)).im)) ≤
          min (c₁ / 192) (1 / 2) / 2) :
    ∀ k : Fin (M_ch + 1), ∀ i : Fin N, i ∉ T →
      ‖minorResolvent (H ω) T (z k) i i - resolventTransform (semicircleReal 0 1) (z k)‖ ≤
        weakBootstrapConst c₁ c₂ c₃ η_top *
          Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * (z k).im)) := by
  obtain ⟨hc₁, hc₂, hc₃⟩ := wigner_params hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let δ₀ : ℝ := min (c₁ / 192) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hη10 : 10 ≤ η_top := (le_max_left _ _).trans hη_top
  have hηδ : 16 / δ₀ ≤ η_top := (le_max_right _ _).trans hη_top
  have hη_pos : 0 < η_top := by linarith
  let M : ℕ := N - T.card
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have him_mono_idx : ∀ a b : Fin (M_ch + 1), a ≤ b → (z b).im ≤ (z a).im := by
    intro a b hab
    have : ∀ d : ℕ, ∀ (a b : Fin (M_ch + 1)), b.val = a.val + d → (z b).im ≤ (z a).im := by
      intro d
      induction d with
      | zero =>
        intro a b h; have : a = b := Fin.ext (by omega); subst this; exact le_rfl
      | succ d ih =>
        intro a b h
        let mid : Fin M_ch := ⟨a.val + d, by omega⟩
        have hb : b = mid.succ := Fin.ext (by simp [mid]; omega)
        rw [hb]; exact (him_anti mid).trans (ih a mid.castSucc (by simp [mid]))
    exact this (b.val - a.val) a b (by omega)
  have him_pos (k : Fin (M_ch + 1)) : 0 < (z k).im :=
    lt_of_lt_of_le (inv_pos.mpr hN_pos) (him_lo k)
  have him_le_top (k : Fin (M_ch + 1)) : (z k).im ≤ η_top := by
    rw [← him0]; exact him_mono_idx 0 k (Fin.zero_le k)
  have him_ge_bot (k : Fin (M_ch + 1)) : (z (Fin.last M_ch)).im ≤ (z k).im :=
    him_mono_idx k (Fin.last M_ch) (Fin.le_last k)
  let E₁ : ℝ := 2 + Real.sqrt η_top + c₂ * ((3 / 2 : ℝ) * η_top + 1)
  let E₂ : ℝ := E₁ + 2 * (c₃ + c₂) * η_top
  let A₂ : ℝ := 2 * E₁ + 12 * (c₃ + c₂) * η_top + (80 / c₁) * (2 + 160 / c₁) * E₂
  let Cw : ℝ := weakBootstrapConst c₁ c₂ c₃ η_top
  have hE₁_ge2 : 2 ≤ E₁ := by
    have : 0 ≤ Real.sqrt η_top := Real.sqrt_nonneg _
    have : 0 ≤ c₂ * ((3 / 2 : ℝ) * η_top + 1) := by positivity
    dsimp only [E₁]; linarith
  have hE₂_ge2 : 2 ≤ E₂ := by
    have : 0 ≤ 2 * (c₃ + c₂) * η_top := by positivity
    dsimp only [E₂]; linarith
  have hA₂_nn : 0 ≤ A₂ := by
    have h1 : 0 ≤ 2 * E₁ := by linarith
    have h2 : 0 ≤ 12 * (c₃ + c₂) * η_top := by positivity
    have h3 : 0 ≤ (80 / c₁) * (2 + 160 / c₁) * E₂ :=
      mul_nonneg (by positivity) (by linarith)
    dsimp only [A₂]; linarith
  let u : Fin (M_ch + 1) → ℝ := fun k ↦ Λ₀ / Real.sqrt ((N : ℝ) * (z k).im)
  have hu_pos (k : Fin (M_ch + 1)) : 0 < u k :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hN_pos (him_pos k)))
  have hu_le_bot (k : Fin (M_ch + 1)) : u k ≤ u (Fin.last M_ch) :=
    div_le_div_of_nonneg_left (by linarith)
      (Real.sqrt_pos.mpr (mul_pos hN_pos (him_pos (Fin.last M_ch))))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (him_ge_bot k) hN_pos.le))
  have hCw_sqrt_le (k : Fin (M_ch + 1)) : Cw * Real.sqrt (u k) ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu_le_bot k))
      (weakBootstrapConst_pos hc₂ hc₃ hη_pos.le).le).trans hsmall_bot
  have hE₂_sqrt_le (k : Fin (M_ch + 1)) : 4 * E₂ * Real.sqrt (u k) ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left (4 * E₂) _) (Real.sqrt_nonneg _)).trans
      (hCw_sqrt_le k)
  have hsqrt_u_le1 (k : Fin (M_ch + 1)) : Real.sqrt (u k) ≤ 1 := by
    nlinarith [hE₂_sqrt_le k, hE₂_ge2, hδ₀_half, Real.sqrt_nonneg (u k)]
  have hu_le_sqrt (k : Fin (M_ch + 1)) : u k ≤ Real.sqrt (u k) := by
    have hsq := mul_le_mul_of_nonneg_left (hsqrt_u_le1 k) (Real.sqrt_nonneg (u k))
    rwa [Real.mul_self_sqrt (hu_pos k).le, mul_one] at hsq
  have hE₂u_le1 (k : Fin (M_ch + 1)) : E₂ * u k ≤ 1 := by
    have h1 : E₂ * u k ≤ E₂ * Real.sqrt (u k) :=
      mul_le_mul_of_nonneg_left (hu_le_sqrt k) (by linarith)
    nlinarith [hE₂_sqrt_le k, hδ₀_half]
  let m : Fin (M_ch + 1) → ℂ := fun k ↦ resolventTransform (semicircleReal 0 1) (z k)
  let D : Fin (M_ch + 1) → ℂ := fun k ↦ semicircleStabilityDenom 0 1 (z k)
  let vavg : Fin (M_ch + 1) → ℂ := fun k ↦
    (M : ℂ)⁻¹ * ((minorResolvent (H ω) T (z k)).trace - (M : ℂ) * m k)
  have hD_ge_sqrt (k : Fin (M_ch + 1)) : Real.sqrt (z k).im ≤ ‖D k‖ :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (abs_nonneg _))).trans
      (sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom (him_pos k))
  have hD_pos (k : Fin (M_ch + 1)) : 0 < ‖D k‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (him_pos k)) (hD_ge_sqrt k)
  have hD_anti (k : Fin M_ch) : ‖D k.succ‖ ≤ ‖D k.castSucc‖ := by
    have hz_eq (idx : Fin (M_ch + 1)) : z idx = (E : ℂ) + ((z idx).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre idx]
    dsimp only [D]
    rw [hz_eq k.succ, hz_eq k.castSucc]
    exact iso_norm_scStabDenom_mono_im E (him_pos k.succ) (him_anti k)
  have hcombine (k : Fin (M_ch + 1)) (hv : ‖vavg k‖ ≤ 5 * Real.sqrt (A₂ * u k))
      (hdiag : ∀ i : Fin N, i ∉ T →
        ‖minorResolvent (H ω) T (z k) i i - (m k + vavg k)‖ ≤ (80 / c₁) * E₂ * u k) :
      ∀ i : Fin N, i ∉ T → ‖minorResolvent (H ω) T (z k) i i - m k‖ ≤ Cw * Real.sqrt (u k) := by
    intro i hi
    have htri : ‖minorResolvent (H ω) T (z k) i i - m k‖ ≤
        ‖minorResolvent (H ω) T (z k) i i - (m k + vavg k)‖ + ‖vavg k‖ := by
      have h := norm_add_le (minorResolvent (H ω) T (z k) i i - (m k + vavg k)) (vavg k)
      have heq : minorResolvent (H ω) T (z k) i i - (m k + vavg k) + vavg k =
          minorResolvent (H ω) T (z k) i i - m k := by ring
      rwa [heq] at h
    have hsq_split : Real.sqrt (A₂ * u k) = Real.sqrt A₂ * Real.sqrt (u k) :=
      Real.sqrt_mul hA₂_nn (u k)
    have h1 : (80 / c₁) * E₂ * u k ≤ (80 / c₁) * E₂ * Real.sqrt (u k) :=
      mul_le_mul_of_nonneg_left (hu_le_sqrt k) (mul_nonneg (by positivity) (by linarith))
    have hcomb : ((80 / c₁) * E₂ + 5 * Real.sqrt A₂) * Real.sqrt (u k) ≤ Cw * Real.sqrt (u k) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    have hd := hdiag i hi
    linarith
  have hind : ∀ k : Fin (M_ch + 1),
      (∀ i : Fin N, i ∉ T → ‖minorResolvent (H ω) T (z k) i i - m k‖ ≤ Cw * Real.sqrt (u k)) ∧
      (4 * Real.sqrt (A₂ * u k) ≤ ‖D k‖ → ‖vavg k‖ ≤ 2 * (A₂ * u k) / ‖D k‖) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hsmall0 (i : Fin N) (_ : i ∉ T) :
          ‖minorResolvent (H ω) T (z 0) i i - m 0‖ ≤ 2 / η_top := by
        have h1 : ‖minorResolvent (H ω) T (z 0) i i‖ ≤ η_top⁻¹ := by
          have h := norm_minorResolvent_apply_le (hW.isHermitian ω) T (him_pos 0).ne' i i
          rwa [abs_of_pos (him_pos 0), him0] at h
        have h2 : ‖m 0‖ ≤ η_top⁻¹ := by
          rw [← him0]; exact norm_resolventTransform_semicircleReal_le_inv_im (him_pos 0)
        calc ‖minorResolvent (H ω) T (z 0) i i - m 0‖
            ≤ ‖minorResolvent (H ω) T (z 0) i i‖ + ‖m 0‖ := norm_sub_le _ _
          _ ≤ η_top⁻¹ + η_top⁻¹ := add_le_add h1 h2
          _ = 2 / η_top := by ring
      have h2_le_δ : 2 / η_top ≤ δ₀ := by
        rw [div_le_iff₀ hη_pos]
        have h16 : 16 ≤ η_top * δ₀ := by rwa [div_le_iff₀ hδ₀_pos] at hηδ
        linarith
      have hstab0 := weak_step_stability hW hN T hT hN_lo hη_pos (him_lo 0) (him_le_top 0)
        hΛ₀ ω hHdiag (hfluct 0) (hE₂u_le1 0) (fun i hi ↦ (hsmall0 i hi).trans h2_le_δ)
      have hv0_le : ‖vavg 0‖ ≤ ‖D 0‖ / 2 := by
        have hv0_tr : ‖vavg 0‖ ≤ 2 / η_top := by
          dsimp only [vavg]
          rw [minor_vavg_eq_sum (H ω) T (z 0) (m 0), norm_mul, norm_inv, Complex.norm_natCast]
          calc (M : ℝ)⁻¹ * ‖∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T),
                  (minorResolvent (H ω) T (z 0) i i - m 0)‖
              ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ i ∉ T), (2 / η_top) :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun i hi ↦ hsmall0 i (Finset.mem_filter.mp hi).2))
                  (by positivity)
            _ = 2 / η_top := by
                rw [Finset.sum_const, card_filter_notMem, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hM_pos.ne', one_mul]
        have hsqrt1 : 1 ≤ Real.sqrt η_top := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have h2_le_D : 2 / η_top ≤ Real.sqrt η_top / 2 := by
          rw [div_le_div_iff₀ hη_pos (by norm_num)]; nlinarith
        have hD0 : Real.sqrt η_top ≤ ‖D 0‖ := by rw [← him0]; exact hD_ge_sqrt 0
        linarith
      have hq0 := quadratic_base_step (mul_nonneg hA₂_nn (hu_pos 0).le) (hD_pos 0)
        rfl hstab0.2 hv0_le
      exact ⟨hcombine 0 hq0.1 hstab0.1, hq0.2⟩
    | succ k ih =>
      have hjumps := weak_chain_step_jumps (hW.isHermitian ω) hN T hT
        (by rw [hre k.succ, hre k.castSucc]) (him_lo k.castSucc) (him_lo k.succ)
        (him_anti k) (him_step k)
      have hsmall_succ (i : Fin N) (hi : i ∉ T) :
          ‖minorResolvent (H ω) T (z k.succ) i i - m k.succ‖ ≤ δ₀ := by
        have hprev : ‖minorResolvent (H ω) T (z k.castSucc) i i - m k.castSucc‖ ≤ δ₀ / 2 :=
          (ih.1 i hi).trans (hCw_sqrt_le k.castSucc)
        have htri : ‖minorResolvent (H ω) T (z k.succ) i i - m k.succ‖ ≤
            ‖minorResolvent (H ω) T (z k.castSucc) i i - m k.castSucc‖ +
              ‖(minorResolvent (H ω) T (z k.succ) i i - m k.succ) -
                (minorResolvent (H ω) T (z k.castSucc) i i - m k.castSucc)‖ := by
          have := norm_add_le (minorResolvent (H ω) T (z k.castSucc) i i - m k.castSucc)
            ((minorResolvent (H ω) T (z k.succ) i i - m k.succ) -
              (minorResolvent (H ω) T (z k.castSucc) i i - m k.castSucc))
          simpa [add_sub_cancel] using this
        have h2N : 2 / (N : ℝ) ≤ δ₀ / 2 := by
          have : 2 / (N : ℝ) = (4 / (N : ℝ)) / 2 := by ring
          dsimp only [δ₀]; linarith
        linarith [hjumps.1 i]
      have hstab_s := weak_step_stability hW hN T hT hN_lo hη_pos (him_lo k.succ)
        (him_le_top k.succ) hΛ₀ ω hHdiag (hfluct k.succ) (hE₂u_le1 k.succ) hsmall_succ
      have hR_mono : A₂ * u k.castSucc ≤ A₂ * u k.succ :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by linarith)
            (Real.sqrt_pos.mpr (mul_pos hN_pos (him_pos k.succ)))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (him_anti k) hN_pos.le)))
          hA₂_nn
      have hq_s := quadratic_continuity_step (mul_nonneg hA₂_nn (hu_pos k.castSucc).le)
        hR_mono (hD_pos k.succ) (hD_anti k) rfl hstab_s.2 hjumps.2.1 hjumps.2.2 ih.2
      exact ⟨hcombine k.succ hq_s.1 hstab_s.1, hq_s.2⟩
  exact fun k ↦ (hind k).1

end DeterministicWeakBootstrap

/-! ### Deterministic multi-minor resolvent propagation -/

section MultiMinorPropagation

variable {N : ℕ}

/-- Deterministic linear-in-`|T|` propagation of entrywise resolvent control from `G = G^{(∅)}`
to arbitrary minors `G^{(T)}(z)` via `minorResolvent_rank_one_update`. -/
theorem minorResolvent_sub_empty_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {c_lo δ_o : ℝ} (hc_lo : 0 < c_lo) (hδ_o : 0 ≤ δ_o)
    (hdiag : ∀ i : Fin N, c_lo ≤ ‖minorResolvent A ∅ z i i‖)
    (hoff : ∀ i j : Fin N, i ≠ j → ‖minorResolvent A ∅ z i j‖ ≤ δ_o)
    (T : Finset (Fin N))
    (hT : (T.card : ℝ) * (8 * δ_o ^ 2 / c_lo) ≤ min (c_lo / 2) δ_o) :
    ∀ a b : Fin N, a ∉ T → b ∉ T →
      ‖minorResolvent A T z a b - minorResolvent A ∅ z a b‖ ≤
        (T.card : ℝ) * (8 * δ_o ^ 2 / c_lo) := by
  induction T using Finset.induction_on with
  | empty =>
    intro a b _ _
    simp
  | @insert t S ht ih =>
    intro a b ha hb
    have hcard_eq : ((insert t S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem ht]; push_cast; ring
    have hS_le : (S.card : ℝ) * (8 * δ_o ^ 2 / c_lo) ≤ min (c_lo / 2) δ_o := by
      have hstep : 0 ≤ 8 * δ_o ^ 2 / c_lo := by positivity
      rw [hcard_eq] at hT
      linarith
    have hIH := ih hS_le
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
    have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
    have hat : a ≠ t := fun h ↦ ha (Finset.mem_insert.mpr (Or.inl h))
    have hbt : b ≠ t := fun h ↦ hb (Finset.mem_insert.mpr (Or.inl h))
    have hup := minorResolvent_rank_one_update hA S hz haS hbS ht hat hbt
    have hGtt : c_lo / 2 ≤ ‖minorResolvent A S z t t‖ := by
      have hdiff := hIH t t ht ht
      have hrev := norm_sub_norm_le (minorResolvent A ∅ z t t) (minorResolvent A S z t t)
      rw [norm_sub_rev] at hrev
      linarith [hdiag t, hS_le.trans (min_le_left _ _)]
    have hGat : ‖minorResolvent A S z a t‖ ≤ 2 * δ_o := by
      have hdiff := hIH a t haS ht
      have htri : ‖minorResolvent A S z a t‖ ≤
          ‖minorResolvent A ∅ z a t‖ +
            ‖minorResolvent A S z a t - minorResolvent A ∅ z a t‖ := by
        have := norm_add_le (minorResolvent A ∅ z a t)
          (minorResolvent A S z a t - minorResolvent A ∅ z a t)
        simpa [add_sub_cancel] using this
      linarith [hoff a t hat, hS_le.trans (min_le_right _ _)]
    have hGtb : ‖minorResolvent A S z t b‖ ≤ 2 * δ_o := by
      have hdiff := hIH t b ht hbS
      have htri : ‖minorResolvent A S z t b‖ ≤
          ‖minorResolvent A ∅ z t b‖ +
            ‖minorResolvent A S z t b - minorResolvent A ∅ z t b‖ := by
        have := norm_add_le (minorResolvent A ∅ z t b)
          (minorResolvent A S z t b - minorResolvent A ∅ z t b)
        simpa [add_sub_cancel] using this
      linarith [hoff t b hbt.symm, hS_le.trans (min_le_right _ _)]
    have hstep_norm :
        ‖minorResolvent A (insert t S) z a b - minorResolvent A S z a b‖ ≤
          8 * δ_o ^ 2 / c_lo := by
      have heq : minorResolvent A (insert t S) z a b - minorResolvent A S z a b =
          -(minorResolvent A S z a t * minorResolvent A S z t b /
            minorResolvent A S z t t) := by linear_combination -hup
      rw [heq, norm_neg, norm_div, norm_mul]
      calc ‖minorResolvent A S z a t‖ * ‖minorResolvent A S z t b‖ /
              ‖minorResolvent A S z t t‖
          ≤ (2 * δ_o) * (2 * δ_o) / (c_lo / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hGat hGtb (norm_nonneg _) (by positivity)) (by positivity) hGtt
        _ = 8 * δ_o ^ 2 / c_lo := by field_simp [hc_lo.ne']; ring
    have htri :
        ‖minorResolvent A (insert t S) z a b - minorResolvent A ∅ z a b‖ ≤
          ‖minorResolvent A (insert t S) z a b - minorResolvent A S z a b‖ +
            ‖minorResolvent A S z a b - minorResolvent A ∅ z a b‖ := by
      have := norm_add_le (minorResolvent A (insert t S) z a b - minorResolvent A S z a b)
        (minorResolvent A S z a b - minorResolvent A ∅ z a b)
      simpa [sub_add_sub_cancel] using this
    rw [hcard_eq]
    linarith [hIH a b haS hbS]

end MultiMinorPropagation

/-! ### Weak local semicircle law on `localLawDomain N τ τ⁻¹ τ⁻¹` -/

section WeakLocalSemicircleLaw

/-- Elementary asymptotic threshold: for `a > 0` and `b > 0`, `C * N ^ (-a) ≤ b` for all large
`N`. -/
theorem exists_nat_mul_rpow_neg_le {C a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ (-a) ≤ b := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max C 0 / b) ^ a⁻¹)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlt : (max C 0 / b) ^ a⁻¹ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hpow : max C 0 / b ≤ (N : ℝ) ^ a := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlt.le ha.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ ha.ne', Real.rpow_one] at h
  rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos a)]
  calc C ≤ max C 0 := le_max_left _ _
    _ = (max C 0 / b) * b := (div_mul_cancel₀ _ hb.ne').symm
    _ ≤ (N : ℝ) ^ a * b := mul_le_mul_of_nonneg_right hpow hb.le
    _ = b * (N : ℝ) ^ a := mul_comm _ _

private lemma weak_offDiag_of_diag_bounds
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN1 : 1 ≤ N) {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) {η_top Λ₀ : ℝ}
    (hz_hi : z.im ≤ η_top) (hΛ₀ : 1 ≤ Λ₀) (ω : Ω)
    (hG0_le : ∀ a : Fin N, ‖minorResolvent (H ω) ∅ z a a‖ ≤ 5 / 4)
    {i j : Fin N} (hij : i ≠ j)
    (hG1_le : ‖minorResolvent (H ω) {i} z j j‖ ≤ 5 / 4)
    (hHij : ‖H ω i j‖ ≤ Λ₀ / Real.sqrt N)
    (hOff : ‖offDiagBilinear H ∅ z i j ω‖ ≤
      Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im /
        ((N : ℝ) ^ 2 * z.im))) :
    ‖minorResolvent (H ω) ∅ z i j‖ ≤
      2 * (2 + Real.sqrt η_top) * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hz_lo
  have htr0_le : (minorResolvent (H ω) ∅ z).trace.im ≤ (5 / 4 : ℝ) * (N : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    calc ∑ a : Fin N, (minorResolvent (H ω) ∅ z a a).im
        ≤ ∑ _ : Fin N, (5 / 4 : ℝ) := Finset.sum_le_sum fun a _ ↦
          ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hG0_le a)
      _ = (5 / 4 : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htr_ij_le : (minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im ≤ 4 * (N : ℝ) := by
    have hd1 := norm_trace_minorResolvent_sub_le_inv_im (hW.isHermitian ω) ∅ hz_pos
      (Finset.notMem_empty i)
    have hd2 := norm_trace_minorResolvent_sub_le_inv_im (hW.isHermitian ω) (insert i ∅)
      hz_pos (by simpa [Finset.mem_singleton] using hij.symm)
    have hi1 : (minorResolvent (H ω) (insert i ∅) z).trace.im ≤
        (minorResolvent (H ω) ∅ z).trace.im + z.im⁻¹ := by
      have h := (abs_le.mp ((Complex.abs_im_le_norm _).trans hd1)).1
      simp only [Complex.sub_im] at h; linarith
    have hi2 : (minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im ≤
        (minorResolvent (H ω) (insert i ∅) z).trace.im + z.im⁻¹ := by
      have h := (abs_le.mp ((Complex.abs_im_le_norm _).trans hd2)).1
      simp only [Complex.sub_im] at h; linarith
    have hinv_le : z.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ hz_pos hN_pos]; exact hz_lo
    linarith
  have hbil_le : ‖offDiagBilinear H ∅ z i j ω‖ ≤ 2 * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) := by
    refine hOff.trans ?_
    have hdiv : (minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im /
        ((N : ℝ) ^ 2 * z.im) ≤ 4 / ((N : ℝ) * z.im) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos hN_pos hz_pos)]
      nlinarith [htr_ij_le, mul_pos hN_pos hz_pos]
    have hsq : Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im /
        ((N : ℝ) ^ 2 * z.im)) ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
      calc Real.sqrt _
          ≤ Real.sqrt (4 / ((N : ℝ) * z.im)) := Real.sqrt_le_sqrt hdiv
        _ = 2 / Real.sqrt ((N : ℝ) * z.im) := by
            rw [Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    calc Λ₀ * Real.sqrt _
        ≤ Λ₀ * (2 / Real.sqrt ((N : ℝ) * z.im)) := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 2 * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) := by ring
  have hHij_le : ‖H ω i j‖ ≤ Real.sqrt η_top * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) := by
    refine hHij.trans ?_
    rw [Real.sqrt_mul hN_pos.le, mul_div_assoc',
      div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos)
        (mul_pos (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr hz_pos))]
    have h1 : Λ₀ * Real.sqrt z.im ≤ Λ₀ * Real.sqrt η_top :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_hi) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg N)
    linarith
  have hsymm := minorResolvent_offDiag_symm_eq (hW.isHermitian ω) ∅ hz_pos.ne'
    (Finset.notMem_empty i) (Finset.notMem_empty j) hij
  rw [hsymm, ← offDiagBilinear_def H ∅ z i j ω,
    show (insert i ∅ : Finset (Fin N)) = {i} by simp, norm_mul, norm_mul, norm_neg]
  have hprod : ‖minorResolvent (H ω) ∅ z i i‖ * ‖minorResolvent (H ω) {i} z j j‖ ≤ 2 := by
    have := mul_le_mul (hG0_le i) hG1_le (norm_nonneg _) (by norm_num)
    linarith
  have hpar : ‖H ω i j - offDiagBilinear H ∅ z i j ω‖ ≤
      (2 + Real.sqrt η_top) * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) := by
    have htri := norm_sub_le (H ω i j) (offDiagBilinear H ∅ z i j ω)
    linarith
  have hbd := mul_le_mul hprod hpar (norm_nonneg _) (by norm_num)
  linarith

private lemma measureReal_weak_bad_union_le
    {Ω : Type*} [MeasurableSpace Ω] {N M_ch p : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K Λ₀ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN1 : 1 ≤ N) (hp1 : 1 ≤ p) (hK1 : 1 ≤ K)
    (hΛ₀ : 0 < Λ₀)
    (hLp4 : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hmom4 : ∀ a b : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 4 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz_pos : 0 < z.im)
    {z_ch : Fin (M_ch + 1) → ℂ} (him_pos : ∀ k, 0 < (z_ch k).im) :
    let B_p : ℝ := max K (max (16 * (p : ℝ) * (K ^ 2 + c₂)) (2 * ((4 * p : ℝ) * K) ^ 2))
    let B_H : Set Ω :=
      ⋃ ij ∈ (Finset.univ : Finset (Fin N × Fin N)), {ω | Λ₀ / Real.sqrt N < ‖H ω ij.1 ij.2‖}
    let B_F0 : Set Ω :=
      ⋃ ki ∈ (Finset.univ : Finset (Fin (M_ch + 1) × Fin N)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ki.2 ∅) (z_ch ki.1)).trace.im /
            ((N : ℝ) ^ 2 * (z_ch ki.1).im)) < ‖diagFluct H P ∅ (z_ch ki.1) ki.2 ω‖}
    let B_F1 : Set Ω :=
      ⋃ jki ∈ (Finset.univ : Finset (Fin N × Fin (M_ch + 1) × Fin N)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert jki.2.2 {jki.1})
            (z_ch jki.2.1)).trace.im / ((N : ℝ) ^ 2 * (z_ch jki.2.1).im)) <
          ‖diagFluct H P {jki.1} (z_ch jki.2.1) jki.2.2 ω‖}
    let B_off : Set Ω :=
      ⋃ ij ∈ (Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ij.2 (insert ij.1 ∅)) z).trace.im /
            ((N : ℝ) ^ 2 * z.im)) < ‖offDiagBilinear H ∅ z ij.1 ij.2 ω‖}
    P.real (B_H ∪ B_F0 ∪ B_F1 ∪ B_off) ≤
      ((N : ℝ) ^ 2 + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 +
        (N : ℝ) ^ 2) * (2 * (B_p / Λ₀) ^ (2 * p)) := by
  intro B_p B_H B_F0 B_F1 B_off
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hBp_pos : 0 < B_p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB_H : P.real B_H ≤ (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
    refine (iso_measureReal_biUnion_le _ _).trans ?_
    calc ∑ ij : Fin N × Fin N, P.real {ω | Λ₀ / Real.sqrt N < ‖H ω ij.1 ij.2‖}
        ≤ ∑ _ : Fin N × Fin N, (2 * (B_p / Λ₀) ^ (2 * p)) := Finset.sum_le_sum fun ij _ ↦ ?_
      _ = (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sq]
    have hLp2 : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω ij.1 ij.2)
        ((2 * p : ℕ) : ℝ≥0∞) P := (hLp4 ij.1 ij.2).mono_exponent (by norm_cast; omega)
    have h1 := measureReal_norm_entry_gt_le hN1 p hp1 hΛ₀ hLp2
      (hmom4 ij.1 ij.2 (2 * p) (by omega) (by omega))
    have h2 : (K / Λ₀) ^ (2 * p) ≤ (B_p / Λ₀) ^ (2 * p) :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_left _ _) hΛ₀.le) _
    linarith [pow_nonneg (div_nonneg hBp_pos.le hΛ₀.le) (2 * p)]
  have hfluct_single (T : Finset (Fin N)) (k : Fin (M_ch + 1)) (i : Fin N) :
      P.real {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert i T) (z_ch k)).trace.im /
          ((N : ℝ) ^ 2 * (z_ch k).im)) < ‖diagFluct H P T (z_ch k) i ω‖} ≤
        2 * (B_p / Λ₀) ^ (2 * p) := by
    have h1 := measureReal_norm_diagFluct_gt_le hW hN1 T (him_pos k) i p hp1 hK1 hΛ₀
      (fun a ↦ hLp4 a i) (fun a ↦ hmom4 a i)
    have h2 : (16 * (p : ℝ) * (K ^ 2 + c₂) / Λ₀) ^ (2 * p) ≤ (B_p / Λ₀) ^ (2 * p) :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hΛ₀.le) _
    have h3 : (2 * ((4 * p : ℝ) * K) ^ 2 / Λ₀) ^ (2 * p) ≤ (B_p / Λ₀) ^ (2 * p) :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hΛ₀.le) _
    linarith
  have hB_F0 : P.real B_F0 ≤ ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) * (2 * (B_p / Λ₀) ^ (2 * p)) := by
    refine (iso_measureReal_biUnion_le _ _).trans ?_
    calc ∑ ki : Fin (M_ch + 1) × Fin N,
            P.real {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ki.2 ∅)
                (z_ch ki.1)).trace.im / ((N : ℝ) ^ 2 * (z_ch ki.1).im)) <
              ‖diagFluct H P ∅ (z_ch ki.1) ki.2 ω‖}
        ≤ ∑ _ : Fin (M_ch + 1) × Fin N, (2 * (B_p / Λ₀) ^ (2 * p)) :=
          Finset.sum_le_sum fun ki _ ↦ hfluct_single ∅ ki.1 ki.2
      _ = ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) * (2 * (B_p / Λ₀) ^ (2 * p)) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hB_F1 : P.real B_F1 ≤
      ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
    refine (iso_measureReal_biUnion_le _ _).trans ?_
    calc ∑ jki : Fin N × Fin (M_ch + 1) × Fin N,
            P.real {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert jki.2.2 {jki.1})
                (z_ch jki.2.1)).trace.im / ((N : ℝ) ^ 2 * (z_ch jki.2.1).im)) <
              ‖diagFluct H P {jki.1} (z_ch jki.2.1) jki.2.2 ω‖}
        ≤ ∑ _ : Fin N × Fin (M_ch + 1) × Fin N, (2 * (B_p / Λ₀) ^ (2 * p)) :=
          Finset.sum_le_sum fun jki _ ↦ hfluct_single {jki.1} jki.2.1 jki.2.2
      _ = ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hB_off : P.real B_off ≤ (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
    refine (iso_measureReal_biUnion_le _ _).trans ?_
    have hterm (ij : Fin N × Fin N)
        (hij : ij ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2)) :
        P.real {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ij.2 (insert ij.1 ∅))
            z).trace.im / ((N : ℝ) ^ 2 * z.im)) < ‖offDiagBilinear H ∅ z ij.1 ij.2 ω‖} ≤
          2 * (B_p / Λ₀) ^ (2 * p) := by
      have h1 := measureReal_norm_offDiagBilinear_gt_le hW hN1 ∅ hz_pos
        (Finset.mem_filter.mp hij).2 p hp1 (by linarith) hΛ₀
        (fun a ↦ hLp4 a ij.1) (fun b ↦ hLp4 b ij.2) (fun a ↦ hmom4 a ij.1) (fun b ↦ hmom4 b ij.2)
      have h2 : (((4 * p : ℝ) * K) ^ 2 / Λ₀) ^ (2 * p) ≤ (B_p / Λ₀) ^ (2 * p) := by
        refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hΛ₀.le) _
        have hle : ((4 * p : ℝ) * K) ^ 2 ≤ 2 * ((4 * p : ℝ) * K) ^ 2 := by
          linarith [sq_nonneg ((4 * p : ℝ) * K)]
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith [pow_nonneg (div_nonneg hBp_pos.le hΛ₀.le) (2 * p)]
    calc ∑ ij ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2), _
        ≤ ∑ _ ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2),
            (2 * (B_p / Λ₀) ^ (2 * p)) := Finset.sum_le_sum hterm
      _ ≤ ∑ _ : Fin N × Fin N, (2 * (B_p / Λ₀) ^ (2 * p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (N : ℝ) ^ 2 * (2 * (B_p / Λ₀) ^ (2 * p)) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sq]
  have hunion : P.real (B_H ∪ B_F0 ∪ B_F1 ∪ B_off) ≤
      P.real B_H + P.real B_F0 + P.real B_F1 + P.real B_off := by
    calc P.real (B_H ∪ B_F0 ∪ B_F1 ∪ B_off)
        ≤ P.real (B_H ∪ B_F0 ∪ B_F1) + P.real B_off := measureReal_union_le _ _
      _ ≤ P.real (B_H ∪ B_F0) + P.real B_F1 + P.real B_off := by
          linarith [measureReal_union_le (μ := P) (B_H ∪ B_F0) B_F1]
      _ ≤ P.real B_H + P.real B_F0 + P.real B_F1 + P.real B_off := by
          linarith [measureReal_union_le (μ := P) B_H B_F0]
  linarith

private lemma weak_bad_event_subset
    {Ω : Type*} [MeasurableSpace Ω] {N M_ch : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ η_top Λ₀ ε : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN256 : 256 ≤ N)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    (hN_step : 4 / (N : ℝ) ≤ min (c₁ / 192) (1 / 2))
    (hη_boot : max 10 (16 / min (c₁ / 192) (1 / 2)) ≤ η_top)
    {z : ℂ} (hz_invN : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ η_top)
    {z_ch : Fin (M_ch + 1) → ℂ}
    (hre_ch : ∀ k, (z_ch k).re = z.re) (him0 : (z_ch 0).im = η_top)
    (hz_last : z_ch (Fin.last M_ch) = z)
    (him_lo : ∀ k, (N : ℝ)⁻¹ ≤ (z_ch k).im)
    (him_anti : ∀ k : Fin M_ch, (z_ch k.succ).im ≤ (z_ch k.castSucc).im)
    (him_step : ∀ k : Fin M_ch, (z_ch k.castSucc).im - (z_ch k.succ).im ≤ ((N : ℝ) ^ 3)⁻¹)
    (hΛ₀_ge1 : 1 ≤ Λ₀)
    (hsmall_bot :
      weakBootstrapConst c₁ c₂ c₃ η_top *
        Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * (z_ch (Fin.last M_ch)).im)) ≤
          min (c₁ / 192) (1 / 2) / 2)
    (hCw_diag_le :
      weakBootstrapConst c₁ c₂ c₃ η_top *
        Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) ≤
          (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4))
    (hCoff_le :
      2 * (2 + Real.sqrt η_top) * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) ≤
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2)) :
    let B_H : Set Ω :=
      ⋃ ij ∈ (Finset.univ : Finset (Fin N × Fin N)), {ω | Λ₀ / Real.sqrt N < ‖H ω ij.1 ij.2‖}
    let B_F0 : Set Ω :=
      ⋃ ki ∈ (Finset.univ : Finset (Fin (M_ch + 1) × Fin N)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ki.2 ∅) (z_ch ki.1)).trace.im /
            ((N : ℝ) ^ 2 * (z_ch ki.1).im)) < ‖diagFluct H P ∅ (z_ch ki.1) ki.2 ω‖}
    let B_F1 : Set Ω :=
      ⋃ jki ∈ (Finset.univ : Finset (Fin N × Fin (M_ch + 1) × Fin N)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert jki.2.2 {jki.1})
            (z_ch jki.2.1)).trace.im / ((N : ℝ) ^ 2 * (z_ch jki.2.1).im)) <
          ‖diagFluct H P {jki.1} (z_ch jki.2.1) jki.2.2 ω‖}
    let B_off : Set Ω :=
      ⋃ ij ∈ (Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2)),
        {ω | Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert ij.2 (insert ij.1 ∅)) z).trace.im /
            ((N : ℝ) ^ 2 * z.im)) < ‖offDiagBilinear H ∅ z ij.1 ij.2 ω‖}
    {ω | (∃ i : Fin N,
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) <
          ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2) <
          ‖minorResolvent (H ω) ∅ z i j‖)} ⊆
      B_H ∪ B_F0 ∪ B_F1 ∪ B_off := by
  intro B_H B_F0 B_F1 B_off ω hω
  have hN1 : 1 ≤ N := by omega
  have hz_im_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hN1)) hz_invN
  have hδ₀_half : min (c₁ / 192) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨⟨hnotH, hnotF0⟩, hnotF1⟩, hnotOff⟩ := hnot
  have hH_all (i j : Fin N) : ‖H ω i j‖ ≤ Λ₀ / Real.sqrt N := by
    by_contra hgt; push Not at hgt
    exact hnotH (mem_biUnion (Finset.mem_univ (i, j)) hgt)
  have hF0_all (k : Fin (M_ch + 1)) (i : Fin N) :
      ‖diagFluct H P ∅ (z_ch k) i ω‖ ≤
        Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) (z_ch k)).trace.im /
          ((N : ℝ) ^ 2 * (z_ch k).im)) := by
    by_contra hgt; push Not at hgt
    exact hnotF0 (mem_biUnion (Finset.mem_univ (k, i)) hgt)
  have hF1_all (j : Fin N) (k : Fin (M_ch + 1)) (i : Fin N) :
      ‖diagFluct H P {j} (z_ch k) i ω‖ ≤
        Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert i {j}) (z_ch k)).trace.im /
          ((N : ℝ) ^ 2 * (z_ch k).im)) := by
    by_contra hgt; push Not at hgt
    exact hnotF1 (mem_biUnion (Finset.mem_univ (j, k, i)) hgt)
  have hOff_all (i j : Fin N) (hij : i ≠ j) :
      ‖offDiagBilinear H ∅ z i j ω‖ ≤
        Λ₀ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im /
          ((N : ℝ) ^ 2 * z.im)) := by
    by_contra hgt; push Not at hgt
    exact hnotOff (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hgt)
  have hdiag0 := weak_diag_local_law_on_chain hW hN256 ∅ (by simp) hN_lo hN_step
    hη_boot hre_ch him0 him_lo him_anti him_step hΛ₀_ge1 ω
    (fun i _ ↦ hH_all i i) (fun k i _ ↦ hF0_all k i) hsmall_bot (Fin.last M_ch)
  rw [hz_last] at hdiag0
  have hdiag1 (i : Fin N) := weak_diag_local_law_on_chain hW hN256 {i} (by simp)
    hN_lo hN_step hη_boot hre_ch him0 him_lo him_anti him_step hΛ₀_ge1 ω
    (fun a _ ↦ hH_all a a) (fun k a _ ↦ hF1_all i k a) hsmall_bot (Fin.last M_ch)
  simp_rw [hz_last] at hdiag1
  rw [hz_last] at hsmall_bot
  have hGii_le (i : Fin N) : ‖minorResolvent (H ω) ∅ z i i‖ ≤ 5 / 4 := by
    have h1 : ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        1 / 4 := by
      have h := (hdiag0 i (Finset.notMem_empty i)).trans hsmall_bot
      linarith
    have hm_le : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
      norm_resolventTransform_semicircleReal_zero_one_le_one hz_im_pos
    have htri := norm_add_le (resolventTransform (semicircleReal 0 1) z)
      (minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)
    rw [add_sub_cancel] at htri; linarith
  rcases hω with ⟨i, hi_gt⟩ | ⟨i, j, hij, hij_gt⟩
  · linarith [(hdiag0 i (Finset.notMem_empty i)).trans hCw_diag_le]
  · have hj_not : j ∉ ({i} : Finset (Fin N)) := by simpa [Finset.mem_singleton] using hij.symm
    have hGjj_i_le : ‖minorResolvent (H ω) {i} z j j‖ ≤ 5 / 4 := by
      have h1 : ‖minorResolvent (H ω) {i} z j j -
          resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 4 := by
        have h := (hdiag1 i j hj_not).trans hsmall_bot
        linarith
      have hm_le : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
        norm_resolventTransform_semicircleReal_zero_one_le_one hz_im_pos
      have htri := norm_add_le (resolventTransform (semicircleReal 0 1) z)
        (minorResolvent (H ω) {i} z j j - resolventTransform (semicircleReal 0 1) z)
      rw [add_sub_cancel] at htri; linarith
    have hGij_le := weak_offDiag_of_diag_bounds hW hN1 hz_invN hz_hi hΛ₀_ge1 ω
      hGii_le hij hGjj_i_le (hH_all i j) (hOff_all i j hij)
    linarith [hGij_le.trans hCoff_le]

private lemma weak_resolvent_at_N
    {Ω : Type*} [MeasurableSpace Ω] {N p : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ τ ε ε₁ D K : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN256 : 256 ≤ N) (hp1 : 1 ≤ p) (hK1 : 1 ≤ K)
    (hτ0 : 0 < τ) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (hε₁_τ : ε₁ ≤ τ / 4)
    (hexp : D + 6 ≤ (p : ℝ) * ε₁)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    (hN_step : 4 / (N : ℝ) ≤ min (c₁ / 192) (1 / 2))
    (hCw_bot :
      weakBootstrapConst c₁ c₂ c₃ (max τ⁻¹ (max 10 (16 / min (c₁ / 192) (1 / 2)))) *
        (N : ℝ) ^ (-((3 / 16 : ℝ) * τ)) ≤ min (c₁ / 192) (1 / 2) / 2)
    (hCw_eps :
      weakBootstrapConst c₁ c₂ c₃ (max τ⁻¹ (max 10 (16 / min (c₁ / 192) (1 / 2)))) *
        (N : ℝ) ^ (-(ε₁ / 4)) ≤ 1)
    (hCoff_eps :
      2 * (2 + Real.sqrt (max τ⁻¹ (max 10 (16 / min (c₁ / 192) (1 / 2))))) *
        (N : ℝ) ^ (-(ε₁ / 2)) ≤ 1)
    (hCtot_le :
      (2 * max τ⁻¹ (max 10 (16 / min (c₁ / 192) (1 / 2))) + 6) * 2 *
        (max K (max (16 * (p : ℝ) * (K ^ 2 + c₂)) (2 * ((4 * p : ℝ) * K) ^ 2))) ^ (2 * p) ≤
          (N : ℝ))
    (hLp4 : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hmom4 : ∀ a b : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 4 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    {z : ℂ} (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
    P.real {ω |
      (∃ i : Fin N,
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) <
          ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
      (∃ i j : Fin N, i ≠ j ∧
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2) <
          ‖minorResolvent (H ω) ∅ z i j‖)} ≤ (N : ℝ) ^ (-D) := by
  rw [mem_localLawDomain_iff] at hz
  obtain ⟨hc₁, hc₂, hc₃⟩ := wigner_params hW
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let δ₀ : ℝ := min (c₁ / 192) (1 / 2)
  let η_top : ℝ := max τ⁻¹ (max 10 (16 / δ₀))
  have hη_boot : max 10 (16 / δ₀) ≤ η_top := le_max_right _ _
  have hη_ge10 : 10 ≤ η_top := (le_max_left _ _).trans hη_boot
  have hη_pos : 0 < η_top := by linarith
  let Cw : ℝ := weakBootstrapConst c₁ c₂ c₃ η_top
  have hCw_pos : 0 < Cw := weakBootstrapConst_pos hc₂ hc₃ hη_pos.le
  let B_p : ℝ := max K (max (16 * (p : ℝ) * (K ^ 2 + c₂)) (2 * ((4 * p : ℝ) * K) ^ 2))
  have hz_lo : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im := hz.2.1
  have hz_hi : z.im ≤ η_top := hz.2.2.trans (le_max_left _ _)
  have hz_invN : (N : ℝ)⁻¹ ≤ z.im := by
    calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ ≤ z.im := hz_lo
  have hz_im_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hz_invN
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz_im_pos
  have hNη_ge_pow : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := by
    calc (N : ℝ) ^ τ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by
          rw [← Real.rpow_add hN_pos]; ring_nf
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz_lo hN_pos.le
  let M_ch : ℕ := Nat.ceil (η_top * (N : ℝ) ^ 3)
  have hMch_ge : η_top * (N : ℝ) ^ 3 ≤ (M_ch : ℝ) := Nat.le_ceil _
  have hMch_pos : (0 : ℝ) < M_ch := lt_of_lt_of_le (by positivity) hMch_ge
  let η_ch : Fin (M_ch + 1) → ℝ := fun k ↦
    η_top - ((k : ℕ) : ℝ) / (M_ch : ℝ) * (η_top - z.im)
  let z_ch : Fin (M_ch + 1) → ℂ := fun k ↦ (z.re : ℂ) + (η_ch k : ℂ) * Complex.I
  have hre_ch (k : Fin (M_ch + 1)) : (z_ch k).re = z.re := by simp [z_ch]
  have him_ch (k : Fin (M_ch + 1)) : (z_ch k).im = η_ch k := by simp [z_ch]
  have him0 : (z_ch 0).im = η_top := by simp [z_ch, η_ch]
  have hz_last : z_ch (Fin.last M_ch) = z := by
    apply Complex.ext
    · simp [z_ch]
    · simp [z_ch, η_ch, div_self hMch_pos.ne']
  have him_lo (k : Fin (M_ch + 1)) : (N : ℝ)⁻¹ ≤ (z_ch k).im := by
    refine hz_invN.trans ?_
    rw [him_ch]; dsimp only [η_ch]
    have hk_le : ((k : ℕ) : ℝ) / (M_ch : ℝ) ≤ 1 :=
      (div_le_one hMch_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
    have hdiff_nn : 0 ≤ η_top - z.im := sub_nonneg.mpr hz_hi
    nlinarith
  have him_pos (k : Fin (M_ch + 1)) : 0 < (z_ch k).im :=
    lt_of_lt_of_le (inv_pos.mpr hN_pos) (him_lo k)
  have him_anti (k : Fin M_ch) : (z_ch k.succ).im ≤ (z_ch k.castSucc).im := by
    rw [him_ch, him_ch]; dsimp only [η_ch]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hdiff_nn : 0 ≤ η_top - z.im := sub_nonneg.mpr hz_hi
    have hdiv : ((k : ℕ) : ℝ) / (M_ch : ℝ) ≤ (((k : ℕ) : ℝ) + 1) / (M_ch : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hMch_pos.le
    nlinarith
  have him_step (k : Fin M_ch) : (z_ch k.castSucc).im - (z_ch k.succ).im ≤ ((N : ℝ) ^ 3)⁻¹ := by
    rw [him_ch, him_ch]; dsimp only [η_ch]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : (η_top - ((k : ℕ) : ℝ) / (M_ch : ℝ) * (η_top - z.im)) -
        (η_top - (((k : ℕ) : ℝ) + 1) / (M_ch : ℝ) * (η_top - z.im)) =
        (η_top - z.im) / (M_ch : ℝ) := by ring
    rw [hsub]
    calc (η_top - z.im) / (M_ch : ℝ)
        ≤ η_top / (M_ch : ℝ) := div_le_div_of_nonneg_right (by linarith) hMch_pos.le
      _ ≤ η_top / (η_top * (N : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left hη_pos.le (by positivity) hMch_ge
      _ = ((N : ℝ) ^ 3)⁻¹ := by field_simp [hη_pos.ne', hN_pos.ne']
  let Λ₀ : ℝ := (N : ℝ) ^ (ε₁ / 2)
  have hΛ₀_ge1 : 1 ≤ Λ₀ := Real.one_le_rpow hN_ge1 (by positivity)
  have hΛ₀_pos : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one hΛ₀_ge1
  have hsqrt_bot_eq :
      Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) =
        (N : ℝ) ^ (ε₁ / 4) * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_div hΛ₀_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hNη_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hNη_pos.le]
    congr 1 <;> congr 1 <;> ring
  have hinv_sqrt_eq :
      Λ₀ / Real.sqrt ((N : ℝ) * z.im) =
        (N : ℝ) ^ (ε₁ / 2) * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hNη_pos.le]
    congr 2; ring
  have hsmall_bot :
      Cw * Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * (z_ch (Fin.last M_ch)).im)) ≤ δ₀ / 2 := by
    rw [hz_last, hsqrt_bot_eq]
    have hpow_le : ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-τ / 4) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos τ).le hNη_ge_pow
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul hN_pos.le] at h1
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, show -τ / 4 = -(τ * ((1 : ℝ) / 4)) by ring,
        Real.rpow_neg hNη_pos.le, Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) h1
    calc Cw * ((N : ℝ) ^ (ε₁ / 4) * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4))
        ≤ Cw * ((N : ℝ) ^ (ε₁ / 4) * (N : ℝ) ^ (-τ / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hN_pos.le _)) hCw_pos.le
      _ = Cw * (N : ℝ) ^ ((ε₁ - τ) / 4) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ Cw * (N : ℝ) ^ (-((3 / 16 : ℝ) * τ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hCw_pos.le
      _ ≤ δ₀ / 2 := hCw_bot
  have hCw_diag_le :
      Cw * Real.sqrt (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) ≤
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) := by
    rw [hsqrt_bot_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNη_pos.le _)
    have h1 : Cw * (N : ℝ) ^ (ε₁ / 4) ≤ (N : ℝ) ^ (ε₁ / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hCw_eps (Real.rpow_nonneg hN_pos.le (ε₁ / 2))
      rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos] at hmul
      convert hmul using 2; congr 1; ring
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
  have hCoff_le :
      2 * (2 + Real.sqrt η_top) * (Λ₀ / Real.sqrt ((N : ℝ) * z.im)) ≤
        (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2) := by
    rw [hinv_sqrt_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNη_pos.le _)
    have h1 : 2 * (2 + Real.sqrt η_top) * (N : ℝ) ^ (ε₁ / 2) ≤ (N : ℝ) ^ ε₁ := by
      have hmul := mul_le_mul_of_nonneg_right hCoff_eps (Real.rpow_nonneg hN_pos.le ε₁)
      rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos] at hmul
      convert hmul using 2; congr 1; ring
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hε₁_le)
  have hsub := weak_bad_event_subset hW hN256 hN_lo hN_step hη_boot hz_invN hz_hi
    hre_ch him0 hz_last him_lo him_anti him_step hΛ₀_ge1 hsmall_bot hCw_diag_le hCoff_le
  have hbad := measureReal_weak_bad_union_le hW hN1 hp1 hK1 hΛ₀_pos hLp4 hmom4 hz_im_pos him_pos
  have hMch_le : ((M_ch + 1 : ℕ) : ℝ) ≤ (η_top + 2) * (N : ℝ) ^ 3 := by
    have hlt : (M_ch : ℝ) < η_top * (N : ℝ) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_ge1
    push_cast; linarith only [hlt, h1]
  have hcount :
      (N : ℝ) ^ 2 + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 +
        (N : ℝ) ^ 2 ≤ (2 * η_top + 6) * (N : ℝ) ^ 5 := by
    have hN2_le : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    have hMN1 : ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (η_top + 2) * (N : ℝ) ^ 5 := by
      calc ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ)
          ≤ ((η_top + 2) * (N : ℝ) ^ 3) * (N : ℝ) := mul_le_mul_of_nonneg_right hMch_le hN_pos.le
        _ = (η_top + 2) * (N : ℝ) ^ 4 := by ring
        _ ≤ (η_top + 2) * (N : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN_ge1 (by norm_num)) (by positivity)
    have hMN2 : ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤ (η_top + 2) * (N : ℝ) ^ 5 := by
      calc ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2
          ≤ ((η_top + 2) * (N : ℝ) ^ 3) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hMch_le (by positivity)
        _ = (η_top + 2) * (N : ℝ) ^ 5 := by ring
    linarith only [hN2_le, hMN1, hMN2]
  have hΛ_pow : (B_p / Λ₀) ^ (2 * p) = B_p ^ (2 * p) * (N : ℝ) ^ (-((p : ℝ) * ε₁)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast Λ₀ (2 * p),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 2; push_cast; ring
  calc P.real {ω | _}
      ≤ P.real _ := measureReal_mono hsub
    _ ≤ ((N : ℝ) ^ 2 + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) + ((M_ch + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 +
          (N : ℝ) ^ 2) * (2 * (B_p / Λ₀) ^ (2 * p)) := hbad
    _ ≤ (2 * η_top + 6) * (N : ℝ) ^ 5 * (2 * (B_p / Λ₀) ^ (2 * p)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((2 * η_top + 6) * 2 * B_p ^ (2 * p)) *
          ((N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ (-((p : ℝ) * ε₁))) := by
        rw [hΛ_pow, show (N : ℝ) ^ (5 : ℝ) = (N : ℝ) ^ (5 : ℕ) by norm_cast]; ring
    _ ≤ (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ (-((p : ℝ) * ε₁))) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hCtot_le (by positivity)
    _ = (N : ℝ) ^ (6 - (p : ℝ) * ε₁) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hexp])

/-- **Weak local semicircle law event**: for every `τ ∈ (0, 1)`, `ε > 0`, and `D > 0`, there exists
`N₀` such that for all `N ≥ N₀` and `z ∈ localLawDomain N τ τ⁻¹ τ⁻¹`, with probability at least
`1 - N ^ (-D)` we simultaneously have
`‖G_{ii}(z) - m_sc(z)‖ ≤ N^ε (N η)^{-1/4}` and `‖G_{ij}(z)‖ ≤ N^ε (N η)^{-1/2}` (`i ≠ j`). -/
theorem exists_N0_weak_resolvent_event
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      (P N).real {ω |
        (∃ i : Fin N,
          (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) <
            ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
        (∃ i j : Fin N, i ≠ j ∧
          (N : ℝ) ^ ε * ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 2) <
            ‖minorResolvent (H N ω) ∅ z i j‖)} ≤ (N : ℝ) ^ (-D) := by
  have hWd1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  have hc₁ : 0 < c₁ := hWd1.1
  have hτ0 : 0 < τ := hτ.1
  let ε₁ : ℝ := min ε (τ / 4)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
  let δ₀ : ℝ := min (c₁ / 192) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  let η_top : ℝ := max τ⁻¹ (max 10 (16 / δ₀))
  let Cw : ℝ := weakBootstrapConst c₁ c₂ c₃ η_top
  let C_off : ℝ := 2 * (2 + Real.sqrt η_top)
  obtain ⟨p, hp_gt⟩ := exists_nat_gt ((D + 6) / ε₁)
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < p := lt_trans (by positivity) hp_gt; simp [h] at this
  obtain ⟨K, hK1, hKmom⟩ := hasUniformMoments_le_pow hmom (M := 4 * p) (by omega)
  let B_p : ℝ := max K (max (16 * (p : ℝ) * (K ^ 2 + c₂)) (2 * ((4 * p : ℝ) * K) ^ 2))
  let C_tot : ℝ := (2 * η_top + 6) * 2 * B_p ^ (2 * p)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (c₁ + c₂ + c₃) / min (c₁ / 16) 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / δ₀)
  obtain ⟨N₃, hN₃⟩ := exists_nat_mul_rpow_neg_le (C := Cw) (a := (3 / 16 : ℝ) * τ) (b := δ₀ / 2)
    (by positivity) (by positivity)
  obtain ⟨N₄, hN₄⟩ := exists_nat_mul_rpow_neg_le (C := Cw) (a := ε₁ / 4) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N₅, hN₅⟩ := exists_nat_mul_rpow_neg_le (C := C_off) (a := ε₁ / 2) (b := 1)
    (by positivity) zero_lt_one
  obtain ⟨N₆, hN₆⟩ := exists_nat_gt C_tot
  refine ⟨max 256 (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))), fun N hN z hz ↦ ?_⟩
  have hN256 : 256 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1 := by
    have hlt : 2 * (c₁ + c₂ + c₃) / min (c₁ / 16) 1 < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    have hmin_pos : 0 < min (c₁ / 16) 1 := lt_min (by positivity) zero_lt_one
    rw [div_lt_iff₀ hmin_pos] at hlt
    rw [div_le_iff₀ hN_pos]; linarith
  have hN_step : 4 / (N : ℝ) ≤ δ₀ := by
    have hlt : 4 / δ₀ < (N : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
    rw [div_lt_iff₀ hδ₀_pos] at hlt
    rw [div_le_iff₀ hN_pos]; linarith
  exact weak_resolvent_at_N (hW N hN1) hN256 hp1 hK1 hτ0 hε₁_pos (min_le_left _ _)
    (min_le_right _ _) ((div_lt_iff₀ hε₁_pos).mp hp_gt).le hN_lo hN_step
    (hN₃ N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
    (hN₄ N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))
    (hN₅ N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))))
    (lt_of_lt_of_le hN₆ (Nat.cast_le.mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))))).le
    (fun a b ↦ (hKmom N hN1 a b).1)
    (fun a b m hm2 hm4 ↦ (hKmom N hN1 a b).2 m (by omega) hm4) hz

/-- Weak diagonal local semicircle law: `G_{ii}(z) - m_sc(z) ≺ (N * z.im)^(-1/4)` uniformly on
`localLawDomain N τ τ⁻¹ τ⁻¹`. -/
theorem isAsymptoticallyDominated_weak_diag
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {p : ℂ × Fin N | p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹})
      (fun N p ω ↦ (H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ p.2 p.2 -
        resolventTransform (semicircleReal 0 1) p.1)
      (fun N p _ ↦ ((N : ℝ) * p.1.im) ^ (-(1 : ℝ) / 4)) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, hN₀⟩ := exists_N0_weak_resolvent_event hW hmom hτ hε hD
  refine ⟨max 1 N₀, fun N hN p hp ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hp_im : 0 < p.1.im :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) (mem_localLawDomain_iff.mp hp).2.1
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₀ N ((le_max_right _ _).trans hN) p.1 hp)
  refine Or.inl ⟨p.2, ?_⟩
  have h := congr_fun
    (congr_fun (minorResolvent_empty ((hW N hN1).isHermitian ω) hp_im.ne') p.2) p.2
  rwa [h]

/-- Weak off-diagonal local semicircle law: `G_{ij}(z) ≺ (N * z.im)^(-1/2)` for `i ≠ j` uniformly
on `localLawDomain N τ τ⁻¹ τ⁻¹`. -/
theorem isAsymptoticallyDominated_weak_offDiag
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {p : ℂ × Fin N × Fin N | p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ p.2.1 ≠ p.2.2})
      (fun N p ω ↦ (H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ p.2.1 p.2.2)
      (fun N p _ ↦ ((N : ℝ) * p.1.im) ^ (-(1 : ℝ) / 2)) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, hN₀⟩ := exists_N0_weak_resolvent_event hW hmom hτ hε hD
  refine ⟨max 1 N₀, fun N hN p hp ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hp_im : 0 < p.1.im :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) (mem_localLawDomain_iff.mp hp.1).2.1
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₀ N ((le_max_right _ _).trans hN) p.1 hp.1)
  refine Or.inr ⟨p.2.1, p.2.2, hp.2, ?_⟩
  have h := congr_fun
    (congr_fun (minorResolvent_empty ((hW N hN1).isHermitian ω) hp_im.ne') p.2.1) p.2.2
  rwa [h]

end WeakLocalSemicircleLaw

end ProbabilityTheory
