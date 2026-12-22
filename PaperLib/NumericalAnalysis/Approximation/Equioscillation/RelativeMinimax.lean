module

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.WeightedError

/-!
# Relative-Error Minimax Polynomial Approximation and Degree-0 Bound

This module specializes weighted uniform polynomial approximation on `Set.Icc a b` to the
reciprocal weight `Polynomial.invWeight f hf` (`t ↦ (f t)⁻¹`) for a continuous strictly positive
function `f : C(Set.Icc a b, ℝ)`, establishes the closed-form degree-`0` relative minimax error
`(f₁ - f₀) / (f₀ + f₁)`, proves the universal strict `< 1` relative minimax bound for all degrees
`n : ℕ`, and provides non-degenerate positive and negative equioscillation witnesses.

## Main declarations

* `Polynomial.invWeight`: reciprocal weight `f⁻¹` for a strictly positive continuous function `f`,
  with `_def`, `_apply`, `_pos`, `invWeight_mul_sub_apply`, and `invWeight_mul_sub_eq_one_sub_div`
  API.
* `Polynomial.norm_invWeight_sub_const_eq` and `Polynomial.weightedBestUniformError_invWeight_zero`:
  exact relative uniform error of the harmonic-mean constant and closed-form degree-`0` relative
  minimax error `(f₁ - f₀) / (f₀ + f₁)`.
* `Polynomial.weightedBestUniformError_invWeight_lt_one`: strict `< 1` bound for degree-`n`
  relative minimax approximation on nonempty compact intervals.
* `Polynomial.isWeightedUniformEquioscillatingOn_invWeight_X_Icc` and
  `Polynomial.not_isWeightedUniformEquioscillatingOn_invWeight_one_X_Icc`: non-degenerate positive
  and negative witnesses for relative-error equioscillation of `x ↦ x` on `Set.Icc (1 : ℝ) 2`.

## References

* Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*, arXiv:2307.15600 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Relative-Error Minimax Specialization -/

/-- The reciprocal weight `t ↦ (f t)⁻¹` on `Set.Icc a b` associated with a continuous strictly
positive target function `f : C(Set.Icc a b, ℝ)`. -/
noncomputable def invWeight {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) :
    C(Set.Icc a b, ℝ) :=
  ⟨fun t ↦ (f t)⁻¹, f.continuous.inv₀ fun t ↦ (hf t).ne'⟩

/-- Definitional unfolding of `Polynomial.invWeight`. -/
theorem invWeight_def {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) :
    invWeight f hf = ⟨fun t ↦ (f t)⁻¹, f.continuous.inv₀ fun t ↦ (hf t).ne'⟩ := by
  rfl

/-- Pointwise evaluation of `Polynomial.invWeight`. -/
@[simp, grind =]
theorem invWeight_apply {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) (t : Set.Icc a b) :
    invWeight f hf t = (f t)⁻¹ := by
  rfl

/-- `Polynomial.invWeight f hf` is strictly positive everywhere on `Set.Icc a b`. -/
theorem invWeight_pos {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) (t : Set.Icc a b) :
    0 < invWeight f hf t :=
  inv_pos.mpr (hf t)

/-- Pointwise evaluation of the relative residual `invWeight f hf * (f - p|_{[a,b]})` as
`(f t - p.eval t.1) / f t`. -/
@[grind =]
theorem invWeight_mul_sub_apply {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) (p : ℝ[X])
    (t : Set.Icc a b) :
    (invWeight f hf * (f - p.toContinuousMapOn (Set.Icc a b))) t =
      (f t - p.eval t.val) / f t := by
  change (f t)⁻¹ * (f t - p.eval t.val) = (f t - p.eval t.val) / f t
  rw [div_eq_inv_mul]

/-- Pointwise identity `(invWeight f hf * (f - p|_{[a,b]})) t = 1 - p.eval t.1 / f t`. -/
theorem invWeight_mul_sub_eq_one_sub_div {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t)
    (p : ℝ[X]) (t : Set.Icc a b) :
    (invWeight f hf * (f - p.toContinuousMapOn (Set.Icc a b))) t =
      1 - p.eval t.val / f t := by
  rw [invWeight_mul_sub_apply, sub_div, div_self (hf t).ne']

/-- Exact relative uniform error of the harmonic-mean constant polynomial
`c₀ = 2 * f₀ * f₁ / (f₀ + f₁)` for a continuous positive function `f : C(Set.Icc a b, ℝ)`
attaining its minimum `f₀` and maximum `f₁` on `Set.Icc a b`. -/
theorem norm_invWeight_sub_const_eq {a b f₀ f₁ : ℝ} (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t)
    (hbounds : ∀ t, f₀ ≤ f t ∧ f t ≤ f₁) (hmin : ∃ t₀, f t₀ = f₀) (hmax : ∃ t₁, f t₁ = f₁) :
    ‖invWeight f hf * (f - (Polynomial.C (2 * f₀ * f₁ / (f₀ + f₁))).toContinuousMapOn
        (Set.Icc a b))‖ = (f₁ - f₀) / (f₀ + f₁) := by
  obtain ⟨t₀, ht₀⟩ := hmin
  obtain ⟨t₁, ht₁⟩ := hmax
  have hf₀_pos : 0 < f₀ := ht₀ ▸ hf t₀
  have hf₁_pos : 0 < f₁ := ht₁ ▸ hf t₁
  have hle : f₀ ≤ f₁ := (hbounds t₀).2 |> fun h ↦ ht₀ ▸ h
  have hsum_pos : 0 < f₀ + f₁ := by linarith
  have herr_nonneg : 0 ≤ (f₁ - f₀) / (f₀ + f₁) := div_nonneg (sub_nonneg.mpr hle) hsum_pos.le
  set c₀ : ℝ := 2 * f₀ * f₁ / (f₀ + f₁)
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ herr_nonneg).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, invWeight_mul_sub_apply, Polynomial.eval_C]
    have hft_pos : 0 < f t := hf t
    have hlo : f₀ ≤ f t := (hbounds t).1
    have hhi : f t ≤ f₁ := (hbounds t).2
    have hc₀_mul : c₀ * (f₀ + f₁) = 2 * f₀ * f₁ := div_mul_cancel₀ _ hsum_pos.ne'
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hft_pos]
      have h1 : -((f₁ - f₀) / (f₀ + f₁)) * f t ≤ f t - c₀ ↔
          -(f₁ - f₀) * f t ≤ (f t - c₀) * (f₀ + f₁) := by
        rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hsum_pos, neg_mul]
      rw [h1]
      nlinarith [hc₀_mul]
    · rw [div_le_iff₀ hft_pos]
      have h2 : f t - c₀ ≤ (f₁ - f₀) / (f₀ + f₁) * f t ↔
          (f t - c₀) * (f₀ + f₁) ≤ (f₁ - f₀) * f t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsum_pos]
      rw [h2]
      nlinarith [hc₀_mul]
  · have hle_norm := ContinuousMap.norm_coe_le_norm
      (invWeight f hf * (f - (Polynomial.C c₀).toContinuousMapOn (Set.Icc a b))) t₁
    rw [Real.norm_eq_abs, invWeight_mul_sub_apply, Polynomial.eval_C, ht₁] at hle_norm
    have hval1 : (f₁ - c₀) / f₁ = (f₁ - f₀) / (f₀ + f₁) := by
      dsimp only [c₀]
      field_simp [hsum_pos.ne', hf₁_pos.ne']
      ring
    rwa [hval1, abs_of_nonneg herr_nonneg] at hle_norm

/-- **Closed-form degree-`0` relative minimax error**: for a continuous strictly positive function
`f : C(Set.Icc a b, ℝ)` attaining minimum `f₀` and maximum `f₁` on `Set.Icc a b`, the degree-`0`
best relative uniform approximation error equals `(f₁ - f₀) / (f₀ + f₁)`. -/
theorem weightedBestUniformError_invWeight_zero {a b f₀ f₁ : ℝ} (f : C(Set.Icc a b, ℝ))
    (hf : ∀ t, 0 < f t) (hbounds : ∀ t, f₀ ≤ f t ∧ f t ≤ f₁)
    (hmin : ∃ t₀, f t₀ = f₀) (hmax : ∃ t₁, f t₁ = f₁) :
    weightedBestUniformError a b 0 (invWeight f hf) f = (f₁ - f₀) / (f₀ + f₁) := by
  obtain ⟨t₀, ht₀⟩ := hmin
  obtain ⟨t₁, ht₁⟩ := hmax
  have hf₀_pos : 0 < f₀ := ht₀ ▸ hf t₀
  have hf₁_pos : 0 < f₁ := ht₁ ▸ hf t₁
  have hle : f₀ ≤ f₁ := ht₀ ▸ (hbounds t₀).2
  have hsum_pos : 0 < f₀ + f₁ := by linarith
  set c₀ : ℝ := 2 * f₀ * f₁ / (f₀ + f₁)
  have hC_deg : Polynomial.C c₀ ∈ Polynomial.degreeLE ℝ 0 :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le
  have hupper : weightedBestUniformError a b 0 (invWeight f hf) f ≤ (f₁ - f₀) / (f₀ + f₁) := by
    rw [← norm_invWeight_sub_const_eq f hf hbounds ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩]
    exact weightedBestUniformError_le_of_mem_degreeLE (invWeight f hf) f hC_deg
  refine le_antisymm hupper ?_
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, sub_self, zero_div]
    exact weightedBestUniformError_nonneg a b 0 (invWeight f hf) f
  · have hne : t₀.val ≠ t₁.val := fun h ↦ by
      have hsub : t₀ = t₁ := Subtype.ext h
      linarith [hsub ▸ ht₀]
    have hval0 : (f₀ - c₀) / f₀ = -((f₁ - f₀) / (f₀ + f₁)) := by
      dsimp only [c₀]
      field_simp [hsum_pos.ne', hf₀_pos.ne']; ring
    have hval1 : (f₁ - c₀) / f₁ = (f₁ - f₀) / (f₀ + f₁) := by
      dsimp only [c₀]
      field_simp [hsum_pos.ne', hf₁_pos.ne']; ring
    rcases lt_or_gt_of_ne hne with hlt_x | hgt_x
    · let x : Fin 2 → ℝ := ![t₀.val, t₁.val]
      have hx : ∀ k : Fin 2, x k ∈ Set.Icc a b := fun k ↦ by
        fin_cases k
        · exact t₀.property
        · exact t₁.property
      have hx_mono : StrictMono x := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, lt_self_iff_false, not_lt_zero, Fin.isValue] at hij ⊢
        exact hlt_x
      refine le_weightedBestUniformError_of_forall_le_alternating (invWeight_pos f hf) f hC_deg
        hx_mono hx (σ := -1) (Or.inr rfl) fun k ↦ ?_
      fin_cases k
      · have hpt : (⟨x 0, hx 0⟩ : Set.Icc a b) = t₀ := Subtype.ext rfl
        simp only [Fin.zero_eta, Fin.isValue, pow_zero, mul_one, Polynomial.eval_C,
          hpt, invWeight_apply, ht₀]
        rw [← div_eq_inv_mul, hval0]; linarith
      · have hpt : (⟨x 1, hx 1⟩ : Set.Icc a b) = t₁ := Subtype.ext rfl
        simp only [Fin.mk_one, Fin.isValue, pow_one, Polynomial.eval_C, hpt,
          invWeight_apply, ht₁]
        rw [← div_eq_inv_mul, hval1]; linarith
    · let x : Fin 2 → ℝ := ![t₁.val, t₀.val]
      have hx : ∀ k : Fin 2, x k ∈ Set.Icc a b := fun k ↦ by
        fin_cases k
        · exact t₁.property
        · exact t₀.property
      have hx_mono : StrictMono x := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, lt_self_iff_false, not_lt_zero, Fin.isValue] at hij ⊢
        exact hgt_x
      refine le_weightedBestUniformError_of_forall_le_alternating (invWeight_pos f hf) f hC_deg
        hx_mono hx (σ := 1) (Or.inl rfl) fun k ↦ ?_
      fin_cases k
      · have hpt : (⟨x 0, hx 0⟩ : Set.Icc a b) = t₁ := Subtype.ext rfl
        simp only [Fin.zero_eta, Fin.isValue, pow_zero, mul_one, one_mul,
          Polynomial.eval_C, hpt, invWeight_apply, ht₁]
        rw [← div_eq_inv_mul, hval1]
      · have hpt : (⟨x 1, hx 1⟩ : Set.Icc a b) = t₀ := Subtype.ext rfl
        simp only [Fin.mk_one, Fin.isValue, pow_one, one_mul, Polynomial.eval_C, hpt,
          invWeight_apply, ht₀]
        rw [← div_eq_inv_mul, hval0]; linarith

/-- **Strict `< 1` relative minimax error bound for all degrees**: for `a ≤ b`, every polynomial
degree `n : ℕ`, and every continuous strictly positive function `f : C(Set.Icc a b, ℝ)`, the best
degree-`n` relative uniform approximation error satisfies
`Polynomial.weightedBestUniformError a b n (Polynomial.invWeight f hf) f < 1`. -/
theorem weightedBestUniformError_invWeight_lt_one {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (f : C(Set.Icc a b, ℝ)) (hf : ∀ t, 0 < f t) :
    weightedBestUniformError a b n (invWeight f hf) f < 1 := by
  have hne : (Set.univ : Set (Set.Icc a b)).Nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, trivial⟩
  obtain ⟨t₀, -, ht₀_min⟩ := isCompact_univ.exists_isMinOn hne f.continuous.continuousOn
  obtain ⟨t₁, -, ht₁_max⟩ := isCompact_univ.exists_isMaxOn hne f.continuous.continuousOn
  have hbounds : ∀ t : Set.Icc a b, f t₀ ≤ f t ∧ f t ≤ f t₁ := fun t ↦
    ⟨ht₀_min (Set.mem_univ t), ht₁_max (Set.mem_univ t)⟩
  have hle_deg0 :
      weightedBestUniformError a b n (invWeight f hf) f ≤
        weightedBestUniformError a b 0 (invWeight f hf) f :=
    weightedBestUniformError_anti a b (Nat.zero_le n) (invWeight f hf) f
  rw [weightedBestUniformError_invWeight_zero f hf hbounds ⟨t₀, rfl⟩ ⟨t₁, rfl⟩] at hle_deg0
  have hf₀_pos : 0 < f t₀ := hf t₀
  have hf₁_pos : 0 < f t₁ := hf t₁
  have hsum_pos : 0 < f t₀ + f t₁ := by linarith
  have hlt1 : (f t₁ - f t₀) / (f t₀ + f t₁) < 1 := by
    rw [div_lt_one hsum_pos]; linarith
  exact hle_deg0.trans_lt hlt1

/-! ### Non-Degenerate Positive and Negative Witnesses -/

/-- Non-degenerate positive witness for `Polynomial.IsWeightedUniformEquioscillatingOn`: for
`f(x) = x` on `Set.Icc (1 : ℝ) 2` with reciprocal weight `invWeight f`, the constant polynomial
`4 / 3` equioscillates at degree `0` at nodes `1 < 2` with relative uniform error `1 / 3`. -/
theorem isWeightedUniformEquioscillatingOn_invWeight_X_Icc :
    let f : C(Set.Icc (1 : ℝ) 2, ℝ) := Polynomial.X.toContinuousMapOn (Set.Icc (1 : ℝ) 2)
    have hf : ∀ t : Set.Icc (1 : ℝ) 2, 0 < f t := fun t ↦ by
      have : f t = t.val := by simp [f]
      linarith [t.property.1]
    IsWeightedUniformEquioscillatingOn 1 2 0 (invWeight f hf) f (Polynomial.C (4 / 3 : ℝ)) ∧
      ‖invWeight f hf * (f - (Polynomial.C (4 / 3 : ℝ)).toContinuousMapOn (Set.Icc (1 : ℝ) 2))‖ =
        1 / 3 := by
  intro f hf
  have hbounds : ∀ t : Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ f t ∧ f t ≤ 2 := fun t ↦ by
    have : f t = t.val := by simp [f]
    rw [this]; exact t.property
  have hmin : ∃ t₀ : Set.Icc (1 : ℝ) 2, f t₀ = 1 := ⟨⟨1, by norm_num⟩, by simp [f]⟩
  have hmax : ∃ t₁ : Set.Icc (1 : ℝ) 2, f t₁ = 2 := ⟨⟨2, by norm_num⟩, by simp [f]⟩
  have hnorm :
      ‖invWeight f hf * (f - (Polynomial.C (4 / 3 : ℝ)).toContinuousMapOn (Set.Icc (1 : ℝ) 2))‖ =
        1 / 3 := by
    have h := norm_invWeight_sub_const_eq f hf hbounds hmin hmax
    norm_num at h
    exact h
  refine ⟨?_, hnorm⟩
  refine isWeightedUniformEquioscillatingOn_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le, ![(1 : ℝ), 2],
      fun k ↦ by fin_cases k <;> norm_num, -1,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢, Or.inr rfl, fun k ↦ ?_⟩
  rw [hnorm]
  fin_cases k
  · simp [f, invWeight_apply]; norm_num
  · simp [f, invWeight_apply]; norm_num

/-- Non-degenerate negative witness for `Polynomial.IsWeightedUniformEquioscillatingOn`: for
`f(x) = x` on `Set.Icc (1 : ℝ) 2` with reciprocal weight `invWeight f`, the constant polynomial
`1` does not equioscillate at degree `0`. -/
theorem not_isWeightedUniformEquioscillatingOn_invWeight_one_X_Icc :
    let f : C(Set.Icc (1 : ℝ) 2, ℝ) := Polynomial.X.toContinuousMapOn (Set.Icc (1 : ℝ) 2)
    have hf : ∀ t : Set.Icc (1 : ℝ) 2, 0 < f t := fun t ↦ by
      have : f t = t.val := by simp [f]
      linarith [t.property.1]
    ¬ IsWeightedUniformEquioscillatingOn 1 2 0 (invWeight f hf) f (Polynomial.C (1 : ℝ)) := by
  intro f hf heq
  obtain ⟨_, x, hx, σ, _, hσ, halt⟩ := isWeightedUniformEquioscillatingOn_iff.mp heq
  set E := ‖invWeight f hf * (f - (Polynomial.C (1 : ℝ)).toContinuousMapOn (Set.Icc (1 : ℝ) 2))‖
  have hE_pos : 0 < E := by
    have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
    have hle := ContinuousMap.norm_coe_le_norm
      (invWeight f hf * (f - (Polynomial.C (1 : ℝ)).toContinuousMapOn (Set.Icc (1 : ℝ) 2)))
      ⟨2, h2⟩
    have hval : ‖(invWeight f hf *
        (f - (Polynomial.C (1 : ℝ)).toContinuousMapOn (Set.Icc (1 : ℝ) 2))) ⟨2, h2⟩‖ = 1 / 2 := by
      rw [Real.norm_eq_abs, invWeight_mul_sub_apply, Polynomial.eval_C]
      have hf2 : f ⟨2, h2⟩ = 2 := by simp [f]
      rw [hf2]; norm_num
    linarith
  have hnonneg : ∀ k : Fin 2, 0 ≤ invWeight f hf ⟨x k, hx k⟩ * (f ⟨x k, hx k⟩ - 1) := fun k ↦ by
    have hfx : f ⟨x k, hx k⟩ = x k := by simp [f]
    rw [hfx]
    exact mul_nonneg (invWeight_pos f hf ⟨x k, hx k⟩).le (sub_nonneg.mpr (hx k).1)
  have h0 : invWeight f hf ⟨x 0, hx 0⟩ * (f ⟨x 0, hx 0⟩ - 1) = σ * E := by
    simpa using halt 0
  have h1 : invWeight f hf ⟨x 1, hx 1⟩ * (f ⟨x 1, hx 1⟩ - 1) = -σ * E := by
    simpa using halt 1
  rcases hσ with rfl | rfl <;> linarith [hnonneg 0, hnonneg 1]

end Polynomial

end
