module

public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Mixed-Precision Diagonally Implicit Runge–Kutta Methods and Stabilized Corrections

Banach- and Hilbert-space theory for mixed-precision diagonally implicit Runge–Kutta (DIRK)
methods, explicit fixed-point corrections, and linearly implicit stabilized corrections (including
explicit–implicit–null resolvent preconditioning via Lax–Milgram coercivity).

## Main declarations

- Part 1 (`MPDIRK`): `IsMPDIRKStageSolution`, `mpDirkStages`,
  `isMPDIRKStageSolution_mpDirkStages`, `eq_mpDirkStages_of_isMPDIRKStageSolution`,
  `existsUnique_isMPDIRKStageSolution`, `mpDirkIncrement`, `mpDirkStep`, `mpDirkStep_self`,
  `norm_mpDirkStages_sub_le`, `norm_mpDirkIncrement_sub_le`, `norm_mpDirkStep_sub_le`,
  `hasLipschitzIncrement_mpDirkStep`, `norm_mpDirkStages_sub_stages_le`,
  `norm_mpDirkStep_sub_rkStep_le`, `norm_mpDirkStep_iterate_sub_rkStep_iterate_le`,
  `exists_mpDirkStep_ne_rkStep`.
- Part 2 (`ExplicitCorr`): `explicitCorrStep`, `explicitCorrIter`,
  `contractingWith_explicitCorrStep`, `norm_explicitCorrIter_sub_le`, `tendsto_explicitCorrIter`,
  `explicitCorrIter_neg_mul`, `explicitCorrIter_oscillation_eq_one`,
  `not_tendsto_explicitCorrIter_of_eq_one`, `tendsto_norm_explicitCorrIter_atTop_of_one_lt`,
  `not_tendsto_explicitCorrIter_of_one_lt`, `mpDirkExplicitCorrStages`, `mpDirkExplicitCorrStep`,
  `norm_mpDirkExplicitCorrStages_sub_stages_le`, `norm_mpDirkExplicitCorrStep_sub_rkStep_le`,
  `norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le`.
- Part 3 (`StabCorr` & EIN): `IsStabCorrStep`, `stabResidual`, `stabCorrUpdate`, `stabCorrIter`,
  `isStabCorrStep_iff_eq_stabCorrUpdate`, `stabCorrUpdate_one`, `stabCorrUpdate_eq_self_iff`,
  `stabCorrUpdate_sub_eq`, `stabCorrUpdate_sub_eq_of_isFixedPt`, `stabCorrUpdate_affine_eq`,
  `dissipativeResolventEquiv`, `norm_dissipativeResolventEquiv_le_one`,
  `norm_stabCorrIter_ein_sub_le`, `mpDirkStabCorrStages`, `mpDirkStabCorrStep`,
  `norm_mpDirkStabCorrStages_sub_stages_le`, `norm_mpDirkStabCorrStep_sub_rkStep_le`,
  `norm_mpDirkStabCorrStep_iterate_sub_rkStep_iterate_le`,
  `exists_explicit_diverges_and_ein_converges`.

## References

* César Herrera, John Driscoll, Sigal Gottlieb, Zachary J. Grant, Tej Sai Kakumanu, et al.,
  *Performance Evaluation of Stabilized Corrections for Mixed Precision Runge--Kutta Methods*,
  arXiv:2607.10967 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ButcherTableau

/-! ### Part 1: Mixed-Precision DIRK Stage Equations -/

section MPDIRKAlgebraic
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Mixed-precision DIRK stage condition: strictly lower stages `j.1 < i.1` use `f` while the
diagonal entry `j = i` uses `fPert`. -/
def IsMPDIRKStageSolution (T : ButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop := ∀ i : Fin s, Y i = y₀ + h • ∑ j : Fin s,
  if j.val < i.val then T.matrix i j • f (Y j) else if j = i then T.matrix i i • fPert (Y i) else 0
lemma isMPDIRKStageSolution_def (T : ButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.IsMPDIRKStageSolution f fPert h y₀ Y = (∀ i : Fin s, Y i = y₀ + h •
      ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j)
        else if j = i then T.matrix i i • fPert (Y i) else 0) := rfl
@[simp, grind =] lemma isMPDIRKStageSolution_iff {T : ButcherTableau s} {f fPert : E → E} {h : ℝ}
    {y₀ : E} {Y : Fin s → E} : T.IsMPDIRKStageSolution f fPert h y₀ Y ↔ ∀ i : Fin s, Y i = y₀ +
      h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j)
        else if j = i then T.matrix i i • fPert (Y i) else 0 := Iff.rfl

private lemma isMPDIRKStageSolution_iff_split {T : ButcherTableau s} {f fPert : E → E} {h : ℝ}
    {y₀ : E} {Y : Fin s → E} : T.IsMPDIRKStageSolution f fPert h y₀ Y ↔ ∀ i : Fin s, Y i =
      (y₀ + h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j) else 0) +
        (T.matrix i i * h) • fPert (Y i) := by
  refine forall_congr' fun i ↦ ?_
  have hdiag : T.matrix i i • fPert (Y i) =
      ∑ j : Fin s, if j = i then T.matrix i i • fPert (Y i) else 0 := by simp
  have hsum : (∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j)
        else if j = i then T.matrix i i • fPert (Y i) else 0) =
      (∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j) else 0) +
        T.matrix i i • fPert (Y i) := by
    rw [hdiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val < i.val
      · have hne : j ≠ i := fun hji ↦ (lt_irrefl i.val) (hji ▸ hj); simp [hj, hne]
      · by_cases hji : j = i
        · subst hji; simp
        · simp [hj, hji]
  rw [hsum, smul_add, ← add_assoc, smul_smul, mul_comm h (T.matrix i i)]

/-- For diagonally implicit `T`, `IsMPDIRKStageSolution` at `fPert = f` agrees with
`IsStageSolution`. -/
theorem isMPDIRKStageSolution_self_iff {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit)
    {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsMPDIRKStageSolution f f h y₀ Y ↔ T.IsStageSolution f h y₀ Y := by
  rw [isMPDIRKStageSolution_iff, isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j)
        else if j = i then T.matrix i i • f (Y i) else 0) =
      ∑ j : Fin s, T.matrix i j • f (Y j) := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j.val < i.val
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · have hij : i < j := Fin.lt_def.mpr
          (lt_of_le_of_ne (Nat.le_of_not_lt hj) fun heq ↦ hji (Fin.ext heq.symm))
        simp [hj, hji, (isDiagonallyImplicit_iff.mp hT) i j hij]
  rw [hsum, eq_comm]

end MPDIRKAlgebraic

/-! ### Private Helpers -/

section Helpers

private lemma fin_fun_ext_lt {s : ℕ} {α : Type*} {Y Z : Fin s → α}
    (h : ∀ i : Fin s, (∀ j : Fin s, j.val < i.val → Y j = Z j) → Y i = Z i) : Y = Z := by
  ext i; suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → Y m = Z m from hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => intro m hm; exact h m fun j hj ↦ ih j.val (hm ▸ hj) j rfl

private lemma gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa [gronwallEnvelope_zero_left] using ht
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ_pos.le)) 1) hΛ_pos.le

private lemma sum_lt_add_diag_le_rowSumNorm {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, if j.val < i.val then |T.matrix i j| else 0) + |T.matrix i i| ≤ T.rowSumNorm := by
  have hsingle : |T.matrix i i| = ∑ j : Fin s, if j = i then |T.matrix i j| else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (T.sum_abs_matrix_le_rowSumNorm i)
  by_cases hj : j.val < i.val
  · have hne : j ≠ i := fun hji ↦ (lt_irrefl i.val) (hji ▸ hj); simp [hj, hne]
  · by_cases hji : j = i <;> simp [hj, hji]

private lemma sum_lt_le_rowSumNorm {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, if j.val < i.val then |T.matrix i j| else 0) ≤ T.rowSumNorm :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (sum_lt_add_diag_le_rowSumNorm T i)

private lemma diag_abs_le_rowSumNorm {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    |T.matrix i i| ≤ T.rowSumNorm :=
  (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)).trans
    (sum_lt_add_diag_le_rowSumNorm T i)

private lemma yExp_sub_norm_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {f : E → E} {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (y₀ : E) (Y Z : Fin s → E)
    (i : Fin s) (hYZ : ∀ j : Fin s, j.val < i.val → ‖Y j - Z j‖ ≤ M) :
    ‖(y₀ + h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j) else 0) -
        (y₀ + h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Z j) else 0)‖ ≤
      |h| * (∑ j : Fin s, if j.val < i.val then |T.matrix i j| else 0) * L * M := by
  have hsub : (y₀ + h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Y j) else 0) -
        (y₀ + h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • f (Z j) else 0) =
      h • ∑ j : Fin s, if j.val < i.val then T.matrix i j • (f (Y j) - f (Z j)) else 0 := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (h • ·) (Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val < i.val <;> simp [hj, smul_sub])
  have hsum : ‖∑ j : Fin s, if j.val < i.val then T.matrix i j • (f (Y j) - f (Z j)) else 0‖ ≤
      (∑ j : Fin s, if j.val < i.val then |T.matrix i j| else 0) * (L * M) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    by_cases hj : j.val < i.val
    · rw [ite_eq_left hj, ite_eq_left hj, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((hf (Y j) (Z j)).trans (mul_le_mul_of_nonneg_left (hYZ j hj) hL)) (abs_nonneg _)
    · simp [hj]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)

private lemma norm_stageInit_sub_exact_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f fPert : E → E} {L ε θ α h : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hρ : |α * h| * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    {yExp₁ yExp₂ yInit yExact : E} (hInit : yInit = yExp₁ + (α * h) • fPert yInit)
    (hExact : yExact = yExp₂ + (α * h) • f yExact) :
    ‖yInit - yExact‖ ≤ (1 - θ)⁻¹ * (‖yExp₁ - yExp₂‖ + |α * h| * ε) := by
  have hsplit : yInit - yExact =
      (yExp₁ - yExp₂) + (α * h) • ((fPert yInit - f yInit) + (f yInit - f yExact)) := by
    nth_rw 1 [hInit, hExact]; module
  have hnorm : ‖yInit - yExact‖ ≤ ‖yExp₁ - yExp₂‖ + |α * h| * (ε + L * ‖yInit - yExact‖) := by
    refine (hsplit ▸ norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hpert yInit) (hf yInit yExact))) (abs_nonneg _)
  have hmul : |α * h| * L * ‖yInit - yExact‖ ≤ θ * ‖yInit - yExact‖ :=
    mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ.2)]
  linarith [show |α * h| * (ε + L * ‖yInit - yExact‖) =
    |α * h| * ε + |α * h| * L * ‖yInit - yExact‖ by ring]

private lemma affine_recurrence_le {d : ℕ → ℝ} {A ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ m : ℕ, d (m + 1) ≤ A + ρ * d m) (k : ℕ) :
    d k ≤ (∑ r ∈ Finset.range k, ρ ^ r) * A + ρ ^ k * d 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc d (m + 1) ≤ A + ρ * d m := hstep m
      _ ≤ A + ρ * ((∑ r ∈ Finset.range m, ρ ^ r) * A + ρ ^ m * d 0) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ)
      _ = (∑ r ∈ Finset.range (m + 1), ρ ^ r) * A + ρ ^ (m + 1) * d 0 := by
            rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring

private lemma sum_geom_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑ r ∈ Finset.range k, ρ ^ r ≤ (1 - ρ)⁻¹ := by
  rw [geom_sum_eq hρ1.ne]; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have := pow_nonneg hρ0 k
  have ha : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne; have hb : 1 - ρ ≠ 0 := h1ρ.ne'
  rw [show (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) by field_simp; ring, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1ρ.le

private lemma sum_geom_add_pow_mul_inv_le {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρθ : ρ ≤ θ) (hθ1 : θ < 1)
    (k : ℕ) : (∑ j ∈ Finset.range k, ρ ^ j) + ρ ^ k * (1 - θ)⁻¹ ≤ (1 - θ)⁻¹ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have hρ1 : ρ < 1 := hρθ.trans_lt hθ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1 : (∑ j ∈ Finset.range k, ρ ^ j) * (1 - θ) ≤ (∑ j ∈ Finset.range k, ρ ^ j) * (1 - ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)
  have hgeom : (∑ j ∈ Finset.range k, ρ ^ j) * (1 - ρ) + ρ ^ k = 1 := by
    rw [geom_sum_eq hρ1.ne]; have ha : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
    have hb : 1 - ρ ≠ 0 := h1ρ.ne'; field_simp; ring
  have hmul : ((∑ j ∈ Finset.range k, ρ ^ j) + ρ ^ k * (1 - θ)⁻¹) * (1 - θ) ≤ 1 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h1θ.ne', mul_one]; linarith
  rw [inv_eq_one_div, le_div_iff₀ h1θ]; simpa [one_div] using hmul

private lemma norm_corrStages_rec_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {f : E → E} {L θ h C_exp A_k : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C_exp)
    (hA : 0 ≤ A_k) (hθ : 0 ≤ θ) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (y₀ : E) (Y Z : Fin s → E)
    (hstep : ∀ m : Fin s, ‖Y m - Z m‖ ≤ C_exp *
      ‖(y₀ + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) -
       (y₀ + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0)‖ + A_k)
    (i : Fin s) : ‖Y i - Z i‖ ≤ A_k * (1 + C_exp * θ) ^ i.val := by
  let β : ℝ := C_exp * θ; have hβ : 0 ≤ β := mul_nonneg hC hθ
  suffices hrec : ∀ n : ℕ, ∀ m : Fin s, m.val = n → ‖Y m - Z m‖ ≤ A_k * (1 + β) ^ m.val from
    hrec i.val i rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · have hz1 : (∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      have hz2 : (∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      simpa [hm0, hz1, hz2] using hstep m
    · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hMp : 0 ≤ A_k * (1 + β) ^ p := by positivity
      have hexp := (yExp_sub_norm_le T hL hf h y₀ Y Z m fun j hj ↦
        (ih j.val (hm ▸ hj) j rfl).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (by omega)) hA)).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_lt_le_rowSumNorm T m)
            (abs_nonneg h)) hL).trans hh) hMp)
      have h1 : A_k ≤ A_k * (1 + β) ^ p := le_mul_of_one_le_right hA (one_le_pow₀ (by linarith))
      calc ‖Y m - Z m‖ ≤ C_exp * (θ * (A_k * (1 + β) ^ p)) + A_k :=
            (hstep m).trans (add_le_add (mul_le_mul_of_nonneg_left hexp hC) le_rfl)
        _ ≤ β * (A_k * (1 + β) ^ p) + A_k * (1 + β) ^ p := by dsimp only [β]; linarith
        _ = A_k * (1 + β) ^ m.val := by rw [hp, pow_succ']; ring
private lemma norm_stageOut_sub_rkStep_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h B : ℝ}
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (y₀ : E) (Y : Fin s → E)
    (hY : ∀ i : Fin s, ‖Y i - T.stages hf hL hθ hh y₀ i‖ ≤ B) :
    ‖T.stageOut f h y₀ Y - T.rkStep hf hL hθ hh y₀‖ ≤ |h| * T.weightNorm * L * B := by
  have hdiff : T.stageOut f h y₀ Y - T.rkStep hf hL hθ hh y₀ =
      h • ∑ i : Fin s, T.weights i • (f (Y i) - f (T.stages hf hL hθ hh y₀ i)) := by
    rw [stageOut_apply, rkStep_apply, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (h • ·) (Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub])
  have hsum : ‖∑ i : Fin s, T.weights i • (f (Y i) - f (T.stages hf hL hθ hh y₀ i))‖ ≤
      T.weightNorm * (L * B) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, weightNorm_def]))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hf _ _).trans (mul_le_mul_of_nonneg_left (hY i) hL))
      (abs_nonneg _)
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans_eq (by ring)
private lemma norm_corrStep_sub_rkStep_of_stage_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E}
    {L θ h ε A_base β : ℝ} {k : ℕ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hA : 0 ≤ A_base) (hβ : 0 ≤ β)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (y₀ : E) (Y : Fin s → E)
    (hY : ∀ i : Fin s, ‖Y i - T.stages hf hL hθ hh y₀ i‖ ≤
      A_base * (1 + β) ^ i.val * ε * |h| ^ (k + 1)) :
    ‖T.stageOut f h y₀ Y - T.rkStep hf hL hθ hh y₀‖ ≤
      T.weightNorm * L * A_base * (1 + β) ^ (s - 1) * ε * |h| ^ (k + 2) := by
  refine (norm_stageOut_sub_rkStep_le T hL hθ hh hf y₀ Y fun i ↦ (hY i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt i.isLt)) hA) hε)
      (pow_nonneg (abs_nonneg h) (k + 1)))).trans_eq ?_
  rw [Nat.pred_eq_sub_one, show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
private lemma norm_iterate_sub_rkStep_iterate_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h C_loc T_end : ℝ}
    {p n : ℕ} (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hh_pos : 0 < h) (hC : 0 ≤ C_loc)
    (hnT : (n : ℝ) * h ≤ T_end) {Φ : E → E}
    (hstep : ∀ w : E, ‖Φ w - T.rkStep hf hL hθ hh w‖ ≤ C_loc * h ^ (p + 1)) (y₀ : E) :
    ‖Φ^[n] y₀ - (T.rkStep hf hL hθ hh)^[n] y₀‖ ≤
      C_loc * gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end * h ^ p := by
  let Λ : ℝ := T.weightNorm * L / (1 - θ)
  have hΛ : 0 ≤ Λ := div_nonneg (mul_nonneg T.weightNorm_nonneg hL) (sub_pos.mpr hθ.2).le
  let y : ℝ → E := fun t ↦ Φ^[⌊t / h⌋₊] y₀
  have hgron := norm_iterate_sub_le_gronwallEnvelope (Φ := fun _ ↦ T.rkStep hf hL hθ hh)
    (φ := fun _ ↦ Φ) (y := y) (p := p) (n := n) y₀ hh_pos.le hΛ hC
    (fun u v ↦ by simpa [Λ, abs_of_pos hh_pos] using T.norm_rkStep_sub_le hf hL hθ hh u v)
    (fun m _ ↦ by
      have hm1 : (((m : ℝ) + 1) * h) / h = ((m + 1 : ℕ) : ℝ) := by
        rw [mul_div_cancel_right₀ _ hh_pos.ne']; push_cast; ring
      simp only [y, hm1, mul_div_cancel_right₀ _ hh_pos.ne', Nat.floor_natCast,
        Function.iterate_succ_apply'])
    (fun m _ ↦ by rw [localTruncationDefect_apply, norm_sub_rev]; exact hstep (y (m * h)))
  have hy0 : y 0 = y₀ := by simp [y]
  have hyn : y (n * h) = Φ^[n] y₀ := by simp [y, mul_div_cancel_right₀ _ hh_pos.ne']
  rw [hy0, hyn, sub_self, norm_zero, mul_zero, zero_add, norm_sub_rev] at hgron
  exact (hgron.trans (mul_le_mul_of_nonneg_left (gronwallEnvelope_mono_right hΛ hnT)
    (mul_nonneg hC (pow_nonneg hh_pos.le p)))).trans_eq (by ring)
end Helpers

/-! ### Part 2: Explicit Fixed-Point Corrections and Stability Barrier -/

section ExplicitCorrectionsAlgebraic
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Single-stage explicit fixed-point correction `yExp + (α * h) • f y`. -/
def explicitCorrStep (f : E → E) (h α : ℝ) (yExp y : E) : E := yExp + (α * h) • f y
lemma explicitCorrStep_def (f : E → E) (h α : ℝ) (yExp : E) :
    explicitCorrStep f h α yExp = fun y ↦ yExp + (α * h) • f y := rfl
@[simp, grind =] lemma explicitCorrStep_apply (f : E → E) (h α : ℝ) (yExp y : E) :
    explicitCorrStep f h α yExp y = yExp + (α * h) • f y := rfl
/-- Iterated explicit correction sequence `(explicitCorrStep f h α yExp)^[k] y₀`. -/
def explicitCorrIter (f : E → E) (h α : ℝ) (yExp y₀ : E) (k : ℕ) : E :=
  (explicitCorrStep f h α yExp)^[k] y₀
lemma explicitCorrIter_def (f : E → E) (h α : ℝ) (yExp y₀ : E) (k : ℕ) :
    explicitCorrIter f h α yExp y₀ k = (explicitCorrStep f h α yExp)^[k] y₀ := rfl
@[simp, grind =] lemma explicitCorrIter_zero (f : E → E) (h α : ℝ) (yExp y₀ : E) :
    explicitCorrIter f h α yExp y₀ 0 = y₀ := rfl
@[simp, grind =] lemma explicitCorrIter_succ (f : E → E) (h α : ℝ) (yExp y₀ : E) (k : ℕ) :
    explicitCorrIter f h α yExp y₀ (k + 1) =
      explicitCorrStep f h α yExp (explicitCorrIter f h α yExp y₀ k) :=
  Function.iterate_succ_apply' _ _ _

end ExplicitCorrectionsAlgebraic

section ExplicitCorrectionsNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under `|h * α| * L ≤ q < 1`, `explicitCorrStep f h α yExp` is a `q`-contraction. -/
theorem contractingWith_explicitCorrStep {f : E → E} {L q h α : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hq : q < 1)
    (hh : |h * α| * L ≤ q) (yExp : E) :
    ContractingWith ⟨q, (mul_nonneg (abs_nonneg _) hL).trans hh⟩
      (explicitCorrStep f h α yExp) := by
  refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (explicitCorrStep f h α yExp u) (explicitCorrStep f h α yExp v) ≤ q * dist u v
  rw [dist_eq_norm, dist_eq_norm, explicitCorrStep_apply, explicitCorrStep_apply,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h1 : |α * h| * ‖f u - f v‖ ≤ |h * α| * L * ‖u - v‖ := by
    rw [mul_comm α h, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf u v) (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg (u - v)))

/-- Contraction rate bound: under `|α * h| * L ≤ q` and `y* = yExp + (α * h) • f y*`,
`‖explicitCorrIter f h α yExp y₀ k - y*‖ ≤ q ^ k * ‖y₀ - y*‖`. -/
theorem norm_explicitCorrIter_sub_le {f : E → E} {L q h α : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hq : |α * h| * L ≤ q)
    {yExp y₀ yStar : E} (hy : yStar = yExp + (α * h) • f yStar) (k : ℕ) :
    ‖explicitCorrIter f h α yExp y₀ k - yStar‖ ≤ q ^ k * ‖y₀ - yStar‖ := by
  let d : ℕ → ℝ := fun m ↦ ‖explicitCorrIter f h α yExp y₀ m - yStar‖
  have hstep : ∀ m : ℕ, d (m + 1) ≤ 0 + q * d m := fun m ↦ by
    dsimp only [d]; rw [zero_add, explicitCorrIter_succ, explicitCorrStep_apply]
    have hsplit : yExp + (α * h) • f (explicitCorrIter f h α yExp y₀ m) - yStar =
        (α * h) • (f (explicitCorrIter f h α yExp y₀ m) - f yStar) := by
      nth_rw 1 [hy]; rw [add_sub_add_left_eq_sub, smul_sub]
    rw [hsplit, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  simpa [d] using affine_recurrence_le ((mul_nonneg (abs_nonneg _) hL).trans hq) hstep k

/-- Convergence of explicit corrections under `|α * h| * L ≤ q < 1`. -/
theorem tendsto_explicitCorrIter {f : E → E} {L q h α : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hq : |α * h| * L ≤ q)
    (hq_lt : q < 1) {yExp y₀ yStar : E} (hy : yStar = yExp + (α * h) • f yStar) :
    Filter.Tendsto (fun k ↦ explicitCorrIter f h α yExp y₀ k) Filter.atTop (nhds yStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_explicitCorrIter_sub_le hf hL hq hy)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ((mul_nonneg (abs_nonneg _) hL).trans hq)
      hq_lt).mul_const ‖y₀ - yStar‖)

end ExplicitCorrectionsNormed

section ExplicitCorrectionsBarrier

/-- Closed-form power law for explicit corrections on `fun y : ℝ ↦ -L * y` around `0`. -/
theorem explicitCorrIter_neg_mul (L h α y₀ : ℝ) (k : ℕ) :
    explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k = (-(α * h * L)) ^ k * y₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [explicitCorrIter_succ, explicitCorrStep_apply, ih, smul_eq_mul, zero_add, pow_succ']; ring

/-- At `α * h * L = 1`, explicit correction on `fun y : ℝ ↦ -L * y` oscillates as `(-1)^k * y₀`. -/
theorem explicitCorrIter_oscillation_eq_one {L h α : ℝ} (hcrit : α * h * L = 1) (y₀ : ℝ) (k : ℕ) :
    explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k = (-1 : ℝ) ^ k * y₀ := by
  rw [explicitCorrIter_neg_mul, hcrit]
/-- Stability barrier at `α * h * L = 1`: for `y₀ ≠ 0`, explicit correction fails to converge. -/
theorem not_tendsto_explicitCorrIter_of_eq_one {L h α y₀ : ℝ} (hcrit : α * h * L = 1)
    (hy₀ : y₀ ≠ 0) : ¬ ∃ z : ℝ, Filter.Tendsto
      (fun k ↦ explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k) Filter.atTop (nhds z) := by
  rintro ⟨z, hz⟩
  have h2 : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have h21 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have heven : Filter.Tendsto (fun _ : ℕ ↦ y₀) Filter.atTop (nhds z) := (hz.comp h2).congr fun k ↦
    by dsimp; rw [explicitCorrIter_oscillation_eq_one hcrit]; simp [pow_mul]
  have hodd : Filter.Tendsto (fun _ : ℕ ↦ -y₀) Filter.atTop (nhds z) := (hz.comp h21).congr fun k ↦
    by dsimp; rw [explicitCorrIter_oscillation_eq_one hcrit]; simp [pow_succ, pow_mul]
  exact hy₀ (by linarith [tendsto_const_nhds_iff.mp heven, tendsto_const_nhds_iff.mp hodd])
/-- Supercritical divergence (`1 < α * h * L`): for `y₀ ≠ 0`, `‖explicitCorrIter ... k‖ → ∞`. -/
theorem tendsto_norm_explicitCorrIter_atTop_of_one_lt {L h α y₀ : ℝ} (hgt : 1 < α * h * L)
    (hy₀ : y₀ ≠ 0) : Filter.Tendsto
      (fun k ↦ ‖explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k‖) Filter.atTop Filter.atTop := by
  have heq : (fun k ↦ ‖explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k‖) =
      fun k ↦ (α * h * L) ^ k * |y₀| := by
    ext k; rw [explicitCorrIter_neg_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by linarith)]
  rw [heq]; exact (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (abs_pos.mpr hy₀)
/-- Supercritical non-convergence (`1 < α * h * L`): for `y₀ ≠ 0`, explicit correction diverges. -/
theorem not_tendsto_explicitCorrIter_of_one_lt {L h α y₀ : ℝ} (hgt : 1 < α * h * L)
    (hy₀ : y₀ ≠ 0) : ¬ ∃ z : ℝ, Filter.Tendsto
      (fun k ↦ explicitCorrIter (fun y : ℝ ↦ -L * y) h α 0 y₀ k) Filter.atTop (nhds z) :=
  fun ⟨_, hz⟩ ↦ not_tendsto_atTop_of_tendsto_nhds hz.norm
    (tendsto_norm_explicitCorrIter_atTop_of_one_lt hgt hy₀)

end ExplicitCorrectionsBarrier

/-! ### Part 1 (cont.): Mixed-Precision DIRK Construction, Stability, and Global Error -/

section MPDIRKBanach
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Sequential Banach-space construction of mixed-precision DIRK stages. -/
noncomputable def mpDirkStages (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) : Fin s → E
  | i =>
    let yExp : E := y₀ + h • ∑ j : Fin s,
      if _ : j.val < i.val then T.matrix i j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0
    (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
      (explicitCorrStep fPert h (T.matrix i i) yExp)
termination_by i => i.val

lemma mpDirkStages_def (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) : T.mpDirkStages f hfPert hLp hθp hhp y₀ = fun i ↦
      let yExp : E := y₀ + h • ∑ j : Fin s, if j.val < i.val then
        T.matrix i j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0
      (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
        (explicitCorrStep fPert h (T.matrix i i) yExp) := by
  ext i; conv_lhs => rw [mpDirkStages]
  rfl

/-- Componentwise fixed-point equation satisfied by `ButcherTableau.mpDirkStages`. -/
theorem mpDirkStages_apply (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) (i : Fin s) :
    T.mpDirkStages f hfPert hLp hθp hhp y₀ i =
      (y₀ + h • ∑ j : Fin s, if j.val < i.val then
          T.matrix i j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0) +
        (T.matrix i i * h) • fPert (T.mpDirkStages f hfPert hLp hθp hhp y₀ i) := by
  have hfp := (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i)
    (y₀ + h • ∑ j : Fin s, if j.val < i.val then
      T.matrix i j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0)).fixedPoint_isFixedPt
  change explicitCorrStep fPert h (T.matrix i i) _ _ = _ at hfp
  rw [← congrFun (T.mpDirkStages_def f hfPert hLp hθp hhp y₀) i, explicitCorrStep_apply] at hfp
  exact hfp.symm

@[simp, grind =] lemma mpDirkStages_zero_step (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) (i : Fin s) : T.mpDirkStages f hfPert hLp hθp hhp y₀ i = y₀ := by
  simpa using T.mpDirkStages_apply f hfPert hLp hθp hhp y₀ i

/-- The sequentially constructed stages `T.mpDirkStages` satisfy `T.IsMPDIRKStageSolution`. -/
theorem isMPDIRKStageSolution_mpDirkStages (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) :
    T.IsMPDIRKStageSolution f fPert h y₀ (T.mpDirkStages f hfPert hLp hθp hhp y₀) :=
  isMPDIRKStageSolution_iff_split.mpr (T.mpDirkStages_apply f hfPert hLp hθp hhp y₀)

/-- Uniqueness of mixed-precision DIRK stage solutions under diagonal contraction. -/
theorem eq_mpDirkStages_of_isMPDIRKStageSolution (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    {y₀ : E} {Y : Fin s → E} (hY : T.IsMPDIRKStageSolution f fPert h y₀ Y) :
    Y = T.mpDirkStages f hfPert hLp hθp hhp y₀ := by
  refine fin_fun_ext_lt fun m hm ↦ ?_
  have hsum_eq : (∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) =
      ∑ j : Fin s, if j.val < m.val then
        T.matrix m j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val < m.val <;> [simp [hj, hm j hj]; simp [hj]]
  let yExp : E := y₀ + h • ∑ j : Fin s,
    if j.val < m.val then T.matrix m j • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ j) else 0
  have hfpY : Function.IsFixedPt (explicitCorrStep fPert h (T.matrix m m) yExp) (Y m) := by
    change yExp + (T.matrix m m * h) • fPert (Y m) = Y m
    dsimp only [yExp]; rw [← hsum_eq]; exact (isMPDIRKStageSolution_iff_split.mp hY m).symm
  rw [(contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp m) yExp).fixedPoint_unique hfpY]
  exact (congrFun (T.mpDirkStages_def f hfPert hLp hθp hhp y₀) m).symm
/-- Existence and uniqueness (`∃!`) of mixed-precision DIRK stage solutions. -/
theorem existsUnique_isMPDIRKStageSolution (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (y₀ : E) : ∃! Y : Fin s → E, T.IsMPDIRKStageSolution f fPert h y₀ Y :=
  ⟨_, T.isMPDIRKStageSolution_mpDirkStages f hfPert hLp hθp hhp y₀,
    fun _ ↦ T.eq_mpDirkStages_of_isMPDIRKStageSolution f hfPert hLp hθp hhp⟩
/-- When `T` is diagonally implicit and `fPert = f`, `mpDirkStages` coincides with `stages`. -/
theorem mpDirkStages_self {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit) {f : E → E}
    {L θ θp h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * L ≤ θp)
    (y₀ : E) : T.mpDirkStages f hf hL hθp hhp y₀ = T.stages hf hL hθ hh y₀ :=
  T.eq_stages_of_isStageSolution hf hL hθ hh ((T.isMPDIRKStageSolution_self_iff hT).mp
    (T.isMPDIRKStageSolution_mpDirkStages f hf hL hθp hhp y₀))

section MPDIRKIncrementAndStep
variable (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
/-- Mixed-precision DIRK increment map `∑_i b_i • f(Y^{mp}_i(h, y₀))`. -/
noncomputable def mpDirkIncrement (y₀ : E) : E :=
  ∑ i : Fin s, T.weights i • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ i)
lemma mpDirkIncrement_def : T.mpDirkIncrement f hfPert hLp hθp hhp =
    fun y₀ ↦ ∑ i : Fin s, T.weights i • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ i) := rfl
@[simp, grind =] lemma mpDirkIncrement_apply (y₀ : E) :
    T.mpDirkIncrement f hfPert hLp hθp hhp y₀ =
      ∑ i : Fin s, T.weights i • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ i) := rfl
/-- Mixed-precision DIRK one-step map `T.stageOut f h y₀ (T.mpDirkStages ... y₀)`. -/
noncomputable def mpDirkStep (y₀ : E) : E :=
  T.stageOut f h y₀ (T.mpDirkStages f hfPert hLp hθp hhp y₀)
lemma mpDirkStep_def : T.mpDirkStep f hfPert hLp hθp hhp =
    fun y₀ ↦ T.stageOut f h y₀ (T.mpDirkStages f hfPert hLp hθp hhp y₀) := rfl
@[simp, grind =] lemma mpDirkStep_apply (y₀ : E) : T.mpDirkStep f hfPert hLp hθp hhp y₀ =
    y₀ + h • ∑ i : Fin s, T.weights i • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ i) := rfl
/-- Increment decomposition `T.mpDirkStep ... y₀ = y₀ + h • T.mpDirkIncrement ... y₀`. -/
theorem mpDirkStep_eq_add_smul_mpDirkIncrement (y₀ : E) :
    T.mpDirkStep f hfPert hLp hθp hhp y₀ = y₀ + h • T.mpDirkIncrement f hfPert hLp hθp hhp y₀ :=
  rfl
omit h hhp in
@[grind =] lemma mpDirkStep_zero_step
    (hhp0 : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp) (y₀ : E) :
    T.mpDirkStep f hfPert hLp hθp hhp0 y₀ = y₀ := by simp [mpDirkStep_apply]

omit f hfPert hLp hθp hhp in
/-- When `T` is diagonally implicit and `fPert = f`, `mpDirkStep` agrees with `rkStep`. -/
theorem mpDirkStep_self {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit) {f : E → E}
    {L θ θp h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * L ≤ θp)
    (y₀ : E) : T.mpDirkStep f hf hL hθp hhp y₀ = T.rkStep hf hL hθ hh y₀ := by
  simp only [mpDirkStep_def, rkStep_def, T.mpDirkStages_self hT hf hL hθ hh hθp hhp y₀]

/-- Stage Lipschitz stability of `ButcherTableau.mpDirkStages`. -/
theorem norm_mpDirkStages_sub_le {L : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (u v : E) (i : Fin s) :
    ‖T.mpDirkStages f hfPert hLp hθp hhp u i - T.mpDirkStages f hfPert hLp hθp hhp v i‖ ≤
      (1 - θp)⁻¹ * (1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L) ^ i.val * ‖u - v‖ := by
  let Y := T.mpDirkStages f hfPert hLp hθp hhp u; let Z := T.mpDirkStages f hfPert hLp hθp hhp v
  let c : ℝ := (1 - θp)⁻¹; let R : ℝ := c * |h| * T.rowSumNorm * L
  have h1θp : 0 < 1 - θp := sub_pos.mpr hθp.2; have hc0 : 0 ≤ c := inv_nonneg.mpr h1θp.le
  have hR : 0 ≤ R := by have := T.rowSumNorm_nonneg; dsimp only [R]; positivity
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → ‖Y m - Z m‖ ≤ c * (1 + R) ^ m.val * ‖u - v‖ from
    hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hYm := T.mpDirkStages_apply f hfPert hLp hθp hhp u m
    have hZm := T.mpDirkStages_apply f hfPert hLp hθp hhp v m
    have hsplit : Y m - Z m = (u - v) +
        ((v + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) -
          (v + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0)) +
        (T.matrix m m * h) • (fPert (Y m) - fPert (Z m)) := by
      dsimp only [Y, Z]; nth_rw 1 [hYm, hZm]; rw [smul_sub]; abel
    have hdiag_le : |T.matrix m m * h| * ‖fPert (Y m) - fPert (Z m)‖ ≤ θp * ‖Y m - Z m‖ := by
      have h1 : |T.matrix m m * h| * ‖fPert (Y m) - fPert (Z m)‖ ≤
          |T.matrix m m * h| * Lp * ‖Y m - Z m‖ :=
        (mul_le_mul_of_nonneg_left (hfPert (Y m) (Z m)) (abs_nonneg _)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right (by rw [mul_comm (T.matrix m m) h]; exact hhp m)
        (norm_nonneg _))
    have hstep_bd : ‖Y m - Z m‖ ≤ (1 + R) ^ m.val * ‖u - v‖ + θp * ‖Y m - Z m‖ := by
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · have hz1 : (∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
        have hz2 : (∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
        rw [hz1, hz2, smul_zero, add_zero, sub_self, add_zero] at hsplit
        rw [hm0, pow_zero, one_mul]
        refine (hsplit ▸ norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]; exact hdiag_le
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hM : 0 ≤ c * (1 + R) ^ n * ‖u - v‖ := by positivity
        have hexp : ‖(v + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) -
              (v + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0)‖ ≤
            R * (1 + R) ^ n * ‖u - v‖ :=
          ((yExp_sub_norm_le T hL hf h v Y Z m fun j hj ↦ (ih j.val (hm ▸ hj) j rfl).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith) (by omega)) hc0) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (sum_lt_le_rowSumNorm T m) (abs_nonneg h)) hL) hM)).trans_eq
            (by dsimp only [R]; ring)
        have htri : ‖Y m - Z m‖ ≤ ‖u - v‖ + R * (1 + R) ^ n * ‖u - v‖ + θp * ‖Y m - Z m‖ := by
          refine (hsplit ▸ norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add le_rfl hexp)) ?_)
          rw [norm_smul, Real.norm_eq_abs]; exact hdiag_le
        have h1pow : (1 : ℝ) ≤ (1 + R) ^ n := one_le_pow₀ (by linarith)
        have hle1 : ‖u - v‖ ≤ (1 + R) ^ n * ‖u - v‖ := le_mul_of_one_le_left (norm_nonneg _) h1pow
        rw [hn, pow_succ']
        linarith [show (1 + R) * (1 + R) ^ n * ‖u - v‖ =
          (1 + R) ^ n * ‖u - v‖ + R * (1 + R) ^ n * ‖u - v‖ by ring]
    rw [show c * (1 + R) ^ m.val * ‖u - v‖ = c * ((1 + R) ^ m.val * ‖u - v‖) by ring]
    dsimp only [c]; rw [inv_mul_eq_div, le_div_iff₀ h1θp]; linarith

/-- Increment Lipschitz stability for `ButcherTableau.mpDirkIncrement`. -/
theorem norm_mpDirkIncrement_sub_le {L : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (u v : E) :
    ‖T.mpDirkIncrement f hfPert hLp hθp hhp u - T.mpDirkIncrement f hfPert hLp hθp hhp v‖ ≤
      T.weightNorm * L * (1 - θp)⁻¹ * (1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L) ^ (s - 1) *
        ‖u - v‖ := by
  have h1θp : 0 ≤ (1 - θp)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθp.2).le
  have hR_nn : 0 ≤ (1 - θp)⁻¹ * |h| * T.rowSumNorm * L := by
    have := T.rowSumNorm_nonneg; positivity
  have hdiff : T.mpDirkIncrement f hfPert hLp hθp hhp u -
      T.mpDirkIncrement f hfPert hLp hθp hhp v = ∑ i : Fin s, T.weights i •
        (f (T.mpDirkStages f hfPert hLp hθp hhp u i) -
          f (T.mpDirkStages f hfPert hLp hθp hhp v i)) := by
    rw [mpDirkIncrement_apply, mpDirkIncrement_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
  have hsum : ∑ i : Fin s, ‖T.weights i • (f (T.mpDirkStages f hfPert hLp hθp hhp u i) -
        f (T.mpDirkStages f hfPert hLp hθp hhp v i))‖ ≤
      ∑ i : Fin s, |T.weights i| * (L * ((1 - θp)⁻¹ *
        (1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
      (abs_nonneg _)
    exact (T.norm_mpDirkStages_sub_le f hfPert hLp hθp hhp hf hL u v i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt i.isLt)) h1θp) (norm_nonneg _))
  rw [hdiff]
  exact ((norm_sum_le _ _).trans hsum).trans_eq
    (by rw [← Finset.sum_mul, weightNorm_def]; ring)

/-- Step Lipschitz stability for `ButcherTableau.mpDirkStep`. -/
theorem norm_mpDirkStep_sub_le {L : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (u v : E) :
    ‖T.mpDirkStep f hfPert hLp hθp hhp u - T.mpDirkStep f hfPert hLp hθp hhp v‖ ≤
      (1 + |h| * (T.weightNorm * L * (1 - θp)⁻¹ *
        (1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L) ^ (s - 1))) * ‖u - v‖ := by
  have hsplit : T.mpDirkStep f hfPert hLp hθp hhp u - T.mpDirkStep f hfPert hLp hθp hhp v =
      (u - v) + h • (T.mpDirkIncrement f hfPert hLp hθp hhp u -
        T.mpDirkIncrement f hfPert hLp hθp hhp v) := by
    rw [mpDirkStep_eq_add_smul_mpDirkIncrement, mpDirkStep_eq_add_smul_mpDirkIncrement, smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le (u - v)
    (h • (T.mpDirkIncrement f hfPert hLp hθp hhp u - T.mpDirkIncrement f hfPert hLp hθp hhp v))
  rw [norm_smul, Real.norm_eq_abs] at hnorm
  linarith [mul_le_mul_of_nonneg_left
    (T.norm_mpDirkIncrement_sub_le f hfPert hLp hθp hhp hf hL u v) (abs_nonneg h)]

omit h hhp in
/-- Uniform Lipschitz increment regularity (`HasLipschitzIncrement`) on `(0, h₀]`. -/
theorem hasLipschitzIncrement_mpDirkStep {L h₀ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hh₀ : ∀ i : Fin s, h₀ * |T.matrix i i| * Lp ≤ θp) :
    HasLipschitzIncrement (fun h y₀ ↦ if hh : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp then
        T.mpDirkStep f hfPert hLp hθp hh y₀ else y₀) h₀
      (T.weightNorm * L * (1 - θp)⁻¹ * (1 + (1 - θp)⁻¹ * h₀ * T.rowSumNorm * L) ^ (s - 1)) := by
  intro h hh u v
  have hhp' : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp := fun i ↦ by
    rw [abs_mul, abs_of_pos hh.1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)) hLp).trans
      (hh₀ i)
  have hinc : ∀ w : E, oneStepIncrement (fun h y₀ ↦
      if hh : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp then
        T.mpDirkStep f hfPert hLp hθp hh y₀ else y₀) h w =
      T.mpDirkIncrement f hfPert hLp hθp hhp' w := fun w ↦ by
    rw [oneStepIncrement_of_ne_zero _ hh.1.ne']
    split_ifs
    rw [mpDirkStep_eq_add_smul_mpDirkIncrement, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hh.1.ne', one_smul]
  rw [hinc u, hinc v]
  refine (T.norm_mpDirkIncrement_sub_le f hfPert hLp hθp hhp' hf hL u v).trans ?_
  have h1θp : 0 ≤ (1 - θp)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθp.2).le
  have hbase_nn : 0 ≤ 1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L := by
    have := T.rowSumNorm_nonneg; positivity
  have hbase_le : 1 + (1 - θp)⁻¹ * |h| * T.rowSumNorm * L ≤
      1 + (1 - θp)⁻¹ * h₀ * T.rowSumNorm * L := by
    rw [abs_of_pos hh.1]; have := T.rowSumNorm_nonneg
    linarith [mul_le_mul_of_nonneg_right hh.2
      (show 0 ≤ (1 - θp)⁻¹ * T.rowSumNorm * L by positivity)]
  have hfront : 0 ≤ T.weightNorm * L * (1 - θp)⁻¹ := by have := T.weightNorm_nonneg; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hbase_nn hbase_le (s - 1)) hfront) (norm_nonneg _)

end MPDIRKIncrementAndStep

end MPDIRKBanach

section MPDIRKErrorBounds
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit) {f fPert : E → E}
  {L Lp θ θp ε h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
include hT hf hL hfPert hLp hpert hε hθ hh hθp hhp

/-- Stagewise $\mathcal{O}(\varepsilon |h|)$ perturbation bound for `mpDirkStages` against exact
Runge–Kutta `stages`, proved inductively on `i : Fin s`. -/
theorem norm_mpDirkStages_sub_stages_le (y₀ : E) (i : Fin s) :
    ‖T.mpDirkStages f hfPert hLp hθp hhp y₀ i - T.stages hf hL hθ hh y₀ i‖ ≤
      (1 - θ)⁻¹ * T.rowSumNorm * |h| * ε := by
  let Y := T.mpDirkStages f hfPert hLp hθp hhp y₀; let Z := T.stages hf hL hθ hh y₀
  let M : ℝ := (1 - θ)⁻¹ * T.rowSumNorm * |h| * ε
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hM : 0 ≤ M := by have := T.rowSumNorm_nonneg; positivity
  have hM_eq : (1 - θ) * M = T.rowSumNorm * |h| * ε := by dsimp only [M]; field_simp [h1θ.ne']
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → ‖Y m - Z m‖ ≤ M from hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    let a : ℝ := ∑ j : Fin s, if j.val < m.val then |T.matrix m j| else 0
    let d : ℝ := |T.matrix m m|
    have had : a + d ≤ T.rowSumNorm := sum_lt_add_diag_le_rowSumNorm T m
    have hd_le : d ≤ T.rowSumNorm := diag_abs_le_rowSumNorm T m
    have hρ_sum : |h| * (a + d) * L ≤ θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left had (abs_nonneg h)) hL).trans hh
    have hyExp := yExp_sub_norm_le T hL hf h y₀ Y Z m fun j hj ↦ ih j.val (hm ▸ hj) j rfl
    have hYm := T.mpDirkStages_apply f hfPert hLp hθp hhp y₀ m
    have hZm := isMPDIRKStageSolution_iff_split.mp
      ((T.isMPDIRKStageSolution_self_iff hT).mpr (T.isStageSolution_stages hf hL hθ hh y₀)) m
    have hsplit : Y m - Z m =
        ((y₀ + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Y j) else 0) -
          (y₀ + h • ∑ j : Fin s, if j.val < m.val then T.matrix m j • f (Z j) else 0)) +
          (T.matrix m m * h) • ((fPert (Y m) - f (Y m)) + (f (Y m) - f (Z m))) := by
      dsimp only [Y, Z]; nth_rw 1 [hYm, hZm]; module
    have hnorm : ‖Y m - Z m‖ ≤ |h| * a * L * M + |h| * d * ε + (|h| * d * L) * ‖Y m - Z m‖ := by
      have htri : ‖Y m - Z m‖ ≤ |h| * a * L * M + |T.matrix m m * h| * (ε + L * ‖Y m - Z m‖) := by
        refine (hsplit ▸ norm_add_le _ _).trans (add_le_add hyExp ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (hpert (Y m)) (hf (Y m) (Z m)))) (abs_nonneg _)
      have habs : |T.matrix m m * h| = |h| * d := by dsimp only [d]; rw [abs_mul, mul_comm]
      linarith [show |T.matrix m m * h| * (ε + L * ‖Y m - Z m‖) =
        |h| * d * ε + (|h| * d * L) * ‖Y m - Z m‖ by rw [habs]; ring]
    have hd_eps : |h| * d * ε ≤ T.rowSumNorm * |h| * ε := by
      rw [show |h| * d * ε = d * |h| * ε by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le (abs_nonneg h)) hε
    have hθM : (1 - θ) * M ≤ (1 - |h| * (a + d) * L) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    have h_step : (1 - |h| * d * L) * ‖Y m - Z m‖ ≤ (1 - |h| * d * L) * M := by
      linarith [show (1 - |h| * (a + d) * L) * M + |h| * a * L * M = (1 - |h| * d * L) * M by
        ring]
    have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    exact le_of_mul_le_mul_left h_step (by linarith [show 0 ≤ |h| * a * L by positivity, hθ.2])
/-- One-step $\mathcal{O}(\varepsilon h^2)$ perturbation bound for `mpDirkStep` vs `rkStep`. -/
theorem norm_mpDirkStep_sub_rkStep_le (y₀ : E) :
    ‖T.mpDirkStep f hfPert hLp hθp hhp y₀ - T.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * h ^ 2 := by
  refine (norm_stageOut_sub_rkStep_le T hL hθ hh hf y₀ _
    (norm_mpDirkStages_sub_stages_le hT hf hL hfPert hLp hpert hε hθ hh hθp hhp y₀)).trans_eq ?_
  rw [show |h| * T.weightNorm * L * ((1 - θ)⁻¹ * T.rowSumNorm * |h| * ε) =
    (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * (|h| * |h|) by ring, ← sq, sq_abs]
/-- Global $\mathcal{O}(\varepsilon h)$ perturbation error theorem over `n` steps (`0 < h`,
`n * h ≤ T_end`). -/
theorem norm_mpDirkStep_iterate_sub_rkStep_iterate_le {T_end : ℝ} {n : ℕ}
    (hh_pos : 0 < h) (hnT : (n : ℝ) * h ≤ T_end) (y₀ : E) :
    ‖(T.mpDirkStep f hfPert hLp hθp hhp)^[n] y₀ - (T.rkStep hf hL hθ hh)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * h := by
  let C_step : ℝ := (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hC : 0 ≤ C_step * ε := by
    have := T.weightNorm_nonneg; have := T.rowSumNorm_nonneg; dsimp only [C_step]; positivity
  exact (norm_iterate_sub_rkStep_iterate_le (p := 1) T hL hθ hh hf hh_pos hC hnT
    (fun w ↦ (norm_mpDirkStep_sub_rkStep_le hT hf hL hfPert hLp hpert hε hθ hh hθp hhp w).trans_eq
      (by dsimp only [C_step])) y₀).trans_eq (by dsimp only [C_step]; ring)
end MPDIRKErrorBounds

/-! ### Part 3: Stabilized Corrections and Hilbert-Space EIN Resolvent -/

section StabCorrNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (h α : ℝ) (yExp : E)

/-- Linearly implicit stabilized correction relation:
`yNext = yExp + (α * h) • f yPrev + (α * h) • J (yNext - yPrev)`. -/
def IsStabCorrStep (J : E →L[ℝ] E) (yPrev yNext : E) : Prop :=
  yNext = yExp + (α * h) • f yPrev + (α * h) • J (yNext - yPrev)
lemma isStabCorrStep_def (J : E →L[ℝ] E) (yPrev yNext : E) :
    IsStabCorrStep f h α yExp J yPrev yNext =
      (yNext = yExp + (α * h) • f yPrev + (α * h) • J (yNext - yPrev)) := rfl
@[simp, grind =] lemma isStabCorrStep_iff {f : E → E} {h α : ℝ} {yExp : E} {J : E →L[ℝ] E}
    {yPrev yNext : E} : IsStabCorrStep f h α yExp J yPrev yNext ↔
      yNext = yExp + (α * h) • f yPrev + (α * h) • J (yNext - yPrev) := Iff.rfl
/-- At `J = 0`, `IsStabCorrStep` reduces to `yNext = explicitCorrStep f h α yExp yPrev`. -/
theorem isStabCorrStep_zero_iff (yPrev yNext : E) :
    IsStabCorrStep f h α yExp 0 yPrev yNext ↔ yNext = explicitCorrStep f h α yExp yPrev := by
  simp [isStabCorrStep_iff, explicitCorrStep_apply]
/-- Implicit stage residual `r(y) = yExp + (α * h) • f y - y`. -/
def stabResidual (y : E) : E := yExp + (α * h) • f y - y
lemma stabResidual_def : stabResidual f h α yExp = fun y ↦ yExp + (α * h) • f y - y := rfl
@[simp, grind =] lemma stabResidual_apply (y : E) :
    stabResidual f h α yExp y = yExp + (α * h) • f y - y := rfl
/-- Preconditioned stabilized correction update `y + Φ (stabResidual f h α yExp y)`. -/
def stabCorrUpdate (Φ : E →L[ℝ] E) (y : E) : E := y + Φ (stabResidual f h α yExp y)
lemma stabCorrUpdate_def (Φ : E →L[ℝ] E) :
    stabCorrUpdate f h α yExp Φ = fun y ↦ y + Φ (stabResidual f h α yExp y) := rfl
@[simp, grind =] lemma stabCorrUpdate_apply (Φ : E →L[ℝ] E) (y : E) :
    stabCorrUpdate f h α yExp Φ y = y + Φ (stabResidual f h α yExp y) := rfl
@[grind =] lemma stabCorrUpdate_one (y : E) :
    stabCorrUpdate f h α yExp 1 y = explicitCorrStep f h α yExp y := by
  simp [stabCorrUpdate_apply, stabResidual_apply, explicitCorrStep_apply]
/-- Iterated stabilized correction sequence `(stabCorrUpdate f h α yExp Φ)^[k] y₀`. -/
def stabCorrIter (Φ : E →L[ℝ] E) (y₀ : E) (k : ℕ) : E := (stabCorrUpdate f h α yExp Φ)^[k] y₀
lemma stabCorrIter_def (Φ : E →L[ℝ] E) (y₀ : E) (k : ℕ) :
    stabCorrIter f h α yExp Φ y₀ k = (stabCorrUpdate f h α yExp Φ)^[k] y₀ := rfl
@[simp, grind =] lemma stabCorrIter_zero (Φ : E →L[ℝ] E) (y₀ : E) :
    stabCorrIter f h α yExp Φ y₀ 0 = y₀ := rfl
@[simp, grind =] lemma stabCorrIter_succ (Φ : E →L[ℝ] E) (y₀ : E) (k : ℕ) :
    stabCorrIter f h α yExp Φ y₀ (k + 1) =
      stabCorrUpdate f h α yExp Φ (stabCorrIter f h α yExp Φ y₀ k) :=
  Function.iterate_succ_apply' _ _ _
@[simp, grind =] lemma stabCorrIter_one (y₀ : E) (k : ℕ) :
    stabCorrIter f h α yExp 1 y₀ k = explicitCorrIter f h α yExp y₀ k := by
  induction k with | zero => rfl | succ m ih => simp [ih]

/-- Equivalence between `IsStabCorrStep` and `yNext = stabCorrUpdate f h α yExp Φ yPrev` whenever
`Φ` is a two-sided inverse of `I - (α * h) • J`. -/
theorem isStabCorrStep_iff_eq_stabCorrUpdate (J Φ : E →L[ℝ] E)
    (hR : (ContinuousLinearMap.id ℝ E - (α * h) • J) * Φ = 1)
    (hL : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1) (yPrev yNext : E) :
    IsStabCorrStep f h α yExp J yPrev yNext ↔
      yNext = stabCorrUpdate f h α yExp Φ yPrev := by
  let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (α * h) • J
  have hsub_iff : IsStabCorrStep f h α yExp J yPrev yNext ↔
      M (yNext - yPrev) = stabResidual f h α yExp yPrev := by
    rw [isStabCorrStep_iff, stabResidual_apply]
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    constructor
    · intro hEq; nth_rw 1 [hEq]; abel
    · intro hEq
      calc yNext = (yNext - yPrev - (α * h) • J (yNext - yPrev)) +
            (α * h) • J (yNext - yPrev) + yPrev := by abel
        _ = (yExp + (α * h) • f yPrev - yPrev) + (α * h) • J (yNext - yPrev) + yPrev := by rw [hEq]
        _ = yExp + (α * h) • f yPrev + (α * h) • J (yNext - yPrev) := by abel
  rw [hsub_iff, stabCorrUpdate_apply]
  constructor
  · intro hM_eq
    have hL' : Φ (M (yNext - yPrev)) = yNext - yPrev := by
      simpa [M] using DFunLike.congr_fun hL (yNext - yPrev)
    exact eq_add_of_sub_eq' (hL' ▸ congrArg Φ hM_eq)
  · intro hy_eq
    have hR' : M (Φ (stabResidual f h α yExp yPrev)) = stabResidual f h α yExp yPrev := by
      simpa [M] using DFunLike.congr_fun hR (stabResidual f h α yExp yPrev)
    rw [show yNext - yPrev = Φ (stabResidual f h α yExp yPrev) by rw [hy_eq]; abel, hR']

omit f h α yExp in
/-- Fixed-point consistency: when `Φ` is injective, `y*` is a fixed point of `stabCorrUpdate` iff
`y* = yExp + (α * h) • f y*`. -/
theorem stabCorrUpdate_eq_self_iff {f : E → E} {h α : ℝ} {yExp : E} {Φ : E →L[ℝ] E}
    (hΦ : Function.Injective Φ) (yStar : E) :
    stabCorrUpdate f h α yExp Φ yStar = yStar ↔ yStar = yExp + (α * h) • f yStar := by
  rw [stabCorrUpdate_apply, add_eq_left, ← Φ.map_zero, hΦ.eq_iff, stabResidual_apply, sub_eq_zero,
    eq_comm]

omit f h α yExp in
/-- Generalized exact error-propagation identity allowing perturbed explicit part `yExp`. -/
theorem stabCorrUpdate_sub_eq {f : E → E} {h α : ℝ} {yExp yExpExact yStar : E} {J Φ : E →L[ℝ] E}
    (hL : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1)
    (hyStar : yStar = yExpExact + (α * h) • f yStar) (y : E) :
    stabCorrUpdate f h α yExp Φ y - yStar =
      Φ (yExp - yExpExact) + (α * h) • Φ ((f y - f yStar) - J (y - yStar)) := by
  have hPhi_id : Φ (y - yStar) = (y - yStar) + (α * h) • Φ (J (y - yStar)) := by
    have h1 : Φ (y - yStar - (α * h) • J (y - yStar)) = y - yStar := by
      simpa [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        one_apply_eq_self] using DFunLike.congr_fun hL (y - yStar)
    rw [map_sub, map_smul] at h1; exact eq_add_of_sub_eq h1
  have hres : stabResidual f h α yExp y =
      (yExp - yExpExact) + (α * h) • (f y - f yStar) - (y - yStar) := by
    rw [stabResidual_apply]; conv_rhs => rhs; rhs; rw [hyStar]
    module
  rw [stabCorrUpdate_apply, hres, map_sub, map_add, map_smul, hPhi_id,
    map_sub (f := Φ) (f y - f yStar)]
  module

omit f h α yExp in
/-- Exact error-propagation identity: when `Φ * (I - (α * h) • J) = 1` and
`y* = yExp + (α * h) • f y*`,
`stabCorrUpdate f h α yExp Φ y - y* = (α * h) • Φ ((f y - f y*) - J (y - y*))`. -/
theorem stabCorrUpdate_sub_eq_of_isFixedPt {f : E → E} {h α : ℝ} {yExp yStar : E}
    {J Φ : E →L[ℝ] E} (hL : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1)
    (hyStar : yStar = yExp + (α * h) • f yStar) (y : E) :
    stabCorrUpdate f h α yExp Φ y - yStar = (α * h) • Φ ((f y - f yStar) - J (y - yStar)) := by
  rw [stabCorrUpdate_sub_eq hL hyStar y, sub_self, map_zero, zero_add]

omit f h α yExp in
/-- One-step exact convergence on affine maps `y ↦ J y + c`. -/
theorem stabCorrUpdate_affine_eq {h α : ℝ} {yExp c yStar : E} {J Φ : E →L[ℝ] E}
    (hL : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1)
    (hyStar : yStar = yExp + (α * h) • (J yStar + c)) (y : E) :
    stabCorrUpdate (fun z ↦ J z + c) h α yExp Φ y = yStar := by
  have hsub := stabCorrUpdate_sub_eq_of_isFixedPt (f := fun z ↦ J z + c) hL hyStar y
  rw [show (J y + c - (J yStar + c)) - J (y - yStar) = 0 by rw [map_sub]; abel,
    map_zero, smul_zero, sub_eq_zero] at hsub
  exact hsub

omit f h α yExp in
/-- Multi-step affine exactness: `stabCorrIter` equals `y*` for every `k + 1 ≥ 1`. -/
theorem stabCorrIter_affine_eq {h α : ℝ} {yExp c yStar : E} {J Φ : E →L[ℝ] E}
    (hL : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1)
    (hyStar : yStar = yExp + (α * h) • (J yStar + c)) (y₀ : E) (k : ℕ) :
    stabCorrIter (fun z ↦ J z + c) h α yExp Φ y₀ (k + 1) = yStar := by
  rw [stabCorrIter_succ]; exact stabCorrUpdate_affine_eq hL hyStar _

end StabCorrNormed

section HilbertEINResolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) {c : ℝ} (hc : 0 ≤ c)

/-- **Hilbert-space dissipative resolvent equivalence (Lax–Milgram)**: if `L₀ : H →L[ℝ] H` is
dissipative (`∀ u, ⟪L₀ u, u⟫ ≤ 0`) and `0 ≤ c`, then `I - c • L₀` is a `H ≃L[ℝ] H`. -/
noncomputable def dissipativeResolventEquiv : H ≃L[ℝ] H :=
  have hcoerc : IsCoercive ((innerSL ℝ (E := H)).comp (ContinuousLinearMap.id ℝ H - c • L₀)) := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply, coe_innerSL_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul, ← sq]
    linarith [mul_nonneg hc (neg_nonneg.mpr (hL₀ u))]
  let e : H ≃L[ℝ] H := hcoerc.continuousLinearEquivOfBilin
  have he : ∀ v : H, e v = (ContinuousLinearMap.id ℝ H - c • L₀) v := fun v ↦
    ext_inner_right ℝ fun w ↦ by
      have h1 := hcoerc.continuousLinearEquivOfBilin_apply v w
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, coe_innerSL_apply] at h1
      exact h1
  { toLinearMap := (ContinuousLinearMap.id ℝ H - c • L₀).toLinearMap
    invFun := e.symm
    left_inv := fun v ↦ by
      change e.symm ((ContinuousLinearMap.id ℝ H - c • L₀) v) = v
      rw [← he v, e.symm_apply_apply]
    right_inv := fun w ↦ by
      change (ContinuousLinearMap.id ℝ H - c • L₀) (e.symm w) = w
      rw [← he (e.symm w), e.apply_symm_apply]
    continuous_toFun := (ContinuousLinearMap.id ℝ H - c • L₀).continuous
    continuous_invFun := e.symm.continuous }

@[simp, grind =] lemma dissipativeResolventEquiv_apply (u : H) :
    dissipativeResolventEquiv L₀ hL₀ hc u = u - c • L₀ u := rfl
lemma dissipativeResolventEquiv_toContinuousLinearMap :
    (dissipativeResolventEquiv L₀ hL₀ hc : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H - c • L₀ :=
  rfl
/-- Right-inverse identity `(I - c • L₀) * Φ = 1`. -/
theorem dissipativeResolventEquiv_mul_symm : (ContinuousLinearMap.id ℝ H - c • L₀) *
    (dissipativeResolventEquiv L₀ hL₀ hc).symm.toContinuousLinearMap = 1 :=
  ContinuousLinearMap.ext fun w ↦ (dissipativeResolventEquiv L₀ hL₀ hc).apply_symm_apply w
/-- Left-inverse identity `Φ * (I - c • L₀) = 1`. -/
theorem dissipativeResolventEquiv_symm_mul :
    (dissipativeResolventEquiv L₀ hL₀ hc).symm.toContinuousLinearMap *
      (ContinuousLinearMap.id ℝ H - c • L₀) = 1 :=
  ContinuousLinearMap.ext fun v ↦ (dissipativeResolventEquiv L₀ hL₀ hc).symm_apply_apply v
/-- Pointwise resolvent contraction `‖(I - c • L₀)⁻¹ w‖ ≤ ‖w‖`, independent of `‖L₀‖`. -/
theorem norm_dissipativeResolventEquiv_symm_apply_le (w : H) :
    ‖(dissipativeResolventEquiv L₀ hL₀ hc).symm w‖ ≤ ‖w‖ := by
  let u : H := (dissipativeResolventEquiv L₀ hL₀ hc).symm w
  have hu : u - c • L₀ u = w := (dissipativeResolventEquiv L₀ hL₀ hc).apply_symm_apply w
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · simp [u, hu0]
  · have hsq : ‖u‖ * ‖u‖ ≤ ‖w‖ * ‖u‖ := calc
      ‖u‖ * ‖u‖ = inner ℝ u u := (real_inner_self_eq_norm_mul_norm u).symm
      _ ≤ inner ℝ u u - c * inner ℝ (L₀ u) u := by linarith [mul_nonneg hc (neg_nonneg.mpr (hL₀ u))]
      _ = inner ℝ w u := by rw [← hu, inner_sub_left, real_inner_smul_left]
      _ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu_ne)).mp (by simpa [mul_comm] using hsq)
/-- Operator-norm resolvent contraction `‖(I - c • L₀)⁻¹‖ ≤ 1` for dissipative `L₀ : H →L[ℝ] H`. -/
theorem norm_dissipativeResolventEquiv_le_one :
    ‖(dissipativeResolventEquiv L₀ hL₀ hc).symm.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa using norm_dissipativeResolventEquiv_symm_apply_le L₀ hL₀ hc w
omit hc in
/-- **EIN stabilized correction contraction theorem**: for `f y = L₀ y + g y` with dissipative
`L₀` and `Lg`-Lipschitz `g`, `stabCorrIter` with `Φ = (I - (α * h) • L₀)⁻¹` (`0 ≤ α * h`)
contracts at rate `(α * h * Lg)^k`, independently of `‖L₀‖`. -/
theorem norm_stabCorrIter_ein_sub_le {g : H → H} {Lg h α : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg) (hαh : 0 ≤ α * h)
    {yExp y₀ yStar : H} (hyStar : yStar = yExp + (α * h) • (L₀ yStar + g yStar)) (k : ℕ) :
    ‖stabCorrIter (fun y ↦ L₀ y + g y) h α yExp
          (dissipativeResolventEquiv L₀ hL₀ hαh).symm.toContinuousLinearMap y₀ k - yStar‖ ≤
      (α * h * Lg) ^ k * ‖y₀ - yStar‖ := by
  let Φ : H →L[ℝ] H := (dissipativeResolventEquiv L₀ hL₀ hαh).symm.toContinuousLinearMap
  have hinv := dissipativeResolventEquiv_symm_mul L₀ hL₀ hαh
  have hΦ : ‖Φ‖ ≤ 1 := norm_dissipativeResolventEquiv_le_one L₀ hL₀ hαh
  let d : ℕ → ℝ := fun m ↦ ‖stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m - yStar‖
  have hstep : ∀ m : ℕ, d (m + 1) ≤ 0 + (α * h * Lg) * d m := fun m ↦ by
    dsimp only [d]; rw [zero_add, stabCorrIter_succ]
    have hid := stabCorrUpdate_sub_eq_of_isFixedPt (f := fun y ↦ L₀ y + g y) hinv hyStar
      (stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m)
    have hrem : (L₀ (stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m) +
          g (stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m) - (L₀ yStar + g yStar)) -
        L₀ (stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m - yStar) =
        g (stabCorrIter (fun y ↦ L₀ y + g y) h α yExp Φ y₀ m) - g yStar := by rw [map_sub]; abel
    rw [hid, hrem, norm_smul, Real.norm_eq_abs, abs_of_nonneg hαh]
    exact (mul_le_mul_of_nonneg_left ((Φ.le_opNorm _).trans
      (mul_le_mul hΦ (hg _ _) (norm_nonneg _) zero_le_one)) hαh).trans_eq (by ring)
  simpa [d] using affine_recurrence_le (mul_nonneg hαh hLg) hstep k

end HilbertEINResolvent

/-! ### Multi-Stage Explicit- and Stabilized-Corrected Mixed-Precision DIRK -/

section MPDIRKMultiStageCorr
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Multi-stage stabilized mixed-precision DIRK stages. -/
noncomputable def mpDirkStabCorrStages (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) : Fin s → E
  | i =>
    let yExp : E := y₀ + h • ∑ j : Fin s,
      if _ : j.val < i.val then
        T.matrix i j • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ j) else 0
    let yInit : E := (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
      (explicitCorrStep fPert h (T.matrix i i) yExp)
    stabCorrIter f h (T.matrix i i) yExp (Φ i) yInit k
termination_by i => i.val

lemma mpDirkStabCorrStages_def (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ = fun i ↦
      let yExp : E := y₀ + h • ∑ j : Fin s, if j.val < i.val then
        T.matrix i j • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ j) else 0
      let yInit : E := (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
        (explicitCorrStep fPert h (T.matrix i i) yExp)
      stabCorrIter f h (T.matrix i i) yExp (Φ i) yInit k := by
  ext i; conv_lhs => rw [mpDirkStabCorrStages]
  rfl
/-- Evaluation formula for `ButcherTableau.mpDirkStabCorrStages` at stage `i`. -/
theorem mpDirkStabCorrStages_apply (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
    (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) (i : Fin s) :
    T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ i =
      let yExp : E := y₀ + h • ∑ j : Fin s, if j.val < i.val then
        T.matrix i j • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ j) else 0
      let yInit : E := (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
        (explicitCorrStep fPert h (T.matrix i i) yExp)
      stabCorrIter f h (T.matrix i i) yExp (Φ i) yInit k :=
  congrFun (T.mpDirkStabCorrStages_def f hfPert hLp hθp hhp Φ k y₀) i
@[simp, grind =] lemma mpDirkStabCorrStages_zero (T : ButcherTableau s) (f : E → E)
    {fPert : E → E} {Lp θp h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hLp : 0 ≤ Lp) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp) (Φ : Fin s → (E →L[ℝ] E)) (y₀ : E) :
    T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ 0 y₀ =
      T.mpDirkStages f hfPert hLp hθp hhp y₀ := by
  refine fin_fun_ext_lt fun m hm ↦ ?_
  rw [T.mpDirkStabCorrStages_apply, stabCorrIter_zero]
  have hsum : (∑ r : Fin s, if r.val < m.val then
        T.matrix m r • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ 0 y₀ r) else 0) =
      ∑ r : Fin s, if r.val < m.val then
        T.matrix m r • f (T.mpDirkStages f hfPert hLp hθp hhp y₀ r) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r.val < m.val <;> [simp [hr, hm r hr]; simp [hr]]
  simp_rw [hsum]; exact (congrFun (T.mpDirkStages_def f hfPert hLp hθp hhp y₀) m).symm
@[simp, grind =] lemma mpDirkStabCorrStages_zero_step (T : ButcherTableau s) (f : E → E)
    {fPert : E → E} {Lp θp : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hLp : 0 ≤ Lp) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hhp : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp)
    (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) (i : Fin s) :
    T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ i = y₀ := by
  rw [T.mpDirkStabCorrStages_apply]
  have hyInit : (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) y₀).fixedPoint
      (explicitCorrStep fPert 0 (T.matrix i i) y₀) = y₀ :=
    ((contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) y₀).fixedPoint_unique
      (by simp [Function.IsFixedPt, explicitCorrStep_apply])).symm
  simp only [zero_smul, add_zero]; rw [hyInit]
  induction k with
  | zero => rfl
  | succ m ih => rw [stabCorrIter_succ, ih, stabCorrUpdate_apply, stabResidual_apply]; simp

section MPDIRKStepAPIs
variable (T : ButcherTableau s) (f : E → E) {fPert : E → E} {Lp θp h : ℝ}
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)

/-- One-step map for the `k`-times stabilized-corrected mixed-precision DIRK scheme. -/
noncomputable def mpDirkStabCorrStep (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) : E :=
  T.stageOut f h y₀ (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀)
lemma mpDirkStabCorrStep_def (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) :
    T.mpDirkStabCorrStep f hfPert hLp hθp hhp Φ k =
      fun y₀ ↦ T.stageOut f h y₀ (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀) := rfl
@[simp, grind =] lemma mpDirkStabCorrStep_apply (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStep f hfPert hLp hθp hhp Φ k y₀ =
      y₀ + h • ∑ i : Fin s,
        T.weights i • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ i) := rfl
@[grind =] lemma mpDirkStabCorrStep_zero (Φ : Fin s → (E →L[ℝ] E)) (y₀ : E) :
    T.mpDirkStabCorrStep f hfPert hLp hθp hhp Φ 0 y₀ = T.mpDirkStep f hfPert hLp hθp hhp y₀ := by
  simp only [mpDirkStabCorrStep_def, mpDirkStabCorrStages_zero, mpDirkStep_def]
omit h hhp in
@[grind =] lemma mpDirkStabCorrStep_zero_step
    (hhp0 : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp)
    (Φ : Fin s → (E →L[ℝ] E)) (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStep f hfPert hLp hθp hhp0 Φ k y₀ = y₀ := by simp [mpDirkStabCorrStep_apply]
/-- Multi-stage explicit-corrected mixed-precision DIRK stages (specializing `Φ = 1`). -/
noncomputable def mpDirkExplicitCorrStages (k : ℕ) (y₀ : E) : Fin s → E :=
  T.mpDirkStabCorrStages f hfPert hLp hθp hhp (fun _ ↦ 1) k y₀
lemma mpDirkExplicitCorrStages_def (k : ℕ) (y₀ : E) :
    T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ =
      T.mpDirkStabCorrStages f hfPert hLp hθp hhp (fun _ ↦ 1) k y₀ := rfl
/-- Evaluation formula for `ButcherTableau.mpDirkExplicitCorrStages` at stage `i`. -/
theorem mpDirkExplicitCorrStages_apply (k : ℕ) (y₀ : E) (i : Fin s) :
    T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ i =
      let yExp : E := y₀ + h • ∑ j : Fin s, if j.val < i.val then
        T.matrix i j • f (T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ j) else 0
      let yInit : E := (contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp i) yExp).fixedPoint
        (explicitCorrStep fPert h (T.matrix i i) yExp)
      explicitCorrIter f h (T.matrix i i) yExp yInit k := by
  rw [mpDirkExplicitCorrStages_def, T.mpDirkStabCorrStages_apply, stabCorrIter_one]
@[simp, grind =] lemma mpDirkExplicitCorrStages_zero (y₀ : E) :
    T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp 0 y₀ =
      T.mpDirkStages f hfPert hLp hθp hhp y₀ := by
  rw [mpDirkExplicitCorrStages_def, mpDirkStabCorrStages_zero]
omit h hhp in
@[simp, grind =] lemma mpDirkExplicitCorrStages_zero_step
    (hhp0 : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp) (k : ℕ) (y₀ : E) (i : Fin s) :
    T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp0 k y₀ i = y₀ := by
  rw [mpDirkExplicitCorrStages_def, mpDirkStabCorrStages_zero_step]
@[simp, grind =] lemma mpDirkStabCorrStages_one (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStages f hfPert hLp hθp hhp (fun _ ↦ 1) k y₀ =
      T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ := rfl
/-- One-step map for the `k`-times explicit-corrected mixed-precision DIRK scheme. -/
noncomputable def mpDirkExplicitCorrStep (k : ℕ) (y₀ : E) : E :=
  T.stageOut f h y₀ (T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀)
lemma mpDirkExplicitCorrStep_def (k : ℕ) :
    T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp k =
      fun y₀ ↦ T.stageOut f h y₀ (T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀) := rfl
@[simp, grind =] lemma mpDirkExplicitCorrStep_apply (k : ℕ) (y₀ : E) :
    T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp k y₀ =
      y₀ + h • ∑ i : Fin s,
        T.weights i • f (T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ i) := rfl
@[grind =] lemma mpDirkExplicitCorrStep_zero (y₀ : E) :
    T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp 0 y₀ = T.mpDirkStep f hfPert hLp hθp hhp y₀ := by
  simp only [mpDirkExplicitCorrStep_def, mpDirkExplicitCorrStages_zero, mpDirkStep_def]
omit h hhp in
@[grind =] lemma mpDirkExplicitCorrStep_zero_step
    (hhp0 : ∀ i : Fin s, |(0 : ℝ) * T.matrix i i| * Lp ≤ θp) (k : ℕ) (y₀ : E) :
    T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp0 k y₀ = y₀ := by
  simp [mpDirkExplicitCorrStep_apply]
@[simp, grind =] lemma mpDirkStabCorrStep_one (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStep f hfPert hLp hθp hhp (fun _ ↦ 1) k y₀ =
      T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp k y₀ := rfl

end MPDIRKStepAPIs

end MPDIRKMultiStageCorr

section SingleStageMitigationHelper

private lemma norm_stabSingleStage_sub_exact_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} {f fPert : E → E}
    {L ε θ h α L_rem MΦ C_exp : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    {J Φ : E →L[ℝ] E} (hinv : Φ * (ContinuousLinearMap.id ℝ E - (α * h) • J) = 1)
    (hLrem : 0 ≤ L_rem) (hrem : ∀ u v : E, ‖(f u - f v) - J (u - v)‖ ≤ L_rem * ‖u - v‖)
    (hMΦ : 0 ≤ MΦ) (hΦ_le : ‖Φ‖ ≤ MΦ) (hα_le : |α| ≤ T.rowSumNorm)
    (hρ_diag : |α * h| * L ≤ θ) {yExp₁ yExp₂ yInit yExact : E}
    (hInit : yInit = yExp₁ + (α * h) • fPert yInit)
    (hExact : yExact = yExp₂ + (α * h) • f yExact) (k : ℕ)
    (hC_exp : (∑ j ∈ Finset.range k, (‖Φ‖ * |α * h| * L_rem) ^ j) * ‖Φ‖ +
      (‖Φ‖ * |α * h| * L_rem) ^ k * (1 - θ)⁻¹ ≤ C_exp) :
    ‖stabCorrIter f h α yExp₁ Φ yInit k - yExact‖ ≤
      C_exp * ‖yExp₁ - yExp₂‖ +
        (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k * ε * |h| ^ (k + 1) := by
  let ρ : ℝ := ‖Φ‖ * |α * h| * L_rem; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  let d : ℕ → ℝ := fun q ↦ ‖stabCorrIter f h α yExp₁ Φ yInit q - yExact‖
  have hiter : d k ≤ (∑ j ∈ Finset.range k, ρ ^ j) * (‖Φ‖ * ‖yExp₁ - yExp₂‖) + ρ ^ k * d 0 :=
    affine_recurrence_le hρ0 (fun q ↦ by
      dsimp only [d]; rw [stabCorrIter_succ]
      have hid := stabCorrUpdate_sub_eq (yExp := yExp₁) hinv hExact
        (stabCorrIter f h α yExp₁ Φ yInit q)
      refine (hid ▸ norm_add_le _ _).trans (add_le_add (Φ.le_opNorm _) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hrem _ _) (norm_nonneg _))) (abs_nonneg _)).trans_eq (by dsimp only [ρ]; ring)) k
  have hinit_bd := norm_stageInit_sub_exact_le hθ hρ_diag hf hpert hInit hExact
  have hdiag_bd : ρ ^ k * (1 - θ)⁻¹ * (|α * h| * ε) ≤
      (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k * ε * |h| ^ (k + 1) := by
    have hρ_row : ρ ≤ (MΦ * T.rowSumNorm * L_rem) * |h| := by
      dsimp only [ρ]; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hΦ_le
        (mul_le_mul_of_nonneg_right hα_le (abs_nonneg h)) (by positivity) hMΦ) hLrem).trans_eq
        (by ring)
    have hpow_bd : ρ ^ k ≤ (MΦ * T.rowSumNorm * L_rem) ^ k * |h| ^ k :=
      (pow_le_pow_left₀ hρ0 hρ_row k).trans_eq (mul_pow _ _ k)
    have hdiag_abs : |α * h| ≤ T.rowSumNorm * |h| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg h)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow_bd (inv_nonneg.mpr h1θ.le))
      (mul_le_mul_of_nonneg_right hdiag_abs hε) (mul_nonneg (abs_nonneg _) hε)
      (by have := T.rowSumNorm_nonneg; positivity)).trans_eq (by rw [pow_succ]; ring)
  calc d k ≤ (∑ j ∈ Finset.range k, ρ ^ j) * (‖Φ‖ * ‖yExp₁ - yExp₂‖) +
            ρ ^ k * ((1 - θ)⁻¹ * (‖yExp₁ - yExp₂‖ + |α * h| * ε)) :=
          hiter.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinit_bd (pow_nonneg hρ0 k)))
    _ = ((∑ j ∈ Finset.range k, ρ ^ j) * ‖Φ‖ + ρ ^ k * (1 - θ)⁻¹) * ‖yExp₁ - yExp₂‖ +
          ρ ^ k * (1 - θ)⁻¹ * (|α * h| * ε) := by ring
    _ ≤ C_exp * ‖yExp₁ - yExp₂‖ +
          (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k * ε * |h| ^ (k + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hC_exp (norm_nonneg _)) hdiag_bd

end SingleStageMitigationHelper

section MultiStageMitigation
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit) {f fPert : E → E}
  {L Lp θ θp ε h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hhp : ∀ i : Fin s, |h * T.matrix i i| * Lp ≤ θp)
include hT hf hL hfPert hLp hpert hε hθ hh hθp hhp

/-- Stagewise $\mathcal{O}(\varepsilon |h|^{k+1})$ error mitigation for explicit-corrected
mixed-precision DIRK. -/
theorem norm_mpDirkExplicitCorrStages_sub_stages_le (k : ℕ) (y₀ : E) (i : Fin s) :
    ‖T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ i - T.stages hf hL hθ hh y₀ i‖ ≤
      (1 - θ)⁻¹ * T.rowSumNorm * (T.rowSumNorm * L) ^ k *
        (1 + (1 - θ)⁻¹ * θ) ^ i.val * ε * |h| ^ (k + 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hA_k : 0 ≤ (1 - θ)⁻¹ * T.rowSumNorm * (1 * T.rowSumNorm * L) ^ k * ε * |h| ^ (k + 1) := by
    have := T.rowSumNorm_nonneg; positivity
  refine (norm_corrStages_rec_le T hL (inv_nonneg.mpr h1θ.le) hA_k hθ.1 hh hf y₀ _ _ (fun m ↦ ?_)
    i).trans_eq (by ring)
  let yExpY : E := y₀ + h • ∑ j : Fin s, if j.val < m.val then
    T.matrix m j • f (T.mpDirkExplicitCorrStages f hfPert hLp hθp hhp k y₀ j) else 0
  have hρ_diag : |T.matrix m m * h| * L ≤ θ := by
    rw [abs_mul, mul_comm |T.matrix m m| |h|]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (diag_abs_le_rowSumNorm T m) (abs_nonneg h)) hL).trans hh
  have hPhi1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  let ρ : ℝ := ‖(1 : E →L[ℝ] E)‖ * |T.matrix m m * h| * L
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρθ : ρ ≤ θ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPhi1
    (abs_nonneg _)) hL).trans (by simpa using hρ_diag)
  have hC_exp : (∑ j ∈ Finset.range k, ρ ^ j) * ‖(1 : E →L[ℝ] E)‖ + ρ ^ k * (1 - θ)⁻¹ ≤
      (1 - θ)⁻¹ :=
    (add_le_add (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)
      hPhi1) le_rfl).trans (sum_geom_add_pow_mul_inv_le hρ0 hρθ hθ.2 k)
  rw [T.mpDirkExplicitCorrStages_apply f hfPert hLp hθp hhp k y₀ m, ← stabCorrIter_one]
  exact norm_stabSingleStage_sub_exact_le hf hpert hε hθ
    (by ext; simp : (1 : E →L[ℝ] E) * (ContinuousLinearMap.id ℝ E - (T.matrix m m * h) • 0) = 1)
    hL (fun u v ↦ by simpa using hf u v) zero_le_one hPhi1 (diag_abs_le_rowSumNorm T m) hρ_diag
    ((contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp m) yExpY).fixedPoint_isFixedPt).symm
    (isMPDIRKStageSolution_iff_split.mp ((T.isMPDIRKStageSolution_self_iff hT).mpr
      (T.isStageSolution_stages hf hL hθ hh y₀)) m) k hC_exp

/-- One-step $\mathcal{O}(\varepsilon |h|^{k+2})$ error bound for explicit-corrected mixed-precision
DIRK against exact `rkStep`. -/
theorem norm_mpDirkExplicitCorrStep_sub_rkStep_le (k : ℕ) (y₀ : E) :
    ‖T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp k y₀ - T.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (T.rowSumNorm * L) ^ k *
        (1 + (1 - θ)⁻¹ * θ) ^ (s - 1) * ε * |h| ^ (k + 2) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hA : 0 ≤ (1 - θ)⁻¹ * T.rowSumNorm * (T.rowSumNorm * L) ^ k := by
    have := T.rowSumNorm_nonneg; positivity
  exact (norm_corrStep_sub_rkStep_of_stage_le T hL hε hA (mul_nonneg (inv_nonneg.mpr h1θ.le) hθ.1)
    hθ hh hf y₀ _ (fun i ↦ (norm_mpDirkExplicitCorrStages_sub_stages_le hT hf hL hfPert hLp hpert
      hε hθ hh hθp hhp k y₀ i).trans_eq (by ring))).trans_eq (by ring)

/-- Global $\mathcal{O}(\varepsilon h^{k+1})$ error mitigation theorem over `n` steps (`0 < h`,
`n * h ≤ T_end`) for `k`-times explicit-corrected mixed-precision DIRK. -/
theorem norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le {T_end : ℝ} {k n : ℕ}
    (hh_pos : 0 < h) (hnT : (n : ℝ) * h ≤ T_end) (y₀ : E) :
    ‖(T.mpDirkExplicitCorrStep f hfPert hLp hθp hhp k)^[n] y₀ -
        (T.rkStep hf hL hθ hh)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (T.rowSumNorm * L) ^ k *
        (1 + (1 - θ)⁻¹ * θ) ^ (s - 1) *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * h ^ (k + 1) := by
  let C_k : ℝ := (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (T.rowSumNorm * L) ^ k *
    (1 + (1 - θ)⁻¹ * θ) ^ (s - 1)
  have h1θ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ.2).le
  have hCk : 0 ≤ C_k * ε := by
    have := T.weightNorm_nonneg; have := T.rowSumNorm_nonneg; have := hθ.1
    dsimp only [C_k]; positivity
  exact (norm_iterate_sub_rkStep_iterate_le (p := k + 1) T hL hθ hh hf hh_pos hCk hnT (fun w ↦ by
    have hstep := norm_mpDirkExplicitCorrStep_sub_rkStep_le hT hf hL hfPert hLp hpert hε
      hθ hh hθp hhp k w
    rw [abs_of_pos hh_pos] at hstep; exact hstep.trans_eq (by dsimp only [C_k]))
    y₀).trans_eq (by dsimp only [C_k]; ring)

/-- Stagewise $\mathcal{O}(\varepsilon |h|^{k+1})$ error mitigation for stabilized mixed-precision
DIRK under `‖Φ i‖ * |h * T.matrix i i| * L_rem ≤ θs < 1`. -/
theorem norm_mpDirkStabCorrStages_sub_stages_le {L_rem θs MΦ : ℝ} {J Φ : Fin s → (E →L[ℝ] E)}
    (hinv : ∀ i : Fin s, Φ i * (ContinuousLinearMap.id ℝ E - (T.matrix i i * h) • J i) = 1)
    (hLrem : 0 ≤ L_rem)
    (hrem : ∀ i : Fin s, ∀ u v : E, ‖(f u - f v) - J i (u - v)‖ ≤ L_rem * ‖u - v‖)
    (hMΦ : 0 ≤ MΦ) (hΦ_norm : ∀ i : Fin s, ‖Φ i‖ ≤ MΦ) (hθs : θs ∈ Set.Ico (0 : ℝ) 1)
    (hhs : ∀ i : Fin s, ‖Φ i‖ * |T.matrix i i * h| * L_rem ≤ θs) (k : ℕ) (y₀ : E) (i : Fin s) :
    ‖T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ i - T.stages hf hL hθ hh y₀ i‖ ≤
      (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k *
        (1 + ((1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹) * θ) ^ i.val * ε * |h| ^ (k + 1) := by
  let C_exp : ℝ := (1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2; have h1θs : 0 < 1 - θs := sub_pos.mpr hθs.2
  have hC_nn : 0 ≤ C_exp := add_nonneg (mul_nonneg (inv_nonneg.mpr h1θs.le) hMΦ)
    (inv_nonneg.mpr h1θ.le)
  have hA_k : 0 ≤ (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k * ε * |h| ^ (k + 1) :=
    by have := T.rowSumNorm_nonneg; positivity
  refine (norm_corrStages_rec_le (C_exp := C_exp) T hL hC_nn hA_k hθ.1 hh hf y₀ _ _
    (fun m ↦ ?_) i).trans_eq (by dsimp only [C_exp]; ring)
  let yExpY : E := y₀ + h • ∑ j : Fin s, if j.val < m.val then
    T.matrix m j • f (T.mpDirkStabCorrStages f hfPert hLp hθp hhp Φ k y₀ j) else 0
  have hρ_diag : |T.matrix m m * h| * L ≤ θ := by
    rw [abs_mul, mul_comm |T.matrix m m| |h|]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (diag_abs_le_rowSumNorm T m) (abs_nonneg h)) hL).trans hh
  let ρ : ℝ := ‖Φ m‖ * |T.matrix m m * h| * L_rem
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρθ : ρ ≤ θs := hhs m
  have hρ1 : ρ < 1 := hρθ.trans_lt hθs.2
  have hC_exp : (∑ j ∈ Finset.range k, ρ ^ j) * ‖Φ m‖ + ρ ^ k * (1 - θ)⁻¹ ≤ C_exp := by
    dsimp only [C_exp]
    refine add_le_add (mul_le_mul ((sum_geom_le_inv_one_sub hρ0 hρ1 k).trans
      (inv_anti₀ h1θs (by linarith [hρθ]))) (hΦ_norm m) (norm_nonneg _)
      (inv_nonneg.mpr h1θs.le)) ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le)
      (inv_nonneg.mpr h1θ.le)
  rw [T.mpDirkStabCorrStages_apply f hfPert hLp hθp hhp Φ k y₀ m]
  exact norm_stabSingleStage_sub_exact_le hf hpert hε hθ (hinv m) hLrem (hrem m) hMΦ
    (hΦ_norm m) (diag_abs_le_rowSumNorm T m) hρ_diag
    ((contractingWith_explicitCorrStep hfPert hLp hθp.2 (hhp m) yExpY).fixedPoint_isFixedPt).symm
    (isMPDIRKStageSolution_iff_split.mp ((T.isMPDIRKStageSolution_self_iff hT).mpr
      (T.isStageSolution_stages hf hL hθ hh y₀)) m) k hC_exp

/-- One-step $\mathcal{O}(\varepsilon |h|^{k+2})$ error mitigation bound for stabilized
mixed-precision DIRK against exact `rkStep`. -/
theorem norm_mpDirkStabCorrStep_sub_rkStep_le {L_rem θs MΦ : ℝ} {J Φ : Fin s → (E →L[ℝ] E)}
    (hinv : ∀ i : Fin s, Φ i * (ContinuousLinearMap.id ℝ E - (T.matrix i i * h) • J i) = 1)
    (hLrem : 0 ≤ L_rem)
    (hrem : ∀ i : Fin s, ∀ u v : E, ‖(f u - f v) - J i (u - v)‖ ≤ L_rem * ‖u - v‖)
    (hMΦ : 0 ≤ MΦ) (hΦ_norm : ∀ i : Fin s, ‖Φ i‖ ≤ MΦ) (hθs : θs ∈ Set.Ico (0 : ℝ) 1)
    (hhs : ∀ i : Fin s, ‖Φ i‖ * |T.matrix i i * h| * L_rem ≤ θs) (k : ℕ) (y₀ : E) :
    ‖T.mpDirkStabCorrStep f hfPert hLp hθp hhp Φ k y₀ - T.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (MΦ * T.rowSumNorm * L_rem) ^ k *
        (1 + ((1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹) * θ) ^ (s - 1) * ε * |h| ^ (k + 2) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2; have h1θs : 0 < 1 - θs := sub_pos.mpr hθs.2
  have hA : 0 ≤ (1 - θ)⁻¹ * T.rowSumNorm * (MΦ * T.rowSumNorm * L_rem) ^ k := by
    have := T.rowSumNorm_nonneg; positivity
  exact (norm_corrStep_sub_rkStep_of_stage_le T hL hε hA (mul_nonneg (add_nonneg
    (mul_nonneg (inv_nonneg.mpr h1θs.le) hMΦ) (inv_nonneg.mpr h1θ.le)) hθ.1) hθ hh hf y₀ _
    (fun i ↦ (norm_mpDirkStabCorrStages_sub_stages_le hT hf hL hfPert hLp hpert hε hθ hh
      hθp hhp hinv hLrem hrem hMΦ hΦ_norm hθs hhs k y₀ i).trans_eq (by ring))).trans_eq (by ring)

/-- Global $\mathcal{O}(\varepsilon h^{k+1})$ error mitigation theorem over `n` steps (`0 < h`,
`n * h ≤ T_end`) for `k`-times stabilized mixed-precision DIRK. -/
theorem norm_mpDirkStabCorrStep_iterate_sub_rkStep_iterate_le {T_end L_rem θs MΦ : ℝ} {k n : ℕ}
    {J Φ : Fin s → (E →L[ℝ] E)}
    (hinv : ∀ i : Fin s, Φ i * (ContinuousLinearMap.id ℝ E - (T.matrix i i * h) • J i) = 1)
    (hLrem : 0 ≤ L_rem)
    (hrem : ∀ i : Fin s, ∀ u v : E, ‖(f u - f v) - J i (u - v)‖ ≤ L_rem * ‖u - v‖)
    (hMΦ : 0 ≤ MΦ) (hΦ_norm : ∀ i : Fin s, ‖Φ i‖ ≤ MΦ) (hθs : θs ∈ Set.Ico (0 : ℝ) 1)
    (hhs : ∀ i : Fin s, ‖Φ i‖ * |T.matrix i i * h| * L_rem ≤ θs)
    (hh_pos : 0 < h) (hnT : (n : ℝ) * h ≤ T_end) (y₀ : E) :
    ‖(T.mpDirkStabCorrStep f hfPert hLp hθp hhp Φ k)^[n] y₀ -
        (T.rkStep hf hL hθ hh)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (MΦ * T.rowSumNorm * L_rem) ^ k *
        (1 + ((1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹) * θ) ^ (s - 1) *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * h ^ (k + 1) := by
  let C_k : ℝ := (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (MΦ * T.rowSumNorm * L_rem) ^ k *
    (1 + ((1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹) * θ) ^ (s - 1)
  have h1θ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ.2).le
  have h1θs : 0 ≤ (1 - θs)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθs.2).le
  have hCk : 0 ≤ C_k * ε := by
    have := T.weightNorm_nonneg; have := T.rowSumNorm_nonneg; have := hθ.1
    dsimp only [C_k]; positivity
  exact (norm_iterate_sub_rkStep_iterate_le (p := k + 1) T hL hθ hh hf hh_pos hCk hnT
    (fun w ↦ by
      have hstep := norm_mpDirkStabCorrStep_sub_rkStep_le hT hf hL hfPert hLp hpert hε
        hθ hh hθp hhp hinv hLrem hrem hMΦ hΦ_norm hθs hhs k w
      rw [abs_of_pos hh_pos] at hstep; exact hstep.trans_eq (by dsimp only [C_k]))
    y₀).trans_eq (by dsimp only [C_k]; ring)

end MultiStageMitigation

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- On any nontrivial Banach space `E`, `mpDirkStep` strictly differs from `rkStep` for
`implicitMidpointTableau` under a constant nonzero stage perturbation. -/
theorem exists_mpDirkStep_ne_rkStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (f fPert : E → E) (hf : ∀ u v : E, ‖f u - f v‖ ≤ (1 : ℝ) * ‖u - v‖)
      (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ (1 : ℝ) * ‖u - v‖)
      (hh : |(1 / 2 : ℝ)| * implicitMidpointTableau.rowSumNorm * 1 ≤ (1 / 4 : ℝ))
      (hhp : ∀ i : Fin 1, |(1 / 2 : ℝ) * implicitMidpointTableau.matrix i i| * 1 ≤ (1 / 4 : ℝ))
      (y₀ : E),
      implicitMidpointTableau.mpDirkStep f hfPert zero_le_one
          (Set.mem_Ico.mpr ⟨by norm_num, by norm_num⟩) hhp y₀ ≠
        implicitMidpointTableau.rkStep hf zero_le_one
          (Set.mem_Ico.mpr ⟨by norm_num, by norm_num⟩) hh y₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : E → E := id; let fPert : E → E := fun y ↦ y + v
  have hf_lip : ∀ u w : E, ‖f u - f w‖ ≤ (1 : ℝ) * ‖u - w‖ := fun u w ↦ by simp [f]
  have hfPert_lip : ∀ u w : E, ‖fPert u - fPert w‖ ≤ (1 : ℝ) * ‖u - w‖ := fun u w ↦ by simp [fPert]
  have hh : |(1 / 2 : ℝ)| * implicitMidpointTableau.rowSumNorm * 1 ≤ (1 / 4 : ℝ) := by
    rw [implicitMidpointTableau_rowSumNorm]; norm_num
  have hhp : ∀ i : Fin 1, |(1 / 2 : ℝ) * implicitMidpointTableau.matrix i i| * 1 ≤ (1 / 4 : ℝ) :=
    fun i ↦ by rw [implicitMidpointTableau_matrix_apply]; norm_num
  refine ⟨f, fPert, hf_lip, hfPert_lip, hh, hhp, 0, ?_⟩
  have hzero : implicitMidpointTableau.IsStageSolution f (1 / 2) 0 (fun _ ↦ (0 : E)) := by
    rw [isStageSolution_iff_forall]; intro i; simp [f]
  have hY_exact (hθ4 : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1) :
      implicitMidpointTableau.stages hf_lip zero_le_one hθ4 hh 0 0 = 0 :=
    (congrFun (implicitMidpointTableau.eq_stages_of_isStageSolution hf_lip zero_le_one hθ4 hh
      hzero) 0).symm
  have hY_mp (hθ4 : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1) :
      implicitMidpointTableau.mpDirkStages f hfPert_lip zero_le_one hθ4 hhp 0 0 =
        (1 / 3 : ℝ) • v := by
    have hsol : implicitMidpointTableau.IsMPDIRKStageSolution f fPert (1 / 2) 0
        (fun _ ↦ (1 / 3 : ℝ) • v) := by
      rw [isMPDIRKStageSolution_iff]; intro i; fin_cases i
      simp [fPert, smul_add, smul_smul]; module
    exact (congrFun (implicitMidpointTableau.eq_mpDirkStages_of_isMPDIRKStageSolution f hfPert_lip
      zero_le_one hθ4 hhp hsol) 0).symm
  intro heq
  rw [mpDirkStep_apply, rkStep_apply, Fin.sum_univ_one, Fin.sum_univ_one,
    implicitMidpointTableau_weights_apply, hY_mp _, hY_exact _] at heq
  simp only [one_smul, zero_add, f, id_eq] at heq
  exact hv (by simpa [smul_smul] using heq)

/-- On any nontrivial real Hilbert space `H`, there exists a dissipative stiff splitting
`f y = L₀ y + g y` where explicit fixed-point corrections diverge (`‖y_{[k]}‖ → ∞`) while EIN
stabilized corrections converge geometrically to `0`. -/
theorem exists_explicit_diverges_and_ein_converges {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) (y₀ : H),
      Filter.Tendsto (fun k ↦ ‖explicitCorrIter (fun y ↦ L₀ y + g y) 1 1 0 y₀ k‖)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ stabCorrIter (fun y ↦ L₀ y + g y) 1 1 0
        (dissipativeResolventEquiv L₀ hL₀ zero_le_one).symm.toContinuousLinearMap y₀ k)
        Filter.atTop (nhds 0) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  let L₀ : H →L[ℝ] H := (-5 / 2 : ℝ) • ContinuousLinearMap.id ℝ H
  let g : H → H := fun y ↦ (1 / 2 : ℝ) • y
  have hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0 := fun u ↦ by
    simp only [L₀, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖u‖]
  have hf_app : ∀ y : H, L₀ y + g y = (-2 : ℝ) • y := fun y ↦ by
    simp only [L₀, g, smul_apply, ContinuousLinearMap.id_apply]; module
  have hexp : ∀ k : ℕ, explicitCorrIter (fun y ↦ L₀ y + g y) 1 1 0 y₀ k = (-2 : ℝ) ^ k • y₀ := by
    intro k; induction k with
    | zero => simp
    | succ m ih => rw [explicitCorrIter_succ, explicitCorrStep_apply, ih, hf_app]
                   simp only [mul_one, zero_add, pow_succ', smul_smul, one_mul]
  have hdiv : Filter.Tendsto (fun k ↦ ‖explicitCorrIter (fun y ↦ L₀ y + g y) 1 1 0 y₀ k‖)
      Filter.atTop Filter.atTop := by
    have hnorm : (fun k ↦ ‖explicitCorrIter (fun y ↦ L₀ y + g y) 1 1 0 y₀ k‖) =
        fun k ↦ (2 : ℝ) ^ k * ‖y₀‖ := by
      ext k; rw [hexp, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num)]
    rw [hnorm]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (norm_pos_iff.mpr hy₀)
  have hg : ∀ u v : H, ‖g u - g v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := fun u v ↦ by
    dsimp only [g]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hyStar : (0 : H) = 0 + (1 * 1 : ℝ) • (L₀ 0 + g 0) := by simp [g]
  have hconv : Filter.Tendsto (fun k ↦ stabCorrIter (fun y ↦ L₀ y + g y) 1 1 0
      (dissipativeResolventEquiv L₀ hL₀ zero_le_one).symm.toContinuousLinearMap y₀ k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖y₀ - 0‖)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖y₀ - 0‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have hbd := norm_stabCorrIter_ein_sub_le L₀ hL₀ (h := 1) (α := 1) (y₀ := y₀) hg
        (by norm_num) (by norm_num) hyStar k
      simpa using hbd) htend
  exact ⟨L₀, hL₀, g, y₀, hdiv, hconv⟩
end Witnesses
end ButcherTableau
