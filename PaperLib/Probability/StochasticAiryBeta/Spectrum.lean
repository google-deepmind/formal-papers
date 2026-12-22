module

public import PaperLib.Probability.StochasticAiryBeta.Basic

/-!
# General-β Stochastic Airy Spectrum and Compact-Support Courant--Fischer Characterizations

Defines the ordered discrete variational spectrum `betaAiryEigenvalue β B hB` (`Λ_r^β(B)`) and the
totalized pathwise eigenvalue functional `betaAiryPathEigenvalue β B` for the general-`β`
stochastic Airy quadratic form `betaAiryForm β B hB`, establishes spectral monotonicity, divergence
to `+∞`, translation invariance under `B ↦ B + c₀`, orthonormal eigenbasis existence, and proves
the ground-state Rayleigh bounds together with the compact-support min-max and max-min
Courant--Fischer variational characterizations over `airyCompactSubspace` (`L_c*`) and
`airyCompactSubspace ⊓ airyOrthSubspace h`.

## Main declarations

* `ProbabilityTheory.betaAiryEigenvalue`: `r`-th (`0`-indexed) variational eigenvalue `Λ_r^β(B)`
  of `betaAiryForm β B hB`.
* `ProbabilityTheory.betaAiryPathEigenvalue`: totalized pathwise `r`-th eigenvalue agreeing with
  `betaAiryEigenvalue` on admissible paths and returning `0` otherwise.
* `ProbabilityTheory.betaAiryEigenvalue_mono`,
  `ProbabilityTheory.betaAiryEigenvalue_tendsto_atTop`,
  `ProbabilityTheory.betaAiryEigenvalue_le_of_form_le`,
  `ProbabilityTheory.exists_betaAiryEigenbasis`: spectral ordering, divergence, form comparison,
  and orthonormal eigenbasis existence.
* `ProbabilityTheory.betaAiryEigenvalue_add_const`,
  `ProbabilityTheory.betaAiryPathEigenvalue_add_const`: invariance under `B ↦ B + c₀`.
* `ProbabilityTheory.betaAiryEigenvalue_zero_le_rayleigh`,
  `ProbabilityTheory.betaAiryEigenvalue_zero_le_of_norm_eq_one`,
  `ProbabilityTheory.betaAiryEigenvalue_zero_eq_csInf`,
  `ProbabilityTheory.betaAiryEigenvalue_zero_eq_csInf_compactSupport`,
  `ProbabilityTheory.betaAiryEigenvalue_zero_eq_csInf_compactSupport_norm_eq_one`: ground-state
  variational bounds and infimum formulas.
* `ProbabilityTheory.bddBelow_betaAiryForm_rayleigh`,
  `ProbabilityTheory.nonempty_airyCompactSubspace_ne_zero`,
  `ProbabilityTheory.nonempty_airyCompact_inter_orth_ne_zero`: boundedness and nonemptiness
  witnesses for Rayleigh quotient sets.
* `ProbabilityTheory.betaAiryEigenvalue_eq_csInf_compactSupport_finrank`,
  `ProbabilityTheory.betaAiryEigenvalue_eq_csSup_compactSupport_orth`: compact-support min-max and
  max-min Courant--Fischer characterizations of `Λ_r^β(B)`.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### General-`β` eigenvalues and basic spectral properties -/

/-- The `r`-th (`0`-indexed, nondecreasing) variational eigenvalue `Λ_r^β(B)` of the general-`β`
stochastic Airy form `betaAiryForm β B hB`. -/
def betaAiryEigenvalue (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (r : ℕ) : ℝ :=
  airyEigenvalue (fun x ↦ (Real.sqrt β)⁻¹ * B x) (hB.const_mul (Real.sqrt β)⁻¹) r

/-- Definitional expansion of `ProbabilityTheory.betaAiryEigenvalue`. -/
theorem betaAiryEigenvalue_def (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (r : ℕ) :
    betaAiryEigenvalue β B hB r =
      airyEigenvalue (fun x ↦ (Real.sqrt β)⁻¹ * B x) (hB.const_mul (Real.sqrt β)⁻¹) r := by rfl

/-- Totalized pathwise `r`-th eigenvalue of `H_β(B)`: equals `betaAiryEigenvalue β B hB r` whenever
`(Real.sqrt β)⁻¹ * B` is admissible (in particular whenever `B` is admissible), and `0`
otherwise. -/
def betaAiryPathEigenvalue (β : ℝ) (B : ℝ → ℝ) (r : ℕ) : ℝ :=
  airyPathEigenvalue (fun x ↦ (Real.sqrt β)⁻¹ * B x) r

/-- Definitional expansion of `ProbabilityTheory.betaAiryPathEigenvalue`. -/
theorem betaAiryPathEigenvalue_def (β : ℝ) (B : ℝ → ℝ) (r : ℕ) :
    betaAiryPathEigenvalue β B r = airyPathEigenvalue (fun x ↦ (Real.sqrt β)⁻¹ * B x) r := by rfl

/-- On any admissible path `B`, `betaAiryPathEigenvalue` agrees with `betaAiryEigenvalue`. -/
theorem betaAiryPathEigenvalue_of_admissible (β : ℝ) {B : ℝ → ℝ} {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    betaAiryPathEigenvalue β B r = betaAiryEigenvalue β B hB r := by
  rw [betaAiryPathEigenvalue_def, betaAiryEigenvalue_def]
  exact airyPathEigenvalue_of_admissible (hB.const_mul (Real.sqrt β)⁻¹) r

/-- Monotonicity `r₁ ≤ r₂ → Λ_{r₁}^β(B) ≤ Λ_{r₂}^β(B)` of the general-`β` eigenvalues. -/
theorem betaAiryEigenvalue_mono (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    Monotone (betaAiryEigenvalue β B hB) :=
  airyEigenvalue_mono _ (hB.const_mul _)

/-- Divergence `Λ_r^β(B) → +∞` as `r → ∞`. -/
theorem betaAiryEigenvalue_tendsto_atTop (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    Tendsto (betaAiryEigenvalue β B hB) atTop atTop :=
  tendsto_airyEigenvalue_atTop _ (hB.const_mul _)

/-- Courant--Fischer span upper bound for `betaAiryEigenvalue`. -/
theorem betaAiryEigenvalue_le_of_span (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {r : ℕ} {M : ℝ} (v : Fin (r + 1) → AiryFormSpace) (hli : LinearIndependent ℝ v)
    (hbd : ∀ a : Fin (r + 1) → ℝ,
      betaAiryForm β B hB (∑ i, a i • v i) (∑ i, a i • v i) ≤
        M * ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2) :
    betaAiryEigenvalue β B hB r ≤ M := by
  rw [betaAiryEigenvalue_def]
  exact airyEigenvalue_le_of_span _ (hB.const_mul _) v hli
    fun a ↦ by simpa only [betaAiryForm_def] using hbd a

/-- Courant--Fischer orthogonality lower bound for `betaAiryEigenvalue`. -/
theorem le_betaAiryEigenvalue_of_orth (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {r : ℕ} {M : ℝ} (f : Fin r → AiryL2)
    (hbd : ∀ u : AiryFormSpace,
      (∀ j : Fin r, ⟪f j, airyFormInclusion u⟫_ℝ = 0) →
      M * ‖airyFormInclusion u‖ ^ 2 ≤ betaAiryForm β B hB u u) :
    M ≤ betaAiryEigenvalue β B hB r := by
  rw [betaAiryEigenvalue_def]
  exact le_airyEigenvalue_of_orth _ (hB.const_mul _) f
    fun u hu ↦ by simpa only [betaAiryForm_def] using hbd u hu

/-- Quadratic-form monotonicity for `betaAiryEigenvalue`: pointwise dominance of quadratic forms
on `AiryFormSpace` implies pointwise dominance of every eigenvalue. -/
theorem betaAiryEigenvalue_le_of_form_le {β₁ β₂ : ℝ} {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (hle : ∀ u : AiryFormSpace, betaAiryForm β₁ B₁ h₁ u u ≤ betaAiryForm β₂ B₂ h₂ u u)
    (r : ℕ) :
    betaAiryEigenvalue β₁ B₁ h₁ r ≤ betaAiryEigenvalue β₂ B₂ h₂ r := by
  rw [betaAiryEigenvalue_def, betaAiryEigenvalue_def]
  exact airyEigenvalue_le_of_form_le (h₁.const_mul _) (h₂.const_mul _)
    (fun u ↦ by simpa only [betaAiryForm_def] using hle u) r

/-- `betaAiryEigenvalue` depends only on `B` on `[0, ∞)` and is independent of `C`. -/
theorem betaAiryEigenvalue_congr_Ici (β : ℝ) {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (heq : EqOn B₁ B₂ (Ici 0)) (r : ℕ) :
    betaAiryEigenvalue β B₁ h₁ r = betaAiryEigenvalue β B₂ h₂ r :=
  airyEigenvalue_congr_on (h₁.const_mul _) (h₂.const_mul _)
    (fun _ hx ↦ congrArg ((Real.sqrt β)⁻¹ * ·) (heq hx)) r

/-- `betaAiryEigenvalue` is independent of the admissibility constant `C`. -/
theorem betaAiryEigenvalue_congr_C (β : ℝ) (B : ℝ → ℝ) {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B C₁) (h₂ : IsAdmissibleNoise B C₂) (r : ℕ) :
    betaAiryEigenvalue β B h₁ r = betaAiryEigenvalue β B h₂ r :=
  airyEigenvalue_congr_C _ (h₁.const_mul _) (h₂.const_mul _) r

/-- `betaAiryEigenvalue` is invariant under adding an arbitrary constant `c₀` to `B`. -/
theorem betaAiryEigenvalue_add_const (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (c₀ : ℝ) (r : ℕ) :
    betaAiryEigenvalue β (fun x ↦ B x + c₀) (hB.add_const c₀) r =
      betaAiryEigenvalue β B hB r :=
  le_antisymm
    (betaAiryEigenvalue_le_of_form_le (hB.add_const c₀) hB
      (fun u ↦ (betaAiryForm_add_const β B hB c₀ u u).le) r)
    (betaAiryEigenvalue_le_of_form_le hB (hB.add_const c₀)
      (fun u ↦ (betaAiryForm_add_const β B hB c₀ u u).ge) r)

/-- `betaAiryPathEigenvalue` depends only on `B` on `[0, ∞)`. -/
theorem betaAiryPathEigenvalue_congr_Ici (β : ℝ) {B₁ B₂ : ℝ → ℝ}
    (heq : EqOn B₁ B₂ (Ici 0)) (r : ℕ) :
    betaAiryPathEigenvalue β B₁ r = betaAiryPathEigenvalue β B₂ r := by
  rw [betaAiryPathEigenvalue_def, betaAiryPathEigenvalue_def]
  let f₁ : ℝ → ℝ := fun x ↦ (Real.sqrt β)⁻¹ * B₁ x
  let f₂ : ℝ → ℝ := fun x ↦ (Real.sqrt β)⁻¹ * B₂ x
  have hfeq : EqOn f₁ f₂ (Ici 0) := fun x hx ↦ congrArg ((Real.sqrt β)⁻¹ * ·) (heq hx)
  by_cases hadm : ∃ C : ℝ, IsAdmissibleNoise f₁ C
  · obtain ⟨C, hf₁⟩ := hadm
    have hf₂ : IsAdmissibleNoise f₂ C := hf₁.congr_Ici hfeq
    rw [airyPathEigenvalue_of_admissible hf₁ r, airyPathEigenvalue_of_admissible hf₂ r]
    exact airyEigenvalue_congr_on hf₁ hf₂ (fun x hx ↦ hfeq hx) r
  · have hadm₂ : ¬ ∃ C : ℝ, IsAdmissibleNoise f₂ C :=
      fun ⟨C, hf₂⟩ ↦ hadm ⟨C, hf₂.congr_Ici hfeq.symm⟩
    rw [airyPathEigenvalue_def, airyPathEigenvalue_def, dite_eq_right hadm, dite_eq_right hadm₂]

/-- `betaAiryPathEigenvalue` is invariant under adding an arbitrary constant `c₀` to `B`. -/
theorem betaAiryPathEigenvalue_add_const (β : ℝ) (B : ℝ → ℝ) (c₀ : ℝ) (r : ℕ) :
    betaAiryPathEigenvalue β (fun x ↦ B x + c₀) r = betaAiryPathEigenvalue β B r := by
  rw [betaAiryPathEigenvalue_def, betaAiryPathEigenvalue_def]
  let f₁ : ℝ → ℝ := fun x ↦ (Real.sqrt β)⁻¹ * (B x + c₀)
  let f₂ : ℝ → ℝ := fun x ↦ (Real.sqrt β)⁻¹ * B x
  let d : ℝ := (Real.sqrt β)⁻¹ * c₀
  have hfeq : EqOn (fun x ↦ f₂ x + d) f₁ (Ici 0) := fun x _ ↦ (mul_add _ _ _).symm
  by_cases hadm : ∃ C : ℝ, IsAdmissibleNoise f₂ C
  · obtain ⟨C, hf₂⟩ := hadm
    have hf₁ : IsAdmissibleNoise f₁ C := (hf₂.add_const d).congr_Ici hfeq
    rw [airyPathEigenvalue_of_admissible hf₁ r, airyPathEigenvalue_of_admissible hf₂ r]
    have hform_eq (u : AiryFormSpace) : airyForm f₁ hf₁ u u = airyForm f₂ hf₂ u u :=
      (airyForm_congr_on hf₁ (hf₂.add_const d) (fun x hx ↦ (hfeq hx).symm) u u).trans
        (airyForm_add_const f₂ hf₂ d u u)
    exact le_antisymm
      (airyEigenvalue_le_of_form_le hf₁ hf₂ (fun u ↦ (hform_eq u).le) r)
      (airyEigenvalue_le_of_form_le hf₂ hf₁ (fun u ↦ (hform_eq u).ge) r)
  · have hadm₁ : ¬ ∃ C : ℝ, IsAdmissibleNoise f₁ C := by
      rintro ⟨C, hf₁⟩
      refine hadm ⟨C, (hf₁.add_const (-d)).congr_Ici fun x _ ↦ ?_⟩
      dsimp only [f₁, f₂, d]
      ring
    rw [airyPathEigenvalue_def, airyPathEigenvalue_def, dite_eq_right hadm₁, dite_eq_right hadm]

/-- Existence of an `AiryL2`-orthonormal eigenbasis `(e r)_{r : ℕ}` in `AiryFormSpace` for
`betaAiryForm β B hB` with eigenvalues `betaAiryEigenvalue β B hB r`. -/
theorem exists_betaAiryEigenbasis (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    ∃ e : ℕ → AiryFormSpace,
      Orthonormal ℝ (fun r ↦ airyFormInclusion (e r)) ∧
      (∀ u : AiryFormSpace,
        HasSum (fun r ↦ ⟪airyFormInclusion (e r), airyFormInclusion u⟫_ℝ ^ 2)
          (‖airyFormInclusion u‖ ^ 2)) ∧
      ∀ (r : ℕ) (v : AiryFormSpace),
        betaAiryForm β B hB (e r) v =
          betaAiryEigenvalue β B hB r * ⟪airyFormInclusion (e r), airyFormInclusion v⟫_ℝ := by
  let S := Classical.choice (exists_airyEigenbasis (fun x ↦ (Real.sqrt β)⁻¹ * B x)
    (hB.const_mul (Real.sqrt β)⁻¹))
  refine ⟨S.ef, S.orthonormal, S.hasSum_norm_sq, fun r v ↦ ?_⟩
  rw [betaAiryForm_def, betaAiryEigenvalue_def, airyEigenvalue_eq_of_basis S r]
  exact S.eigen_eq r v

/-! ### Ground-state Rayleigh bounds and compact-support approximation of eigenspaces -/

/-- Ground-state quadratic form lower bound
`betaAiryEigenvalue β B hB 0 * ‖airyFormInclusion u‖ ^ 2 ≤ betaAiryForm β B hB u u`. -/
theorem betaAiryEigenvalue_zero_mul_norm_sq_le (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    betaAiryEigenvalue β B hB 0 * ‖airyFormInclusion u‖ ^ 2 ≤ betaAiryForm β B hB u u := by
  let S := Classical.choice (exists_airyEigenbasis (fun x ↦ (Real.sqrt β)⁻¹ * B x)
    (hB.const_mul (Real.sqrt β)⁻¹))
  rw [betaAiryEigenvalue_def, airyEigenvalue_eq_of_basis S 0, betaAiryForm_def]
  exact S.le_form_of_orth fun j ↦ j.elim0

/-- Ground-state Rayleigh quotient lower bound: for any `u ≠ 0` in `AiryFormSpace`,
`betaAiryEigenvalue β B hB 0 ≤ betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2`. -/
theorem betaAiryEigenvalue_zero_le_rayleigh (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) {u : AiryFormSpace} (hu : u ≠ 0) :
    betaAiryEigenvalue β B hB 0 ≤ betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2 := by
  have hpos : 0 < ‖airyFormInclusion u‖ ^ 2 :=
    sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu)
  exact (le_div_iff₀ hpos).mpr (betaAiryEigenvalue_zero_mul_norm_sq_le β B hB u)

/-- Ground-state bound for `AiryL2`-unit-norm test profiles: if `‖airyFormInclusion u‖ = 1`, then
`betaAiryEigenvalue β B hB 0 ≤ betaAiryForm β B hB u u`. -/
theorem betaAiryEigenvalue_zero_le_of_norm_eq_one (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) {u : AiryFormSpace} (hu : ‖airyFormInclusion u‖ = 1) :
    betaAiryEigenvalue β B hB 0 ≤ betaAiryForm β B hB u u := by
  have h := betaAiryEigenvalue_zero_mul_norm_sq_le β B hB u
  rwa [hu, one_pow, mul_one] at h

/-- On `s \ {0}` for any `s : Set AiryFormSpace`, the Rayleigh quotient of `betaAiryForm β B hB` is
bounded below by `betaAiryEigenvalue β B hB 0`. -/
theorem bddBelow_betaAiryForm_rayleigh (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (s : Set AiryFormSpace) :
    BddBelow ((fun u : AiryFormSpace ↦
      betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) '' (s \ {0})) :=
  ⟨betaAiryEigenvalue β B hB 0, by
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    exact betaAiryEigenvalue_zero_le_rayleigh β B hB hu⟩

/-- Approximating the first `r + 1` eigenfunctions of `betaAiryForm β B hB` inside
`airyCompactSubspace` preserves linear independence and achieves Rayleigh quotient at most
`betaAiryEigenvalue β B hB r + ε`. -/
private lemma exists_compactSupport_span_approx_eigenfunctions (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin (r + 1) → AiryFormSpace,
      (∀ i, v i ∈ airyCompactSubspace) ∧
      LinearIndependent ℝ v ∧
      ∀ a : Fin (r + 1) → ℝ,
        betaAiryForm β B hB (∑ i, a i • v i) (∑ i, a i • v i) ≤
          (betaAiryEigenvalue β B hB r + ε) * ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2 := by
  obtain ⟨e, horth_e, _, heig⟩ := exists_betaAiryEigenbasis β B hB
  let lam := betaAiryEigenvalue β B hB r
  let M_Q : ℝ := ‖betaAiryForm β B hB‖
  let M_e : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (r + 1) ↦ ‖e i.val‖)
  have hMe_nn : 0 ≤ M_e := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i : Fin (r + 1) ↦ ‖e i.val‖) (Finset.mem_univ 0))
  have hMQ_nn : 0 ≤ M_Q := norm_nonneg _
  let D : ℝ := 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * (|lam| + ε + 1) * (r + 1 : ℕ) + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min (1 / (2 * Real.sqrt (r + 1 : ℕ) + 1)) (ε / (4 * D))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]
    linarith [Real.sqrt_nonneg (r + 1 : ℕ)])
  have happrox (i : Fin (r + 1)) :
      ∃ w ∈ airyCompactSubspace, ‖w - e i.val‖ < δ := by
    obtain ⟨w, hw_dist, hw_mem⟩ := Metric.dense_iff.mp dense_airyCompactSubspace (e i.val) δ hδ
    rw [Metric.mem_ball, dist_eq_norm] at hw_dist
    exact ⟨w, hw_mem, hw_dist⟩
  let v : Fin (r + 1) → AiryFormSpace := fun i ↦ (happrox i).choose
  have hv_mem (i : Fin (r + 1)) : v i ∈ airyCompactSubspace := (happrox i).choose_spec.1
  have hv_bd (i : Fin (r + 1)) : ‖v i - e i.val‖ < δ := (happrox i).choose_spec.2
  have hdiff_norm (a : Fin (r + 1) → ℝ) :
      ‖(∑ i, a i • v i) - (∑ i, a i • e i.val)‖ ≤
        Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ‖∑ i : Fin (r + 1), (a i • v i - a i • e i.val)‖ ≤
        ∑ i : Fin (r + 1), |a i| * δ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv_bd i).le (abs_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun i ↦ |a i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [← Finset.sum_mul] at h1
    calc ‖∑ i : Fin (r + 1), (a i • v i - a i • e i.val)‖
        ≤ (∑ i : Fin (r + 1), |a i|) * δ := h1
      _ ≤ (Real.sqrt (r + 1 : ℕ) * Real.sqrt (∑ i, (a i) ^ 2)) * δ :=
          mul_le_mul_of_nonneg_right hcs hδ.le
      _ = Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := by ring
  have hJe_norm (a : Fin (r + 1) → ℝ) :
      ‖airyFormInclusion (∑ i, a i • e i.val)‖ = Real.sqrt (∑ i, (a i) ^ 2) := by
    have hsq : ‖airyFormInclusion (∑ i, a i • e i.val)‖ ^ 2 = ∑ i, (a i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, Finset.sum_eq_single i]
      · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq, horth_e.1 i.val, one_pow, mul_one, sq]
      · intro j _ hji
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
          horth_e.2 (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hJe_le : Real.sqrt (∑ i, (a i) ^ 2) ≤ (1 / 2) * Real.sqrt (∑ i, (a i) ^ 2) := by
      have h1 := norm_airyFormInclusion_le ((∑ i, a i • v i) - (∑ i, a i • e i.val))
      rw [ha, zero_sub, map_neg, norm_neg, norm_neg, hJe_norm a] at h1
      have h2 := hdiff_norm a
      rw [ha, zero_sub, norm_neg] at h2
      have hδ_half : Real.sqrt (r + 1 : ℕ) * δ ≤ 1 / 2 := by
        have hle' : δ ≤ 1 / (2 * Real.sqrt (r + 1 : ℕ) + 1) := min_le_left _ _
        have hpos' : 0 < 2 * Real.sqrt (r + 1 : ℕ) + 1 := by positivity
        calc Real.sqrt (r + 1 : ℕ) * δ
            ≤ Real.sqrt (r + 1 : ℕ) * (1 / (2 * Real.sqrt (r + 1 : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left hle' (Real.sqrt_nonneg _)
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_div_iff₀ hpos' zero_lt_two]
              linarith [Real.sqrt_nonneg (r + 1 : ℕ)]
      calc Real.sqrt (∑ i, (a i) ^ 2) ≤ ‖∑ i, a i • e i.val‖ := h1
        _ ≤ Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := h2
        _ ≤ (1 / 2) * Real.sqrt (∑ i, (a i) ^ 2) :=
            mul_le_mul_of_nonneg_right hδ_half (Real.sqrt_nonneg _)
    have hsum0 : ∑ i, (a i) ^ 2 = 0 := by
      have hsqrt0 : Real.sqrt (∑ i, (a i) ^ 2) = 0 := by
        linarith [Real.sqrt_nonneg (∑ i, (a i) ^ 2)]
      exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))).mp hsqrt0
    intro i
    have hsq0 : (a i) ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j))
        (Finset.mem_univ i)).trans_eq hsum0) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  refine ⟨v, hv_mem, hli, fun a ↦ ?_⟩
  let wv : AiryFormSpace := ∑ i, a i • v i
  let we : AiryFormSpace := ∑ i, a i • e i.val
  let sa : ℝ := Real.sqrt (∑ i, (a i) ^ 2)
  have hsa_nn : 0 ≤ sa := Real.sqrt_nonneg _
  have hsa_sq : sa ^ 2 = ∑ i, (a i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hQe : betaAiryForm β B hB we we ≤ lam * sa ^ 2 := by
    have hQ_eq : betaAiryForm β B hB we we =
        ∑ i : Fin (r + 1), betaAiryEigenvalue β B hB i.val * (a i) ^ 2 := by
      dsimp only [we]
      rw [map_sum (betaAiryForm β B hB), FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, heig i.val, map_sum, inner_sum,
        Finset.sum_eq_single i]
      · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, horth_e.1 i.val,
          one_pow, mul_one]; ring
      · intro j _ hji
        rw [map_smul, inner_smul_right, horth_e.2 (Fin.val_ne_of_ne (Ne.symm hji)), mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hQ_eq, hsa_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right
        (betaAiryEigenvalue_mono β B hB (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
  have hwe_norm : ‖we‖ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa := by
    have h1 : ‖we‖ ≤ ∑ i : Fin (r + 1), |a i| * M_e := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin (r + 1) ↦ ‖e j.val‖) (Finset.mem_univ i)) (abs_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun i ↦ |a i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [← Finset.sum_mul] at h1
    calc ‖we‖ ≤ (∑ i : Fin (r + 1), |a i|) * M_e := h1
      _ ≤ (Real.sqrt (r + 1 : ℕ) * sa) * M_e := mul_le_mul_of_nonneg_right hcs hMe_nn
      _ = Real.sqrt (r + 1 : ℕ) * M_e * sa := by ring
  have hdiff_v : ‖wv - we‖ ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := hdiff_norm a
  have hwv_norm : ‖wv‖ ≤ Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
    calc ‖wv‖ = ‖we + (wv - we)‖ := by congr 1; abel
      _ ≤ ‖we‖ + ‖wv - we‖ := norm_add_le _ _
      _ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa + Real.sqrt (r + 1 : ℕ) * δ * sa :=
          add_le_add hwe_norm hdiff_v
      _ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa + Real.sqrt (r + 1 : ℕ) * 1 * sa := by
          nlinarith [hδ1, mul_nonneg (Real.sqrt_nonneg (r + 1 : ℕ)) hsa_nn]
      _ = Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by ring
  have hQ_diff : |betaAiryForm β B hB wv wv - betaAiryForm β B hB we we| ≤
      2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by
    have hdecomp : betaAiryForm β B hB wv wv - betaAiryForm β B hB we we =
        betaAiryForm β B hB (wv - we) wv + betaAiryForm β B hB we (wv - we) := by
      rw [map_sub (betaAiryForm β B hB), sub_apply, map_sub]; ring
    rw [hdecomp]
    have h1 : |betaAiryForm β B hB (wv - we) wv| ≤ M_Q * ‖wv - we‖ * ‖wv‖ := by
      rw [← Real.norm_eq_abs]
      exact ((betaAiryForm β B hB (wv - we)).le_opNorm wv).trans
        (mul_le_mul_of_nonneg_right ((betaAiryForm β B hB).le_opNorm (wv - we)) (norm_nonneg wv))
    have h2 : |betaAiryForm β B hB we (wv - we)| ≤ M_Q * ‖we‖ * ‖wv - we‖ := by
      rw [← Real.norm_eq_abs]
      exact ((betaAiryForm β B hB we).le_opNorm (wv - we)).trans
        (mul_le_mul_of_nonneg_right ((betaAiryForm β B hB).le_opNorm we) (norm_nonneg _))
    have hsum_n : ‖wv‖ + ‖we‖ ≤ 2 * Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
      have : ‖we‖ ≤ Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
        nlinarith [hwe_norm, Real.sqrt_nonneg (r + 1 : ℕ), hsa_nn]
      linarith [hwv_norm]
    have hsq_r : Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ) = (r + 1 : ℕ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc |betaAiryForm β B hB (wv - we) wv + betaAiryForm β B hB we (wv - we)|
        ≤ |betaAiryForm β B hB (wv - we) wv| + |betaAiryForm β B hB we (wv - we)| :=
          abs_add_le _ _
      _ ≤ M_Q * ‖wv - we‖ * (‖wv‖ + ‖we‖) := by linarith
      _ ≤ M_Q * (Real.sqrt (r + 1 : ℕ) * δ * sa) *
            (2 * Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_v hMQ_nn) hsum_n
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 2 * M_Q * (Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ)) *
            (M_e + 1) * δ * sa ^ 2 := by ring
      _ = 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by rw [hsq_r]
  have hJ_diff : |‖airyFormInclusion wv‖ ^ 2 - sa ^ 2| ≤ 4 * (r + 1 : ℕ) * δ * sa ^ 2 := by
    have hJ_d : ‖airyFormInclusion wv - airyFormInclusion we‖ ≤
        Real.sqrt (r + 1 : ℕ) * δ * sa := by
      rw [← map_sub]; exact (norm_airyFormInclusion_le _).trans hdiff_v
    have hJ_w : ‖airyFormInclusion wv‖ ≤ (1 + Real.sqrt (r + 1 : ℕ)) * sa := by
      calc ‖airyFormInclusion wv‖
          ≤ ‖airyFormInclusion we‖ + ‖airyFormInclusion wv - airyFormInclusion we‖ := by
            simpa using norm_add_le (airyFormInclusion we)
              (airyFormInclusion wv - airyFormInclusion we)
        _ ≤ sa + Real.sqrt (r + 1 : ℕ) * δ * sa := by rw [hJe_norm a]; linarith
        _ ≤ sa + Real.sqrt (r + 1 : ℕ) * 1 * sa := by
            nlinarith [hδ1, mul_nonneg (Real.sqrt_nonneg (r + 1 : ℕ)) hsa_nn]
        _ = (1 + Real.sqrt (r + 1 : ℕ)) * sa := by ring
    have hsub_n : |‖airyFormInclusion wv‖ - sa| ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := by
      calc |‖airyFormInclusion wv‖ - sa|
          = |‖airyFormInclusion wv‖ - ‖airyFormInclusion we‖| := by rw [hJe_norm a]
        _ ≤ ‖airyFormInclusion wv - airyFormInclusion we‖ := abs_norm_sub_norm_le _ _
        _ ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := hJ_d
    have hsum_J : ‖airyFormInclusion wv‖ + sa ≤ 4 * Real.sqrt (r + 1 : ℕ) * sa := by
      have h1_le : (1 : ℝ) ≤ Real.sqrt (r + 1 : ℕ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos r)
      nlinarith [hJ_w, hsa_nn]
    have hsq_r : Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ) = (r + 1 : ℕ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [show ‖airyFormInclusion wv‖ ^ 2 - sa ^ 2 =
        (‖airyFormInclusion wv‖ - sa) * (‖airyFormInclusion wv‖ + sa) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) hsa_nn)]
    calc |‖airyFormInclusion wv‖ - sa| * (‖airyFormInclusion wv‖ + sa)
        ≤ (Real.sqrt (r + 1 : ℕ) * δ * sa) * (4 * Real.sqrt (r + 1 : ℕ) * sa) :=
          mul_le_mul hsub_n hsum_J (add_nonneg (norm_nonneg _) hsa_nn) (by positivity)
      _ = 4 * (Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ)) * δ * sa ^ 2 := by ring
      _ = 4 * (r + 1 : ℕ) * δ * sa ^ 2 := by rw [hsq_r]
  have hD_bd : (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |lam + ε| * (r + 1 : ℕ)) * δ ≤ ε := by
    have h1 : 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |lam + ε| * (r + 1 : ℕ) ≤ D := by
      have habs_ce : |lam + ε| ≤ |lam| + ε + 1 := by linarith [abs_add_le lam ε, abs_of_pos hε]
      dsimp only [D]
      nlinarith [show (0 : ℝ) ≤ (r + 1 : ℕ) from Nat.cast_nonneg _]
    have h2 : δ ≤ ε / (4 * D) := min_le_right _ _
    calc (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |lam + ε| * (r + 1 : ℕ)) * δ
        ≤ D * (ε / (4 * D)) := mul_le_mul h1 h2 hδ.le hD_pos.le
      _ = ε / 4 := by field_simp [hD_pos.ne']
      _ ≤ ε := by linarith
  have hterm_J : (lam + ε) * sa ^ 2 - (lam + ε) * ‖airyFormInclusion wv‖ ^ 2 ≤
      4 * |lam + ε| * (r + 1 : ℕ) * δ * sa ^ 2 := by
    rw [← mul_sub]
    calc (lam + ε) * (sa ^ 2 - ‖airyFormInclusion wv‖ ^ 2)
        ≤ |(lam + ε) * (sa ^ 2 - ‖airyFormInclusion wv‖ ^ 2)| := le_abs_self _
      _ = |lam + ε| * |‖airyFormInclusion wv‖ ^ 2 - sa ^ 2| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |lam + ε| * (4 * (r + 1 : ℕ) * δ * sa ^ 2) :=
          mul_le_mul_of_nonneg_left hJ_diff (abs_nonneg _)
      _ = 4 * |lam + ε| * (r + 1 : ℕ) * δ * sa ^ 2 := by ring
  have hQ_ub : betaAiryForm β B hB wv wv ≤ betaAiryForm β B hB we we +
      2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by linarith [(abs_le.mp hQ_diff).2]
  have hfinal : (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |lam + ε| * (r + 1 : ℕ)) * δ * sa ^ 2 ≤
      ε * sa ^ 2 := mul_le_mul_of_nonneg_right hD_bd (sq_nonneg sa)
  dsimp only [wv, lam] at hQ_ub hterm_J ⊢
  linarith

/-- For any `h : Fin r → AiryL2`, the constrained compactly supported subspace
`airyCompactSubspace ⊓ airyOrthSubspace h` contains a nonzero element. -/
theorem nonempty_airyCompact_inter_orth_ne_zero {r : ℕ} (h : Fin r → AiryL2) :
    (((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
      Set AiryFormSpace) \ {0}).Nonempty := by
  obtain ⟨v, hv_mem, hli, _⟩ := exists_compactSupport_span_approx_eigenfunctions 1 (fun _ ↦ 0)
    isAdmissibleNoise_zero r zero_lt_one
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun a j ↦ ⟪airyFormInclusion (∑ i, a i • v i), h j⟫_ℝ
      map_add' := fun a b ↦ by
        ext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, inner_add_left]
      map_smul' := fun c a ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum, map_smul, inner_smul_left, RCLike.conj_to_real] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w : AiryFormSpace := ∑ i, a i • v i
  have hw_c : w ∈ airyCompactSubspace :=
    Submodule.sum_mem _ fun i _ ↦ airyCompactSubspace.smul_mem (a i) (hv_mem i)
  have hw_o : w ∈ airyOrthSubspace h :=
    mem_airyOrthSubspace_iff.mpr fun j ↦ congrFun (LinearMap.mem_ker.mp ha_ker) j
  have hw_ne : w ≠ 0 := fun h0 ↦ ha_ne (funext (Fintype.linearIndependent_iff.mp hli a h0))
  exact ⟨w, ⟨hw_c, hw_o⟩, hw_ne⟩

/-- `airyCompactSubspace` contains a nonzero element. -/
theorem nonempty_airyCompactSubspace_ne_zero :
    ((airyCompactSubspace : Set AiryFormSpace) \ {0}).Nonempty := by
  obtain ⟨w, ⟨hw_c, _⟩, hw_ne⟩ :=
    nonempty_airyCompact_inter_orth_ne_zero (Fin.elim0 : Fin 0 → AiryL2)
  exact ⟨w, hw_c, hw_ne⟩

/-! ### Ground-state `sInf` formulas and compact-support Courant--Fischer characterizations -/

/-- Ground-state variational characterization over `AiryFormSpace \ {0}`. -/
theorem betaAiryEigenvalue_zero_eq_csInf (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    betaAiryEigenvalue β B hB 0 =
      sInf ((fun u : AiryFormSpace ↦
        betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
        ((Set.univ : Set AiryFormSpace) \ {0})) := by
  obtain ⟨w₀, _, hw₀_ne⟩ := nonempty_airyCompactSubspace_ne_zero
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨w₀, ⟨trivial, hw₀_ne⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    exact betaAiryEigenvalue_zero_le_rayleigh β B hB hu
  · obtain ⟨e, horth_e, _, heig⟩ := exists_betaAiryEigenbasis β B hB
    have he0_norm : ‖airyFormInclusion (e 0)‖ = 1 := horth_e.1 0
    have he0_ne : e 0 ≠ 0 := norm_airyFormInclusion_pos_iff.mp (by rw [he0_norm]; exact zero_lt_one)
    have hval : betaAiryForm β B hB (e 0) (e 0) / ‖airyFormInclusion (e 0)‖ ^ 2 =
        betaAiryEigenvalue β B hB 0 := by
      rw [heig 0 (e 0), real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one, div_one]
    rw [← hval]
    exact csInf_le (bddBelow_betaAiryForm_rayleigh β B hB Set.univ) ⟨e 0, ⟨trivial, he0_ne⟩, rfl⟩

/-- Compact-support ground-state variational characterization over `airyCompactSubspace \ {0}`. -/
theorem betaAiryEigenvalue_zero_eq_csInf_compactSupport (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    betaAiryEigenvalue β B hB 0 =
      sInf ((fun u : AiryFormSpace ↦
        betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
        ((airyCompactSubspace : Set AiryFormSpace) \ {0})) := by
  obtain ⟨w₀, hw₀_c, hw₀_ne⟩ := nonempty_airyCompactSubspace_ne_zero
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨w₀, ⟨hw₀_c, hw₀_ne⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    exact betaAiryEigenvalue_zero_le_rayleigh β B hB hu
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hv_mem, hli, hbd⟩ := exists_compactSupport_span_approx_eigenfunctions β B hB 0 hε
    let u : AiryFormSpace := v 0
    have hu_ne : u ≠ 0 := hli.ne_zero 0
    have hu_sum : ∑ i : Fin 1, (1 : ℝ) • v i = u := by simp [u]
    have hQu : betaAiryForm β B hB u u ≤
        (betaAiryEigenvalue β B hB 0 + ε) * ‖airyFormInclusion u‖ ^ 2 := by
      simpa [hu_sum] using hbd (fun _ ↦ 1)
    have hpos : 0 < ‖airyFormInclusion u‖ ^ 2 :=
      sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu_ne)
    have hray : betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2 ≤
        betaAiryEigenvalue β B hB 0 + ε := (div_le_iff₀ hpos).mpr hQu
    exact (csInf_le (bddBelow_betaAiryForm_rayleigh β B hB airyCompactSubspace)
      ⟨u, ⟨hv_mem 0, hu_ne⟩, rfl⟩).trans hray

/-- Compact-support unit-`L²`-norm ground-state variational characterization:
`Λ_0^β(B) = inf {H_β(B)(u, u) | u ∈ L_c*, ‖u‖_{L²} = 1}`. -/
theorem betaAiryEigenvalue_zero_eq_csInf_compactSupport_norm_eq_one (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    betaAiryEigenvalue β B hB 0 =
      sInf ((fun u : AiryFormSpace ↦ betaAiryForm β B hB u u) ''
        {u : AiryFormSpace | u ∈ airyCompactSubspace ∧ ‖airyFormInclusion u‖ = 1}) := by
  rw [betaAiryEigenvalue_zero_eq_csInf_compactSupport]
  congr 1
  ext y
  simp only [mem_image, Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨hv_c, hv_ne⟩, rfl⟩
    have hv_pos : 0 < ‖airyFormInclusion v‖ := norm_airyFormInclusion_pos_iff.mpr hv_ne
    let c : ℝ := (‖airyFormInclusion v‖)⁻¹
    let u : AiryFormSpace := c • v
    refine ⟨u, ⟨airyCompactSubspace.smul_mem c hv_c, ?_⟩, ?_⟩
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
      exact inv_mul_cancel₀ hv_pos.ne'
    · dsimp only [u, c]
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp [hv_pos.ne']
  · rintro ⟨u, ⟨hu_c, hu_norm⟩, rfl⟩
    have hu_ne : u ≠ 0 := norm_airyFormInclusion_pos_iff.mp (by rw [hu_norm]; exact zero_lt_one)
    refine ⟨u, ⟨hu_c, hu_ne⟩, ?_⟩
    rw [hu_norm, one_pow, div_one]

/-- On any finite-dimensional subspace `V` of `AiryFormSpace`, the Rayleigh quotient of
`betaAiryForm β B hB` on `(V : Set AiryFormSpace) \ {0}` is bounded above. -/
private lemma bddAbove_betaAiryForm_rayleigh_of_finiteDimensional (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (V : Submodule ℝ AiryFormSpace) [FiniteDimensional ℝ V] :
    BddAbove ((fun u : AiryFormSpace ↦
      betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) '' ((V : Set AiryFormSpace) \ {0})) := by
  let q : V → ℝ := fun w ↦ betaAiryForm β B hB w.val w.val / ‖airyFormInclusion w.val‖ ^ 2
  have hnum_cont : Continuous (fun w : V ↦ betaAiryForm β B hB w.val w.val) :=
    (betaAiryForm β B hB).isBoundedBilinearMap.continuous.comp
      (V.subtypeL.continuous.prodMk V.subtypeL.continuous)
  have hden_cont : Continuous (fun w : V ↦ ‖airyFormInclusion w.val‖ ^ 2) :=
    ((airyFormInclusion.comp V.subtypeL).continuous.norm).pow 2
  have hq_cont : ContinuousOn q (Metric.sphere (0 : V) 1) :=
    hnum_cont.continuousOn.div hden_cont.continuousOn fun w hw ↦ by
      rw [mem_sphere_zero_iff_norm] at hw
      have hw_ne : w.val ≠ 0 := fun h0 ↦
        (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)) (Subtype.ext h0)
      exact pow_ne_zero 2 (norm_airyFormInclusion_pos_iff.mpr hw_ne).ne'
  have hbdd_sph : BddAbove (q '' Metric.sphere (0 : V) 1) :=
    ((isCompact_sphere (0 : V) 1).image_of_continuousOn hq_cont).bddAbove
  refine hbdd_sph.mono ?_
  rintro _ ⟨u, ⟨huV, hu_ne⟩, rfl⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w : V := ⟨u, huV⟩
  let w₁ : V := ‖u‖⁻¹ • w
  have hw₁_sph : w₁ ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
    exact inv_mul_cancel₀ hu_pos.ne'
  refine ⟨w₁, hw₁_sph, ?_⟩
  change betaAiryForm β B hB (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) / ‖airyFormInclusion (‖u‖⁻¹ • u)‖ ^ 2 = _
  simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu_pos), mul_pow]
  rw [show ‖u‖⁻¹ * (‖u‖⁻¹ * betaAiryForm β B hB u u) =
    (‖u‖⁻¹) ^ 2 * betaAiryForm β B hB u u by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hu_pos.ne'))

/-- **Compact-support min-max Courant--Fischer characterization**:
`Λ_r^β(B) = inf_{V ≤ L_c*, dim V = r + 1} sup_{u ∈ V \ {0}} H_β(B)(u, u) / ‖u‖_{L²}²`. -/
theorem betaAiryEigenvalue_eq_csInf_compactSupport_finrank (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    betaAiryEigenvalue β B hB r =
      sInf ((fun V : Submodule ℝ AiryFormSpace ↦
        sSup ((fun u : AiryFormSpace ↦
          betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
          ((V : Set AiryFormSpace) \ {0}))) ''
        {V : Submodule ℝ AiryFormSpace |
          V ≤ airyCompactSubspace ∧ Module.finrank ℝ V = r + 1}) := by
  let R : AiryFormSpace → ℝ := fun u ↦ betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2
  let S_sub : Set (Submodule ℝ AiryFormSpace) :=
    {V : Submodule ℝ AiryFormSpace | V ≤ airyCompactSubspace ∧ Module.finrank ℝ V = r + 1}
  have hlower : ∀ V ∈ S_sub,
      betaAiryEigenvalue β B hB r ≤ sSup (R '' ((V : Set AiryFormSpace) \ {0})) := by
    rintro V ⟨_, hfr⟩
    have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    have hbdd : BddAbove (R '' ((V : Set AiryFormSpace) \ {0})) :=
      bddAbove_betaAiryForm_rayleigh_of_finiteDimensional β B hB V
    let b : Module.Basis (Fin (r + 1)) ℝ V := Module.finBasisOfFinrankEq ℝ V hfr
    let v : Fin (r + 1) → AiryFormSpace := fun i ↦ (b i).val
    have hli : LinearIndependent ℝ v := b.linearIndependent.map' V.subtype V.ker_subtype
    refine betaAiryEigenvalue_le_of_span β B hB v hli fun a ↦ ?_
    let w : AiryFormSpace := ∑ i, a i • v i
    have hwV : w ∈ V := Submodule.sum_mem V fun i _ ↦ V.smul_mem (a i) (b i).property
    by_cases hw0 : w = 0
    · dsimp only [w] at hw0
      simp [hw0]
    · have hpos : 0 < ‖airyFormInclusion w‖ ^ 2 :=
        sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hw0)
      have hle_sup : R w ≤ sSup (R '' ((V : Set AiryFormSpace) \ {0})) :=
        le_csSup hbdd ⟨w, ⟨hwV, hw0⟩, rfl⟩
      exact (div_le_iff₀ hpos).mp hle_sup
  have hS_ne : S_sub.Nonempty := by
    obtain ⟨v, hv_mem, hli, _⟩ := exists_compactSupport_span_approx_eigenfunctions β B hB r
      zero_lt_one
    refine ⟨Submodule.span ℝ (Set.range v), Submodule.span_le.mpr ?_,
      (finrank_span_eq_card hli).trans (Fintype.card_fin (r + 1))⟩
    rintro _ ⟨i, rfl⟩
    exact hv_mem i
  apply le_antisymm
  · obtain ⟨V₀, hV₀⟩ := hS_ne
    refine le_csInf ⟨_, ⟨V₀, hV₀, rfl⟩⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    exact hlower V hV
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hv_mem, hli, hbd⟩ := exists_compactSupport_span_approx_eigenfunctions β B hB r hε
    let V : Submodule ℝ AiryFormSpace := Submodule.span ℝ (Set.range v)
    have hV_mem : V ∈ S_sub :=
      ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv_mem i),
        (finrank_span_eq_card hli).trans (Fintype.card_fin (r + 1))⟩
    have hV_ne : ((V : Set AiryFormSpace) \ {0}).Nonempty :=
      ⟨v 0, Submodule.subset_span ⟨0, rfl⟩, hli.ne_zero 0⟩
    have hsup_le : sSup (R '' ((V : Set AiryFormSpace) \ {0})) ≤
        betaAiryEigenvalue β B hB r + ε := by
      refine csSup_le (hV_ne.image R) ?_
      rintro _ ⟨u, ⟨huV, hu_ne⟩, rfl⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huV
      have hpos : 0 < ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2 :=
        sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu_ne)
      exact (div_le_iff₀ hpos).mpr (hbd a)
    have hbdd_below : BddBelow ((fun W : Submodule ℝ AiryFormSpace ↦
        sSup (R '' ((W : Set AiryFormSpace) \ {0}))) '' S_sub) :=
      ⟨betaAiryEigenvalue β B hB r, by rintro _ ⟨W, hW, rfl⟩; exact hlower W hW⟩
    exact (csInf_le hbdd_below ⟨V, hV_mem, rfl⟩).trans hsup_le

/-- **Compact-support max-min Courant--Fischer characterization**: `Λ_r^β(B)` equals the supremum
over `h : Fin r → AiryL2` of the infimum of the Rayleigh quotient on
`(airyCompactSubspace ⊓ airyOrthSubspace h) \ {0}`. -/
theorem betaAiryEigenvalue_eq_csSup_compactSupport_orth (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    betaAiryEigenvalue β B hB r =
      sSup (Set.range fun h : Fin r → AiryL2 ↦
        sInf ((fun u : AiryFormSpace ↦
          betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
          (((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
            Set AiryFormSpace) \ {0}))) := by
  let R : AiryFormSpace → ℝ := fun u ↦ betaAiryForm β B hB u u / ‖airyFormInclusion u‖ ^ 2
  let I (h : Fin r → AiryL2) : ℝ :=
    sInf (R '' (((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
      Set AiryFormSpace) \ {0}))
  -- Key upper bound: for every `h : Fin r → AiryL2`, `I h ≤ betaAiryEigenvalue β B hB r` via
  -- compact-support orthogonal density (`exists_airyCompact_inter_orth_approx`).
  have hI_le (h : Fin r → AiryL2) : I h ≤ betaAiryEigenvalue β B hB r := by
    refine le_betaAiryEigenvalue_of_orth β B hB h fun u horth ↦ ?_
    have hu_orth : u ∈ airyOrthSubspace h :=
      mem_airyOrthSubspace_iff.mpr fun j ↦ by rw [real_inner_comm]; exact horth j
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hpos : 0 < ‖airyFormInclusion u‖ ^ 2 :=
        sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu0)
      suffices hle : I h ≤ R u from (le_div_iff₀ hpos).mp hle
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hR_cont : ContinuousAt R u := by
        have hnum : ContinuousAt (fun w : AiryFormSpace ↦ betaAiryForm β B hB w w) u :=
          ((betaAiryForm β B hB).isBoundedBilinearMap.continuous.comp
            (continuous_id.prodMk continuous_id)).continuousAt
        have hden : ContinuousAt (fun w : AiryFormSpace ↦ ‖airyFormInclusion w‖ ^ 2) u :=
          (airyFormInclusion.continuous.norm.pow 2).continuousAt
        exact hnum.div hden hpos.ne'
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hR_cont ε hε
      have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let δ : ℝ := min δ₁ (‖u‖ / 2)
      have hδ : 0 < δ := lt_min hδ₁ (half_pos hu_norm)
      obtain ⟨v, hv_c, hv_o, hvu⟩ := exists_airyCompact_inter_orth_approx h hu_orth hδ
      have hv_ne : v ≠ 0 := by
        intro hv0
        rw [hv0, zero_sub, norm_neg] at hvu
        linarith [hvu.trans_le (min_le_right δ₁ (‖u‖ / 2))]
      have hdist : dist v u < δ₁ := by
        rw [dist_eq_norm]
        exact hvu.trans_le (min_le_left δ₁ (‖u‖ / 2))
      have hRv : R v < R u + ε := by
        have h1 := hball hdist
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      exact (csInf_le (bddBelow_betaAiryForm_rayleigh β B hB
        ((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
          Set AiryFormSpace))
        ⟨v, ⟨⟨hv_c, hv_o⟩, hv_ne⟩, rfl⟩).trans hRv.le
  have hbdd_I : BddAbove (Set.range I) :=
    ⟨betaAiryEigenvalue β B hB r, by rintro _ ⟨h, rfl⟩; exact hI_le h⟩
  apply le_antisymm
  · let S := Classical.choice (exists_airyEigenbasis (fun x ↦ (Real.sqrt β)⁻¹ * B x)
      (hB.const_mul (Real.sqrt β)⁻¹))
    let h₀ : Fin r → AiryL2 := fun j ↦ airyFormInclusion (S.ef j.val)
    have hle_I₀ : betaAiryEigenvalue β B hB r ≤ I h₀ := by
      refine le_csInf ((nonempty_airyCompact_inter_orth_ne_zero h₀).image R) ?_
      rintro _ ⟨u, ⟨⟨_, hu_o⟩, hu_ne⟩, rfl⟩
      have hpos : 0 < ‖airyFormInclusion u‖ ^ 2 :=
        sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu_ne)
      refine (le_div_iff₀ hpos).mpr ?_
      rw [betaAiryEigenvalue_def, airyEigenvalue_eq_of_basis S r, betaAiryForm_def]
      refine S.le_form_of_orth fun j ↦ ?_
      rw [real_inner_comm]
      exact mem_airyOrthSubspace_iff.mp hu_o j
    exact hle_I₀.trans (le_csSup hbdd_I ⟨h₀, rfl⟩)
  · refine csSup_le (Set.range_nonempty I) ?_
    rintro _ ⟨h, rfl⟩
    exact hI_le h

end ProbabilityTheory
