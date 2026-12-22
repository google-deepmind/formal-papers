module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

/-!
# Godunov's Exact Riemann Numerical Flux and CFL / TVD Finite-Volume Stability

Develops Osher's variational formulation of Godunov's exact Riemann numerical flux `godunovFlux` on
`ℝ`, closed-form formulas for convex and concave quadratic Burgers fluxes, and conservative
finite-volume time-stepping schemes `godunovFVStep` on `ℤ → ℝ` and `godunovPeriodicStep` on
`ZMod N → ℝ`, establishing discrete mass conservation, sharp Courant–Friedrichs–Lewy (CFL)
monotonicity, invariant-interval / discrete maximum principles, Harten total-variation-diminishing
(TVD) stability, and transonic rarefaction and CFL-violation sharpness witnesses.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `godunovFlux`, `godunovFlux_def`, `godunovFlux_of_le`,
  `godunovFlux_of_lt`, `godunovFlux_of_ge`, `godunovFlux_self`, `exists_mem_uIcc_eq_godunovFlux`,
  `godunovFlux_neg`, `godunovFlux_const_mul`, `godunovFlux_add_const`, `godunovFlux_of_monotoneOn`,
  `godunovFlux_of_antitoneOn`, `godunovFlux_mul_left`, `godunovFlux_mono_left`,
  `godunovFlux_anti_right`, `abs_godunovFlux_sub_left_le`, `abs_godunovFlux_sub_right_le`,
  `godunovFlux_sq_eq`, `godunovFlux_convexBurgers_eq`, `godunovFlux_concaveBurgers_eq`,
  `abs_convexBurgers_sub_le`, `abs_concaveBurgers_sub_le`, `lipschitzOnWith_convexBurgers`,
  `lipschitzOnWith_concaveBurgers`, `godunovFVStep`, `godunovFVStep_def`, `godunovFVStep_apply`,
  `godunovFVStep_const`, `godunovPeriodicStep`, `godunovPeriodicStep_def`,
  `godunovPeriodicStep_apply`, `godunovPeriodicStep_const`, `sum_godunovPeriodicStep_eq`,
  `godunovFVStep_mono`, `godunovPeriodicStep_mono`, `godunovFVStep_mem_Icc`,
  `godunovPeriodicStep_mem_Icc`, `abs_godunovPeriodicStep_le`,
  `hasBoundedDiscreteTV_godunovFVStep`, `discreteTotalVariation_godunovFVStep_le`,
  `sum_abs_sub_godunovPeriodicStep_le`, `abs_godunovFVStep_concaveBurgers_le`,
  `abs_godunovPeriodicStep_concaveBurgers_le`,
  `hasBoundedDiscreteTV_godunovFVStep_concaveBurgers`,
  `discreteTotalVariation_godunovFVStep_concaveBurgers_le`,
  `sum_abs_sub_godunovPeriodicStep_concaveBurgers_le`,
  `godunovFlux_concaveBurgers_transonic`, `godunovFlux_concaveBurgers_transonic_ne_endpoint`,
  `godunovPeriodicStep_cfl_counterexample`,
  `godunovPeriodicStep_concaveBurgers_cfl_counterexample`.

## References

* Lukas Einkemmer, Alexander Ostermann, Mirko Residori, *An exponential integrator/WENO
  discretization for sonic-boom simulation on modern computer hardware*, arXiv:2103.06080 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped NNReal

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. General Godunov Numerical Flux -/

section GodunovFlux

/-- **Godunov's exact Riemann numerical flux** (Osher's variational formula) for a scalar physical
flux `f : ℝ → ℝ` across an interface separating left state `uL` and right state `uR`. -/
noncomputable def godunovFlux (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uL ≤ uR then sInf (f '' Set.Icc uL uR) else sSup (f '' Set.Icc uR uL)

/-- Definitional unfolding of `godunovFlux`. -/
theorem godunovFlux_def (f : ℝ → ℝ) (uL uR : ℝ) :
    godunovFlux f uL uR =
      if uL ≤ uR then sInf (f '' Set.Icc uL uR) else sSup (f '' Set.Icc uR uL) := rfl

/-- Ordered branch of `godunovFlux`: for `uL ≤ uR`, equals `sInf (f '' Set.Icc uL uR)`. -/
theorem godunovFlux_of_le (f : ℝ → ℝ) {uL uR : ℝ} (h : uL ≤ uR) :
    godunovFlux f uL uR = sInf (f '' Set.Icc uL uR) := by
  simp only [godunovFlux_def, h, ↓reduceIte]

/-- Reverse-ordered strict branch of `godunovFlux`: when `uR < uL`, `godunovFlux` is
`sSup (f '' Set.Icc uR uL)`. -/
theorem godunovFlux_of_lt (f : ℝ → ℝ) {uL uR : ℝ} (h : uR < uL) :
    godunovFlux f uL uR = sSup (f '' Set.Icc uR uL) := by
  simp only [godunovFlux_def, not_le.mpr h, ↓reduceIte]

/-- Diagonal consistency of `godunovFlux`: `godunovFlux f u u = f u` for every `f` and `u`. -/
@[simp, grind =]
theorem godunovFlux_self (f : ℝ → ℝ) (u : ℝ) : godunovFlux f u u = f u := by
  rw [godunovFlux_of_le f le_rfl, Set.Icc_self, Set.image_singleton, csInf_singleton]

/-- Non-strict reverse-ordered branch of `godunovFlux`: whenever `uR ≤ uL`,
`godunovFlux f uL uR = sSup (f '' Set.Icc uR uL)`. -/
theorem godunovFlux_of_ge (f : ℝ → ℝ) {uL uR : ℝ} (h : uR ≤ uL) :
    godunovFlux f uL uR = sSup (f '' Set.Icc uR uL) := by
  rcases h.lt_or_eq with hlt | rfl
  · exact godunovFlux_of_lt f hlt
  · rw [godunovFlux_self, Set.Icc_self, Set.image_singleton, csSup_singleton]

private lemma bddBelow_image_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    BddBelow (f '' Set.Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddBelow

private lemma bddAbove_image_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    BddAbove (f '' Set.Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddAbove

private lemma exists_mem_Icc_eq_sInf {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = sInf (f '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf).sInf_mem ((Set.nonempty_Icc.mpr hab).image f)

private lemma exists_mem_Icc_eq_sSup {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = sSup (f '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf).sSup_mem ((Set.nonempty_Icc.mpr hab).image f)

/-- Attainment of `godunovFlux`: when `f` is continuous on `Set.uIcc uL uR`, there exists a state
`u ∈ Set.uIcc uL uR` at which `f u = godunovFlux f uL uR`. -/
theorem exists_mem_uIcc_eq_godunovFlux {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : ContinuousOn f (Set.uIcc uL uR)) : ∃ u ∈ Set.uIcc uL uR, f u = godunovFlux f uL uR := by
  by_cases h : uL ≤ uR
  · rw [Set.uIcc_of_le h] at hf ⊢; rw [godunovFlux_of_le f h]; exact exists_mem_Icc_eq_sInf h hf
  · have hlt : uR < uL := not_le.mp h
    rw [Set.uIcc_of_ge hlt.le] at hf ⊢; rw [godunovFlux_of_lt f hlt]
    exact exists_mem_Icc_eq_sSup hlt.le hf

private lemma godunovFlux_comp_monotone {f φ : ℝ → ℝ} {uL uR : ℝ} (hφ : Monotone φ)
    (hf : ContinuousOn f (Set.uIcc uL uR)) :
    godunovFlux (fun u ↦ φ (f u)) uL uR = φ (godunovFlux f uL uR) := by
  by_cases h : uL ≤ uR
  · rw [Set.uIcc_of_le h] at hf; rw [godunovFlux_of_le _ h, godunovFlux_of_le f h]
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_eq_sInf h hf
    refine IsLeast.csInf_eq ⟨⟨x₀, hx₀, by dsimp only; rw [hfx₀]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hφ (csInf_le (bddBelow_image_Icc hf) ⟨x, hx, rfl⟩)
  · have hlt : uR < uL := not_le.mp h
    rw [Set.uIcc_of_ge hlt.le] at hf; rw [godunovFlux_of_lt _ hlt, godunovFlux_of_lt f hlt]
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_eq_sSup hlt.le hf
    refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀, by dsimp only; rw [hfx₀]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hφ (le_csSup (bddAbove_image_Icc hf) ⟨x, hx, rfl⟩)

/-- Negation duality of `godunovFlux`: for `f` continuous on `Set.uIcc uL uR`,
`godunovFlux (fun u ↦ -f u) uL uR = -godunovFlux f uR uL`. -/
theorem godunovFlux_neg {f : ℝ → ℝ} {uL uR : ℝ} (hf : ContinuousOn f (Set.uIcc uL uR)) :
    godunovFlux (fun u ↦ -f u) uL uR = -godunovFlux f uR uL := by
  rcases lt_trichotomy uL uR with hlt | rfl | hgt
  · rw [Set.uIcc_of_le hlt.le] at hf; rw [godunovFlux_of_le _ hlt.le, godunovFlux_of_lt f hlt]
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_eq_sSup hlt.le hf
    refine IsLeast.csInf_eq ⟨⟨x₀, hx₀, by dsimp only; rw [hfx₀]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (le_csSup (bddAbove_image_Icc hf) ⟨x, hx, rfl⟩)
  · simp
  · rw [Set.uIcc_of_ge hgt.le] at hf; rw [godunovFlux_of_lt _ hgt, godunovFlux_of_le f hgt.le]
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_eq_sInf hgt.le hf
    refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀, by dsimp only; rw [hfx₀]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (csInf_le (bddBelow_image_Icc hf) ⟨x, hx, rfl⟩)

/-- Nonnegative scalar homogeneity of `godunovFlux` for `f` continuous on `Set.uIcc uL uR`. -/
theorem godunovFlux_const_mul {f : ℝ → ℝ} {c uL uR : ℝ} (hc : 0 ≤ c)
    (hf : ContinuousOn f (Set.uIcc uL uR)) :
    godunovFlux (fun u ↦ c * f u) uL uR = c * godunovFlux f uL uR :=
  godunovFlux_comp_monotone (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc) hf

/-- Constant-shift equivariance of `godunovFlux` for `f` continuous on `Set.uIcc uL uR`. -/
theorem godunovFlux_add_const {f : ℝ → ℝ} (c : ℝ) {uL uR : ℝ}
    (hf : ContinuousOn f (Set.uIcc uL uR)) :
    godunovFlux (fun u ↦ f u + c) uL uR = godunovFlux f uL uR + c :=
  godunovFlux_comp_monotone (φ := fun y ↦ y + c) (fun _ _ hxy ↦ by linarith) hf

/-- Upwind right-going reduction: if `f` is monotone nondecreasing on `Set.uIcc uL uR`, then
`godunovFlux f uL uR = f uL`. -/
theorem godunovFlux_of_monotoneOn {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : MonotoneOn f (Set.uIcc uL uR)) : godunovFlux f uL uR = f uL := by
  by_cases h : uL ≤ uR
  · rw [Set.uIcc_of_le h] at hf; rw [godunovFlux_of_le f h]
    refine IsLeast.csInf_eq ⟨⟨uL, Set.left_mem_Icc.mpr h, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hf (Set.left_mem_Icc.mpr h) hx hx.1
  · have hlt : uR < uL := not_le.mp h
    rw [Set.uIcc_of_ge hlt.le] at hf; rw [godunovFlux_of_lt f hlt]
    refine IsGreatest.csSup_eq ⟨⟨uL, Set.right_mem_Icc.mpr hlt.le, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hf hx (Set.right_mem_Icc.mpr hlt.le) hx.2

/-- Upwind left-going reduction: if `f` is antitone nonincreasing on `Set.uIcc uL uR`, then
`godunovFlux f uL uR = f uR`. -/
theorem godunovFlux_of_antitoneOn {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : AntitoneOn f (Set.uIcc uL uR)) : godunovFlux f uL uR = f uR := by
  by_cases h : uL ≤ uR
  · rw [Set.uIcc_of_le h] at hf; rw [godunovFlux_of_le f h]
    refine IsLeast.csInf_eq ⟨⟨uR, Set.right_mem_Icc.mpr h, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hf hx (Set.right_mem_Icc.mpr h) hx.2
  · have hlt : uR < uL := not_le.mp h
    rw [Set.uIcc_of_ge hlt.le] at hf; rw [godunovFlux_of_lt f hlt]
    refine IsGreatest.csSup_eq ⟨⟨uR, Set.left_mem_Icc.mpr hlt.le, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hf (Set.left_mem_Icc.mpr hlt.le) hx hx.1

/-- Linear advection reduction: for `f(u) = a * u`, `godunovFlux` coincides with the standard
first-order upwind flux `max a 0 * uL + min a 0 * uR`. -/
theorem godunovFlux_mul_left (a uL uR : ℝ) :
    godunovFlux (fun u ↦ a * u) uL uR = max a 0 * uL + min a 0 * uR := by
  rcases le_total 0 a with ha | ha
  · rw [godunovFlux_of_monotoneOn (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy ha),
      max_eq_left ha, min_eq_right ha, zero_mul, add_zero]
  · rw [godunovFlux_of_antitoneOn (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonpos_left hxy ha),
      max_eq_right ha, min_eq_left ha, zero_mul, zero_add]

/-- Monotonicity of `godunovFlux` in its first (left) argument `uL`. -/
theorem godunovFlux_mono_left {f : ℝ → ℝ} {uL₁ uL₂ uR : ℝ} (h : uL₁ ≤ uL₂)
    (hf : ContinuousOn f (Set.Icc (min uL₁ uR) (max uL₂ uR))) :
    godunovFlux f uL₁ uR ≤ godunovFlux f uL₂ uR := by
  by_cases h2 : uL₂ ≤ uR
  · have h1 : uL₁ ≤ uR := h.trans h2
    have hf1 := hf.mono (Set.Icc_subset_Icc (min_le_left _ _) (le_max_right _ _))
    rw [godunovFlux_of_le f h1, godunovFlux_of_le f h2]
    exact csInf_le_csInf (bddBelow_image_Icc hf1) ((Set.nonempty_Icc.mpr h2).image f)
      (Set.image_mono (Set.Icc_subset_Icc_left h))
  · have h2' : uR < uL₂ := not_le.mp h2
    have hf2 := hf.mono (Set.Icc_subset_Icc (min_le_right _ _) (le_max_left _ _))
    by_cases h1 : uL₁ ≤ uR
    · have hf1 := hf.mono (Set.Icc_subset_Icc (min_le_left _ _) (le_max_right _ _))
      rw [godunovFlux_of_le f h1, godunovFlux_of_lt f h2']
      exact (csInf_le (bddBelow_image_Icc hf1) ⟨uR, Set.right_mem_Icc.mpr h1, rfl⟩).trans
        (le_csSup (bddAbove_image_Icc hf2) ⟨uR, Set.left_mem_Icc.mpr h2'.le, rfl⟩)
    · have h1' : uR < uL₁ := not_le.mp h1
      rw [godunovFlux_of_lt f h1', godunovFlux_of_lt f h2']
      exact csSup_le_csSup (bddAbove_image_Icc hf2) ((Set.nonempty_Icc.mpr h1'.le).image f)
        (Set.image_mono (Set.Icc_subset_Icc_right h))

/-- Antitonicity of `godunovFlux` in its second (right) argument `uR`. -/
theorem godunovFlux_anti_right {f : ℝ → ℝ} {uL uR₁ uR₂ : ℝ} (h : uR₁ ≤ uR₂)
    (hf : ContinuousOn f (Set.Icc (min uL uR₁) (max uL uR₂))) :
    godunovFlux f uL uR₂ ≤ godunovFlux f uL uR₁ := by
  have hsub₁ : Set.uIcc uR₁ uL ⊆ Set.Icc (min uL uR₁) (max uL uR₂) :=
    Set.Icc_subset_Icc (by simp [min_comm]) (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have hsub₂ : Set.uIcc uR₂ uL ⊆ Set.Icc (min uL uR₁) (max uL uR₂) :=
    Set.Icc_subset_Icc (le_min ((min_le_right uL uR₁).trans h) (min_le_left _ _))
      (by simp [max_comm])
  have hneg : ContinuousOn (fun u ↦ -f u) (Set.Icc (min uR₁ uL) (max uR₂ uL)) := by
    rw [min_comm uR₁ uL, max_comm uR₂ uL]; exact hf.neg
  have hmono := godunovFlux_mono_left h hneg
  rw [godunovFlux_neg (hf.mono hsub₁), godunovFlux_neg (hf.mono hsub₂)] at hmono
  linarith

private lemma real_lipschitzOnWith_le {f : ℝ → ℝ} {K : ℝ≥0} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ (K : ℝ) * |x - y| := by
  simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy

private lemma godunovFlux_sub_left_le_of_le {f : ℝ → ℝ} {K : ℝ≥0} {a b uL₁ uL₂ uR : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (huL₁ : uL₁ ∈ Set.Icc a b)
    (huL₂ : uL₂ ∈ Set.Icc a b) (huR : uR ∈ Set.Icc a b) (hle : uL₁ ≤ uL₂) :
    godunovFlux f uL₂ uR - godunovFlux f uL₁ uR ≤ (K : ℝ) * (uL₂ - uL₁) := by
  have hcont := hf.continuousOn
  by_cases h2 : uL₂ ≤ uR
  · have h1 : uL₁ ≤ uR := hle.trans h2
    have hsub1 : Set.Icc uL₁ uR ⊆ Set.Icc a b := Set.Icc_subset_Icc huL₁.1 huR.2
    obtain ⟨x₁, hx₁, hfx₁⟩ := exists_mem_Icc_eq_sInf h1 (hcont.mono hsub1)
    set y := max x₁ uL₂
    have hy_Icc : y ∈ Set.Icc uL₂ uR := ⟨le_max_right _ _, max_le hx₁.2 h2⟩
    have hy_ab : y ∈ Set.Icc a b := ⟨huL₂.1.trans hy_Icc.1, hy_Icc.2.trans huR.2⟩
    have hg₂ : godunovFlux f uL₂ uR ≤ f y := by
      rw [godunovFlux_of_le f h2]
      exact csInf_le (bddBelow_image_Icc (hcont.mono (Set.Icc_subset_Icc huL₂.1 huR.2)))
        ⟨y, hy_Icc, rfl⟩
    have hyx : y - x₁ ≤ uL₂ - uL₁ := by
      dsimp only [y]
      rcases le_total x₁ uL₂ with h | h
      · rw [max_eq_right h]; linarith [hx₁.1]
      · rw [max_eq_left h]; linarith
    rw [godunovFlux_of_le f h1, ← hfx₁]
    calc godunovFlux f uL₂ uR - f x₁
      _ ≤ |f y - f x₁| := (sub_le_sub_right hg₂ _).trans (le_abs_self _)
      _ ≤ (K : ℝ) * |y - x₁| := real_lipschitzOnWith_le hf hy_ab (hsub1 hx₁)
      _ = (K : ℝ) * (y - x₁) := by rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
      _ ≤ (K : ℝ) * (uL₂ - uL₁) := mul_le_mul_of_nonneg_left hyx K.coe_nonneg
  · have h2' : uR < uL₂ := not_le.mp h2
    have hsub2 : Set.Icc uR uL₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc huR.1 huL₂.2
    obtain ⟨x₂, hx₂, hfx₂⟩ := exists_mem_Icc_eq_sSup h2'.le (hcont.mono hsub2)
    by_cases h1 : uL₁ ≤ uR
    · have hsub1 : Set.Icc uL₁ uR ⊆ Set.Icc a b := Set.Icc_subset_Icc huL₁.1 huR.2
      obtain ⟨x₁, hx₁, hfx₁⟩ := exists_mem_Icc_eq_sInf h1 (hcont.mono hsub1)
      rw [godunovFlux_of_le f h1, godunovFlux_of_lt f h2', ← hfx₁, ← hfx₂]
      calc f x₂ - f x₁
        _ ≤ |f x₂ - f x₁| := le_abs_self _
        _ ≤ (K : ℝ) * |x₂ - x₁| := real_lipschitzOnWith_le hf (hsub2 hx₂) (hsub1 hx₁)
        _ = (K : ℝ) * (x₂ - x₁) := by rw [abs_of_nonneg (sub_nonneg.mpr (hx₁.2.trans hx₂.1))]
        _ ≤ (K : ℝ) * (uL₂ - uL₁) :=
            mul_le_mul_of_nonneg_left (by linarith [hx₁.1, hx₂.2]) K.coe_nonneg
    · have h1' : uR < uL₁ := not_le.mp h1
      set y := min x₂ uL₁
      have hy_Icc : y ∈ Set.Icc uR uL₁ := ⟨le_min hx₂.1 h1'.le, min_le_right _ _⟩
      have hy_ab : y ∈ Set.Icc a b := ⟨huR.1.trans hy_Icc.1, hy_Icc.2.trans huL₁.2⟩
      have hg₁ : f y ≤ godunovFlux f uL₁ uR := by
        rw [godunovFlux_of_lt f h1']
        exact le_csSup (bddAbove_image_Icc (hcont.mono (Set.Icc_subset_Icc huR.1 huL₁.2)))
          ⟨y, hy_Icc, rfl⟩
      have hxy : x₂ - y ≤ uL₂ - uL₁ := by
        dsimp only [y]
        rcases le_total x₂ uL₁ with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith [hx₂.2]
      rw [godunovFlux_of_lt f h2', ← hfx₂]
      calc f x₂ - godunovFlux f uL₁ uR
        _ ≤ |f x₂ - f y| := (sub_le_sub_left hg₁ _).trans (le_abs_self _)
        _ ≤ (K : ℝ) * |x₂ - y| := real_lipschitzOnWith_le hf (hsub2 hx₂) hy_ab
        _ = (K : ℝ) * (x₂ - y) := by rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        _ ≤ (K : ℝ) * (uL₂ - uL₁) := mul_le_mul_of_nonneg_left hxy K.coe_nonneg

/-- Lipschitz continuity of `godunovFlux` in its first (left) argument on `Set.Icc a b`. -/
theorem abs_godunovFlux_sub_left_le {f : ℝ → ℝ} {K : ℝ≥0} {a b uL₁ uL₂ uR : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (huL₁ : uL₁ ∈ Set.Icc a b)
    (huL₂ : uL₂ ∈ Set.Icc a b) (huR : uR ∈ Set.Icc a b) :
    |godunovFlux f uL₁ uR - godunovFlux f uL₂ uR| ≤ (K : ℝ) * |uL₁ - uL₂| := by
  rcases le_total uL₁ uL₂ with hle | hle
  · have hmono := godunovFlux_mono_left hle (hf.continuousOn.mono
      (Set.Icc_subset_Icc (le_min huL₁.1 huR.1) (max_le huL₂.2 huR.2)))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_sub_comm uL₁ uL₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact godunovFlux_sub_left_le_of_le hf huL₁ huL₂ huR hle
  · have hmono := godunovFlux_mono_left hle (hf.continuousOn.mono
      (Set.Icc_subset_Icc (le_min huL₂.1 huR.1) (max_le huL₁.2 huR.2)))
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact godunovFlux_sub_left_le_of_le hf huL₂ huL₁ huR hle

/-- Lipschitz continuity of `godunovFlux` in its second (right) argument on `Set.Icc a b`. -/
theorem abs_godunovFlux_sub_right_le {f : ℝ → ℝ} {K : ℝ≥0} {a b uL uR₁ uR₂ : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (huL : uL ∈ Set.Icc a b)
    (huR₁ : uR₁ ∈ Set.Icc a b) (huR₂ : uR₂ ∈ Set.Icc a b) :
    |godunovFlux f uL uR₁ - godunovFlux f uL uR₂| ≤ (K : ℝ) * |uR₁ - uR₂| := by
  have hf_neg : LipschitzOnWith K (fun u ↦ -f u) (Set.Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using real_lipschitzOnWith_le hf hx hy
  have hleft := abs_godunovFlux_sub_left_le hf_neg huR₁ huR₂ huL
  rw [godunovFlux_neg (hf.continuousOn.mono (Set.uIcc_subset_Icc huR₁ huL)),
    godunovFlux_neg (hf.continuousOn.mono (Set.uIcc_subset_Icc huR₂ huL))] at hleft
  simpa only [neg_sub_neg, abs_sub_comm (godunovFlux f uL uR₂)] using hleft

end GodunovFlux

/-! ### 2. Exact Closed-Form Convex and Concave Quadratic Burgers Fluxes -/

section QuadraticBurgers

/-- Closed-form Godunov numerical flux for the unit quadratic `u ↦ u ^ 2`:
`godunovFlux (fun u ↦ u ^ 2) uL uR = max (max uL 0 ^ 2) (min uR 0 ^ 2)`. -/
theorem godunovFlux_sq_eq (uL uR : ℝ) :
    godunovFlux (fun u ↦ u ^ 2) uL uR = max (max uL 0 ^ 2) (min uR 0 ^ 2) := by
  by_cases huL : 0 ≤ uL
  · by_cases huR : 0 ≤ uR
    · have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 2) (Set.uIcc uL uR) := fun x hx y _ hxy ↦ by
        have hx0 : 0 ≤ x := (le_min huL huR).trans hx.1; nlinarith
      rw [godunovFlux_of_monotoneOn hmono, max_eq_left huL, min_eq_right huR]
      simp [sq_nonneg uL]
    · have huR' : uR < 0 := not_le.mp huR
      have hlt : uR < uL := huR'.trans_le huL
      rw [godunovFlux_of_lt _ hlt, max_eq_left huL, min_eq_left huR'.le]
      refine IsGreatest.csSup_eq ⟨?_, ?_⟩
      · rcases le_total (uL ^ 2) (uR ^ 2) with hsq | hsq
        · exact ⟨uR, Set.left_mem_Icc.mpr hlt.le, (max_eq_right hsq).symm⟩
        · exact ⟨uL, Set.right_mem_Icc.mpr hlt.le, (max_eq_left hsq).symm⟩
      · rintro _ ⟨x, hx, rfl⟩
        rcases le_total x 0 with hx0 | hx0
        · exact (show x ^ 2 ≤ uR ^ 2 by nlinarith [hx.1]).trans (le_max_right _ _)
        · exact (show x ^ 2 ≤ uL ^ 2 by nlinarith [hx.2]).trans (le_max_left _ _)
  · have huL' : uL < 0 := not_le.mp huL
    by_cases huR : uR ≤ 0
    · have hanti : AntitoneOn (fun u : ℝ ↦ u ^ 2) (Set.uIcc uL uR) := fun x _ y hy hxy ↦ by
        have hy0 : y ≤ 0 := hy.2.trans (max_le huL'.le huR); nlinarith
      rw [godunovFlux_of_antitoneOn hanti, max_eq_right huL'.le, min_eq_left huR]
      simp [sq_nonneg uR]
    · have huR' : 0 < uR := not_le.mp huR
      rw [godunovFlux_of_le _ (huL'.le.trans huR'.le), max_eq_right huL'.le, min_eq_right huR'.le]
      have hleast : IsLeast ((fun u : ℝ ↦ u ^ 2) '' Set.Icc uL uR) 0 :=
        ⟨⟨0, ⟨huL'.le, huR'.le⟩, by norm_num⟩, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg x⟩
      simpa using hleast.csInf_eq

/-- Exact closed-form Godunov numerical flux for convex quadratic Burgers `f(u) = (c / 2) * u ^ 2`
with `0 ≤ c`. -/
theorem godunovFlux_convexBurgers_eq {c : ℝ} (hc : 0 ≤ c) (uL uR : ℝ) :
    godunovFlux (fun u ↦ (c / 2) * u ^ 2) uL uR =
      (c / 2) * max (max uL 0 ^ 2) (min uR 0 ^ 2) := by
  rw [godunovFlux_const_mul (div_nonneg hc zero_le_two) (continuous_pow 2).continuousOn,
    godunovFlux_sq_eq]

/-- Exact closed-form Godunov numerical flux for concave quadratic Burgers
`f(u) = -(B / 2) * u ^ 2` with `0 ≤ B` (corresponding to `∂_σ V + ∂_θ (-(B / 2) * V ^ 2) = 0`). -/
theorem godunovFlux_concaveBurgers_eq {B : ℝ} (hB : 0 ≤ B) (uL uR : ℝ) :
    godunovFlux (fun u ↦ -(B / 2) * u ^ 2) uL uR =
      -(B / 2) * max (min uL 0 ^ 2) (max uR 0 ^ 2) := by
  have hEq : (fun u : ℝ ↦ -(B / 2) * u ^ 2) = fun u : ℝ ↦ -((B / 2) * u ^ 2) := by ext u; ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (B / 2) * u ^ 2) (Set.uIcc uL uR) := by fun_prop
  rw [hEq, godunovFlux_neg hcont, godunovFlux_convexBurgers_eq hB uR uL, max_comm, neg_mul]

/-- Pointwise Lipschitz bound for convex quadratic Burgers `(c / 2) * u ^ 2` (`0 ≤ c`) on `[-M, M]`
with Lipschitz constant `c * M`. -/
theorem abs_convexBurgers_sub_le {c M u v : ℝ} (hc : 0 ≤ c) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |(c / 2) * u ^ 2 - (c / 2) * v ^ 2| ≤ (c * M) * |u - v| := by
  rw [show (c / 2) * u ^ 2 - (c / 2) * v ^ 2 = (c / 2) * (u + v) * (u - v) by ring,
    abs_mul, abs_mul, abs_of_nonneg (div_nonneg hc zero_le_two)]
  have huv : |u + v| ≤ 2 * M := (abs_add_le u v).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv (div_nonneg hc zero_le_two)) (abs_nonneg _)).trans_eq (by ring)

/-- Pointwise Lipschitz bound for concave quadratic Burgers `-(B / 2) * u ^ 2` (`0 ≤ B`) on
`[-M, M]` with Lipschitz constant `B * M`. -/
theorem abs_concaveBurgers_sub_le {B M u v : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |-(B / 2) * u ^ 2 - -(B / 2) * v ^ 2| ≤ (B * M) * |u - v| := by
  rw [show -(B / 2) * u ^ 2 - -(B / 2) * v ^ 2 = -((B / 2) * u ^ 2 - (B / 2) * v ^ 2) by ring,
    abs_neg]
  exact abs_convexBurgers_sub_le hB hu hv

/-- `LipschitzOnWith` bound on `Set.Icc (-M) M` (`0 ≤ M`) for convex quadratic Burgers
`u ↦ (c / 2) * u ^ 2` (`0 ≤ c`) with Lipschitz constant `(c * M).toNNReal`. -/
theorem lipschitzOnWith_convexBurgers {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) :
    LipschitzOnWith (c * M).toNNReal (fun u ↦ (c / 2) * u ^ 2) (Set.Icc (-M) M) :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (c * M) (mul_nonneg hc hM)]
    exact abs_convexBurgers_sub_le hc (abs_le.mpr hu) (abs_le.mpr hv)

/-- `LipschitzOnWith` bound on `Set.Icc (-M) M` (`0 ≤ M`) for concave quadratic Burgers
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`) with Lipschitz constant `(B * M).toNNReal`. -/
theorem lipschitzOnWith_concaveBurgers {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    LipschitzOnWith (B * M).toNNReal (fun u ↦ -(B / 2) * u ^ 2) (Set.Icc (-M) M) :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (B * M) (mul_nonneg hB hM)]
    exact abs_concaveBurgers_sub_le hB (abs_le.mpr hu) (abs_le.mpr hv)

end QuadraticBurgers

/-! ### 3. Conservative Godunov Finite-Volume Steps (`ℤ → ℝ` and Periodic `ZMod N → ℝ`) -/

section ConservativeSteps

/-- Explicit one-step conservative Godunov finite-volume update on `ℤ → ℝ` with time step `dt`,
mesh spacing `dx`, and physical flux `f`. -/
noncomputable def godunovFVStep (f : ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  conservativeFVStep (dt / dx) (godunovFlux f) u

/-- Definitional unfolding of `godunovFVStep` in terms of `conservativeFVStep`. -/
theorem godunovFVStep_def (f : ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) :
    godunovFVStep f dt dx u = conservativeFVStep (dt / dx) (godunovFlux f) u := rfl

/-- Pointwise evaluation of `godunovFVStep` at cell `j : ℤ`. -/
@[simp, grind =]
theorem godunovFVStep_apply (f : ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    godunovFVStep f dt dx u j =
      u j - (dt / dx) * (godunovFlux f (u j) (u (j + 1)) - godunovFlux f (u (j - 1)) (u j)) := by
  rw [godunovFVStep_def, conservativeFVStep_apply]

/-- Constant-state preservation for `godunovFVStep` on `ℤ → ℝ`. -/
@[simp]
theorem godunovFVStep_const (f : ℝ → ℝ) (dt dx c : ℝ) :
    godunovFVStep f dt dx (fun _ : ℤ ↦ c) = fun _ ↦ c := by ext j; simp

/-- Explicit one-step periodic conservative Godunov finite-volume update on `ZMod N → ℝ`
with time step `dt`, mesh spacing `dx`, and physical flux `f`. -/
noncomputable def godunovPeriodicStep {N : ℕ} (f : ℝ → ℝ) (dt dx : ℝ)
    (u : ZMod N → ℝ) (k : ZMod N) : ℝ :=
  u k - (dt / dx) * (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k))

/-- Definitional unfolding of `godunovPeriodicStep`. -/
theorem godunovPeriodicStep_def {N : ℕ} (f : ℝ → ℝ) (dt dx : ℝ) (u : ZMod N → ℝ) :
    godunovPeriodicStep f dt dx u =
      fun k ↦ u k - (dt / dx) *
        (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k)) := rfl

/-- Pointwise evaluation of `godunovPeriodicStep` at cell `k : ZMod N`. -/
@[simp, grind =]
theorem godunovPeriodicStep_apply {N : ℕ} (f : ℝ → ℝ) (dt dx : ℝ)
    (u : ZMod N → ℝ) (k : ZMod N) :
    godunovPeriodicStep f dt dx u k =
      u k - (dt / dx) * (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k)) := rfl

/-- Constant-state preservation for `godunovPeriodicStep` on `ZMod N → ℝ`. -/
@[simp]
theorem godunovPeriodicStep_const {N : ℕ} (f : ℝ → ℝ) (dt dx c : ℝ) :
    godunovPeriodicStep f dt dx (fun _ : ZMod N ↦ c) = fun _ ↦ c := by ext k; simp

/-- **Exact Discrete Mass Conservation on `ZMod N`**: summing `godunovPeriodicStep f dt dx u` over
all `N` periodic cells preserves `∑ k : ZMod N, u k` identically. -/
theorem sum_godunovPeriodicStep_eq {N : ℕ} [NeZero N] (f : ℝ → ℝ) (dt dx : ℝ) (u : ZMod N → ℝ) :
    ∑ k : ZMod N, godunovPeriodicStep f dt dx u k = ∑ k : ZMod N, u k := by
  let F : ZMod N → ℝ := fun k ↦ godunovFlux f (u k) (u (k + 1))
  have hcell : ∀ k : ZMod N,
      godunovPeriodicStep f dt dx u k = u k - (dt / dx) * (F k - F (k - 1)) := fun k ↦ by
    rw [godunovPeriodicStep_apply]; dsimp only [F]; rw [sub_add_cancel]
  have hshift : ∑ k : ZMod N, F (k - 1) = ∑ k : ZMod N, F k :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) F
  simp_rw [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hshift, sub_self, mul_zero, sub_zero]

/-! #### Three-Point Monotonicity and Harten Incremental Decomposition -/

private lemma godunovFlux_right_jump_le_of_le_wR {f : ℝ → ℝ} {a b x y wR p : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hy : y ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b)
    (hxy : x ≤ y) (hyR : y ≤ wR) (hp_min : ∀ z ∈ Set.Icc x y, f p ≤ f z) :
    godunovFlux f y wR - godunovFlux f x wR ≤ f y - f p := by
  have hxR : x ≤ wR := hxy.trans hyR
  have hcont_yR := hcont.mono (Set.Icc_subset_Icc hy.1 hwR.2)
  rw [godunovFlux_of_le f hxR, godunovFlux_of_le f hyR]
  have hy_ub : sInf (f '' Set.Icc y wR) ≤ f y :=
    csInf_le (bddBelow_image_Icc hcont_yR) ⟨y, Set.left_mem_Icc.mpr hyR, rfl⟩
  have hx_lb : min (f p) (sInf (f '' Set.Icc y wR)) ≤ sInf (f '' Set.Icc x wR) := by
    refine le_csInf ((Set.nonempty_Icc.mpr hxR).image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzy : z ≤ y
    · exact (min_le_left _ _).trans (hp_min z ⟨hz.1, hzy⟩)
    · exact (min_le_right _ _).trans
        (csInf_le (bddBelow_image_Icc hcont_yR) ⟨z, ⟨(not_le.mp hzy).le, hz.2⟩, rfl⟩)
  have hfy : f p ≤ f y := hp_min y ⟨hxy, le_rfl⟩
  rcases le_total (f p) (sInf (f '' Set.Icc y wR)) with hmin | hmin
  · rw [min_eq_left hmin] at hx_lb; linarith
  · rw [min_eq_right hmin] at hx_lb; linarith

private lemma godunovFlux_right_jump_le_of_wR_le {f : ℝ → ℝ} {a b x y wR q : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b)
    (hxy : x ≤ y) (hRx : wR ≤ x) (hq_max : ∀ z ∈ Set.Icc x y, f z ≤ f q) :
    godunovFlux f y wR - godunovFlux f x wR ≤ f q - f x := by
  have hRy : wR ≤ y := hRx.trans hxy
  have hcont_Rx := hcont.mono (Set.Icc_subset_Icc hwR.1 hx.2)
  rw [godunovFlux_of_ge f hRx, godunovFlux_of_ge f hRy]
  have hx_lb : f x ≤ sSup (f '' Set.Icc wR x) :=
    le_csSup (bddAbove_image_Icc hcont_Rx) ⟨x, Set.right_mem_Icc.mpr hRx, rfl⟩
  have hy_ub : sSup (f '' Set.Icc wR y) ≤ max (sSup (f '' Set.Icc wR x)) (f q) := by
    refine csSup_le ((Set.nonempty_Icc.mpr hRy).image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzx : z ≤ x
    · exact (le_csSup (bddAbove_image_Icc hcont_Rx) ⟨z, ⟨hz.1, hzx⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hq_max z ⟨(not_le.mp hzx).le, hz.2⟩).trans (le_max_right _ _)
  have hfx : f x ≤ f q := hq_max x ⟨le_rfl, hxy⟩
  rcases le_total (sSup (f '' Set.Icc wR x)) (f q) with hmax | hmax
  · rw [max_eq_right hmax] at hy_ub; linarith
  · rw [max_eq_left hmax] at hy_ub; linarith

private lemma godunovFlux_left_jump_le_of_wL_le {f : ℝ → ℝ} {a b x y wL p : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hwL : wL ∈ Set.Icc a b) (hxy : x ≤ y) (hLx : wL ≤ x)
    (hp_min : ∀ z ∈ Set.Icc x y, f p ≤ f z) :
    godunovFlux f wL x - godunovFlux f wL y ≤ f x - f p := by
  have h1 := godunovFlux_right_jump_le_of_wR_le (f := fun u ↦ -f u) hcont.neg hx hwL hxy hLx
    (q := p) (fun z hz ↦ neg_le_neg (hp_min z hz))
  rw [godunovFlux_neg (hcont.mono (Set.uIcc_subset_Icc hy hwL)),
    godunovFlux_neg (hcont.mono (Set.uIcc_subset_Icc hx hwL))] at h1
  linarith

private lemma godunovFlux_left_jump_le_of_le_wL {f : ℝ → ℝ} {a b x y wL q : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hwL : wL ∈ Set.Icc a b) (hxy : x ≤ y) (hyL : y ≤ wL)
    (hq_max : ∀ z ∈ Set.Icc x y, f z ≤ f q) :
    godunovFlux f wL x - godunovFlux f wL y ≤ f q - f y := by
  have h1 := godunovFlux_right_jump_le_of_le_wR (f := fun u ↦ -f u) hcont.neg hy hwL hxy hyL
    (p := q) (fun z hz ↦ neg_le_neg (hq_max z hz))
  rw [godunovFlux_neg (hcont.mono (Set.uIcc_subset_Icc hy hwL)),
    godunovFlux_neg (hcont.mono (Set.uIcc_subset_Icc hx hwL))] at h1
  linarith

private lemma godunovFlux_mid_diff_le_pure {f : ℝ → ℝ} {K : ℝ≥0} {a b wL wR x y : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hwL : wL ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y)
    (hR : y ≤ wR ∨ wR ≤ x) (hL : wL ≤ x ∨ y ≤ wL) :
    (godunovFlux f y wR - godunovFlux f x wR) + (godunovFlux f wL x - godunovFlux f wL y) ≤
      (K : ℝ) * (y - x) := by
  have hcont := hf.continuousOn
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  obtain ⟨p, hp, hfp⟩ := exists_mem_Icc_eq_sInf hxy (hcont.mono hsub)
  obtain ⟨q, hq, hfq⟩ := exists_mem_Icc_eq_sSup hxy (hcont.mono hsub)
  have hp_min : ∀ z ∈ Set.Icc x y, f p ≤ f z := fun z hz ↦ by
    rw [hfp]; exact csInf_le (bddBelow_image_Icc (hcont.mono hsub)) ⟨z, hz, rfl⟩
  have hq_max : ∀ z ∈ Set.Icc x y, f z ≤ f q := fun z hz ↦ by
    rw [hfq]; exact le_csSup (bddAbove_image_Icc (hcont.mono hsub)) ⟨z, hz, rfl⟩
  have hqp_lip : f q - f p ≤ (K : ℝ) * (y - x) :=
    (le_abs_self _).trans ((real_lipschitzOnWith_le hf (hsub hq) (hsub hp)).trans
      (mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) K.coe_nonneg))
  rcases hR with hyR | hRx <;> rcases hL with hLx | hyL
  · have h1 := godunovFlux_right_jump_le_of_le_wR hcont hy hwR hxy hyR hp_min
    have h2 := godunovFlux_left_jump_le_of_wL_le hcont hx hy hwL hxy hLx hp_min
    have hlip_y : f y - f p ≤ (K : ℝ) * (y - p) :=
      (le_abs_self _).trans ((real_lipschitzOnWith_le hf hy (hsub hp)).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]))
    have hlip_x : f x - f p ≤ (K : ℝ) * (p - x) :=
      (le_abs_self _).trans ((real_lipschitzOnWith_le hf hx (hsub hp)).trans_eq
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.1)]))
    linarith [show (K : ℝ) * (y - p) + (K : ℝ) * (p - x) = (K : ℝ) * (y - x) by ring]
  · linarith [godunovFlux_right_jump_le_of_le_wR hcont hy hwR hxy hyR hp_min,
      godunovFlux_left_jump_le_of_le_wL hcont hx hy hwL hxy hyL hq_max]
  · linarith [godunovFlux_right_jump_le_of_wR_le hcont hx hwR hxy hRx hq_max,
      godunovFlux_left_jump_le_of_wL_le hcont hx hy hwL hxy hLx hp_min]
  · have h1 := godunovFlux_right_jump_le_of_wR_le hcont hx hwR hxy hRx hq_max
    have h2 := godunovFlux_left_jump_le_of_le_wL hcont hx hy hwL hxy hyL hq_max
    have hlip_x : f q - f x ≤ (K : ℝ) * (q - x) :=
      (le_abs_self _).trans ((real_lipschitzOnWith_le hf (hsub hq) hx).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]))
    have hlip_y : f q - f y ≤ (K : ℝ) * (y - q) :=
      (le_abs_self _).trans ((real_lipschitzOnWith_le hf (hsub hq) hy).trans_eq
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq.2)]))
    linarith [show (K : ℝ) * (q - x) + (K : ℝ) * (y - q) = (K : ℝ) * (y - x) by ring]

private lemma godunovFlux_mid_diff_le_of_wR {f : ℝ → ℝ} {K : ℝ≥0} {a b wL wR x y : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hwL : wL ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) (hR : y ≤ wR ∨ wR ≤ x) :
    (godunovFlux f y wR - godunovFlux f x wR) + (godunovFlux f wL x - godunovFlux f wL y) ≤
      (K : ℝ) * (y - x) := by
  set z := min (max x wL) y
  have hxz : x ≤ z := le_min (le_max_left x wL) hxy
  have hzy : z ≤ y := min_le_right _ _
  have hz : z ∈ Set.Icc a b := ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  have hL₁ : wL ≤ x ∨ z ≤ wL := by
    rcases le_total wL x with h | h
    · exact Or.inl h
    · exact Or.inr (by dsimp only [z]; rw [max_eq_right h]; exact min_le_left _ _)
  have hL₂ : wL ≤ z ∨ y ≤ wL := by
    rcases le_total y wL with h | h
    · exact Or.inr h
    · exact Or.inl (by dsimp only [z]; exact le_min (le_max_right _ _) h)
  linarith [godunovFlux_mid_diff_le_pure hf hwL hwR hx hz hxz (hR.imp_left hzy.trans) hL₁,
    godunovFlux_mid_diff_le_pure hf hwL hwR hz hy hzy (hR.imp_right fun h ↦ h.trans hxz) hL₂,
    show (K : ℝ) * (z - x) + (K : ℝ) * (y - z) = (K : ℝ) * (y - x) by ring]

private lemma godunovFlux_mid_diff_le {f : ℝ → ℝ} {K : ℝ≥0} {a b wL wR x y : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hwL : wL ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    (godunovFlux f y wR - godunovFlux f x wR) + (godunovFlux f wL x - godunovFlux f wL y) ≤
      (K : ℝ) * (y - x) := by
  set z := min (max x wR) y
  have hxz : x ≤ z := le_min (le_max_left x wR) hxy
  have hzy : z ≤ y := min_le_right _ _
  have hz : z ∈ Set.Icc a b := ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  have hR₁ : z ≤ wR ∨ wR ≤ x := by
    rcases le_total wR x with h | h
    · exact Or.inr h
    · exact Or.inl (by dsimp only [z]; rw [max_eq_right h]; exact min_le_left _ _)
  have hR₂ : y ≤ wR ∨ wR ≤ z := by
    rcases le_total y wR with h | h
    · exact Or.inl h
    · exact Or.inr (by dsimp only [z]; exact le_min (le_max_right _ _) h)
  linarith [godunovFlux_mid_diff_le_of_wR hf hwL hwR hx hz hxz hR₁,
    godunovFlux_mid_diff_le_of_wR hf hwL hwR hz hy hzy hR₂,
    show (K : ℝ) * (z - x) + (K : ℝ) * (y - z) = (K : ℝ) * (y - x) by ring]

private lemma godunovCellUpdate_mono {f : ℝ → ℝ} {K : ℝ≥0} {a b lam : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    {uL₁ uM₁ uR₁ uL₂ uM₂ uR₂ : ℝ}
    (hL₁ : uL₁ ∈ Set.Icc a b) (hM₁ : uM₁ ∈ Set.Icc a b) (hR₁ : uR₁ ∈ Set.Icc a b)
    (hL₂ : uL₂ ∈ Set.Icc a b) (hM₂ : uM₂ ∈ Set.Icc a b) (hR₂ : uR₂ ∈ Set.Icc a b)
    (hL : uL₁ ≤ uL₂) (hM : uM₁ ≤ uM₂) (hR : uR₁ ≤ uR₂) :
    uM₁ - lam * (godunovFlux f uM₁ uR₁ - godunovFlux f uL₁ uM₁) ≤
      uM₂ - lam * (godunovFlux f uM₂ uR₂ - godunovFlux f uL₂ uM₂) := by
  have hcont := hf.continuousOn
  have hstepL := godunovFlux_mono_left hL
    (hcont.mono (Set.Icc_subset_Icc (le_min hL₁.1 hM₁.1) (max_le hL₂.2 hM₁.2)))
  have hstepR := godunovFlux_anti_right hR
    (hcont.mono (Set.Icc_subset_Icc (le_min hM₁.1 hR₁.1) (max_le hM₁.2 hR₂.2)))
  have hmul_mid := mul_le_mul_of_nonneg_left (godunovFlux_mid_diff_le hf hL₂ hR₂ hM₁ hM₂ hM) hlam
  have hrem : 0 ≤ (1 - lam * (K : ℝ)) * (uM₂ - uM₁) :=
    mul_nonneg (sub_nonneg.mpr hcfl) (sub_nonneg.mpr hM)
  linarith [mul_le_mul_of_nonneg_left hstepL hlam, mul_le_mul_of_nonneg_left hstepR hlam]

private lemma div_mul_le_one_of_cfl {K : ℝ≥0} {dt dx : ℝ} (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) : (dt / dx) * (K : ℝ) ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hdx]; linarith

/-- **CFL Monotonicity of `godunovFVStep`** on `ℤ → ℝ` under `(K : ℝ) * dt ≤ dx`. -/
theorem godunovFVStep_mono {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u v : ℤ → ℝ}
    (hu : ∀ j : ℤ, u j ∈ Set.Icc a b) (hv : ∀ j : ℤ, v j ∈ Set.Icc a b)
    (huv : ∀ j : ℤ, u j ≤ v j) (j : ℤ) :
    godunovFVStep f dt dx u j ≤ godunovFVStep f dt dx v j := by
  rw [godunovFVStep_apply, godunovFVStep_apply]
  exact godunovCellUpdate_mono hf (div_nonneg hdt hdx.le) (div_mul_le_one_of_cfl hdx hcfl)
    (hu (j - 1)) (hu j) (hu (j + 1)) (hv (j - 1)) (hv j) (hv (j + 1))
    (huv (j - 1)) (huv j) (huv (j + 1))

/-- **CFL Monotonicity of `godunovPeriodicStep`** on `ZMod N → ℝ` under `(K : ℝ) * dt ≤ dx`. -/
theorem godunovPeriodicStep_mono {N : ℕ} {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u v : ZMod N → ℝ}
    (hu : ∀ k : ZMod N, u k ∈ Set.Icc a b) (hv : ∀ k : ZMod N, v k ∈ Set.Icc a b)
    (huv : ∀ k : ZMod N, u k ≤ v k) (k : ZMod N) :
    godunovPeriodicStep f dt dx u k ≤ godunovPeriodicStep f dt dx v k := by
  rw [godunovPeriodicStep_apply, godunovPeriodicStep_apply]
  exact godunovCellUpdate_mono hf (div_nonneg hdt hdx.le) (div_mul_le_one_of_cfl hdx hcfl)
    (hu (k - 1)) (hu k) (hu (k + 1)) (hv (k - 1)) (hv k) (hv (k + 1))
    (huv (k - 1)) (huv k) (huv (k + 1))

/-- **Discrete Maximum Principle / Invariant Interval** for `godunovFVStep` on `ℤ → ℝ` under the
CFL condition `(K : ℝ) * dt ≤ dx`. -/
theorem godunovFVStep_mem_Icc {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc a b) (j : ℤ) :
    godunovFVStep f dt dx u j ∈ Set.Icc a b := by
  have hab : a ≤ b := (hu j).1.trans (hu j).2
  have hlo := godunovFVStep_mono hf hdt hdx hcfl (fun _ ↦ ⟨le_rfl, hab⟩) hu (fun i ↦ (hu i).1) j
  have hhi := godunovFVStep_mono hf hdt hdx hcfl hu (fun _ ↦ ⟨hab, le_rfl⟩) (fun i ↦ (hu i).2) j
  exact ⟨by simpa using hlo, by simpa using hhi⟩

/-- **Discrete Maximum Principle / Invariant Interval** for `godunovPeriodicStep` on `ZMod N → ℝ`
under the CFL condition `(K : ℝ) * dt ≤ dx`. -/
theorem godunovPeriodicStep_mem_Icc {N : ℕ} {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ZMod N → ℝ} (hu : ∀ k : ZMod N, u k ∈ Set.Icc a b)
    (k : ZMod N) :
    godunovPeriodicStep f dt dx u k ∈ Set.Icc a b := by
  have hab : a ≤ b := (hu k).1.trans (hu k).2
  have hlo := godunovPeriodicStep_mono hf hdt hdx hcfl (fun _ ↦ ⟨le_rfl, hab⟩) hu
    (fun i ↦ (hu i).1) k
  have hhi := godunovPeriodicStep_mono hf hdt hdx hcfl hu (fun _ ↦ ⟨hab, le_rfl⟩)
    (fun i ↦ (hu i).2) k
  exact ⟨by simpa using hlo, by simpa using hhi⟩

/-- Symmetric `L^∞` bound for `godunovPeriodicStep` on `ZMod N → ℝ` under `(K : ℝ) * dt ≤ dx`. -/
theorem abs_godunovPeriodicStep_le {N : ℕ} {f : ℝ → ℝ} {K : ℝ≥0} {M dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-M) M)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ZMod N → ℝ} (hu : ∀ k : ZMod N, |u k| ≤ M) (k : ZMod N) :
    |godunovPeriodicStep f dt dx u k| ≤ M :=
  abs_le.mpr (godunovPeriodicStep_mem_Icc hf hdt hdx hcfl (fun i ↦ abs_le.mp (hu i)) k)

private noncomputable def godunovHartenC (f : ℝ → ℝ) (lam wL wR : ℝ) : ℝ :=
  if wR = wL then 0 else lam * (f wL - godunovFlux f wL wR) / (wR - wL)

private noncomputable def godunovHartenD (f : ℝ → ℝ) (lam wL wR : ℝ) : ℝ :=
  if wR = wL then 0 else lam * (f wR - godunovFlux f wL wR) / (wR - wL)

private lemma godunov_interface_harten_bounds {f : ℝ → ℝ} {K : ℝ≥0} {a b lam wL wR : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hlam : 0 ≤ lam) (hcfl : lam * (K : ℝ) ≤ 1)
    (hwL : wL ∈ Set.Icc a b) (hwR : wR ∈ Set.Icc a b) :
    godunovHartenC f lam wL wR * (wR - wL) = -lam * (godunovFlux f wL wR - f wL) ∧
      godunovHartenD f lam wL wR * (wR - wL) = lam * (f wR - godunovFlux f wL wR) ∧
      0 ≤ godunovHartenC f lam wL wR ∧ 0 ≤ godunovHartenD f lam wL wR ∧
      godunovHartenC f lam wL wR + godunovHartenD f lam wL wR ≤ 1 := by
  have hcont := hf.continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [godunovHartenC]; split_ifs with hEq
    · subst hEq; simp
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hEq)]; ring
  · dsimp only [godunovHartenD]; split_ifs with hEq
    · subst hEq; simp
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hEq)
  · dsimp only [godunovHartenC]; split_ifs with hEq
    · exact le_rfl
    · rcases lt_or_gt_of_ne hEq with hgt | hlt
      · have hg_ge : f wL ≤ godunovFlux f wL wR := by
          simpa using godunovFlux_anti_right hgt.le
            (hcont.mono (Set.Icc_subset_Icc (le_min hwL.1 hwR.1) (max_le hwL.2 hwL.2)))
        exact div_nonneg_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hg_ge)) (sub_nonpos.mpr hgt.le)
      · have hg_le : godunovFlux f wL wR ≤ f wL := by
          simpa using godunovFlux_anti_right hlt.le
            (hcont.mono (Set.Icc_subset_Icc (le_min hwL.1 hwL.1) (max_le hwL.2 hwR.2)))
        exact div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hg_le)) (sub_nonneg.mpr hlt.le)
  · dsimp only [godunovHartenD]; split_ifs with hEq
    · exact le_rfl
    · rcases lt_or_gt_of_ne hEq with hgt | hlt
      · have hg_ge : f wR ≤ godunovFlux f wL wR := by
          simpa using godunovFlux_mono_left hgt.le
            (hcont.mono (Set.Icc_subset_Icc (le_min hwR.1 hwR.1) (max_le hwL.2 hwR.2)))
        exact div_nonneg_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hg_ge)) (sub_nonpos.mpr hgt.le)
      · have hg_le : godunovFlux f wL wR ≤ f wR := by
          simpa using godunovFlux_mono_left hlt.le
            (hcont.mono (Set.Icc_subset_Icc (le_min hwL.1 hwR.1) (max_le hwR.2 hwR.2)))
        exact div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hg_le)) (sub_nonneg.mpr hlt.le)
  · dsimp only [godunovHartenC, godunovHartenD]; split_ifs with hEq
    · norm_num
    · rcases lt_or_gt_of_ne hEq with hgt | hlt
      · have hpos : 0 < wL - wR := sub_pos.mpr hgt
        have hsub : Set.Icc wR wL ⊆ Set.Icc a b := Set.Icc_subset_Icc hwR.1 hwL.2
        obtain ⟨q, hq, hfq⟩ := exists_mem_Icc_eq_sSup hgt.le (hcont.mono hsub)
        rw [godunovFlux_of_lt f hgt, ← hfq, show lam * (f wL - f q) / (wR - wL) +
            lam * (f wR - f q) / (wR - wL) = lam * ((f q - f wL) + (f q - f wR)) / (wL - wR) by
          have hne : wR - wL ≠ 0 := sub_ne_zero.mpr hEq; field_simp [hne, hpos.ne']; ring,
          div_le_iff₀ hpos, one_mul]
        have h1 : f q - f wL ≤ (K : ℝ) * (wL - q) :=
          (le_abs_self _).trans ((real_lipschitzOnWith_le hf (hsub hq) hwL).trans_eq
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq.2)]))
        have h2 : f q - f wR ≤ (K : ℝ) * (q - wR) :=
          (le_abs_self _).trans ((real_lipschitzOnWith_le hf (hsub hq) hwR).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]))
        exact (mul_le_mul_of_nonneg_left (by linarith : (f q - f wL) + (f q - f wR) ≤
            (K : ℝ) * (wL - wR)) hlam).trans
          (by rw [← mul_assoc]; exact mul_le_of_le_one_left hpos.le hcfl)
      · have hpos : 0 < wR - wL := sub_pos.mpr hlt
        have hsub : Set.Icc wL wR ⊆ Set.Icc a b := Set.Icc_subset_Icc hwL.1 hwR.2
        obtain ⟨p, hp, hfp⟩ := exists_mem_Icc_eq_sInf hlt.le (hcont.mono hsub)
        rw [godunovFlux_of_le f hlt.le, ← hfp, ← add_div, ← mul_add, div_le_iff₀ hpos, one_mul]
        have h1 : f wL - f p ≤ (K : ℝ) * (p - wL) :=
          (le_abs_self _).trans ((real_lipschitzOnWith_le hf hwL (hsub hp)).trans_eq
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.1)]))
        have h2 : f wR - f p ≤ (K : ℝ) * (wR - p) :=
          (le_abs_self _).trans ((real_lipschitzOnWith_le hf hwR (hsub hp)).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]))
        exact (mul_le_mul_of_nonneg_left (by linarith : (f wL - f p) + (f wR - f p) ≤
            (K : ℝ) * (wR - wL)) hlam).trans
          (by rw [← mul_assoc]; exact mul_le_of_le_one_left hpos.le hcfl)

private lemma godunov_harten_coeffs_int {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ℤ → ℝ} (hu : ∀ j : ℤ, u j ∈ Set.Icc a b) :
    ∃ C D : ℤ → ℝ,
      (∀ j : ℤ, godunovFVStep f dt dx u j =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ C j) ∧ (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j : ℤ, C j + D j ≤ 1) := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hlamK : (dt / dx) * (K : ℝ) ≤ 1 := div_mul_le_one_of_cfl hdx hcfl
  have hcell := fun j : ℤ ↦ godunov_interface_harten_bounds hf hlam hlamK (hu j) (hu (j + 1))
  refine ⟨fun j ↦ godunovHartenC f (dt / dx) (u j) (u (j + 1)),
    fun j ↦ godunovHartenD f (dt / dx) (u j) (u (j + 1)),
    fun j ↦ ?_, fun j ↦ (hcell j).2.2.1, fun j ↦ (hcell j).2.2.2.1, fun j ↦ (hcell j).2.2.2.2⟩
  have hC := (hcell j).1; have hD := (hcell (j - 1)).2.1
  simp only [sub_add_cancel] at hD ⊢; rw [godunovFVStep_apply]; linarith

/-- **TVD Summability of `godunovFVStep`** on `ℤ → ℝ` under `(K : ℝ) * dt ≤ dx`. -/
theorem hasBoundedDiscreteTV_godunovFVStep {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ℤ → ℝ} (hu_mem : ∀ j : ℤ, u j ∈ Set.Icc a b)
    (hu_tv : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (godunovFVStep f dt dx u) := by
  obtain ⟨C, D, h_inc, hC, hD, hCD⟩ := godunov_harten_coeffs_int hf hdt hdx hcfl hu_mem
  exact hasBoundedDiscreteTV_of_hartenIncremental hu_tv h_inc hC hD hCD

/-- **TVD Stability of `godunovFVStep`** on `ℤ → ℝ` under `(K : ℝ) * dt ≤ dx`. -/
theorem discreteTotalVariation_godunovFVStep_le {f : ℝ → ℝ} {K : ℝ≥0} {a b dt dx : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ℤ → ℝ} (hu_mem : ∀ j : ℤ, u j ∈ Set.Icc a b)
    (hu_tv : HasBoundedDiscreteTV u) :
    discreteTotalVariation (godunovFVStep f dt dx u) ≤ discreteTotalVariation u := by
  obtain ⟨C, D, h_inc, hC, hD, hCD⟩ := godunov_harten_coeffs_int hf hdt hdx hcfl hu_mem
  exact discreteTotalVariation_le_of_hartenIncremental hu_tv h_inc hC hD hCD

/-- **Periodic TVD Stability of `godunovPeriodicStep`** on `ZMod N → ℝ` under `(K : ℝ) * dt ≤ dx`.
-/
theorem sum_abs_sub_godunovPeriodicStep_le {N : ℕ} [NeZero N] {f : ℝ → ℝ} {K : ℝ≥0}
    {a b dt dx : ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (K : ℝ) * dt ≤ dx) {u : ZMod N → ℝ} (hu : ∀ k : ZMod N, u k ∈ Set.Icc a b) :
    ∑ k : ZMod N, |godunovPeriodicStep f dt dx u (k + 1) - godunovPeriodicStep f dt dx u k| ≤
      ∑ k : ZMod N, |u (k + 1) - u k| := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hlamK : (dt / dx) * (K : ℝ) ≤ 1 := div_mul_le_one_of_cfl hdx hcfl
  let C : ZMod N → ℝ := fun k ↦ godunovHartenC f (dt / dx) (u k) (u (k + 1))
  let D : ZMod N → ℝ := fun k ↦ godunovHartenD f (dt / dx) (u k) (u (k + 1))
  have hcell := fun k : ZMod N ↦ godunov_interface_harten_bounds hf hlam hlamK (hu k) (hu (k + 1))
  have h_inc : ∀ k : ZMod N, godunovPeriodicStep f dt dx u k =
      u k + C k * (u (k + 1) - u k) - D (k - 1) * (u k - u (k - 1)) := fun k ↦ by
    have hC : C k * (u (k + 1) - u k) = -(dt / dx) * (godunovFlux f (u k) (u (k + 1)) - f (u k)) :=
      (hcell k).1
    have hD : D (k - 1) * (u k - u (k - 1)) =
        (dt / dx) * (f (u k) - godunovFlux f (u (k - 1)) (u k)) := by
      dsimp only [D]; simpa only [sub_add_cancel] using (hcell (k - 1)).2.1
    rw [godunovPeriodicStep_apply]; linarith
  let Δ : ZMod N → ℝ := fun k ↦ |u (k + 1) - u k|
  have hpt : ∀ k : ZMod N,
      |godunovPeriodicStep f dt dx u (k + 1) - godunovPeriodicStep f dt dx u k| ≤
        (1 - C k - D k) * Δ k + C (k + 1) * Δ (k + 1) + D (k - 1) * Δ (k - 1) := fun k ↦ by
    have h1 := h_inc (k + 1); have h2 := h_inc k; simp only [add_sub_cancel_right] at h1
    rw [show godunovPeriodicStep f dt dx u (k + 1) - godunovPeriodicStep f dt dx u k =
        (1 - C k - D k) * (u (k + 1) - u k) + C (k + 1) * (u (k + 1 + 1) - u (k + 1)) +
          D (k - 1) * (u (k - 1 + 1) - u (k - 1)) by simp only [sub_add_cancel]; linarith]
    have htri : |(1 - C k - D k) * (u (k + 1) - u k) + C (k + 1) * (u (k + 1 + 1) - u (k + 1)) +
          D (k - 1) * (u (k - 1 + 1) - u (k - 1))| ≤
        |(1 - C k - D k) * (u (k + 1) - u k)| + |C (k + 1) * (u (k + 1 + 1) - u (k + 1))| +
          |D (k - 1) * (u (k - 1 + 1) - u (k - 1))| := by
      linarith [abs_add_le ((1 - C k - D k) * (u (k + 1) - u k) +
          C (k + 1) * (u (k + 1 + 1) - u (k + 1))) (D (k - 1) * (u (k - 1 + 1) - u (k - 1))),
        abs_add_le ((1 - C k - D k) * (u (k + 1) - u k)) (C (k + 1) * (u (k + 1 + 1) - u (k + 1)))]
    have hCD1 : 0 ≤ 1 - C k - D k := by dsimp only [C, D]; linarith [(hcell k).2.2.2.2]
    exact htri.trans_eq (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hCD1,
        abs_of_nonneg (hcell (k + 1)).2.2.1, abs_of_nonneg (hcell (k - 1)).2.2.2.1])
  have hC_sum : ∑ k : ZMod N, C (k + 1) * Δ (k + 1) = ∑ k : ZMod N, C k * Δ k :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun k ↦ C k * Δ k)
  have hD_sum : ∑ k : ZMod N, D (k - 1) * Δ (k - 1) = ∑ k : ZMod N, D k * Δ k :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun k ↦ D k * Δ k)
  refine (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hC_sum, hD_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [Δ]; ring

/-! #### Specializations to Concave Quadratic Burgers `f(u) = -(B / 2) * u ^ 2` -/

private lemma coe_toNNReal_cfl {B M dt dx : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hcfl : B * M * dt ≤ dx) : ((B * M).toNNReal : ℝ) * dt ≤ dx := by
  rwa [Real.coe_toNNReal (B * M) (mul_nonneg hB hM)]

/-- Pointwise `L^∞` stability for `godunovFVStep` on `ℤ → ℝ` with concave Burgers flux
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`, `0 ≤ M`) under the CFL condition `B * M * dt ≤ dx`. -/
theorem abs_godunovFVStep_concaveBurgers_le {B M dt dx : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : B * M * dt ≤ dx)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, |u j| ≤ M) (j : ℤ) :
    |godunovFVStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u j| ≤ M :=
  abs_le.mpr (godunovFVStep_mem_Icc (lipschitzOnWith_concaveBurgers hB hM) hdt hdx
    (coe_toNNReal_cfl hB hM hcfl) (fun i ↦ abs_le.mp (hu i)) j)

/-- Pointwise `L^∞` stability for `godunovPeriodicStep` on `ZMod N → ℝ` with concave Burgers flux
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`, `0 ≤ M`) under the CFL condition `B * M * dt ≤ dx`. -/
theorem abs_godunovPeriodicStep_concaveBurgers_le {N : ℕ} {B M dt dx : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : B * M * dt ≤ dx)
    {u : ZMod N → ℝ} (hu : ∀ k : ZMod N, |u k| ≤ M) (k : ZMod N) :
    |godunovPeriodicStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u k| ≤ M :=
  abs_godunovPeriodicStep_le (lipschitzOnWith_concaveBurgers hB hM) hdt hdx
    (coe_toNNReal_cfl hB hM hcfl) hu k

/-- Bounded discrete total variation preservation for `godunovFVStep` with concave Burgers flux
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`, `0 ≤ M`) under `B * M * dt ≤ dx`. -/
theorem hasBoundedDiscreteTV_godunovFVStep_concaveBurgers {B M dt dx : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : B * M * dt ≤ dx)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, |u j| ≤ M) (hu_tv : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (godunovFVStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u) :=
  hasBoundedDiscreteTV_godunovFVStep (lipschitzOnWith_concaveBurgers hB hM) hdt hdx
    (coe_toNNReal_cfl hB hM hcfl) (fun j ↦ abs_le.mp (hu j)) hu_tv

/-- TVD stability for `godunovFVStep` on `ℤ → ℝ` with concave Burgers flux
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`, `0 ≤ M`) under the CFL condition `B * M * dt ≤ dx`. -/
theorem discreteTotalVariation_godunovFVStep_concaveBurgers_le {B M dt dx : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : B * M * dt ≤ dx)
    {u : ℤ → ℝ} (hu : ∀ j : ℤ, |u j| ≤ M) (hu_tv : HasBoundedDiscreteTV u) :
    discreteTotalVariation (godunovFVStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u) ≤
      discreteTotalVariation u :=
  discreteTotalVariation_godunovFVStep_le (lipschitzOnWith_concaveBurgers hB hM) hdt hdx
    (coe_toNNReal_cfl hB hM hcfl) (fun j ↦ abs_le.mp (hu j)) hu_tv

/-- Periodic TVD stability for `godunovPeriodicStep` on `ZMod N → ℝ` with concave Burgers flux
`u ↦ -(B / 2) * u ^ 2` (`0 ≤ B`, `0 ≤ M`) under the CFL condition `B * M * dt ≤ dx`. -/
theorem sum_abs_sub_godunovPeriodicStep_concaveBurgers_le {N : ℕ} [NeZero N] {B M dt dx : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : B * M * dt ≤ dx)
    {u : ZMod N → ℝ} (hu : ∀ k : ZMod N, |u k| ≤ M) :
    ∑ k : ZMod N,
        |godunovPeriodicStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u (k + 1) -
          godunovPeriodicStep (fun w ↦ -(B / 2) * w ^ 2) dt dx u k| ≤
      ∑ k : ZMod N, |u (k + 1) - u k| :=
  sum_abs_sub_godunovPeriodicStep_le (lipschitzOnWith_concaveBurgers hB hM) hdt hdx
    (coe_toNNReal_cfl hB hM hcfl) (fun k ↦ abs_le.mp (hu k))

end ConservativeSteps

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Transonic Rarefaction Sonic-Point Witness**: for the concave Burgers flux
`f(u) = -(1 / 2) * u ^ 2` with left state `uL = 1` and right state `uR = -1`, `godunovFlux`
selects the interior sonic-point value `f(0) = 0`. -/
theorem godunovFlux_concaveBurgers_transonic :
    godunovFlux (fun u ↦ -(1 / 2) * u ^ 2) 1 (-1) = 0 := by
  rw [godunovFlux_concaveBurgers_eq zero_le_one]; norm_num

/-- Strict separation of the transonic rarefaction Godunov flux `0` from the common left/right
endpoint flux value `-(1 / 2) ≠ 0` at `(uL, uR) = (1, -1)`. -/
theorem godunovFlux_concaveBurgers_transonic_ne_endpoint :
    godunovFlux (fun u ↦ -(1 / 2) * u ^ 2) 1 (-1) ≠ -(1 / 2 : ℝ) * (1 : ℝ) ^ 2 ∧
      godunovFlux (fun u ↦ -(1 / 2) * u ^ 2) 1 (-1) ≠ -(1 / 2 : ℝ) * (-1 : ℝ) ^ 2 := by
  rw [godunovFlux_concaveBurgers_transonic]; norm_num

/-- **CFL-Violation Counterexample on `ZMod 3` (Linear Advection)**: for the `1`-Lipschitz flux
`f(w) = w` with `dt = 2, dx = 1` violating `1 * dt ≤ dx`, there exists a `[0, 1]`-valued profile
`u : ZMod 3 → ℝ` whose `godunovPeriodicStep` leaves `[0, 1]`. -/
theorem godunovPeriodicStep_cfl_counterexample :
    LipschitzOnWith 1 (fun w : ℝ ↦ w) (Set.Icc 0 1) ∧
      ∃ u : ZMod 3 → ℝ, (∀ k : ZMod 3, u k ∈ Set.Icc 0 1) ∧
        godunovPeriodicStep (fun w : ℝ ↦ w) 2 1 u 0 = -1 ∧
        godunovPeriodicStep (fun w : ℝ ↦ w) 2 1 u 0 ∉ Set.Icc 0 1 := by
  let u : ZMod 3 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hval : godunovPeriodicStep (fun w : ℝ ↦ w) 2 1 u 0 = -1 := by
    rw [godunovPeriodicStep_apply]
    have h01 : (0 : ZMod 3) + 1 ≠ 0 := by decide
    have h0m1 : (0 : ZMod 3) - 1 ≠ 0 := by decide
    dsimp only [u]; simp only [↓reduceIte, h01, h0m1]
    have hg10 : godunovFlux (fun w : ℝ ↦ w) 1 0 = 1 := by simpa using godunovFlux_mul_left 1 1 0
    have hg01 : godunovFlux (fun w : ℝ ↦ w) 0 1 = 0 := by simpa using godunovFlux_mul_left 1 0 1
    rw [hg10, hg01]; norm_num
  refine ⟨LipschitzWith.id.lipschitzOnWith, u,
    fun k ↦ by dsimp only [u]; split_ifs <;> norm_num, hval, ?_⟩
  rw [hval, Set.mem_Icc]; norm_num

/-- **CFL-Violation Counterexample on `ZMod 3` (Concave Burgers)**: for `f(w) = -(2 / 2) * w ^ 2`
(`B = 2`) with `dt = 2, dx = 1` violating `B * 1 * dt ≤ dx`, the `[0, 1]`-valued pulse on `ZMod 3`
steps outside `[0, 1]`. -/
theorem godunovPeriodicStep_concaveBurgers_cfl_counterexample :
    ∃ u : ZMod 3 → ℝ, (∀ k : ZMod 3, u k ∈ Set.Icc 0 1) ∧
      godunovPeriodicStep (fun w : ℝ ↦ -(2 / 2) * w ^ 2) 2 1 u 0 = -1 ∧
      godunovPeriodicStep (fun w : ℝ ↦ -(2 / 2) * w ^ 2) 2 1 u 0 ∉ Set.Icc 0 1 := by
  let u : ZMod 3 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hval : godunovPeriodicStep (fun w : ℝ ↦ -(2 / 2) * w ^ 2) 2 1 u 0 = -1 := by
    rw [godunovPeriodicStep_apply]
    have h01 : (0 : ZMod 3) + 1 ≠ 0 := by decide
    have h0m1 : (0 : ZMod 3) - 1 ≠ 0 := by decide
    dsimp only [u]; simp only [↓reduceIte, h01, h0m1]
    rw [godunovFlux_concaveBurgers_eq zero_le_two 1 0,
      godunovFlux_concaveBurgers_eq zero_le_two 0 1]; norm_num
  refine ⟨u, fun k ↦ by dsimp only [u]; split_ifs <;> norm_num, hval, ?_⟩
  rw [hval, Set.mem_Icc]; norm_num

end SharpnessWitnesses

end NumericalAnalysis.FiniteVolume
