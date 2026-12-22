module

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Stiffly Accurate DIRK and ARS(2,2,2) Tableaus

Canonical diagonally implicit Runge–Kutta (DIRK) Butcher tableaus and the 2nd-order stiffly
accurate Ascher–Ruuth–Spiteri IMEX-RK tableau `ARS(2,2,2)`.

## Main declarations

- `dirk2Nu`, `dirk2Tableau`, `dirk2Tableau_isNodeConsistent`, `dirk2Tableau_isDiagonallyImplicit`,
  `dirk2Tableau_isStifflyAccurate`, `dirk2Tableau_isOrderTwo`, `not_dirk2Tableau_isExplicit`,
  `not_dirk2Tableau_isOrderThree`, `dirk2Tableau_isAStable`, `dirk2Tableau_isLStable`.
- `existsUnique_dirk3Nu_root`, `dirk3Nu`, `dirk3Nu_mem_Icc`, `dirk3Nu_poly`, `dirk3Nu_gt`,
  `dirk3Nu_lt`, `dirk3Beta1`, `dirk3Beta2`, `dirk3Tableau`, `dirk3Tableau_isNodeConsistent`,
  `dirk3Tableau_isDiagonallyImplicit`, `dirk3Tableau_isStifflyAccurate`,
  `dirk3Tableau_isOrderThree`, `not_dirk3Tableau_isExplicit`.
- `ars222Delta`, `ars222Tableau`, `ars222Tableau_hasSharedNodes`, `ars222Tableau_isNodeConsistent`,
  `ars222Tableau_isDIRKExplicit`, `ars222Tableau_isStifflyAccurate`,
  `ars222Tableau_isIMEXOrderTwo`, `not_ars222Tableau_isIMEXOrderThree`,
  `ars222Tableau_snd_comp_last_eq_zero`.

## References

* Sergey Tkachenko, Sergey Gavrilyuk, Jacques Massoni, *Extended Lagrangian approach for the
  numerical study of multidimensional dispersive waves: applications to the Serre-Green-Naghdi
  equations*, arXiv:2203.10901 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Two-Stage Second-Order L-Stable Stiffly Accurate SDIRK Tableau -/

section DIRK2

/-- Diagonal parameter `ν = 1 - √2 / 2` of the 2-stage, 2nd-order L-stable stiffly accurate
SDIRK tableau. -/
noncomputable def dirk2Nu : ℝ := 1 - Real.sqrt 2 / 2

/-- Definitional unfolding of `dirk2Nu`. -/
lemma dirk2Nu_def : dirk2Nu = 1 - Real.sqrt 2 / 2 := rfl

/-- Defining quadratic identity `ν^2 - 2ν + 1/2 = 0` satisfied by `dirk2Nu`. -/
theorem dirk2Nu_sq : dirk2Nu ^ 2 - 2 * dirk2Nu + 1 / 2 = 0 := by
  rw [dirk2Nu_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Positivity `0 < dirk2Nu`. -/
theorem dirk2Nu_pos : 0 < dirk2Nu := by
  rw [dirk2Nu_def, sub_pos, div_lt_one (by norm_num)]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Strict upper bound `dirk2Nu < 1 / 3`. -/
theorem dirk2Nu_lt_one_third : dirk2Nu < 1 / 3 := by
  rw [dirk2Nu_def]
  have hsqrt : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Nonvanishing `dirk2Nu ≠ 0`. -/
theorem dirk2Nu_ne_zero : dirk2Nu ≠ 0 := dirk2Nu_pos.ne'

/-- The 2-stage, 2nd-order L-stable stiffly accurate SDIRK Butcher tableau with parameter
`ν = 1 - √2 / 2`: `A = [[ν, 0], [1 - ν, ν]]`, `b = [1 - ν, ν]`, `c = [ν, 1]`. -/
noncomputable def dirk2Tableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => dirk2Nu
    | 1, 0 => 1 - dirk2Nu
    | 1, 1 => dirk2Nu
    | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 - dirk2Nu | _ => dirk2Nu
  nodes := fun i ↦ match i.val with | 0 => dirk2Nu | _ => 1

/-- Definitional unfolding of `dirk2Tableau`. -/
lemma dirk2Tableau_def :
    dirk2Tableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with
          | 0, 0 => dirk2Nu
          | 1, 0 => 1 - dirk2Nu
          | 1, 1 => dirk2Nu
          | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 - dirk2Nu | _ => dirk2Nu,
        fun i ↦ match i.val with | 0 => dirk2Nu | _ => 1⟩ := rfl

@[simp, grind =] lemma dirk2Tableau_matrix_zero_zero :
    dirk2Tableau.matrix 0 0 = dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_matrix_zero_one :
    dirk2Tableau.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma dirk2Tableau_matrix_one_zero :
    dirk2Tableau.matrix 1 0 = 1 - dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_matrix_one_one :
    dirk2Tableau.matrix 1 1 = dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_weights_zero :
    dirk2Tableau.weights 0 = 1 - dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_weights_one :
    dirk2Tableau.weights 1 = dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_nodes_zero :
    dirk2Tableau.nodes 0 = dirk2Nu := rfl

@[simp, grind =] lemma dirk2Tableau_nodes_one :
    dirk2Tableau.nodes 1 = 1 := rfl

/-- `dirk2Tableau` is node-consistent. -/
theorem dirk2Tableau_isNodeConsistent : dirk2Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- `dirk2Tableau` is diagonally implicit. -/
theorem dirk2Tableau_isDiagonallyImplicit : dirk2Tableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `dirk2Tableau` is stiffly accurate. -/
theorem dirk2Tableau_isStifflyAccurate : dirk2Tableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- `dirk2Tableau` satisfies the classical order-2 Butcher conditions. -/
theorem dirk2Tableau_isOrderTwo : dirk2Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, dirk2Tableau_weights_zero, dirk2Tableau_weights_one,
    dirk2Tableau_nodes_zero, dirk2Tableau_nodes_one]
  constructor
  · ring
  · linear_combination -dirk2Nu_sq

/-- `dirk2Tableau` is not explicit. -/
theorem not_dirk2Tableau_isExplicit : ¬ dirk2Tableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  simp only [dirk2Tableau_matrix_zero_zero] at h00
  exact dirk2Nu_ne_zero h00

/-- `dirk2Tableau` does not satisfy the classical order-3 Butcher conditions. -/
theorem not_dirk2Tableau_isOrderThree : ¬ dirk2Tableau.IsOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp h).2.1
  simp only [Fin.sum_univ_two, dirk2Tableau_weights_zero, dirk2Tableau_weights_one,
    dirk2Tableau_nodes_zero, dirk2Tableau_nodes_one] at h3
  have hnu : dirk2Nu = 1 / 3 := by
    linear_combination -2 * h3 + (-2 * dirk2Nu - 2) * dirk2Nu_sq
  linarith [dirk2Nu_lt_one_third]

/-- Determinant of the `dirk2Tableau` stability pencil: `det(I₂ - z A_ℂ) = (1 - ν z)^2`. -/
theorem det_dirk2Tableau_stabilityPencil (z : ℂ) :
    (dirk2Tableau.stabilityPencil z).det = (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue]
  norm_num
  ring

/-- Explicit rational stability function
`R(z) = (1 + (1 - 2ν) z) / (1 - ν z)^2` for `dirk2Tableau` whenever `1 - ν z ≠ 0`. -/
theorem dirk2Tableau_stabilityFunction {z : ℂ} (hz : 1 - (dirk2Nu : ℂ) * z ≠ 0) :
    dirk2Tableau.stabilityFunction z =
      (1 + (1 - 2 * (dirk2Nu : ℂ)) * z) / (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  have hdet_ne : (dirk2Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_dirk2Tableau_stabilityPencil]
    exact pow_ne_zero 2 hz
  rw [dirk2Tableau.stabilityFunction_eq_det_div hdet_ne, det_dirk2Tableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
    dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one, dirk2Tableau_weights_zero,
    dirk2Tableau_weights_one]
  push_cast
  ring

/-- `dirk2Tableau` is $A$-stable. -/
theorem dirk2Tableau_isAStable : dirk2Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hre : 0 < (1 - (dirk2Nu : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [dirk2Nu_pos]
  have hlin_ne : 1 - (dirk2Nu : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hdet_ne : (dirk2Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_dirk2Tableau_stabilityPencil]
    exact pow_ne_zero 2 hlin_ne
  refine ⟨hdet_ne, ?_⟩
  rw [dirk2Tableau_stabilityFunction hlin_ne, norm_div, norm_pow]
  have hden_pos : 0 < ‖1 - (dirk2Nu : ℂ) * z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hlin_ne) 2
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (by positivity), ← pow_mul]
  have hdiff : ‖1 - (dirk2Nu : ℂ) * z‖ ^ (2 * 2) - ‖1 + (1 - 2 * (dirk2Nu : ℂ)) * z‖ ^ 2 =
      dirk2Nu ^ 4 * z.im ^ 4 +
        2 * dirk2Nu ^ 2 * (-2 * dirk2Nu * z.re + dirk2Nu ^ 2 * z.re ^ 2) * z.im ^ 2 +
        (dirk2Nu ^ 2 * z.re ^ 2 - z.re) *
          (2 + (1 - 4 * dirk2Nu) * z.re + dirk2Nu ^ 2 * z.re ^ 2) := by
    have hpow4 : ∀ w : ℂ, ‖w‖ ^ (2 * 2) = (Complex.normSq w) ^ 2 := fun w ↦ by
      rw [pow_mul, Complex.sq_norm]
    rw [hpow4, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination -2 * z.im ^ 2 * dirk2Nu_sq
  have h14 : 1 - 4 * dirk2Nu < 0 := by
    have hsqrt : 2 * Real.sqrt 2 < 3 := by
      have h8 : (2 * Real.sqrt 2) ^ 2 < 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have heq : 1 - 4 * dirk2Nu = 2 * Real.sqrt 2 - 3 := by rw [dirk2Nu_def]; ring
    linarith
  have hterm1 : 0 ≤ dirk2Nu ^ 4 * z.im ^ 4 := by positivity
  have hterm2 :
      0 ≤ 2 * dirk2Nu ^ 2 * (-2 * dirk2Nu * z.re + dirk2Nu ^ 2 * z.re ^ 2) * z.im ^ 2 := by
    have hq : 0 ≤ -2 * dirk2Nu * z.re + dirk2Nu ^ 2 * z.re ^ 2 := by
      nlinarith [dirk2Nu_pos]
    positivity
  have hterm3 : 0 ≤ (dirk2Nu ^ 2 * z.re ^ 2 - z.re) *
      (2 + (1 - 4 * dirk2Nu) * z.re + dirk2Nu ^ 2 * z.re ^ 2) := by
    have ha : 0 ≤ dirk2Nu ^ 2 * z.re ^ 2 - z.re := by nlinarith
    have hb : 0 ≤ 2 + (1 - 4 * dirk2Nu) * z.re + dirk2Nu ^ 2 * z.re ^ 2 := by nlinarith
    exact mul_nonneg ha hb
  linarith

/-- `dirk2Tableau` is $L$-stable. -/
theorem dirk2Tableau_isLStable : dirk2Tableau.IsLStable := by
  refine ⟨dirk2Tableau_isAStable,
    dirk2Tableau.tendsto_stabilityFunction_cobounded_zero ?_ ⟨1, fun j ↦ ?_⟩⟩
  · rw [Matrix.det_fin_two]
    simp only [dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
      dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one, zero_mul, sub_zero]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero dirk2Nu_ne_zero dirk2Nu_ne_zero)
  · exact dirk2Tableau_isStifflyAccurate j

end DIRK2

/-! ### Three-Stage Third-Order Stiffly Accurate SDIRK Parameter and Tableau -/

section DIRK3

private def dirk3Poly (x : ℝ) : ℝ := 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1

private lemma dirk3Poly_strictAntiOn :
    StrictAntiOn dirk3Poly (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hdiff : dirk3Poly y - dirk3Poly x =
      (y - x) * (6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9) := by
    dsimp only [dirk3Poly]
    ring
  have hux : 0 ≤ 1 - x := by linarith [hx.2]
  have huy : 0 ≤ 1 - y := by linarith [hy.2]
  have hux_le : 1 - x ≤ 2 / 3 := by linarith [hx.1]
  have huy_le : 1 - y ≤ 2 / 3 := by linarith [hy.1]
  have hquad : 6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9 < 0 := by nlinarith
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hlt : (y - x) * (6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9) < 0 :=
    mul_neg_of_pos_of_neg hpos hquad
  linarith

/-- Existence and uniqueness of the root of `6 * x^3 - 18 * x^2 + 9 * x - 1 = 0` in
`Set.Icc (1 / 3 : ℝ) (1 / 2)`. -/
theorem existsUnique_dirk3Nu_root :
    ∃! x : ℝ, x ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) ∧ 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0 := by
  have hcont : ContinuousOn dirk3Poly (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    unfold dirk3Poly
    fun_prop
  have ha : dirk3Poly (1 / 3) = 2 / 9 := by unfold dirk3Poly; norm_num
  have hb : dirk3Poly (1 / 2) = -(1 / 4) := by unfold dirk3Poly; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (dirk3Poly (1 / 2)) (dirk3Poly (1 / 3)) := by
    rw [ha, hb]; norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  refine ⟨r, ⟨hr_mem, hr_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y r with hyr | rfl | hry
  · have hanti := dirk3Poly_strictAntiOn hy_mem hr_mem hyr
    change 6 * r ^ 3 - 18 * r ^ 2 + 9 * r - 1 < 6 * y ^ 3 - 18 * y ^ 2 + 9 * y - 1 at hanti
    change 6 * r ^ 3 - 18 * r ^ 2 + 9 * r - 1 = 0 at hr_eq
    linarith
  · rfl
  · have hanti := dirk3Poly_strictAntiOn hr_mem hy_mem hry
    change 6 * y ^ 3 - 18 * y ^ 2 + 9 * y - 1 < 6 * r ^ 3 - 18 * r ^ 2 + 9 * r - 1 at hanti
    change 6 * r ^ 3 - 18 * r ^ 2 + 9 * r - 1 = 0 at hr_eq
    linarith

/-- Unique real root `ν ∈ [1/3, 1/2]` of `6 x^3 - 18 x^2 + 9 x - 1 = 0` for the 3-stage,
3rd-order stiffly accurate SDIRK tableau. -/
noncomputable def dirk3Nu : ℝ := Classical.choose existsUnique_dirk3Nu_root.exists

/-- Definitional unfolding of `dirk3Nu`. -/
lemma dirk3Nu_def : dirk3Nu = Classical.choose existsUnique_dirk3Nu_root.exists := rfl

/-- Membership `dirk3Nu ∈ Set.Icc (1 / 3 : ℝ) (1 / 2)`. -/
theorem dirk3Nu_mem_Icc : dirk3Nu ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) :=
  (Classical.choose_spec existsUnique_dirk3Nu_root.exists).1

/-- Defining cubic polynomial identity `6 * dirk3Nu^3 - 18 * dirk3Nu^2 + 9 * dirk3Nu - 1 = 0`. -/
theorem dirk3Nu_poly : 6 * dirk3Nu ^ 3 - 18 * dirk3Nu ^ 2 + 9 * dirk3Nu - 1 = 0 :=
  (Classical.choose_spec existsUnique_dirk3Nu_root.exists).2

/-- Uniqueness characterization of `dirk3Nu` on `Set.Icc (1 / 3 : ℝ) (1 / 2)`. -/
theorem dirk3Nu_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 / 3 : ℝ) (1 / 2))
    (hpoly : 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0) : x = dirk3Nu :=
  existsUnique_dirk3Nu_root.unique ⟨hx, hpoly⟩ ⟨dirk3Nu_mem_Icc, dirk3Nu_poly⟩

/-- Tight lower bound `0.43586652150845 < dirk3Nu`. -/
theorem dirk3Nu_gt : (0.43586652150845 : ℝ) < dirk3Nu := by
  by_contra hle
  push Not at hle
  have ha_mem : (0.43586652150845 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num
  have hval : 0 < dirk3Poly 0.43586652150845 := by unfold dirk3Poly; norm_num
  rcases hle.eq_or_lt with h_eq | h_lt
  · have h0 : dirk3Poly 0.43586652150845 = 0 := by
      rw [← h_eq]; exact dirk3Nu_poly
    linarith
  · have hanti := dirk3Poly_strictAntiOn dirk3Nu_mem_Icc ha_mem h_lt
    have hnu0 : dirk3Poly dirk3Nu = 0 := dirk3Nu_poly
    linarith

/-- Tight upper bound `dirk3Nu < 0.43586652150846`. -/
theorem dirk3Nu_lt : dirk3Nu < (0.43586652150846 : ℝ) := by
  by_contra hle
  push Not at hle
  have hb_mem : (0.43586652150846 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num
  have hval : dirk3Poly 0.43586652150846 < 0 := by unfold dirk3Poly; norm_num
  rcases hle.eq_or_lt with h_eq | h_lt
  · have h0 : dirk3Poly 0.43586652150846 = 0 := by
      rw [h_eq]; exact dirk3Nu_poly
    linarith
  · have hanti := dirk3Poly_strictAntiOn hb_mem dirk3Nu_mem_Icc h_lt
    have hnu0 : dirk3Poly dirk3Nu = 0 := dirk3Nu_poly
    linarith

/-- Positivity `0 < dirk3Nu`. -/
theorem dirk3Nu_pos : 0 < dirk3Nu := lt_of_lt_of_le (by norm_num) dirk3Nu_mem_Icc.1

/-- Nonvanishing `dirk3Nu ≠ 0`. -/
theorem dirk3Nu_ne_zero : dirk3Nu ≠ 0 := dirk3Nu_pos.ne'

/-- First terminal weight `β₁ = -(3/2) ν^2 + 4 ν - 1/4` of `dirk3Tableau`. -/
noncomputable def dirk3Beta1 : ℝ := -(3 / 2) * dirk3Nu ^ 2 + 4 * dirk3Nu - 1 / 4

/-- Definitional unfolding of `dirk3Beta1`. -/
lemma dirk3Beta1_def :
    dirk3Beta1 = -(3 / 2) * dirk3Nu ^ 2 + 4 * dirk3Nu - 1 / 4 := rfl

/-- Second terminal weight `β₂ = (3/2) ν^2 - 5 ν + 5/4` of `dirk3Tableau`. -/
noncomputable def dirk3Beta2 : ℝ := (3 / 2) * dirk3Nu ^ 2 - 5 * dirk3Nu + 5 / 4

/-- Definitional unfolding of `dirk3Beta2`. -/
lemma dirk3Beta2_def :
    dirk3Beta2 = (3 / 2) * dirk3Nu ^ 2 - 5 * dirk3Nu + 5 / 4 := rfl

/-- The 3-stage, 3rd-order stiffly accurate SDIRK Butcher tableau with diagonal parameter
`ν = dirk3Nu` and terminal row/weights `(β₁, β₂, ν)`. -/
noncomputable def dirk3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => dirk3Nu
    | 1, 0 => (1 - dirk3Nu) / 2
    | 1, 1 => dirk3Nu
    | 2, 0 => dirk3Beta1
    | 2, 1 => dirk3Beta2
    | 2, 2 => dirk3Nu
    | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => dirk3Beta1 | 1 => dirk3Beta2 | _ => dirk3Nu
  nodes := fun i ↦ match i.val with | 0 => dirk3Nu | 1 => (1 + dirk3Nu) / 2 | _ => 1

/-- Definitional unfolding of `dirk3Tableau`. -/
lemma dirk3Tableau_def :
    dirk3Tableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with
          | 0, 0 => dirk3Nu
          | 1, 0 => (1 - dirk3Nu) / 2
          | 1, 1 => dirk3Nu
          | 2, 0 => dirk3Beta1
          | 2, 1 => dirk3Beta2
          | 2, 2 => dirk3Nu
          | _, _ => 0,
        fun i ↦ match i.val with | 0 => dirk3Beta1 | 1 => dirk3Beta2 | _ => dirk3Nu,
        fun i ↦ match i.val with | 0 => dirk3Nu | 1 => (1 + dirk3Nu) / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_zero_zero :
    dirk3Tableau.matrix 0 0 = dirk3Nu := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_zero_one :
    dirk3Tableau.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_zero_two :
    dirk3Tableau.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_one_zero :
    dirk3Tableau.matrix 1 0 = (1 - dirk3Nu) / 2 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_one_one :
    dirk3Tableau.matrix 1 1 = dirk3Nu := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_one_two :
    dirk3Tableau.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_two_zero :
    dirk3Tableau.matrix 2 0 = dirk3Beta1 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_two_one :
    dirk3Tableau.matrix 2 1 = dirk3Beta2 := rfl

@[simp, grind =] lemma dirk3Tableau_matrix_two_two :
    dirk3Tableau.matrix 2 2 = dirk3Nu := rfl

@[simp, grind =] lemma dirk3Tableau_weights_zero :
    dirk3Tableau.weights 0 = dirk3Beta1 := rfl

@[simp, grind =] lemma dirk3Tableau_weights_one :
    dirk3Tableau.weights 1 = dirk3Beta2 := rfl

@[simp, grind =] lemma dirk3Tableau_weights_two :
    dirk3Tableau.weights 2 = dirk3Nu := rfl

@[simp, grind =] lemma dirk3Tableau_nodes_zero :
    dirk3Tableau.nodes 0 = dirk3Nu := rfl

@[simp, grind =] lemma dirk3Tableau_nodes_one :
    dirk3Tableau.nodes 1 = (1 + dirk3Nu) / 2 := rfl

@[simp, grind =] lemma dirk3Tableau_nodes_two :
    dirk3Tableau.nodes 2 = 1 := rfl

/-- `dirk3Tableau` is node-consistent. -/
theorem dirk3Tableau_isNodeConsistent : dirk3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, dirk3Beta1_def, dirk3Beta2_def] <;> ring

/-- `dirk3Tableau` is diagonally implicit. -/
theorem dirk3Tableau_isDiagonallyImplicit : dirk3Tableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `dirk3Tableau` is stiffly accurate. -/
theorem dirk3Tableau_isStifflyAccurate : dirk3Tableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- `dirk3Tableau` satisfies all four classical order-3 Butcher conditions. -/
theorem dirk3Tableau_isOrderThree : dirk3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, dirk3Tableau_weights_zero, dirk3Tableau_weights_one,
    dirk3Tableau_weights_two, dirk3Tableau_nodes_zero, dirk3Tableau_nodes_one,
    dirk3Tableau_nodes_two, dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
    dirk3Tableau_matrix_zero_two, dirk3Tableau_matrix_one_zero, dirk3Tableau_matrix_one_one,
    dirk3Tableau_matrix_one_two, dirk3Tableau_matrix_two_zero, dirk3Tableau_matrix_two_one,
    dirk3Tableau_matrix_two_two, dirk3Beta1_def, dirk3Beta2_def]
  have hpoly := dirk3Nu_poly
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ring
  · linear_combination -(1 / 8 : ℝ) * hpoly
  · linear_combination (-(3 / 16 : ℝ) * dirk3Nu + 1 / 48) * hpoly
  · linear_combination (-(3 / 8 : ℝ) * dirk3Nu + 1 / 6) * hpoly

/-- `dirk3Tableau` is not explicit. -/
theorem not_dirk3Tableau_isExplicit : ¬ dirk3Tableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  simp only [dirk3Tableau_matrix_zero_zero] at h00
  exact dirk3Nu_ne_zero h00

end DIRK3

/-! ### Stiffly Accurate Second-Order IMEX Tableau ARS(2,2,2) -/

section ARS222

/-- Explicit coupling parameter `δ = 1 - 1 / (2 * dirk2Nu)` of `ars222Tableau`. -/
noncomputable def ars222Delta : ℝ := 1 - 1 / (2 * dirk2Nu)

/-- Definitional unfolding of `ars222Delta`. -/
lemma ars222Delta_def : ars222Delta = 1 - 1 / (2 * dirk2Nu) := rfl

/-- Key cancellation `(1 - ars222Delta) * dirk2Nu = 1 / 2` for order-2 explicit quadrature. -/
theorem one_sub_ars222Delta_mul_dirk2Nu : (1 - ars222Delta) * dirk2Nu = 1 / 2 := by
  rw [ars222Delta_def]
  have hnu : dirk2Nu ≠ 0 := dirk2Nu_ne_zero
  field_simp
  ring

/-- The 3-stage (2-implicit, 2-explicit, order-2) stiffly accurate Ascher–Ruuth–Spiteri
IMEX-RK tableau `ARS(2,2,2)` with parameter `ν = dirk2Nu` and `δ = ars222Delta`. -/
noncomputable def ars222Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.val, j.val with
        | 1, 1 => dirk2Nu
        | 2, 1 => 1 - dirk2Nu
        | 2, 2 => dirk2Nu
        | _, _ => 0
      weights := fun i ↦ match i.val with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu
      nodes := fun i ↦ match i.val with | 0 => 0 | 1 => dirk2Nu | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.val, j.val with
        | 1, 0 => dirk2Nu
        | 2, 0 => ars222Delta
        | 2, 1 => 1 - ars222Delta
        | _, _ => 0
      weights := fun i ↦ match i.val with | 0 => ars222Delta | 1 => 1 - ars222Delta | _ => 0
      nodes := fun i ↦ match i.val with | 0 => 0 | 1 => dirk2Nu | _ => 1 }

/-- Definitional unfolding of `ars222Tableau`. -/
lemma ars222Tableau_def :
    ars222Tableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.val, j.val with
            | 1, 1 => dirk2Nu
            | 2, 1 => 1 - dirk2Nu
            | 2, 2 => dirk2Nu
            | _, _ => 0,
          fun i ↦ match i.val with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu,
          fun i ↦ match i.val with | 0 => 0 | 1 => dirk2Nu | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.val, j.val with
            | 1, 0 => dirk2Nu
            | 2, 0 => ars222Delta
            | 2, 1 => 1 - ars222Delta
            | _, _ => 0,
          fun i ↦ match i.val with | 0 => ars222Delta | 1 => 1 - ars222Delta | _ => 0,
          fun i ↦ match i.val with | 0 => 0 | 1 => dirk2Nu | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_zero_zero :
    ars222Tableau.implicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_zero_one :
    ars222Tableau.implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_zero_two :
    ars222Tableau.implicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_one_zero :
    ars222Tableau.implicit.matrix 1 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_one_one :
    ars222Tableau.implicit.matrix 1 1 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_one_two :
    ars222Tableau.implicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_two_zero :
    ars222Tableau.implicit.matrix 2 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_two_one :
    ars222Tableau.implicit.matrix 2 1 = 1 - dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_matrix_two_two :
    ars222Tableau.implicit.matrix 2 2 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_weights_zero :
    ars222Tableau.implicit.weights 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_weights_one :
    ars222Tableau.implicit.weights 1 = 1 - dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_weights_two :
    ars222Tableau.implicit.weights 2 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_nodes_zero :
    ars222Tableau.implicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_implicit_nodes_one :
    ars222Tableau.implicit.nodes 1 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_implicit_nodes_two :
    ars222Tableau.implicit.nodes 2 = 1 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_zero_zero :
    ars222Tableau.explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_zero_one :
    ars222Tableau.explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_zero_two :
    ars222Tableau.explicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_one_zero :
    ars222Tableau.explicit.matrix 1 0 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_one_one :
    ars222Tableau.explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_one_two :
    ars222Tableau.explicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_two_zero :
    ars222Tableau.explicit.matrix 2 0 = ars222Delta := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_two_one :
    ars222Tableau.explicit.matrix 2 1 = 1 - ars222Delta := rfl

@[simp, grind =] lemma ars222Tableau_explicit_matrix_two_two :
    ars222Tableau.explicit.matrix 2 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_weights_zero :
    ars222Tableau.explicit.weights 0 = ars222Delta := rfl

@[simp, grind =] lemma ars222Tableau_explicit_weights_one :
    ars222Tableau.explicit.weights 1 = 1 - ars222Delta := rfl

@[simp, grind =] lemma ars222Tableau_explicit_weights_two :
    ars222Tableau.explicit.weights 2 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_nodes_zero :
    ars222Tableau.explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma ars222Tableau_explicit_nodes_one :
    ars222Tableau.explicit.nodes 1 = dirk2Nu := rfl

@[simp, grind =] lemma ars222Tableau_explicit_nodes_two :
    ars222Tableau.explicit.nodes 2 = 1 := rfl

/-- `ars222Tableau` has shared stage nodes `c = ĉ`. -/
theorem ars222Tableau_hasSharedNodes : ars222Tableau.HasSharedNodes := rfl

/-- `ars222Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars222Tableau_isNodeConsistent : ars222Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars222Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_three]

/-- `ars222Tableau` is DIRK–explicit. -/
theorem ars222Tableau_isDIRKExplicit : ars222Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- `ars222Tableau` is stiffly accurate in both its implicit and explicit components. -/
theorem ars222Tableau_isStifflyAccurate : ars222Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

/-- `ars222Tableau` satisfies the classical and coupled order-2 IMEX Butcher conditions. -/
theorem ars222Tableau_isIMEXOrderTwo : ars222Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes ars222Tableau_hasSharedNodes,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, ars222Tableau_implicit_weights_zero,
    ars222Tableau_implicit_weights_one, ars222Tableau_implicit_weights_two,
    ars222Tableau_implicit_nodes_zero, ars222Tableau_implicit_nodes_one,
    ars222Tableau_implicit_nodes_two, ars222Tableau_explicit_weights_zero,
    ars222Tableau_explicit_weights_one, ars222Tableau_explicit_weights_two,
    ars222Tableau_explicit_nodes_zero, ars222Tableau_explicit_nodes_one,
    ars222Tableau_explicit_nodes_two]
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
  · linear_combination -dirk2Nu_sq
  · linear_combination one_sub_ars222Delta_mul_dirk2Nu

/-- `ars222Tableau` does not satisfy the order-3 IMEX Butcher conditions. -/
theorem not_ars222Tableau_isIMEXOrderThree : ¬ ars222Tableau.IsIMEXOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp
    ((IMEXButcherTableau.isIMEXOrderThree_iff.mp h).2.1)).2.1
  simp only [Fin.sum_univ_three, ars222Tableau_implicit_weights_zero,
    ars222Tableau_implicit_weights_one, ars222Tableau_implicit_weights_two,
    ars222Tableau_implicit_nodes_zero, ars222Tableau_implicit_nodes_one,
    ars222Tableau_implicit_nodes_two] at h3
  have hnu : dirk2Nu = 1 / 3 := by
    linear_combination -2 * h3 + (-2 * dirk2Nu - 2) * dirk2Nu_sq
  linarith [dirk2Nu_lt_one_third]

/-- Unconditional algebraic constraint preservation at the final stage of `ars222Tableau` for
singular block mass matrices `daeMassOp V P` when `dt ≠ 0` and `(N x).2 = 0`. -/
theorem ars222Tableau_snd_comp_last_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 3 → V × P} (hdt : dt ≠ 0) (hN : ∀ x, (N x).2 = 0)
    (hX : ars222Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) :
    ((LinearMap.snd ℝ V P).comp L) (X (Fin.last 2)) = 0 :=
  ars222Tableau.snd_comp_succ_eq_zero_of_first_col_zero ars222Tableau_isDIRKExplicit.1
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> exact dirk2Nu_ne_zero)
    hdt hN hX (Fin.last 1)

end ARS222
