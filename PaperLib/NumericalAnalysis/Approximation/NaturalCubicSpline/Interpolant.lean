module

public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline.Moments

/-!
# Natural Cubic Spline Interpolation Operator, Affine Exactness, and Continuity

Construction and algebraic/topological properties of the uniform natural cubic spline interpolation
operator $\mathcal{S}_n$ on $n + 2$ equidistant nodes of $[a, b]$ ($a < b$, $n \in \mathbb{N}$),
proved under standard Lean axioms:

1. **Cell polynomials and exterior slopes** (`splineCellPoly`, `splineLeftSlope`,
   `splineRightSlope`): the classical cubic moment formula on each subinterval
   $[\theta_r, \theta_{r+1}]$ and endpoint slopes $s'_+(a; y)$, $s'_-(b; y)$, together with
   nodal endpoint evaluations and affine slope identities.
2. **Global spline operator** (`naturalCubicSpline`): the $\mathbb{R}$-linear interpolation
   operator `(Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ)` with affine $C^1$ exterior extensions on
   $(-\infty, a)$ and $(b, \infty)$, satisfying cell-wise polynomial representation
   (`naturalCubicSpline_of_mem_Icc_cell`), exact nodal interpolation (`naturalCubicSpline_node`),
   affine and constant reproduction (`naturalCubicSpline_affine`, `naturalCubicSpline_const`), and
   global continuity on $\mathbb{R}$ (`continuous_naturalCubicSpline`).
3. **Positive and negative witnesses**: midpoint evaluation `11 / 16` of the `n = 1` bump on
   `[0, 2]` (strictly distinct from the piecewise linear value `1 / 2`), failure of quadratic
   polynomial reproduction under natural boundary conditions (`5 / 16 ≠ 1 / 4` for $t^2$ on
   `[0, 2]`), and `n = 1` and `n = 0` affine exactness witnesses.

## Main declarations

* `NumericalAnalysis.splineCellPoly`, `NumericalAnalysis.splineCellPoly_left_endpoint`,
  `NumericalAnalysis.splineCellPoly_right_endpoint`.
* `NumericalAnalysis.splineLeftSlope`, `NumericalAnalysis.splineLeftSlope_affine`,
  `NumericalAnalysis.splineRightSlope`, `NumericalAnalysis.splineRightSlope_affine`.
* `NumericalAnalysis.naturalCubicSpline`, `NumericalAnalysis.naturalCubicSpline_of_mem_Icc_cell`,
  `NumericalAnalysis.naturalCubicSpline_node`, `NumericalAnalysis.naturalCubicSpline_affine`,
  `NumericalAnalysis.naturalCubicSpline_const`, `NumericalAnalysis.continuous_naturalCubicSpline`.
* `NumericalAnalysis.naturalCubicSpline_witness_fin3_bump_half`,
  `NumericalAnalysis.naturalCubicSpline_witness_fin3_bump_ne_linear`,
  `NumericalAnalysis.naturalCubicSpline_witness_quadratic_not_exact`,
  `NumericalAnalysis.naturalCubicSpline_witness_fin3_affine`,
  `NumericalAnalysis.naturalCubicSpline_witness_fin2_affine`.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### 1. Natural Cubic Spline Interpolation Operator -/

section SplineOperator

/-- Cubic polynomial formula on cell `[θ_{r.castSucc}, θ_{r.succ}]` induced by `y` and its
natural moments `M = splineMoments a b n y`. -/
noncomputable def splineCellPoly (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t :=
    let M := splineMoments a b n y
    let h := equidistantStep a b n
    let θL := equidistantNode a b n r.castSucc
    let θR := equidistantNode a b n r.succ
    M r.castSucc * (θR - t) ^ 3 / (6 * h) +
      M r.succ * (t - θL) ^ 3 / (6 * h) +
      (y r.castSucc - M r.castSucc * h ^ 2 / 6) * (θR - t) / h +
      (y r.succ - M r.succ * h ^ 2 / 6) * (t - θL) / h
  map_add' y₁ y₂ := by ext t; simp only [map_add, Pi.add_apply]; ring
  map_smul' c y := by
    ext t; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineCellPoly`. -/
theorem splineCellPoly_def (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) :
    splineCellPoly a b n r y = fun t ↦
      let M := splineMoments a b n y
      let h := equidistantStep a b n
      let θL := equidistantNode a b n r.castSucc
      let θR := equidistantNode a b n r.succ
      M r.castSucc * (θR - t) ^ 3 / (6 * h) +
        M r.succ * (t - θL) ^ 3 / (6 * h) +
        (y r.castSucc - M r.castSucc * h ^ 2 / 6) * (θR - t) / h +
        (y r.succ - M r.succ * h ^ 2 / 6) * (t - θL) / h := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.splineCellPoly`. -/
@[simp, grind =]
theorem splineCellPoly_apply (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ)
    (t : ℝ) :
    splineCellPoly a b n r y t =
      splineMoments a b n y r.castSucc * (equidistantNode a b n r.succ - t) ^ 3 /
          (6 * equidistantStep a b n) +
        splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) ^ 3 /
          (6 * equidistantStep a b n) +
        (y r.castSucc - splineMoments a b n y r.castSucc * equidistantStep a b n ^ 2 / 6) *
          (equidistantNode a b n r.succ - t) / equidistantStep a b n +
        (y r.succ - splineMoments a b n y r.succ * equidistantStep a b n ^ 2 / 6) *
          (t - equidistantNode a b n r.castSucc) / equidistantStep a b n := by rfl

/-- Left-endpoint nodal evaluation of `NumericalAnalysis.splineCellPoly` when `a < b`. -/
theorem splineCellPoly_left_endpoint {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1))
    (y : Fin (n + 2) → ℝ) :
    splineCellPoly a b n r y (equidistantNode a b n r.castSucc) = y r.castSucc := by
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  rw [splineCellPoly_apply, equidistantNode_sub_castSucc, sub_self]; field_simp; ring

/-- Right-endpoint nodal evaluation of `NumericalAnalysis.splineCellPoly` when `a < b`. -/
theorem splineCellPoly_right_endpoint {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1))
    (y : Fin (n + 2) → ℝ) :
    splineCellPoly a b n r y (equidistantNode a b n r.succ) = y r.succ := by
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  rw [splineCellPoly_apply, equidistantNode_sub_castSucc, sub_self]; field_simp; ring

/-- Right-hand first derivative `s'_+(a)` at the left endpoint `a`. -/
noncomputable def splineLeftSlope (a b : ℝ) (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun y :=
    let M := splineMoments a b n y
    let h := equidistantStep a b n
    (y (0 : Fin (n + 1)).succ - y 0) / h - h / 6 * (2 * M 0 + M (0 : Fin (n + 1)).succ)
  map_add' y₁ y₂ := by simp only [map_add, Pi.add_apply]; ring
  map_smul' c y := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineLeftSlope`. -/
theorem splineLeftSlope_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineLeftSlope a b n y =
      (y (0 : Fin (n + 1)).succ - y 0) / equidistantStep a b n -
        equidistantStep a b n / 6 *
          (2 * splineMoments a b n y 0 + splineMoments a b n y (0 : Fin (n + 1)).succ) := by rfl

/-- On affine nodal samples `y r = c₀ + c₁ * θ_r` with `a < b`, `splineLeftSlope` equals `c₁`. -/
theorem splineLeftSlope_affine {a b : ℝ} (hab : a < b) (n : ℕ) (c₀ c₁ : ℝ) :
    splineLeftSlope a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) = c₁ := by
  have hM := splineMoments_affine a b n c₀ c₁
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  rw [splineLeftSlope_def, hM]
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, equidistantNode_zero,
    equidistantNode_succ, Fin.castSucc_zero]
  have hdiff : (c₀ + c₁ * (a + equidistantStep a b n)) - (c₀ + c₁ * a) =
      c₁ * equidistantStep a b n := by ring
  rw [hdiff, mul_div_cancel_right₀ _ hne]

/-- Left-hand first derivative `s'_-(b)` at the right endpoint `b`. -/
noncomputable def splineRightSlope (a b : ℝ) (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun y :=
    let M := splineMoments a b n y
    let h := equidistantStep a b n
    (y (Fin.last (n + 1)) - y (Fin.last n).castSucc) / h +
      h / 6 * (M (Fin.last n).castSucc + 2 * M (Fin.last (n + 1)))
  map_add' y₁ y₂ := by simp only [map_add, Pi.add_apply]; ring
  map_smul' c y := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineRightSlope`. -/
theorem splineRightSlope_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineRightSlope a b n y =
      (y (Fin.last (n + 1)) - y (Fin.last n).castSucc) / equidistantStep a b n +
        equidistantStep a b n / 6 *
          (splineMoments a b n y (Fin.last n).castSucc +
            2 * splineMoments a b n y (Fin.last (n + 1))) := by rfl

/-- On affine nodal samples `y r = c₀ + c₁ * θ_r` with `a < b`, `splineRightSlope` equals `c₁`. -/
theorem splineRightSlope_affine {a b : ℝ} (hab : a < b) (n : ℕ) (c₀ c₁ : ℝ) :
    splineRightSlope a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) = c₁ := by
  have hM := splineMoments_affine a b n c₀ c₁
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  rw [splineRightSlope_def, hM]
  simp only [Pi.zero_apply, mul_zero, add_zero, equidistantNode_last]
  have hsub := equidistantNode_sub_castSucc a b n (Fin.last n)
  rw [Fin.succ_last, equidistantNode_last] at hsub
  have hdiff : (c₀ + c₁ * b) - (c₀ + c₁ * equidistantNode a b n (Fin.last n).castSucc) =
      c₁ * equidistantStep a b n := by
    calc (c₀ + c₁ * b) - (c₀ + c₁ * equidistantNode a b n (Fin.last n).castSucc)
        = c₁ * (b - equidistantNode a b n (Fin.last n).castSucc) := by ring
      _ = c₁ * equidistantStep a b n := by rw [hsub]
  rw [hdiff, mul_div_cancel_right₀ _ hne]

/-- Natural cubic spline interpolation operator on `n + 2` equidistant nodes of `[a, b]` with
affine $C^1$ extension on `(-∞, a)` and `(b, ∞)`. -/
noncomputable def naturalCubicSpline (a b : ℝ) (n : ℕ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t :=
    if t < a then y 0 + splineLeftSlope a b n y * (t - a)
    else if b < t then y (Fin.last (n + 1)) + splineRightSlope a b n y * (t - b)
    else splineCellPoly a b n (equidistantCell a b n t) y t
  map_add' y₁ y₂ := by
    ext t
    by_cases h1 : t < a
    · simp only [Pi.add_apply, map_add, h1, ↓reduceIte]; ring
    · by_cases h2 : b < t
      · simp only [Pi.add_apply, map_add, h1, h2, ↓reduceIte]; ring
      · simp only [Pi.add_apply, map_add, h1, h2, ↓reduceIte]
  map_smul' c y := by
    ext t
    by_cases h1 : t < a
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, h1, ↓reduceIte]; ring
    · by_cases h2 : b < t
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, h1, h2, ↓reduceIte]
        ring
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, h1, h2, ↓reduceIte]

/-- Definitional expansion of `NumericalAnalysis.naturalCubicSpline`. -/
theorem naturalCubicSpline_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) (t : ℝ) :
    naturalCubicSpline a b n y t =
      if t < a then y 0 + splineLeftSlope a b n y * (t - a)
      else if b < t then y (Fin.last (n + 1)) + splineRightSlope a b n y * (t - b)
      else splineCellPoly a b n (equidistantCell a b n t) y t := by rfl

/-- Left exterior formula for `NumericalAnalysis.naturalCubicSpline` on `(-∞, a)`. -/
theorem naturalCubicSpline_of_lt_left {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t < a) :
    naturalCubicSpline a b n y t = y 0 + splineLeftSlope a b n y * (t - a) := by
  simp only [naturalCubicSpline_def, ht, ↓reduceIte]

/-- Right exterior formula for `NumericalAnalysis.naturalCubicSpline` on `(b, ∞)` when `a ≤ b`. -/
theorem naturalCubicSpline_of_gt_right {a b : ℝ} (hab : a ≤ b) {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : b < t) :
    naturalCubicSpline a b n y t =
      y (Fin.last (n + 1)) + splineRightSlope a b n y * (t - b) := by
  have hnot : ¬ t < a := not_lt.mpr (hab.trans ht.le)
  simp only [naturalCubicSpline_def, hnot, ht, ↓reduceIte]

/-- Cell representation of `NumericalAnalysis.naturalCubicSpline` on `[a, b]`. -/
theorem naturalCubicSpline_of_mem_Icc {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    naturalCubicSpline a b n y t = splineCellPoly a b n (equidistantCell a b n t) y t := by
  have h1 : ¬ t < a := not_lt.mpr ht.1
  have h2 : ¬ b < t := not_lt.mpr ht.2
  simp only [naturalCubicSpline_def, h1, h2, ↓reduceIte]

/-- Cell-wise polynomial representation on every closed cell `[θ_{r.castSucc}, θ_{r.succ}]`
when `a < b`. -/
theorem naturalCubicSpline_of_mem_Icc_cell {a b : ℝ} (hab : a < b) {n : ℕ} (y : Fin (n + 2) → ℝ)
    (r : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)) :
    naturalCubicSpline a b n y t = splineCellPoly a b n r y t := by
  have ha : a ≤ t := (equidistantNode_mem_Icc hab.le n r.castSucc).1.trans ht.1
  have hb : t ≤ b := ht.2.trans (equidistantNode_mem_Icc hab.le n r.succ).2
  rw [naturalCubicSpline_of_mem_Icc y ⟨ha, hb⟩]
  rcases ht.2.eq_or_lt with rfl | hlt
  · by_cases hr : (r : ℕ) < n
    · let r' : Fin (n + 1) := ⟨(r : ℕ) + 1, Nat.succ_lt_succ hr⟩
      have hr'_left : equidistantNode a b n r'.castSucc = equidistantNode a b n r.succ := by
        simp [equidistantNode_def, r']
      have hico : equidistantNode a b n r.succ ∈
          Set.Ico (equidistantNode a b n r'.castSucc) (equidistantNode a b n r'.succ) := by
        rw [hr'_left]
        exact ⟨le_rfl, equidistantNode_castSucc_lt_succ hab n r'⟩
      rw [equidistantCell_of_mem_Ico hab n r' hico, ← hr'_left,
        splineCellPoly_left_endpoint hab n r', hr'_left, splineCellPoly_right_endpoint hab n r]
      congr 1
    · have hrlast : r = Fin.last n := by ext; simp only [Fin.val_last]; omega
      subst hrlast
      rw [Fin.succ_last, equidistantNode_last, equidistantCell_right_endpoint hab n]
  · rw [equidistantCell_of_mem_Ico hab n r ⟨ht.1, hlt⟩]

/-- Nodal interpolation property: `naturalCubicSpline a b n y (equidistantNode a b n r) = y r`
for every `r : Fin (n + 2)` when `a < b`. -/
@[simp, grind =]
theorem naturalCubicSpline_node {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ)
    (r : Fin (n + 2)) :
    naturalCubicSpline a b n y (equidistantNode a b n r) = y r := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · rw [← Fin.succ_last]
    have hmem : equidistantNode a b n (Fin.last n).succ ∈
        Set.Icc (equidistantNode a b n (Fin.last n).castSucc)
          (equidistantNode a b n (Fin.last n).succ) :=
      ⟨(equidistantNode_castSucc_lt_succ hab n (Fin.last n)).le, le_rfl⟩
    rw [naturalCubicSpline_of_mem_Icc_cell hab y (Fin.last n) hmem,
      splineCellPoly_right_endpoint hab n (Fin.last n)]
  · have hmem : equidistantNode a b n i.castSucc ∈
        Set.Icc (equidistantNode a b n i.castSucc) (equidistantNode a b n i.succ) :=
      ⟨le_rfl, (equidistantNode_castSucc_lt_succ hab n i).le⟩
    rw [naturalCubicSpline_of_mem_Icc_cell hab y i hmem, splineCellPoly_left_endpoint hab n i]

/-- Left closed-ray formula for `NumericalAnalysis.naturalCubicSpline` on `(-∞, a]` when `a < b`. -/
theorem naturalCubicSpline_of_le_left {a b : ℝ} (hab : a < b) {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t ≤ a) :
    naturalCubicSpline a b n y t = y 0 + splineLeftSlope a b n y * (t - a) := by
  rcases ht.eq_or_lt with hta | hlt
  · simpa [hta] using naturalCubicSpline_node hab n y 0
  · exact naturalCubicSpline_of_lt_left y hlt

/-- Right closed-ray formula for `NumericalAnalysis.naturalCubicSpline` on `[b, ∞)` when `a < b`. -/
theorem naturalCubicSpline_of_ge_right {a b : ℝ} (hab : a < b) {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : b ≤ t) :
    naturalCubicSpline a b n y t =
      y (Fin.last (n + 1)) + splineRightSlope a b n y * (t - b) := by
  rcases ht.eq_or_lt with hbt | hlt
  · simpa [← hbt] using naturalCubicSpline_node hab n y (Fin.last (n + 1))
  · exact naturalCubicSpline_of_gt_right hab.le y hlt

/-- Exact affine reproduction: if `y r = c₀ + c₁ * equidistantNode a b n r` and `a < b`, then
`naturalCubicSpline a b n y t = c₀ + c₁ * t` for every `t : ℝ`. -/
theorem naturalCubicSpline_affine {a b : ℝ} (hab : a < b) (n : ℕ) (c₀ c₁ : ℝ) (t : ℝ) :
    naturalCubicSpline a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) t = c₀ + c₁ * t := by
  let y : Fin (n + 2) → ℝ := fun r ↦ c₀ + c₁ * equidistantNode a b n r
  have hM : splineMoments a b n y = 0 := splineMoments_affine a b n c₀ c₁
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  by_cases hlt : t < a
  · rw [naturalCubicSpline_of_lt_left y hlt, splineLeftSlope_affine hab n c₀ c₁]
    simp only [y, equidistantNode_zero]; ring
  · by_cases hgt : b < t
    · rw [naturalCubicSpline_of_gt_right hab.le y hgt, splineRightSlope_affine hab n c₀ c₁]
      simp only [y, equidistantNode_last]; ring
    · push Not at hlt hgt
      have hcell := mem_Icc_equidistantCell hab n ⟨hlt, hgt⟩
      let r := equidistantCell a b n t
      rw [naturalCubicSpline_of_mem_Icc_cell hab y r hcell, splineCellPoly_apply, hM]
      simp only [y, Pi.zero_apply, zero_mul, zero_div, zero_add, sub_zero]
      rw [equidistantNode_succ a b n r]
      field_simp; ring

/-- Constant reproduction: for `a < b`, `naturalCubicSpline a b n (fun _ ↦ c) t = c` on `ℝ`. -/
@[simp]
theorem naturalCubicSpline_const {a b : ℝ} (hab : a < b) (n : ℕ) (c : ℝ) (t : ℝ) :
    naturalCubicSpline a b n (fun _ ↦ c) t = c := by
  simpa using naturalCubicSpline_affine hab n c 0 t

/-- Global continuity of `NumericalAnalysis.naturalCubicSpline a b n y` on `ℝ` when `a < b`. -/
theorem continuous_naturalCubicSpline {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    Continuous (naturalCubicSpline a b n y) := by
  let S : Option (Option (Fin (n + 1))) → Set ℝ := fun idx ↦
    match idx with
    | none => Set.Iic a
    | some none => Set.Ici b
    | some (some r) => Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)
  have hclosed : ∀ idx, IsClosed (S idx) := by
    intro idx
    rcases idx with _ | (_ | r)
    · exact isClosed_Iic
    · exact isClosed_Ici
    · exact isClosed_Icc
  have hcov : ⋃ idx, S idx = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hta : t ≤ a
    · exact ⟨none, hta⟩
    · by_cases hbt : b ≤ t
      · exact ⟨some none, hbt⟩
      · push Not at hta hbt
        exact ⟨some (some (equidistantCell a b n t)),
          mem_Icc_equidistantCell hab n ⟨hta.le, hbt.le⟩⟩
  have hcont : ∀ idx, ContinuousOn (naturalCubicSpline a b n y) (S idx) := by
    intro idx
    rcases idx with _ | (_ | r)
    · refine (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        : Continuous (fun t ↦ y 0 + splineLeftSlope a b n y * (t - a))).continuousOn.congr
        fun t ht ↦ naturalCubicSpline_of_le_left hab y ht
    · refine (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        : Continuous (fun t ↦ y (Fin.last (n + 1)) +
          splineRightSlope a b n y * (t - b))).continuousOn.congr
        fun t ht ↦ naturalCubicSpline_of_ge_right hab y ht
    · refine (Continuous.continuousOn (f := splineCellPoly a b n r y) ?_).congr
        fun t ht ↦ naturalCubicSpline_of_mem_Icc_cell hab y r ht
      simp only [splineCellPoly_def]
      refine ((((continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).div_const _).add
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).div_const _)).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)).add
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
  exact (locallyFinite_of_finite S).continuous hcov hclosed hcont

end SplineOperator

/-! ### 2. Positive and Negative Interpolation Witnesses -/

section InterpolantWitnesses

/-- Midpoint and nodal evaluation of the `n = 1` natural cubic spline bump on `[0, 2]`:
`naturalCubicSpline 0 2 1 ![0, 1, 0] (1 / 2) = 11 / 16`. -/
theorem naturalCubicSpline_witness_fin3_bump_half :
    naturalCubicSpline 0 2 1 ![0, 1, 0] 0 = 0 ∧
      naturalCubicSpline 0 2 1 ![0, 1, 0] 1 = 1 ∧
      naturalCubicSpline 0 2 1 ![0, 1, 0] 2 = 0 ∧
      naturalCubicSpline 0 2 1 ![0, 1, 0] (1 / 2) = 11 / 16 := by
  have hab : (0 : ℝ) < 2 := by norm_num
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hn0 : equidistantNode 0 2 1 0 = 0 := equidistantNode_zero 0 2 1
  have hn1 : equidistantNode 0 2 1 1 = 1 := by rw [equidistantNode_def, hstep]; norm_num
  have hn2 : equidistantNode 0 2 1 2 = 2 := equidistantNode_last 0 2 1
  have hs : (0 : Fin 2).succ = 1 := rfl
  have hmem : (1 / 2 : ℝ) ∈
      Set.Icc (equidistantNode 0 2 1 (0 : Fin 2).castSucc)
        (equidistantNode 0 2 1 (0 : Fin 2).succ) := by
    rw [Fin.castSucc_zero, hn0, hs, hn1]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hn0] using naturalCubicSpline_node hab 1 ![0, 1, 0] 0
  · simpa [hn1] using naturalCubicSpline_node hab 1 ![0, 1, 0] 1
  · simpa [hn2] using naturalCubicSpline_node hab 1 ![0, 1, 0] 2
  · rw [naturalCubicSpline_of_mem_Icc_cell hab ![0, 1, 0] 0 hmem, splineCellPoly_apply,
      splineMoments_witness_fin3_bump.1, hstep, Fin.castSucc_zero, hn0, hs, hn1]
    norm_num

/-- Negative witness distinguishing cubic spline interpolation from piecewise linear interpolation:
on `[0, 2]` with `n = 1` and bump data `![0, 1, 0]`, the midpoint value `11 / 16` differs from
`1 / 2`. -/
theorem naturalCubicSpline_witness_fin3_bump_ne_linear :
    naturalCubicSpline 0 2 1 ![0, 1, 0] (1 / 2) ≠ 1 / 2 := by
  rw [naturalCubicSpline_witness_fin3_bump_half.2.2.2]
  norm_num

/-- Sharpness witness for polynomial reproduction under natural boundary conditions: on `[0, 2]`
with `n = 1`, nodal samples `![0, 1, 4]` of the quadratic `t ↦ t ^ 2` yield moments `![0, 3, 0]`
and midpoint value `5 / 16 ≠ (1 / 2) ^ 2`, showing degree-`2` polynomials are not reproduced. -/
theorem naturalCubicSpline_witness_quadratic_not_exact :
    splineMoments 0 2 1 ![0, 1, 4] = ![0, 3, 0] ∧
      naturalCubicSpline 0 2 1 ![0, 1, 4] (1 / 2) = 5 / 16 ∧
      naturalCubicSpline 0 2 1 ![0, 1, 4] (1 / 2) ≠ (1 / 2 : ℝ) ^ 2 := by
  have hab : (0 : ℝ) < 2 := by norm_num
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hn0 : equidistantNode 0 2 1 0 = 0 := equidistantNode_zero 0 2 1
  have hn1 : equidistantNode 0 2 1 1 = 1 := by rw [equidistantNode_def, hstep]; norm_num
  have hs : (0 : Fin 2).succ = 1 := rfl
  have hM : splineMoments 0 2 1 ![0, 1, 4] = ![0, 3, 0] := by
    symm
    refine eq_splineMoments_of_tridiag rfl rfl fun i ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    have hi0 : (0 : Fin 1).castSucc.castSucc = 0 := rfl
    have hi1 : (0 : Fin 1).castSucc.succ = 1 := rfl
    have hi2 : (0 : Fin 1).succ.succ = 2 := rfl
    rw [hstep, hi0, hi1, hi2]; norm_num
  have hmem : (1 / 2 : ℝ) ∈
      Set.Icc (equidistantNode 0 2 1 (0 : Fin 2).castSucc)
        (equidistantNode 0 2 1 (0 : Fin 2).succ) := by
    rw [Fin.castSucc_zero, hn0, hs, hn1]; norm_num
  have hval : naturalCubicSpline 0 2 1 ![0, 1, 4] (1 / 2) = 5 / 16 := by
    rw [naturalCubicSpline_of_mem_Icc_cell hab ![0, 1, 4] 0 hmem, splineCellPoly_apply,
      hM, hstep, Fin.castSucc_zero, hn0, hs, hn1]
    norm_num
  exact ⟨hM, hval, by rw [hval]; norm_num⟩

/-- Affine reproduction witness: on `[0, 2]` with `n = 1`, interpolating `![0, 1, 2]` yields
`M = 0` and recovers `id` everywhere on `ℝ`. -/
theorem naturalCubicSpline_witness_fin3_affine (t : ℝ) :
    splineMoments 0 2 1 ![0, 1, 2] = ![0, 0, 0] ∧
      naturalCubicSpline 0 2 1 ![0, 1, 2] t = t := by
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hy : (fun r : Fin 3 ↦ (0 : ℝ) + 1 * equidistantNode 0 2 1 r) = ![0, 1, 2] := by
    ext r; fin_cases r <;> simp [equidistantNode_def, hstep]
  have hM : splineMoments 0 2 1 ![0, 1, 2] = ![0, 0, 0] := by
    rw [← hy, splineMoments_affine]; ext r; fin_cases r <;> rfl
  refine ⟨hM, ?_⟩
  rw [← hy, naturalCubicSpline_affine (by norm_num : (0 : ℝ) < 2) 1 0 1 t]; ring

/-- Base-case `n = 0` witness on `[0, 1]`: `splineMoments 0 1 0 ![2, 5] = ![0, 0]` and
`naturalCubicSpline 0 1 0 ![2, 5] t = 2 + 3 * t` on `ℝ`. -/
theorem naturalCubicSpline_witness_fin2_affine (t : ℝ) :
    splineMoments 0 1 0 ![2, 5] = ![0, 0] ∧
      naturalCubicSpline 0 1 0 ![2, 5] t = 2 + 3 * t := by
  have hstep : equidistantStep 0 1 0 = 1 := by rw [equidistantStep_def]; norm_num
  have hy : (fun r : Fin 2 ↦ (2 : ℝ) + 3 * equidistantNode 0 1 0 r) = ![2, 5] := by
    ext r; fin_cases r <;> simp [equidistantNode_def, hstep]; norm_num
  refine ⟨splineMoments_zero_n 0 1 ![2, 5], ?_⟩
  rw [← hy, naturalCubicSpline_affine (by norm_num : (0 : ℝ) < 1) 0 2 3 t]

end InterpolantWitnesses

end NumericalAnalysis
