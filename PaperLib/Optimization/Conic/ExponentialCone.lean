module

public import PaperLib.Optimization.Conic.ProperCone

/-!
# Primal and Dual Exponential Cones and Entropy–Softplus Epigraphs

This module develops the geometric, topological, Hilbert-duality, and conic-epigraph theory of the
three-dimensional primal and dual exponential cones in `EuclideanSpace ℝ (Fin 3)`:

1. **Three-dimensional coordinate triples**: `ProperCone.expTriple` embeds `(x, y, z) : ℝ × ℝ × ℝ`
   into `EuclideanSpace ℝ (Fin 3)` with coordinate projections, extensionality, linearity,
   Euclidean inner product, squared norm, and continuity lemmas.
2. **Primal exponential cone**: `ProperCone.expConeSet` and `ProperCone.exponentialCone` formalize
   the closed pointed convex cone
   `K_exp = {(x, y, z) | (0 < y ∧ y * exp (x / y) ≤ z) ∨ (x ≤ 0 ∧ y = 0 ∧ 0 ≤ z)}`, establishing
   coordinate nonnegativity, the universal quadratic bound `max x 0 ^ 2 ≤ 2 * y * z`, sequential
   closedness across the singular ray `y = 0`, conic scaling, and perspective convexity.
3. **Salience, interior, regularity, and non-self-duality**: `ProperCone.exponentialCone` is
   salient, has open interior `{(x, y, z) | 0 < y ∧ y * exp (x / y) < z}`, is solid and regular,
   and fails to be Hilbert self-dual.
4. **Dual exponential cone and exact Hilbert duality**: `ProperCone.dualExpConeSet` and
   `ProperCone.dualExponentialCone` formalize
   `K_exp^* = {(u, v, w) | (u < 0 ∧ 0 ≤ w ∧ -u * exp (v / u - 1) ≤ w) ∨ (u = 0 ∧ 0 ≤ v ∧ 0 ≤ w)}`,
   proving `ProperCone.innerDual (exponentialCone : Set _) = dualExponentialCone`, involutive
   biduality, regularity, non-self-duality, and the exact dual interior formula.
5. **Conic epigraph characterizations**: exact Clarabel/CVXPY conic reformulations for `exp x ≤ z`,
   `x ≤ log z` (`0 < z`), relative entropy `x * log (x / y) ≤ t` (`0 < x`, `0 < y`), two-cone
   softplus `log (1 + exp z) ≤ t` with `IsLeast` optimality, and finite-index log-sum-exp
   `log (∑ i, exp (z i)) ≤ t` (`[Nonempty ι]`) with `IsLeast` optimality, alongside concrete
   primal and dual interior, smooth-boundary, recession-ray, and exterior benchmark witnesses.

## Main declarations

- `ProperCone.expTriple`, `ProperCone.expConeSet`, `ProperCone.exponentialCone`,
  `ProperCone.dualExpConeSet`, `ProperCone.dualExponentialCone`.
- `ProperCone.max_fst_sq_le_two_mul_of_mem_expConeSet`, `ProperCone.isClosed_expConeSet`,
  `ProperCone.mem_interior_exponentialCone_iff`, `ProperCone.isSalient_exponentialCone`,
  `ProperCone.isSolid_exponentialCone`, `ProperCone.isRegular_exponentialCone`,
  `ProperCone.not_isSelfDual_exponentialCone`.
- `ProperCone.innerDual_exponentialCone`, `ProperCone.innerDual_dualExponentialCone`,
  `ProperCone.isRegular_dualExponentialCone`, `ProperCone.not_isSelfDual_dualExponentialCone`,
  `ProperCone.mem_interior_dualExponentialCone_iff`.
- `ProperCone.exp_le_iff_expTriple_mem_exponentialCone`,
  `ProperCone.le_log_iff_expTriple_mem_exponentialCone`,
  `ProperCone.relEntropy_le_iff_expTriple_mem_exponentialCone`,
  `ProperCone.log_one_add_exp_le_iff_exists_exponentialCone`,
  `ProperCone.isLeast_softplus_epigraph`,
  `ProperCone.log_sum_exp_le_iff_exists_exponentialCone`,
  `ProperCone.isLeast_log_sum_exp_epigraph`.

## References

* Hao Zhu, Joschka Boedecker, *Generation of Custom Solvers in Rust for Convex Optimization*,
  arXiv:2609.13875 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProperCone

/-! ### Three-dimensional Euclidean coordinate triples -/

section ExpTriple

/-- Coordinate constructor `(x, y, z) ↦ !₂[x, y, z]` in `EuclideanSpace ℝ (Fin 3)` for exponential
cone triples. -/
noncomputable def expTriple (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `ProperCone.expTriple`. -/
lemma expTriple_def (x y z : ℝ) : expTriple x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- Zeroth coordinate of `ProperCone.expTriple x y z`. -/
@[simp, grind =] lemma expTriple_apply_zero (x y z : ℝ) : expTriple x y z 0 = x := rfl

/-- First coordinate of `ProperCone.expTriple x y z`. -/
@[simp, grind =] lemma expTriple_apply_one (x y z : ℝ) : expTriple x y z 1 = y := rfl

/-- Second coordinate of `ProperCone.expTriple x y z`. -/
@[simp, grind =] lemma expTriple_apply_two (x y z : ℝ) : expTriple x y z 2 = z := rfl

/-- Every vector `v : EuclideanSpace ℝ (Fin 3)` equals `expTriple (v 0) (v 1) (v 2)`. -/
theorem eq_expTriple (v : EuclideanSpace ℝ (Fin 3)) : v = expTriple (v 0) (v 1) (v 2) := by
  ext i; fin_cases i <;> rfl

/-- Coordinate injectivity characterization for `ProperCone.expTriple`. -/
theorem expTriple_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    expTriple x₁ y₁ z₁ = expTriple x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦
    ⟨by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
     by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h,
     by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h⟩,
   by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- `expTriple 0 0 0` is the origin of `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem expTriple_zero : expTriple 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- `expTriple x y z = 0` holds if and only if all three coordinates vanish. -/
@[simp] theorem expTriple_eq_zero_iff {x y z : ℝ} :
    expTriple x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by rw [← expTriple_zero, expTriple_inj]

/-- Coordinatewise addition formula for `ProperCone.expTriple`. -/
@[simp] theorem expTriple_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    expTriple x₁ y₁ z₁ + expTriple x₂ y₂ z₂ = expTriple (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise subtraction formula for `ProperCone.expTriple`. -/
@[simp] theorem expTriple_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    expTriple x₁ y₁ z₁ - expTriple x₂ y₂ z₂ = expTriple (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise negation formula for `ProperCone.expTriple`. -/
@[simp] theorem expTriple_neg (x y z : ℝ) : -expTriple x y z = expTriple (-x) (-y) (-z) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise real scalar multiplication formula for `ProperCone.expTriple`. -/
@[simp] theorem expTriple_smul (c x y z : ℝ) :
    c • expTriple x y z = expTriple (c * x) (c * y) (c * z) := by
  ext i; fin_cases i <;> rfl

/-- Euclidean inner product of two `ProperCone.expTriple` vectors. -/
@[simp] theorem inner_expTriple (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (expTriple x₁ y₁ z₁) (expTriple x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [expTriple_apply_zero, expTriple_apply_one, expTriple_apply_two, RCLike.inner_apply,
    RCLike.conj_to_real]
  ring

/-- Squared Euclidean norm of `ProperCone.expTriple x y z`. -/
theorem norm_expTriple_sq (x y z : ℝ) :
    ‖expTriple x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_expTriple]
  ring

/-- Continuity of the uncurried triple map `(x, y, z) ↦ expTriple x y z` on `ℝ × ℝ × ℝ`. -/
theorem continuous_expTriple :
    Continuous fun p : ℝ × ℝ × ℝ ↦ expTriple p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ expTriple p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        p.1 • expTriple 1 0 0 + p.2.1 • expTriple 0 1 0 + p.2.2 • expTriple 0 0 1 := by
    ext p i; fin_cases i <;> simp
  rw [heq]
  fun_prop

private lemma norm_expTriple_zero_mid {δ : ℝ} (hδ : 0 ≤ δ) : ‖expTriple 0 δ 0‖ = δ :=
  (sq_eq_sq₀ (norm_nonneg _) hδ).mp (by rw [norm_expTriple_sq]; ring)

private lemma norm_expTriple_zero_right {δ : ℝ} (hδ : 0 ≤ δ) : ‖expTriple 0 0 δ‖ = δ :=
  (sq_eq_sq₀ (norm_nonneg _) hδ).mp (by rw [norm_expTriple_sq]; ring)

private lemma norm_expTriple_left_zero {δ : ℝ} (hδ : 0 ≤ δ) : ‖expTriple δ 0 0‖ = δ :=
  (sq_eq_sq₀ (norm_nonneg _) hδ).mp (by rw [norm_expTriple_sq]; ring)

end ExpTriple

/-! ### Primal exponential cone: quadratic bound, closedness, and perspective convexity -/

section PrimalExponentialCone

/-- Underlying subset in `EuclideanSpace ℝ (Fin 3)` of the primal exponential cone:
`{(x, y, z) | (0 < y ∧ y * exp (x / y) ≤ z) ∨ (x ≤ 0 ∧ y = 0 ∧ 0 ≤ z)}`. -/
def expConeSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (0 < v 1 ∧ v 1 * Real.exp (v 0 / v 1) ≤ v 2) ∨ (v 0 ≤ 0 ∧ v 1 = 0 ∧ 0 ≤ v 2)}

/-- Definitional unfolding of `ProperCone.expConeSet`. -/
lemma expConeSet_def :
    expConeSet =
      {v : EuclideanSpace ℝ (Fin 3) |
        (0 < v 1 ∧ v 1 * Real.exp (v 0 / v 1) ≤ v 2) ∨ (v 0 ≤ 0 ∧ v 1 = 0 ∧ 0 ≤ v 2)} := rfl

/-- Membership characterization for `ProperCone.expConeSet`. -/
@[simp, grind =] lemma mem_expConeSet_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ expConeSet ↔
      (0 < v 1 ∧ v 1 * Real.exp (v 0 / v 1) ≤ v 2) ∨ (v 0 ≤ 0 ∧ v 1 = 0 ∧ 0 ≤ v 2) := .rfl

/-- Every vector `v ∈ expConeSet` has nonnegative middle coordinate `0 ≤ v 1`. -/
theorem snd_nonneg_of_mem_expConeSet {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ expConeSet) :
    0 ≤ v 1 :=
  hv.elim (fun h ↦ h.1.le) (fun h ↦ h.2.1.ge)

/-- Every vector `v ∈ expConeSet` has nonnegative last coordinate `0 ≤ v 2`. -/
theorem trd_nonneg_of_mem_expConeSet {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ expConeSet) :
    0 ≤ v 2 :=
  hv.elim (fun h ↦ (mul_pos h.1 (Real.exp_pos _)).le.trans h.2) (fun h ↦ h.2.2)

/-- Universal rotated-quadratic bound on `ProperCone.expConeSet`: every `v ∈ expConeSet` satisfies
`max (v 0) 0 ^ 2 ≤ 2 * v 1 * v 2`, controlling positive first coordinates across the singular limit
`v 1 → 0⁺`. -/
theorem max_fst_sq_le_two_mul_of_mem_expConeSet {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ expConeSet) : max (v 0) 0 ^ 2 ≤ 2 * v 1 * v 2 := by
  rcases le_or_gt (v 0) 0 with hx | hx
  · rw [max_eq_right hx, zero_pow two_ne_zero]
    have hy := snd_nonneg_of_mem_expConeSet hv
    have hz := trd_nonneg_of_mem_expConeSet hv
    positivity
  · rcases hv with ⟨hy, hz⟩ | ⟨hx_nonpos, _, _⟩
    · rw [max_eq_left hx.le]
      have ht : 0 ≤ v 0 / v 1 := div_nonneg hx.le hy.le
      have hquad : (v 0 / v 1) ^ 2 / 2 ≤ Real.exp (v 0 / v 1) := by
        linarith [Real.quadratic_le_exp_of_nonneg ht]
      have hmul : 2 * v 1 ^ 2 * ((v 0 / v 1) ^ 2 / 2) ≤ 2 * v 1 ^ 2 * Real.exp (v 0 / v 1) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
      have hident : 2 * v 1 ^ 2 * ((v 0 / v 1) ^ 2 / 2) = v 0 ^ 2 := by
        field_simp [hy.ne']
      calc
        v 0 ^ 2 = 2 * v 1 ^ 2 * ((v 0 / v 1) ^ 2 / 2) := hident.symm
        _ ≤ 2 * v 1 ^ 2 * Real.exp (v 0 / v 1) := hmul
        _ = 2 * v 1 * (v 1 * Real.exp (v 0 / v 1)) := by ring
        _ ≤ 2 * v 1 * v 2 := mul_le_mul_of_nonneg_left hz (by positivity)
    · linarith

/-- The primal exponential cone carrier `ProperCone.expConeSet` is topologically closed in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_expConeSet : IsClosed expConeSet := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  have hlim0 : Filter.Tendsto (fun n ↦ u n 0) Filter.atTop (nhds (v 0)) :=
    (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hlim
  have hlim1 : Filter.Tendsto (fun n ↦ u n 1) Filter.atTop (nhds (v 1)) :=
    (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hlim
  have hlim2 : Filter.Tendsto (fun n ↦ u n 2) Filter.atTop (nhds (v 2)) :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.tendsto.comp hlim
  have hy : 0 ≤ v 1 := ge_of_tendsto' hlim1 fun n ↦ snd_nonneg_of_mem_expConeSet (hu n)
  have hz : 0 ≤ v 2 := ge_of_tendsto' hlim2 fun n ↦ trd_nonneg_of_mem_expConeSet (hu n)
  rcases lt_or_eq_of_le hy with hy_pos | hy_zero
  · refine Or.inl ⟨hy_pos, ?_⟩
    have hev_pos : ∀ᶠ n in Filter.atTop, 0 < u n 1 := (tendsto_order.mp hlim1).1 0 hy_pos
    have hev_le : ∀ᶠ n in Filter.atTop, u n 1 * Real.exp (u n 0 / u n 1) ≤ u n 2 := by
      filter_upwards [hev_pos] with n hn
      rcases hu n with ⟨_, hle⟩ | ⟨_, hzero, _⟩
      · exact hle
      · linarith
    have hdiv : Filter.Tendsto (fun n ↦ u n 0 / u n 1) Filter.atTop (nhds (v 0 / v 1)) :=
      hlim0.div hlim1 hy_pos.ne'
    have hexp :
        Filter.Tendsto (fun n ↦ u n 1 * Real.exp (u n 0 / u n 1)) Filter.atTop
          (nhds (v 1 * Real.exp (v 0 / v 1))) :=
      hlim1.mul (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
    exact le_of_tendsto_of_tendsto hexp hlim2 hev_le
  · refine Or.inr ⟨?_, hy_zero.symm, hz⟩
    have hlim_lhs :
        Filter.Tendsto (fun n ↦ max (u n 0) 0 ^ 2) Filter.atTop (nhds (max (v 0) 0 ^ 2)) :=
      ((hlim0.max tendsto_const_nhds).pow 2)
    have hlim_rhs :
        Filter.Tendsto (fun n ↦ 2 * u n 1 * u n 2) Filter.atTop (nhds (2 * v 1 * v 2)) :=
      (tendsto_const_nhds.mul hlim1).mul hlim2
    have hsq_le : max (v 0) 0 ^ 2 ≤ 2 * v 1 * v 2 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs <|
        Filter.Eventually.of_forall fun n ↦ max_fst_sq_le_two_mul_of_mem_expConeSet (hu n)
    rw [← hy_zero, mul_zero, zero_mul] at hsq_le
    have hmax_zero : max (v 0) 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact (le_max_left (v 0) 0).trans_eq hmax_zero

/-- The origin belongs to `ProperCone.expConeSet`. -/
theorem zero_mem_expConeSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ expConeSet :=
  Or.inr ⟨le_rfl, rfl, le_rfl⟩

/-- `ProperCone.expConeSet` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_expConeSet {c : ℝ} (hc : 0 ≤ c) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ expConeSet) : c • v ∈ expConeSet := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_expConeSet
  · rcases hv with ⟨hy, hz⟩ | ⟨hx, hy, hz⟩
    · refine Or.inl ⟨mul_pos hc_pos hy, ?_⟩
      change (c * v 1) * Real.exp ((c * v 0) / (c * v 1)) ≤ c * v 2
      rw [mul_div_mul_left (v 0) (v 1) hc_pos.ne', mul_assoc]
      exact mul_le_mul_of_nonneg_left hz hc_pos.le
    · refine Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hc_pos.le hx, ?_, mul_nonneg hc_pos.le hz⟩
      change c * v 1 = 0; rw [hy, mul_zero]

private lemma add_mem_expConeSet_pos_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hu1 : 0 < u 1) (huz : u 1 * Real.exp (u 0 / u 1) ≤ u 2)
    (hv0 : v 0 ≤ 0) (hv1 : v 1 = 0) (hv2 : 0 ≤ v 2) : u + v ∈ expConeSet := by
  refine Or.inl ⟨by change 0 < u 1 + v 1; linarith, ?_⟩
  change (u 1 + v 1) * Real.exp ((u 0 + v 0) / (u 1 + v 1)) ≤ u 2 + v 2
  rw [hv1, add_zero]
  have hdiv : (u 0 + v 0) / u 1 ≤ u 0 / u 1 := div_le_div_of_nonneg_right (by linarith) hu1.le
  exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hu1.le).trans huz).trans
    (le_add_of_nonneg_right hv2)

/-- `ProperCone.expConeSet` is closed under vector addition (perspective convexity of
`Real.exp`). -/
theorem add_mem_expConeSet {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ expConeSet) (hv : v ∈ expConeSet) : u + v ∈ expConeSet := by
  rcases hu with ⟨hu1, huz⟩ | ⟨hu0, hu1, hu2⟩
  · rcases hv with ⟨hv1, hvz⟩ | ⟨hv0, hv1, hv2⟩
    · have hs : 0 < u 1 + v 1 := add_pos hu1 hv1
      refine Or.inl ⟨hs, ?_⟩
      change (u 1 + v 1) * Real.exp ((u 0 + v 0) / (u 1 + v 1)) ≤ u 2 + v 2
      let a : ℝ := u 1 / (u 1 + v 1)
      let b : ℝ := v 1 / (u 1 + v 1)
      have ha : 0 ≤ a := div_nonneg hu1.le hs.le
      have hb : 0 ≤ b := div_nonneg hv1.le hs.le
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, div_self hs.ne']
      have hcomb : a * (u 0 / u 1) + b * (v 0 / v 1) = (u 0 + v 0) / (u 1 + v 1) := by
        dsimp [a, b]
        field_simp [hu1.ne', hv1.ne', hs.ne']
      have hconv :
          Real.exp ((u 0 + v 0) / (u 1 + v 1)) ≤
            a * Real.exp (u 0 / u 1) + b * Real.exp (v 0 / v 1) := by
        rw [← hcomb]
        exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      calc
        (u 1 + v 1) * Real.exp ((u 0 + v 0) / (u 1 + v 1)) ≤
            (u 1 + v 1) * (a * Real.exp (u 0 / u 1) + b * Real.exp (v 0 / v 1)) :=
          mul_le_mul_of_nonneg_left hconv hs.le
        _ = u 1 * Real.exp (u 0 / u 1) + v 1 * Real.exp (v 0 / v 1) := by
          dsimp [a, b]
          field_simp [hs.ne']
        _ ≤ u 2 + v 2 := add_le_add huz hvz
    · exact add_mem_expConeSet_pos_zero hu1 huz hv0 hv1 hv2
  · rcases hv with ⟨hv1, hvz⟩ | ⟨hv0, hv1, hv2⟩
    · rw [add_comm]
      exact add_mem_expConeSet_pos_zero hv1 hvz hu0 hu1 hu2
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · change u 0 + v 0 ≤ 0
        linarith
      · change u 1 + v 1 = 0
        linarith
      · change 0 ≤ u 2 + v 2
        linarith

/-- The three-dimensional *primal exponential cone*
`K_exp = {(x, y, z) | (0 < y ∧ y * exp (x / y) ≤ z) ∨ (x ≤ 0 ∧ y = 0 ∧ 0 ≤ z)}` in
`EuclideanSpace ℝ (Fin 3)` bundled as a `ProperCone`. -/
noncomputable def exponentialCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := expConeSet
  add_mem' ha hb := add_mem_expConeSet ha hb
  zero_mem' := zero_mem_expConeSet
  smul_mem' c _ ha := smul_mem_expConeSet c.val_nonneg ha
  isClosed' := isClosed_expConeSet

/-- Definitional carrier equality for `ProperCone.exponentialCone`. -/
lemma exponentialCone_def :
    (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) = expConeSet := rfl

/-- Membership characterization for `ProperCone.exponentialCone`. -/
@[simp, grind =] lemma mem_exponentialCone_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ exponentialCone ↔
      (0 < v 1 ∧ v 1 * Real.exp (v 0 / v 1) ≤ v 2) ∨ (v 0 ≤ 0 ∧ v 1 = 0 ∧ 0 ≤ v 2) := .rfl

/-- Coordinate-triple membership characterization for `ProperCone.exponentialCone`. -/
@[grind =] lemma expTriple_mem_exponentialCone_iff {x y z : ℝ} :
    expTriple x y z ∈ exponentialCone ↔
      (0 < y ∧ y * Real.exp (x / y) ≤ z) ∨ (x ≤ 0 ∧ y = 0 ∧ 0 ≤ z) := by
  simp [mem_exponentialCone_iff]

/-- Every element `v ∈ exponentialCone` satisfies `0 ≤ v 1`. -/
theorem snd_nonneg_of_mem_exponentialCone {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ exponentialCone) : 0 ≤ v 1 :=
  snd_nonneg_of_mem_expConeSet hv

/-- Every element `v ∈ exponentialCone` satisfies `0 ≤ v 2`. -/
theorem trd_nonneg_of_mem_exponentialCone {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ exponentialCone) : 0 ≤ v 2 :=
  trd_nonneg_of_mem_expConeSet hv

/-- Universal rotated-quadratic bound `max (v 0) 0 ^ 2 ≤ 2 * v 1 * v 2` for
`v ∈ exponentialCone`. -/
theorem max_fst_sq_le_two_mul_of_mem_exponentialCone {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ exponentialCone) : max (v 0) 0 ^ 2 ≤ 2 * v 1 * v 2 :=
  max_fst_sq_le_two_mul_of_mem_expConeSet hv

end PrimalExponentialCone

/-! ### Salience, interior, solidity, regularity, and non-self-duality -/

section PrimalGeometry

/-- The primal exponential cone `ProperCone.exponentialCone` is salient (line-free). -/
theorem isSalient_exponentialCone : exponentialCone.IsSalient := by
  intro v hv hnv
  have hy_nn : 0 ≤ v 1 := snd_nonneg_of_mem_exponentialCone hv
  have hy_np : 0 ≤ -v 1 := snd_nonneg_of_mem_exponentialCone hnv
  have hz_nn : 0 ≤ v 2 := trd_nonneg_of_mem_exponentialCone hv
  have hz_np : 0 ≤ -v 2 := trd_nonneg_of_mem_exponentialCone hnv
  have hy0 : v 1 = 0 := by linarith
  have hz0 : v 2 = 0 := by linarith
  have hx_np : v 0 ≤ 0 := hv.elim (fun h ↦ by linarith [h.1]) (fun h ↦ h.1)
  have hx_nn : 0 ≤ v 0 := hnv.elim
    (fun h ↦ by change 0 < -v 1 ∧ _ at h; linarith [h.1])
    (fun h ↦ by change -v 0 ≤ 0 ∧ _ at h; linarith [h.1])
  rw [eq_expTriple v, le_antisymm hx_np hx_nn, hy0, hz0, expTriple_zero]

/-- Exact topological interior characterization of `ProperCone.exponentialCone`:
`v ∈ interior K_exp ↔ 0 < v 1 ∧ v 1 * exp (v 0 / v 1) < v 2`. -/
theorem mem_interior_exponentialCone_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ interior (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < v 1 ∧ v 1 * Real.exp (v 0 / v 1) < v 2 := by
  constructor
  · intro hv
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    have hδ : 0 < r / 2 := half_pos hr
    have hmem1 : v - expTriple 0 (r / 2) 0 ∈ exponentialCone := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        norm_expTriple_zero_mid hδ.le]
      exact half_lt_self hr)
    have hy_pos : 0 < v 1 := by
      have hnn : 0 ≤ (v - expTriple 0 (r / 2) 0) 1 := snd_nonneg_of_mem_exponentialCone hmem1
      rw [eq_expTriple v, expTriple_sub, expTriple_apply_one] at hnn
      linarith
    have hmem2 : v - expTriple 0 0 (r / 2) ∈ exponentialCone := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        norm_expTriple_zero_right hδ.le]
      exact half_lt_self hr)
    rw [eq_expTriple v, expTriple_sub, expTriple_mem_exponentialCone_iff, sub_zero, sub_zero]
      at hmem2
    refine ⟨hy_pos, ?_⟩
    rcases hmem2 with ⟨_, hle⟩ | ⟨_, hy_zero, _⟩
    · linarith
    · linarith
  · rintro ⟨hy, hz⟩
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {w | 0 < w 1 ∧ w 1 * Real.exp (w 0 / w 1) < w 2}
    have hU_sub : U ⊆ (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun w hw ↦ Or.inl ⟨hw.1, hw.2.le⟩
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      have hc0 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) w :=
        (PiLp.continuous_apply 2 _ 0).continuousAt
      have hc1 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) w :=
        (PiLp.continuous_apply 2 _ 1).continuousAt
      have hc2 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) w :=
        (PiLp.continuous_apply 2 _ 2).continuousAt
      have hdiv : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0 / u 1) w :=
        hc0.div hc1 hw.1.ne'
      have hgap :
          ContinuousAt
            (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1 * Real.exp (u 0 / u 1) - u 2) w :=
        (hc1.mul (Real.continuous_exp.continuousAt.comp hdiv)).sub hc2
      have hev1 : ∀ᶠ u in nhds w, 0 < u 1 := hc1.eventually (lt_mem_nhds hw.1)
      have hev2 : ∀ᶠ u in nhds w, u 1 * Real.exp (u 0 / u 1) - u 2 < 0 :=
        hgap.eventually (gt_mem_nhds (sub_neg.mpr hw.2))
      filter_upwards [hev1, hev2] with u hu1 hu2
      exact ⟨hu1, sub_neg.mp hu2⟩
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hy, hz⟩⟩

/-- Coordinate-triple interior characterization for `ProperCone.exponentialCone`. -/
@[simp, grind =] lemma expTriple_mem_interior_exponentialCone_iff {x y z : ℝ} :
    expTriple x y z ∈ interior (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < y ∧ y * Real.exp (x / y) < z := by
  simp [mem_interior_exponentialCone_iff]

/-- The primal exponential cone `ProperCone.exponentialCone` is solid (nonempty interior). -/
theorem isSolid_exponentialCone : exponentialCone.IsSolid :=
  ⟨expTriple 0 1 2, by simp⟩

/-- The primal exponential cone `ProperCone.exponentialCone` is regular (salient and solid). -/
theorem isRegular_exponentialCone : exponentialCone.IsRegular :=
  ⟨isSalient_exponentialCone, isSolid_exponentialCone⟩

/-- The primal exponential cone `ProperCone.exponentialCone` is not Hilbert self-dual: the boundary
recession vector `expTriple (-1) 0 0 ∈ K_exp` and the boundary point `expTriple 1 1 (exp 1) ∈ K_exp`
have negative inner product `-1`. -/
theorem not_isSelfDual_exponentialCone : ¬ exponentialCone.IsSelfDual := by
  intro hsd
  have hu : expTriple (-1) 0 0 ∈ exponentialCone := by simp
  have hv : expTriple 1 1 (Real.exp 1) ∈ exponentialCone := by simp
  have hnn : 0 ≤ inner ℝ (expTriple 1 1 (Real.exp 1)) (expTriple (-1) 0 0) :=
    (hsd.mem_iff_forall_inner_nonneg.mp hv) _ hu
  rw [inner_expTriple] at hnn
  linarith

end PrimalGeometry

/-! ### Dual exponential cone and exact Hilbert `innerDual` identification -/

section DualExponentialCone

/-- Underlying subset in `EuclideanSpace ℝ (Fin 3)` of the dual exponential cone:
`{(u, v, w) | (u < 0 ∧ 0 ≤ w ∧ -u * exp (v / u - 1) ≤ w) ∨ (u = 0 ∧ 0 ≤ v ∧ 0 ≤ w)}`. -/
def dualExpConeSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | (w 0 < 0 ∧ 0 ≤ w 2 ∧ -w 0 * Real.exp (w 1 / w 0 - 1) ≤ w 2) ∨
    (w 0 = 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2)}

/-- Definitional unfolding of `ProperCone.dualExpConeSet`. -/
lemma dualExpConeSet_def :
    dualExpConeSet =
      {w : EuclideanSpace ℝ (Fin 3) |
        (w 0 < 0 ∧ 0 ≤ w 2 ∧ -w 0 * Real.exp (w 1 / w 0 - 1) ≤ w 2) ∨
          (w 0 = 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2)} := rfl

/-- Membership characterization for `ProperCone.dualExpConeSet`. -/
@[simp, grind =] lemma mem_dualExpConeSet_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ dualExpConeSet ↔
      (w 0 < 0 ∧ 0 ≤ w 2 ∧ -w 0 * Real.exp (w 1 / w 0 - 1) ≤ w 2) ∨
        (w 0 = 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2) := .rfl

/-- Exact point-by-point equivalence between `ProperCone.innerDual (exponentialCone : Set _)` and
`ProperCone.dualExpConeSet`. -/
theorem mem_innerDual_exponentialCone_iff_mem_dualExpConeSet {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      w ∈ dualExpConeSet := by
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hw
    have hw0 : w 0 ≤ 0 := by
      have h := hw (x := expTriple (-1) 0 0) (by simp)
      rw [eq_expTriple w, inner_expTriple] at h
      linarith
    have hw2 : 0 ≤ w 2 := by
      have h := hw (x := expTriple 0 0 1) (by simp)
      rw [eq_expTriple w, inner_expTriple] at h
      linarith
    rcases lt_or_eq_of_le hw0 with hw0_neg | hw0_zero
    · refine Or.inl ⟨hw0_neg, hw2, ?_⟩
      have hw2_pos : 0 < w 2 := by
        refine lt_of_le_of_ne hw2 fun hw2_eq ↦ ?_
        let x : ℝ := (|w 1| + 1) / (-w 0)
        have h := hw (x := expTriple x 1 (Real.exp x)) (by simp)
        rw [eq_expTriple w, inner_expTriple, ← hw2_eq, mul_zero, add_zero] at h
        have hx : x * w 0 = -(|w 1| + 1) := by
          dsimp [x]
          field_simp [hw0_neg.ne]
        linarith [le_abs_self (w 1)]
      let t : ℝ := w 2 / (-w 0)
      have ht_pos : 0 < t := div_pos hw2_pos (neg_pos.mpr hw0_neg)
      have hv_mem : expTriple (-Real.log t) 1 t⁻¹ ∈ exponentialCone := by
        rw [expTriple_mem_exponentialCone_iff]
        exact Or.inl ⟨zero_lt_one, by rw [div_one, one_mul, Real.exp_neg, Real.exp_log ht_pos]⟩
      have hpair := hw hv_mem
      rw [eq_expTriple w, inner_expTriple] at hpair
      have htw2 : t⁻¹ * w 2 = -w 0 := by dsimp [t]; field_simp [hw2_pos.ne', hw0_neg.ne]
      have hineq : (-w 0) * (w 1 / w 0 - 1) ≤ (-w 0) * Real.log t := by
        have h1 : (-w 0) * (w 1 / w 0 - 1) = -w 1 + w 0 := by field_simp [hw0_neg.ne]; ring
        linarith
      have hlog : w 1 / w 0 - 1 ≤ Real.log t :=
        le_of_mul_le_mul_left hineq (neg_pos.mpr hw0_neg)
      have hexp : Real.exp (w 1 / w 0 - 1) ≤ t :=
        (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log ht_pos)
      have hmul : (-w 0) * Real.exp (w 1 / w 0 - 1) ≤ (-w 0) * t :=
        mul_le_mul_of_nonneg_left hexp (neg_nonneg.mpr hw0_neg.le)
      have htw0 : (-w 0) * t = w 2 := by dsimp [t]; field_simp [hw0_neg.ne]
      linarith
    · refine Or.inr ⟨hw0_zero, ?_, hw2⟩
      by_contra hw1_neg
      push Not at hw1_neg
      let s : ℝ := -w 1 / (2 * (w 2 + 1))
      have hs_pos : 0 < s := div_pos (neg_pos.mpr hw1_neg) (by positivity)
      have hs_mem : expTriple (Real.log s) 1 s ∈ exponentialCone := by
        rw [expTriple_mem_exponentialCone_iff]
        exact Or.inl ⟨zero_lt_one, by rw [div_one, one_mul, Real.exp_log hs_pos]⟩
      have h := hw hs_mem
      rw [eq_expTriple w, inner_expTriple, hw0_zero, mul_zero, zero_add, one_mul] at h
      have hle : s * w 2 ≤ s * (w 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      have heq : s * (w 2 + 1) = -w 1 / 2 := by
        dsimp [s]; have hden : w 2 + 1 ≠ 0 := by positivity
        field_simp [hden]
      linarith
  · intro hw v hv
    rw [eq_expTriple v, eq_expTriple w, inner_expTriple]
    rcases hw with ⟨hw0, hw2_nn, hw_exp⟩ | ⟨hw0, hw1, hw2⟩
    · rcases hv with ⟨hv1, hv_exp⟩ | ⟨hv0, hv1, hv2⟩
      · let u : ℝ := v 0 / v 1 + (w 1 / w 0 - 1)
        have hlin : v 0 / v 1 + w 1 / w 0 ≤ Real.exp (v 0 / v 1) * Real.exp (w 1 / w 0 - 1) := by
          calc
            v 0 / v 1 + w 1 / w 0 = u + 1 := by dsimp [u]; ring
            _ ≤ Real.exp u := Real.add_one_le_exp u
            _ = Real.exp (v 0 / v 1) * Real.exp (w 1 / w 0 - 1) := by
              dsimp [u]
              exact Real.exp_add (v 0 / v 1) (w 1 / w 0 - 1)
        have hpos : 0 ≤ v 1 * (-w 0) := mul_nonneg hv1.le (neg_nonneg.mpr hw0.le)
        have hmul1 :
            v 1 * (-w 0) * (v 0 / v 1 + w 1 / w 0) ≤
              v 1 * (-w 0) * (Real.exp (v 0 / v 1) * Real.exp (w 1 / w 0 - 1)) :=
          mul_le_mul_of_nonneg_left hlin hpos
        have hlhs : v 1 * (-w 0) * (v 0 / v 1 + w 1 / w 0) = -v 0 * w 0 - v 1 * w 1 := by
          field_simp [hv1.ne', hw0.ne]
          ring
        have hrhs :
            v 1 * (-w 0) * (Real.exp (v 0 / v 1) * Real.exp (w 1 / w 0 - 1)) ≤ v 2 * w 2 := by
          calc
            v 1 * (-w 0) * (Real.exp (v 0 / v 1) * Real.exp (w 1 / w 0 - 1)) =
                (v 1 * Real.exp (v 0 / v 1)) * (-w 0 * Real.exp (w 1 / w 0 - 1)) := by ring
            _ ≤ v 2 * w 2 :=
              mul_le_mul hv_exp hw_exp (mul_nonneg (neg_nonneg.mpr hw0.le) (Real.exp_nonneg _))
                ((mul_pos hv1 (Real.exp_pos _)).le.trans hv_exp)
        linarith
      · rw [hv1, zero_mul, add_zero]
        exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hv0 hw0.le) (mul_nonneg hv2 hw2_nn)
    · have hv1 : 0 ≤ v 1 := snd_nonneg_of_mem_exponentialCone hv
      have hv2 : 0 ≤ v 2 := trd_nonneg_of_mem_exponentialCone hv
      rw [hw0, mul_zero, zero_add]
      exact add_nonneg (mul_nonneg hv1 hw1) (mul_nonneg hv2 hw2)

/-- `ProperCone.dualExpConeSet` is topologically closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_dualExpConeSet : IsClosed dualExpConeSet := by
  have heq :
      (ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = dualExpConeSet := by
    ext w
    exact mem_innerDual_exponentialCone_iff_mem_dualExpConeSet
  exact heq ▸ (ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3)))).isClosed

/-- The three-dimensional *dual exponential cone*
`K_exp^* = {(u, v, w) | (u < 0 ∧ 0 ≤ w ∧ -u * exp (v / u - 1) ≤ w) ∨ (u = 0 ∧ 0 ≤ v ∧ 0 ≤ w)}`
in `EuclideanSpace ℝ (Fin 3)` bundled as a `ProperCone`. -/
noncomputable def dualExponentialCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := dualExpConeSet
  add_mem' ha hb :=
    mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mp <|
      (ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3)))).add_mem
        (mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mpr ha)
        (mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mpr hb)
  zero_mem' :=
    mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mp
      (ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3)))).zero_mem
  smul_mem' c _ ha :=
    mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mp <|
      (ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3)))).smul_mem
        (mem_innerDual_exponentialCone_iff_mem_dualExpConeSet.mpr ha) c.val_nonneg
  isClosed' := isClosed_dualExpConeSet

/-- Definitional carrier equality for `ProperCone.dualExponentialCone`. -/
lemma dualExponentialCone_def :
    (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) = dualExpConeSet := rfl

/-- Membership characterization for `ProperCone.dualExponentialCone`. -/
@[simp, grind =] lemma mem_dualExponentialCone_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ dualExponentialCone ↔
      (w 0 < 0 ∧ 0 ≤ w 2 ∧ -w 0 * Real.exp (w 1 / w 0 - 1) ≤ w 2) ∨
        (w 0 = 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2) := .rfl

/-- Coordinate-triple membership characterization for `ProperCone.dualExponentialCone`. -/
@[grind =] lemma expTriple_mem_dualExponentialCone_iff {u v w : ℝ} :
    expTriple u v w ∈ dualExponentialCone ↔
      (u < 0 ∧ 0 ≤ w ∧ -u * Real.exp (v / u - 1) ≤ w) ∨ (u = 0 ∧ 0 ≤ v ∧ 0 ≤ w) := by
  simp [mem_dualExponentialCone_iff]

/-- Every element `w ∈ dualExponentialCone` has nonpositive first coordinate `w 0 ≤ 0`. -/
theorem fst_nonpos_of_mem_dualExponentialCone {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ dualExponentialCone) : w 0 ≤ 0 :=
  hw.elim (fun h ↦ h.1.le) (fun h ↦ h.1.le)

/-- Every element `w ∈ dualExponentialCone` has nonnegative last coordinate `0 ≤ w 2`. -/
theorem trd_nonneg_of_mem_dualExponentialCone {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ dualExponentialCone) : 0 ≤ w 2 :=
  hw.elim (fun h ↦ h.2.1) (fun h ↦ h.2.2)

/-- **Exact Hilbert duality of the exponential cone**: the inner dual of
`ProperCone.exponentialCone` is `ProperCone.dualExponentialCone`. -/
@[simp] theorem innerDual_exponentialCone :
    ProperCone.innerDual (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) =
      dualExponentialCone := by
  ext w; exact mem_innerDual_exponentialCone_iff_mem_dualExpConeSet

/-- **Involutive biduality of the dual exponential cone**: the inner dual of
`ProperCone.dualExponentialCone` is `ProperCone.exponentialCone`. -/
@[simp] theorem innerDual_dualExponentialCone :
    ProperCone.innerDual (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) =
      exponentialCone := by
  rw [← innerDual_exponentialCone, ProperCone.innerDual_innerDual]

/-- The dual exponential cone `ProperCone.dualExponentialCone` is regular (salient and solid). -/
theorem isRegular_dualExponentialCone : dualExponentialCone.IsRegular := by
  rw [← innerDual_exponentialCone, isRegular_innerDual_iff]
  exact isRegular_exponentialCone

/-- The dual exponential cone `ProperCone.dualExponentialCone` is salient. -/
theorem isSalient_dualExponentialCone : dualExponentialCone.IsSalient :=
  isRegular_dualExponentialCone.isSalient

/-- The dual exponential cone `ProperCone.dualExponentialCone` is solid. -/
theorem isSolid_dualExponentialCone : dualExponentialCone.IsSolid :=
  isRegular_dualExponentialCone.isSolid

/-- The dual exponential cone `ProperCone.dualExponentialCone` is not Hilbert self-dual. -/
theorem not_isSelfDual_dualExponentialCone : ¬ dualExponentialCone.IsSelfDual := by
  intro hsd
  have heq : dualExponentialCone = exponentialCone := by
    rw [← innerDual_dualExponentialCone, hsd.innerDual_eq]
  exact not_isSelfDual_exponentialCone (heq ▸ hsd)

/-- Exact topological interior characterization of `ProperCone.dualExponentialCone`:
`w ∈ interior K_exp^* ↔ w 0 < 0 ∧ -w 0 * exp (w 1 / w 0 - 1) < w 2`. -/
theorem mem_interior_dualExponentialCone_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ interior (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      w 0 < 0 ∧ -w 0 * Real.exp (w 1 / w 0 - 1) < w 2 := by
  constructor
  · intro hw
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    have hδ : 0 < r / 2 := half_pos hr
    have hmem1 : w + expTriple (r / 2) 0 0 ∈ dualExponentialCone := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_expTriple_left_zero hδ.le]
      exact half_lt_self hr)
    have hu_neg : w 0 < 0 := by
      have hnp : (w + expTriple (r / 2) 0 0) 0 ≤ 0 := fst_nonpos_of_mem_dualExponentialCone hmem1
      rw [eq_expTriple w, expTriple_add, expTriple_apply_zero] at hnp
      linarith
    have hmem2 : w - expTriple 0 0 (r / 2) ∈ dualExponentialCone := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        norm_expTriple_zero_right hδ.le]
      exact half_lt_self hr)
    rw [eq_expTriple w, expTriple_sub, expTriple_mem_dualExponentialCone_iff, sub_zero, sub_zero]
      at hmem2
    refine ⟨hu_neg, ?_⟩
    rcases hmem2 with ⟨_, _, hle⟩ | ⟨hu_zero, _, _⟩
    · linarith
    · linarith
  · rintro ⟨hu, hw⟩
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | z 0 < 0 ∧ -z 0 * Real.exp (z 1 / z 0 - 1) < z 2}
    have hU_sub : U ⊆ (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := fun z hz ↦
      Or.inl ⟨hz.1, ((mul_pos (neg_pos.mpr hz.1) (Real.exp_pos _)).trans hz.2).le, hz.2.le⟩
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) z :=
        (PiLp.continuous_apply 2 _ 0).continuousAt
      have hc1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) z :=
        (PiLp.continuous_apply 2 _ 1).continuousAt
      have hc2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) z :=
        (PiLp.continuous_apply 2 _ 2).continuousAt
      have hdiv : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 / q 0 - 1) z :=
        (hc1.div hc0 hz.1.ne).sub continuousAt_const
      have hgap :
          ContinuousAt
            (fun q : EuclideanSpace ℝ (Fin 3) ↦ -q 0 * Real.exp (q 1 / q 0 - 1) - q 2) z :=
        (hc0.neg.mul (Real.continuous_exp.continuousAt.comp hdiv)).sub hc2
      have hev1 : ∀ᶠ q in nhds z, q 0 < 0 := hc0.eventually (gt_mem_nhds hz.1)
      have hev2 : ∀ᶠ q in nhds z, -q 0 * Real.exp (q 1 / q 0 - 1) - q 2 < 0 :=
        hgap.eventually (gt_mem_nhds (sub_neg.mpr hz.2))
      filter_upwards [hev1, hev2] with q hq1 hq2
      exact ⟨hq1, sub_neg.mp hq2⟩
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hu, hw⟩⟩

/-- Coordinate-triple interior characterization for `ProperCone.dualExponentialCone`. -/
@[simp, grind =] lemma expTriple_mem_interior_dualExponentialCone_iff {u v w : ℝ} :
    expTriple u v w ∈ interior (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      u < 0 ∧ -u * Real.exp (v / u - 1) < w := by
  simp [mem_interior_dualExponentialCone_iff]

end DualExponentialCone

/-! ### Conic epigraph characterizations: exponential, relative entropy, softplus, log-sum-exp -/

section EpigraphAtoms

/-- Exponential epigraph characterization: `exp x ≤ z` holds if and only if
`expTriple x 1 z ∈ exponentialCone`. -/
theorem exp_le_iff_expTriple_mem_exponentialCone {x z : ℝ} :
    Real.exp x ≤ z ↔ expTriple x 1 z ∈ exponentialCone := by
  simp

/-- Logarithmic hypograph characterization: for `0 < z`, `x ≤ log z` holds if and only if
`expTriple x 1 z ∈ exponentialCone`. -/
theorem le_log_iff_expTriple_mem_exponentialCone {x z : ℝ} (hz : 0 < z) :
    x ≤ Real.log z ↔ expTriple x 1 z ∈ exponentialCone := by
  rw [← exp_le_iff_expTriple_mem_exponentialCone, Real.le_log_iff_exp_le hz]

/-- Kullback–Leibler relative-entropy epigraph characterization: for `0 < x` and `0 < y`,
`x * log (x / y) ≤ t` holds if and only if `expTriple (-t) x y ∈ exponentialCone`. -/
theorem relEntropy_le_iff_expTriple_mem_exponentialCone {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (x / y) ≤ t ↔ expTriple (-t) x y ∈ exponentialCone := by
  rw [expTriple_mem_exponentialCone_iff]
  have hnot : ¬ (-t ≤ 0 ∧ x = 0 ∧ 0 ≤ y) := fun h ↦ hx.ne' h.2.1
  rw [or_iff_left hnot, and_iff_right hx]
  have hyx_pos : 0 < y / x := div_pos hy hx
  have hlog_inv : Real.log (y / x) = -Real.log (x / y) := by
    rw [← inv_div, Real.log_inv]
  constructor
  · intro h
    have hdiv : -t / x ≤ Real.log (y / x) := by
      rw [hlog_inv, div_le_iff₀ hx]
      linarith
    have hexp : Real.exp (-t / x) ≤ y / x := (Real.le_log_iff_exp_le hyx_pos).mp hdiv
    exact (le_div_iff₀' hx).mp hexp
  · intro h
    have hexp : Real.exp (-t / x) ≤ y / x := (le_div_iff₀' hx).mpr h
    have hdiv : -t / x ≤ Real.log (y / x) := (Real.le_log_iff_exp_le hyx_pos).mpr hexp
    rw [hlog_inv, div_le_iff₀ hx] at hdiv
    linarith

/-- Perspective boundary of the relative-entropy epigraph at `x = 0`: for `0 ≤ y`,
`0 ≤ t ↔ expTriple (-t) 0 y ∈ exponentialCone`. -/
theorem zero_relEntropy_iff_expTriple_mem_exponentialCone {y t : ℝ} (hy : 0 ≤ y) :
    0 ≤ t ↔ expTriple (-t) 0 y ∈ exponentialCone := by
  simp [hy]

/-- Two-cone conic epigraph characterization of the softplus function `log (1 + exp z)`:
`log (1 + exp z) ≤ t` holds if and only if there exist `u, v : ℝ` with `u + v ≤ 1`,
`expTriple (z - t) 1 u ∈ exponentialCone`, and `expTriple (-t) 1 v ∈ exponentialCone`. -/
theorem log_one_add_exp_le_iff_exists_exponentialCone {z t : ℝ} :
    Real.log (1 + Real.exp z) ≤ t ↔
      ∃ u v : ℝ, u + v ≤ 1 ∧ expTriple (z - t) 1 u ∈ exponentialCone ∧
        expTriple (-t) 1 v ∈ exponentialCone := by
  have hpos : 0 < 1 + Real.exp z := by positivity
  rw [Real.log_le_iff_le_exp hpos]
  have hfactor : (Real.exp (z - t) + Real.exp (-t)) * Real.exp t = 1 + Real.exp z := by
    rw [add_mul, ← Real.exp_add, ← Real.exp_add, sub_add_cancel, neg_add_cancel, Real.exp_zero]
    ring
  constructor
  · intro h
    refine ⟨Real.exp (z - t), Real.exp (-t), ?_,
      exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl,
      exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl⟩
    have hle : (Real.exp (z - t) + Real.exp (-t)) * Real.exp t ≤ 1 * Real.exp t := by
      rw [hfactor, one_mul]
      exact h
    exact le_of_mul_le_mul_right hle (Real.exp_pos t)
  · rintro ⟨u, v, huv, hu, hv⟩
    have hu_le : Real.exp (z - t) ≤ u := exp_le_iff_expTriple_mem_exponentialCone.mpr hu
    have hv_le : Real.exp (-t) ≤ v := exp_le_iff_expTriple_mem_exponentialCone.mpr hv
    have hmul := mul_le_mul_of_nonneg_right (by linarith : Real.exp (z - t) + Real.exp (-t) ≤ 1)
      (Real.exp_pos t).le
    rw [hfactor, one_mul] at hmul
    exact hmul

/-- `log (1 + exp z)` is the exact least element of its two-exponential-cone epigraph fiber. -/
theorem isLeast_softplus_epigraph (z : ℝ) :
    IsLeast
      {t : ℝ | ∃ u v : ℝ, u + v ≤ 1 ∧ expTriple (z - t) 1 u ∈ exponentialCone ∧
        expTriple (-t) 1 v ∈ exponentialCone}
      (Real.log (1 + Real.exp z)) :=
  ⟨log_one_add_exp_le_iff_exists_exponentialCone.mp le_rfl,
   fun _ ht ↦ log_one_add_exp_le_iff_exists_exponentialCone.mpr ht⟩

/-- Finite-family conic epigraph characterization of log-sum-exp over any nonempty finite index
type `ι`: `log (∑ i, exp (z i)) ≤ t` holds if and only if there exists `u : ι → ℝ` with
`∑ i, u i ≤ 1` and `∀ i, expTriple (z i - t) 1 (u i) ∈ exponentialCone`. -/
theorem log_sum_exp_le_iff_exists_exponentialCone {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (t : ℝ) :
    Real.log (∑ i, Real.exp (z i)) ≤ t ↔
      ∃ u : ι → ℝ, ∑ i, u i ≤ 1 ∧ ∀ i, expTriple (z i - t) 1 (u i) ∈ exponentialCone := by
  have hsum_pos : 0 < ∑ i, Real.exp (z i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos (z i)) Finset.univ_nonempty
  rw [Real.log_le_iff_le_exp hsum_pos]
  have hfactor : (∑ i, Real.exp (z i - t)) * Real.exp t = ∑ i, Real.exp (z i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_add, sub_add_cancel]
  constructor
  · intro h
    refine ⟨fun i ↦ Real.exp (z i - t), ?_,
      fun i ↦ exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl⟩
    have hmul : (∑ i, Real.exp (z i - t)) * Real.exp t ≤ 1 * Real.exp t := by
      rw [hfactor, one_mul]; exact h
    exact le_of_mul_le_mul_right hmul (Real.exp_pos t)
  · rintro ⟨u, hsum, hu⟩
    have hle : ∑ i, Real.exp (z i - t) ≤ 1 :=
      (Finset.sum_le_sum fun i _ ↦ exp_le_iff_expTriple_mem_exponentialCone.mpr (hu i)).trans hsum
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
    rw [hfactor, one_mul] at hmul
    exact hmul

/-- `log (∑ i, exp (z i))` is the exact least element of its `|ι|`-exponential-cone epigraph fiber
over any nonempty finite index type `ι`. -/
theorem isLeast_log_sum_exp_epigraph {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    IsLeast
      {t : ℝ | ∃ u : ι → ℝ, ∑ i, u i ≤ 1 ∧ ∀ i, expTriple (z i - t) 1 (u i) ∈ exponentialCone}
      (Real.log (∑ i, Real.exp (z i))) :=
  ⟨(log_sum_exp_le_iff_exists_exponentialCone z _).mp le_rfl,
   fun t ht ↦ (log_sum_exp_le_iff_exists_exponentialCone z t).mpr ht⟩

end EpigraphAtoms

/-! ### Concrete primal and dual exponential cone benchmark witnesses -/

section BenchmarkWitnesses

/-- The point `expTriple 0 1 2` lies in the open interior of `ProperCone.exponentialCone`. -/
theorem expTriple_zero_one_two_mem_interior_exponentialCone :
    expTriple 0 1 2 ∈ interior (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := by simp

/-- The smooth boundary point `expTriple 0 1 1` (`1 * exp (0 / 1) = 1`) belongs to
`ProperCone.exponentialCone`. -/
theorem expTriple_zero_one_one_mem_exponentialCone :
    expTriple 0 1 1 ∈ exponentialCone := by simp

/-- The smooth boundary point `expTriple 0 1 1` does not belong to the interior of
`ProperCone.exponentialCone`. -/
theorem expTriple_zero_one_one_not_mem_interior_exponentialCone :
    expTriple 0 1 1 ∉ interior (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := by simp

/-- The singular boundary ray point `expTriple (-1) 0 1` (`y = 0`, `x ≤ 0`, `0 ≤ z`) belongs to
`ProperCone.exponentialCone`. -/
theorem expTriple_neg_one_zero_one_mem_exponentialCone :
    expTriple (-1) 0 1 ∈ exponentialCone := by simp

/-- The singular boundary ray point `expTriple (-1) 0 1` does not belong to the interior of
`ProperCone.exponentialCone`. -/
theorem expTriple_neg_one_zero_one_not_mem_interior_exponentialCone :
    expTriple (-1) 0 1 ∉ interior (exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := by simp

/-- The point `expTriple 1 0 1` (`x > 0`, `y = 0`, `z > 0`) lies outside
`ProperCone.exponentialCone`, witnessing necessity of `x ≤ 0` on the singular `y = 0` boundary. -/
theorem expTriple_one_zero_one_not_mem_exponentialCone :
    expTriple 1 0 1 ∉ exponentialCone := by simp

/-- The point `expTriple 0 1 0` (`y > 0`, `z = 0`) lies outside `ProperCone.exponentialCone`. -/
theorem expTriple_zero_one_zero_not_mem_exponentialCone :
    expTriple 0 1 0 ∉ exponentialCone := by simp

/-- The point `expTriple (-1) 1 2` lies in the open interior of `ProperCone.dualExponentialCone`
since `exp (-2) < 1 < 2`. -/
theorem expTriple_neg_one_one_two_mem_interior_dualExponentialCone :
    expTriple (-1) 1 2 ∈ interior (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [expTriple_mem_interior_dualExponentialCone_iff]
  refine ⟨by norm_num, ?_⟩
  have hexp : Real.exp (1 / (-1 : ℝ) - 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- The smooth dual boundary point `expTriple (-1) (-1) 1` (`-(-1) * exp ((-1)/(-1) - 1) = 1`)
belongs to `ProperCone.dualExponentialCone`. -/
theorem expTriple_neg_one_neg_one_one_mem_dualExponentialCone :
    expTriple (-1) (-1) 1 ∈ dualExponentialCone := by
  rw [expTriple_mem_dualExponentialCone_iff]
  exact Or.inl ⟨by norm_num, by norm_num, by norm_num⟩

/-- The smooth dual boundary point `expTriple (-1) (-1) 1` does not belong to the interior of
`ProperCone.dualExponentialCone`. -/
theorem expTriple_neg_one_neg_one_one_not_mem_interior_dualExponentialCone :
    expTriple (-1) (-1) 1 ∉ interior (dualExponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [expTriple_mem_interior_dualExponentialCone_iff]; norm_num

/-- The singular dual boundary point `expTriple 0 1 1` (`u = 0`, `0 ≤ v`, `0 ≤ w`) belongs to
`ProperCone.dualExponentialCone`. -/
theorem expTriple_zero_one_one_mem_dualExponentialCone :
    expTriple 0 1 1 ∈ dualExponentialCone := by simp

/-- The positive-octant point `expTriple 1 1 1` (`u > 0`) lies outside
`ProperCone.dualExponentialCone`. -/
theorem expTriple_one_one_one_not_mem_dualExponentialCone :
    expTriple 1 1 1 ∉ dualExponentialCone := by simp

end BenchmarkWitnesses

end ProperCone
