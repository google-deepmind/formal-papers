module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveExpSum
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Linear-Phase Plane Curve Exponential Sums, Bombieri--Chalk--Smith Bound, and Discrepancy

This module develops linear-phase exponential sums along affine plane curves over
$\mathbb{Z}/N\mathbb{Z}$, unconditional base cases and hypothesis-sharpness obstructions, the
Bombieri--Chalk--Smith exponential sum theorem, and its arithmetic-progression
zero-locus discrepancy corollaries:

1. **Plane curve linear-phase exponential sums and bridges** (`MvPolynomial`):
   `planeCurveLinearExpSum`, ordered-pair and zero-finset cardinality/sum bridges to
   `ProgressionFourier`, evaluation identities at zero frequency, constants, and scalar multiples,
   and the triangle-inequality bound `norm_planeCurveLinearExpSum_le_card`.
2. **Bombieri--Chalk--Smith predicate, base cases, and sharpness counterexamples**:
   `SatisfiesBombieriChalkSmithBound`, unconditional exact vanishing and bound satisfaction for
   non-parallel affine lines ($d = 1$) and the nonlinear parabola $X_0^2 - X_1$ ($d = 2$),
   (under standard Lean axioms) absence of linear factors on geometrically irreducible curves of
   degree $d \ge 2$, and
   parallel-line sharpness counterexamples showing that non-divisibility by $b_1 X_0 + b_2 X_1 + c$
   cannot be omitted.
3. **Bombieri--Chalk--Smith theorem and corollaries**:
   `bombieriChalkSmith_exponential_bound` (Bombieri 1966, Chalk--Smith 1971,
   Garaev--Hernández 2017), its specializations to geometrically irreducible curves and
   scheme-theoretic plane varieties of degree $d \ge 2$, and the $18\, d^2 \sqrt{p}\, (\log p)^2$
   arithmetic-progression zero-locus discrepancy bounds via `ProgressionFourier`.

## Main declarations

* `MvPolynomial.planeCurveLinearExpSum`, `MvPolynomial.planeCurveLinearExpSum_def`,
  `MvPolynomial.card_filter_prod_eval_eq_zero`, `MvPolynomial.card_filter_prod_mem_eval_eq_zero`,
  `MvPolynomial.card_filter_univ_mem_prod_eval_eq_zero`,
  `MvPolynomial.planeCurveLinearExpSum_eq_sum_prod`,
  `MvPolynomial.norm_planeCurveLinearExpSum_le_card`.
* `MvPolynomial.SatisfiesBombieriChalkSmithBound`,
  `MvPolynomial.satisfiesBombieriChalkSmithBound_iff`,
  `MvPolynomial.planeCurveLinearExpSum_eq_zero_of_totalDegree_eq_one`,
  `MvPolynomial.satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one_zmod`,
  `MvPolynomial.satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one`,
  `MvPolynomial.satisfiesBombieriChalkSmithBound_X_one_one_zero`,
  `MvPolynomial.planeCurveLinearExpSum_X_zero_sq_sub_X_one_one_zero`,
  `MvPolynomial.satisfiesBombieriChalkSmithBound_X_zero_sq_sub_X_one_one_zero`,
  `MvPolynomial.planeCurveLinearExpSum_X_zero_one_zero`,
  `MvPolynomial.not_satisfiesBombieriChalkSmithBound_X_zero_one_zero`,
  `MvPolynomial.exists_nontrivial_not_satisfiesBombieriChalkSmithBound`,
  `MvPolynomial.not_linear_dvd_map_algebraMap_of_isAbsolutelyIrreducible`.
* `MvPolynomial.bombieriChalkSmith_exponential_bound`: Bombieri--Chalk--Smith exponential bound.
* `MvPolynomial.norm_planeCurveLinearExpSum_le`,
  `MvPolynomial.norm_planeCurveLinearExpSum_le_of_isAbsolutelyIrreducible`,
  `MvPolynomial.norm_planeCurveLinearExpSum_le_of_isGeometricallyIntegralVarietyOver`,
  `MvPolynomial.abs_card_zero_mem_prod_sub_le`,
  `MvPolynomial.abs_card_filter_zeroFinset_sub_le`,
  `MvPolynomial.abs_card_zero_mem_prod_sub_le_of_isAbsolutelyIrreducible`,
  `MvPolynomial.abs_card_zero_mem_prod_sub_le_of_isGeometricallyIntegralVarietyOver`:
  exponential sum and arithmetic-progression discrepancy corollaries.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Linear-phase plane curve exponential sums, base cases, and sharpness -/

section PlaneCurveLinearExpSum

/-- Over $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$), `MvPolynomial.planeCurveLinearExpSum f b₁ b₂` is the
linear-phase exponential sum $\sum_{x \in V_{\mathbb{Z}/N\mathbb{Z}}(f)} \psi_N(b_1 x_0 + b_2 x_1)$
along the affine zero locus of $f \in (\mathbb{Z}/N\mathbb{Z})[X_0, X_1]$. -/
noncomputable def planeCurveLinearExpSum {N : ℕ} [NeZero N]
    (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) : ℂ :=
  ∑ x ∈ affineHypersurfaceZeroFinset (ZMod N) f, ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1)

/-- Definitional unfolding of `MvPolynomial.planeCurveLinearExpSum`. -/
lemma planeCurveLinearExpSum_def {N : ℕ} [NeZero N]
    (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) :
    f.planeCurveLinearExpSum b₁ b₂ =
      ∑ x ∈ affineHypersurfaceZeroFinset (ZMod N) f, ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) :=
  rfl

private def prodEquivFinTwo (α : Type*) : α × α ≃ (Fin 2 → α) where
  toFun z := ![z.1, z.2]
  invFun x := (x 0, x 1)
  left_inv z := by cases z; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

private lemma cons_zero_one_eq {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x :=
  (prodEquivFinTwo α).right_inv x

/-- Cardinality bridge identifying the ordered-pair zero filter in $F \times F$ with
`MvPolynomial.affineHypersurfaceCard F f`. -/
@[simp]
theorem card_filter_prod_eval_eq_zero {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (f : MvPolynomial (Fin 2) F) :
    ((Finset.univ : Finset (F × F)).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card =
      affineHypersurfaceCard F f := by
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  refine Finset.card_bij (fun z _ ↦ prodEquivFinTwo F z)
    (fun z hz ↦ (mem_affineHypersurfaceZeroFinset_iff f _).mpr (Finset.mem_filter.mp hz).2)
    (fun _ _ _ _ h ↦ (prodEquivFinTwo F).injective h) fun x hx ↦ ?_
  refine ⟨(x 0, x 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, cons_zero_one_eq x⟩
  rw [cons_zero_one_eq]
  exact (mem_affineHypersurfaceZeroFinset_iff f x).mp hx

/-- Cardinality bridge identifying the Cartesian-product zero filter $(I_1 \times I_2) \cap V_F(f)$
with the restricted zero finset on `MvPolynomial.affineHypersurfaceZeroFinset`. -/
theorem card_filter_prod_mem_eval_eq_zero {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (f : MvPolynomial (Fin 2) F) (I₁ I₂ : Finset F) :
    ((I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card =
      ((affineHypersurfaceZeroFinset F f).filter (fun x ↦ x 0 ∈ I₁ ∧ x 1 ∈ I₂)).card := by
  refine Finset.card_bij (fun z _ ↦ prodEquivFinTwo F z) (fun z hz ↦ ?_)
    (fun _ _ _ _ h ↦ (prodEquivFinTwo F).injective h) fun x hx ↦ ?_
  · rcases Finset.mem_filter.mp hz with ⟨hzI, hzf⟩
    rcases Finset.mem_product.mp hzI with ⟨hz1, hz2⟩
    exact Finset.mem_filter.mpr ⟨(mem_affineHypersurfaceZeroFinset_iff f _).mpr hzf, hz1, hz2⟩
  · rcases Finset.mem_filter.mp hx with ⟨hxf, hx1, hx2⟩
    refine ⟨(x 0, x 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, ?_⟩,
      cons_zero_one_eq x⟩
    rw [cons_zero_one_eq]
    exact (mem_affineHypersurfaceZeroFinset_iff f x).mp hxf

/-- Cardinality bridge identifying the double filter on `Finset.univ : Finset (F × F)` with
`(I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)`. -/
theorem card_filter_univ_mem_prod_eval_eq_zero {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] (f : MvPolynomial (Fin 2) F) (I₁ I₂ : Finset F) :
    (((Finset.univ : Finset (F × F)).filter (fun z ↦ eval ![z.1, z.2] f = 0)).filter
        (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card =
      ((I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card := by
  congr 1; ext ⟨x, y⟩; simp [and_comm]

/-- Ordered-pair representation of `MvPolynomial.planeCurveLinearExpSum`, matching
`ZMod.abs_card_bivariate_zero_mem_prod_sub_le_nine_mul_sq_log`. -/
theorem planeCurveLinearExpSum_eq_sum_prod {N : ℕ} [NeZero N]
    (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) :
    f.planeCurveLinearExpSum b₁ b₂ =
      ∑ z ∈ (Finset.univ : Finset (ZMod N × ZMod N)).filter (fun z ↦ eval ![z.1, z.2] f = 0),
        ZMod.stdAddChar (b₁ * z.1 + b₂ * z.2) := by
  rw [planeCurveLinearExpSum_def]; symm
  refine Finset.sum_bij (fun z _ ↦ prodEquivFinTwo (ZMod N) z)
    (fun z hz ↦ (mem_affineHypersurfaceZeroFinset_iff f _).mpr (Finset.mem_filter.mp hz).2)
    (fun _ _ _ _ h ↦ (prodEquivFinTwo (ZMod N)).injective h)
    (fun x hx ↦ ⟨(x 0, x 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      cons_zero_one_eq x⟩) (fun _ _ ↦ rfl)
  rw [cons_zero_one_eq]
  exact (mem_affineHypersurfaceZeroFinset_iff f x).mp hx

/-- At zero frequency `(0, 0)`, `planeCurveLinearExpSum` equals the rational point count. -/
@[simp, grind =]
lemma planeCurveLinearExpSum_zero_freq {N : ℕ} [NeZero N]
    (f : MvPolynomial (Fin 2) (ZMod N)) :
    f.planeCurveLinearExpSum 0 0 = (affineHypersurfaceCard (ZMod N) f : ℂ) := by
  simp [planeCurveLinearExpSum_def]

/-- Linear exponential sum along the zero polynomial over `(ZMod N)²`. -/
@[simp, grind =]
lemma planeCurveLinearExpSum_zero {N : ℕ} [NeZero N] (b₁ b₂ : ZMod N) :
    (0 : MvPolynomial (Fin 2) (ZMod N)).planeCurveLinearExpSum b₁ b₂ =
      if b₁ = 0 ∧ b₂ = 0 then (N : ℂ) ^ 2 else 0 := by
  rw [planeCurveLinearExpSum_eq_sum_prod]
  have huniv :
      (Finset.univ : Finset (ZMod N × ZMod N)).filter
        (fun z ↦ eval ![z.1, z.2] (0 : MvPolynomial (Fin 2) (ZMod N)) = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ by simp
  rw [huniv, Fintype.sum_prod_type]
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ZMod.sum_stdAddChar_mul]
  by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0 <;> simp [hb₁, hb₂, sq]

/-- A nonzero constant polynomial has empty zero locus and vanishing `planeCurveLinearExpSum`. -/
@[simp]
lemma planeCurveLinearExpSum_C_ne_zero {N : ℕ} [NeZero N] {c : ZMod N} (hc : c ≠ 0)
    (b₁ b₂ : ZMod N) :
    (C c : MvPolynomial (Fin 2) (ZMod N)).planeCurveLinearExpSum b₁ b₂ = 0 := by
  simp [planeCurveLinearExpSum_def, hc]

/-- The constant polynomial `1` over nontrivial `ZMod N` has vanishing `planeCurveLinearExpSum`. -/
@[simp, grind =]
lemma planeCurveLinearExpSum_one {N : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (b₁ b₂ : ZMod N) :
    (1 : MvPolynomial (Fin 2) (ZMod N)).planeCurveLinearExpSum b₁ b₂ = 0 := by
  rw [← C_1]; exact planeCurveLinearExpSum_C_ne_zero one_ne_zero b₁ b₂

/-- Nonzero scalar multiplication leaves `planeCurveLinearExpSum` unchanged. -/
@[simp]
lemma planeCurveLinearExpSum_smul_of_ne_zero {N : ℕ} [NeZero N] [NoZeroDivisors (ZMod N)]
    {c : ZMod N} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) :
    (c • f).planeCurveLinearExpSum b₁ b₂ = f.planeCurveLinearExpSum b₁ b₂ := by
  simp [planeCurveLinearExpSum_def, hc]

/-- Multiplication by a nonzero constant polynomial leaves `planeCurveLinearExpSum` unchanged. -/
@[simp]
lemma planeCurveLinearExpSum_C_mul_of_ne_zero {N : ℕ} [NeZero N] [NoZeroDivisors (ZMod N)]
    {c : ZMod N} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) :
    (C c * f).planeCurveLinearExpSum b₁ b₂ = f.planeCurveLinearExpSum b₁ b₂ := by
  rw [← smul_eq_C_mul, planeCurveLinearExpSum_smul_of_ne_zero hc]

/-- Triangle-inequality bound `‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ N_{ZMod N}(f)`. -/
theorem norm_planeCurveLinearExpSum_le_card {N : ℕ} [NeZero N]
    (f : MvPolynomial (Fin 2) (ZMod N)) (b₁ b₂ : ZMod N) :
    ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ affineHypersurfaceCard (ZMod N) f := by
  rw [planeCurveLinearExpSum_def, ← card_affineHypersurfaceZeroFinset (ZMod N) f]
  exact (norm_sum_le _ _).trans (by simp)

end PlaneCurveLinearExpSum

section BombieriChalkSmithBaseAndCounterexamples

/-- For a prime $p$, $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ and $(b_1, b_2)$ satisfy the
**Bombieri--Chalk--Smith exponential sum bound** if
$\bigl\|\sum_{f(x) = 0} \psi_p(b_1 x_0 + b_2 x_1)\bigr\| \le 2\, \deg(f)^2 \sqrt{p}$. -/
def SatisfiesBombieriChalkSmithBound {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) (b₁ b₂ : ZMod p) : Prop :=
  ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p

/-- Characterization of `SatisfiesBombieriChalkSmithBound` by its explicit norm inequality. -/
@[simp, grind =]
theorem satisfiesBombieriChalkSmithBound_iff {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) (b₁ b₂ : ZMod p) :
    SatisfiesBombieriChalkSmithBound f b₁ b₂ ↔
      ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p :=
  Iff.rfl

/-- Nonzero scalar multiplication preserves `MvPolynomial.SatisfiesBombieriChalkSmithBound`. -/
lemma satisfiesBombieriChalkSmithBound_smul_iff_of_ne_zero {p : ℕ} [Fact p.Prime] {c : ZMod p}
    (hc : c ≠ 0) (f : MvPolynomial (Fin 2) (ZMod p)) (b₁ b₂ : ZMod p) :
    SatisfiesBombieriChalkSmithBound (c • f) b₁ b₂ ↔ SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  simp [satisfiesBombieriChalkSmithBound_iff, hc]

/-- Multiplication by a nonzero constant polynomial preserves
`MvPolynomial.SatisfiesBombieriChalkSmithBound`. -/
lemma satisfiesBombieriChalkSmithBound_C_mul_iff_of_ne_zero {p : ℕ} [Fact p.Prime] {c : ZMod p}
    (hc : c ≠ 0) (f : MvPolynomial (Fin 2) (ZMod p)) (b₁ b₂ : ZMod p) :
    SatisfiesBombieriChalkSmithBound (C c * f) b₁ b₂ ↔
      SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  rw [← smul_eq_C_mul, satisfiesBombieriChalkSmithBound_smul_iff_of_ne_zero hc]

/-- **Exact Vanishing on Non-Parallel Affine Lines ($d = 1$)**: for prime $p$, $f$ of total degree
$1$, and $(b_1, b_2) \ne (0, 0)$, if no $b_1 X_0 + b_2 X_1 + c$ ($c \in \mathbb{Z}/p\mathbb{Z}$)
divides $f$, then $b_1 x_0 + b_2 x_1$ bijects $V_{\mathbb{Z}/p\mathbb{Z}}(f)$ onto
$\mathbb{Z}/p\mathbb{Z}$ and `f.planeCurveLinearExpSum b₁ b₂ = 0`. -/
theorem planeCurveLinearExpSum_eq_zero_of_totalDegree_eq_one {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.totalDegree = 1) {b₁ b₂ : ZMod p}
    (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : ZMod p, ¬ (C b₁ * X 0 + C b₂ * X 1 + C c ∣ f)) :
    f.planeCurveLinearExpSum b₁ b₂ = 0 := by
  set a₀ : ZMod p := f.coeff 0
  set a₁ : ZMod p := f.coeff (Finsupp.single 0 1)
  set a₂ : ZMod p := f.coeff (Finsupp.single 1 1)
  have hf_eq : f = C a₀ + C a₁ * X 0 + C a₂ * X 1 := by
    conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hf.le]
    rw [Fin.sum_univ_two]; ring
  have ha_ne : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hf
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  set Δ : ZMod p := a₁ * b₂ - a₂ * b₁
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    have hprop : ∃ u : ZMod p, u ≠ 0 ∧ a₁ = u * b₁ ∧ a₂ = u * b₂ := by
      by_cases hb₁ : b₁ = 0
      · have hb₂ : b₂ ≠ 0 := fun hb₂0 ↦ hb (Prod.ext hb₁ hb₂0)
        have ha₁0 : a₁ = 0 :=
          (mul_eq_zero.mp (by linear_combination hΔ0 + a₂ * hb₁ : a₁ * b₂ = 0)).resolve_right hb₂
        have ha₂ : a₂ ≠ 0 := ha_ne.resolve_left (not_not.mpr ha₁0)
        exact ⟨a₂ * b₂⁻¹, mul_ne_zero ha₂ (inv_ne_zero hb₂),
          by simp [ha₁0, hb₁], by rw [mul_assoc, inv_mul_cancel₀ hb₂, mul_one]⟩
      · have ha₂_eq : a₂ = a₁ * b₁⁻¹ * b₂ := by
          apply mul_right_cancel₀ hb₁
          calc
            a₂ * b₁ = a₁ * b₂ := by linear_combination -hΔ0
            _ = a₁ * (b₁⁻¹ * b₁) * b₂ := by rw [inv_mul_cancel₀ hb₁, mul_one]
            _ = (a₁ * b₁⁻¹ * b₂) * b₁ := by ring
        have ha₁ : a₁ ≠ 0 := fun ha₁0 ↦ ha_ne.elim (· ha₁0) fun h2 ↦ h2 (by simp [ha₂_eq, ha₁0])
        exact ⟨a₁ * b₁⁻¹, mul_ne_zero ha₁ (inv_ne_zero hb₁),
          by rw [mul_assoc, inv_mul_cancel₀ hb₁, mul_one], ha₂_eq⟩
    obtain ⟨u, hu, ha₁u, ha₂u⟩ := hprop
    refine hndvd (u⁻¹ * a₀) ⟨C u, ?_⟩
    have hua : a₀ = u * (u⁻¹ * a₀) := by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    rw [hf_eq, ha₁u, ha₂u]; conv_lhs => rw [hua]
    simp only [C_mul]; ring
  have heval : ∀ x : Fin 2 → ZMod p, eval x f = a₀ + a₁ * x 0 + a₂ * x 1 := fun x ↦ by
    rw [hf_eq, map_add, map_add, map_mul, map_mul, eval_C, eval_C, eval_C, eval_X, eval_X]
  let invMap : ZMod p → (Fin 2 → ZMod p) :=
    fun t ↦ ![Δ⁻¹ * (-a₀ * b₂ - a₂ * t), Δ⁻¹ * (a₁ * t + a₀ * b₁)]
  have hinv_zero : ∀ t : ZMod p, eval (invMap t) f = 0 := fun t ↦ by
    rw [heval]
    simp only [invMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlin : a₁ * (Δ⁻¹ * (-a₀ * b₂ - a₂ * t)) + a₂ * (Δ⁻¹ * (a₁ * t + a₀ * b₁)) =
        (Δ * Δ⁻¹) * (-a₀) := by dsimp only [Δ]; ring
    rw [add_assoc, hlin, mul_inv_cancel₀ hΔ, one_mul, add_neg_cancel]
  have hinv_phase : ∀ t : ZMod p, b₁ * invMap t 0 + b₂ * invMap t 1 = t := fun t ↦ by
    simp only [invMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlin : b₁ * (Δ⁻¹ * (-a₀ * b₂ - a₂ * t)) + b₂ * (Δ⁻¹ * (a₁ * t + a₀ * b₁)) =
        (Δ * Δ⁻¹) * t := by dsimp only [Δ]; ring
    rw [hlin, mul_inv_cancel₀ hΔ, one_mul]
  have hleft : ∀ x : Fin 2 → ZMod p, eval x f = 0 → invMap (b₁ * x 0 + b₂ * x 1) = x :=
    fun x hx ↦ by
      rw [heval] at hx; ext i; fin_cases i
      · simp only [Fin.zero_eta, invMap, Matrix.cons_val_zero]
        have h0 : -a₀ * b₂ - a₂ * (b₁ * x 0 + b₂ * x 1) =
            Δ * x 0 - (a₀ + a₁ * x 0 + a₂ * x 1) * b₂ := by dsimp only [Δ]; ring
        rw [h0, hx, zero_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
      · simp only [Fin.mk_one, invMap, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : a₁ * (b₁ * x 0 + b₂ * x 1) + a₀ * b₁ =
            Δ * x 1 + (a₀ + a₁ * x 0 + a₂ * x 1) * b₁ := by dsimp only [Δ]; ring
        rw [h1, hx, zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  rw [planeCurveLinearExpSum_def]
  have hbij :
      ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) =
        ∑ t : ZMod p, (ZMod.stdAddChar (1 * t) : ℂ) := by
    refine Finset.sum_bij (fun x _ ↦ b₁ * x 0 + b₂ * x 1) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun t _ ↦ ⟨invMap t, (mem_affineHypersurfaceZeroFinset_iff f _).mpr (hinv_zero t),
        hinv_phase t⟩) (fun _ _ ↦ by rw [one_mul])
    rw [← hleft x₁ ((mem_affineHypersurfaceZeroFinset_iff f x₁).mp hx₁), heq,
      hleft x₂ ((mem_affineHypersurfaceZeroFinset_iff f x₂).mp hx₂)]
  rw [hbij, ZMod.sum_stdAddChar_mul, ite_eq_right one_ne_zero]

/-- **Unconditional $d = 1$ Base Case (Rational Non-Divisibility)**: for prime $p$, degree-$1$
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$, and $(b_1, b_2) \ne (0, 0)$ with no rational parallel
linear divisor, $f$ satisfies `MvPolynomial.SatisfiesBombieriChalkSmithBound` unconditionally. -/
theorem satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one_zmod {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.totalDegree = 1) {b₁ b₂ : ZMod p}
    (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : ZMod p, ¬ (C b₁ * X 0 + C b₂ * X 1 + C c ∣ f)) :
    SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  rw [satisfiesBombieriChalkSmithBound_iff,
    planeCurveLinearExpSum_eq_zero_of_totalDegree_eq_one hf hb hndvd, norm_zero]
  positivity

/-- **Unconditional $d = 1$ Base Case (Geometric Non-Divisibility)**: for prime $p$, degree-$1$
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$, and $(b_1, b_2) \ne (0, 0)$ with no parallel linear
factor over $\overline{\mathbb{F}_p}$, $f$ satisfies `MvPolynomial.SatisfiesBombieriChalkSmithBound`
unconditionally. -/
theorem satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.totalDegree = 1) {b₁ b₂ : ZMod p}
    (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  refine satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one_zmod hf hb fun c ⟨q, hq⟩ ↦ ?_
  apply hndvd (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c)
  refine ⟨MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) q, ?_⟩
  have hmap := congrArg (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) hq
  simpa only [map_mul, map_add, map_C, map_X] using hmap

/-- Positive `Nontrivial` witness for `MvPolynomial.SatisfiesBombieriChalkSmithBound`: the line
$X_1 = 0$ with non-parallel frequency $(1, 0)$ over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem satisfiesBombieriChalkSmithBound_X_one_one_zero (p : ℕ) [Fact p.Prime] :
    SatisfiesBombieriChalkSmithBound (X 1 : MvPolynomial (Fin 2) (ZMod p)) 1 0 := by
  refine satisfiesBombieriChalkSmithBound_of_totalDegree_eq_one_zmod (totalDegree_X 1)
    (fun h ↦ one_ne_zero (Prod.mk.inj h).1) fun c ⟨q, hq⟩ ↦ ?_
  have hev0 := congrArg (eval ![-c, 1]) hq; simp at hev0

/-- **Nonlinear Parabola Exponential Sum Evaluation ($d = 2$)**: for every integer $N > 1$, the
linear-phase exponential sum along the parabola $X_0^2 - X_1 = 0$ at frequency $(1, 0)$ over
$\mathbb{Z}/N\mathbb{Z}$ vanishes identically. -/
theorem planeCurveLinearExpSum_X_zero_sq_sub_X_one_one_zero {N : ℕ} [NeZero N] (hN : 1 < N) :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) (ZMod N)).planeCurveLinearExpSum 1 0 = 0 := by
  let hnt : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
  rw [planeCurveLinearExpSum_def]
  have hbij :
      ∑ x ∈ affineHypersurfaceZeroFinset (ZMod N)
          (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) (ZMod N)),
          ZMod.stdAddChar (1 * x 0 + 0 * x 1) =
        ∑ t : ZMod N, (ZMod.stdAddChar (1 * t) : ℂ) := by
    refine Finset.sum_bij (fun x _ ↦ x 0) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun t _ ↦ ⟨![t, t ^ 2], by simp, rfl⟩) (fun _ _ ↦ by simp)
    have h1 : x₁ 1 = x₁ 0 ^ 2 :=
      (sub_eq_zero.mp (by simpa using (mem_affineHypersurfaceZeroFinset_iff _ x₁).mp hx₁)).symm
    have h2 : x₂ 1 = x₂ 0 ^ 2 :=
      (sub_eq_zero.mp (by simpa using (mem_affineHypersurfaceZeroFinset_iff _ x₂).mp hx₂)).symm
    ext i; fin_cases i
    · exact heq
    · change x₁ 1 = x₂ 1; rw [h1, h2, heq]
  rw [hbij, ZMod.sum_stdAddChar_mul, ite_eq_right one_ne_zero]

/-- **Unconditional $d = 2$ Nonlinear Base Case**: for every prime $p$, the geometrically
irreducible parabola $X_0^2 - X_1 \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ with frequency $(1, 0)$
satisfies `MvPolynomial.SatisfiesBombieriChalkSmithBound` unconditionally. -/
theorem satisfiesBombieriChalkSmithBound_X_zero_sq_sub_X_one_one_zero (p : ℕ) [Fact p.Prime] :
    SatisfiesBombieriChalkSmithBound (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) (ZMod p)) 1 0 := by
  rw [satisfiesBombieriChalkSmithBound_iff,
    planeCurveLinearExpSum_X_zero_sq_sub_X_one_one_zero (Fact.out : p.Prime).one_lt, norm_zero]
  positivity

/-- **Parallel-Line Exponential Sum Evaluation**: on $X_0 = 0$ with parallel frequency $(1, 0)$
over $\mathbb{Z}/N\mathbb{Z}$, the exponential sum equals $N$. -/
@[simp, grind =]
theorem planeCurveLinearExpSum_X_zero_one_zero {N : ℕ} [NeZero N] :
    (X 0 : MvPolynomial (Fin 2) (ZMod N)).planeCurveLinearExpSum 1 0 = (N : ℂ) := by
  rw [planeCurveLinearExpSum_eq_sum_prod]
  have hfilt :
      (Finset.univ : Finset (ZMod N × ZMod N)).filter
        (fun z ↦ eval ![z.1, z.2] (X 0 : MvPolynomial (Fin 2) (ZMod N)) = 0) =
      ({0} : Finset (ZMod N)) ×ˢ (Finset.univ : Finset (ZMod N)) := by ext ⟨x, y⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_product]; simp

/-- **Parallel-Line Counterexample ($p \ge 5$)**: for every prime $p \ge 5$, the line $f = X_0$
with parallel frequency $(1, 0)$ has exponential sum $p > 2 \sqrt{p}$ and violates
`MvPolynomial.SatisfiesBombieriChalkSmithBound`. -/
theorem not_satisfiesBombieriChalkSmithBound_X_zero_one_zero {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    ¬ SatisfiesBombieriChalkSmithBound (X 0 : MvPolynomial (Fin 2) (ZMod p)) 1 0 := by
  rw [satisfiesBombieriChalkSmithBound_iff, planeCurveLinearExpSum_X_zero_one_zero, totalDegree_X,
    Complex.norm_natCast]
  intro hle
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hsq : (p : ℝ) ^ 2 ≤ (2 * (1 : ℝ) ^ 2 * Real.sqrt p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by simpa using hle) 2
  have hrhs : (2 * (1 : ℝ) ^ 2 * Real.sqrt p) ^ 2 = 4 * (p : ℝ) := by
    calc
      (2 * (1 : ℝ) ^ 2 * Real.sqrt p) ^ 2 = 4 * (Real.sqrt p) ^ 2 := by ring
      _ = 4 * (p : ℝ) := by rw [Real.sq_sqrt (by positivity)]
  rw [hrhs] at hsq; nlinarith

/-- Unconditional negative `Nontrivial` witness for `MvPolynomial.SatisfiesBombieriChalkSmithBound`
(realized at $p = 5$ by the parallel line $X_0 = 0$ at frequency $(1, 0)$). -/
theorem exists_nontrivial_not_satisfiesBombieriChalkSmithBound :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : MvPolynomial (Fin 2) (ZMod p)) (b₁ b₂ : ZMod p),
      1 ≤ f.totalDegree ∧ (b₁, b₂) ≠ (0, 0) ∧ ¬ SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  let hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨5, hp5, X 0, 1, 0, by simp, fun h ↦ one_ne_zero (Prod.mk.inj h).1,
    not_satisfiesBombieriChalkSmithBound_X_zero_one_zero (by omega)⟩

/-- Every geometrically irreducible bivariate polynomial of total degree $d \ge 2$ over a field $F$
has no linear divisor $b_1 X_0 + b_2 X_1 + c$ over $\overline{F}$ for $(b_1, b_2) \ne (0, 0)$. -/
theorem not_linear_dvd_map_algebraMap_of_isAbsolutelyIrreducible {F : Type*} [Field F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    {b₁ b₂ : F} (hb : (b₁, b₂) ≠ (0, 0)) (c : AlgebraicClosure F) :
    ¬ (C (algebraMap F (AlgebraicClosure F) b₁) * X 0 +
        C (algebraMap F (AlgebraicClosure F) b₂) * X 1 + C c ∣
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) := by
  rintro ⟨q, hq⟩
  let ι := algebraMap F (AlgebraicClosure F)
  set L : MvPolynomial (Fin 2) (AlgebraicClosure F) := C (ι b₁) * X 0 + C (ι b₂) * X 1 + C c
  have hL_deg : L.totalDegree = 1 := by
    apply le_antisymm
    · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact (totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp)))
    · by_contra! hlt
      have h0 : L.totalDegree = 0 := by omega
      have hcL := totalDegree_eq_zero_iff_eq_C.mp h0
      apply hb
      have hev0 := congrArg (eval ![0, 0]) hcL
      have hev1 := congrArg (eval ![1, 0]) hcL
      have hev2 := congrArg (eval ![0, 1]) hcL
      simp only [L, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at hev0 hev1 hev2
      exact Prod.ext ((map_eq_zero_iff ι ι.injective).mp (by linear_combination hev1 - hev0))
        ((map_eq_zero_iff ι ι.injective).mp (by linear_combination hev2 - hev0))
  have hf_irr : Irreducible (MvPolynomial.map ι f) := isAbsolutelyIrreducible_iff.mp hf
  have hprod_ne : L * q ≠ 0 := hq ▸ hf_irr.ne_zero
  rcases hf_irr.isUnit_or_isUnit hq with hu | hu
  · have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega
  · have hq0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have htot : (MvPolynomial.map ι f).totalDegree = 1 := by
      rw [hq, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hprod_ne)
        (right_ne_zero_of_mul hprod_ne), hL_deg, hq0]
    rw [totalDegree_map_algebraMap] at htot; omega

end BombieriChalkSmithBaseAndCounterexamples

/-! ### 2. Bombieri--Chalk--Smith exponential sum theorem -/

section BombieriChalkSmithTheorem

/-- **Bombieri--Chalk--Smith Plane Curve Linear-Phase Exponential Sum Theorem**: for every prime
$p$, every $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ of total degree $d = \deg(f) \ge 1$, and
every $(b_1, b_2) \ne (0, 0)$, if the base change of $f$ to $\overline{\mathbb{F}_p}[X_0, X_1]$ is
not divisible by $b_1 X_0 + b_2 X_1 + c$ for any $c \in \overline{\mathbb{F}_p}$, then
$\bigl\|\sum_{f(x) = 0} \psi_p(b_1 x_0 + b_2 x_1)\bigr\| \le 2 d^2 \sqrt{p}$ (Bombieri 1966,
Chalk--Smith 1971, Garaev--Hernández 2017). -/
theorem bombieriChalkSmith_exponential_bound {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : 1 ≤ f.totalDegree)
    {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    SatisfiesBombieriChalkSmithBound f b₁ b₂ := by
  rw [satisfiesBombieriChalkSmithBound_iff, planeCurveLinearExpSum_def]
  exact norm_sum_stdAddChar_affineHypersurface_le hf hb hndvd

end BombieriChalkSmithTheorem

/-! ### 3. Exponential sum and arithmetic-progression discrepancy corollaries -/

section BombieriChalkSmithCorollaries

/-- Direct norm-bound consequence of `MvPolynomial.bombieriChalkSmith_exponential_bound`: for prime
$p$, $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ with $\deg(f) \ge 1$, and $(b_1, b_2) \ne (0, 0)$
such that $b_1 X_0 + b_2 X_1 + c \nmid f_{\overline{\mathbb{F}_p}}$ for all
$c \in \overline{\mathbb{F}_p}$,
$\bigl\|\sum_{f(x) = 0} \psi_p(b_1 x_0 + b_2 x_1)\bigr\| \le 2\, \deg(f)^2 \sqrt{p}$. -/
theorem norm_planeCurveLinearExpSum_le {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : 1 ≤ f.totalDegree)
    {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p :=
  bombieriChalkSmith_exponential_bound hf hb hndvd

/-- Specialization of `MvPolynomial.bombieriChalkSmith_exponential_bound` to geometrically
irreducible bivariate polynomials of total degree $d \ge 2$. -/
theorem norm_planeCurveLinearExpSum_le_of_isAbsolutelyIrreducible {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0)) :
    ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p :=
  norm_planeCurveLinearExpSum_le (by omega) hb
    (not_linear_dvd_map_algebraMap_of_isAbsolutelyIrreducible hf hd hb)

/-- Scheme-theoretic variety specialization of `MvPolynomial.bombieriChalkSmith_exponential_bound`:
if $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ has total degree $d \ge 2$ and its affine plane curve
$V(f) \to \mathrm{Spec}(\mathbb{Z}/p\mathbb{Z})$ is a geometrically integral algebraic variety, then
$\bigl\|\sum_{f(x) = 0} \psi_p(b_1 x_0 + b_2 x_1)\bigr\| \le 2 d^2 \sqrt{p}$ for every
$(b_1, b_2) \ne (0, 0)$. -/
theorem norm_planeCurveLinearExpSum_le_of_isGeometricallyIntegralVarietyOver {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)}
    (hf : (AlgebraicGeometry.affineHypersurface f).IsGeometricallyIntegralVarietyOver (ZMod p))
    (hd : 2 ≤ f.totalDegree) {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0)) :
    ‖f.planeCurveLinearExpSum b₁ b₂‖ ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hd; omega
  exact norm_planeCurveLinearExpSum_le_of_isAbsolutelyIrreducible
    ((AlgebraicGeometry.affineHypersurface.isGeometricallyIntegralVarietyOver_iff hne).mp hf) hd hb

/-- **Arithmetic-Progression Zero-Locus Discrepancy Bound**: if
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ has no linear factor $b_1 X_0 + b_2 X_1 + c$ in
$\overline{\mathbb{F}_p}[X_0, X_1]$ with $(b_1, b_2) \in (\mathbb{Z}/p\mathbb{Z})^2 \setminus
\{(0, 0)\}$, then for all finite arithmetic progressions
$I_1, I_2 \subseteq \mathbb{Z}/p\mathbb{Z}$,
$\bigl||\{(x, y) \in I_1 \times I_2 : f(x, y) = 0\}| -
  \frac{|I_1||I_2|}{p^2} N_{\mathbb{F}_p}(f)\bigr| \le 18\, \deg(f)^2 \sqrt{p}\, (\log p)^2$. -/
theorem abs_card_zero_mem_prod_sub_le {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression)
    (hndvd : ∀ b₁ b₂ : ZMod p, (b₁, b₂) ≠ (0, 0) → ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    |(((I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
          (affineHypersurfaceCard (ZMod p) f : ℝ)| ≤
      18 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p * (Real.log p) ^ 2 := by
  rw [← card_filter_univ_mem_prod_eval_eq_zero, ← card_filter_prod_eval_eq_zero]
  have hdiscr := ZMod.abs_card_bivariate_zero_mem_prod_sub_le_nine_mul_sq_log f hI₁ hI₂
    (B := 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p) ?_
  · calc
      |((((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z ↦ eval ![z.1, z.2] f = 0)).filter
            (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
          ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
            (((Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun z ↦ eval ![z.1, z.2] f = 0)).card : ℝ)|
        ≤ 9 * (2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p) * (Real.log p) ^ 2 := hdiscr
      _ = 18 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p * (Real.log p) ^ 2 := by ring
  · rcases eq_or_ne f.totalDegree 0 with h0 | hpos
    · exact Or.inl ⟨h0, by positivity⟩
    · refine Or.inr fun r hr ↦ ?_
      rw [← planeCurveLinearExpSum_eq_sum_prod]
      exact norm_planeCurveLinearExpSum_le (Nat.pos_of_ne_zero hpos) hr (hndvd r.1 r.2 hr)

/-- Zero-finset formulation of `MvPolynomial.abs_card_zero_mem_prod_sub_le`. -/
theorem abs_card_filter_zeroFinset_sub_le {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression)
    (hndvd : ∀ b₁ b₂ : ZMod p, (b₁, b₂) ≠ (0, 0) → ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    |(((affineHypersurfaceZeroFinset (ZMod p) f).filter
          (fun x ↦ x 0 ∈ I₁ ∧ x 1 ∈ I₂)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
          (affineHypersurfaceCard (ZMod p) f : ℝ)| ≤
      18 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p * (Real.log p) ^ 2 := by
  rw [← card_filter_prod_mem_eval_eq_zero]
  exact abs_card_zero_mem_prod_sub_le f hI₁ hI₂ hndvd

/-- **Arithmetic-Progression Zero-Locus Discrepancy for Geometrically Irreducible Plane Curves**:
every geometrically irreducible polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ of total
degree $d \ge 2$ satisfies
$\bigl||\{(x, y) \in I_1 \times I_2 : f(x, y) = 0\}| -
  \frac{|I_1||I_2|}{p^2} N_{\mathbb{F}_p}(f)\bigr| \le 18 d^2 \sqrt{p}\, (\log p)^2$
for all finite arithmetic progressions $I_1, I_2 \subseteq \mathbb{Z}/p\mathbb{Z}$. -/
theorem abs_card_zero_mem_prod_sub_le_of_isAbsolutelyIrreducible {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    {I₁ I₂ : Finset (ZMod p)} (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression) :
    |(((I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
          (affineHypersurfaceCard (ZMod p) f : ℝ)| ≤
      18 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p * (Real.log p) ^ 2 :=
  abs_card_zero_mem_prod_sub_le f hI₁ hI₂ fun _ _ hb c ↦
    not_linear_dvd_map_algebraMap_of_isAbsolutelyIrreducible hf hd hb c

/-- Scheme-theoretic variety formulation of
`MvPolynomial.abs_card_zero_mem_prod_sub_le_of_isAbsolutelyIrreducible`: if
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ has total degree $d \ge 2$ and its affine plane curve
$V(f) \to \mathrm{Spec}(\mathbb{Z}/p\mathbb{Z})$ is a geometrically integral algebraic variety, then
for all finite arithmetic progressions $I_1, I_2 \subseteq \mathbb{Z}/p\mathbb{Z}$,
$\bigl||\{(x, y) \in I_1 \times I_2 : f(x, y) = 0\}| -
  \frac{|I_1||I_2|}{p^2} N_{\mathbb{F}_p}(f)\bigr| \le 18 d^2 \sqrt{p}\, (\log p)^2$. -/
theorem abs_card_zero_mem_prod_sub_le_of_isGeometricallyIntegralVarietyOver {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)}
    (hf : (AlgebraicGeometry.affineHypersurface f).IsGeometricallyIntegralVarietyOver (ZMod p))
    (hd : 2 ≤ f.totalDegree) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression) :
    |(((I₁ ×ˢ I₂).filter (fun z ↦ eval ![z.1, z.2] f = 0)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
          (affineHypersurfaceCard (ZMod p) f : ℝ)| ≤
      18 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p * (Real.log p) ^ 2 := by
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hd; omega
  exact abs_card_zero_mem_prod_sub_le_of_isAbsolutelyIrreducible
    ((AlgebraicGeometry.affineHypersurface.isGeometricallyIntegralVarietyOver_iff hne).mp hf) hd
    hI₁ hI₂

end BombieriChalkSmithCorollaries

end MvPolynomial
