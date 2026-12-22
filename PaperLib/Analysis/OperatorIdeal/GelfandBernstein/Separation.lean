module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Three-Dimensional Banach-Space $s$-Number Separation

Exact evaluation of $(b_1, c_1, d_1, a_1)$ on the three-dimensional operator
`ContinuousLinearMap.banachSeparationOp` ($\ell_\infty^3(\mathbb{R}) \to \ell_2^3(\mathbb{R})$) and
its transpose `ContinuousLinearMap.banachSeparationDualOp`
($\ell_2^3(\mathbb{R}) \to \ell_1^3(\mathbb{R})$), proving the strict separations
$b_1(B) = c_1(B) = \sqrt{2} < \sqrt{8/3} = d_1(B) = a_1(B)$ and
$b_1(B^\top) = d_1(B^\top) = \sqrt{2} < \sqrt{8/3} = c_1(B^\top) = a_1(B^\top)$.

## Main declarations

* `ContinuousLinearMap.banachSeparationOp`, `ContinuousLinearMap.banachSeparationOp_def`,
  `ContinuousLinearMap.banachSeparationOp_apply`: the 3D operator
  $(x_0, x_1, x_2) \mapsto (x_0 + x_1, x_0 + x_2, x_1 + x_2)$ from $\ell_\infty^3(\mathbb{R})$ to
  $\ell_2^3(\mathbb{R})$.
* `ContinuousLinearMap.banachSeparationDualOp`, `ContinuousLinearMap.banachSeparationDualOp_def`,
  `ContinuousLinearMap.banachSeparationDualOp_apply`: the 3D dual operator
  $\ell_2^3(\mathbb{R}) \to \ell_1^3(\mathbb{R})$.
* `ContinuousLinearMap.bernsteinNumber_banachSeparationOp_one`,
  `ContinuousLinearMap.gelfandNumber_banachSeparationOp_one`,
  `ContinuousLinearMap.kolmogorovNumber_banachSeparationOp_one`,
  `ContinuousLinearMap.singularValue_banachSeparationOp_one`,
  `ContinuousLinearMap.gelfandNumber_banachSeparationOp_one_lt_kolmogorovNumber`: exact values and
  strict separation $c_1(B) < d_1(B)$ at $\sqrt{2} < \sqrt{8/3}$.
* `ContinuousLinearMap.gelfandNumber_banachSeparationDualOp_one`,
  `ContinuousLinearMap.singularValue_banachSeparationDualOp_one`,
  `ContinuousLinearMap.kolmogorovNumber_banachSeparationDualOp_one`,
  `ContinuousLinearMap.bernsteinNumber_banachSeparationDualOp_one`,
  `ContinuousLinearMap.kolmogorovNumber_banachSeparationDualOp_one_lt_gelfandNumber`: exact values
  and strict separation $d_1(B^\top) < c_1(B^\top)$ at $\sqrt{2} < \sqrt{8/3}$.
-/

public section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap
section BanachSeparation

/-- The 3D operator `B : ℓ_∞³(ℝ) →L[ℝ] ℓ_2³(ℝ)`, `(x₀, x₁, x₂) ↦ (x₀+x₁, x₀+x₂, x₁+x₂)`. -/
noncomputable def banachSeparationOp :
    PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 2, x 1 + x 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional formula for `ContinuousLinearMap.banachSeparationOp`. -/
theorem banachSeparationOp_def : banachSeparationOp = LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 2, x 1 + x 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring } := (rfl)

/-- Coordinate evaluation of `ContinuousLinearMap.banachSeparationOp`. -/
@[simp, grind =] theorem banachSeparationOp_apply (x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) :
    (banachSeparationOp x : Fin 3 → ℝ) = ![x 0 + x 1, x 0 + x 2, x 1 + x 2] := (rfl)

/-- The 3D dual operator `Bᵀ : ℓ_2³(ℝ) →L[ℝ] ℓ_1³(ℝ)`, `(y₀, y₁, y₂) ↦ (y₀+y₁, y₀+y₂, y₁+y₂)`. -/
noncomputable def banachSeparationDualOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 1 ![y 0 + y 1, y 0 + y 2, y 1 + y 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional formula for `ContinuousLinearMap.banachSeparationDualOp`. -/
theorem banachSeparationDualOp_def : banachSeparationDualOp = LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 1 ![y 0 + y 1, y 0 + y 2, y 1 + y 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring } := (rfl)

/-- Coordinate evaluation of `ContinuousLinearMap.banachSeparationDualOp`. -/
@[simp, grind =] theorem banachSeparationDualOp_apply (y : EuclideanSpace ℝ (Fin 3)) :
    (banachSeparationDualOp y : Fin 3 → ℝ) = ![y 0 + y 1, y 0 + y 2, y 1 + y 2] := (rfl)

private theorem norm_piLp_top_three_le_iff {x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)} {c : ℝ}
    (hc : 0 ≤ c) : ‖x‖ ≤ c ↔ |x 0| ≤ c ∧ |x 1| ≤ c ∧ |x 2| ≤ c := by
  rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hc]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    by rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> simpa⟩

private theorem abs_apply_le_norm_piLp_top_three (x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i

private theorem norm_sq_euclidean_three (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private theorem norm_piLp_one_three (z : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    ‖z‖ = |z 0| + |z 1| + |z 2| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; simp [Real.norm_eq_abs]

private theorem exists_nonneg_pair_mul (u v w : ℝ) :
    0 ≤ u * v ∨ 0 ≤ u * w ∨ 0 ≤ v * w := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    rcases le_total 0 w with hw | hw
  exacts [Or.inl (mul_nonneg hu hv), Or.inl (mul_nonneg hu hv), Or.inr (Or.inl (mul_nonneg hu hw)),
    Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hv hw)), Or.inr (Or.inr (mul_nonneg hv hw)),
    Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hu hw)),
    Or.inl (mul_nonneg_of_nonpos_of_nonpos hu hv), Or.inl (mul_nonneg_of_nonpos_of_nonpos hu hv)]

private theorem le_bernstein_one_of_pair {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (u₀ u₁ : X) (hli : ∀ a b : ℝ, a • u₀ + b • u₁ = 0 → a = 0 ∧ b = 0)
    (r : ℝ≥0) (hcoerc : ∀ a b : ℝ, (r : ℝ) * ‖a • u₀ + b • u₁‖ ≤ ‖T (a • u₀ + b • u₁)‖) :
    r ≤ T.bernsteinNumber 1 := by
  let v : Fin 2 → X := ![u₀, u₁]
  have hv_li : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    obtain ⟨h0, h1⟩ := hli (c 0) (c 1) (by simpa [v, Fin.sum_univ_two] using hc)
    fin_cases i; exacts [h0, h1]
  have hrank : (1 : Cardinal) < Module.rank ℝ (Submodule.span ℝ (Set.range v)) := by
    have := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hv_li, Fintype.card_fin]
    exact_mod_cast Nat.one_lt_two
  refine T.le_bernsteinNumber hrank fun x hx ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
  simpa [v, Fin.sum_univ_two] using hcoerc (c 0) (c 1)

private theorem gelfandNumber_banachSeparationOp_one_le :
    (banachSeparationOp.gelfandNumber 1 : ℝ) ≤ Real.sqrt 2 := by
  let f : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2, map_add' := fun _ _ ↦ by simp; ring,
      map_smul' := fun _ _ ↦ by simp; ring }
  have hcodim : Module.rank ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ⧸ LinearMap.ker f) ≤ 1 := by
    rw [f.quotKerEquivRange.rank_eq]; exact (Submodule.rank_le _).trans (by simp)
  refine (NNReal.coe_le_coe.mpr (banachSeparationOp.gelfandNumber_le hcodim)).trans
    (opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_)
  have hsum : x.val 0 + x.val 1 + x.val 2 = 0 := x.property
  have hBx : ‖banachSeparationOp x.val‖ ^ 2 = (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 := by
    rw [norm_sq_euclidean_three]
    rw [show banachSeparationOp x.val 0 = -x.val 2 by
          change x.val 0 + x.val 1 = -x.val 2; linarith,
        show banachSeparationOp x.val 1 = -x.val 1 by
          change x.val 0 + x.val 2 = -x.val 1; linarith,
        show banachSeparationOp x.val 2 = -x.val 0 by
          change x.val 1 + x.val 2 = -x.val 0; linarith]
    ring
  have hb (i : Fin 3) : (x.val i) ^ 2 ≤ ‖x‖ ^ 2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_apply_le_norm_piLp_top_three x.val i).trans_eq (Submodule.norm_coe x)) 2)
  have hsq : ‖banachSeparationOp x.val‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [hBx, mul_pow, Real.sq_sqrt (by positivity)]
    have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
    rcases exists_nonneg_pair_mul (x.val 0) (x.val 1) (x.val 2) with hp | hp | hp
    · nlinarith [show (x.val 0 + x.val 1) ^ 2 = (x.val 2) ^ 2 by
        linear_combination (x.val 0 + x.val 1 - x.val 2) * hsum]
    · nlinarith [show (x.val 0 + x.val 2) ^ 2 = (x.val 1) ^ 2 by
        linear_combination (x.val 0 + x.val 2 - x.val 1) * hsum]
    · nlinarith [show (x.val 1 + x.val 2) ^ 2 = (x.val 0) ^ 2 by
        linear_combination (x.val 1 + x.val 2 - x.val 0) * hsum]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private theorem le_bernsteinNumber_banachSeparationOp_one :
    Real.sqrt 2 ≤ (banachSeparationOp.bernsteinNumber 1 : ℝ) := by
  let u₀ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ⊤ ![1, 1, -1]
  let u₁ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ⊤ ![1, -1, 1]
  refine NNReal.coe_le_coe.mpr (le_bernstein_one_of_pair banachSeparationOp u₀ u₁
    (fun a b h ↦ ?_) ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ fun a b ↦ ?_)
  · have h0 : a + b = 0 := by simpa [u₀, u₁] using congrArg (· 0) h
    have h1 : a - b = 0 := by simpa [u₀, u₁, sub_eq_add_neg] using congrArg (· 1) h
    exact ⟨by linarith, by linarith⟩
  · have hx_norm : ‖a • u₀ + b • u₁‖ ≤ |a| + |b| := by
      rw [norm_piLp_top_three_le_iff (by positivity)]
      rw [show (a • u₀ + b • u₁) 0 = a + b by simp [u₀, u₁],
          show (a • u₀ + b • u₁) 1 = a - b by simp [u₀, u₁, sub_eq_add_neg],
          show (a • u₀ + b • u₁) 2 = -a + b by simp [u₀, u₁]]
      exact ⟨abs_add_le a b, abs_sub a b, abs_neg a ▸ abs_add_le (-a) b⟩
    have hBx_sq : ‖banachSeparationOp (a • u₀ + b • u₁)‖ ^ 2 = 4 * (a ^ 2 + b ^ 2) := by
      rw [norm_sq_euclidean_three]
      rw [show banachSeparationOp (a • u₀ + b • u₁) 0 = 2 * a by
            change (a • u₀ + b • u₁) 0 + (a • u₀ + b • u₁) 1 = 2 * a; simp [u₀, u₁]; ring,
          show banachSeparationOp (a • u₀ + b • u₁) 1 = 2 * b by
            change (a • u₀ + b • u₁) 0 + (a • u₀ + b • u₁) 2 = 2 * b; simp [u₀, u₁]; ring,
          show banachSeparationOp (a • u₀ + b • u₁) 2 = 0 by
            change (a • u₀ + b • u₁) 1 + (a • u₀ + b • u₁) 2 = 0; simp [u₀, u₁]; ring]; ring
    have hsq : (Real.sqrt 2 * ‖a • u₀ + b • u₁‖) ^ 2 ≤
        ‖banachSeparationOp (a • u₀ + b • u₁)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hBx_sq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx_norm 2, sq_nonneg (|a| - |b|),
        sq_abs a, sq_abs b]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp hsq

/-- Exact evaluation `b₁(B) = √2` for `banachSeparationOp`. -/
theorem bernsteinNumber_banachSeparationOp_one :
    (banachSeparationOp.bernsteinNumber 1 : ℝ) = Real.sqrt 2 :=
  le_antisymm ((NNReal.coe_le_coe.mpr (banachSeparationOp.bernsteinNumber_le_gelfandNumber 1)).trans
    gelfandNumber_banachSeparationOp_one_le) le_bernsteinNumber_banachSeparationOp_one

/-- Exact evaluation `c₁(B) = √2` for `banachSeparationOp`. -/
theorem gelfandNumber_banachSeparationOp_one :
    (banachSeparationOp.gelfandNumber 1 : ℝ) = Real.sqrt 2 :=
  le_antisymm gelfandNumber_banachSeparationOp_one_le
    (le_bernsteinNumber_banachSeparationOp_one.trans
      (NNReal.coe_le_coe.mpr (banachSeparationOp.bernsteinNumber_le_gelfandNumber 1)))

private theorem cube_quad_le {u v w M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) :
    u ^ 2 + v ^ 2 + w ^ 2 - u * v - u * w - v * w ≤ 4 * M ^ 2 := by
  have same_sign (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : 0 ≤ a * b) :
      a ^ 2 + b ^ 2 - a * b ≤ M ^ 2 := by
    rw [abs_le] at ha hb; rcases le_total (a ^ 2) (b ^ 2) with hsq | hsq
    · nlinarith [(pow_le_pow_iff_left₀ (sq_nonneg a) hab two_ne_zero).mp
        (by nlinarith [sq_nonneg a] : (a ^ 2) ^ 2 ≤ (a * b) ^ 2)]
    · nlinarith [(pow_le_pow_iff_left₀ (sq_nonneg b) hab two_ne_zero).mp
        (by nlinarith [sq_nonneg b] : (b ^ 2) ^ 2 ≤ (a * b) ^ 2)]
  have cross_le (a b c : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
      c ^ 2 - a * c - b * c ≤ 3 * M ^ 2 := by
    rw [abs_le] at ha hb hc
    nlinarith [mul_nonneg (show 0 ≤ M + c by linarith) (show 0 ≤ 2 * M - (a + b) by linarith),
      mul_nonneg (show 0 ≤ M - c by linarith) (show 0 ≤ 2 * M + (a + b) by linarith),
      mul_nonneg (show 0 ≤ M - c by linarith) (show 0 ≤ M + c by linarith)]
  rcases exists_nonneg_pair_mul u v w with hp | hp | hp
  · linarith [same_sign u v hu hv hp, cross_le u v w hu hv hw]
  · linarith [same_sign u w hu hw hp, cross_le u w v hu hw hv]
  · linarith [same_sign v w hv hw hp, cross_le v w u hv hw hu]

private theorem exists_proj_unit_of_finrank_le_one
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} [W.HasOrthogonalProjection]
    (hW_fin : Module.finrank ℝ W ≤ 1) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ≤ 1 ∧
      ∀ z : EuclideanSpace ℝ (Fin 3), W.starProjection z = inner ℝ u z • u := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW_fin with h0 | h1
  · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    subst hbot; exact ⟨0, by simp, fun _ ↦ by simp⟩
  · let b := stdOrthonormalBasis ℝ W; let i₀ : Fin (Module.finrank ℝ W) := ⟨0, by omega⟩
    have : Subsingleton (Fin (Module.finrank ℝ W)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simp [h1])
    refine ⟨(b i₀).val, (b.norm_eq_one i₀).le, fun z ↦ ?_⟩
    have hsum := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _ ↦ L z)
      (b.starProjection_eq_sum_rankOne (U := W))
    change W.starProjection z = _ at hsum
    rw [hsum, sum_apply, Fintype.sum_subsingleton _ i₀]; simp

private theorem orth_compl_two_single_sq_ge {W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    [W.HasOrthogonalProjection] {u : EuclideanSpace ℝ (Fin 3)} (hu_norm : ‖u‖ ≤ 1)
    (hu_proj : ∀ z : EuclideanSpace ℝ (Fin 3), W.starProjection z = inner ℝ u z • u) (i : Fin 3) :
    4 - 4 * (u i) ^ 2 ≤
      ‖(2 : ℝ) • EuclideanSpace.single i (1 : ℝ) -
        W.starProjection ((2 : ℝ) • EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  set ei : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hei_sq : ‖ei‖ ^ 2 = 1 := by rw [norm_sq_euclidean_three]; fin_cases i <;> simp [ei]
  have horth : inner ℝ ((2 : ℝ) • ei - W.starProjection ((2 : ℝ) • ei))
      (W.starProjection ((2 : ℝ) • ei)) = 0 :=
    (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal _) _
      (W.starProjection_apply_mem _)
  have hpyth : ‖(2 : ℝ) • ei‖ ^ 2 =
      ‖(2 : ℝ) • ei - W.starProjection ((2 : ℝ) • ei)‖ ^ 2 + ‖(2 * u i) • u‖ ^ 2 := by
    conv_lhs => rw [(sub_add_cancel ((2 : ℝ) • ei) (W.starProjection ((2 : ℝ) • ei))).symm]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hu_proj, inner_smul_right]
    simp [ei, EuclideanSpace.inner_single_right]
  have h4 : ‖(2 : ℝ) • ei‖ ^ 2 = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hei_sq]; ring
  have hproj_le : ‖(2 * u i) • u‖ ^ 2 ≤ 4 * (u i) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖u‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg u])
      (sq_nonneg (2 * u i))]
  linarith

/-- Exact evaluation `d₁(B) = √(8 / 3)` for `banachSeparationOp`. -/
theorem kolmogorovNumber_banachSeparationOp_one :
    (banachSeparationOp.kolmogorovNumber 1 : ℝ) = Real.sqrt (8 / 3) := by
  apply le_antisymm
  · let diag : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    set W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ diag
    have hW₀_rank : Module.rank ℝ W₀ ≤ 1 := by
      have : FiniteDimensional ℝ W₀ := inferInstance; rw [← Module.finrank_eq_rank]
      exact_mod_cast (finrank_span_le_card ({diag} : Set _)).trans (by simp)
    refine (NNReal.coe_le_coe.mpr (banachSeparationOp.kolmogorovNumber_le hW₀_rank)).trans
      (opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_)
    set c : ℝ := (2 / 3 : ℝ) * (x 0 + x 1 + x 2)
    have hdist : ‖W₀.mkQL (banachSeparationOp x)‖ ≤ ‖banachSeparationOp x - c • diag‖ := by
      rw [W₀.norm_mkQL_apply]
      exact (Metric.infDist_le_dist_of_mem
        (Submodule.smul_mem W₀ c (Submodule.mem_span_singleton_self diag))).trans_eq
        (dist_eq_norm _ _)
    have hdiff_sq : ‖banachSeparationOp x - c • diag‖ ^ 2 =
        (2 / 3 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - x 0 * x 1 - x 0 * x 2 - x 1 * x 2) := by
      rw [norm_sq_euclidean_three]
      rw [show (banachSeparationOp x - c • diag) 0 = x 0 + x 1 - c by
            change x 0 + x 1 - c * 1 = x 0 + x 1 - c; ring,
          show (banachSeparationOp x - c • diag) 1 = x 0 + x 2 - c by
            change x 0 + x 2 - c * 1 = x 0 + x 2 - c; ring,
          show (banachSeparationOp x - c • diag) 2 = x 1 + x 2 - c by
            change x 1 + x 2 - c * 1 = x 1 + x 2 - c; ring]; dsimp [c]; ring
    have hquad := cube_quad_le (abs_apply_le_norm_piLp_top_three x 0)
      (abs_apply_le_norm_piLp_top_three x 1) (abs_apply_le_norm_piLp_top_three x 2)
    refine hdist.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_)
    rw [hdiff_sq, mul_pow, Real.sq_sqrt (by positivity)]; linarith
  · change ((⟨Real.sqrt (8 / 3), Real.sqrt_nonneg _⟩ : ℝ≥0) : ℝ) ≤ _
    refine NNReal.coe_le_coe.mpr (le_kolmogorovNumber_iff.mpr fun W hW ↦ ?_)
    have : FiniteDimensional ℝ W :=
      Module.rank_lt_aleph0_iff.mp (hW.trans_lt Cardinal.natCast_lt_aleph0)
    have : W.HasOrthogonalProjection := inferInstance
    obtain ⟨u, hu_norm, hu_proj⟩ := exists_proj_unit_of_finrank_le_one
      (by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hW)
    let v : Fin 3 → PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
      ![WithLp.toLp ⊤ ![1, 1, -1], WithLp.toLp ⊤ ![1, -1, 1], WithLp.toLp ⊤ ![-1, 1, 1]]
    have hv_norm : ∀ i : Fin 3, ‖v i‖ ≤ 1 := fun i ↦ by
      rw [norm_piLp_top_three_le_iff zero_le_one]; fin_cases i <;> simp [v]
    have hBv : ∀ i : Fin 3, banachSeparationOp (v i) =
        (2 : ℝ) • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      ext j; fin_cases i <;> fin_cases j <;> simp [v, banachSeparationOp] <;> norm_num
    have hq_ge : ∀ i : Fin 3, 4 - 4 * (u i) ^ 2 ≤ ‖W.mkQL (banachSeparationOp (v i))‖ ^ 2 :=
      fun i ↦ by
        have hmk : ‖banachSeparationOp (v i) - W.starProjection (banachSeparationOp (v i))‖ =
            ‖W.mkQL (banachSeparationOp (v i))‖ := by
          rw [W.norm_mkQL_apply, Metric.infDist_eq_iInf, W.starProjection_minimal]
          simp [dist_eq_norm]
        rw [← hmk, hBv i]
        exact orth_compl_two_single_sq_ge hu_norm hu_proj i
    have hop : ∀ i : Fin 3, ‖W.mkQL (banachSeparationOp (v i))‖ ^ 2 ≤
        ‖W.mkQL ∘L banachSeparationOp‖ ^ 2 := fun i ↦
      pow_le_pow_left₀ (norm_nonneg _) (((W.mkQL ∘L banachSeparationOp).le_opNorm (v i)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv_norm i))) 2
    have hu_sum : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≤ 1 := by
      rw [← norm_sq_euclidean_three]; nlinarith [norm_nonneg u]
    have hsq : Real.sqrt (8 / 3) ^ 2 ≤ ‖W.mkQL ∘L banachSeparationOp‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [hq_ge 0, hq_ge 1, hq_ge 2, hop 0, hop 1, hop 2, hu_sum]
    exact_mod_cast (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Exact evaluation `a₁(B) = √(8 / 3)` for `banachSeparationOp`. -/
theorem singularValue_banachSeparationOp_one :
    (banachSeparationOp.singularValue 1 : ℝ) = Real.sqrt (8 / 3) := by
  rw [← banachSeparationOp.kolmogorovNumber_eq_singularValue 1]
  exact kolmogorovNumber_banachSeparationOp_one

/-- Strict separation `c₁(B) < d₁(B)` (`b₁(B) = c₁(B) = √2 < √(8 / 3) = d₁(B) = a₁(B)`). -/
theorem gelfandNumber_banachSeparationOp_one_lt_kolmogorovNumber :
    banachSeparationOp.gelfandNumber 1 < banachSeparationOp.kolmogorovNumber 1 := by
  rw [← NNReal.coe_lt_coe, gelfandNumber_banachSeparationOp_one,
    kolmogorovNumber_banachSeparationOp_one]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private noncomputable def dualPiLpOneIsoTop :
    StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun φ ↦ WithLp.toLp ⊤ fun i ↦ φ (PiLp.single 1 i (1 : ℝ))
      invFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ x 0 * z 0 + x 1 * z 1 + x 2 * z 2, map_add' := fun _ _ ↦ by simp; ring,
          map_smul' := fun _ _ ↦ by simp; ring }
      left_inv := fun φ ↦ by
        ext z; change φ (PiLp.single 1 0 1) * z 0 + φ (PiLp.single 1 1 1) * z 1 +
          φ (PiLp.single 1 2 1) * z 2 = φ z
        conv_rhs => rw [show z = z 0 • PiLp.single 1 0 1 + z 1 • PiLp.single 1 1 1 +
            z 2 • PiLp.single 1 2 1 by ext j; fin_cases j <;> simp]
        simp only [map_add, map_smul, smul_eq_mul]; ring
      right_inv := fun x ↦ by
        ext i; let ei : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := PiLp.single 1 i (1 : ℝ)
        change x 0 * ei 0 + x 1 * ei 1 + x 2 * ei 2 = x i; fin_cases i <;> simp [ei]
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    (fun φ ↦ by
      rw [norm_piLp_top_three_le_iff (norm_nonneg φ)]
      have hb (i : Fin 3) : |φ (PiLp.single 1 i (1 : ℝ))| ≤ ‖φ‖ := by
        have h1 : ‖PiLp.single (p := 1) (β := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ)‖ ≤ 1 := by
          rw [norm_piLp_one_three]; fin_cases i <;> simp
        simpa [Real.norm_eq_abs] using (φ.le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg φ) h1)
      exact ⟨hb 0, hb 1, hb 2⟩)
    (fun x ↦ opNorm_le_bound _ (norm_nonneg x) fun z ↦ by
      change |x 0 * z 0 + x 1 * z 1 + x 2 * z 2| ≤ ‖x‖ * ‖z‖; rw [norm_piLp_one_three]
      have htri : |x 0 * z 0 + x 1 * z 1 + x 2 * z 2| ≤
          |x 0| * |z 0| + |x 1| * |z 1| + |x 2| * |z 2| := by
        calc _ ≤ |x 0 * z 0 + x 1 * z 1| + |x 2 * z 2| := abs_add_le _ _
          _ ≤ (|x 0 * z 0| + |x 1 * z 1|) + |x 2 * z 2| := by gcongr; exact abs_add_le _ _
          _ = _ := by simp [abs_mul]
      nlinarith [abs_apply_le_norm_piLp_top_three x 0, abs_apply_le_norm_piLp_top_three x 1,
        abs_apply_le_norm_piLp_top_three x 2, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)])

private theorem precomp_banachSeparationDualOp_eq :
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        |>.toLinearIsometry.toContinuousLinearMap) ∘L
      (precomp ℝ banachSeparationDualOp :
        StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) →L[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) ∘L
      dualPiLpOneIsoTop.symm.toLinearIsometry.toContinuousLinearMap = banachSeparationOp := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  have h1 : inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((precomp ℝ banachSeparationDualOp) (dualPiLpOneIsoTop.symm x))) y =
      (dualPiLpOneIsoTop.symm x) (banachSeparationDualOp y) := InnerProductSpace.toDual_symm_apply
  change inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((precomp ℝ banachSeparationDualOp) (dualPiLpOneIsoTop.symm x))) y =
    inner ℝ (banachSeparationOp x) y
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  change x 0 * (y 0 + y 1) + x 1 * (y 0 + y 2) + x 2 * (y 1 + y 2) =
    y 0 * (x 0 + x 1) + y 1 * (x 0 + x 2) + y 2 * (x 1 + x 2); ring

private theorem snumber_congr_isometryEquiv (s : TauCeti.SNumbers.SNumberFamily ℝ)
    (hs : TauCeti.SNumbers.IsSNumberSequence s) {X₁ Y₁ X₂ Y₂ : Type}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (eX : X₁ ≃ₗᵢ[ℝ] X₂) (eY : Y₁ ≃ₗᵢ[ℝ] Y₂) (S : X₁ →L[ℝ] Y₁) (n : ℕ) :
    s (eY.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
      eX.symm.toLinearIsometry.toContinuousLinearMap) n = s S n := by
  set T := eY.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
    eX.symm.toLinearIsometry.toContinuousLinearMap
  have bound {A₁ B₁ A₂ B₂ : Type}
      [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
      [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
      (fX : A₁ ≃ₗᵢ[ℝ] A₂) (fY : B₁ ≃ₗᵢ[ℝ] B₂) (R : A₁ →L[ℝ] B₁) :
      s (fY.toLinearIsometry.toContinuousLinearMap ∘L R ∘L
        fX.symm.toLinearIsometry.toContinuousLinearMap) n ≤ s R n :=
    (hs.comp_le _ _ _ n).trans <| (mul_le_of_le_one_right'
      (by exact_mod_cast fX.symm.toLinearIsometry.norm_toContinuousLinearMap_le)).trans
      (mul_le_of_le_one_left' (by exact_mod_cast fY.toLinearIsometry.norm_toContinuousLinearMap_le))
  exact le_antisymm (bound eX eY S) (by
    simpa [← (by ext x; simp [T] : S = eY.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      eX.toLinearIsometry.toContinuousLinearMap)] using bound eX.symm eY.symm T)

/-- Exact evaluation `c₁(Bᵀ) = √(8 / 3)` for `banachSeparationDualOp`. -/
theorem gelfandNumber_banachSeparationDualOp_one :
    (banachSeparationDualOp.gelfandNumber 1 : ℝ) = Real.sqrt (8 / 3) := by
  let _ : NormedAddCommGroup (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := inferInstance
  let _ : NormedAddCommGroup (StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) := inferInstance
  have h2 := snumber_congr_isometryEquiv TauCeti.SNumbers.kolmogorov
    TauCeti.SNumbers.isSNumberSequence_kolmogorov dualPiLpOneIsoTop
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
    (precomp ℝ banachSeparationDualOp) 1
  simp only [TauCeti.SNumbers.kolmogorov_apply, precomp_banachSeparationDualOp_eq] at h2
  rw [← kolmogorovNumber_precomp banachSeparationDualOp 1, ← h2,
    kolmogorovNumber_banachSeparationOp_one]

/-- Exact evaluation `a₁(Bᵀ) = √(8 / 3)` for `banachSeparationDualOp`. -/
theorem singularValue_banachSeparationDualOp_one :
    (banachSeparationDualOp.singularValue 1 : ℝ) = Real.sqrt (8 / 3) := by
  rw [← banachSeparationDualOp.gelfandNumber_eq_singularValue 1]
  exact gelfandNumber_banachSeparationDualOp_one

/-- Exact evaluation `d₁(Bᵀ) = √2` for `banachSeparationDualOp`. -/
theorem kolmogorovNumber_banachSeparationDualOp_one :
    (banachSeparationDualOp.kolmogorovNumber 1 : ℝ) = Real.sqrt 2 := by
  let _ : NormedAddCommGroup (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := inferInstance
  let _ : NormedAddCommGroup (StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) := inferInstance
  have h2 := snumber_congr_isometryEquiv TauCeti.SNumbers.gelfand
    TauCeti.SNumbers.isSNumberSequence_gelfand dualPiLpOneIsoTop
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
    (precomp ℝ banachSeparationDualOp) 1
  simp only [TauCeti.SNumbers.gelfand_apply, precomp_banachSeparationDualOp_eq] at h2
  rw [← gelfandNumber_precomp_eq_kolmogorovNumber banachSeparationDualOp
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional 1, ← h2,
    gelfandNumber_banachSeparationOp_one]

private theorem le_bernsteinNumber_banachSeparationDualOp_one :
    Real.sqrt 2 ≤ (banachSeparationDualOp.bernsteinNumber 1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  refine NNReal.coe_le_coe.mpr (le_bernstein_one_of_pair banachSeparationDualOp e₀ e₁
    (fun a b h ↦ ⟨by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h,
      by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) h⟩)
    ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ fun a b ↦ ?_)
  have hy_sq : ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_sq_euclidean_three]; simp [e₀, e₁]
  have hBy : ‖banachSeparationDualOp (a • e₀ + b • e₁)‖ = |a + b| + |a| + |b| := by
    rw [norm_piLp_one_three]
    rw [show banachSeparationDualOp (a • e₀ + b • e₁) 0 = a + b by
          change (a • e₀ + b • e₁) 0 + (a • e₀ + b • e₁) 1 = a + b; simp [e₀, e₁],
        show banachSeparationDualOp (a • e₀ + b • e₁) 1 = a by
          change (a • e₀ + b • e₁) 0 + (a • e₀ + b • e₁) 2 = a; simp [e₀, e₁],
        show banachSeparationDualOp (a • e₀ + b • e₁) 2 = b by
          change (a • e₀ + b • e₁) 1 + (a • e₀ + b • e₁) 2 = b; simp [e₀, e₁]]
  have hge_a : 2 * |a| ≤ |a + b| + |a| + |b| := by
    linarith [add_sub_cancel_right a b ▸ abs_sub (a + b) b]
  have hge_b : 2 * |b| ≤ |a + b| + |a| + |b| := by
    linarith [add_sub_cancel_left a b ▸ abs_sub (a + b) a]
  have hsq : (Real.sqrt 2 * ‖a • e₀ + b • e₁‖) ^ 2 ≤
      ‖banachSeparationDualOp (a • e₀ + b • e₁)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hy_sq, hBy]
    rcases le_total |a| |b| with hab | hab
    · nlinarith [pow_le_pow_left₀ (by positivity) hge_b 2, sq_abs a, sq_abs b, abs_nonneg a]
    · nlinarith [pow_le_pow_left₀ (by positivity) hge_a 2, sq_abs a, sq_abs b, abs_nonneg b]
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (norm_nonneg _) two_ne_zero).mp hsq

/-- Exact evaluation `b₁(Bᵀ) = √2` for `banachSeparationDualOp`. -/
theorem bernsteinNumber_banachSeparationDualOp_one :
    (banachSeparationDualOp.bernsteinNumber 1 : ℝ) = Real.sqrt 2 :=
  le_antisymm
    ((NNReal.coe_le_coe.mpr (banachSeparationDualOp.bernsteinNumber_le_kolmogorovNumber 1)).trans_eq
      kolmogorovNumber_banachSeparationDualOp_one) le_bernsteinNumber_banachSeparationDualOp_one

/-- Strict separation `d₁(Bᵀ) < c₁(Bᵀ)` (`b₁(Bᵀ) = d₁(Bᵀ) = √2 < √(8 / 3) = c₁(Bᵀ) = a₁(Bᵀ)`). -/
theorem kolmogorovNumber_banachSeparationDualOp_one_lt_gelfandNumber :
    banachSeparationDualOp.kolmogorovNumber 1 < banachSeparationDualOp.gelfandNumber 1 := by
  rw [← NNReal.coe_lt_coe, kolmogorovNumber_banachSeparationDualOp_one,
    gelfandNumber_banachSeparationDualOp_one]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

end BanachSeparation
end ContinuousLinearMap
