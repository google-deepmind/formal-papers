module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Rational Secular Equations, Rank-One Matrix Perturbations, and Monotone Riemann Bounds

Real and complex rational secular equations for rank-one perturbations of diagonal matrices,
together with uniform-grid monotone Riemann sum comparisons.

## Main declarations

- `Matrix.rationalSecular`, `Matrix.complexRationalSecular`, `Matrix.complexSecularShift`:
  real/complex secular functions, linearized shift, continuity, monotonicity, and pole limits.
- `Matrix.det_sub_smul_vecMulVec_diagonal`, `Matrix.existsUnique_rankOneSub_eig`,
  `Matrix.strictMono_of_rankOneSub_interlacing`: Bunch–Nielsen–Sorensen determinant factorization
  and strict eigenvalue interlacing for `diagonal a - c • vecMulVec v v`.
- `Matrix.rankOneSubEigenvector`, `Matrix.rankOneSub_mulVec_eigenvector`,
  `Matrix.dotProduct_rankOneSubEigenvector`, `Matrix.sq_dotProduct_rankOneSubEigenvector_eq`,
  `Matrix.rankOneSub_eig_shift_bounds`, `Matrix.sq_dotProduct_rankOneSubEigenvector_bounds`:
  normalized orthonormal eigenvectors, exact weights, and quantitative shift/projection bounds.
- `Matrix.im_complexRationalSecular`, `Matrix.im_pos_of_complexRationalSecular_eq_neg_I`,
  `Matrix.existsUnique_complexRationalSecular_ball`, `Matrix.complexRationalSecular_ball_bounds`,
  `Matrix.im_ge_min_of_complexRationalSecular_eq_neg_I`: upper half-plane confinement, Rouché disc
  localization, and elementary universal imaginary-part lower bound.
- `MonotoneOn.step_mul_sum_le_integral`, `MonotoneOn.integral_le_step_mul_sum`,
  `AntitoneOn.integral_le_step_mul_sum`, `AntitoneOn.step_mul_sum_le_integral`,
  `MonotoneOn.step_mul_sum_Icc_bounds`, `AntitoneOn.step_mul_sum_Icc_bounds`: uniform step-size
  Riemann sum comparisons.
- `Matrix.exists_rankOneSub_fin_two_witness`, `Matrix.exists_rankOneSub_degenerate_fin_two`,
  `Matrix.exists_complexRationalSecular_rouche_fin_two`,
  `Matrix.exists_complexRationalSecular_exact_fin_two`: `Fin 2` non-vacuity and sharpness witnesses.

## Source correspondence

- `Matrix.rationalSecular`, `Matrix.complexRationalSecular`,
  `Matrix.complexSecularShift`.
- `Matrix.rationalSecular_continuousOn`,
  `Matrix.rationalSecular_strictMono_of_disjoint`, `Matrix.tendsto_rationalSecular_atBot`,
  `Matrix.tendsto_rationalSecular_nhdsLT`, `Matrix.tendsto_rationalSecular_nhdsGT`.
- `Matrix.det_sub_smul_vecMulVec_diagonal`,
  `Matrix.existsUnique_rankOneSub_eig`, `Matrix.strictMono_of_rankOneSub_interlacing`.
- `Matrix.rankOneSubEigenvector`,
  `Matrix.rankOneSub_mulVec_eigenvector`, `Matrix.dotProduct_rankOneSubEigenvector`,
  `Matrix.sq_rankOneSubEigenvector_apply`, `Matrix.sq_dotProduct_rankOneSubEigenvector_eq`,
  `Matrix.rankOneSub_eig_shift_bounds`, `Matrix.sq_dotProduct_rankOneSubEigenvector_bounds`.
- `Matrix.im_complexRationalSecular`,
  `Matrix.im_pos_of_complexRationalSecular_eq_neg_I`,
  `Matrix.existsUnique_complexRationalSecular_ball`, `Matrix.complexRationalSecular_ball_bounds`.
- `Matrix.im_ge_min_of_complexRationalSecular_eq_neg_I`.
- `MonotoneOn.step_mul_sum_le_integral`,
  `MonotoneOn.integral_le_step_mul_sum`, `AntitoneOn.integral_le_step_mul_sum`,
  `AntitoneOn.step_mul_sum_le_integral`, `MonotoneOn.step_mul_sum_Icc_bounds`,
  `AntitoneOn.step_mul_sum_Icc_bounds`.
- `Matrix.exists_rankOneSub_fin_two_witness`,
  `Matrix.exists_rankOneSub_degenerate_fin_two`,
  `Matrix.exists_complexRationalSecular_rouche_fin_two`,
  `Matrix.exists_complexRationalSecular_exact_fin_two`.

## References

* Simon Becker, Angeliki Menegaki, Jiming Yu, *Spectral analysis and phase transitions for
  long-range interactions in harmonic chains of oscillators*, arXiv:2309.00945 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Matrix

/-! ### Rational Secular Functions -/

section RationalSecular

variable {n : ℕ}

/-- Real rational secular function `∑ k, w k / (a k - x)` with poles `a` and weights `w`. -/
noncomputable def rationalSecular (a w : Fin n → ℝ) (x : ℝ) : ℝ := ∑ k, w k / (a k - x)

theorem rationalSecular_def (a w : Fin n → ℝ) (x : ℝ) :
    rationalSecular a w x = ∑ k, w k / (a k - x) := rfl

@[simp, grind =] theorem rationalSecular_zero_weights (a : Fin n → ℝ) (x : ℝ) :
    rationalSecular a 0 x = 0 := by simp [rationalSecular_def]

@[simp, grind =] theorem rationalSecular_add_weights (a w₁ w₂ : Fin n → ℝ) (x : ℝ) :
    rationalSecular a (w₁ + w₂) x = rationalSecular a w₁ x + rationalSecular a w₂ x := by
  simp [rationalSecular_def, add_div, Finset.sum_add_distrib]

@[simp, grind =] theorem rationalSecular_smul_weights (a w : Fin n → ℝ) (c x : ℝ) :
    rationalSecular a (c • w) x = c * rationalSecular a w x := by
  simp [rationalSecular_def, mul_div_assoc, Finset.mul_sum]

/-- Complex rational secular function `∑ k, (w k : ℂ) / (z - a k)` with real poles `a` and
real weights `w`. -/
noncomputable def complexRationalSecular (a w : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ k, (w k : ℂ) / (z - (a k : ℂ))

theorem complexRationalSecular_def (a w : Fin n → ℝ) (z : ℂ) :
    complexRationalSecular a w z = ∑ k, (w k : ℂ) / (z - (a k : ℂ)) := rfl

@[simp, grind =] theorem complexRationalSecular_zero_weights (a : Fin n → ℝ) (z : ℂ) :
    complexRationalSecular a 0 z = 0 := by simp [complexRationalSecular_def]

@[simp, grind =] theorem complexRationalSecular_add_weights (a w₁ w₂ : Fin n → ℝ) (z : ℂ) :
    complexRationalSecular a (w₁ + w₂) z =
      complexRationalSecular a w₁ z + complexRationalSecular a w₂ z := by
  simp [complexRationalSecular_def, add_div, Finset.sum_add_distrib]

@[simp, grind =] theorem complexRationalSecular_smul_weights (a w : Fin n → ℝ) (c : ℝ) (z : ℂ) :
    complexRationalSecular a (c • w) z = (c : ℂ) * complexRationalSecular a w z := by
  simp [complexRationalSecular_def, mul_div_assoc, Finset.mul_sum]

/-- Along the real axis, `complexRationalSecular` agrees with `-rationalSecular`. -/
@[simp, grind =] theorem complexRationalSecular_ofReal (a w : Fin n → ℝ) (x : ℝ) :
    complexRationalSecular a w (x : ℂ) = (-(rationalSecular a w x) : ℝ) := by
  simp only [complexRationalSecular_def, rationalSecular_def, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← div_neg, neg_sub]

/-- `rationalSecular` is continuous on any set avoiding all poles `a k`. -/
theorem rationalSecular_continuousOn {a w : Fin n → ℝ} {s : Set ℝ}
    (hs : ∀ x ∈ s, ∀ k, a k ≠ x) : ContinuousOn (rationalSecular a w) s := by
  unfold rationalSecular
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx ↦
      sub_ne_zero.mpr (hs x hx k)

/-- With positive weights on a nonempty index set, `rationalSecular` is strictly increasing across
any interval `[x, y]` containing no pole `a k`. -/
theorem rationalSecular_strictMono_of_disjoint [Nonempty (Fin n)] {a w : Fin n → ℝ}
    (hw : ∀ k, 0 < w k) {x y : ℝ} (hxy : x < y) (hdisj : ∀ k, a k ∉ Set.Icc x y) :
    rationalSecular a w x < rationalSecular a w y := by
  simp only [rationalSecular_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hprod : 0 < (a k - y) * (a k - x) := by
    have hk := hdisj k; simp only [Set.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have hsub : w k / (a k - y) - w k / (a k - x) = w k * (y - x) / ((a k - y) * (a k - x)) := by
    have h1 := left_ne_zero_of_mul hprod.ne'; have h2 := right_ne_zero_of_mul hprod.ne'
    field_simp; ring
  linarith [div_pos (mul_pos (hw k) (sub_pos.mpr hxy)) hprod]

/-- On `(-∞, a 0)`, `rationalSecular` is strictly increasing when `StrictMono a` and `w > 0`. -/
theorem rationalSecular_strictMonoOn_Iio {a w : Fin n → ℝ} (ha : StrictMono a)
    (hw : ∀ k, 0 < w k) (hn : 0 < n) :
    StrictMonoOn (rationalSecular a w) (Set.Iio (a ⟨0, hn⟩)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact fun _ _ _ hy hxy ↦ rationalSecular_strictMono_of_disjoint hw hxy fun k hk ↦
    absurd (hk.2.trans_lt hy) (not_lt_of_ge (ha.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))))

/-- On `(a (j - 1), a j)`, `rationalSecular` is strictly increasing when `StrictMono a` and
`w > 0`. -/
theorem rationalSecular_strictMonoOn_Ioo {a w : Fin n → ℝ} (ha : StrictMono a)
    (hw : ∀ k, 0 < w k) {j : Fin n} (hj : 0 < j.val) :
    StrictMonoOn (rationalSecular a w) (Set.Ioo (a ⟨j.val - 1, by omega⟩) (a j)) := by
  have : Nonempty (Fin n) := ⟨j⟩
  refine fun _ hx _ hy hxy ↦ rationalSecular_strictMono_of_disjoint hw hxy fun k hk ↦ ?_
  by_cases hkj : k.val < j.val
  · exact absurd (hx.1.trans_le hk.1) (not_lt_of_ge (ha.monotone (Fin.mk_le_mk.mpr (by omega))))
  · exact absurd (hk.2.trans_lt hy.2) (not_lt_of_ge (ha.monotone (Fin.mk_le_mk.mpr (by omega))))

/-- `rationalSecular a w x → 0` as `x → -∞`. -/
theorem tendsto_rationalSecular_atBot (a w : Fin n → ℝ) :
    Filter.Tendsto (rationalSecular a w) Filter.atBot (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _k : Fin n, (0 : ℝ) by simp]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_const_nhds.div_atTop <|
    (Filter.tendsto_atTop_add_const_left Filter.atBot (a k)
      Filter.tendsto_neg_atBot_atTop).congr fun x ↦ (sub_eq_add_neg (a k) x).symm

private lemma tendsto_rationalSecular_offDiag {a w : Fin n → ℝ} (ha : Function.Injective a)
    (j : Fin n) (s : Set ℝ) :
    Filter.Tendsto (fun x ↦ ∑ k ∈ Finset.univ.erase j, w k / (a k - x))
      (𝓝[s] (a j)) (𝓝 (∑ k ∈ Finset.univ.erase j, w k / (a k - a j))) :=
  tendsto_finsetSum _ fun _ hk ↦
    (tendsto_const_nhds.div (tendsto_const_nhds.sub Filter.tendsto_id)
      (sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hk) (ha h))).mono_left nhdsWithin_le_nhds

/-- At a simple pole `a j` with `w j > 0`, `rationalSecular a w x → +∞` as `x → (a j)⁻`. -/
theorem tendsto_rationalSecular_nhdsLT {a w : Fin n → ℝ} (ha : Function.Injective a)
    {j : Fin n} (hwj : 0 < w j) :
    Filter.Tendsto (rationalSecular a w) (𝓝[<] (a j)) Filter.atTop := by
  rw [show rationalSecular a w = fun x ↦
      w j / (a j - x) + ∑ k ∈ Finset.univ.erase j, w k / (a k - x) from
    funext fun x ↦ by rw [rationalSecular_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]]
  have hsub : Filter.Tendsto (fun x : ℝ ↦ a j - x) (𝓝[<] (a j)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [sub_self] using ((tendsto_const_nhds (x := a j)).sub
        (Filter.tendsto_id (x := 𝓝 (a j)))).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ sub_pos.mpr hx)
  have hpole : Filter.Tendsto (fun x ↦ w j / (a j - x)) (𝓝[<] (a j)) Filter.atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hwj (tendsto_inv_nhdsGT_zero.comp hsub)
  exact hpole.atTop_add (tendsto_rationalSecular_offDiag ha j _)

/-- At a simple pole `a j` with `w j > 0`, `rationalSecular a w x → -∞` as `x → (a j)⁺`. -/
theorem tendsto_rationalSecular_nhdsGT {a w : Fin n → ℝ} (ha : Function.Injective a)
    {j : Fin n} (hwj : 0 < w j) :
    Filter.Tendsto (rationalSecular a w) (𝓝[>] (a j)) Filter.atBot := by
  rw [show rationalSecular a w = fun x ↦
      w j / (a j - x) + ∑ k ∈ Finset.univ.erase j, w k / (a k - x) from
    funext fun x ↦ by rw [rationalSecular_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]]
  have hsub : Filter.Tendsto (fun x : ℝ ↦ a j - x) (𝓝[>] (a j)) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [sub_self] using ((tendsto_const_nhds (x := a j)).sub
        (Filter.tendsto_id (x := 𝓝 (a j)))).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ sub_neg.mpr hx)
  have hpole : Filter.Tendsto (fun x ↦ w j / (a j - x)) (𝓝[>] (a j)) Filter.atBot := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atBot hwj (tendsto_inv_nhdsLT_zero.comp hsub)
  exact hpole.atBot_add (tendsto_rationalSecular_offDiag ha j _)

end RationalSecular

/-! ### Bunch–Nielsen–Sorensen Rank-One Perturbation Theory -/

section RankOneSub

variable {n : ℕ}

/-- Secular determinant factorization: away from the diagonal entries `a k`,
`det (diagonal a - c • vecMulVec v v - x • 1)` equals
`(∏ k, (a k - x)) * (1 - c * rationalSecular a (v^2) x)`. -/
theorem det_sub_smul_vecMulVec_diagonal (a v : Fin n → ℝ) (c x : ℝ) (hx : ∀ k, a k ≠ x) :
    (diagonal a - c • vecMulVec v v - x • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      (∏ k, (a k - x)) * (1 - c * rationalSecular a (fun k ↦ v k ^ 2) x) := by
  let u : Fin n → ℝ := fun k ↦ c * v k / (a k - x)
  have hfac : diagonal a - c • vecMulVec v v - x • (1 : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun k ↦ a k - x) * (1 - vecMulVec u v) := by
    ext i j
    have hne : a i - x ≠ 0 := sub_ne_zero.mpr (hx i)
    rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, u]; field_simp; ring
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub, u]; field_simp; ring
  rw [hfac, det_mul, det_diagonal, TauCeti.det_one_sub_vecMulVec]
  congr 1; simp only [dotProduct, rationalSecular_def, Finset.mul_sum, u]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Any sequence `ξ` strictly interlacing a strictly monotone sequence `a` from below is itself
strictly monotone and avoids every entry of `a`. -/
theorem strictMono_of_rankOneSub_interlacing {a ξ : Fin n → ℝ} (ha : StrictMono a)
    (hlt : ∀ j, ξ j < a j)
    (hgt : ∀ (j : Fin n) (hj : 0 < j.val), a ⟨j.val - 1, by omega⟩ < ξ j) :
    StrictMono ξ ∧ ∀ j k, a k ≠ ξ j := by
  refine ⟨fun i j hij ↦ ?_, fun j k hEq ↦ ?_⟩
  · have hj : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
    exact (hlt i).trans_le (ha.monotone (Fin.mk_le_mk.mpr (by omega))) |>.trans (hgt j hj)
  · by_cases hkj : k.val < j.val
    · have hj : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hkj
      linarith [hgt j hj, ha.monotone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨j.val - 1, by omega⟩)]
    · linarith [hlt j, ha.monotone (Fin.mk_le_mk.mpr (by omega) : j ≤ k)]

private lemma existsUnique_secular_on_set {f : ℝ → ℝ} (s : Set ℝ) {x₁ x₂ c : ℝ} (hc : 0 < c)
    (h12 : x₁ ≤ x₂) (hsub : Set.Icc x₁ x₂ ⊆ s) (hcont : ContinuousOn f (Set.Icc x₁ x₂))
    (hmono : StrictMonoOn f s) (hlo : f x₁ ≤ c⁻¹) (hhi : c⁻¹ ≤ f x₂) :
    ∃! ξ, ξ ∈ s ∧ c * f ξ = 1 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc h12 hcont ⟨hlo, hhi⟩
  exact ⟨ξ, ⟨hsub hξ_mem, by rw [hξ_eq, mul_inv_cancel₀ hc.ne']⟩, fun y ⟨hy_s, hy_eq⟩ ↦
    hmono.injOn hy_s (hsub hξ_mem) ((eq_inv_of_mul_eq_one_right hy_eq).trans hξ_eq.symm)⟩

/-- **Bunch–Nielsen–Sorensen strict interlacing**: for strictly increasing `a`, everywhere-nonzero
`v`, and `c > 0`, there is a unique sequence `ξ : Fin n → ℝ` interlacing `a` from below with
`c * rationalSecular a (fun k ↦ v k ^ 2) (ξ j) = 1` for every `j`. -/
theorem existsUnique_rankOneSub_eig {a v : Fin n → ℝ} (ha : StrictMono a)
    (hv : ∀ k, v k ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃! ξ : Fin n → ℝ,
      (∀ j, ξ j < a j) ∧
      (∀ (j : Fin n) (hj : 0 < j.val), a ⟨j.val - 1, by omega⟩ < ξ j) ∧
      (∀ j, c * rationalSecular a (fun k ↦ v k ^ 2) (ξ j) = 1) := by
  let w : Fin n → ℝ := fun k ↦ v k ^ 2
  have hw : ∀ k, 0 < w k := fun k ↦ sq_pos_of_ne_zero (hv k)
  have hpoint : ∀ j : Fin n, ∃! x : ℝ,
      x < a j ∧ (∀ hj : 0 < j.val, a ⟨j.val - 1, by omega⟩ < x) ∧
        c * rationalSecular a w x = 1 := by
    intro j
    have hhi : ∀ᶠ x in 𝓝[<] (a j), c⁻¹ < rationalSecular a w x :=
      (tendsto_rationalSecular_nhdsLT ha.injective (hw j)).eventually
        (Filter.eventually_gt_atTop c⁻¹)
    by_cases hj : j.val = 0
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp <|
        (tendsto_rationalSecular_atBot a w).eventually (Iio_mem_nhds (inv_pos.mpr hc))
      let x₁ : ℝ := min M (a j - 1)
      obtain ⟨x₂, hx₂_v, hx₂_m⟩ :=
        (hhi.and (Ioo_mem_nhdsLT (by linarith [min_le_right M (a j - 1)] : x₁ < a j))).exists
      have hcont := rationalSecular_continuousOn (a := a) (w := w) (s := Set.Icc x₁ x₂)
        fun _ hx k ↦ ne_of_gt <| by
          have := ha.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : ⟨0, hn⟩ ≤ k)
          rw [← hj0] at this; linarith [hx.2, hx₂_m.2]
      obtain ⟨ξ, ⟨hξ_s, hξ_eq⟩, hξ_u⟩ := existsUnique_secular_on_set (Set.Iio (a ⟨0, hn⟩)) hc
        hx₂_m.1.le (fun _ hx ↦ by rw [← hj0]; exact hx.2.trans_lt hx₂_m.2) hcont
        (rationalSecular_strictMonoOn_Iio ha hw hn) (hM _ (min_le_left _ _)).le hx₂_v.le
      exact ⟨ξ, ⟨by rw [hj0]; exact hξ_s, fun hp ↦ absurd hj (Nat.ne_of_gt hp), hξ_eq⟩,
        fun y ⟨hy_lt, _, hy_eq⟩ ↦ hξ_u y ⟨by rw [← hj0]; exact hy_lt, hy_eq⟩⟩
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hlo : ∀ᶠ x in 𝓝[>] (a j'), rationalSecular a w x < c⁻¹ :=
        (tendsto_rationalSecular_nhdsGT ha.injective (hw j')).eventually
          (Filter.eventually_lt_atBot c⁻¹)
      obtain ⟨x₁, hx₁_v, hx₁_m⟩ :=
        (hlo.and (Ioo_mem_nhdsGT (ha (Fin.mk_lt_mk.mpr (by omega) : j' < j)))).exists
      obtain ⟨x₂, hx₂_v, hx₂_m⟩ := (hhi.and (Ioo_mem_nhdsLT hx₁_m.2)).exists
      have hcont := rationalSecular_continuousOn (a := a) (w := w) (s := Set.Icc x₁ x₂)
        fun _ hx k ↦ by
          by_cases hkj : k.val < j.val
          · exact ne_of_lt (by
              linarith [hx.1, hx₁_m.1, ha.monotone (Fin.mk_le_mk.mpr (by omega) : k ≤ j')])
          · exact ne_of_gt (by
              linarith [hx.2, hx₂_m.2, ha.monotone (Fin.mk_le_mk.mpr (by omega) : j ≤ k)])
      obtain ⟨ξ, ⟨hξ_s, hξ_eq⟩, hξ_u⟩ := existsUnique_secular_on_set (Set.Ioo (a j') (a j)) hc
        hx₂_m.1.le (fun _ hx ↦ ⟨hx₁_m.1.trans_le hx.1, hx.2.trans_lt hx₂_m.2⟩) hcont
        (rationalSecular_strictMonoOn_Ioo ha hw hj_pos) hx₁_v.le hx₂_v.le
      exact ⟨ξ, ⟨hξ_s.2, fun _ ↦ hξ_s.1, hξ_eq⟩,
        fun y ⟨hy_lt, hy_gt, hy_eq⟩ ↦ hξ_u y ⟨⟨hy_gt hj_pos, hy_lt⟩, hy_eq⟩⟩
  choose ξ hξ_spec hξ_uniq using hpoint
  exact ⟨ξ, ⟨fun j ↦ (hξ_spec j).1, fun j hj ↦ (hξ_spec j).2.1 hj, fun j ↦ (hξ_spec j).2.2⟩,
    fun η ⟨hη₁, hη₂, hη₃⟩ ↦ funext fun j ↦ hξ_uniq j (η j) ⟨hη₁ j, hη₂ j, hη₃ j⟩⟩

/-- Normalized eigenvector formula for `diagonal a - c • vecMulVec v v` at a secular root `ξ`:
`k ↦ (v k / (a k - ξ)) / √(∑ l, (v l)^2 / (a l - ξ)^2)`. -/
noncomputable def rankOneSubEigenvector (a v : Fin n → ℝ) (ξ : ℝ) : Fin n → ℝ :=
  fun k ↦ (v k / (a k - ξ)) / Real.sqrt (∑ l, v l ^ 2 / (a l - ξ) ^ 2)

theorem rankOneSubEigenvector_def (a v : Fin n → ℝ) (ξ : ℝ) (k : Fin n) :
    rankOneSubEigenvector a v ξ k =
      (v k / (a k - ξ)) / Real.sqrt (∑ l, v l ^ 2 / (a l - ξ) ^ 2) := rfl

private lemma dotProduct_v_rankOneSubEigenvector (a v : Fin n → ℝ) (ξ : ℝ) :
    v ⬝ᵥ rankOneSubEigenvector a v ξ =
      rationalSecular a (fun l ↦ v l ^ 2) ξ / Real.sqrt (∑ l, v l ^ 2 / (a l - ξ) ^ 2) := by
  simp only [dotProduct, rankOneSubEigenvector_def, rationalSecular_def, ← mul_div_assoc,
    ← Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Every secular root `ξ` avoiding all `a k` yields an exact eigenvector
`rankOneSubEigenvector a v ξ` of `diagonal a - c • vecMulVec v v`. -/
theorem rankOneSub_mulVec_eigenvector {a v : Fin n → ℝ} {c ξ : ℝ}
    (hξ : ∀ k, a k ≠ ξ) (hsec : c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1) :
    (diagonal a - c • vecMulVec v v) *ᵥ rankOneSubEigenvector a v ξ =
      ξ • rankOneSubEigenvector a v ξ := by
  ext k; have hne : a k - ξ ≠ 0 := sub_ne_zero.mpr (hξ k)
  rw [sub_mulVec, smul_mulVec, Pi.sub_apply, mulVec_diagonal, vecMulVec_mulVec, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_v_rankOneSubEigenvector, rankOneSubEigenvector_def]
  set N : ℝ := Real.sqrt (∑ l, v l ^ 2 / (a l - ξ) ^ 2)
  have hc_mul : c * (rationalSecular a (fun l ↦ v l ^ 2) ξ / N) = 1 / N := by
    rw [← mul_div_assoc, hsec]
  rw [← mul_assoc, hc_mul]; field_simp [hne]; ring

/-- Squared coordinate weights of `rankOneSubEigenvector`. -/
theorem sq_rankOneSubEigenvector_apply (a v : Fin n → ℝ) (ξ : ℝ) (k : Fin n) :
    rankOneSubEigenvector a v ξ k ^ 2 =
      (v k ^ 2 / (a k - ξ) ^ 2) / (∑ l, v l ^ 2 / (a l - ξ) ^ 2) := by
  rw [rankOneSubEigenvector_def, div_pow, div_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- `rankOneSubEigenvector a v ξ` is a unit vector when `v ≠ 0` and `∀ k, a k ≠ ξ`. -/
theorem dotProduct_rankOneSubEigenvector_self {a v : Fin n → ℝ} {ξ : ℝ}
    (hv : ∃ k, v k ≠ 0) (hξ : ∀ k, a k ≠ ξ) :
    rankOneSubEigenvector a v ξ ⬝ᵥ rankOneSubEigenvector a v ξ = 1 := by
  obtain ⟨k₀, hk₀⟩ := hv
  have hS_pos : 0 < ∑ l, v l ^ 2 / (a l - ξ) ^ 2 :=
    Finset.sum_pos' (fun l _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨k₀, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hk₀)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (hξ k₀)))⟩
  calc _ = ∑ k, rankOneSubEigenvector a v ξ k ^ 2 := by simp only [dotProduct, sq]
    _ = ∑ k, (v k ^ 2 / (a k - ξ) ^ 2) / (∑ l, v l ^ 2 / (a l - ξ) ^ 2) := by
        simp_rw [sq_rankOneSubEigenvector_apply]
    _ = 1 := by rw [← Finset.sum_div, div_self hS_pos.ne']

/-- Orthonormality of the normalized eigenvectors associated with distinct secular roots `ξ`. -/
theorem dotProduct_rankOneSubEigenvector {a v : Fin n → ℝ} {c : ℝ} {ξ : Fin n → ℝ}
    (hv : ∃ k, v k ≠ 0) (hinj : Function.Injective ξ) (hξ : ∀ j k, a k ≠ ξ j)
    (hsec : ∀ j, c * rationalSecular a (fun k ↦ v k ^ 2) (ξ j) = 1) (i j : Fin n) :
    rankOneSubEigenvector a v (ξ i) ⬝ᵥ rankOneSubEigenvector a v (ξ j) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact dotProduct_rankOneSubEigenvector_self hv (hξ i)
  · let A : Matrix (Fin n) (Fin n) ℝ := diagonal a - c • vecMulVec v v
    have hA : Aᵀ = A := by
      simp only [A, transpose_sub, transpose_smul, diagonal_transpose, transpose_vecMulVec]
    let wi := rankOneSubEigenvector a v (ξ i); let wj := rankOneSubEigenvector a v (ξ j)
    have hbal : ξ i * (wi ⬝ᵥ wj) = ξ j * (wi ⬝ᵥ wj) := calc
      _ = (ξ i • wi) ⬝ᵥ wj := by rw [smul_dotProduct, smul_eq_mul]
      _ = (A *ᵥ wi) ⬝ᵥ wj := by rw [rankOneSub_mulVec_eigenvector (hξ i) (hsec i)]
      _ = (wi ᵥ* Aᵀ) ⬝ᵥ wj := by rw [vecMul_transpose]
      _ = wi ⬝ᵥ (Aᵀ *ᵥ wj) := by rw [dotProduct_mulVec]
      _ = wi ⬝ᵥ (ξ j • wj) := by rw [hA, rankOneSub_mulVec_eigenvector (hξ j) (hsec j)]
      _ = ξ j * (wi ⬝ᵥ wj) := by rw [dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linarith : (ξ i - ξ j) * (wi ⬝ᵥ wj) = 0)).resolve_left
      (sub_ne_zero.mpr fun h ↦ hij (hinj h))

/-- Exact squared projection `(v ⬝ᵥ w) ^ 2 = (c ^ 2 * ∑ l, (v l) ^ 2 / (a l - ξ) ^ 2)⁻¹`. -/
theorem sq_dotProduct_rankOneSubEigenvector_eq {a v : Fin n → ℝ} {c ξ : ℝ}
    (hsec : c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1) :
    (v ⬝ᵥ rankOneSubEigenvector a v ξ) ^ 2 = (c ^ 2 * ∑ l, v l ^ 2 / (a l - ξ) ^ 2)⁻¹ := by
  rw [dotProduct_v_rankOneSubEigenvector, eq_inv_of_mul_eq_one_right hsec, div_pow, inv_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
    div_eq_mul_inv, ← mul_inv]

private lemma rankOneSub_split_diag {a v : Fin n → ℝ} {c ξ : ℝ} (j : Fin n)
    (hsec : c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1) :
    c * (v j ^ 2 / (a j - ξ)) = 1 - c * ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ) := by
  have hsum := Finset.add_sum_erase Finset.univ (fun k ↦ v k ^ 2 / (a k - ξ)) (Finset.mem_univ j)
  rw [rationalSecular_def] at hsec
  linarith [show c * (v j ^ 2 / (a j - ξ) +
      ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ)) = 1 by rwa [hsum]]

/-- Quantitative two-sided eigenvalue shift bounds for a secular root `ξ < a j` when
`|c * ∑ k ≠ j, v k ^ 2 / (a k - ξ)| ≤ ε < 1`. -/
theorem rankOneSub_eig_shift_bounds {a v : Fin n → ℝ} {c ξ ε : ℝ} {j : Fin n}
    (hc : 0 < c) (hξj : ξ < a j)
    (hsec : c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1) (hε_lt : ε < 1)
    (hoff : |c * ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ)| ≤ ε) :
    c * v j ^ 2 / (1 + ε) ≤ a j - ξ ∧ a j - ξ ≤ c * v j ^ 2 / (1 - ε) := by
  set Soff : ℝ := ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ)
  have hpos_den : 0 < 1 - c * Soff := by linarith [(abs_le.mp hoff).2]
  have hEq : a j - ξ = c * v j ^ 2 / (1 - c * Soff) := by
    rw [eq_div_iff hpos_den.ne']
    have hne : a j - ξ ≠ 0 := (sub_pos.mpr hξj).ne'
    have hsimp : c * (v j ^ 2 / (a j - ξ)) * (a j - ξ) = c * v j ^ 2 := by field_simp
    linarith [congrArg (· * (a j - ξ)) (rankOneSub_split_diag j hsec)]
  rw [hEq]
  exact ⟨div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) hpos_den
      (by linarith [(abs_le.mp hoff).1]),
    div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) (by linarith)
      (by linarith [(abs_le.mp hoff).2])⟩

/-- Quantitative two-sided bounds for `(v ⬝ᵥ rankOneSubEigenvector a v ξ) ^ 2` controlled by the
first- and second-order off-diagonal secular sums. -/
theorem sq_dotProduct_rankOneSubEigenvector_bounds {a v : Fin n → ℝ} {c ξ ε M₂ : ℝ} {j : Fin n}
    (hc : 0 < c) (hvj : v j ≠ 0) (hξj : ξ < a j)
    (hsec : c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1) (hε_lt : ε < 1)
    (hoff₁ : |c * ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ)| ≤ ε)
    (hoff₂ : ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ) ^ 2 ≤ M₂) :
    v j ^ 2 / ((1 + ε) ^ 2 + c ^ 2 * v j ^ 2 * M₂) ≤ (v ⬝ᵥ rankOneSubEigenvector a v ξ) ^ 2 ∧
      (v ⬝ᵥ rankOneSubEigenvector a v ξ) ^ 2 ≤ v j ^ 2 / (1 - ε) ^ 2 := by
  set Soff : ℝ := ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ)
  set Soff₂ : ℝ := ∑ k ∈ Finset.univ.erase j, v k ^ 2 / (a k - ξ) ^ 2
  have hlo : 1 - ε ≤ 1 - c * Soff := by linarith [(abs_le.mp hoff₁).2]
  have hhi : 1 - c * Soff ≤ 1 + ε := by linarith [(abs_le.mp hoff₁).1]
  have hpos_one_sub : 0 < 1 - c * Soff := by linarith
  have hvj_sq : 0 < v j ^ 2 := sq_pos_of_ne_zero hvj
  have hSoff₂_nn : 0 ≤ Soff₂ := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiag : c ^ 2 * (v j ^ 2 / (a j - ξ) ^ 2) = (1 - c * Soff) ^ 2 / v j ^ 2 := by
    have hsq := congrArg (· ^ 2) (rankOneSub_split_diag j hsec)
    field_simp [hvj_sq.ne', (sub_pos.mpr hξj).ne'] at hsq ⊢; linarith
  have htotal : c ^ 2 * ∑ l, v l ^ 2 / (a l - ξ) ^ 2 =
      ((1 - c * Soff) ^ 2 + c ^ 2 * v j ^ 2 * Soff₂) / v j ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add, hdiag]
    field_simp [hvj_sq.ne']; rfl
  rw [sq_dotProduct_rankOneSubEigenvector_eq hsec, htotal, inv_div]
  exact ⟨div_le_div_of_nonneg_left hvj_sq.le (by positivity) <| by
      nlinarith [mul_le_mul_of_nonneg_left hoff₂ (show 0 ≤ c ^ 2 * v j ^ 2 by positivity)],
    div_le_div_of_nonneg_left hvj_sq.le (by positivity) <| by
      nlinarith [show 0 ≤ c ^ 2 * v j ^ 2 * Soff₂ by positivity]⟩

end RankOneSub

/-! ### Complex Rational Secular Equation, Rouché Localization, and Imaginary-Part Bounds -/

section ComplexSecular

variable {n : ℕ}

/-- Exact imaginary part: `(complexRationalSecular a p z).im = -z.im * ∑ k, p k / ‖z - a k‖ ^ 2`. -/
theorem im_complexRationalSecular (a p : Fin n → ℝ) (z : ℂ) :
    (complexRationalSecular a p z).im = -z.im * ∑ k, p k / ‖z - (a k : ℂ)‖ ^ 2 := by
  rw [complexRationalSecular_def, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.normSq_eq_norm_sq]; ring

/-- Every solution of `γ * complexRationalSecular a p z = -I` with `γ > 0` and `p ≥ 0` lies in the
open upper half-plane and satisfies `γ * z.im * ∑ k, p k / ‖z - a k‖ ^ 2 = 1`. -/
theorem im_pos_of_complexRationalSecular_eq_neg_I {a p : Fin n → ℝ} {γ : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hp : ∀ k, 0 ≤ p k)
    (hz : (γ : ℂ) * complexRationalSecular a p z = -Complex.I) :
    0 < z.im ∧ γ * z.im * ∑ k, p k / ‖z - (a k : ℂ)‖ ^ 2 = 1 := by
  have him := congrArg Complex.im hz
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.neg_im, Complex.I_im, im_complexRationalSecular] at him
  have hid : γ * z.im * ∑ k, p k / ‖z - (a k : ℂ)‖ ^ 2 = 1 := by linarith
  have hsum_nn : 0 ≤ ∑ k, p k / ‖z - (a k : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (hp k) (sq_nonneg _)
  refine ⟨?_, hid⟩; by_contra hle; push Not at hle
  linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ.le hle) hsum_nn]

/-- Linearized complex shift `-(γ * p₀) / (I + γ * S₁)` solving `u * (I + γ * S₁) + γ * p₀ = 0`. -/
noncomputable def complexSecularShift (γ p₀ S₁ : ℝ) : ℂ :=
  -((γ * p₀ : ℝ) : ℂ) / (Complex.I + ((γ * S₁ : ℝ) : ℂ))

theorem complexSecularShift_def (γ p₀ S₁ : ℝ) :
    complexSecularShift γ p₀ S₁ = -((γ * p₀ : ℝ) : ℂ) / (Complex.I + ((γ * S₁ : ℝ) : ℂ)) := rfl

/-- Exact imaginary part of `complexSecularShift γ p₀ S₁`, equal to
`γ * p₀ / (1 + (γ * S₁) ^ 2)` for all real `γ, p₀, S₁`. -/
@[simp, grind =] theorem im_complexSecularShift (γ p₀ S₁ : ℝ) :
    (complexSecularShift γ p₀ S₁).im = γ * p₀ / (1 + (γ * S₁) ^ 2) := by
  have hns : Complex.normSq (Complex.I + ((γ * S₁ : ℝ) : ℂ)) = 1 + (γ * S₁) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [complexSecularShift_def, div_eq_mul_inv, Complex.mul_im, Complex.inv_im, hns]
  simp [div_eq_mul_inv]

/-- Exact modulus of `complexSecularShift γ p₀ S₁`, equal to
`|γ * p₀| / √(1 + (γ * S₁) ^ 2)` for all real `γ, p₀, S₁`. -/
@[simp, grind =] theorem norm_complexSecularShift (γ p₀ S₁ : ℝ) :
    ‖complexSecularShift γ p₀ S₁‖ = |γ * p₀| / Real.sqrt (1 + (γ * S₁) ^ 2) := by
  rw [complexSecularShift_def, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_def, Complex.normSq_apply]
  congr 2; simp; ring

/-- Positivity of the imaginary part of `complexSecularShift` when `γ > 0` and `p₀ > 0`. -/
theorem im_complexSecularShift_pos {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀) (S₁ : ℝ) :
    0 < (complexSecularShift γ p₀ S₁).im := by
  rw [im_complexSecularShift]; exact div_pos (mul_pos hγ hp₀) (by positivity)

private lemma complexSecular_offDiag_decomp {a p : Fin n → ℝ} {k₀ : Fin n} {z : ℂ}
    (ha : ∀ k ≠ k₀, a k ≠ a k₀) (hz : ∀ k ∈ Finset.univ.erase k₀, z ≠ (a k : ℂ)) :
    ∑ k ∈ Finset.univ.erase k₀, (p k : ℂ) / (z - (a k : ℂ)) =
      ((∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) : ℝ) : ℂ) -
        (z - (a k₀ : ℂ)) * ∑ k ∈ Finset.univ.erase k₀,
          (p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * (z - (a k : ℂ))) := by
  rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h1 : (a k₀ : ℂ) - (a k : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ha k (Finset.ne_of_mem_erase hk)).symm)
  have h2 : z - (a k : ℂ) ≠ 0 := sub_ne_zero.mpr (hz k hk)
  simp only [Complex.ofReal_div, Complex.ofReal_sub]; field_simp [h1, h2]; ring

private lemma complexSecular_offDiag_norm_le {a p : Fin n → ℝ} {k₀ : Fin n} {z : ℂ}
    (hp : ∀ k, 0 ≤ p k) (ha : ∀ k ≠ k₀, a k ≠ a k₀)
    (hsep : ∀ k ∈ Finset.univ.erase k₀, |a k₀ - a k| / 2 ≤ ‖z - (a k : ℂ)‖) :
    ‖∑ k ∈ Finset.univ.erase k₀,
        (p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * (z - (a k : ℂ)))‖ ≤
      2 * ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) ^ 2 := by
  calc _ ≤ ∑ k ∈ Finset.univ.erase k₀,
        ‖(p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * (z - (a k : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase k₀, 2 * (p k / (a k₀ - a k) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hdk : 0 < |a k₀ - a k| :=
            abs_pos.mpr (sub_ne_zero.mpr (ha k (Finset.ne_of_mem_erase hk)).symm)
          have hnd : ‖(a k₀ : ℂ) - (a k : ℂ)‖ = |a k₀ - a k| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp k), hnd]
          calc p k / (|a k₀ - a k| * ‖z - (a k : ℂ)‖)
              ≤ p k / (|a k₀ - a k| * (|a k₀ - a k| / 2)) :=
              div_le_div_of_nonneg_left (hp k) (by positivity)
                (mul_le_mul_of_nonneg_left (hsep k hk) hdk.le)
            _ = 2 * (p k / (a k₀ - a k) ^ 2) := by rw [← sq_abs (a k₀ - a k)]; field_simp [hdk.ne']
    _ = 2 * ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) ^ 2 := by rw [← Finset.mul_sum]

private lemma finsum_analyticOrderNatAt_affine {c u₀ : ℂ} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∑ᶠ u ∈ Metric.ball u₀ R, analyticOrderNatAt (fun u ↦ c * (u - u₀)) u) = 1 := by
  classical
  have hsum := finsum_mem_eq_sum_of_subset
    (f := fun u ↦ analyticOrderNatAt (fun w ↦ c * (w - u₀)) u)
    (t := ({u₀} : Finset ℂ)) (s := Metric.ball u₀ R) (fun u ⟨_, hsupp⟩ ↦ by
      by_contra hne
      have hval : (fun w ↦ c * (w - u₀)) u ≠ 0 :=
        mul_ne_zero hc (sub_ne_zero.mpr (by simpa using hne))
      have han : AnalyticAt ℂ (fun w ↦ c * (w - u₀)) u :=
        analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
      exact Function.mem_support.mp hsupp
        (by rw [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hval]; rfl))
    (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact Metric.mem_ball_self (x := u₀) hR)
  rw [hsum, Finset.sum_singleton]
  have h1 : analyticOrderAt (fun _ : ℂ ↦ c) u₀ = 0 :=
    (analyticAt_const (𝕜 := ℂ) (v := c) (x := u₀)).analyticOrderAt_eq_zero.mpr hc
  have hlin : analyticOrderAt (fun w : ℂ ↦ c * (w - u₀)) u₀ = 1 := by
    have hmul := analyticOrderAt_mul (𝕜 := ℂ) (f := fun _ : ℂ ↦ c) (g := fun w : ℂ ↦ w - u₀)
      (z₀ := u₀) analyticAt_const (analyticAt_id.sub analyticAt_const)
    rw [h1, analyticOrderAt_id_sub_const_self, zero_add] at hmul; exact hmul
  simp [analyticOrderNatAt, hlin]

private lemma existsUnique_zero_of_finsum_eq_one {h : ℂ → ℂ} {u₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall u₀ R))
    (hsphere : ∀ u ∈ Metric.sphere u₀ R, h u ≠ 0)
    (hcount : (∑ᶠ u ∈ Metric.ball u₀ R, analyticOrderNatAt h u) = 1) :
    ∃! u : ℂ, u ∈ Metric.ball u₀ R ∧ h u = 0 := by
  obtain ⟨w_ne, hw_mem, hw_ne⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR.le hsphere
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    hh.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw_mem hw_ne
  rw [hcount] at hS_sum
  have hord_pos : ∀ u ∈ S, 1 ≤ analyticOrderNatAt h u := fun u hu ↦ by
    obtain ⟨hub, hu0⟩ := (hS_mem u).mp hu
    have htop := hh.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall u₀ R).isPreconnected
      hw_mem (Metric.ball_subset_closedBall hub)
      (by simp [(hh w_ne hw_mem).analyticOrderAt_eq_zero.mpr hw_ne])
    exact Nat.one_le_iff_ne_zero.mpr <| by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop,
        (hh u (Metric.ball_subset_closedBall hub)).analyticOrderAt_eq_zero, hu0]
  have hcard_le : S.card ≤ 1 := by
    simpa [← hS_sum] using Finset.sum_le_sum hord_pos
  have hS_ne : S.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty] at hS_sum
    exact one_ne_zero hS_sum
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le (Finset.one_le_card.mpr hS_ne))
  exact ⟨u, (hS_mem u).mp (by simp [hu_eq]), fun v hv ↦ by
    have := (hS_mem v).mpr hv; rw [hu_eq, Finset.mem_singleton] at this; exact this⟩

/-- **Rouché disc localization for the complex rational secular equation**:
near a pole `a k₀` well-separated from the other poles, `γ * complexRationalSecular a p z = -I`
has a unique solution in `Metric.ball (a k₀ + u₀) (u₀.im / 2)`, where
`u₀ = complexSecularShift γ (p k₀) S₁`. -/
theorem existsUnique_complexRationalSecular_ball {a p : Fin n → ℝ} {k₀ : Fin n}
    {γ d_min S₁ M₂ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p k₀) (hp : ∀ k, 0 ≤ p k)
    (hd_pos : 0 < d_min) (hd : ∀ k ≠ k₀, d_min ≤ |a k₀ - a k|)
    (hS₁ : S₁ = ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k))
    (hM₂ : ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) ^ 2 ≤ M₂)
    (hball : ‖complexSecularShift γ (p k₀) S₁‖ + (complexSecularShift γ (p k₀) S₁).im / 2 ≤
      d_min / 2)
    (hrouche : 2 * γ * M₂ * (‖complexSecularShift γ (p k₀) S₁‖ +
        (complexSecularShift γ (p k₀) S₁).im / 2) ^ 2 <
      ((complexSecularShift γ (p k₀) S₁).im / 2) * Real.sqrt (1 + (γ * S₁) ^ 2)) :
    ∃! z : ℂ,
      z ∈ Metric.ball ((a k₀ : ℂ) + complexSecularShift γ (p k₀) S₁)
        ((complexSecularShift γ (p k₀) S₁).im / 2) ∧
      (γ : ℂ) * complexRationalSecular a p z = -Complex.I := by
  set u₀ : ℂ := complexSecularShift γ (p k₀) S₁; set R : ℝ := u₀.im / 2
  set D : ℂ := Complex.I + ((γ * S₁ : ℝ) : ℂ)
  have hR : 0 < R := half_pos (im_complexSecularShift_pos hγ hp₀ S₁)
  have ha : ∀ k ≠ k₀, a k ≠ a k₀ := fun k hk hEq ↦ by
    have := hd k hk; rw [hEq, sub_self, abs_zero] at this; linarith
  have hD_norm : ‖D‖ = Real.sqrt (1 + (γ * S₁) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [D]; ring
  have hD_ne : D ≠ 0 := by rw [← norm_ne_zero_iff, hD_norm]; positivity
  let f : ℂ → ℂ := fun u ↦ D * (u - u₀)
  let g : ℂ → ℂ := fun u ↦ -((γ : ℂ) * u ^ 2 * ∑ k ∈ Finset.univ.erase k₀,
    (p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * ((a k₀ : ℂ) + u - (a k : ℂ))))
  have hu_norm_le : ∀ u ∈ Metric.closedBall u₀ R, ‖u‖ ≤ ‖u₀‖ + R := fun u hu ↦ by
    have hdist : ‖u - u₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    linarith [show ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ by simpa [add_sub_cancel] using norm_add_le u₀ (u - u₀)]
  have hu_im_pos : ∀ u ∈ Metric.closedBall u₀ R, 0 < u.im := fun u hu ↦ by
    have hdist : ‖u - u₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have him : |u.im - u₀.im| ≤ R := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (u - u₀)).trans hdist
    linarith [(abs_le.mp him).1, show R = u₀.im / 2 from rfl]
  have hdenom_lb : ∀ u ∈ Metric.closedBall u₀ R, ∀ k ∈ Finset.univ.erase k₀,
      |a k₀ - a k| / 2 ≤ ‖(a k₀ : ℂ) + u - (a k : ℂ)‖ := fun u hu k hk ↦ by
    have hu_le : ‖u‖ ≤ |a k₀ - a k| / 2 :=
      (hu_norm_le u hu).trans (hball.trans (by linarith [hd k (Finset.ne_of_mem_erase hk)]))
    rw [show (a k₀ : ℂ) + u - (a k : ℂ) = (((a k₀ - a k : ℝ) : ℂ) + u) by push_cast; ring]
    have htri := norm_sub_norm_le ((a k₀ - a k : ℝ) : ℂ) (-u)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
  have hdenom_ne : ∀ u ∈ Metric.closedBall u₀ R, ∀ k ∈ Finset.univ.erase k₀,
      (a k₀ : ℂ) + u - (a k : ℂ) ≠ 0 := fun u hu k hk ↦ by
    rw [← norm_pos_iff]
    linarith [lt_of_lt_of_le hd_pos (hd k (Finset.ne_of_mem_erase hk)), hdenom_lb u hu k hk]
  have hfg_eq : ∀ u ∈ Metric.closedBall u₀ R,
      f u + g u = u * ((γ : ℂ) * complexRationalSecular a p ((a k₀ : ℂ) + u) + Complex.I) := by
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by linarith [hu_im_pos u hu, show u.im = 0 by simp [h0]]
    have hcomb := complexSecular_offDiag_decomp (a := a) (p := p) (z := (a k₀ : ℂ) + u) ha
      fun k hk hEq ↦ hdenom_ne u hu k hk (sub_eq_zero.mpr hEq)
    rw [add_sub_cancel_left] at hcomb
    rw [complexRationalSecular_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      add_sub_cancel_left, hcomb, ← hS₁]
    have hD_ne' : Complex.I + (γ : ℂ) * (S₁ : ℂ) ≠ 0 := by simpa [D] using hD_ne
    simp only [f, g, u₀, complexSecularShift_def, D]; push_cast; field_simp [hD_ne', hu_ne]; ring
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall u₀ R) := fun _ _ ↦
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall u₀ R) := fun u hu ↦
    (analyticAt_const.mul (analyticAt_id.pow 2) |>.mul <|
      Finset.analyticAt_fun_sum _ fun k hk ↦ analyticAt_const.div
        (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).sub analyticAt_const))
        (mul_ne_zero (sub_ne_zero.mpr <| by exact_mod_cast (ha k (Finset.ne_of_mem_erase hk)).symm)
          (hdenom_ne u hu k hk))).neg
  have hdom : ∀ u ∈ Metric.sphere u₀ R, ‖g u‖ < ‖f u‖ := fun u hu ↦ by
    have huc := Metric.sphere_subset_closedBall hu
    have hdist : ‖u - u₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
    have hf_norm : ‖f u‖ = R * Real.sqrt (1 + (γ * S₁) ^ 2) := by
      rw [show ‖f u‖ = ‖D‖ * ‖u - u₀‖ from norm_mul _ _, hD_norm, hdist]; ring
    have hsum_le := (complexSecular_offDiag_norm_le hp ha (hdenom_lb u huc)).trans
      (by linarith : _ ≤ 2 * M₂)
    have hu_le := hu_norm_le u huc
    have hg_bound : ‖g u‖ ≤ 2 * γ * M₂ * (‖u₀‖ + R) ^ 2 := by
      rw [show ‖g u‖ = γ * ‖u‖ ^ 2 * ‖∑ k ∈ Finset.univ.erase k₀,
          (p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * ((a k₀ : ℂ) + u - (a k : ℂ)))‖ by
        simp only [g, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hγ]]
      calc _ ≤ γ * (‖u₀‖ + R) ^ 2 * (2 * M₂) := by gcongr
        _ = 2 * γ * M₂ * (‖u₀‖ + R) ^ 2 := by ring
    rw [hf_norm]; exact lt_of_le_of_lt hg_bound hrouche
  have hcount : (∑ᶠ u ∈ Metric.ball u₀ R, analyticOrderNatAt (fun w ↦ f w + g w) u) = 1 := by
    rw [← TauCeti.rouche_add hf_an hg_an hdom]; exact finsum_analyticOrderNatAt_affine hD_ne hR
  obtain ⟨u, hu_spec, hu_uniq⟩ := existsUnique_zero_of_finsum_eq_one hR (hf_an.add hg_an)
    (fun u hu h0 ↦ by have hlt := hdom u hu; rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hlt
                      exact lt_irrefl _ hlt) hcount
  have hiff : ∀ z ∈ Metric.ball ((a k₀ : ℂ) + u₀) R,
      ((γ : ℂ) * complexRationalSecular a p z = -Complex.I ↔
        f (z - (a k₀ : ℂ)) + g (z - (a k₀ : ℂ)) = 0) := fun z hz ↦ by
    have hmem : z - (a k₀ : ℂ) ∈ Metric.ball u₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_sub, add_comm] using hz
    have hne : z - (a k₀ : ℂ) ≠ 0 := fun h0 ↦ by
      linarith [hu_im_pos _ (Metric.ball_subset_closedBall hmem),
        show (z - (a k₀ : ℂ)).im = 0 by simp [h0]]
    have heq := hfg_eq (z - (a k₀ : ℂ)) (Metric.ball_subset_closedBall hmem)
    rw [add_sub_cancel] at heq; rw [heq, mul_eq_zero]
    simp only [hne, false_or, add_eq_zero_iff_eq_neg]
  refine ⟨(a k₀ : ℂ) + u, ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hu_spec.1,
    (hiff _ (by simpa [Metric.mem_ball, dist_eq_norm] using hu_spec.1)).mpr
      (by simpa using hu_spec.2)⟩, fun z ⟨hz_b, hz_e⟩ ↦ ?_⟩
  linear_combination hu_uniq (z - (a k₀ : ℂ))
    ⟨by simpa [Metric.mem_ball, dist_eq_norm, sub_sub, add_comm] using hz_b, (hiff z hz_b).mp hz_e⟩

/-- Any point `z ∈ Metric.ball ((a₀ : ℂ) + u₀) (u₀.im / 2)` satisfies two-sided imaginary-part and
radial annulus bounds around `a₀`. -/
theorem complexRationalSecular_ball_bounds {a₀ : ℝ} {u₀ z : ℂ}
    (hz : z ∈ Metric.ball ((a₀ : ℂ) + u₀) (u₀.im / 2)) :
    (u₀.im / 2 < z.im ∧ z.im < 3 / 2 * u₀.im) ∧
      (‖u₀‖ - u₀.im / 2 < ‖z - (a₀ : ℂ)‖ ∧ ‖z - (a₀ : ℂ)‖ < ‖u₀‖ + u₀.im / 2) := by
  have hdist : ‖(z - (a₀ : ℂ)) - u₀‖ < u₀.im / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_sub, add_comm] using hz
  have him : |z.im - u₀.im| < u₀.im / 2 := lt_of_le_of_lt
    (by simpa [Complex.sub_im] using Complex.abs_im_le_norm ((z - (a₀ : ℂ)) - u₀)) hdist
  have hnorm : |‖z - (a₀ : ℂ)‖ - ‖u₀‖| < u₀.im / 2 :=
    lt_of_le_of_lt (abs_norm_sub_norm_le _ _) hdist
  exact ⟨⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩,
    ⟨by linarith [(abs_lt.mp hnorm).1], by linarith [(abs_lt.mp hnorm).2]⟩⟩

/-- **Elementary universal imaginary-part lower bound** for any solution `z` of
`γ * complexRationalSecular a p z = -I`. Let `k₀` minimize `|z.re - a k|`, and let `M₁, M₂`
bound the first- and second-order off-diagonal secular sums at `a k₀`. For any `r > 0` with
`√2 * r * (1 + γ * M₁ + 2 * √2 * γ * r * M₂) < γ * p k₀`, we have
`min r (1 / (γ * (p k₀ / r ^ 2 + 4 * M₂))) ≤ z.im`. -/
theorem im_ge_min_of_complexRationalSecular_eq_neg_I {a p : Fin n → ℝ} {k₀ : Fin n}
    {γ M₁ M₂ r : ℝ} {z : ℂ} (hγ : 0 < γ) (hp : ∀ k, 0 ≤ p k) (ha : ∀ k ≠ k₀, a k ≠ a k₀)
    (hz : (γ : ℂ) * complexRationalSecular a p z = -Complex.I)
    (hk₀ : ∀ k, |z.re - a k₀| ≤ |z.re - a k|)
    (hM₁ : |∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k)| ≤ M₁)
    (hM₂ : ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) ^ 2 ≤ M₂)
    (hr : 0 < r)
    (hr_small : Real.sqrt 2 * r * (1 + γ * M₁ + 2 * Real.sqrt 2 * γ * r * M₂) < γ * p k₀) :
    min r (1 / (γ * (p k₀ / r ^ 2 + 4 * M₂))) ≤ z.im := by
  obtain ⟨hz_im_pos, hid⟩ := im_pos_of_complexRationalSecular_eq_neg_I hγ hp hz
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) hM₁
  have hM₂_nn : 0 ≤ M₂ :=
    le_trans (Finset.sum_nonneg fun k _ ↦ div_nonneg (hp k) (sq_nonneg _)) hM₂
  have hp₀_pos : 0 < p k₀ := by
    have : 0 < Real.sqrt 2 * r * (1 + γ * M₁ + 2 * Real.sqrt 2 * γ * r * M₂) := by positivity
    nlinarith
  have hsep : ∀ k ∈ Finset.univ.erase k₀, |a k₀ - a k| / 2 ≤ ‖z - (a k : ℂ)‖ := fun k _ ↦ by
    have htri : |a k₀ - a k| ≤ |z.re - a k| + |z.re - a k₀| := by
      simpa [sub_sub_sub_cancel_left] using abs_sub (z.re - a k) (z.re - a k₀)
    exact (show |a k₀ - a k| / 2 ≤ |z.re - a k| by linarith [hk₀ k]).trans
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (a k : ℂ)))
  by_cases hfar : r ≤ |z.re - a k₀|
  · refine le_trans (min_le_right _ _) ?_
    have hsum_le : ∑ k, p k / ‖z - (a k : ℂ)‖ ^ 2 ≤ p k₀ / r ^ 2 + 4 * M₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      refine add_le_add (div_le_div_of_nonneg_left (hp k₀) (sq_pos_of_pos hr) (by
        have := hfar.trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (a k₀ : ℂ)))
        nlinarith)) ?_
      calc ∑ k ∈ Finset.univ.erase k₀, p k / ‖z - (a k : ℂ)‖ ^ 2
          ≤ ∑ k ∈ Finset.univ.erase k₀, 4 * (p k / (a k₀ - a k) ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hdk : 0 < |a k₀ - a k| :=
                abs_pos.mpr (sub_ne_zero.mpr (ha k (Finset.ne_of_mem_erase hk)).symm)
              calc p k / ‖z - (a k : ℂ)‖ ^ 2 ≤ p k / (|a k₀ - a k| / 2) ^ 2 :=
                  div_le_div_of_nonneg_left (hp k) (by positivity) (by nlinarith [hsep k hk])
                _ = 4 * (p k / (a k₀ - a k) ^ 2) := by rw [div_pow, sq_abs]; field_simp; ring
        _ = 4 * ∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 4 * M₂ := by linarith
    rw [div_le_iff₀ (show 0 < γ * (p k₀ / r ^ 2 + 4 * M₂) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hγ.le hz_im_pos.le)]
  · push Not at hfar; refine le_trans (min_le_left _ _) ?_; by_contra him_lt; push Not at him_lt
    have hnorm₀_lt : ‖z - (a k₀ : ℂ)‖ < Real.sqrt 2 * r := by
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      have h1 : (z.re - a k₀) ^ 2 < r ^ 2 := by
        rw [← sq_abs (z.re - a k₀)]; nlinarith [abs_nonneg (z.re - a k₀)]
      nlinarith
    have hne_pole : ∀ k : Fin n, z ≠ (a k : ℂ) := fun k h0 ↦ by
      linarith [show z.im = 0 by simp [h0]]
    have hnorm₀_pos : 0 < ‖z - (a k₀ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_pole k₀))
    have hiso : (γ : ℂ) * ((p k₀ : ℂ) / (z - (a k₀ : ℂ))) =
        -Complex.I - (γ : ℂ) * ∑ k ∈ Finset.univ.erase k₀, (p k : ℂ) / (z - (a k : ℂ)) := by
      rw [complexRationalSecular_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add]
        at hz
      linear_combination hz
    have hoff_bound : ‖∑ k ∈ Finset.univ.erase k₀, (p k : ℂ) / (z - (a k : ℂ))‖ ≤
        M₁ + 2 * Real.sqrt 2 * r * M₂ := by
      rw [complexSecular_offDiag_decomp ha (fun k _ ↦ hne_pole k)]
      have hterm_le := (complexSecular_offDiag_norm_le hp ha hsep).trans (by linarith : _ ≤ 2 * M₂)
      have hsub_le := norm_sub_le ((∑ k ∈ Finset.univ.erase k₀, p k / (a k₀ - a k) : ℝ) : ℂ)
        ((z - (a k₀ : ℂ)) * ∑ k ∈ Finset.univ.erase k₀,
          (p k : ℂ) / (((a k₀ : ℂ) - (a k : ℂ)) * (z - (a k : ℂ))))
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hsub_le
      nlinarith [mul_le_mul hnorm₀_lt.le hterm_le (norm_nonneg _) (by positivity)]
    have hdiv : γ * p k₀ / ‖z - (a k₀ : ℂ)‖ ≤ 1 + γ * (M₁ + 2 * Real.sqrt 2 * r * M₂) := by
      have hnorm_lhs : ‖(γ : ℂ) * ((p k₀ : ℂ) / (z - (a k₀ : ℂ)))‖ =
          γ * p k₀ / ‖z - (a k₀ : ℂ)‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hγ, abs_of_pos hp₀_pos, mul_div_assoc]
      have htri := norm_sub_le (-Complex.I)
        ((γ : ℂ) * ∑ k ∈ Finset.univ.erase k₀, (p k : ℂ) / (z - (a k : ℂ)))
      rw [norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hγ] at htri
      rw [← hnorm_lhs, hiso]; nlinarith
    have hpos_fac : 0 < 1 + γ * (M₁ + 2 * Real.sqrt 2 * r * M₂) := by positivity
    nlinarith [(div_le_iff₀ hnorm₀_pos).mp hdiv, mul_lt_mul_of_pos_left hnorm₀_lt hpos_fac]

end ComplexSecular

/-! ### Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness: `a = ![0, 2]`, `v = ![1, 1]`, `c = 1` has unique interlacing
secular roots `ξ = ![-√2, √2]` and an orthonormal eigenbasis. -/
theorem exists_rankOneSub_fin_two_witness :
    ∃ (a v ξ : Fin 2 → ℝ) (c : ℝ),
      StrictMono a ∧ (∀ k, v k ≠ 0) ∧ 0 < c ∧ (∀ j, ξ j < a j) ∧
      (∀ (j : Fin 2) (hj : 0 < j.val), a ⟨j.val - 1, by omega⟩ < ξ j) ∧
      (∀ j, c * rationalSecular a (fun k ↦ v k ^ 2) (ξ j) = 1) ∧
      (∀ i j, rankOneSubEigenvector a v (ξ i) ⬝ᵥ rankOneSubEigenvector a v (ξ j) =
        if i = j then 1 else 0) := by
  let a : Fin 2 → ℝ := ![0, 2]; let v : Fin 2 → ℝ := ![1, 1]
  let ξ : Fin 2 → ℝ := ![-Real.sqrt 2, Real.sqrt 2]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hv : ∀ k, v k ≠ 0 := fun k ↦ by fin_cases k <;> simp [v]
  have hlt : ∀ j, ξ j < a j := fun j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, ξ, a, Matrix.cons_val_zero]; linarith
    · simp only [Fin.mk_one, ξ, a, Matrix.cons_val_one]; exact hs2_lt
  have hgt : ∀ (j : Fin 2) (hj : 0 < j.val), a ⟨j.val - 1, by omega⟩ < ξ j := fun j hj ↦ by
    fin_cases j <;> simp [ξ, a] at hj ⊢
  have hsec : ∀ j, (1 : ℝ) * rationalSecular a (fun k ↦ v k ^ 2) (ξ j) = 1 := fun j ↦ by
    fin_cases j
    · simp only [one_mul, rationalSecular_def, Fin.sum_univ_two, Fin.zero_eta, a, v, ξ,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, sub_neg_eq_add]
      have h1 : Real.sqrt 2 ≠ 0 := hs2_pos.ne'; have h2 : 2 + Real.sqrt 2 ≠ 0 := by linarith
      field_simp [h1, h2]; nlinarith
    · simp only [one_mul, rationalSecular_def, Fin.sum_univ_two, Fin.mk_one, a, v, ξ,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_sub]
      have h1 : Real.sqrt 2 ≠ 0 := hs2_pos.ne'; have h2 : 2 - Real.sqrt 2 ≠ 0 := by linarith
      field_simp [h1, h2]; nlinarith
  have ⟨hstrict, hne⟩ := strictMono_of_rankOneSub_interlacing ha hlt hgt
  exact ⟨a, v, ξ, 1, ha, hv, one_pos, hlt, hgt, hsec,
    dotProduct_rankOneSubEigenvector ⟨0, hv 0⟩ hstrict.injective hne hsec⟩

/-- Sharpness witness for strict interlacing: when `v 1 = 0`, no secular root lies in `(0, 2)`. -/
theorem exists_rankOneSub_degenerate_fin_two :
    ∃ (a v : Fin 2 → ℝ) (c : ℝ),
      StrictMono a ∧ 0 < c ∧
      ¬ ∃ ξ : ℝ, a 0 < ξ ∧ ξ < a 1 ∧ c * rationalSecular a (fun k ↦ v k ^ 2) ξ = 1 := by
  let a : Fin 2 → ℝ := ![0, 2]; let v : Fin 2 → ℝ := ![1, 0]
  refine ⟨a, v, 1, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a], one_pos, ?_⟩
  rintro ⟨ξ, h0, _, hsec⟩
  simp only [one_mul, rationalSecular_def, Fin.sum_univ_two, a, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, zero_pow two_ne_zero, zero_div, add_zero, zero_sub] at hsec
  simp only [a, Matrix.cons_val_zero] at h0
  linarith [div_neg_of_pos_of_neg one_pos (by linarith : -ξ < 0)]

/-- Concrete `Fin 2` non-vacuity witness for `existsUnique_complexRationalSecular_ball`. -/
theorem exists_complexRationalSecular_rouche_fin_two :
    ∃ (a p : Fin 2 → ℝ) (γ S₁ : ℝ) (z : ℂ),
      0 < γ ∧ (∀ k, 0 < p k) ∧ S₁ = ∑ k ∈ Finset.univ.erase 0, p k / (a 0 - a k) ∧
      z ∈ Metric.ball ((a 0 : ℂ) + complexSecularShift γ (p 0) S₁)
        ((complexSecularShift γ (p 0) S₁).im / 2) ∧
      (γ : ℂ) * complexRationalSecular a p z = -Complex.I := by
  let a : Fin 2 → ℝ := ![0, 10]; let p : Fin 2 → ℝ := ![1, 1]
  let γ : ℝ := 1 / 10; let S₁ : ℝ := -(1 / 10); let u₀ : ℂ := complexSecularShift γ (p 0) S₁
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hS₁ : S₁ = ∑ k ∈ Finset.univ.erase (0 : Fin 2), p k / (a 0 - a k) := by
    rw [her, Finset.sum_singleton]; norm_num [a, p, S₁]
  have hM₂ : ∑ k ∈ Finset.univ.erase (0 : Fin 2), p k / (a 0 - a k) ^ 2 ≤ 1 / 100 := by
    rw [her, Finset.sum_singleton]; norm_num [a, p]
  have hsq_ge : (1 : ℝ) ≤ Real.sqrt (1 + (γ * S₁) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num [γ, S₁]
  have hnorm_le : ‖u₀‖ ≤ 1 / 10 := by
    rw [show u₀ = complexSecularShift γ (p 0) S₁ from rfl, norm_complexSecularShift,
      show |γ * p 0| = 1 / 10 by norm_num [γ, p]]
    exact div_le_self (by norm_num) hsq_ge
  have him_le : u₀.im ≤ 1 / 10 := by
    rw [show u₀ = complexSecularShift γ (p 0) S₁ from rfl, im_complexSecularShift]
    norm_num [γ, p, S₁]
  have him_ge : (1 / 20 : ℝ) ≤ u₀.im := by
    rw [show u₀ = complexSecularShift γ (p 0) S₁ from rfl, im_complexSecularShift]
    norm_num [γ, p, S₁]
  obtain ⟨z, ⟨hz_ball, hz_eq⟩, _⟩ := existsUnique_complexRationalSecular_ball
    (by norm_num : (0 : ℝ) < γ) (by norm_num [p] : (0 : ℝ) < p 0)
    (fun k ↦ by fin_cases k <;> norm_num [p]) (by norm_num : (0 : ℝ) < 10)
    (fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · norm_num [a]) hS₁ hM₂
    (by change ‖u₀‖ + u₀.im / 2 ≤ 10 / 2; linarith)
    (by
      change 2 * γ * (1 / 100 : ℝ) * (‖u₀‖ + u₀.im / 2) ^ 2 <
        u₀.im / 2 * Real.sqrt (1 + (γ * S₁) ^ 2)
      have hnn : 0 ≤ ‖u₀‖ + u₀.im / 2 := by linarith [norm_nonneg u₀]
      have hsq1 : (‖u₀‖ + u₀.im / 2) ^ 2 ≤ 1 := by nlinarith
      have hprod : (1 / 40 : ℝ) ≤ u₀.im / 2 * Real.sqrt (1 + (γ * S₁) ^ 2) := by
        simpa using mul_le_mul (by linarith : (1 / 40 : ℝ) ≤ u₀.im / 2) hsq_ge
          (by norm_num) (by linarith)
      rw [show 2 * γ * (1 / 100 : ℝ) = 1 / 500 by norm_num [γ]]; linarith)
  exact ⟨a, p, γ, S₁, z, by norm_num, fun k ↦ by fin_cases k <;> norm_num [p], hS₁, hz_ball, hz_eq⟩

/-- Exact closed-form `Fin 2` witness: for `a = ![-1, 1]`, `p = ![1, 1]`, `γ = 1`,
`z = I` solves `γ * complexRationalSecular a p z = -I`. -/
theorem exists_complexRationalSecular_exact_fin_two :
    ∃ (a p : Fin 2 → ℝ) (γ : ℝ) (z : ℂ),
      0 < γ ∧ (∀ k, 0 < p k) ∧
      (γ : ℂ) * complexRationalSecular a p z = -Complex.I ∧ z.im = 1 := by
  let a : Fin 2 → ℝ := ![-1, 1]; let p : Fin 2 → ℝ := ![1, 1]
  refine ⟨a, p, 1, Complex.I, one_pos, fun k ↦ by fin_cases k <;> norm_num [p], ?_, by simp⟩
  simp only [Complex.ofReal_one, one_mul, complexRationalSecular_def, Fin.sum_univ_two,
    a, p, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, Complex.ofReal_one,
    sub_neg_eq_add]
  have h1 : Complex.I + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have h2 : Complex.I - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  field_simp [h1, h2]
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf; rw [hi3]; ring

end Witnesses

end Matrix

/-! ### Uniform-Grid Monotone Riemann Sum Comparisons -/

section MonotoneRiemann

private lemma intervalIntegral_comp_step {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ} (hh : 0 < h) :
    ∫ t in (0 : ℝ)..(0 + (m : ℝ)), f (x₀ + t * h) = h⁻¹ * ∫ x in x₀..(x₀ + m * h), f x := by
  have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (m : ℝ))
    (f := fun u ↦ f (x₀ + u)) hh.ne'
  have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (m : ℝ) * h)
    (f := f) x₀
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]

private lemma monotoneOn_comp_step {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ} (hh : 0 < h)
    (hf : MonotoneOn f (Set.Icc x₀ (x₀ + m * h))) :
    MonotoneOn (fun t ↦ f (x₀ + t * h)) (Set.Icc (0 : ℝ) (0 + (m : ℝ))) :=
  fun _ hs _ ht hst ↦ hf ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ (by nlinarith)

/-- Left-endpoint Riemann sum lower bound for a monotone function on a uniform step-`h` grid. -/
theorem MonotoneOn.step_mul_sum_le_integral {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ}
    (hh : 0 < h) (hf : MonotoneOn f (Set.Icc x₀ (x₀ + m * h))) :
    h * ∑ i ∈ Finset.range m, f (x₀ + i * h) ≤ ∫ x in x₀..(x₀ + m * h), f x := by
  have hsum := (monotoneOn_comp_step hh hf).sum_le_integral
  rw [intervalIntegral_comp_step hh] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hh.le
  simp only [zero_add] at hmul; rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul

/-- Right-endpoint Riemann sum upper bound for a monotone function on a uniform step-`h` grid. -/
theorem MonotoneOn.integral_le_step_mul_sum {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ}
    (hh : 0 < h) (hf : MonotoneOn f (Set.Icc x₀ (x₀ + m * h))) :
    ∫ x in x₀..(x₀ + m * h), f x ≤ h * ∑ i ∈ Finset.range m, f (x₀ + (i + 1 : ℕ) * h) := by
  have hsum := (monotoneOn_comp_step hh hf).integral_le_sum
  rw [intervalIntegral_comp_step hh] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hh.le
  simp only [zero_add] at hmul; rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul

/-- Left-endpoint Riemann sum upper bound for an antitone function on a uniform step-`h` grid. -/
theorem AntitoneOn.integral_le_step_mul_sum {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ}
    (hh : 0 < h) (hf : AntitoneOn f (Set.Icc x₀ (x₀ + m * h))) :
    ∫ x in x₀..(x₀ + m * h), f x ≤ h * ∑ i ∈ Finset.range m, f (x₀ + i * h) := by
  simpa [Finset.sum_neg_distrib, mul_neg, intervalIntegral.integral_neg] using
    hf.neg.step_mul_sum_le_integral hh

/-- Right-endpoint Riemann sum lower bound for an antitone function on a uniform step-`h` grid. -/
theorem AntitoneOn.step_mul_sum_le_integral {f : ℝ → ℝ} {x₀ h : ℝ} {m : ℕ}
    (hh : 0 < h) (hf : AntitoneOn f (Set.Icc x₀ (x₀ + m * h))) :
    h * ∑ i ∈ Finset.range m, f (x₀ + (i + 1 : ℕ) * h) ≤ ∫ x in x₀..(x₀ + m * h), f x := by
  simpa [Finset.sum_neg_distrib, mul_neg, intervalIntegral.integral_neg] using
    hf.neg.integral_le_step_mul_sum hh

/-- Two-sided integral sandwich for a monotone sum over `Finset.Icc k₁ k₂` on a step-`h` grid. -/
theorem MonotoneOn.step_mul_sum_Icc_bounds {f : ℝ → ℝ} {h : ℝ} {k₁ k₂ : ℕ}
    (hh : 0 < h) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hf : MonotoneOn f (Set.Icc ((k₁ - 1 : ℕ) * h) ((k₂ + 1 : ℕ) * h))) :
    ∫ x in ((k₁ - 1 : ℕ) * h)..(k₂ * h), f x ≤ h * ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) ∧
      h * ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) ≤ ∫ x in (k₁ * h)..((k₂ + 1 : ℕ) * h), f x := by
  let m : ℕ := k₂ - k₁ + 1
  have hm_c : (m : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) + 1 := by simp [m, Nat.cast_sub hk]
  have hk₁_c : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by rw [Nat.cast_sub hk₁, Nat.cast_one]
  have hIcc : Finset.Icc k₁ k₂ = Finset.Ico k₁ (k₂ + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum₁ : ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) =
      ∑ j ∈ Finset.range m, f (((k₁ - 1 : ℕ) : ℝ) * h + ((j + 1 : ℕ) : ℝ) * h) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (congrArg Finset.range (by dsimp [m]; omega)) fun j _ ↦ by
      congr 1; rw [hk₁_c]; push_cast; ring
  have hsum₂ : ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) =
      ∑ j ∈ Finset.range m, f ((k₁ : ℝ) * h + (j : ℝ) * h) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (congrArg Finset.range (by dsimp [m]; omega)) fun j _ ↦ by
      congr 1; push_cast; ring
  have hend₁ : ((k₁ - 1 : ℕ) : ℝ) * h + (m : ℝ) * h = (k₂ : ℝ) * h := by rw [hk₁_c, hm_c]; ring
  have hend₂ : (k₁ : ℝ) * h + (m : ℝ) * h = ((k₂ + 1 : ℕ) : ℝ) * h := by rw [hm_c]; push_cast; ring
  exact ⟨by
      have hle := (hf.mono (by rw [hend₁]; exact Set.Icc_subset_Icc_right (by push_cast; nlinarith))
        : MonotoneOn f (Set.Icc (((k₁ - 1 : ℕ) : ℝ) * h)
          (((k₁ - 1 : ℕ) : ℝ) * h + (m : ℝ) * h))).integral_le_step_mul_sum hh
      rwa [hend₁, ← hsum₁] at hle,
    by
      have hle := (hf.mono (by rw [hend₂]; exact Set.Icc_subset_Icc_left (by rw [hk₁_c]; nlinarith))
        : MonotoneOn f (Set.Icc ((k₁ : ℝ) * h)
          ((k₁ : ℝ) * h + (m : ℝ) * h))).step_mul_sum_le_integral hh
      rwa [hend₂, ← hsum₂] at hle⟩

/-- Two-sided integral sandwich for an antitone sum over `Finset.Icc k₁ k₂` on a step-`h` grid. -/
theorem AntitoneOn.step_mul_sum_Icc_bounds {f : ℝ → ℝ} {h : ℝ} {k₁ k₂ : ℕ}
    (hh : 0 < h) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hf : AntitoneOn f (Set.Icc ((k₁ - 1 : ℕ) * h) ((k₂ + 1 : ℕ) * h))) :
    ∫ x in (k₁ * h)..((k₂ + 1 : ℕ) * h), f x ≤ h * ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) ∧
      h * ∑ i ∈ Finset.Icc k₁ k₂, f (i * h) ≤ ∫ x in ((k₁ - 1 : ℕ) * h)..(k₂ * h), f x := by
  have hneg := hf.neg.step_mul_sum_Icc_bounds hh hk₁ hk
  simp only [Finset.sum_neg_distrib, mul_neg, intervalIntegral.integral_neg, neg_le_neg_iff] at hneg
  exact ⟨hneg.2, hneg.1⟩

end MonotoneRiemann
