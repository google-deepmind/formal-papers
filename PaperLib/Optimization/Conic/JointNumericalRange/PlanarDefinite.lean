module

public import PaperLib.Optimization.Conic.JointNumericalRange.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Function

/-!
# Planar Quadratic Congruence and Definite-Pencil Joint-Range Convexity

For real symmetric `2 × 2` matrices, this module develops elementary planar congruence and
orthogonal diagonalization lemmas and establishes convexity of the joint numerical range
`Matrix.jointQuadRange P p p₀ Q q q₀` in the definite-pencil case (when some linear combination
`s₁ • P + s₂ • Q` has strictly positive determinant):

1. **Planar congruence and orthogonal diagonalization**: `Matrix.matrix_fin_two_ext`,
   `Matrix.congr_fin_two_eq`, `Matrix.upperTri_congr_fin_two`, and
   `Matrix.exists_orthog_diag_fin_two`.
2. **Definite-pencil joint-range convexity**: `Matrix.convex_jointQuadRange_of_posDet_fin_two`,
   reducing any linearly independent symmetric pair `(P, Q)` on `Fin 2` with
   `∃ s₁ s₂ : ℝ, 0 < (s₁ • P + s₂ • Q).det` to the canonical diagonal normal form
   `(diagonal ![1, 0], diagonal ![0, 1])` and proving convexity via epigraph convexity of the
   coupled univariate rational-polynomial branch `u ↦ u² - c / u`.

## Main declarations

- `Matrix.matrix_fin_two_ext`, `Matrix.congr_fin_two_eq`, `Matrix.upperTri_congr_fin_two`,
  `Matrix.exists_orthog_diag_fin_two`.
- `Matrix.convex_jointQuadRange_of_posDet_fin_two`.

## References

* Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia, *Solving a new type of quadratic optimization
  problem having a joint numerical range constraint*, arXiv:2012.10327 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Set
open scoped Matrix

namespace Matrix

/-! ### Planar `2 × 2` Congruence and Orthogonal Diagonalization Helpers -/

section PlanarCongruence

/-- Entrywise extensionality for `2 × 2` matrices. -/
theorem matrix_fin_two_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

/-- Entrywise congruence identity `Mᵀ * P * M = R` for `2 × 2` real matrices. -/
theorem congr_fin_two_eq (M P R : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : M 0 0 * (P 0 0 * M 0 0 + P 0 1 * M 1 0) +
      M 1 0 * (P 1 0 * M 0 0 + P 1 1 * M 1 0) = R 0 0)
    (h01 : M 0 0 * (P 0 0 * M 0 1 + P 0 1 * M 1 1) +
      M 1 0 * (P 1 0 * M 0 1 + P 1 1 * M 1 1) = R 0 1)
    (h10 : M 0 1 * (P 0 0 * M 0 0 + P 0 1 * M 1 0) +
      M 1 1 * (P 1 0 * M 0 0 + P 1 1 * M 1 0) = R 1 0)
    (h11 : M 0 1 * (P 0 0 * M 0 1 + P 0 1 * M 1 1) +
      M 1 1 * (P 1 0 * M 0 1 + P 1 1 * M 1 1) = R 1 1) :
    Mᵀ * P * M = R := by
  apply matrix_fin_two_ext <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    first | linear_combination h00 | linear_combination h01 |
      linear_combination h10 | linear_combination h11

/-- Upper-triangular congruence diagonalization for a `2 × 2` real symmetric matrix `P`. -/
theorem upperTri_congr_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm)
    (r₁ r₂ : ℝ) :
    let a := P 0 0; let b := P 0 1; let c := P 1 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![r₁, -b * r₂], ![0, a * r₂]]
    U.det = r₁ * a * r₂ ∧
      Uᵀ * P * U = Matrix.diagonal ![a * r₁ ^ 2, a * (a * c - b ^ 2) * r₂ ^ 2] := by
  intro a b c U
  have h10 : P 1 0 = b := (hP.apply 1 0).symm
  refine ⟨by rw [Matrix.det_fin_two]; simp [U]; ring, ?_⟩
  apply congr_fin_two_eq <;> dsimp [U, a, b, c] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_fin_one] <;> rw [h10] <;> ring

/-- Orthogonal diagonalization of any `2 × 2` real symmetric matrix `Q` via an orthogonal matrix `O`
with `Oᵀ * 1 * O = 1` and `O.det ≠ 0`. -/
theorem exists_orthog_diag_fin_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) :
    ∃ O : Matrix (Fin 2) (Fin 2) ℝ, O.det ≠ 0 ∧ Oᵀ * 1 * O = 1 ∧
      ∃ μ₁ μ₂ : ℝ, Oᵀ * Q * O = Matrix.diagonal ![μ₁, μ₂] := by
  let d₁ : ℝ := Q 0 0; let e : ℝ := Q 0 1; let d₂ : ℝ := Q 1 1
  have h10 : Q 1 0 = e := (hQ.apply 1 0).symm
  have horth_ex : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ e * u + ((d₂ - d₁) / 2) * v = 0 := by
    by_cases h0 : e = 0 ∧ (d₂ - d₁) / 2 = 0
    · exact ⟨1, 0, by ring, by rw [h0.1, h0.2]; ring⟩
    · have hpos : 0 < e ^ 2 + ((d₂ - d₁) / 2) ^ 2 := by
        by_contra! hle
        exact h0 ⟨by nlinarith [sq_nonneg e, sq_nonneg ((d₂ - d₁) / 2)],
          by nlinarith [sq_nonneg e, sq_nonneg ((d₂ - d₁) / 2)]⟩
      let r : ℝ := Real.sqrt (e ^ 2 + ((d₂ - d₁) / 2) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = e ^ 2 + ((d₂ - d₁) / 2) ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨-((d₂ - d₁) / 2) / r, e / r, ?_, ?_⟩ <;> field_simp [hr_pos.ne'] <;> [linarith; ring]
  obtain ⟨u, v, huv, horth⟩ := horth_ex
  have hcs_ex : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = u ∧ 2 * c * s = v := by
    let σ : ℝ := if 0 ≤ v then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by by_cases hv : 0 ≤ v <;> simp [σ, hv]
    let c : ℝ := Real.sqrt ((1 + u) / 2); let s : ℝ := σ * Real.sqrt ((1 - u) / 2)
    have hc_sq : c ^ 2 = (1 + u) / 2 := Real.sq_sqrt (by nlinarith [sq_nonneg v])
    have hs_sq : s ^ 2 = (1 - u) / 2 := by
      dsimp [s]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by nlinarith [sq_nonneg v])]
    refine ⟨c, s, by linarith, by linarith, ?_⟩
    have hprod_sq : (2 * c * s) ^ 2 = v ^ 2 := by
      rw [show (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 by ring, hc_sq, hs_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hEq | hNeg
    · exact hEq
    · have hrt := mul_nonneg (Real.sqrt_nonneg ((1 + u) / 2)) (Real.sqrt_nonneg ((1 - u) / 2))
      by_cases hv : 0 ≤ v <;> simp only [c, s, σ, hv, ↓reduceIte, one_mul, neg_mul] at hNeg ⊢ <;>
        linarith
  obtain ⟨c, s, hcs, hdiff, hprod⟩ := hcs_ex
  let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -s], ![s, c]]
  refine ⟨O, ?_, ?_, (Oᵀ * Q * O) 0 0, (Oᵀ * Q * O) 1 1, ?_⟩
  · rw [Matrix.det_fin_two]; simp [O]; linarith
  · apply congr_fin_two_eq <;> simp [O] <;> linarith
  · have h01 : (Oᵀ * Q * O) 0 1 = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, O, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h10]; linear_combination horth + e * hdiff + ((d₂ - d₁) / 2) * hprod
    have h10' : (Oᵀ * Q * O) 1 0 = 0 := by rw [← (hQ.congr_mul O).apply 1 0, h01]
    apply matrix_fin_two_ext <;> simp [h01, h10']

end PlanarCongruence

/-! ### Definite Pencil Classification and Epigraph Convexity -/

section DefinitePencil

private lemma convex_range_sq_pair :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2, u 1 ^ 2)) := by
  have heq : (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2, u 1 ^ 2)) =
      (Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)) := by
    ext ⟨z₁, z₂⟩; simp only [Set.mem_range, Set.mem_prod, Set.mem_Ici, Prod.ext_iff]
    constructor
    · rintro ⟨u, rfl, rfl⟩; exact ⟨sq_nonneg _, sq_nonneg _⟩
    · rintro ⟨hz1, hz2⟩; exact ⟨![Real.sqrt z₁, Real.sqrt z₂], Real.sq_sqrt hz1, Real.sq_sqrt hz2⟩
  rw [heq]; exact (convex_Ici 0).prod (convex_Ici 0)

private lemma convex_range_sq_add_mul {α : ℝ} (hα : α ≠ 0) :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ (max 0 (-t)) ^ 2 / α ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmax : max 0 (-(a * x + b * y)) ≤ a * max 0 (-x) + b * max 0 (-y) := by
      rw [max_le_iff]
      refine ⟨add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)), ?_⟩
      nlinarith [le_max_right (0 : ℝ) (-x), le_max_right (0 : ℝ) (-y)]
    have hsq1 := sq_le_sq' (by linarith [le_max_left (0 : ℝ) (-(a * x + b * y))]) hmax
    have hsq2 : (a * max 0 (-x) + b * max 0 (-y)) ^ 2 ≤
        a * (max 0 (-x)) ^ 2 + b * (max 0 (-y)) ^ 2 := by
      have hid : a * (max 0 (-x)) ^ 2 + b * (max 0 (-y)) ^ 2 -
          (a * max 0 (-x) + b * max 0 (-y)) ^ 2 =
          (1 - (a + b)) * (a * (max 0 (-x)) ^ 2 + b * (max 0 (-y)) ^ 2) +
            a * b * (max 0 (-x) - max 0 (-y)) ^ 2 := by ring
      rw [hab, sub_self, zero_mul, zero_add] at hid
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 (-x) - max 0 (-y)))]
    simp only [f, smul_eq_mul]; rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (hsq1.trans hsq2) (sq_nonneg α)
  have heq : (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2)) =
      {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    ext ⟨z₁, z₂⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, f, Prod.ext_iff]
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    constructor
    · rintro ⟨u, rfl, rfl⟩; rw [div_le_iff₀ hα2]
      have habs : -(α * u 1) ≤ |α| * |u 1| := by rw [← abs_mul]; exact neg_le_abs _
      have hbound : max 0 (-(u 0 ^ 2 + α * u 1)) ≤ |α| * |u 1| :=
        max_le (mul_nonneg (abs_nonneg α) (abs_nonneg (u 1))) (by linarith [sq_nonneg (u 0)])
      rw [← show (|α| * |u 1|) ^ 2 = u 1 ^ 2 * α ^ 2 by rw [mul_pow, sq_abs, sq_abs, mul_comm]]
      exact sq_le_sq' (by linarith [le_max_left (0 : ℝ) (-(u 0 ^ 2 + α * u 1))]) hbound
    · intro hz
      have hz2 : 0 ≤ z₂ := (div_nonneg (sq_nonneg _) hα2.le).trans hz
      have hsq : (max 0 (-z₁)) ^ 2 ≤ (|α| * Real.sqrt z₂) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hz2, mul_comm]; exact (div_le_iff₀ hα2).mp hz
      have hz1_le : -z₁ ≤ |α| * Real.sqrt z₂ :=
        (le_max_right 0 (-z₁)).trans
          (le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg α) (Real.sqrt_nonneg z₂)))
      let u₁ : ℝ := if 0 ≤ α then -Real.sqrt z₂ else Real.sqrt z₂
      have hu₁_sq : u₁ ^ 2 = z₂ := by by_cases hpos : 0 ≤ α <;> simp [u₁, hpos, Real.sq_sqrt hz2]
      have hαu₁ : α * u₁ = -(|α| * Real.sqrt z₂) := by
        by_cases hpos : 0 ≤ α
        · simp [u₁, hpos, abs_of_nonneg hpos]
        · push Not at hpos; simp [u₁, hpos.not_ge, abs_of_neg hpos]
      refine ⟨![Real.sqrt (z₁ - α * u₁), u₁], ?_, hu₁_sq⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Real.sq_sqrt (by rw [hαu₁]; linarith)]; ring
  rw [heq]; simpa using hf_conv.convex_epigraph

private lemma poly_identity_definite (c u w : ℝ) (hu : u ≠ 0) :
    (u ^ 2 - c / u - w ^ 2) ^ 2 + 4 * c * w - (c ^ 2 / u ^ 2 - 4 * c * u) =
      (u + w) ^ 2 * ((u - w) ^ 2 + 2 * c / u) := by
  field_simp [hu]; ring

private lemma strictMono_branch_g {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun u : ℝ ↦ u ^ 2 - c / u) (Ioi 0) := fun u hu v hv huv ↦ by
  have h1 : u ^ 2 < v ^ 2 := by nlinarith [show 0 < u from hu, show 0 < v from hv]
  linarith [div_lt_div_of_pos_left hc hu huv]

private lemma surj_branch_g {c : ℝ} (hc : 0 < c) (z : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ^ 2 - c / u = z := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 - c / u
  let a : ℝ := min (1 / 2) (c / (|z| + 1)); let b : ℝ := max 1 (|z| + c + 1)
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos hc (by positivity))
  have ha_le_half : a ≤ 1 / 2 := min_le_left _ _; have hb_ge_one : 1 ≤ b := le_max_left _ _
  have hga : g a ≤ z := by
    have h1 : a * (|z| + 1) ≤ c := (le_div_iff₀ (by positivity : 0 < |z| + 1)).mp (min_le_right _ _)
    have hca : |z| + 1 ≤ c / a := (le_div_iff₀ ha_pos).mpr (by linarith)
    have ha_sq : a ^ 2 ≤ 1 := by nlinarith
    dsimp [g]; linarith [neg_abs_le z]
  have hgb : z ≤ g b := by
    have hcb : c / b ≤ c := div_le_self hc.le hb_ge_one
    have hb_sq : b ≤ b ^ 2 := by nlinarith
    dsimp [g]; linarith [le_max_right (1 : ℝ) (|z| + c + 1), le_abs_self z]
  have hcont : ContinuousOn g (Icc a b) :=
    ContinuousOn.sub (continuousOn_pow 2) (ContinuousOn.div continuousOn_const
      continuousOn_id fun u hu ↦ (lt_of_lt_of_le ha_pos hu.1).ne')
  obtain ⟨u, hu_mem, hgu⟩ := intermediate_value_Icc (by linarith : a ≤ b) hcont ⟨hga, hgb⟩
  exact ⟨u, lt_of_lt_of_le ha_pos hu_mem.1, hgu⟩

private lemma hasDerivAt_branch_g (c u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 - c / x) (2 * u + c / u ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun x : ℝ ↦ c / x) (-c / u ^ 2) u := by
    convert (hasDerivAt_inv hu).const_mul c using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  convert h1.sub h2 using 1; ring

private lemma hasDerivAt_branch_h (α c u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (c ^ 2 / x ^ 2 - 4 * c * x) / α ^ 2)
      ((-2 * c ^ 2 / u ^ 3 - 4 * c) / α ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c ^ 2 / x ^ 2) (-2 * c ^ 2 / u ^ 3) u := by
    convert (hasDerivAt_zpow (-2) u (Or.inl hu)).const_mul (c ^ 2) using 1
    · ext x; simp [div_eq_mul_inv]
    · have hz3 : u ^ (-3 : ℤ) = (u ^ 3)⁻¹ := rfl
      rw [show (-2 - 1 : ℤ) = -3 by norm_num, hz3]; field_simp [hu]; ring
  exact (h1.sub (by simpa using (hasDerivAt_id u).const_mul (4 * c))).div_const (α ^ 2)

private lemma convexOn_branch_composition {α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) :
    ∃ m : ℝ → ℝ, ConvexOn ℝ Set.univ m ∧
      ∀ z u : ℝ, 0 < u → u ^ 2 - c / u = z → m z = (c ^ 2 / u ^ 2 - 4 * c * u) / α ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 - c / u
  let h : ℝ → ℝ := fun u ↦ (c ^ 2 / u ^ 2 - 4 * c * u) / α ^ 2
  have hex : ∀ z : ℝ, ∃ u : ℝ, 0 < u ∧ g u = z := surj_branch_g hc
  let gInv : ℝ → ℝ := fun z ↦ Classical.choose (hex z)
  have hgInv_pos : ∀ z : ℝ, 0 < gInv z := fun z ↦ (Classical.choose_spec (hex z)).1
  have hgInv_eq : ∀ z : ℝ, g (gInv z) = z := fun z ↦ (Classical.choose_spec (hex z)).2
  have hgInv_uniq : ∀ z u : ℝ, 0 < u → g u = z → gInv z = u := fun z u hu hgu ↦
    (strictMono_branch_g hc).injOn (hgInv_pos z) hu ((hgInv_eq z).trans hgu.symm)
  have hgInv_strictMono : StrictMono gInv := by
    intro z₁ z₂ hz; by_contra! hle
    have hgle := (strictMono_branch_g hc).monotoneOn (hgInv_pos z₂) (hgInv_pos z₁) hle
    change g (gInv z₂) ≤ g (gInv z₁) at hgle
    rw [hgInv_eq z₁, hgInv_eq z₂] at hgle; linarith
  let m : ℝ → ℝ := fun z ↦ h (gInv z)
  have hslope : ∀ {p q : ℝ}, 0 < p → p < q →
      ∃ ξ ∈ Ioo p q, h q - h p = -(2 * c / (α ^ 2 * ξ)) * (g q - g p) := by
    intro p q hp hpq
    have hg_cont : ContinuousOn g (Icc p q) :=
      ContinuousOn.sub (continuousOn_pow 2) (ContinuousOn.div continuousOn_const
        continuousOn_id fun u hu ↦ (lt_of_lt_of_le hp hu.1).ne')
    have hh_cont : ContinuousOn h (Icc p q) :=
      ContinuousOn.div (ContinuousOn.sub
        (ContinuousOn.div continuousOn_const (continuousOn_pow 2) fun u hu ↦
          pow_ne_zero 2 (lt_of_lt_of_le hp hu.1).ne')
        (continuousOn_const.mul continuousOn_id)) continuousOn_const fun _ _ ↦ pow_ne_zero 2 hα
    obtain ⟨ξ, hξ, hmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      h (fun u ↦ (-2 * c ^ 2 / u ^ 3 - 4 * c) / α ^ 2) hpq hh_cont
      (fun u hu ↦ hasDerivAt_branch_h α c u (hp.trans hu.1).ne')
      g (fun u ↦ 2 * u + c / u ^ 2) hg_cont
      (fun u hu ↦ hasDerivAt_branch_g c u (hp.trans hu.1).ne')
    have hξ_pos : 0 < ξ := hp.trans hξ.1; have hdg : 0 < 2 * ξ + c / ξ ^ 2 := by positivity
    rw [show (-2 * c ^ 2 / ξ ^ 3 - 4 * c) / α ^ 2 =
      -(2 * c / (α ^ 2 * ξ)) * (2 * ξ + c / ξ ^ 2) by field_simp [hξ_pos.ne', hα]; ring] at hmvt
    have hmul := (mul_eq_zero.mp (by
      linarith : (h q - h p - -(2 * c / (α ^ 2 * ξ)) * (g q - g p)) * (2 * ξ + c / ξ ^ 2) = 0)
      ).resolve_right hdg.ne'
    exact ⟨ξ, hξ, by linarith⟩
  have hconv_lt : ∀ {u v s t : ℝ}, u < v → 0 < s → 0 < t → s + t = 1 →
      m (s * u + t * v) ≤ s * m u + t * m v := by
    intro u v s t huv hs ht hst
    let xt : ℝ := s * u + t * v
    have hs1 : s = 1 - t := by linarith
    have ht1 : t = 1 - s := by linarith
    have hxt1 : u < xt := by dsimp [xt]; rw [hs1]; nlinarith
    have hxt2 : xt < v := by dsimp [xt]; rw [ht1]; nlinarith
    obtain ⟨ξ₁, hξ₁, hs1_eq⟩ := hslope (hgInv_pos u) (hgInv_strictMono hxt1)
    obtain ⟨ξ₂, hξ₂, hs2_eq⟩ := hslope (hgInv_pos xt) (hgInv_strictMono hxt2)
    have hderiv_lt : -(2 * c / (α ^ 2 * ξ₁)) < -(2 * c / (α ^ 2 * ξ₂)) := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      linarith [div_lt_div_of_pos_left (by positivity : 0 < 2 * c)
        (mul_pos hα2 ((hgInv_pos u).trans hξ₁.1))
        (mul_lt_mul_of_pos_left (hξ₁.2.trans hξ₂.1) hα2)]
    change h (gInv xt) - h (gInv u) = _ at hs1_eq; change h (gInv v) - h (gInv xt) = _ at hs2_eq
    rw [hgInv_eq, hgInv_eq] at hs1_eq hs2_eq
    have hcomp : (m xt - m u) * (v - xt) ≤ (m v - m xt) * (xt - u) := by
      change (h (gInv xt) - h (gInv u)) * (v - xt) ≤ (h (gInv v) - h (gInv xt)) * (xt - u)
      rw [hs1_eq, hs2_eq]
      have hdiff_pos : 0 < (xt - u) * (v - xt) := mul_pos (sub_pos.mpr hxt1) (sub_pos.mpr hxt2)
      nlinarith
    rw [show xt - u = t * (v - u) by dsimp [xt]; rw [hs1]; ring,
      show v - xt = s * (v - u) by dsimp [xt]; rw [ht1]; ring] at hcomp
    have hnonpos := nonpos_of_mul_nonpos_left
      (by linarith : (s * (m xt - m u) - t * (m v - m xt)) * (v - u) ≤ 0) (sub_pos.mpr huv)
    have hident : (s + t) * m xt = s * m xt + t * m xt := by ring
    rw [hst, one_mul] at hident; linarith
  refine ⟨m, ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩, fun z u hu hgu ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [(by linarith : b = 1)]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp [(by linarith : a = 1)]
      · simp only [smul_eq_mul]; change m (a * x₁ + b * x₂) ≤ a * m x₁ + b * m x₂
        rcases lt_trichotomy x₁ x₂ with hx | rfl | hx
        · exact hconv_lt hx ha_pos hb_pos hab
        · rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
        · rw [add_comm (a * x₁) (b * x₂), add_comm (a * m x₁) (b * m x₂)]
          exact hconv_lt hx hb_pos ha_pos (by linarith)
  · dsimp [m]; rw [hgInv_uniq z u hu hgu]

private lemma convex_range_coupled_pos {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2 + β * u 0)) := by
  let c : ℝ := α ^ 2 * β / 4
  have hc : 0 < c := by positivity
  obtain ⟨m, hm_conv, hm_eq⟩ := convexOn_branch_composition hα hc
  have heq : (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2 + β * u 0)) =
      {p : ℝ × ℝ | m p.1 ≤ p.2} := by
    ext ⟨z₁, z₂⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.ext_iff]
    obtain ⟨u, hu_pos, hgu⟩ := surj_branch_g hc z₁
    have hm_val : m z₁ = (c ^ 2 / u ^ 2 - 4 * c * u) / α ^ 2 := hm_eq z₁ u hu_pos hgu
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have h4c : 4 * c = α ^ 2 * β := by dsimp [c]; ring
    constructor
    · rintro ⟨w, hw1, hw2⟩
      have hw_elim : w 1 = (z₁ - w 0 ^ 2) / α := eq_div_of_mul_eq hα (by rw [mul_comm]; linarith)
      have hz2_eq : z₂ = ((w 0 ^ 2 - z₁) ^ 2 + 4 * c * w 0) / α ^ 2 := by
        rw [← hw2, hw_elim, h4c]; field_simp [hα]; ring
      have hid := poly_identity_definite c u (w 0) hu_pos.ne'; rw [hgu] at hid
      have hrhs_nonneg : 0 ≤ (u + w 0) ^ 2 * ((u - w 0) ^ 2 + 2 * c / u) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (div_nonneg (by positivity) hu_pos.le))
      have hnum : c ^ 2 / u ^ 2 - 4 * c * u ≤ (w 0 ^ 2 - z₁) ^ 2 + 4 * c * w 0 := by nlinarith
      rw [hm_val, hz2_eq]; exact div_le_div_of_nonneg_right hnum hα2.le
    · intro hz
      let φ : ℝ → ℝ := fun w ↦ ((w ^ 2 - z₁) ^ 2 + 4 * c * w) / α ^ 2
      have hφ_neg_u : φ (-u) ≤ z₂ := by
        have hid := poly_identity_definite c u (-u) hu_pos.ne'; rw [hgu] at hid
        have hzero : (u + -u) ^ 2 * ((u - -u) ^ 2 + 2 * c / u) = 0 := by ring
        have hnum : ((-u) ^ 2 - z₁) ^ 2 + 4 * c * (-u) = c ^ 2 / u ^ 2 - 4 * c * u := by linarith
        dsimp [φ]; rw [hnum, ← hm_val]; exact hz
      let w₁ : ℝ := max 0 (z₂ / β)
      have hφ_w₁ : z₂ ≤ φ w₁ := by
        have hβw : z₂ ≤ β * w₁ := by linarith [(div_le_iff₀ hβ).mp (le_max_right (0 : ℝ) (z₂ / β))]
        have hnum : α ^ 2 * z₂ ≤ (w₁ ^ 2 - z₁) ^ 2 + 4 * c * w₁ := by
          calc α ^ 2 * z₂ ≤ α ^ 2 * (β * w₁) := mul_le_mul_of_nonneg_left hβw hα2.le
            _ = (α ^ 2 * β) * w₁ := by ring
            _ = 4 * c * w₁ := by rw [h4c]
            _ ≤ (w₁ ^ 2 - z₁) ^ 2 + 4 * c * w₁ := by linarith [sq_nonneg (w₁ ^ 2 - z₁)]
        dsimp [φ]; exact (le_div_iff₀ hα2).mpr (by linarith)
      have hcont : ContinuousOn φ (Icc (-u) w₁) :=
        ContinuousOn.div (ContinuousOn.add
          ((continuousOn_pow 2).sub continuousOn_const |>.pow 2)
          (continuousOn_const.mul continuousOn_id)) continuousOn_const fun _ _ ↦ pow_ne_zero 2 hα
      obtain ⟨w₀, _, hw₀⟩ := intermediate_value_Icc
        (by linarith [le_max_left (0 : ℝ) (z₂ / β)] : -u ≤ w₁) hcont ⟨hφ_neg_u, hφ_w₁⟩
      refine ⟨![w₀, (z₁ - w₀ ^ 2) / α], ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hα]; ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hcalc : ((z₁ - w₀ ^ 2) / α) ^ 2 + β * w₀ = φ w₀ := by
          dsimp [φ]; rw [h4c]; field_simp [hα]; ring
        rw [hcalc, hw₀]
  rw [heq]; simpa using hm_conv.convex_epigraph

private lemma convex_range_coupled (α β : ℝ) :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2 + β * u 0)) := by
  by_cases hα : α = 0
  · subst hα; by_cases hβ : β = 0
    · subst hβ; simpa using convex_range_sq_pair
    · rw [show (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + 0 * u 1, u 1 ^ 2 + β * u 0)) =
          (LinearEquiv.prodComm ℝ ℝ ℝ) ''
            (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + β * u 1, u 1 ^ 2)) by
        ext ⟨z₁, z₂⟩
        simp only [zero_mul, add_zero, Set.mem_range, Set.mem_image, LinearEquiv.prodComm_apply,
          Prod.exists, Prod.swap_prod_mk, Prod.ext_iff]
        exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨z₂, z₁, ⟨![u 1, u 0], h2, h1⟩, rfl, rfl⟩,
          fun ⟨_, _, ⟨u, h1, h2⟩, rfl, rfl⟩ ↦ ⟨![u 1, u 0], h2, h1⟩⟩]
      exact (convex_range_sq_add_mul hβ).linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  · by_cases hβ : β = 0
    · subst hβ; simpa using convex_range_sq_add_mul hα
    · rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
      · rw [show (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2 + β * u 0)) =
            (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α * u 1, u 1 ^ 2 + (-β) * u 0)) by
          ext ⟨z₁, z₂⟩; simp only [Set.mem_range, Prod.ext_iff]
          constructor <;> rintro ⟨u, h1, h2⟩ <;> refine ⟨![-u 0, u 1], by simpa using h1, ?_⟩ <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
            linarith]
        exact convex_range_coupled_pos hα (neg_pos.mpr hβ_neg)
      · exact convex_range_coupled_pos hα hβ_pos

private lemma convex_jointQuadRange_diag_normal_form (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange (Matrix.diagonal ![1, 0]) p p₀ (Matrix.diagonal ![0, 1]) q q₀) := by
  refine convex_jointQuadRange_translate (isSymm_diagonal _) (isSymm_diagonal _)
    ![-p 0, -q 1] p q p₀ q₀ ?_
  rw [show Matrix.diagonal ![1, 0] *ᵥ ![-p 0, -q 1] + p = ![0, p 1] by
    ext i; fin_cases i <;> simp [mulVec_diagonal],
    show Matrix.diagonal ![0, 1] *ᵥ ![-p 0, -q 1] + q = ![q 0, 0] by
    ext i; fin_cases i <;> simp [mulVec_diagonal]]
  have hq1 : ∀ u : Fin 2 → ℝ,
      inhomogQuad (Matrix.diagonal ![1, 0]) ![0, p 1] 0 u = u 0 ^ 2 + (2 * p 1) * u 1 := fun u ↦ by
    simp [inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hq2 : ∀ u : Fin 2 → ℝ,
      inhomogQuad (Matrix.diagonal ![0, 1]) ![q 0, 0] 0 u = u 1 ^ 2 + (2 * q 0) * u 0 := fun u ↦ by
    simp [inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  rw [show jointQuadRange (Matrix.diagonal ![1, 0]) ![0, p 1] 0
      (Matrix.diagonal ![0, 1]) ![q 0, 0] 0 =
      Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + (2 * p 1) * u 1, u 1 ^ 2 + (2 * q 0) * u 0)
    by ext ⟨z₁, z₂⟩; simp only [mem_jointQuadRange_iff, hq1, hq2, Set.mem_range, Prod.ext_iff]]
  exact convex_range_coupled (2 * p 1) (2 * q 0)

/-- **Definite-pencil planar convexity**: if `P, Q : Matrix (Fin 2) (Fin 2) ℝ` are symmetric and
linearly independent and some linear combination `s₁ • P + s₂ • Q` has strictly positive
determinant, then `Matrix.jointQuadRange P p p₀ Q q q₀` is convex for all `p, q, p₀, q₀`. -/
theorem convex_jointQuadRange_of_posDet_fin_two
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q])
    (hPos : ∃ s₁ s₂ : ℝ, 0 < (s₁ • P + s₂ • Q).det)
    (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  obtain ⟨s₁₀, s₂₀, hs₀⟩ := hPos
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := s₁₀ • P + s₂₀ • Q
  have hS₀_symm : S₀.IsSymm := (hP.smul s₁₀).add (hQ.smul s₂₀)
  have hS₀_00_ne : S₀ 0 0 ≠ 0 := by
    intro h0; have hd := Matrix.det_fin_two S₀
    rw [h0, zero_mul, zero_sub, ← hS₀_symm.apply 1 0] at hd; nlinarith [sq_nonneg (S₀ 0 1)]
  have hex_pos : ∃ s₁ s₂ : ℝ, 0 < (s₁ • P + s₂ • Q).det ∧ 0 < (s₁ • P + s₂ • Q) 0 0 := by
    rcases lt_or_gt_of_ne hS₀_00_ne with hneg | hpos
    · refine ⟨-s₁₀, -s₂₀, ?_, ?_⟩
      · rw [show (-s₁₀) • P + (-s₂₀) • Q = -S₀ by simp only [S₀, neg_smul, neg_add],
          Matrix.det_neg, Fintype.card_fin]; simpa using hs₀
      · change -s₁₀ * P 0 0 + -s₂₀ * Q 0 0 > 0
        have h0 : S₀ 0 0 = s₁₀ * P 0 0 + s₂₀ * Q 0 0 := rfl; linarith
    · exact ⟨s₁₀, s₂₀, hs₀, hpos⟩
  obtain ⟨s₁, s₂, hs_det, hs_00⟩ := hex_pos
  have hst_det : s₁ * s₁ - s₂ * (-s₂) ≠ 0 := fun h0 ↦ hs_det.ne' (by
    have hs1 : s₁ = 0 := by nlinarith [sq_nonneg s₁, sq_nonneg s₂]
    have hs2 : s₂ = 0 := by nlinarith [sq_nonneg s₁, sq_nonneg s₂]
    rw [hs1, hs2, zero_smul, zero_smul, add_zero, Matrix.det_zero])
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := s₁ • P + s₂ • Q
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := (-s₂) • P + s₁ • Q
  have hP₁_symm : P₁.IsSymm := (hP.smul s₁).add (hQ.smul s₂)
  have hQ₁_symm : Q₁.IsSymm := (hP.smul (-s₂)).add (hQ.smul s₁)
  have hIndep₁ : LinearIndependent ℝ ![P₁, Q₁] := linearIndependent_output_equiv hIndep hst_det
  have hδ : 0 < P₁ 0 0 * P₁ 1 1 - P₁ 0 1 ^ 2 := by
    have hd := Matrix.det_fin_two P₁; rw [← hP₁_symm.apply 1 0] at hd; nlinarith
  let δ : ℝ := P₁ 0 0 * P₁ 1 1 - P₁ 0 1 ^ 2
  obtain ⟨hU_det_eq, hUP₁_eq⟩ :=
    upperTri_congr_fin_two hP₁_symm (Real.sqrt (P₁ 0 0))⁻¹ (Real.sqrt (P₁ 0 0 * δ))⁻¹
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(Real.sqrt (P₁ 0 0))⁻¹, -P₁ 0 1 * (Real.sqrt (P₁ 0 0 * δ))⁻¹],
      ![0, P₁ 0 0 * (Real.sqrt (P₁ 0 0 * δ))⁻¹]]
  have hU_det : U.det ≠ 0 := by rw [hU_det_eq]; positivity
  have hUP₁ : Uᵀ * P₁ * U = 1 := by
    rw [hUP₁_eq]; apply matrix_fin_two_ext
    · rw [inv_pow, Real.sq_sqrt hs_00.le, mul_inv_cancel₀ hs_00.ne']; simp
    · simp
    · simp
    · change P₁ 0 0 * δ * (Real.sqrt (P₁ 0 0 * δ))⁻¹ ^ 2 = 1
      rw [inv_pow, Real.sq_sqrt (mul_pos hs_00 hδ).le, mul_inv_cancel₀ (mul_pos hs_00 hδ).ne']
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Uᵀ * Q₁ * U
  have hQ₂_symm : Q₂.IsSymm := hQ₁_symm.congr_mul U
  have hIndep₂ : LinearIndependent ℝ ![(1 : Matrix (Fin 2) (Fin 2) ℝ), Q₂] := by
    have h := linearIndependent_congr hIndep₁ hU_det; rwa [hUP₁] at h
  obtain ⟨O, hO_det, hO1, μ₁, μ₂, hOQ₂⟩ := exists_orthog_diag_fin_two hQ₂_symm
  have hIndep₃ :
      LinearIndependent ℝ ![(1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.diagonal ![μ₁, μ₂]] := by
    have h := linearIndependent_congr hIndep₂ hO_det; rwa [hO1, hOQ₂] at h
  have hμ_ne : μ₁ ≠ μ₂ := fun hEq ↦ one_ne_zero ((Fintype.linearIndependent_iff.mp hIndep₃)
    ![(-μ₁), 1] (by
      simpa [Fin.sum_univ_two] using show (-μ₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : ℝ) • Matrix.diagonal ![μ₁, μ₂] = 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hEq]) 1)
  let Δ : ℝ := μ₁ - μ₂; have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hμ_ne
  have hout_det : (-μ₂ / Δ) * (-1 / Δ) - (1 / Δ) * (μ₁ / Δ) ≠ 0 := by
    rw [show (-μ₂ / Δ) * (-1 / Δ) - (1 / Δ) * (μ₁ / Δ) = -1 / Δ by
      dsimp [Δ]; field_simp [hΔ]; ring]
    exact div_ne_zero (by norm_num) hΔ
  have hE11 : (-μ₂ / Δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / Δ) • Matrix.diagonal ![μ₁, μ₂] = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Δ] <;> field_simp [hΔ] <;> ring
  have hE22 : (μ₁ / Δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-1 / Δ) • Matrix.diagonal ![μ₁, μ₂] = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Δ] <;> field_simp [hΔ] <;> ring
  exact convex_jointQuadRange_output_step hst_det rfl rfl
    (fun _ _ _ _ ↦ convex_jointQuadRange_congr_step hP₁_symm hQ₁_symm hU_det hUP₁ rfl
      (fun _ _ _ _ ↦ convex_jointQuadRange_congr_step isSymm_one hQ₂_symm hO_det hO1 hOQ₂
        (fun _ _ _ _ ↦ convex_jointQuadRange_output_step hout_det hE11 hE22
          convex_jointQuadRange_diag_normal_form _ _ _ _) _ _ _ _) _ _ _ _) p q p₀ q₀

end DefinitePencil

end Matrix
