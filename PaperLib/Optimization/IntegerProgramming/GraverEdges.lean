module

public import PaperLib.Optimization.IntegerProgramming.GraverBasis
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Graver Primitivity, Polyhedral Edges, Monotone Trajectories, and Integer Rounding

This module connects Graver bases of integer matrices to polyhedral edge geometry, unimodular and
totally unimodular extreme-point integrality, monotone conformal augmentation trajectories, and
convex integer rounding.

## Main declarations

- `Matrix.fromCols_neg_one_isTotallyUnimodular_iff`, `Matrix.IsTotallyUnimodular.fromCols_neg_one`,
  `Matrix.neg_one_fromCols_isTotallyUnimodular_iff`, `Matrix.IsTotallyUnimodular.neg_one_fromCols`.
- `Matrix.not_dvd_graverBasis_of_one_lt`, `Matrix.gcd_natAbs_eq_one_of_mem_graverBasis`,
  `Matrix.eq_zsmul_of_mem_graverBasis_of_smul_eq`,
  `Matrix.IsTotallyUnimodular.abs_le_one_of_mem_graverBasis`,
  `Matrix.graverBasis_unit_step_isMinOn_separable_convex`.
- `IsPolyhedronEdge`, `Matrix.standardPolyhedron`, `Matrix.eqBoxPolyhedron`, `Matrix.IsUnimodular`,
  `Matrix.exists_graverBasis_zsmul_of_isExtreme_segment_eqBoxPolyhedron`,
  `Matrix.exists_graverBasis_zsmul_of_isExtreme_segment_standardPolyhedron`,
  `Matrix.IsUnimodular.extremePoints_standardPolyhedron_subset_intPoints`,
  `Matrix.IsUnimodular.exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron`,
  `Matrix.IsTotallyUnimodular.extremePoints_standardPolyhedron_subset_intPoints`,
  `Matrix.IsTotallyUnimodular.extremePoints_eqBoxPolyhedron_subset_intPoints`,
  `Matrix.IsTotallyUnimodular.exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron`,
  `Matrix.IsTotallyUnimodular.exists_graverBasis_zsmul_of_isPolyhedronEdge_eqBoxPolyhedron`.
- `convexOn_sub_le_sub_of_sameSign`, `convexOn_int_le_of_min_on_Icc`,
  `Matrix.exists_monotone_conformal_graver_trajectory`, `convexOn_floor_le_or_ceil_le_of_int_min`,
  `exists_int_round_mem_Icc_sum_le`.

## References

* Dominic Yang, Sven Leyffer, Miles Bakenhus, *Augmentation Algorithms for Integer Programs with
  Total Variation-like Regularization*, arXiv:2508.05822 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-- Same-sign increment monotonicity (orthant supermodularity) for a convex function on `ℝ`:
when `0 ≤ v * w`, `φ (x + v) - φ x ≤ φ (x + w + v) - φ (x + w)`. -/
theorem convexOn_sub_le_sub_of_sameSign {φ : ℝ → ℝ} {x v w : ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hvw : 0 ≤ v * w) : φ (x + v) - φ x ≤ φ (x + w + v) - φ (x + w) := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have hsigns : (v < 0 ∧ w < 0) ∨ (0 < v ∧ 0 < w) := by
    rcases lt_or_gt_of_ne hv with hv' | hv'
    · exact Or.inl ⟨hv', lt_of_le_of_ne (nonpos_of_mul_nonneg_right hvw hv') hw⟩
    · exact Or.inr ⟨hv', lt_of_le_of_ne (nonneg_of_mul_nonneg_right hvw hv') (Ne.symm hw)⟩
  have hvw_ne : v + w ≠ 0 := by rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hα_nn : 0 ≤ w / (v + w) := by
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg_of_nonpos h2.le (by linarith)
    · exact div_nonneg h2.le (by linarith)
  have hβ_nn : 0 ≤ v / (v + w) := by
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg_of_nonpos h1.le (by linarith)
    · exact div_nonneg h1.le (by linarith)
  have hsum_one : w / (v + w) + v / (v + w) = 1 := by rw [add_comm, ← add_div, div_self hvw_ne]
  have h1 := hφ.2 (Set.mem_univ x) (Set.mem_univ (x + w + v)) hα_nn hβ_nn hsum_one
  have h2 := hφ.2 (Set.mem_univ x) (Set.mem_univ (x + w + v)) hβ_nn hα_nn (by linarith)
  have hpt1 : (w / (v + w)) • x + (v / (v + w)) • (x + w + v) = x + v := by
    simp only [smul_eq_mul]; field_simp [hvw_ne]; ring
  have hpt2 : (v / (v + w)) • x + (w / (v + w)) • (x + w + v) = x + w := by
    simp only [smul_eq_mul]; field_simp [hvw_ne]; ring
  rw [hpt1] at h1; rw [hpt2] at h2; simp only [smul_eq_mul] at h1 h2
  have hadd : φ (x + v) + φ (x + w) ≤
      (w / (v + w) + v / (v + w)) * φ x + (v / (v + w) + w / (v + w)) * φ (x + w + v) := by
    linarith
  rw [hsum_one, show v / (v + w) + w / (v + w) = 1 by linarith, one_mul, one_mul] at hadd; linarith

namespace Matrix

section FromColsTU
variable {m n R : Type*} [CommRing R] [DecidableEq m]

/-- Appending `-(1 : Matrix m m R)` on the right preserves and reflects total unimodularity. -/
theorem fromCols_neg_one_isTotallyUnimodular_iff (A : Matrix m n R) :
    (fromCols A (-(1 : Matrix m m R))).IsTotallyUnimodular ↔ A.IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff, transpose_fromCols, transpose_neg, transpose_one,
    fromRows_neg_one_isTotallyUnimodular_iff, transpose_isTotallyUnimodular_iff]

/-- Appending `-(1 : Matrix m m R)` on the right preserves total unimodularity. -/
theorem IsTotallyUnimodular.fromCols_neg_one {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (fromCols A (-(1 : Matrix m m R))).IsTotallyUnimodular :=
  (fromCols_neg_one_isTotallyUnimodular_iff A).mpr hA

/-- Appending `-(1 : Matrix m m R)` on the left preserves and reflects total unimodularity. -/
theorem neg_one_fromCols_isTotallyUnimodular_iff (A : Matrix m n R) :
    (fromCols (-(1 : Matrix m m R)) A).IsTotallyUnimodular ↔ A.IsTotallyUnimodular := by
  have hreindex : fromCols (-(1 : Matrix m m R)) A =
      (fromCols A (-(1 : Matrix m m R))).reindex (Equiv.refl m) (Equiv.sumComm n m) := by
    ext i j; cases j <;> rfl
  rw [hreindex, reindex_isTotallyUnimodular, fromCols_neg_one_isTotallyUnimodular_iff]

/-- Appending `-(1 : Matrix m m R)` on the left preserves total unimodularity. -/
theorem IsTotallyUnimodular.neg_one_fromCols {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (fromCols (-(1 : Matrix m m R)) A).IsTotallyUnimodular :=
  (neg_one_fromCols_isTotallyUnimodular_iff A).mpr hA
end FromColsTU

section GraverPrimitivity
variable {m n : Type*} [Fintype n]
private lemma intCast_mulVec_eq_zero_iff (A : Matrix m n ℤ) (x : n → ℤ) :
    A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (x j : ℝ)) = 0 ↔ x ∈ LinearMap.ker A.mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply, mulVec, dotProduct,
    map_apply]
  exact forall_congr' fun i ↦ by
    rw [show ∑ j, (A i j : ℝ) * (x j : ℝ) = ((∑ j, A i j * x j : ℤ) : ℝ) by push_cast; rfl,
      Int.cast_eq_zero]

private lemma exists_finite_rows_mulVec_eq_zero (A : Matrix m n ℝ) :
    ∃ (t : Set (n → ℝ)) (_ : Finite t) (a : t → m),
      ∀ x : n → ℝ, A *ᵥ x = 0 ↔ A.submatrix a id *ᵥ x = 0 := by
  obtain ⟨t, ht_sub, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range fun i : m ↦ A i)
  choose a ha using fun r : t ↦ ht_sub r.property
  refine ⟨t, hli.finite, a, fun x ↦ ⟨fun hx ↦ funext fun r ↦ ?_, fun hx ↦ ?_⟩⟩
  · simpa [mulVec, dotProduct] using congrFun hx (a r)
  · let φ : Module.Dual ℝ (n → ℝ) := ∑ j : n, x j • LinearMap.proj j
    have hdot : ∀ v : n → ℝ, φ v = v ⬝ᵥ x := fun v ↦ by simp [φ, dotProduct, mul_comm]
    have hle : Submodule.span ℝ (Set.range fun i : m ↦ A i) ≤ LinearMap.ker φ := by
      rw [← hspan, Submodule.span_le]; intro v hv
      have hr : φ (A (a ⟨v, hv⟩)) = 0 := by rw [hdot]; simpa [mulVec] using congrFun hx ⟨v, hv⟩
      have hav : A (a ⟨v, hv⟩) = v := ha ⟨v, hv⟩; rwa [hav] at hr
    ext i; simpa [hdot, mulVec] using LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨i, rfl⟩))

/-- No integer `k > 1` divides every coordinate of an element `g ∈ A.graverBasis`. -/
theorem not_dvd_graverBasis_of_one_lt {A : Matrix m n ℤ} {g : n → ℤ}
    (hg : g ∈ A.graverBasis) {k : ℤ} (hk : 1 < k) : ¬ ∀ j, k ∣ g j := by
  obtain ⟨hgK, hg0, hgMin⟩ := mem_graverBasis_iff.mp hg; intro hdvd
  let h : n → ℤ := fun j ↦ g j / k
  have hgh : g = k • h := funext fun j ↦ (Int.mul_ediv_cancel' (hdvd j)).symm
  have hhK : h ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    have hg_zero : (A *ᵥ g) i = 0 := congrFun (LinearMap.mem_ker.mp hgK) i
    rw [hgh, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hg_zero
    exact (mul_eq_zero.mp hg_zero).resolve_left (by omega)
  have hh0 : h ≠ 0 := fun heq ↦ hg0 (by simp [hgh, heq]); have hk_pos : 0 < k := by omega
  have hconf : ConformalLe h g := conformalLe_iff.mpr fun j ↦ by
    have hgj : g j = k * h j := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hgh j
    rw [hgj]
    exact ⟨by rw [show h j * (k * h j) = k * (h j * h j) by ring]
              exact mul_nonneg hk_pos.le (mul_self_nonneg (h j)),
      by rw [abs_mul, abs_of_pos hk_pos]; exact le_mul_of_one_le_left (abs_nonneg _) (by omega)⟩
  have hhg : h = g := hgMin h hhK hh0 hconf
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := by by_contra hall; push Not at hall; exact hg0 (funext hall)
  have h1 : g j₀ = k * h j₀ := by simpa using congrFun hgh j₀
  rw [hhg] at h1
  exact hj₀ ((mul_eq_zero.mp (show (k - 1) * g j₀ = 0 by linear_combination -h1)).resolve_left
    (by omega))

/-- Every element `g ∈ A.graverBasis` is primitive: `gcd_j |g j| = 1`. -/
theorem gcd_natAbs_eq_one_of_mem_graverBasis {A : Matrix m n ℤ} {g : n → ℤ}
    (hg : g ∈ A.graverBasis) : Finset.univ.gcd (fun j ↦ (g j).natAbs) = 1 := by
  obtain ⟨-, hg0, -⟩ := mem_graverBasis_iff.mp hg
  set d : ℕ := Finset.univ.gcd (fun j ↦ (g j).natAbs)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hg0 <| funext fun j ↦
    Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp hd0 j (Finset.mem_univ j))
  have hd_le : ¬ 1 < d := fun hlt ↦
    not_dvd_graverBasis_of_one_lt hg (k := (d : ℤ)) (by exact_mod_cast hlt) fun j ↦
      Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j))
  omega

/-- Positive real proportionality `(↑g) = t • (↑d)` (`t > 0`) for `g ∈ A.graverBasis` and
`d : n → ℤ` implies `d = (q : ℤ) • g` for some `q > 0`. -/
theorem eq_zsmul_of_mem_graverBasis_of_smul_eq {A : Matrix m n ℤ} {g d : n → ℤ} {t : ℝ}
    (hg : g ∈ A.graverBasis) (ht : 0 < t)
    (heq : (fun j ↦ (g j : ℝ)) = t • (fun j ↦ (d j : ℝ))) :
    ∃ q : ℕ, 0 < q ∧ d = (q : ℤ) • g := by
  obtain ⟨-, hg0, -⟩ := mem_graverBasis_iff.mp hg
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := by by_contra hall; push Not at hall; exact hg0 (funext hall)
  have hj₀R : (g j₀ : ℝ) = t * (d j₀ : ℝ) := congrFun heq j₀
  have hdj₀_ne : (d j₀ : ℝ) ≠ 0 := fun h0 ↦
    hj₀ (Int.cast_eq_zero.mp (by rw [h0, mul_zero] at hj₀R; exact hj₀R))
  let r : ℚ := (g j₀ : ℚ) / (d j₀ : ℚ)
  have hr_cast : (r : ℝ) = t := by push_cast [r]; rw [hj₀R, mul_div_cancel_right₀ _ hdj₀_ne]
  have hr_pos : 0 < r := by exact_mod_cast (hr_cast.symm ▸ ht : (0 : ℝ) < (r : ℝ))
  let a : ℕ := r.num.natAbs; let b : ℕ := r.den
  have ha_cast : (a : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
  have hrel : ∀ j : n, (b : ℤ) * g j = (a : ℤ) * d j := fun j ↦ by
    have hjR : (g j : ℝ) = (a : ℝ) / (b : ℝ) * (d j : ℝ) := by
      rw [← Int.cast_natCast, ha_cast, ← Rat.cast_def]; simpa [hr_cast] using congrFun heq j
    have hbR_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hmulR : (b : ℝ) * (g j : ℝ) = (a : ℝ) * (d j : ℝ) := by
      field_simp [hbR_ne] at hjR; linarith
    exact_mod_cast hmulR
  have ha_dvd : a ∣ Finset.univ.gcd (fun j ↦ (g j).natAbs) := Finset.dvd_gcd fun j _ ↦ by
    have hnat := congrArg Int.natAbs (hrel j)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    exact r.reduced.dvd_of_dvd_mul_left ⟨(d j).natAbs, hnat⟩
  rw [gcd_natAbs_eq_one_of_mem_graverBasis hg] at ha_dvd
  refine ⟨b, r.den_pos, funext fun j ↦ ?_⟩
  have hj := hrel j; rw [Nat.dvd_one.mp ha_dvd, Nat.cast_one, one_mul] at hj
  simpa [Pi.smul_apply, zsmul_eq_mul] using hj.symm

/-- Every Graver basis element of a totally unimodular integer matrix has entries in
`{-1, 0, 1}`. -/
theorem IsTotallyUnimodular.abs_le_one_of_mem_graverBasis {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {g : n → ℤ} (hg : g ∈ A.graverBasis) : ∀ j, |g j| ≤ 1 := by
  obtain ⟨hgK, hg0, hgMin⟩ := mem_graverBasis_iff.mp hg
  obtain ⟨t, hfin, a, hker_equiv⟩ := exists_finite_rows_mulVec_eq_zero (A.map (Int.cast : ℤ → ℝ))
  let A' : Matrix t n ℤ := A.submatrix a id; let M : ℕ := Finset.univ.sup (fun j ↦ (g j).natAbs)
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := by by_contra hall; push Not at hall; exact hg0 (funext hall)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast le_trans (Int.natAbs_pos.mpr hj₀)
      (Finset.le_sup (f := fun j ↦ (g j).natAbs) (Finset.mem_univ j₀))
  have hle_M : ∀ j : n, |(g j : ℝ)| ≤ (M : ℝ) := fun j ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Finset.le_sup (f := fun i ↦ (g i).natAbs) (Finset.mem_univ j)
  let ℓ : n → ℤ := fun j ↦ if g j < 0 then -1 else 0
  let u : n → ℤ := fun j ↦ if 0 < g j then 1 else 0
  let Q : Set (n → ℝ) := {x | (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
    (fun _ : t ↦ ((0 : ℤ) : ℝ)) ≤ A'.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
    A'.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun _ : t ↦ ((0 : ℤ) : ℝ))}
  have hhull : integerHull Q = Q := (hA.submatrix a id).integerHull_box_inter_eq ℓ u 0 0
  let y : n → ℝ := (M : ℝ)⁻¹ • (fun j ↦ (g j : ℝ))
  have hy_mem : y ∈ Q := by
    have hA'g : A'.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (g j : ℝ)) = 0 :=
      (hker_equiv _).mp ((intCast_mulVec_eq_zero_iff A g).mpr hgK)
    have hA'y : A'.map (Int.cast : ℤ → ℝ) *ᵥ y = 0 := by simp [y, mulVec_smul, hA'g]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun r ↦ by simpa using (congrFun hA'y r).ge,
      fun r ↦ by simpa using (congrFun hA'y r).le⟩
    · dsimp only [ℓ, y, Pi.smul_apply, smul_eq_mul]; split_ifs with hneg
      · rw [Int.cast_neg, Int.cast_one, ← neg_div_self hMR_pos.ne', div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hle_M j)) (inv_nonneg.mpr hMR_pos.le)
      · push Not at hneg; rw [Int.cast_zero]
        exact mul_nonneg (inv_nonneg.mpr hMR_pos.le) (by exact_mod_cast hneg)
    · dsimp only [u, y, Pi.smul_apply, smul_eq_mul]; split_ifs with hpos
      · rw [Int.cast_one, ← inv_mul_cancel₀ hMR_pos.ne']
        exact mul_le_mul_of_nonneg_left (le_of_abs_le (hle_M j)) (inv_nonneg.mpr hMR_pos.le)
      · push Not at hpos; rw [Int.cast_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hMR_pos.le) (by exact_mod_cast hpos)
  have hy_ne : y ≠ 0 := fun hy0 ↦
    (mul_eq_zero.mp (congrFun hy0 j₀)).elim (inv_ne_zero hMR_pos.ne')
      (fun h ↦ hj₀ (Int.cast_eq_zero.mp h))
  have hex_int : ∃ x ∈ Q ∩ intPoints n, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hy_ne (convexHull_min (fun x hx ↦ hall x hx) (convex_singleton 0)
      (by rw [← integerHull_def, hhull]; exact hy_mem))
  obtain ⟨x, ⟨hxQ, hxZ⟩, hx_ne⟩ := hex_int; rw [intPoints_def] at hxZ; obtain ⟨h, rfl⟩ := hxZ
  have hhK : h ∈ LinearMap.ker A.mulVecLin := by
    refine (intCast_mulVec_eq_zero_iff A h).mp ((hker_equiv _).mpr (funext fun r ↦ ?_))
    have h1 : (A'.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (h j : ℝ)) r ≤ ((0 : ℤ) : ℝ) := hxQ.2.2.2 r
    have h2 : ((0 : ℤ) : ℝ) ≤ (A'.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (h j : ℝ)) r := hxQ.2.2.1 r
    rw [Int.cast_zero] at h1 h2; exact le_antisymm h1 h2
  have hh_bounds : ∀ j, |h j| ≤ 1 ∧ (0 ≤ h j * g j ∧ |h j| ≤ |g j|) := fun j ↦ by
    have hlo : ℓ j ≤ h j := Int.cast_le.mp (hxQ.1 j)
    have hhi : h j ≤ u j := Int.cast_le.mp (hxQ.2.1 j); dsimp only [ℓ, u] at hlo hhi
    rcases lt_trichotomy (g j) 0 with hlt | heq0 | hgt
    · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte] at hlo hhi
      rw [abs_of_nonpos hhi, abs_of_neg hlt]
      exact ⟨by omega, mul_nonneg_of_nonpos_of_nonpos hhi hlt.le, by omega⟩
    · simp only [heq0, lt_irrefl, ↓reduceIte] at hlo hhi; simp [le_antisymm hhi hlo, heq0]
    · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte] at hlo hhi
      rw [abs_of_nonneg hlo, abs_of_pos hgt]
      exact ⟨by omega, mul_nonneg hlo hgt.le, by omega⟩
  have hhg : h = g := hgMin h hhK (fun hh ↦ hx_ne (by simp [hh]))
    (conformalLe_iff.mpr fun j ↦ (hh_bounds j).2)
  exact fun j ↦ hhg ▸ (hh_bounds j).1

/-- Unit-step (`λ = 1`) Graver optimality for separable convex objectives on
`A.feasibleSet b l u`. -/
theorem graverBasis_unit_step_isMinOn_separable_convex {A : Matrix m n ℤ} {b : m → ℤ}
    {l u : n → ℤ} {φ : n → ℝ → ℝ} (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) {x : n → ℤ}
    (hx : x ∈ A.feasibleSet b l u)
    (hloc : ∀ g ∈ A.graverBasis, x + g ∈ A.feasibleSet b l u →
      ∑ j, φ j (x j : ℝ) ≤ ∑ j, φ j ((x + g) j : ℝ)) :
    ∀ y ∈ A.feasibleSet b l u, ∑ j, φ j (x j : ℝ) ≤ ∑ j, φ j (y j : ℝ) := by
  refine isTestSet_iff_local_min_imp_global_min.mp
    (A.graverBasis_isTestSet_separable_convex b l u φ hφ) x hx fun g hg lam hlam hxlam ↦ ?_
  obtain ⟨hx_eq, hx_lo, hx_hi⟩ := mem_feasibleSet_iff.mp hx
  obtain ⟨-, hlam_lo, hlam_hi⟩ := mem_feasibleSet_iff.mp hxlam
  have hAg : A *ᵥ g = 0 := LinearMap.mem_ker.mp (A.graverBasis_subset_ker hg)
  have hxg_mem : x + g ∈ A.feasibleSet b l u := mem_feasibleSet_iff.mpr
    ⟨by rw [mulVec_add, hx_eq, hAg, add_zero], fun j ↦ by
      have h1 := hx_lo j
      have h2 : l j ≤ x j + (lam : ℤ) * g j := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlam_lo j
      change l j ≤ x j + g j; rcases le_total 0 (g j) with hgj | hgj
      · linarith
      · linarith [show (lam : ℤ) * g j ≤ g j by nlinarith], fun j ↦ by
      have h1 := hx_hi j
      have h2 : x j + (lam : ℤ) * g j ≤ u j := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlam_hi j
      change x j + g j ≤ u j; rcases le_total 0 (g j) with hgj | hgj
      · linarith [show g j ≤ (lam : ℤ) * g j by nlinarith]
      · linarith⟩
  have hnsmul : ∀ (k : ℕ) (j : n),
      (k : ℝ) * (φ j ((x j : ℝ) + (g j : ℝ)) - φ j (x j : ℝ)) ≤
        φ j ((x j : ℝ) + (k : ℝ) * (g j : ℝ)) - φ j (x j : ℝ) := by
    intro k j; induction k with
    | zero => simp
    | succ k ih =>
      have hsame : 0 ≤ (g j : ℝ) * ((k : ℝ) * (g j : ℝ)) := by
        rw [mul_left_comm]; exact mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg _)
      have hstep := convexOn_sub_le_sub_of_sameSign (x := (x j : ℝ)) (hφ j) hsame
      rw [Nat.cast_succ, add_mul, one_mul]
      rw [show (x j : ℝ) + (k : ℝ) * (g j : ℝ) + (g j : ℝ) =
        (x j : ℝ) + ((k : ℝ) + 1) * (g j : ℝ) by ring] at hstep; linarith
  have hcoord : ∀ j : n, (lam : ℝ) * (φ j ((x + g) j : ℝ) - φ j (x j : ℝ)) ≤
      φ j ((x + (lam : ℤ) • g) j : ℝ) - φ j (x j : ℝ) := fun j ↦ by
    have hj := hnsmul lam j
    have h1 : ((x + g) j : ℝ) = (x j : ℝ) + (g j : ℝ) := by simp
    have h2 : ((x + (lam : ℤ) • g) j : ℝ) = (x j : ℝ) + (lam : ℝ) * (g j : ℝ) := by simp
    rwa [← h1, ← h2] at hj
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linarith [mul_nonneg (Nat.cast_nonneg lam) (sub_nonneg.mpr (hloc g hg hxg_mem))]
end GraverPrimitivity
end Matrix

section PolyhedralEdges
/-- Two points `u, v` form an *edge* of `P : Set E` when `u, v ∈ Set.extremePoints ℝ P`, `u ≠ v`,
and `segment ℝ u v` is an extreme subset of `P`. -/
def IsPolyhedronEdge {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (u v : E) : Prop :=
  u ∈ Set.extremePoints ℝ P ∧ v ∈ Set.extremePoints ℝ P ∧ u ≠ v ∧ IsExtreme ℝ P (segment ℝ u v)

lemma isPolyhedronEdge_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (u v : E) :
    IsPolyhedronEdge P u v = (u ∈ Set.extremePoints ℝ P ∧ v ∈ Set.extremePoints ℝ P ∧ u ≠ v ∧
      IsExtreme ℝ P (segment ℝ u v)) := rfl

@[simp, grind =]
lemma isPolyhedronEdge_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {u v : E} :
    IsPolyhedronEdge P u v ↔ u ∈ Set.extremePoints ℝ P ∧ v ∈ Set.extremePoints ℝ P ∧ u ≠ v ∧
      IsExtreme ℝ P (segment ℝ u v) := Iff.rfl

/-- Symmetry of `IsPolyhedronEdge` in its two endpoints. -/
theorem IsPolyhedronEdge.symm {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {u v : E}
    (h : IsPolyhedronEdge P u v) : IsPolyhedronEdge P v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, segment_symm ℝ u v ▸ h.2.2.2⟩

/-- `(u, v)` is an edge of `P` if and only if `(v, u)` is an edge of `P`. -/
theorem isPolyhedronEdge_comm {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {u v : E} :
    IsPolyhedronEdge P u v ↔ IsPolyhedronEdge P v u :=
  ⟨IsPolyhedronEdge.symm, IsPolyhedronEdge.symm⟩
end PolyhedralEdges

namespace Matrix
section PolyhedraAndUnimodular
/-- The standard-form polyhedron `{x : n → ℝ | A *ᵥ x = b ∧ 0 ≤ x}`. -/
def standardPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x = b ∧ 0 ≤ x}

lemma standardPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    A.standardPolyhedron b = {x | A *ᵥ x = b ∧ 0 ≤ x} := rfl

@[simp, grind =]
lemma mem_standardPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} : x ∈ A.standardPolyhedron b ↔ A *ᵥ x = b ∧ 0 ≤ x := Iff.rfl

/-- Every standard-form polyhedron `A.standardPolyhedron b` is convex. -/
theorem convex_standardPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (A.standardPolyhedron b) := fun _ hx _ hy α β hα hβ hαβ ↦
  ⟨by rw [mulVec_add, mulVec_smul, mulVec_smul, hx.1, hy.1, ← add_smul, hαβ, one_smul],
    add_nonneg (smul_nonneg hα hx.2) (smul_nonneg hβ hy.2)⟩

private lemma standardPolyhedron_eq_halfspacePolyhedron {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) : A.standardPolyhedron b =
      (fromRows (fromRows A (-A)) (-(1 : Matrix n n ℝ))).halfspacePolyhedron
        (Sum.elim (Sum.elim b (-b)) 0) := by
  ext x; rw [mem_standardPolyhedron_iff, mem_halfspacePolyhedron_iff]
  have hstack : ∀ r : (m ⊕ m) ⊕ n, (fromRows (fromRows A (-A)) (-(1 : Matrix n n ℝ)) *ᵥ x) r =
      match r with
      | Sum.inl (Sum.inl i) => (A *ᵥ x) i
      | Sum.inl (Sum.inr i) => -(A *ᵥ x) i
      | Sum.inr j => -x j := fun r ↦ by
    rcases r with (i | i) | j
    · rfl
    · simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct, Matrix.one_apply, apply_ite]
  simp only [Pi.le_def, Sum.forall, hstack, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Pi.zero_apply, neg_le_neg_iff, neg_nonpos, funext_iff]
  exact ⟨fun ⟨heq, hnn⟩ ↦ ⟨⟨fun i ↦ (heq i).le, fun i ↦ (heq i).ge⟩, hnn⟩,
    fun ⟨⟨hle, hge⟩, hnn⟩ ↦ ⟨fun i ↦ le_antisymm (hle i) (hge i), hnn⟩⟩

/-- The equality-and-box polyhedron `{x : n → ℝ | A *ᵥ x = b ∧ ℓ ≤ x ∧ x ≤ u}`. -/
def eqBoxPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ℓ u : n → ℝ) :
    Set (n → ℝ) := {x | A *ᵥ x = b ∧ ℓ ≤ x ∧ x ≤ u}

lemma eqBoxPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) : A.eqBoxPolyhedron b ℓ u = {x | A *ᵥ x = b ∧ ℓ ≤ x ∧ x ≤ u} := rfl

@[simp, grind =]
lemma mem_eqBoxPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} : x ∈ A.eqBoxPolyhedron b ℓ u ↔ A *ᵥ x = b ∧ ℓ ≤ x ∧ x ≤ u := Iff.rfl

/-- Every equality-and-box polyhedron `A.eqBoxPolyhedron b ℓ u` is convex. -/
theorem convex_eqBoxPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) : Convex ℝ (A.eqBoxPolyhedron b ℓ u) := fun _ hx _ hy α β hα hβ hαβ ↦
  ⟨by rw [mulVec_add, mulVec_smul, mulVec_smul, hx.1, hy.1, ← add_smul, hαβ, one_smul],
    (convex_Icc ℓ u hx.2 hy.2 hα hβ hαβ).1, (convex_Icc ℓ u hx.2 hy.2 hα hβ hαβ).2⟩

/-- If distinct integer points `u, v` in `(A.map Int.cast).eqBoxPolyhedron b ℓ w` span an extreme
segment, then `u - v` is a positive integer multiple of an element of `A.graverBasis`. -/
theorem exists_graverBasis_zsmul_of_isExtreme_segment_eqBoxPolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℝ} {ℓ w : n → ℝ} {u v : n → ℤ}
    (hu : (fun j ↦ (u j : ℝ)) ∈ (A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron b ℓ w)
    (hv : (fun j ↦ (v j : ℝ)) ∈ (A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron b ℓ w) (hne : u ≠ v)
    (hext : IsExtreme ℝ ((A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron b ℓ w)
      (segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ)))) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ u - v = (q : ℤ) • g := by
  let A_ℝ := A.map (Int.cast : ℤ → ℝ)
  have hd_ker : u - v ∈ LinearMap.ker A.mulVecLin := (intCast_mulVec_eq_zero_iff A (u - v)).mp <| by
    rw [show (fun j ↦ ((u - v) j : ℝ)) = (fun j ↦ (u j : ℝ)) - fun j ↦ (v j : ℝ) by ext j; simp,
      mulVec_sub, hu.1, hv.1, sub_self]
  obtain ⟨r, g_fam, _, _, hg_grav, hg_conf, _, hd_sum⟩ := exists_conformal_graver_sum A hd_ker
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; exact hne (sub_eq_zero.mp (by simpa using hd_sum))
  let g : n → ℤ := g_fam ⟨0, hr_pos⟩; have hg : g ∈ A.graverBasis := hg_grav ⟨0, hr_pos⟩
  have hconf : ConformalLe g (u - v) := hg_conf ⟨0, hr_pos⟩
  have hstep_mem : ∀ d : n → ℤ, d ∈ LinearMap.ker A.mulVecLin → ConformalLe d (u - v) →
      (fun j ↦ ((v + d) j : ℝ)) ∈ A_ℝ.eqBoxPolyhedron b ℓ w := fun d hdK hdC ↦ by
    have hAd : A_ℝ *ᵥ (fun j ↦ (d j : ℝ)) = 0 := (intCast_mulVec_eq_zero_iff A d).mpr hdK
    refine ⟨by rw [show (fun j ↦ ((v + d) j : ℝ)) = (fun j ↦ (v j : ℝ)) + fun j ↦ (d j : ℝ) by
        ext j; simp, mulVec_add, hv.1, hAd, add_zero], fun j ↦ ?_, fun j ↦ ?_⟩
    · have hloZ := hdC.min_zero_le j; have hu_lo := hu.2.1 j; have hv_lo := hv.2.1 j
      simp only [Pi.sub_apply] at hloZ; dsimp only [Pi.add_apply]
      rcases le_total (v j) (u j) with hle | hle
      · rw [min_eq_left (sub_nonneg.mpr hle)] at hloZ
        linarith [show (v j : ℝ) ≤ ((v j + d j : ℤ) : ℝ) by exact_mod_cast (by omega : v j ≤ _)]
      · rw [min_eq_right (sub_nonpos.mpr hle)] at hloZ
        linarith [show (u j : ℝ) ≤ ((v j + d j : ℤ) : ℝ) by exact_mod_cast (by omega : u j ≤ _)]
    · have hhiZ := hdC.le_max_zero j; have hu_hi := hu.2.2 j; have hv_hi := hv.2.2 j
      simp only [Pi.sub_apply] at hhiZ; dsimp only [Pi.add_apply]
      rcases le_total (v j) (u j) with hle | hle
      · rw [max_eq_right (sub_nonneg.mpr hle)] at hhiZ
        linarith [show ((v j + d j : ℤ) : ℝ) ≤ (u j : ℝ) by exact_mod_cast (by omega : _ ≤ u j)]
      · rw [max_eq_left (sub_nonpos.mpr hle)] at hhiZ
        linarith [show ((v j + d j : ℤ) : ℝ) ≤ (v j : ℝ) by exact_mod_cast (by omega : _ ≤ v j)]
  let x₁ : n → ℝ := fun j ↦ ((v + g) j : ℝ); let x₂ : n → ℝ := fun j ↦ ((u - g) j : ℝ)
  have hx₁_mem : x₁ ∈ A_ℝ.eqBoxPolyhedron b ℓ w := hstep_mem g (A.graverBasis_subset_ker hg) hconf
  have hx₂_mem : x₂ ∈ A_ℝ.eqBoxPolyhedron b ℓ w := by
    rw [show x₂ = fun j ↦ ((v + (u - v - g)) j : ℝ) by ext j; simp [x₂]; ring]
    exact hstep_mem (u - v - g)
      ((LinearMap.ker A.mulVecLin).sub_mem hd_ker (A.graverBasis_subset_ker hg))
      hconf.sub_conformalLe
  let mid : n → ℝ := (2⁻¹ : ℝ) • (fun j ↦ (u j : ℝ)) + (2⁻¹ : ℝ) • (fun j ↦ (v j : ℝ))
  have hmid_seg : mid ∈ segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ)) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_open : mid ∈ openSegment ℝ x₁ x₂ := ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num,
    by ext j; simp only [mid, x₁, x₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_sub]; ring⟩
  obtain ⟨t, s, ht_nn, _, hts, hx₁_comb⟩ :=
    hext.left_mem_of_mem_openSegment hx₁_mem hx₂_mem hmid_seg hmid_open
  have hg_prop : (fun j ↦ (g j : ℝ)) = t • (fun j ↦ ((u - v) j : ℝ)) := funext fun j ↦ by
    have hj := congrFun hx₁_comb j
    simp only [x₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_sub] at hj ⊢; linear_combination -hj + (v j : ℝ) * hts
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nn fun ht0 ↦ (mem_graverBasis_iff.mp hg).2.1 <|
    funext fun j ↦ by
      have hj := congrFun hg_prop j; rw [← ht0, zero_smul, Pi.zero_apply] at hj
      exact Int.cast_eq_zero.mp hj
  obtain ⟨q, hq_pos, hq_eq⟩ := eq_zsmul_of_mem_graverBasis_of_smul_eq hg ht_pos hg_prop
  exact ⟨g, hg, q, hq_pos, hq_eq⟩

/-- If distinct integer points `u, v` in `(A.map Int.cast).standardPolyhedron b` span an extreme
segment, then `u - v` is a positive integer multiple of an element of `A.graverBasis`. -/
theorem exists_graverBasis_zsmul_of_isExtreme_segment_standardPolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℝ} {u v : n → ℤ}
    (hu : (fun j ↦ (u j : ℝ)) ∈ (A.map (Int.cast : ℤ → ℝ)).standardPolyhedron b)
    (hv : (fun j ↦ (v j : ℝ)) ∈ (A.map (Int.cast : ℤ → ℝ)).standardPolyhedron b) (hne : u ≠ v)
    (hext : IsExtreme ℝ ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron b)
      (segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ)))) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ u - v = (q : ℤ) • g := by
  let w : n → ℝ := fun j ↦ max (u j : ℝ) (v j : ℝ)
  let B : Set (n → ℝ) := (A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron b 0 w
  have huB : (fun j ↦ (u j : ℝ)) ∈ B := ⟨hu.1, hu.2, fun j ↦ le_max_left _ _⟩
  have hvB : (fun j ↦ (v j : ℝ)) ∈ B := ⟨hv.1, hv.2, fun j ↦ le_max_right _ _⟩
  exact exists_graverBasis_zsmul_of_isExtreme_segment_eqBoxPolyhedron huB hvB hne
    (hext.mono (fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
      ((convex_eqBoxPolyhedron _ b 0 w).segment_subset huB hvB))

/-- An integer matrix `A : Matrix m n ℤ` over a finite row type `m` is *unimodular* when its rows
are linearly independent over `ℝ` and every `m × m` minor lies in `{-1, 0, 1}`. -/
def IsUnimodular {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℤ) : Prop :=
  LinearIndependent ℝ (fun i : m ↦ A.map (Int.cast : ℤ → ℝ) i) ∧
    ∀ g : m → n, (A.submatrix id g).det ∈ Set.range SignType.cast

lemma isUnimodular_def {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℤ) :
    A.IsUnimodular = (LinearIndependent ℝ (fun i : m ↦ A.map (Int.cast : ℤ → ℝ) i) ∧
      ∀ g : m → n, (A.submatrix id g).det ∈ Set.range SignType.cast) := rfl

@[simp, grind =]
lemma isUnimodular_iff {m n : Type*} [Fintype m] [DecidableEq m] {A : Matrix m n ℤ} :
    A.IsUnimodular ↔ LinearIndependent ℝ (fun i : m ↦ A.map (Int.cast : ℤ → ℝ) i) ∧
      ∀ g : m → n, (A.submatrix id g).det ∈ Set.range SignType.cast := Iff.rfl

/-- Every totally unimodular integer matrix with `ℝ`-linearly independent rows is unimodular. -/
theorem IsTotallyUnimodular.isUnimodular_of_linearIndependent {m n : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular)
    (hli : LinearIndependent ℝ (fun i : m ↦ A.map (Int.cast : ℤ → ℝ) i)) : A.IsUnimodular :=
  ⟨hli, fun g ↦ (isTotallyUnimodular_iff_fintype A).mp hA m id g⟩

private lemma exists_finite_rows_affine_eq {m n : Type*} [Fintype n] (A : Matrix m n ℤ)
    (b : m → ℤ) {x₀ : n → ℝ} (hx₀ : A.map (Int.cast : ℤ → ℝ) *ᵥ x₀ = fun i ↦ (b i : ℝ)) :
    ∃ (t : Set (n → ℝ)) (_ : Finite t) (a : t → m),
      ∀ x : n → ℝ, A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) ↔
        (A.submatrix a id).map (Int.cast : ℤ → ℝ) *ᵥ x = fun r ↦ (b (a r) : ℝ) := by
  let A_ℝ := A.map (Int.cast : ℤ → ℝ)
  obtain ⟨t, hfin, a, hker_equiv⟩ := exists_finite_rows_mulVec_eq_zero A_ℝ
  refine ⟨t, hfin, a, fun x ↦ ?_⟩
  have h1 : A_ℝ *ᵥ x = (fun i ↦ (b i : ℝ)) ↔ A_ℝ *ᵥ (x - x₀) = 0 := by
    rw [mulVec_sub, hx₀, sub_eq_zero]
  have h2 : (A.submatrix a id).map (Int.cast : ℤ → ℝ) *ᵥ x = (fun r ↦ (b (a r) : ℝ)) ↔
      A_ℝ.submatrix a id *ᵥ (x - x₀) = 0 := by
    have hx₀' : A_ℝ.submatrix a id *ᵥ x₀ = fun r ↦ (b (a r) : ℝ) :=
      funext fun r ↦ by simpa [A_ℝ, mulVec, dotProduct] using congrFun hx₀ (a r)
    rw [show (A.submatrix a id).map (Int.cast : ℤ → ℝ) = A_ℝ.submatrix a id from rfl,
      mulVec_sub, hx₀', sub_eq_zero]
  exact h1.trans ((hker_equiv (x - x₀)).trans h2.symm)

private lemma lift_int_edge_graver {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {P : Set (n → ℝ)}
    {x y : n → ℝ} (hext_int : Set.extremePoints ℝ P ⊆ intPoints n) (hedge : IsPolyhedronEdge P x y)
    (hseg_graver : ∀ u v : n → ℤ, (fun j ↦ (u j : ℝ)) ∈ P → (fun j ↦ (v j : ℝ)) ∈ P → u ≠ v →
      IsExtreme ℝ P (segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ))) →
        ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ u - v = (q : ℤ) • g) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) := by
  obtain ⟨hx_ext, hy_ext, hxy_ne, hseg_ext⟩ := isPolyhedronEdge_iff.mp hedge
  have hxZ := hext_int hx_ext; have hyZ := hext_int hy_ext
  rw [intPoints_def] at hxZ hyZ; obtain ⟨u, rfl⟩ := hxZ; obtain ⟨v, rfl⟩ := hyZ
  obtain ⟨g, hg, q, hq_pos, huv_eq⟩ := hseg_graver u v (extremePoints_subset hx_ext)
    (extremePoints_subset hy_ext) (fun h ↦ hxy_ne (by rw [h])) hseg_ext
  refine ⟨g, hg, q, hq_pos, funext fun j ↦ ?_⟩
  have hj := congrFun huv_eq j
  simp only [AddMonoidHom.compLeft_apply, Int.coe_castAddHom, Function.comp_apply, Pi.sub_apply,
    Pi.smul_apply, zsmul_eq_mul] at hj ⊢
  exact_mod_cast hj

namespace IsUnimodular
/-- **Veinott–Dantzig extreme-point integrality theorem.** For unimodular `A : Matrix m n ℤ` and
`b : m → ℤ`, every extreme point of `(A.map Int.cast).standardPolyhedron ↑b` lies in
`intPoints n`. -/
theorem extremePoints_standardPolyhedron_subset_intPoints {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsUnimodular) (b : m → ℤ) :
    Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) ⊆ intPoints n := by
  intro x hx; classical
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  have hx_eq : A_ℝ *ᵥ x = fun i ↦ (b i : ℝ) := hx.1.1
  have hker_supp : ∀ w : n → ℝ, A_ℝ *ᵥ w = 0 → (∀ j : n, x j = 0 → w j = 0) → w = 0 := by
    rw [standardPolyhedron_eq_halfspacePolyhedron] at hx
    obtain ⟨-, hact⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp hx
    refine fun w hw hsupp ↦ hact w fun r hr ↦ ?_
    rcases r with (i | i) | j
    · exact congrFun hw i
    · simpa [A_ℝ, mulVec, dotProduct] using congrArg Neg.neg (congrFun hw i)
    · have hxj0 : x j = 0 := by simpa [mulVec, dotProduct, Matrix.one_apply, apply_ite] using hr
      simpa [mulVec, dotProduct, Matrix.one_apply, apply_ite] using hsupp j hxj0
  let col : n → (m → ℝ) := fun j i ↦ A_ℝ i j; let S : Set n := {j : n | x j ≠ 0}
  have hs_li : LinearIndepOn ℝ col S := linearIndepOn_iff'.mpr fun t c ht hc_sum ↦ by
    have hw0 : (fun j : n ↦ if j ∈ t then c j else 0) = 0 := by
      refine hker_supp _ (funext fun i ↦ ?_) fun j hj0 ↦ ?_
      · have hi := congrFun hc_sum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Pi.zero_apply] at hi
        simp only [mulVec, dotProduct, mul_ite, mul_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Pi.zero_apply]
        exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hi
      · simp only [ite_eq_right_iff]; exact fun hjt ↦ False.elim (ht hjt hj0)
    exact fun j hjt ↦ by simpa [hjt] using congrFun hw0 j
  have hcol_span : Submodule.span ℝ (Set.range col) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let u : m → ℝ := fun i ↦ φ (Pi.single i 1)
    have hdot : ∀ v : m → ℝ, u ⬝ᵥ v = φ v := fun v ↦ by
      conv_rhs => rw [pi_eq_sum_univ' v]
      simp [dotProduct, u, mul_comm]
    have hu_row : ∑ i : m, u i • A_ℝ i = 0 := funext fun j ↦ by
      have hφ0 : φ (col j) = 0 := (Submodule.mem_bot ℝ).mp
        (hφ_bot ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩))
      rw [← hdot (col j)] at hφ0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, col] using hφ0
    have hu0 : u = 0 := funext fun i ↦ Fintype.linearIndependent_iff.mp hA.1 u hu_row i
    exact hφ_ne (LinearMap.ext fun v ↦ by rw [LinearMap.zero_apply, ← hdot v, hu0, zero_dotProduct])
  obtain ⟨J, -, hSJ, hspan_univ, hli_J⟩ := exists_linearIndepOn_extension hs_li (Set.subset_univ S)
  have hspan_J : Submodule.span ℝ (Set.range fun j : J ↦ col j.val) = ⊤ := by
    rw [← Set.image_eq_range]; apply top_unique; rw [← hcol_span, ← Set.image_univ]
    exact Submodule.span_le.mpr hspan_univ
  let b_J : Module.Basis J ℝ (m → ℝ) :=
    Module.Basis.mk (show LinearIndependent ℝ fun j : J ↦ col j.val from hli_J) hspan_J.ge
  let e : m ≃ J := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ m), Module.finrank_eq_card_basis b_J]
  let b_m : Module.Basis m ℝ (m → ℝ) := b_J.reindex e.symm; let g : m → n := fun k ↦ (e k).val
  have hb_m_apply : ∀ k : m, b_m k = col (g k) := fun k ↦ by simp [b_m, b_J, g]
  let B : Matrix m m ℤ := A.submatrix id g; let B_ℝ : Matrix m m ℝ := B.map (Int.cast : ℤ → ℝ)
  let C : Matrix m m ℝ := of fun k i ↦ b_m.repr (Pi.single i 1) k
  have hBC : B_ℝ * C = 1 := Matrix.ext fun r i ↦ by
    have hsum := congrFun (b_m.sum_repr (Pi.single i 1)) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_m_apply, col, Pi.single_apply]
      at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [B_ℝ, B, A_ℝ, C, of_apply, map_apply, submatrix_apply, id_eq, mul_comm] using hsum
  have hdet_real : B_ℝ.det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  have hdet_ne : B.det ≠ 0 := fun hdet0 ↦ one_ne_zero <| by
    have h1 : (1 : ℝ) = B_ℝ.det * C.det := by rw [← det_one (n := m), ← hBC, det_mul]
    rwa [hdet_real, hdet0, Int.cast_zero, zero_mul] at h1
  obtain ⟨s, hs⟩ := hA.2 g
  have hdet_sq : B.det * B.det = 1 := by
    change (s : ℤ) = B.det at hs; rw [← hs]; cases s with
    | zero => exact False.elim (hdet_ne hs.symm) | pos => rfl | neg => rfl
  let y_B : m → ℤ := B.det • (B.adjugate *ᵥ b)
  have hBy : B *ᵥ y_B = b := by
    dsimp only [y_B]; rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      smul_smul, hdet_sq, one_smul]
  let x_B : m → ℝ := fun k ↦ x (g k)
  have hx_out : ∀ j : n, j ∉ J → x j = 0 := fun j hj ↦ by by_contra hne; exact hj (hSJ hne)
  have hBx_eq : B_ℝ *ᵥ x_B = fun i ↦ (b i : ℝ) := funext fun i ↦ by
    rw [← congrFun hx_eq i]
    simp only [B_ℝ, B, x_B, g, mulVec, dotProduct, map_apply, submatrix_apply, id_eq]
    rw [Equiv.sum_comp e (fun j : J ↦ (A i j.val : ℝ) * x j.val),
      ← Finset.sum_subtype J.toFinset (fun _ ↦ Set.mem_toFinset) (fun j ↦ (A i j : ℝ) * x j)]
    exact Finset.sum_subset (Finset.subset_univ J.toFinset) fun j _ hj ↦ by
      rw [hx_out j (by simpa using hj), mul_zero]
  have hB_eq : B_ℝ *ᵥ x_B = B_ℝ *ᵥ (fun k ↦ (y_B k : ℝ)) := by
    rw [hBx_eq]; ext i; rw [← congrFun hBy i]; simp [B_ℝ, mulVec, dotProduct]
  have hx_B_eq : x_B = fun k ↦ (y_B k : ℝ) := by
    have hmul := congrArg (B_ℝ.adjugate *ᵥ ·) hB_eq
    rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_mulVec, one_mulVec,
      one_mulVec] at hmul
    exact (smul_right_injective (m → ℝ) (hdet_real ▸ Int.cast_ne_zero.mpr hdet_ne)) hmul
  let z : n → ℤ := fun j ↦ if hj : j ∈ J then y_B (e.symm ⟨j, hj⟩) else 0
  have hx_z : x = fun j ↦ (z j : ℝ) := funext fun j ↦ by
    by_cases hj : j ∈ J
    · have hxk := congrFun hx_B_eq (e.symm ⟨j, hj⟩); dsimp only [x_B] at hxk
      rw [show g (e.symm ⟨j, hj⟩) = j by simp [g]] at hxk; simp [z, hj, hxk]
    · simp [z, hj, hx_out j hj]
  exact hx_z ▸ intCast_mem_intPoints z

/-- Every edge of a unimodular standard-form polyhedron `(A.map Int.cast).standardPolyhedron ↑b`
is a positive integer multiple of an element of `A.graverBasis`. -/
theorem exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsUnimodular) {b : m → ℤ}
    {x y : n → ℝ} (hedge : IsPolyhedronEdge
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) x y) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) :=
  lift_int_edge_graver (hA.extremePoints_standardPolyhedron_subset_intPoints b) hedge
    fun _ _ ↦ exists_graverBasis_zsmul_of_isExtreme_segment_standardPolyhedron
end IsUnimodular

namespace IsTotallyUnimodular
/-- Every extreme point of a totally unimodular standard-form polyhedron
`(A.map Int.cast).standardPolyhedron ↑b` belongs to `intPoints n`. -/
theorem extremePoints_standardPolyhedron_subset_intPoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) ⊆ intPoints n := by
  classical
  let A_ℝ := A.map (Int.cast : ℤ → ℝ); let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  by_cases hne : (A_ℝ.standardPolyhedron b_ℝ).Nonempty
  · obtain ⟨x₀, hx₀, -⟩ := hne
    obtain ⟨t, hfin, a, haff⟩ := exists_finite_rows_affine_eq A b hx₀
    let A' : Matrix t n ℤ := A.submatrix a id; let b' : t → ℤ := fun k ↦ b (a k)
    have hstd_eq : A_ℝ.standardPolyhedron b_ℝ =
        (A'.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun k ↦ (b' k : ℝ)) := by
      ext x; rw [mem_standardPolyhedron_iff, mem_standardPolyhedron_iff]
      exact and_congr_left' (haff x)
    have hmap_eq : fromRows (fromRows (A'.map (Int.cast : ℤ → ℝ)) (-(A'.map (Int.cast : ℤ → ℝ))))
        (-(1 : Matrix n n ℝ)) =
        (fromRows (fromRows A' (-A')) (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ) := by
      ext r j; rcases r with (k | k) | i <;> simp [Matrix.one_apply, apply_ite]
    have hrhs_eq : Sum.elim (Sum.elim (fun k ↦ (b' k : ℝ)) (-(fun k ↦ (b' k : ℝ)))) (0 : n → ℝ) =
        fun r ↦ ((Sum.elim (Sum.elim b' (-b')) 0 r : ℤ) : ℝ) := by
      ext r; rcases r with (k | k) | i <;> simp
    rw [hstd_eq, standardPolyhedron_eq_halfspacePolyhedron, hmap_eq, hrhs_eq]
    exact (hA.submatrix a id).fromRows_neg_self.fromRows_neg_one
      |>.extremePoints_halfspacePolyhedron_subset_intPoints _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, extremePoints_empty]; exact Set.empty_subset _

/-- Every extreme point of a totally unimodular equality-and-box polyhedron
`(A.map Int.cast).eqBoxPolyhedron ↑b ↑ℓ ↑u` belongs to `intPoints n`. -/
theorem extremePoints_eqBoxPolyhedron_subset_intPoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ) (ℓ u : n → ℤ) :
    Set.extremePoints ℝ ((A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron
      (fun i ↦ (b i : ℝ)) (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) ⊆ intPoints n := by
  let A_ℝ := A.map (Int.cast : ℤ → ℝ); let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  let ℓ_ℝ : n → ℝ := fun j ↦ (ℓ j : ℝ); let u_ℝ : n → ℝ := fun j ↦ (u j : ℝ)
  by_cases hne : (A_ℝ.eqBoxPolyhedron b_ℝ ℓ_ℝ u_ℝ).Nonempty
  · obtain ⟨x₀, hx₀, -, -⟩ := hne
    obtain ⟨t, hfin, a, haff⟩ := exists_finite_rows_affine_eq A b hx₀
    let A' : Matrix t n ℤ := A.submatrix a id; let b' : t → ℤ := fun k ↦ b (a k)
    have hpoly_eq : A_ℝ.eqBoxPolyhedron b_ℝ ℓ_ℝ u_ℝ = {x : n → ℝ | ℓ_ℝ ≤ x ∧ x ≤ u_ℝ ∧
        (fun k ↦ (b' k : ℝ)) ≤ A'.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A'.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun k ↦ (b' k : ℝ))} := by
      ext x; rw [mem_eqBoxPolyhedron_iff, Set.mem_ofPred_eq, haff x, ← le_antisymm_iff]; tauto
    rw [hpoly_eq]; exact (hA.submatrix a id).extremePoints_box_inter_subset_intPoints ℓ u b' b'
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, extremePoints_empty]; exact Set.empty_subset _

/-- Every edge of a totally unimodular standard-form polyhedron
`(A.map Int.cast).standardPolyhedron ↑b` is a positive integer multiple of a Graver element. -/
theorem exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) {b : m → ℤ} {x y : n → ℝ}
    (hedge : IsPolyhedronEdge
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) x y) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) :=
  lift_int_edge_graver (hA.extremePoints_standardPolyhedron_subset_intPoints b) hedge
    fun _ _ ↦ exists_graverBasis_zsmul_of_isExtreme_segment_standardPolyhedron

/-- Every edge of a totally unimodular equality-and-box polyhedron
`(A.map Int.cast).eqBoxPolyhedron ↑b ↑ℓ ↑u` is a positive integer multiple of a Graver element. -/
theorem exists_graverBasis_zsmul_of_isPolyhedronEdge_eqBoxPolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) {b : m → ℤ} {ℓ u : n → ℤ} {x y : n → ℝ}
    (hedge : IsPolyhedronEdge ((A.map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron
      (fun i ↦ (b i : ℝ)) (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) x y) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) :=
  lift_int_edge_graver (hA.extremePoints_eqBoxPolyhedron_subset_intPoints b ℓ u) hedge
    fun _ _ ↦ exists_graverBasis_zsmul_of_isExtreme_segment_eqBoxPolyhedron
end IsTotallyUnimodular
end PolyhedraAndUnimodular
end Matrix

section SupermodularityAndRounding
private lemma convexOn_le_of_mem_segment {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) {a b z : ℝ}
    (hz : z ∈ segment ℝ a b) (hab : h a ≤ h b) : h z ≤ h b := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  have hconv := hh.2 (Set.mem_univ a) (Set.mem_univ b) hα hβ hαβ
  simp only [smul_eq_mul] at hconv ⊢
  calc h (α * a + β * b) ≤ α * h a + β * h b := hconv
    _ ≤ α * h b + β * h b := add_le_add_left (mul_le_mul_of_nonneg_left hab hα) _
    _ = h b := by rw [← add_mul, hαβ, one_mul]

/-- Discrete conformal interval dominance from a box minimizer `x₀ ∈ Set.Icc l u`. -/
theorem convexOn_int_le_of_min_on_Icc {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {l u x₀ xStar y : ℤ} (hx₀ : x₀ ∈ Set.Icc l u) (hxStar : xStar ∈ Set.Icc l u)
    (hmin : ∀ z ∈ Set.Icc l u, h (x₀ : ℝ) ≤ h (z : ℝ))
    (hconf : 0 ≤ (y - x₀) * (xStar - x₀) ∧ |y - x₀| ≤ |xStar - x₀|) :
    y ∈ Set.Icc l u ∧ h (y : ℝ) ≤ h (xStar : ℝ) := by
  have hcf : ConformalLe (fun _ : Unit ↦ y - x₀) (fun _ : Unit ↦ xStar - x₀) :=
    conformalLe_iff.mpr fun _ ↦ hconf
  have hlo := hcf.min_zero_le (); have hhi := hcf.le_max_zero ()
  obtain ⟨hl0, hu0⟩ := hx₀; obtain ⟨hlS, huS⟩ := hxStar
  rcases le_total x₀ xStar with hle | hge
  · rw [min_eq_left (sub_nonneg.mpr hle)] at hlo; rw [max_eq_right (sub_nonneg.mpr hle)] at hhi
    refine ⟨⟨by omega, by omega⟩, convexOn_le_of_mem_segment hh ?_ (hmin xStar ⟨hlS, huS⟩)⟩
    rw [segment_eq_Icc (by exact_mod_cast hle)]
    exact ⟨by exact_mod_cast (show x₀ ≤ y by omega), by exact_mod_cast (show y ≤ xStar by omega)⟩
  · rw [min_eq_right (sub_nonpos.mpr hge)] at hlo; rw [max_eq_left (sub_nonpos.mpr hge)] at hhi
    refine ⟨⟨by omega, by omega⟩, convexOn_le_of_mem_segment hh ?_ (hmin xStar ⟨hlS, huS⟩)⟩
    rw [segment_symm, segment_eq_Icc (by exact_mod_cast hge)]
    exact ⟨by exact_mod_cast (show xStar ≤ y by omega), by exact_mod_cast (show y ≤ x₀ by omega)⟩

/-- **Monotone conformal Graver trajectory theorem (De Loera–Hemmecke–Köppe).** On any subset
`F ⊆ A.feasibleSet b l u` closed under conformal intervals between `x₀` and a separable-convex
minimizer `xStar`, there exists a conformal Graver trajectory in `F` from `x₀` to `xStar` with
antitone objective values. -/
theorem Matrix.exists_monotone_conformal_graver_trajectory {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℤ} {l u : n → ℤ} {φ : n → ℝ → ℝ}
    (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) {F : Set (n → ℤ)}
    (hF_sub : F ⊆ A.feasibleSet b l u) {x₀ xStar : n → ℤ} (hx₀ : x₀ ∈ F) (hxStar : xStar ∈ F)
    (hF_conf : ∀ y ∈ A.feasibleSet b l u, ConformalLe (y - x₀) (xStar - x₀) → y ∈ F)
    (hOpt : ∀ y ∈ F, ∑ j, φ j (xStar j : ℝ) ≤ ∑ j, φ j (y j : ℝ)) :
    ∃ (r : ℕ) (g : Fin r → n → ℤ) (α : Fin r → ℕ) (seq : Fin (r + 1) → n → ℤ),
      seq 0 = x₀ ∧ seq (Fin.last r) = xStar ∧
      (∀ k : Fin r, g k ∈ A.graverBasis ∧ 0 < α k ∧ ConformalLe (g k) (xStar - x₀) ∧
        seq k.succ = seq k.castSucc + (α k : ℤ) • g k) ∧
      (∀ k : Fin (r + 1), seq k ∈ F) ∧
      Antitone (fun k : Fin (r + 1) ↦ ∑ j, φ j (seq k j : ℝ)) := by
  classical
  obtain ⟨r, g, α, hα_pos, hg_grav, hg_conf, -, hd_eq⟩ :=
    A.exists_conformal_graver_sum (A.sub_mem_ker_of_mem_feasibleSet (hF_sub hxStar) (hF_sub hx₀))
  let seq : Fin (r + 1) → n → ℤ := fun m_idx ↦
    x₀ + ∑ i : Fin r, ((if (i : ℕ) < (m_idx : ℕ) then α i else 0 : ℕ) : ℤ) • g i
  have hpartial_mem_F : ∀ μ : Fin r → ℕ, (∀ i, μ i ≤ α i) →
      x₀ + ∑ i : Fin r, (μ i : ℤ) • g i ∈ F := fun μ hμ ↦ by
    have hfeas := A.conformal_partial_sum_mem_feasibleSet (hF_sub hx₀) (hF_sub hxStar)
      (fun i _ ↦ A.graverBasis_subset_ker (hg_grav i)) hd_eq (fun i _ ↦ hg_conf i)
      (fun i _ ↦ hμ i)
    exact hF_conf _ hfeas (by simpa [add_sub_cancel_left] using
      conformalLe_sum_of_conformalLe hd_eq (fun i _ ↦ hg_conf i) (fun i _ ↦ hμ i))
  have hseq_last : seq (Fin.last r) = xStar := by
    dsimp only [seq]; rw [Fin.val_last]
    have hsum : ∑ i : Fin r, ((if (i : ℕ) < r then α i else 0 : ℕ) : ℤ) • g i =
        ∑ i : Fin r, (α i : ℤ) • g i := Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hsum, ← hd_eq, add_sub_cancel]
  have hseq_step : ∀ k : Fin r, seq k.succ = seq k.castSucc + (α k : ℤ) • g k := fun k ↦ by
    dsimp only [seq]; rw [add_assoc, Fin.val_succ, Fin.val_castSucc]; congr 1
    have hsplit : ∀ i : Fin r,
        ((if (i : ℕ) < (k : ℕ) + 1 then α i else 0 : ℕ) : ℤ) • g i =
          ((if (i : ℕ) < (k : ℕ) then α i else 0 : ℕ) : ℤ) • g i +
            (if i = k then (α k : ℤ) • g k else 0) := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · have hne_val : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
        simp [hik, show ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < (k : ℕ)) by omega]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hstep_le : ∀ k : Fin r,
      ∑ j, φ j (seq k.succ j : ℝ) ≤ ∑ j, φ j (seq k.castSucc j : ℝ) := fun k ↦ by
    let μ_comp : Fin r → ℕ := fun i ↦ if i = k then 0 else α i
    let y : n → ℤ := x₀ + ∑ i : Fin r, (μ_comp i : ℤ) • g i
    have hopt_y : ∑ j, φ j (xStar j : ℝ) - ∑ j, φ j (y j : ℝ) ≤ 0 := sub_nonpos.mpr
      (hOpt y (hpartial_mem_F μ_comp fun _ ↦ by dsimp [μ_comp]; split_ifs <;> omega))
    let w : n → ℤ := ∑ i : Fin r, ((if (k : ℕ) < (i : ℕ) then α i else 0 : ℕ) : ℤ) • g i
    have hy_eq : y = seq k.castSucc + w := by
      dsimp only [y, seq, w]; rw [Fin.val_castSucc, add_assoc]; congr 1
      have hpart : ∀ i : Fin r, (μ_comp i : ℤ) • g i =
          ((if (i : ℕ) < (k : ℕ) then α i else 0 : ℕ) : ℤ) • g i +
            ((if (k : ℕ) < (i : ℕ) then α i else 0 : ℕ) : ℤ) • g i := fun i ↦ by
        dsimp only [μ_comp]; rcases lt_trichotomy (i : ℕ) (k : ℕ) with hlt | heq | hgt
        · have hik : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
          simp [hik, hlt, show ¬ (k : ℕ) < (i : ℕ) by omega]
        · have hik : i = k := Fin.ext heq; subst hik; simp
        · have hik : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
          simp [hik, hgt, show ¬ (i : ℕ) < (k : ℕ) by omega]
      simp_rw [hpart, Finset.sum_add_distrib]
    have hxStar_eq : xStar = seq k.castSucc + w + (α k : ℤ) • g k := by
      rw [← hy_eq]
      have htot : y + (α k : ℤ) • g k = x₀ + ∑ i : Fin r, (α i : ℤ) • g i := by
        dsimp only [y, μ_comp]; rw [add_assoc]; congr 1
        rw [show (α k : ℤ) • g k = ∑ i : Fin r, if i = k then (α k : ℤ) • g k else 0 by simp,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hik : i = k <;> simp [hik]
      rw [htot, ← hd_eq, add_sub_cancel]
    have hcoord : ∀ j : n, φ j (seq k.succ j : ℝ) - φ j (seq k.castSucc j : ℝ) ≤
        φ j (xStar j : ℝ) - φ j (y j : ℝ) := fun j ↦ by
      let vR : ℝ := ((α k : ℤ) * g k j : ℝ); let wR : ℝ := (w j : ℝ)
      have hvw_nn : 0 ≤ vR * wR := by
        have hw_sum : w j = ∑ i : Fin r,
            ((if (k : ℕ) < (i : ℕ) then α i else 0 : ℕ) : ℤ) * g i j := by
          simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [vR, wR]; rcases le_or_gt 0 ((xStar - x₀) j) with hsign | hsign
        · have hg_nn : ∀ i : Fin r, 0 ≤ g i j := fun i ↦ by
            have := (hg_conf i).min_zero_le j; rwa [min_eq_left hsign] at this
          exact_mod_cast mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg_nn k))
            (hw_sum ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg_nn i))
        · have hg_np : ∀ i : Fin r, g i j ≤ 0 := fun i ↦ by
            have := (hg_conf i).le_max_zero j; rwa [max_eq_left hsign.le] at this
          exact_mod_cast mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hg_np k))
            (hw_sum ▸ Finset.sum_nonpos fun i _ ↦
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hg_np i))
      have hsuper := convexOn_sub_le_sub_of_sameSign (x := (seq k.castSucc j : ℝ)) (hφ j) hvw_nn
      rw [show (seq k.castSucc j : ℝ) + vR = (seq k.succ j : ℝ) by rw [hseq_step k]; simp [vR],
        show (seq k.castSucc j : ℝ) + wR + vR = (xStar j : ℝ) by rw [hxStar_eq]; simp [vR, wR],
        show (seq k.castSucc j : ℝ) + wR = (y j : ℝ) by rw [hy_eq]; simp [wR]] at hsuper
      exact hsuper
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_le; linarith
  have hanti : Antitone (fun m_idx : Fin (r + 1) ↦ ∑ j, φ j (seq m_idx j : ℝ)) := by
    have haux : ∀ (d : ℕ) (a b : Fin (r + 1)), b.val = a.val + d →
        ∑ j, φ j (seq b j : ℝ) ≤ ∑ j, φ j (seq a j : ℝ) := by
      intro d; induction d with
      | zero => intro a b hab; rw [show b = a from Fin.ext (by omega)]
      | succ d ih =>
        intro a b hab; let k : Fin r := ⟨a.val + d, by omega⟩
        rw [show b = k.succ from Fin.ext (by simp [k, hab, add_assoc])]
        exact le_trans (hstep_le k) (ih a k.castSucc rfl)
    exact fun a b hab ↦ haux (b.val -
        a.val) a b (Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hab)).symm
  exact ⟨r, g, α, seq, by simp [seq], hseq_last,
    fun k ↦ ⟨hg_grav k, hα_pos k, hg_conf k, hseq_step k⟩,
    fun _ ↦ hpartial_mem_F _ fun _ ↦ by split_ifs <;> omega, hanti⟩

/-- One-dimensional convex integer-minimizer rounding on `[l, u]` (`l u : ℤ`). -/
theorem convexOn_floor_le_or_ceil_le_of_int_min {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hmin : ∃ m₀ : ℤ, ∀ s : ℝ, h (m₀ : ℝ) ≤ h s) {l u : ℤ} {t : ℝ}
    (ht : t ∈ Set.Icc (l : ℝ) (u : ℝ)) :
    (⌊t⌋ ∈ Set.Icc l u ∧ h (⌊t⌋ : ℝ) ≤ h t) ∨ (⌈t⌉ ∈ Set.Icc l u ∧ h (⌈t⌉ : ℝ) ≤ h t) := by
  obtain ⟨m₀, hm₀⟩ := hmin; rcases le_or_gt (m₀ : ℝ) t with hm₀_le | hm₀_gt
  · refine Or.inl ⟨⟨Int.le_floor.mpr ht.1, Int.cast_le.mp ((Int.floor_le t).trans ht.2)⟩, ?_⟩
    exact convexOn_le_of_mem_segment hh (segment_eq_Icc hm₀_le ▸
      ⟨by exact_mod_cast Int.le_floor.mpr hm₀_le, Int.floor_le t⟩) (hm₀ t)
  · refine Or.inr ⟨⟨Int.cast_le.mp (ht.1.trans (Int.le_ceil t)), Int.ceil_le.mpr ht.2⟩, ?_⟩
    exact convexOn_le_of_mem_segment hh (segment_symm ℝ (m₀ : ℝ) t ▸ segment_eq_Icc hm₀_gt.le ▸
      ⟨Int.le_ceil t, by exact_mod_cast Int.ceil_le.mpr hm₀_gt.le⟩) (hm₀ t)

/-- Coordinatewise integer rounding for separable convex families with integer global minimizers. -/
theorem exists_int_round_mem_Icc_sum_le {n : Type*} [Fintype n] {φ : n → ℝ → ℝ}
    (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j))
    (hmin : ∀ j, ∃ m₀ : ℤ, ∀ s : ℝ, φ j (m₀ : ℝ) ≤ φ j s)
    {l u : n → ℤ} {x : n → ℝ} (hx : x ∈ Set.Icc (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ))) :
    ∃ z ∈ Set.Icc l u, (∀ j, z j = ⌊x j⌋ ∨ z j = ⌈x j⌉) ∧
      (∀ j, φ j (z j : ℝ) ≤ φ j (x j)) ∧ ∑ j, φ j (z j : ℝ) ≤ ∑ j, φ j (x j) := by
  have hcoord : ∀ j : n, ∃ zj : ℤ, zj ∈ Set.Icc (l j) (u j) ∧
      (zj = ⌊x j⌋ ∨ zj = ⌈x j⌉) ∧ φ j (zj : ℝ) ≤ φ j (x j) := fun j ↦ by
    rcases convexOn_floor_le_or_ceil_le_of_int_min (hφ j) (hmin j) ⟨hx.1 j, hx.2 j⟩ with
      ⟨hbox, hle⟩ | ⟨hbox, hle⟩
    · exact ⟨⌊x j⌋, hbox, Or.inl rfl, hle⟩
    · exact ⟨⌈x j⌉, hbox, Or.inr rfl, hle⟩
  choose z hz_box hz_round hz_le using hcoord
  exact ⟨z, ⟨fun j ↦ (hz_box j).1, fun j ↦ (hz_box j).2⟩, hz_round, hz_le,
    Finset.sum_le_sum fun j _ ↦ hz_le j⟩
end SupermodularityAndRounding

section Witnesses
/-- The `1 × 2` integer matrix `A = (2  -1)` is not totally unimodular. -/
theorem Matrix.not_isTotallyUnimodular_two_neg_one_fin_two :
    ¬ (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (2 : ℤ) else -1).IsTotallyUnimodular :=
  fun htu ↦ by
    obtain ⟨s, hs⟩ := htu.apply 0 0; have h2 : (s : ℤ) = 2 := by simpa using hs
    cases s <;> revert h2 <;> decide

/-- For `A = (2  -1) : Matrix (Fin 1) (Fin 2) ℤ`, `![1, 2]` belongs to `A.graverBasis`. -/
theorem Matrix.mem_graverBasis_two_neg_one_fin_two :
    (![1, 2] : Fin 2 → ℤ) ∈
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (2 : ℤ) else -1).graverBasis := by
  rw [Matrix.mem_graverBasis_iff]
  refine ⟨by rw [LinearMap.mem_ker]; ext i; fin_cases i
             simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun h ↦ by simpa using congrFun h 0, fun v hvK hv0 hconf ↦ ?_⟩
  have hv_rel : v 1 = 2 * v 0 := by
    have h0 := congrFun (LinearMap.mem_ker.mp hvK) 0; have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, ↓reduceIte, h10, Pi.zero_apply] at h0; omega
  obtain ⟨hmul0, habs0⟩ := conformalLe_iff.mp hconf 0
  simp only [Matrix.cons_val_zero, mul_one, abs_one, abs_le] at hmul0 habs0
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun j ↦ by
    fin_cases j
    · exact h0
    · simp [hv_rel, h0])
  ext j; fin_cases j <;> [change v 0 = 1; change v 1 = 2] <;> omega

/-- Sharpness of `Matrix.IsTotallyUnimodular` in `abs_le_one_of_mem_graverBasis` on `Fin 2`. -/
theorem Matrix.exists_graverBasis_not_abs_le_one_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℤ) (g : Fin 2 → ℤ),
      ¬ A.IsTotallyUnimodular ∧ g ∈ A.graverBasis ∧ ¬ ∀ j : Fin 2, |g j| ≤ 1 := by
  refine ⟨Matrix.of fun _ j ↦ if j = 0 then 2 else -1, ![1, 2],
    Matrix.not_isTotallyUnimodular_two_neg_one_fin_two,
    Matrix.mem_graverBasis_two_neg_one_fin_two, fun h ↦ ?_⟩
  have h1 := h 1; norm_num at h1

/-- Positive polyhedral-edge and edge-multiplicity witness on `Fin 2`: for `A = (1  1)` and
`b = ![2]`, `![2, 0]` and `![0, 2]` form an edge with difference `2 • ![1, -1]`. -/
theorem Matrix.isPolyhedronEdge_standardPolyhedron_one_one_fin_two :
    let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    let P : Set (Fin 2 → ℝ) := (A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun _ ↦ (2 : ℝ))
    A.IsTotallyUnimodular ∧ A.IsUnimodular ∧ IsPolyhedronEdge P ![2, 0] ![0, 2] ∧
      (![1, -1] : Fin 2 → ℤ) ∈ A.graverBasis ∧
      (![2, 0] - ![0, 2] : Fin 2 → ℤ) = (2 : ℤ) • (![1, -1] : Fin 2 → ℤ) := by
  intro A P
  have hA_tu : A.IsTotallyUnimodular := by
    have heq : A = (1 : Matrix (Fin 1) (Fin 1) ℤ).submatrix id (fun _ ↦ 0) := by
      ext i _; fin_cases i; simp [A, Matrix.one_apply]
    rw [heq]; exact Matrix.one_isTotallyUnimodular.submatrix _ _
  have hA_uni : A.IsUnimodular := hA_tu.isUnimodular_of_linearIndependent
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by fin_cases i; simpa [A] using congrFun hc 0)
  have hP_eq : P = segment ℝ (![2, 0] : Fin 2 → ℝ) ![0, 2] := by
    ext x; constructor
    · intro hx; obtain ⟨hx_eq, hx_nn⟩ := Matrix.mem_standardPolyhedron_iff.mp hx
      have hsum : x 0 + x 1 = 2 := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx_eq 0
      have hx0_nn : 0 ≤ x 0 := hx_nn 0; have hx1_nn : 0 ≤ x 1 := hx_nn 1
      refine ⟨x 0 / 2, x 1 / 2, by linarith, by linarith, by linarith, ?_⟩
      ext j; fin_cases j <;> simp
    · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
      exact Matrix.convex_standardPolyhedron _ _
        ⟨by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
          fun j ↦ by fin_cases j <;> norm_num⟩
        ⟨by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
          fun j ↦ by fin_cases j <;> norm_num⟩ hα hβ hαβ
  have hext_pt : ∀ (p : Fin 2 → ℝ) (k : Fin 2), p ∈ P → p k = 0 →
      p ∈ Set.extremePoints ℝ P := fun p k hp hpk ↦ by
    refine ⟨hp, fun x₁ hx₁ x₂ hx₂ ⟨α, β, hα, hβ, _, heq⟩ ↦ ?_⟩
    have hk1 : 0 ≤ x₁ k := (Matrix.mem_standardPolyhedron_iff.mp hx₁).2 k
    have hk2 : 0 ≤ x₂ k := (Matrix.mem_standardPolyhedron_iff.mp hx₂).2 k
    have hcomb : α * x₁ k + β * x₂ k = 0 := by simpa [hpk] using congrFun heq k
    have hxk0 : x₁ k = 0 := by nlinarith
    have hsum1 : x₁ 0 + x₁ 1 = 2 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (Matrix.mem_standardPolyhedron_iff.mp hx₁).1 0
    have hsum_p : p 0 + p 1 = 2 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (Matrix.mem_standardPolyhedron_iff.mp hp).1 0
    ext j; fin_cases k <;> fin_cases j <;> simp_all
  have hg_grav : (![1, -1] : Fin 2 → ℤ) ∈ A.graverBasis := by
    rw [Matrix.mem_graverBasis_iff]
    refine ⟨by rw [LinearMap.mem_ker]; ext i; fin_cases i
               simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun h ↦ by simpa using congrFun h 0, fun v hvK hv0 hconf ↦ ?_⟩
    have hv_sum : v 0 + v 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (LinearMap.mem_ker.mp hvK) 0
    obtain ⟨hmul0, habs0⟩ := conformalLe_iff.mp hconf 0
    simp only [Matrix.cons_val_zero, mul_one, abs_one, abs_le] at hmul0 habs0
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun j ↦ by
      fin_cases j <;> [exact h0; (change v 1 = 0; omega)])
    ext j; fin_cases j <;> [change v 0 = 1; change v 1 = -1] <;> omega
  exact ⟨hA_tu, hA_uni, ⟨hext_pt ![2, 0] 1 (hP_eq ▸ left_mem_segment ℝ _ _) rfl,
    hext_pt ![0, 2] 0 (hP_eq ▸ right_mem_segment ℝ _ _) rfl,
    fun h ↦ by have := congrFun h 0; norm_num at this, hP_eq ▸ IsExtreme.refl ℝ P⟩,
    hg_grav, by ext j; fin_cases j <;> norm_num⟩

/-- Sharpness of the integer global-minimizer hypothesis in
`convexOn_floor_le_or_ceil_le_of_int_min`: `h(s) = (s - 1/2)^2` at `t = 1/2 ∈ [0, 1]`. -/
theorem not_floor_le_or_ceil_le_sq_sub_half :
    let h : ℝ → ℝ := fun s ↦ (s - 1 / 2) ^ 2
    ConvexOn ℝ Set.univ h ∧ (1 / 2 : ℝ) ∈ Set.Icc ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) ∧
      ¬ (h (⌊(1 / 2 : ℝ)⌋ : ℝ) ≤ h (1 / 2) ∨ h (⌈(1 / 2 : ℝ)⌉ : ℝ) ≤ h (1 / 2)) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [h, smul_eq_mul]; have hb_eq : b = 1 - a := by linarith
    have hident : a * (x - 1 / 2) ^ 2 + b * (y - 1 / 2) ^ 2 -
        (a * x + b * y - 1 / 2) ^ 2 = a * b * (x - y) ^ 2 := by rw [hb_eq]; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  rw [show ⌊(1 / 2 : ℝ)⌋ = 0 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
    show ⌈(1 / 2 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
  exact ⟨hconv, ⟨by norm_num, by norm_num⟩, by dsimp only [h]; norm_num⟩
end Witnesses
