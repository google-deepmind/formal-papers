module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Subsidiary

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Glaisher's Quotient and Reciprocal Jacobi Elliptic Functions and Duffing Wave Equations

For a real modulus `k` with `k ^ 2 < 1`, Jacobi's fundamental functions `jacobiSn k`,
`jacobiCn k`, and `jacobiDn k` generate Glaisher's nine reciprocal and quotient functions
(DLMF §22.2.3–22.2.10): `ns`, `nc`, `nd`, `sc`, `sd`, `cd`, `cs`, `ds`, and `dc`.

Building on `PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Subsidiary` (which provides
`jacobiNs`, `jacobiCs`, `jacobiDs`, their elementary identities, first-order `HasDerivAt`
formulas, and first-order/second-order ODEs for `ds`), this module develops the remaining six
Glaisher functions (`nc`, `nd`, `sc`, `sd`, `cd`, `dc`), zero-locus and pole-free interval
density theorems, global and pole-free `C^∞` smoothness for all nine Glaisher functions,
first-order `deriv` formulas and general-modulus second- and third-order Duffing ODEs, and
pure-cubic specializations at the lemniscatic modulus `k = √2 / 2`.

## Main declarations

* `TauCeti.Real.jacobiNc`, `TauCeti.Real.jacobiNd`, `TauCeti.Real.jacobiSc`,
  `TauCeti.Real.jacobiSd`, `TauCeti.Real.jacobiCd`, `TauCeti.Real.jacobiDc`: Glaisher's six
  reciprocal and quotient Jacobi elliptic functions with denominator `cn` or `dn`.
* `TauCeti.Real.jacobiDn_ne_zero`, `TauCeti.Real.jacobiSn_eq_zero_iff`,
  `TauCeti.Real.jacobiCn_eq_zero_iff`,
  `TauCeti.Real.exists_jacobiSn_ne_zero_and_jacobiCn_ne_zero_in_Ioo`: zero loci and pole-free
  density on `ℝ`.
* `TauCeti.Real.contDiff_jacobiSn`, `TauCeti.Real.contDiff_jacobiCn`,
  `TauCeti.Real.contDiff_jacobiDn`, `TauCeti.Real.contDiff_jacobiAm`,
  `TauCeti.Real.contDiff_jacobiNd`, `TauCeti.Real.contDiff_jacobiSd`,
  `TauCeti.Real.contDiff_jacobiCd`, `TauCeti.Real.contDiffAt_jacobiNc`,
  `TauCeti.Real.contDiffAt_jacobiDs`: global and pole-free `C^∞` regularity.
* `TauCeti.Real.hasDerivAt_jacobiSd`, `TauCeti.Real.hasDerivAt_jacobiNc`,
  `TauCeti.Real.deriv_jacobiDs`, `TauCeti.Real.iteratedDeriv_two_jacobiSn`,
  `TauCeti.Real.iteratedDeriv_two_jacobiCn`, `TauCeti.Real.iteratedDeriv_two_jacobiDn`,
  `TauCeti.Real.iteratedDeriv_two_jacobiSd`, `TauCeti.Real.iteratedDeriv_two_jacobiNc`,
  `TauCeti.Real.iteratedDeriv_two_jacobiDs`: first derivatives and general-modulus Duffing ODEs.
* `TauCeti.Real.iteratedDeriv_two_jacobiCn_lemniscatic`,
  `TauCeti.Real.iteratedDeriv_two_jacobiSd_lemniscatic`,
  `TauCeti.Real.iteratedDeriv_two_jacobiNc_lemniscatic`,
  `TauCeti.Real.iteratedDeriv_two_jacobiDs_lemniscatic`: lemniscatic cubic ODEs and concrete
  evaluations.

## References

* Sirendaoreji, *Exponential--Weierstrass type, exponential--Jacobi type and solitary type
  solutions to some conformable fractional equations*, arXiv:2011.05635 (2020) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

namespace TauCeti.Real

open _root_.Real Filter Set

/-! ### Glaisher's reciprocal and quotient Jacobi elliptic functions (`cn` and `dn` denominators) -/

/-- **Glaisher's Jacobi elliptic function** `nc(u, k) = (cn(u, k))⁻¹` (DLMF 22.2.4). -/
def jacobiNc (k u : ℝ) : ℝ := (jacobiCn k u)⁻¹

/-- **Glaisher's Jacobi elliptic function** `nd(u, k) = (dn(u, k))⁻¹` (DLMF 22.2.5). -/
def jacobiNd (k u : ℝ) : ℝ := (jacobiDn k u)⁻¹

/-- **Glaisher's Jacobi elliptic function** `sc(u, k) = sn(u, k) / cn(u, k)` (DLMF 22.2.6). -/
def jacobiSc (k u : ℝ) : ℝ := jacobiSn k u / jacobiCn k u

/-- **Glaisher's Jacobi elliptic function** `sd(u, k) = sn(u, k) / dn(u, k)` (DLMF 22.2.7). -/
def jacobiSd (k u : ℝ) : ℝ := jacobiSn k u / jacobiDn k u

/-- **Glaisher's Jacobi elliptic function** `cd(u, k) = cn(u, k) / dn(u, k)` (DLMF 22.2.8). -/
def jacobiCd (k u : ℝ) : ℝ := jacobiCn k u / jacobiDn k u

/-- **Glaisher's Jacobi elliptic function** `dc(u, k) = dn(u, k) / cn(u, k)` (DLMF 22.2.6). -/
def jacobiDc (k u : ℝ) : ℝ := jacobiDn k u / jacobiCn k u

/-- Definitional unfolding of `jacobiNc`. -/
theorem jacobiNc_def (k u : ℝ) : jacobiNc k u = (jacobiCn k u)⁻¹ := by rfl

/-- Definitional unfolding of `jacobiNd`. -/
theorem jacobiNd_def (k u : ℝ) : jacobiNd k u = (jacobiDn k u)⁻¹ := by rfl

/-- Definitional unfolding of `jacobiSc`. -/
theorem jacobiSc_def (k u : ℝ) : jacobiSc k u = jacobiSn k u / jacobiCn k u := by rfl

/-- Definitional unfolding of `jacobiSd`. -/
theorem jacobiSd_def (k u : ℝ) : jacobiSd k u = jacobiSn k u / jacobiDn k u := by rfl

/-- Definitional unfolding of `jacobiCd`. -/
theorem jacobiCd_def (k u : ℝ) : jacobiCd k u = jacobiCn k u / jacobiDn k u := by rfl

/-- Definitional unfolding of `jacobiDc`. -/
theorem jacobiDc_def (k u : ℝ) : jacobiDc k u = jacobiDn k u / jacobiCn k u := by rfl

/-! ### Zero loci, nonvanishing, and pole-free open intervals -/

/-- For `k ^ 2 < 1`, `dn(u, k)` never vanishes on `ℝ`. -/
theorem jacobiDn_ne_zero {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : jacobiDn k u ≠ 0 :=
  (jacobiDn_pos hk u).ne'

/-- For `k ^ 2 < 1`, `nd(u, k)` is strictly positive on `ℝ`. -/
theorem jacobiNd_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : 0 < jacobiNd k u :=
  inv_pos.2 (jacobiDn_pos hk u)

/-- For `k ^ 2 < 1`, `nd(u, k)` never vanishes on `ℝ`. -/
theorem jacobiNd_ne_zero {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : jacobiNd k u ≠ 0 :=
  (jacobiNd_pos hk u).ne'

/-- For `k ^ 2 < 1`, `sn(u, k) = 0` if and only if `u = 2 n K(k)` for some `n : ℤ`. -/
theorem jacobiSn_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiSn k u = 0 ↔ ∃ n : ℤ, u = 2 * n * legendreK k := by
  rw [jacobiSn_def, sin_eq_zero_iff]
  refine exists_congr fun n ↦ ?_
  rw [eq_comm, jacobiAm_eq_iff hk, legendreF_int_mul_pi, eq_comm]

/-- For `k ^ 2 < 1`, `cn(u, k) = 0` if and only if `u = (2 n + 1) K(k)` for some `n : ℤ`. -/
theorem jacobiCn_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiCn k u = 0 ↔ ∃ n : ℤ, u = (2 * n + 1) * legendreK k := by
  rw [jacobiCn_def, cos_eq_zero_iff]
  refine exists_congr fun n ↦ ?_
  have hpi : (2 * (n : ℝ) + 1) * π / 2 = π / 2 + n * π := by ring
  rw [hpi, jacobiAm_eq_iff hk, legendreF_add_int_mul_pi hk, ← legendreK_def]
  constructor <;> intro h <;> linarith

/-- The real regular set `{u : ℝ | jacobiSn k u ≠ 0}` is open. -/
theorem isOpen_setOf_jacobiSn_ne_zero (k : ℝ) : IsOpen {u : ℝ | jacobiSn k u ≠ 0} :=
  isOpen_ne.preimage (continuous_jacobiSn k)

/-- The real regular set `{u : ℝ | jacobiCn k u ≠ 0}` is open. -/
theorem isOpen_setOf_jacobiCn_ne_zero (k : ℝ) : IsOpen {u : ℝ | jacobiCn k u ≠ 0} :=
  isOpen_ne.preimage (continuous_jacobiCn k)

/-- Every nonempty open interval `(a, b) ⊆ ℝ` contains a point `u` where both `sn(u, k) ≠ 0` and
`cn(u, k) ≠ 0`, so all twelve Jacobi--Glaisher functions are simultaneously pole-free at `u`. -/
theorem exists_jacobiSn_ne_zero_and_jacobiCn_ne_zero_in_Ioo {k a b : ℝ} (hk : k ^ 2 < 1)
    (hab : a < b) : ∃ u ∈ Set.Ioo a b, jacobiSn k u ≠ 0 ∧ jacobiCn k u ≠ 0 := by
  have hK : 0 < legendreK k := legendreK_pos hk
  have hxy : a / legendreK k < b / legendreK k := div_lt_div_of_pos_right hab hK
  set m : ℝ := (a / legendreK k + b / legendreK k) / 2 with hm_def
  suffices ∃ v ∈ Set.Ioo (a / legendreK k) (b / legendreK k), ∀ j : ℤ, v ≠ j by
    obtain ⟨v, ⟨hva, hvb⟩, hv⟩ := this
    refine ⟨v * legendreK k, ⟨(div_lt_iff₀ hK).mp hva, (lt_div_iff₀ hK).mp hvb⟩, ?_, ?_⟩
    · rw [ne_eq, jacobiSn_eq_zero_iff hk]
      rintro ⟨n, hn⟩
      exact hv (2 * n) (mul_right_cancel₀ hK.ne' (by push_cast; linarith))
    · rw [ne_eq, jacobiCn_eq_zero_iff hk]
      rintro ⟨n, hn⟩
      exact hv (2 * n + 1) (mul_right_cancel₀ hK.ne' (by push_cast; linarith))
  by_cases hm : ∃ j : ℤ, m = j
  · obtain ⟨j, hj⟩ := hm
    set δ : ℝ := min (1 / 2) ((b / legendreK k - a / legendreK k) / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_qtr : δ ≤ (b / legendreK k - a / legendreK k) / 4 := min_le_right _ _
    refine ⟨m + δ, ⟨by linarith [hm_def], by linarith [hm_def]⟩, fun i hi ↦ ?_⟩
    have hij1 : (j : ℝ) < i := by linarith
    have hij2 : (i : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h1 : j < i := Int.cast_lt.mp hij1
    have h2 : i < j + 1 := Int.cast_lt.mp hij2
    omega
  · exact ⟨m, ⟨by linarith [hm_def], by linarith [hm_def]⟩, fun j hj ↦ hm ⟨j, hj⟩⟩

/-! ### Special values, parities, trigonometric degenerations, and quadratic identities -/

/-- `nc(0, k) = 1`. -/
@[simp, grind =] theorem jacobiNc_zero (k : ℝ) : jacobiNc k 0 = 1 := by simp [jacobiNc_def]

/-- `nd(0, k) = 1`. -/
@[simp, grind =] theorem jacobiNd_zero (k : ℝ) : jacobiNd k 0 = 1 := by simp [jacobiNd_def]

/-- `sc(0, k) = 0`. -/
@[simp, grind =] theorem jacobiSc_zero (k : ℝ) : jacobiSc k 0 = 0 := by simp [jacobiSc_def]

/-- `sd(0, k) = 0`. -/
@[simp, grind =] theorem jacobiSd_zero (k : ℝ) : jacobiSd k 0 = 0 := by simp [jacobiSd_def]

/-- `cd(0, k) = 1`. -/
@[simp, grind =] theorem jacobiCd_zero (k : ℝ) : jacobiCd k 0 = 1 := by simp [jacobiCd_def]

/-- `dc(0, k) = 1`. -/
@[simp, grind =] theorem jacobiDc_zero (k : ℝ) : jacobiDc k 0 = 1 := by simp [jacobiDc_def]

/-- For `k ^ 2 < 1`, `nd(K(k), k) = (√(1 - k ^ 2))⁻¹`. -/
@[simp, grind =] theorem jacobiNd_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiNd k (legendreK k) = (√(1 - k ^ 2))⁻¹ := by simp [jacobiNd_def, hk]

/-- For `k ^ 2 < 1`, `sd(K(k), k) = (√(1 - k ^ 2))⁻¹`. -/
@[simp, grind =] theorem jacobiSd_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiSd k (legendreK k) = (√(1 - k ^ 2))⁻¹ := by simp [jacobiSd_def, hk]

/-- For `k ^ 2 < 1`, `cd(K(k), k) = 0`. -/
@[simp, grind =] theorem jacobiCd_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiCd k (legendreK k) = 0 := by simp [jacobiCd_def, hk]

/-- `nc` is even in its argument. -/
@[simp, grind =] theorem jacobiNc_neg (k u : ℝ) : jacobiNc k (-u) = jacobiNc k u := by
  simp [jacobiNc_def]

/-- `nd` is even in its argument. -/
@[simp, grind =] theorem jacobiNd_neg (k u : ℝ) : jacobiNd k (-u) = jacobiNd k u := by
  simp [jacobiNd_def]

/-- `sc` is odd in its argument. -/
@[simp, grind =] theorem jacobiSc_neg (k u : ℝ) : jacobiSc k (-u) = -jacobiSc k u := by
  simp [jacobiSc_def, neg_div]

/-- `sd` is odd in its argument. -/
@[simp, grind =] theorem jacobiSd_neg (k u : ℝ) : jacobiSd k (-u) = -jacobiSd k u := by
  simp [jacobiSd_def, neg_div]

/-- `cd` is even in its argument. -/
@[simp, grind =] theorem jacobiCd_neg (k u : ℝ) : jacobiCd k (-u) = jacobiCd k u := by
  simp [jacobiCd_def]

/-- `dc` is even in its argument. -/
@[simp, grind =] theorem jacobiDc_neg (k u : ℝ) : jacobiDc k (-u) = jacobiDc k u := by
  simp [jacobiDc_def]

/-- `nc` is even in the modulus. -/
@[simp, grind =] theorem jacobiNc_neg_modulus (k : ℝ) : jacobiNc (-k) = jacobiNc k := by
  ext u; simp [jacobiNc_def]

/-- `nd` is even in the modulus. -/
@[simp, grind =] theorem jacobiNd_neg_modulus (k : ℝ) : jacobiNd (-k) = jacobiNd k := by
  ext u; simp [jacobiNd_def]

/-- `sc` is even in the modulus. -/
@[simp, grind =] theorem jacobiSc_neg_modulus (k : ℝ) : jacobiSc (-k) = jacobiSc k := by
  ext u; simp [jacobiSc_def]

/-- `sd` is even in the modulus. -/
@[simp, grind =] theorem jacobiSd_neg_modulus (k : ℝ) : jacobiSd (-k) = jacobiSd k := by
  ext u; simp [jacobiSd_def]

/-- `cd` is even in the modulus. -/
@[simp, grind =] theorem jacobiCd_neg_modulus (k : ℝ) : jacobiCd (-k) = jacobiCd k := by
  ext u; simp [jacobiCd_def]

/-- `dc` is even in the modulus. -/
@[simp, grind =] theorem jacobiDc_neg_modulus (k : ℝ) : jacobiDc (-k) = jacobiDc k := by
  ext u; simp [jacobiDc_def]

/-- At modulus `0`, `nc(u, 0) = (cos u)⁻¹`. -/
@[simp, grind =] theorem jacobiNc_zero_modulus (u : ℝ) : jacobiNc 0 u = (cos u)⁻¹ := by
  simp [jacobiNc_def]

/-- At modulus `0`, `nd(u, 0) = 1`. -/
@[simp, grind =] theorem jacobiNd_zero_modulus (u : ℝ) : jacobiNd 0 u = 1 := by simp [jacobiNd_def]

/-- At modulus `0`, `sc(u, 0) = tan u`. -/
@[simp, grind =] theorem jacobiSc_zero_modulus (u : ℝ) : jacobiSc 0 u = tan u := by
  simp [jacobiSc_def, tan_eq_sin_div_cos]

/-- At modulus `0`, `sd(u, 0) = sin u`. -/
@[simp, grind =] theorem jacobiSd_zero_modulus (u : ℝ) : jacobiSd 0 u = sin u := by
  simp [jacobiSd_def]

/-- At modulus `0`, `cd(u, 0) = cos u`. -/
@[simp, grind =] theorem jacobiCd_zero_modulus (u : ℝ) : jacobiCd 0 u = cos u := by
  simp [jacobiCd_def]

/-- At modulus `0`, `dc(u, 0) = (cos u)⁻¹`. -/
@[simp, grind =] theorem jacobiDc_zero_modulus (u : ℝ) : jacobiDc 0 u = (cos u)⁻¹ := by
  simp [jacobiDc_def]

/-- For `k ^ 2 ≤ 1`, `dn(u, k) ^ 2 - k ^ 2 * cn(u, k) ^ 2 = 1 - k ^ 2` (DLMF 22.6.2). -/
theorem jacobiDn_sq_sub_sq_mul_jacobiCn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    jacobiDn k u ^ 2 - k ^ 2 * jacobiCn k u ^ 2 = 1 - k ^ 2 := by
  rw [jacobiDn_sq hk]; linear_combination -k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k u

/-- For `k ^ 2 < 1`, `sd ^ 2 + cd ^ 2 = nd ^ 2` (DLMF 22.6.1). -/
theorem jacobiSd_sq_add_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSd k u ^ 2 + jacobiCd k u ^ 2 = jacobiNd k u ^ 2 := by
  have hdn : jacobiDn k u ≠ 0 := jacobiDn_ne_zero hk u
  rw [jacobiSd_def, jacobiCd_def, jacobiNd_def]; field_simp
  exact jacobiSn_sq_add_jacobiCn_sq k u

/-- For `k ^ 2 < 1`, `1 + k ^ 2 * sd ^ 2 = nd ^ 2` (DLMF 22.6.2). -/
theorem one_add_sq_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    1 + k ^ 2 * jacobiSd k u ^ 2 = jacobiNd k u ^ 2 := by
  have hdn : jacobiDn k u ≠ 0 := jacobiDn_ne_zero hk u
  rw [jacobiSd_def, jacobiNd_def]; field_simp
  exact jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u

/-- For `k ^ 2 < 1`, `cd ^ 2 + (1 - k ^ 2) * sd ^ 2 = 1` (DLMF 22.6.3). -/
theorem jacobiCd_sq_add_compl_mul_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCd k u ^ 2 + (1 - k ^ 2) * jacobiSd k u ^ 2 = 1 := by
  linear_combination jacobiSd_sq_add_jacobiCd_sq hk u - one_add_sq_mul_jacobiSd_sq hk u

/-- For `k ^ 2 < 1`, `(1 - k ^ 2) * nd ^ 2 + k ^ 2 * cd ^ 2 = 1` (DLMF 22.6.2). -/
theorem compl_mul_jacobiNd_sq_add_sq_mul_jacobiCd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    (1 - k ^ 2) * jacobiNd k u ^ 2 + k ^ 2 * jacobiCd k u ^ 2 = 1 := by
  linear_combination -(1 - k ^ 2) * one_add_sq_mul_jacobiSd_sq hk u +
    k ^ 2 * jacobiCd_sq_add_compl_mul_jacobiSd_sq hk u

/-- Away from zeros of `cn`, `nc ^ 2 - sc ^ 2 = 1` (DLMF 22.6.1). -/
theorem jacobiNc_sq_sub_jacobiSc_sq {k u : ℝ} (hu : jacobiCn k u ≠ 0) :
    jacobiNc k u ^ 2 - jacobiSc k u ^ 2 = 1 := by
  rw [jacobiNc_def, jacobiSc_def]; field_simp
  linear_combination -jacobiSn_sq_add_jacobiCn_sq k u

/-- For `k ^ 2 ≤ 1` and `cn(u, k) ≠ 0`, `dc ^ 2 - (1 - k ^ 2) * sc ^ 2 = 1` (DLMF 22.6.3). -/
theorem jacobiDc_sq_sub_compl_mul_jacobiSc_sq {k u : ℝ} (hk : k ^ 2 ≤ 1) (hu : jacobiCn k u ≠ 0) :
    jacobiDc k u ^ 2 - (1 - k ^ 2) * jacobiSc k u ^ 2 = 1 := by
  rw [jacobiDc_def, jacobiSc_def]; field_simp
  linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk u - jacobiSn_sq_add_jacobiCn_sq k u

/-- For `k ^ 2 ≤ 1` and `cn(u, k) ≠ 0`, `dc ^ 2 - (1 - k ^ 2) * nc ^ 2 = k ^ 2` (DLMF 22.6.2). -/
theorem jacobiDc_sq_sub_compl_mul_jacobiNc_sq {k u : ℝ} (hk : k ^ 2 ≤ 1) (hu : jacobiCn k u ≠ 0) :
    jacobiDc k u ^ 2 - (1 - k ^ 2) * jacobiNc k u ^ 2 = k ^ 2 := by
  linear_combination
    jacobiDc_sq_sub_compl_mul_jacobiSc_sq hk hu - (1 - k ^ 2) * jacobiNc_sq_sub_jacobiSc_sq hu

/-- For `k ^ 2 ≤ 1` and `sn(u, k) ≠ 0`, `ns ^ 2 - ds ^ 2 = k ^ 2` (DLMF 22.6.2). -/
theorem jacobiNs_sq_sub_jacobiDs_sq {k u : ℝ} (hk : k ^ 2 ≤ 1) (hu : jacobiSn k u ≠ 0) :
    jacobiNs k u ^ 2 - jacobiDs k u ^ 2 = k ^ 2 := by
  linear_combination jacobiNs_sq_sub_jacobiCs_sq hu - jacobiDs_sq_sub_jacobiCs_sq hk hu

/-! ### Global and pole-free `C^∞` smoothness -/

/-- `deriv (jacobiSn k) u = cn(u, k) * dn(u, k)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSn k) u = jacobiCn k u * jacobiDn k u := (hasDerivAt_jacobiSn hk u).deriv

/-- `deriv (jacobiCn k) u = -sn(u, k) * dn(u, k)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCn k) u = -jacobiSn k u * jacobiDn k u := (hasDerivAt_jacobiCn hk u).deriv

/-- `deriv (jacobiDn k) u = -k ^ 2 * sn(u, k) * cn(u, k)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiDn k) u = -k ^ 2 * jacobiSn k u * jacobiCn k u := (hasDerivAt_jacobiDn hk u).deriv

private lemma contDiff_nat_jacobiSn_cn_dn {k : ℝ} (hk : k ^ 2 < 1) (m : ℕ) :
    ContDiff ℝ m (jacobiSn k) ∧ ContDiff ℝ m (jacobiCn k) ∧ ContDiff ℝ m (jacobiDn k) := by
  induction m with
  | zero =>
    exact ⟨contDiff_zero.2 (continuous_jacobiSn k), contDiff_zero.2 (continuous_jacobiCn k),
      contDiff_zero.2 (continuous_jacobiDn k)⟩
  | succ m ih =>
    obtain ⟨hsn, hcn, hdn⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (deriv_jacobiSn hk)]
      exact ⟨fun u ↦ (hasDerivAt_jacobiSn hk u).differentiableAt, by simp, hcn.mul hdn⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (deriv_jacobiCn hk)]
      exact ⟨fun u ↦ (hasDerivAt_jacobiCn hk u).differentiableAt, by simp, hsn.neg.mul hdn⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (deriv_jacobiDn hk)]
      exact ⟨fun u ↦ (hasDerivAt_jacobiDn hk u).differentiableAt, by simp,
        (contDiff_const.mul hsn).mul hcn⟩

/-- For `k ^ 2 < 1`, `jacobiSn k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiSn k) :=
  contDiff_infty.2 fun m ↦ (contDiff_nat_jacobiSn_cn_dn hk m).1

/-- For `k ^ 2 < 1`, `jacobiCn k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiCn k) :=
  contDiff_infty.2 fun m ↦ (contDiff_nat_jacobiSn_cn_dn hk m).2.1

/-- For `k ^ 2 < 1`, `jacobiDn k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiDn k) :=
  contDiff_infty.2 fun m ↦ (contDiff_nat_jacobiSn_cn_dn hk m).2.2

/-- For `k ^ 2 < 1`, the Jacobi amplitude `jacobiAm k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiAm k) := by
  rw [contDiff_infty_iff_deriv, funext fun u ↦ (hasDerivAt_jacobiAm hk u).deriv]
  exact ⟨fun u ↦ (hasDerivAt_jacobiAm hk u).differentiableAt, contDiff_jacobiDn hk⟩

/-- For `k ^ 2 < 1`, `jacobiNd k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiNd k) :=
  (contDiff_jacobiDn hk).inv (jacobiDn_ne_zero hk)

/-- For `k ^ 2 < 1`, `jacobiSd k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiSd k) :=
  (contDiff_jacobiSn hk).div (contDiff_jacobiDn hk) (jacobiDn_ne_zero hk)

/-- For `k ^ 2 < 1`, `jacobiCd k` is globally `C^∞` on `ℝ`. -/
theorem contDiff_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ (⊤ : ℕ∞) (jacobiCd k) :=
  (contDiff_jacobiCn hk).div (contDiff_jacobiDn hk) (jacobiDn_ne_zero hk)

/-- For `k ^ 2 < 1`, `jacobiNc k` is `C^∞` at every `u` with `cn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiNc k) u := ((contDiff_jacobiCn hk).contDiffAt).inv hu

/-- For `k ^ 2 < 1`, `jacobiSc k` is `C^∞` at every `u` with `cn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiSc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiSc k) u :=
  ((contDiff_jacobiSn hk).contDiffAt).div (contDiff_jacobiCn hk).contDiffAt hu

/-- For `k ^ 2 < 1`, `jacobiDc k` is `C^∞` at every `u` with `cn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiDc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiDc k) u :=
  ((contDiff_jacobiDn hk).contDiffAt).div (contDiff_jacobiCn hk).contDiffAt hu

/-- For `k ^ 2 < 1`, `jacobiNs k` is `C^∞` at every `u` with `sn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiNs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiNs k) u := by
  have heq : jacobiNs k = fun v ↦ (jacobiSn k v)⁻¹ := funext (jacobiNs_def k)
  rw [heq]
  exact ((contDiff_jacobiSn hk).contDiffAt).inv hu

/-- For `k ^ 2 < 1`, `jacobiCs k` is `C^∞` at every `u` with `sn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiCs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiCs k) u := by
  have heq : jacobiCs k = fun v ↦ jacobiCn k v / jacobiSn k v := funext (jacobiCs_def k)
  rw [heq]
  exact ((contDiff_jacobiCn hk).contDiffAt).div (contDiff_jacobiSn hk).contDiffAt hu

/-- For `k ^ 2 < 1`, `jacobiDs k` is `C^∞` at every `u` with `sn(u, k) ≠ 0`. -/
theorem contDiffAt_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jacobiDs k) u := by
  have heq : jacobiDs k = fun v ↦ jacobiDn k v / jacobiSn k v := funext (jacobiDs_def k)
  rw [heq]
  exact ((contDiff_jacobiDn hk).contDiffAt).div (contDiff_jacobiSn hk).contDiffAt hu

/-! ### First derivatives of Glaisher's functions and first-order polynomial ODEs -/

/-- `nd′ = k² sn cn / dn²` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiNd k) (k ^ 2 * jacobiSn k u * jacobiCn k u / jacobiDn k u ^ 2) u :=
  ((hasDerivAt_jacobiDn hk u).fun_inv (jacobiDn_ne_zero hk u)).congr_deriv (by ring)

/-- `deriv (jacobiNd k) u = k² sn(u, k) cn(u, k) / dn(u, k)²`. -/
theorem deriv_jacobiNd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiNd k) u = k ^ 2 * jacobiSn k u * jacobiCn k u / jacobiDn k u ^ 2 :=
  (hasDerivAt_jacobiNd hk u).deriv

/-- `sd′ = cn / dn²` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiSd k) (jacobiCn k u / jacobiDn k u ^ 2) u := by
  refine ((hasDerivAt_jacobiSn hk u).fun_div (hasDerivAt_jacobiDn hk u)
    (jacobiDn_ne_zero hk u)).congr_deriv ?_
  have hdn : jacobiDn k u ^ 2 ≠ 0 := pow_ne_zero 2 (jacobiDn_ne_zero hk u)
  rw [div_eq_div_iff hdn hdn]
  linear_combination jacobiCn k u * jacobiDn k u ^ 2 * jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u

/-- `deriv (jacobiSd k) u = cn(u, k) / dn(u, k)²`. -/
theorem deriv_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSd k) u = jacobiCn k u / jacobiDn k u ^ 2 := (hasDerivAt_jacobiSd hk u).deriv

/-- `cd′ = -(1 - k²) sn / dn²` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiCd k) (-(1 - k ^ 2) * jacobiSn k u / jacobiDn k u ^ 2) u := by
  refine ((hasDerivAt_jacobiCn hk u).fun_div (hasDerivAt_jacobiDn hk u)
    (jacobiDn_ne_zero hk u)).congr_deriv ?_
  have hdn : jacobiDn k u ^ 2 ≠ 0 := pow_ne_zero 2 (jacobiDn_ne_zero hk u)
  rw [div_eq_div_iff hdn hdn]
  linear_combination -jacobiSn k u * jacobiDn k u ^ 2 * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- `deriv (jacobiCd k) u = -(1 - k²) sn(u, k) / dn(u, k)²`. -/
theorem deriv_jacobiCd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCd k) u = -(1 - k ^ 2) * jacobiSn k u / jacobiDn k u ^ 2 :=
  (hasDerivAt_jacobiCd hk u).deriv

/-- `nc′ = sn dn / cn²` away from zeros of `cn` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    HasDerivAt (jacobiNc k) (jacobiSn k u * jacobiDn k u / jacobiCn k u ^ 2) u :=
  ((hasDerivAt_jacobiCn hk u).fun_inv hu).congr_deriv (by ring)

/-- `deriv (jacobiNc k) u = sn(u, k) dn(u, k) / cn(u, k)²` when `cn(u, k) ≠ 0`. -/
theorem deriv_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    deriv (jacobiNc k) u = jacobiSn k u * jacobiDn k u / jacobiCn k u ^ 2 :=
  (hasDerivAt_jacobiNc hk hu).deriv

/-- `sc′ = dn / cn²` away from zeros of `cn` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiSc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    HasDerivAt (jacobiSc k) (jacobiDn k u / jacobiCn k u ^ 2) u := by
  refine ((hasDerivAt_jacobiSn hk u).fun_div (hasDerivAt_jacobiCn hk u) hu).congr_deriv ?_
  have hcn : jacobiCn k u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [div_eq_div_iff hcn hcn]
  linear_combination jacobiDn k u * jacobiCn k u ^ 2 * jacobiSn_sq_add_jacobiCn_sq k u

/-- `deriv (jacobiSc k) u = dn(u, k) / cn(u, k)²` when `cn(u, k) ≠ 0`. -/
theorem deriv_jacobiSc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    deriv (jacobiSc k) u = jacobiDn k u / jacobiCn k u ^ 2 := (hasDerivAt_jacobiSc hk hu).deriv

/-- `dc′ = (1 - k²) sn / cn²` away from zeros of `cn` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiDc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    HasDerivAt (jacobiDc k) ((1 - k ^ 2) * jacobiSn k u / jacobiCn k u ^ 2) u := by
  refine ((hasDerivAt_jacobiDn hk u).fun_div (hasDerivAt_jacobiCn hk u) hu).congr_deriv ?_
  have hcn : jacobiCn k u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [div_eq_div_iff hcn hcn]
  linear_combination jacobiSn k u * jacobiCn k u ^ 2 * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- `deriv (jacobiDc k) u = (1 - k²) sn(u, k) / cn(u, k)²` when `cn(u, k) ≠ 0`. -/
theorem deriv_jacobiDc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    deriv (jacobiDc k) u = (1 - k ^ 2) * jacobiSn k u / jacobiCn k u ^ 2 :=
  (hasDerivAt_jacobiDc hk hu).deriv

/-- `deriv (jacobiNs k) u = -cn(u, k) dn(u, k) / sn(u, k)²` when `sn(u, k) ≠ 0`. -/
theorem deriv_jacobiNs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    deriv (jacobiNs k) u = -jacobiCn k u * jacobiDn k u / jacobiSn k u ^ 2 := by
  rw [(hasDerivAt_jacobiNs hk hu).deriv, jacobiCs_def, jacobiDs_def]; ring

/-- `deriv (jacobiCs k) u = -dn(u, k) / sn(u, k)²` when `sn(u, k) ≠ 0`. -/
theorem deriv_jacobiCs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    deriv (jacobiCs k) u = -jacobiDn k u / jacobiSn k u ^ 2 := by
  rw [(hasDerivAt_jacobiCs hk hu).deriv, jacobiNs_def, jacobiDs_def]; ring

/-- `deriv (jacobiDs k) u = -cn(u, k) / sn(u, k)²` when `sn(u, k) ≠ 0`. -/
theorem deriv_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    deriv (jacobiDs k) u = -jacobiCn k u / jacobiSn k u ^ 2 := by
  rw [(hasDerivAt_jacobiDs hk hu).deriv, jacobiCs_def, jacobiNs_def]; ring

/-- First-order polynomial ODE for `cn`: `(cn′)² = (1 - cn²)(1 - k² + k² cn²)`. -/
theorem deriv_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiCn k) u ^ 2 =
      (1 - jacobiCn k u ^ 2) * (1 - k ^ 2 + k ^ 2 * jacobiCn k u ^ 2) := by
  rw [deriv_jacobiCn hk]
  linear_combination jacobiDn k u ^ 2 * jacobiSn_sq_add_jacobiCn_sq k u +
    (1 - jacobiCn k u ^ 2) * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- First-order polynomial ODE for `dn`: `(dn′)² = (1 - dn²)(dn² - (1 - k²))`. -/
theorem deriv_jacobiDn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiDn k) u ^ 2 =
      (1 - jacobiDn k u ^ 2) * (jacobiDn k u ^ 2 - (1 - k ^ 2)) := by
  rw [deriv_jacobiDn hk]
  linear_combination k ^ 2 * jacobiCn k u ^ 2 * jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u -
    (1 - jacobiDn k u ^ 2) * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- First-order polynomial ODE for `sd`: `(sd′)² = (1 - (1 - k²) sd²)(1 + k² sd²)`. -/
theorem deriv_jacobiSd_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSd k) u ^ 2 =
      (1 - (1 - k ^ 2) * jacobiSd k u ^ 2) * (1 + k ^ 2 * jacobiSd k u ^ 2) := by
  have hprod : deriv (jacobiSd k) u = jacobiCd k u * jacobiNd k u := by
    rw [deriv_jacobiSd hk, jacobiCd_def, jacobiNd_def]; ring
  rw [hprod]
  linear_combination jacobiNd k u ^ 2 * jacobiCd_sq_add_compl_mul_jacobiSd_sq hk u -
    (1 - (1 - k ^ 2) * jacobiSd k u ^ 2) * one_add_sq_mul_jacobiSd_sq hk u

/-- First-order polynomial ODE for `nc`: `(nc′)² = (nc² - 1)((1 - k²) nc² + k²)`. -/
theorem deriv_jacobiNc_sq {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    deriv (jacobiNc k) u ^ 2 =
      (jacobiNc k u ^ 2 - 1) * ((1 - k ^ 2) * jacobiNc k u ^ 2 + k ^ 2) := by
  have hprod : deriv (jacobiNc k) u = jacobiSc k u * jacobiDc k u := by
    rw [deriv_jacobiNc hk hu, jacobiSc_def, jacobiDc_def]; ring
  rw [hprod]
  linear_combination -jacobiDc k u ^ 2 * jacobiNc_sq_sub_jacobiSc_sq hu +
    (jacobiNc k u ^ 2 - 1) * jacobiDc_sq_sub_compl_mul_jacobiNc_sq hk.le hu

/-! ### Second-order Duffing ODEs and third derivatives -/

/-- `HasDerivAt` form of the Duffing ODE `sn′′ = -(1 + k²) sn + 2 k² sn³`. -/
theorem hasDerivAt_deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiSn k))
      (-(1 + k ^ 2) * jacobiSn k u + 2 * k ^ 2 * jacobiSn k u ^ 3) u := by
  rw [funext (deriv_jacobiSn hk)]
  refine ((hasDerivAt_jacobiCn hk u).fun_mul (hasDerivAt_jacobiDn hk u)).congr_deriv ?_
  linear_combination -jacobiSn k u * jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u -
    k ^ 2 * jacobiSn k u * jacobiSn_sq_add_jacobiCn_sq k u

/-- **Second-order Duffing ODE for `sn`** (DLMF Table 22.13.1):
`sn′′(u, k) = -(1 + k²) sn(u, k) + 2 k² sn(u, k)³`. -/
theorem iteratedDeriv_two_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 2 (jacobiSn k) u =
      -(1 + k ^ 2) * jacobiSn k u + 2 * k ^ 2 * jacobiSn k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jacobiSn hk u).deriv

/-- `HasDerivAt` form of the third derivative `sn′′′ = (-(1 + k²) + 6 k² sn²) sn′`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 (jacobiSn k))
      ((-(1 + k ^ 2) + 6 * k ^ 2 * jacobiSn k u ^ 2) * deriv (jacobiSn k) u) u := by
  rw [funext (iteratedDeriv_two_jacobiSn hk)]
  have h := (hasDerivAt_jacobiSn hk u).differentiableAt.hasDerivAt
  refine ((h.const_mul (-(1 + k ^ 2))).fun_add
    ((h.fun_pow 3).const_mul (2 * k ^ 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- **Third derivative of `sn`**: `sn′′′(u, k) = (-(1 + k²) + 6 k² sn(u, k)²) sn′(u, k)`. -/
theorem iteratedDeriv_three_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 3 (jacobiSn k) u =
      (-(1 + k ^ 2) + 6 * k ^ 2 * jacobiSn k u ^ 2) * deriv (jacobiSn k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiSn hk u).deriv

/-- `HasDerivAt` form of the Duffing ODE `cn′′ = (2 k² - 1) cn - 2 k² cn³`. -/
theorem hasDerivAt_deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiCn k))
      ((2 * k ^ 2 - 1) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3) u := by
  rw [funext (deriv_jacobiCn hk)]
  refine (((hasDerivAt_jacobiSn hk u).fun_neg).fun_mul (hasDerivAt_jacobiDn hk u)).congr_deriv ?_
  linear_combination k ^ 2 * jacobiCn k u * jacobiSn_sq_add_jacobiCn_sq k u -
    jacobiCn k u * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- **Second-order Duffing ODE for `cn`** (DLMF Table 22.13.1):
`cn′′(u, k) = (2 k² - 1) cn(u, k) - 2 k² cn(u, k)³`. -/
theorem iteratedDeriv_two_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 2 (jacobiCn k) u =
      (2 * k ^ 2 - 1) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jacobiCn hk u).deriv

/-- `HasDerivAt` form of the third derivative `cn′′′ = (2 k² - 1 - 6 k² cn²) cn′`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 (jacobiCn k))
      ((2 * k ^ 2 - 1 - 6 * k ^ 2 * jacobiCn k u ^ 2) * deriv (jacobiCn k) u) u := by
  rw [funext (iteratedDeriv_two_jacobiCn hk)]
  have h := (hasDerivAt_jacobiCn hk u).differentiableAt.hasDerivAt
  refine ((h.const_mul (2 * k ^ 2 - 1)).fun_sub
    ((h.fun_pow 3).const_mul (2 * k ^ 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- **Third derivative of `cn`**: `cn′′′(u, k) = (2 k² - 1 - 6 k² cn(u, k)²) cn′(u, k)`. -/
theorem iteratedDeriv_three_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 3 (jacobiCn k) u =
      (2 * k ^ 2 - 1 - 6 * k ^ 2 * jacobiCn k u ^ 2) * deriv (jacobiCn k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiCn hk u).deriv

/-- `HasDerivAt` form of the Duffing ODE `dn′′ = (2 - k²) dn - 2 dn³`. -/
theorem hasDerivAt_deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiDn k))
      ((2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3) u := by
  rw [funext (deriv_jacobiDn hk)]
  refine (((hasDerivAt_jacobiSn hk u).const_mul (-k ^ 2)).fun_mul
    (hasDerivAt_jacobiCn hk u)).congr_deriv ?_
  linear_combination jacobiDn k u * jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u +
    jacobiDn k u * jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u

/-- **Second-order Duffing ODE for `dn`** (DLMF Table 22.13.1):
`dn′′(u, k) = (2 - k²) dn(u, k) - 2 dn(u, k)³`. -/
theorem iteratedDeriv_two_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 2 (jacobiDn k) u =
      (2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jacobiDn hk u).deriv

/-- `HasDerivAt` form of the third derivative `dn′′′ = (2 - k² - 6 dn²) dn′`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 (jacobiDn k))
      ((2 - k ^ 2 - 6 * jacobiDn k u ^ 2) * deriv (jacobiDn k) u) u := by
  rw [funext (iteratedDeriv_two_jacobiDn hk)]
  have h := (hasDerivAt_jacobiDn hk u).differentiableAt.hasDerivAt
  refine ((h.const_mul (2 - k ^ 2)).fun_sub ((h.fun_pow 3).const_mul 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- **Third derivative of `dn`**: `dn′′′(u, k) = (2 - k² - 6 dn(u, k)²) dn′(u, k)`. -/
theorem iteratedDeriv_three_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 3 (jacobiDn k) u =
      (2 - k ^ 2 - 6 * jacobiDn k u ^ 2) * deriv (jacobiDn k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiDn hk u).deriv

/-- `HasDerivAt` form of the Duffing ODE `sd′′ = (2 k² - 1) sd - 2 k² (1 - k²) sd³`. -/
theorem hasDerivAt_deriv_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiSd k))
      ((2 * k ^ 2 - 1) * jacobiSd k u - 2 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 3) u := by
  have hprod : deriv (jacobiSd k) = fun v ↦ jacobiCd k v * jacobiNd k v := by
    ext v; rw [deriv_jacobiSd hk, jacobiCd_def, jacobiNd_def]; ring
  rw [hprod]
  refine ((hasDerivAt_jacobiCd hk u).fun_mul (hasDerivAt_jacobiNd hk u)).congr_deriv ?_
  have hstep : -(1 - k ^ 2) * jacobiSn k u / jacobiDn k u ^ 2 * jacobiNd k u +
      jacobiCd k u * (k ^ 2 * jacobiSn k u * jacobiCn k u / jacobiDn k u ^ 2) =
      -(1 - k ^ 2) * jacobiSd k u * jacobiNd k u ^ 2 +
        k ^ 2 * jacobiSd k u * jacobiCd k u ^ 2 := by
    rw [jacobiSd_def, jacobiCd_def, jacobiNd_def]; ring
  linear_combination hstep + (1 - k ^ 2) * jacobiSd k u * one_add_sq_mul_jacobiSd_sq hk u +
    k ^ 2 * jacobiSd k u * jacobiCd_sq_add_compl_mul_jacobiSd_sq hk u

/-- **Second-order Duffing ODE for `sd`** (DLMF Table 22.13.1):
`sd′′(u, k) = (2 k² - 1) sd(u, k) - 2 k² (1 - k²) sd(u, k)³`. -/
theorem iteratedDeriv_two_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 2 (jacobiSd k) u =
      (2 * k ^ 2 - 1) * jacobiSd k u - 2 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jacobiSd hk u).deriv

/-- `HasDerivAt` form of the third derivative `sd′′′ = (2 k² - 1 - 6 k² (1 - k²) sd²) sd′`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 (jacobiSd k))
      ((2 * k ^ 2 - 1 - 6 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 2) *
        deriv (jacobiSd k) u) u := by
  rw [funext (iteratedDeriv_two_jacobiSd hk)]
  have h := (hasDerivAt_jacobiSd hk u).differentiableAt.hasDerivAt
  refine ((h.const_mul (2 * k ^ 2 - 1)).fun_sub
    ((h.fun_pow 3).const_mul (2 * k ^ 2 * (1 - k ^ 2)))).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- **Third derivative of `sd`**:
`sd′′′(u, k) = (2 k² - 1 - 6 k² (1 - k²) sd(u, k)²) sd′(u, k)`. -/
theorem iteratedDeriv_three_jacobiSd {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    iteratedDeriv 3 (jacobiSd k) u =
      (2 * k ^ 2 - 1 - 6 * k ^ 2 * (1 - k ^ 2) * jacobiSd k u ^ 2) * deriv (jacobiSd k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiSd hk u).deriv

/-- `HasDerivAt` form of the Duffing ODE `nc′′ = (2 k² - 1) nc + 2 (1 - k²) nc³` away from zeros
of `cn`. -/
theorem hasDerivAt_deriv_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    HasDerivAt (deriv (jacobiNc k))
      ((2 * k ^ 2 - 1) * jacobiNc k u + 2 * (1 - k ^ 2) * jacobiNc k u ^ 3) u := by
  have hprod : HasDerivAt (fun v ↦ jacobiSc k v * jacobiDc k v)
      ((2 * k ^ 2 - 1) * jacobiNc k u + 2 * (1 - k ^ 2) * jacobiNc k u ^ 3) u := by
    refine ((hasDerivAt_jacobiSc hk hu).fun_mul (hasDerivAt_jacobiDc hk hu)).congr_deriv ?_
    have hstep : jacobiDn k u / jacobiCn k u ^ 2 * jacobiDc k u +
        jacobiSc k u * ((1 - k ^ 2) * jacobiSn k u / jacobiCn k u ^ 2) =
        jacobiNc k u * jacobiDc k u ^ 2 + (1 - k ^ 2) * jacobiNc k u * jacobiSc k u ^ 2 := by
      rw [jacobiNc_def, jacobiSc_def, jacobiDc_def]; ring
    linear_combination hstep + jacobiNc k u * jacobiDc_sq_sub_compl_mul_jacobiNc_sq hk.le hu -
      (1 - k ^ 2) * jacobiNc k u * jacobiNc_sq_sub_jacobiSc_sq hu
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_jacobiCn_ne_zero k).mem_nhds hu] with v hv
  rw [deriv_jacobiNc hk hv, jacobiSc_def, jacobiDc_def]; ring

/-- **Second-order Duffing ODE for `nc`** (DLMF Table 22.13.1): away from zeros of `cn`,
`nc′′(u, k) = (2 k² - 1) nc(u, k) + 2 (1 - k²) nc(u, k)³`. -/
theorem iteratedDeriv_two_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    iteratedDeriv 2 (jacobiNc k) u =
      (2 * k ^ 2 - 1) * jacobiNc k u + 2 * (1 - k ^ 2) * jacobiNc k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jacobiNc hk hu).deriv

/-- `HasDerivAt` form of the third derivative `nc′′′ = (2 k² - 1 + 6 (1 - k²) nc²) nc′` away from
zeros of `cn`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    HasDerivAt (iteratedDeriv 2 (jacobiNc k))
      ((2 * k ^ 2 - 1 + 6 * (1 - k ^ 2) * jacobiNc k u ^ 2) * deriv (jacobiNc k) u) u := by
  have h := (hasDerivAt_jacobiNc hk hu).differentiableAt.hasDerivAt
  have hrhs : HasDerivAt
      (fun v ↦ (2 * k ^ 2 - 1) * jacobiNc k v + 2 * (1 - k ^ 2) * jacobiNc k v ^ 3)
      ((2 * k ^ 2 - 1 + 6 * (1 - k ^ 2) * jacobiNc k u ^ 2) * deriv (jacobiNc k) u) u := by
    refine ((h.const_mul (2 * k ^ 2 - 1)).fun_add
      ((h.fun_pow 3).const_mul (2 * (1 - k ^ 2)))).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_jacobiCn_ne_zero k).mem_nhds hu] with v hv
  exact iteratedDeriv_two_jacobiNc hk hv

/-- **Third derivative of `nc`**: away from zeros of `cn`,
`nc′′′(u, k) = (2 k² - 1 + 6 (1 - k²) nc(u, k)²) nc′(u, k)`. -/
theorem iteratedDeriv_three_jacobiNc {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiCn k u ≠ 0) :
    iteratedDeriv 3 (jacobiNc k) u =
      (2 * k ^ 2 - 1 + 6 * (1 - k ^ 2) * jacobiNc k u ^ 2) * deriv (jacobiNc k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiNc hk hu).deriv

/-- **Second-order Duffing ODE for `ds`** (DLMF Table 22.13.1): away from zeros of `sn`,
`ds′′(u, k) = (2 k² - 1) ds(u, k) + 2 ds(u, k)³`. -/
theorem iteratedDeriv_two_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    iteratedDeriv 2 (jacobiDs k) u =
      (2 * k ^ 2 - 1) * jacobiDs k u + 2 * jacobiDs k u ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_jacobiDs hk hu).deriv]
  ring

/-- `HasDerivAt` form of the third derivative `ds′′′ = (2 k² - 1 + 6 ds²) ds′` away from zeros of
`sn`. -/
theorem hasDerivAt_iteratedDeriv_two_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    HasDerivAt (iteratedDeriv 2 (jacobiDs k))
      ((2 * k ^ 2 - 1 + 6 * jacobiDs k u ^ 2) * deriv (jacobiDs k) u) u := by
  have h := (hasDerivAt_jacobiDs hk hu).differentiableAt.hasDerivAt
  have hrhs : HasDerivAt
      (fun v ↦ (2 * k ^ 2 - 1) * jacobiDs k v + 2 * jacobiDs k v ^ 3)
      ((2 * k ^ 2 - 1 + 6 * jacobiDs k u ^ 2) * deriv (jacobiDs k) u) u := by
    refine ((h.const_mul (2 * k ^ 2 - 1)).fun_add ((h.fun_pow 3).const_mul 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_jacobiSn_ne_zero k).mem_nhds hu] with v hv
  exact iteratedDeriv_two_jacobiDs hk hv

/-- **Third derivative of `ds`**: away from zeros of `sn`,
`ds′′′(u, k) = (2 k² - 1 + 6 ds(u, k)²) ds′(u, k)`. -/
theorem iteratedDeriv_three_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hu : jacobiSn k u ≠ 0) :
    iteratedDeriv 3 (jacobiDs k) u =
      (2 * k ^ 2 - 1 + 6 * jacobiDs k u ^ 2) * deriv (jacobiDs k) u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_jacobiDs hk hu).deriv

/-! ### Lemniscatic modulus (`k = √2 / 2`) specializations and concrete witnesses -/

private lemma lemniscatic_modulus_sq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, sq_sqrt zero_le_two]; norm_num

private lemma lemniscatic_modulus_sq_lt_one : (√2 / 2 : ℝ) ^ 2 < 1 := by
  rw [lemniscatic_modulus_sq]; norm_num

/-- `HasDerivAt` form of the lemniscatic cubic ODE `cn′′(u, √2 / 2) = -cn(u, √2 / 2)³`. -/
theorem hasDerivAt_deriv_jacobiCn_lemniscatic (u : ℝ) :
    HasDerivAt (deriv (jacobiCn (√2 / 2))) (-jacobiCn (√2 / 2) u ^ 3) u := by
  refine (hasDerivAt_deriv_jacobiCn lemniscatic_modulus_sq_lt_one u).congr_deriv ?_
  rw [lemniscatic_modulus_sq]; ring

/-- **Lemniscatic cubic ODE for `cn`**: `cn′′(u, √2 / 2) = -cn(u, √2 / 2)³`. -/
theorem iteratedDeriv_two_jacobiCn_lemniscatic (u : ℝ) :
    iteratedDeriv 2 (jacobiCn (√2 / 2)) u = -jacobiCn (√2 / 2) u ^ 3 := by
  rw [iteratedDeriv_two_jacobiCn lemniscatic_modulus_sq_lt_one, lemniscatic_modulus_sq]; ring

/-- **Lemniscatic third derivative of `cn`**:
`cn′′′(u, √2 / 2) = -3 cn(u, √2 / 2)² cn′(u, √2 / 2)`. -/
theorem iteratedDeriv_three_jacobiCn_lemniscatic (u : ℝ) :
    iteratedDeriv 3 (jacobiCn (√2 / 2)) u =
      -3 * jacobiCn (√2 / 2) u ^ 2 * deriv (jacobiCn (√2 / 2)) u := by
  rw [iteratedDeriv_three_jacobiCn lemniscatic_modulus_sq_lt_one, lemniscatic_modulus_sq]; ring

/-- `HasDerivAt` form of the lemniscatic cubic ODE `sd′′(u, √2 / 2) = -(1 / 2) sd(u, √2 / 2)³`. -/
theorem hasDerivAt_deriv_jacobiSd_lemniscatic (u : ℝ) :
    HasDerivAt (deriv (jacobiSd (√2 / 2))) (-(1 / 2) * jacobiSd (√2 / 2) u ^ 3) u := by
  refine (hasDerivAt_deriv_jacobiSd lemniscatic_modulus_sq_lt_one u).congr_deriv ?_
  rw [lemniscatic_modulus_sq]; ring

/-- **Lemniscatic cubic ODE for `sd`**: `sd′′(u, √2 / 2) = -(1 / 2) sd(u, √2 / 2)³`. -/
theorem iteratedDeriv_two_jacobiSd_lemniscatic (u : ℝ) :
    iteratedDeriv 2 (jacobiSd (√2 / 2)) u = -(1 / 2) * jacobiSd (√2 / 2) u ^ 3 := by
  rw [iteratedDeriv_two_jacobiSd lemniscatic_modulus_sq_lt_one, lemniscatic_modulus_sq]; ring

/-- **Lemniscatic third derivative of `sd`**:
`sd′′′(u, √2 / 2) = -(3 / 2) sd(u, √2 / 2)² sd′(u, √2 / 2)`. -/
theorem iteratedDeriv_three_jacobiSd_lemniscatic (u : ℝ) :
    iteratedDeriv 3 (jacobiSd (√2 / 2)) u =
      -(3 / 2) * jacobiSd (√2 / 2) u ^ 2 * deriv (jacobiSd (√2 / 2)) u := by
  rw [iteratedDeriv_three_jacobiSd lemniscatic_modulus_sq_lt_one, lemniscatic_modulus_sq]; ring

/-- `HasDerivAt` form of the lemniscatic cubic ODE `nc′′(u, √2 / 2) = nc(u, √2 / 2)³` away from
zeros of `cn`. -/
theorem hasDerivAt_deriv_jacobiNc_lemniscatic {u : ℝ} (hu : jacobiCn (√2 / 2) u ≠ 0) :
    HasDerivAt (deriv (jacobiNc (√2 / 2))) (jacobiNc (√2 / 2) u ^ 3) u := by
  refine (hasDerivAt_deriv_jacobiNc lemniscatic_modulus_sq_lt_one hu).congr_deriv ?_
  rw [lemniscatic_modulus_sq]; ring

/-- **Lemniscatic cubic ODE for `nc`**: away from zeros of `cn`,
`nc′′(u, √2 / 2) = nc(u, √2 / 2)³`. -/
theorem iteratedDeriv_two_jacobiNc_lemniscatic {u : ℝ} (hu : jacobiCn (√2 / 2) u ≠ 0) :
    iteratedDeriv 2 (jacobiNc (√2 / 2)) u = jacobiNc (√2 / 2) u ^ 3 := by
  rw [iteratedDeriv_two_jacobiNc lemniscatic_modulus_sq_lt_one hu, lemniscatic_modulus_sq]; ring

/-- **Lemniscatic third derivative of `nc`**: away from zeros of `cn`,
`nc′′′(u, √2 / 2) = 3 nc(u, √2 / 2)² nc′(u, √2 / 2)`. -/
theorem iteratedDeriv_three_jacobiNc_lemniscatic {u : ℝ} (hu : jacobiCn (√2 / 2) u ≠ 0) :
    iteratedDeriv 3 (jacobiNc (√2 / 2)) u =
      3 * jacobiNc (√2 / 2) u ^ 2 * deriv (jacobiNc (√2 / 2)) u := by
  rw [iteratedDeriv_three_jacobiNc lemniscatic_modulus_sq_lt_one hu, lemniscatic_modulus_sq]; ring

/-- **Lemniscatic cubic ODE for `ds`**: away from zeros of `sn`,
`ds′′(u, √2 / 2) = 2 ds(u, √2 / 2)³`. -/
theorem iteratedDeriv_two_jacobiDs_lemniscatic {u : ℝ} (hu : jacobiSn (√2 / 2) u ≠ 0) :
    iteratedDeriv 2 (jacobiDs (√2 / 2)) u = 2 * jacobiDs (√2 / 2) u ^ 3 := by
  rw [iteratedDeriv_two_jacobiDs lemniscatic_modulus_sq_lt_one hu, lemniscatic_modulus_sq]; ring

/-- **Lemniscatic third derivative of `ds`**: away from zeros of `sn`,
`ds′′′(u, √2 / 2) = 6 ds(u, √2 / 2)² ds′(u, √2 / 2)`. -/
theorem iteratedDeriv_three_jacobiDs_lemniscatic {u : ℝ} (hu : jacobiSn (√2 / 2) u ≠ 0) :
    iteratedDeriv 3 (jacobiDs (√2 / 2)) u =
      6 * jacobiDs (√2 / 2) u ^ 2 * deriv (jacobiDs (√2 / 2)) u := by
  rw [iteratedDeriv_three_jacobiDs lemniscatic_modulus_sq_lt_one hu, lemniscatic_modulus_sq]; ring

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `sn` evaluates to `1`. -/
theorem jacobiSn_legendreK_lemniscatic : jacobiSn (√2 / 2) (legendreK (√2 / 2)) = 1 :=
  jacobiSn_legendreK lemniscatic_modulus_sq_lt_one

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `cn` evaluates to `0`. -/
theorem jacobiCn_legendreK_lemniscatic : jacobiCn (√2 / 2) (legendreK (√2 / 2)) = 0 :=
  jacobiCn_legendreK lemniscatic_modulus_sq_lt_one

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `dn` evaluates to `√2 / 2`. -/
theorem jacobiDn_legendreK_lemniscatic : jacobiDn (√2 / 2) (legendreK (√2 / 2)) = √2 / 2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [jacobiDn_legendreK lemniscatic_modulus_sq_lt_one, lemniscatic_modulus_sq,
    show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, sqrt_inv]
  field_simp; exact (sq_sqrt zero_le_two).symm

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `ds` evaluates to `√2 / 2`. -/
theorem jacobiDs_legendreK_lemniscatic : jacobiDs (√2 / 2) (legendreK (√2 / 2)) = √2 / 2 := by
  rw [jacobiDs_def, jacobiDn_legendreK_lemniscatic, jacobiSn_legendreK_lemniscatic, div_one]

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `sd` evaluates to `√2`. -/
theorem jacobiSd_legendreK_lemniscatic : jacobiSd (√2 / 2) (legendreK (√2 / 2)) = √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [jacobiSd_def, jacobiSn_legendreK_lemniscatic, jacobiDn_legendreK_lemniscatic]
  field_simp; exact (sq_sqrt zero_le_two).symm

/-- At the lemniscatic quarter-period `K(√2 / 2)`, `nd` evaluates to `√2`. -/
theorem jacobiNd_legendreK_lemniscatic : jacobiNd (√2 / 2) (legendreK (√2 / 2)) = √2 := by
  rw [jacobiNd_def, ← one_div, ← jacobiSn_legendreK_lemniscatic, ← jacobiSd_def,
    jacobiSd_legendreK_lemniscatic]

/-- At the origin, `nc(0, √2 / 2) = 1`. -/
theorem jacobiNc_zero_lemniscatic : jacobiNc (√2 / 2) 0 = 1 := jacobiNc_zero (√2 / 2)

/-- `sn(K(√2 / 2), √2 / 2) ≠ 0`, witnessing that `K(√2 / 2)` avoids the poles of `ds`. -/
theorem jacobiSn_legendreK_lemniscatic_ne_zero :
    jacobiSn (√2 / 2) (legendreK (√2 / 2)) ≠ 0 := by
  rw [jacobiSn_legendreK_lemniscatic]; exact one_ne_zero

/-- `cn(0, √2 / 2) ≠ 0`, witnessing that `0` avoids the poles of `nc`. -/
theorem jacobiCn_zero_lemniscatic_ne_zero : jacobiCn (√2 / 2) 0 ≠ 0 := by
  rw [jacobiCn_zero]; exact one_ne_zero

/-- `sd(K(√2 / 2), √2 / 2) ≠ 0`, witnessing non-constancy of `sd(·, √2 / 2)`. -/
theorem jacobiSd_legendreK_lemniscatic_ne_zero :
    jacobiSd (√2 / 2) (legendreK (√2 / 2)) ≠ 0 := by
  rw [jacobiSd_legendreK_lemniscatic]; positivity

/-- `ds(K(√2 / 2), √2 / 2) ≠ 0`. -/
theorem jacobiDs_legendreK_lemniscatic_ne_zero :
    jacobiDs (√2 / 2) (legendreK (√2 / 2)) ≠ 0 := by
  rw [jacobiDs_legendreK_lemniscatic]; positivity

/-- At `u = 0`, `nc′′(0, √2 / 2) = 1`, witnessing local non-constancy of `nc(·, √2 / 2)`. -/
theorem iteratedDeriv_two_jacobiNc_zero_lemniscatic :
    iteratedDeriv 2 (jacobiNc (√2 / 2)) 0 = 1 := by
  rw [iteratedDeriv_two_jacobiNc_lemniscatic jacobiCn_zero_lemniscatic_ne_zero,
    jacobiNc_zero_lemniscatic, one_pow]

/-- At `u = K(√2 / 2)`, `ds′′(K(√2 / 2), √2 / 2) = √2 / 2`, witnessing local non-constancy of
`ds(·, √2 / 2)`. -/
theorem iteratedDeriv_two_jacobiDs_legendreK_lemniscatic :
    iteratedDeriv 2 (jacobiDs (√2 / 2)) (legendreK (√2 / 2)) = √2 / 2 := by
  rw [iteratedDeriv_two_jacobiDs_lemniscatic jacobiSn_legendreK_lemniscatic_ne_zero,
    jacobiDs_legendreK_lemniscatic]
  linear_combination (√2 / 4) * sq_sqrt zero_le_two

end TauCeti.Real
