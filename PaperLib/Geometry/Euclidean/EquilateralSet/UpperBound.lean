module

public import PaperLib.Geometry.Euclidean.EquilateralSet.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exact Equilateral Dimension of Inner Product Spaces and $\ell_p^n$ for $2 \le p \le 4$

This module establishes the exact equilateral dimension $e(\ell_p^n) = n + 1$ across the entire
exponent interval $2 \le p \le 4$, resolving the Kusner property affirmatively on $[2, 4]$:

- **Finite-dimensional real inner product spaces ($p = 2$)**: translating and normalizing an
  equilateral configuration at a reference vertex produces vectors whose Gram matrix
  $\frac{1}{2}(I_k + J_k)$ is strictly positive definite, yielding linear independence and
  `S.encard ≤ Module.finrank ℝ E + 1`
  (`PaperLib.Metric.encard_le_finrank_add_one_of_isEquilateral`), together with the exact
  evaluations `PaperLib.Metric.equilateralDim_innerProductSpace`,
  `PaperLib.Metric.equilateralDim_euclideanSpace`, and `PaperLib.Metric.equilateralDim_piLp_two`.
- **Swanepoel's quartic theorem ($p = 4$)**: for $m + 1 > n + 1$ distinct equilateral points in
  $\ell_4^n$, choosing a nonzero kernel vector $\lambda$ annihilating both constant and linear
  coordinate moments makes $\sum_{i,j} \lambda_i \lambda_j \|x_i - x_j\|_4^4 =
  -r^4 \sum_i \lambda_i^2 < 0$ while coordinatewise binomial expansion equals
  $6 \sum_c (\sum_i \lambda_i x_{i,c}^2)^2 \ge 0$, proving
  `PaperLib.Metric.equilateralDim_piLp_four`.
- **Lévy–Schoenberg cosine integral and Ge–Xu–Zhou theorem ($2 < p < 4$)**: second-order cosine
  Taylor remainder bounds (`PaperLib.Real.cos_sub_one_add_half_sq_nonneg`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_half_sq`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_pow_four_div`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_min`), Lebesgue integrability on $(0, \infty)$
  (`PaperLib.Real.integrableOn_cos_sub_one_add_half_sq_div_rpow`), strict positivity of the
  Lévy–Schoenberg constant `PaperLib.Real.levySchoenbergConst`
  (`PaperLib.Real.levySchoenbergConst_pos`), and the homogeneity identity
  `PaperLib.Real.integral_cos_sub_one_add_half_sq_div_rpow` yield conditional nonnegativity of
  $\sum_{i,j} \lambda_i \lambda_j \|x_i - x_j\|_p^p$ on zero-sum zero-barycenter weights and
  prove `PaperLib.Metric.equilateralDim_piLp_eq_add_one_of_mem_Ioo`.
- **Unified $[2, 4]$ evaluation and Kusner property**:
  `PaperLib.Metric.equilateralDim_piLp_eq_add_one_of_mem_Icc`,
  `PaperLib.Metric.encard_le_add_one_of_isEquilateral_piLp`, and
  `PaperLib.Metric.kusnerProperty_of_mem_Icc`.

## Main definitions

- `PaperLib.Real.levySchoenbergConst`

## Main results

- `PaperLib.Metric.encard_le_finrank_add_one_of_isEquilateral`,
  `PaperLib.Metric.equilateralDim_innerProductSpace`,
  `PaperLib.Metric.equilateralDim_euclideanSpace`, `PaperLib.Metric.equilateralDim_piLp_two`
- `PaperLib.Metric.equilateralDim_piLp_four`
- `PaperLib.Real.cos_sub_one_add_half_sq_nonneg`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_half_sq`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_pow_four_div`,
  `PaperLib.Real.cos_sub_one_add_half_sq_le_min`,
  `PaperLib.Real.integrableOn_cos_sub_one_add_half_sq_div_rpow`,
  `PaperLib.Real.levySchoenbergConst_pos`,
  `PaperLib.Real.integral_cos_sub_one_add_half_sq_div_rpow`
- `PaperLib.Metric.equilateralDim_piLp_eq_add_one_of_mem_Ioo`,
  `PaperLib.Metric.equilateralDim_piLp_eq_add_one_of_mem_Icc`,
  `PaperLib.Metric.encard_le_add_one_of_isEquilateral_piLp`,
  `PaperLib.Metric.kusnerProperty_of_mem_Icc`

## References

- I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc.
  (1938), DOI `10.1090/s0002-9947-1938-1501980-0`.
- J. Bretagnolle, D. Dacunha-Castelle, and J.-L. Krivine, *Lois stables et espaces $L^p$*,
  Lecture Notes in Math., Springer, Berlin, 1967, DOI `10.1007/bfb0061106`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer-Verlag, Berlin, 1997,
  DOI `10.1007/978-3-642-04295-9`.
- J. Matoušek, *Lectures on Discrete Geometry*, Grad. Texts in Math. **212**, Springer, New York,
  2002, DOI `10.1007/978-1-4613-0039-7`.
- K. J. Swanepoel, *A problem of Kusner on equilateral sets*, Arch. Math. (Basel) **83** (2004),
  164–170, DOI `10.1007/s00013-003-4840-8`.
* Nathan Xiong, *Kusner's conjecture is false for $p>4$*, arXiv:2609.14794 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Zero-Sum Zero-Barycenter Annihilator and Equilateral Quadratic-Form Helpers -/

namespace PaperLib

section KernelHelpers

/-- If `d < m`, any family of `m + 1` vectors in `Fin d → ℝ` admits a nonzero real weight vector
`w : Fin (m + 1) → ℝ` with strictly positive sum of squares, zero total sum, and zero weighted
first moment in every coordinate. -/
private lemma exists_zero_sum_annihilator {m d : ℕ} (hdm : d < m)
    (x : Fin (m + 1) → Fin d → ℝ) :
    ∃ w : Fin (m + 1) → ℝ,
      0 < (∑ i, w i ^ 2) ∧ (∑ i, w i) = 0 ∧ ∀ c : Fin d, (∑ i, w i * x i c) = 0 := by
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ) :=
    { toFun := fun w ↦ (∑ i, w i, fun c ↦ ∑ i, w i * x i c)
      map_add' := fun u v ↦
        Prod.ext (by simp [Finset.sum_add_distrib])
          (funext fun c ↦ by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun a u ↦
        Prod.ext (by simp [Finset.mul_sum])
          (funext fun c ↦ by simp [mul_assoc, Finset.mul_sum]) }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnot_inj
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hw_sq_pos : 0 < ∑ i, w i ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) ?_
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀)
  have hprod := Prod.ext_iff.mp hw_ker
  exact ⟨w, hw_sq_pos, hprod.1, fun c ↦ congr_fun hprod.2 c⟩

/-- For a kernel `D` vanishing on the diagonal and constant equal to `C` off the diagonal, any
zero-sum weight vector `w` satisfies `∑ i, ∑ j, w i * w j * D i j = -C * ∑ i, w i ^ 2`. -/
private lemma sum_mul_offDiag_eq_neg_mul_sum_sq {k : ℕ} {w : Fin k → ℝ} (hw : (∑ i, w i) = 0)
    {D : Fin k → Fin k → ℝ} {C : ℝ} (hdiag : ∀ i, D i i = 0)
    (hoff : ∀ i j, i ≠ j → D i j = C) :
    (∑ i, ∑ j, w i * w j * D i j) = -C * ∑ i, w i ^ 2 := by
  have hentry : ∀ i j : Fin k,
      w i * w j * D i j = C * (w i * w j) - if j = i then C * w i ^ 2 else 0 := by
    intro i j
    rcases eq_or_ne j i with rfl | hne
    · simp [hdiag, sq]
    · simp [hne, hoff i j hne.symm, mul_comm]
  calc
    (∑ i, ∑ j, w i * w j * D i j)
      = ∑ i, ∑ j, (C * (w i * w j) - if j = i then C * w i ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j
    _ = ∑ i, (C * w i * (∑ j, w j) - C * w i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i]
        simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    _ = -C * ∑ i, w i ^ 2 := by
        simp [hw, Finset.mul_sum]

private lemma natCast_succ_succ_le_of_add_one_lt {n : ℕ} {b : ℕ∞} (h : (n : ℕ∞) + 1 < b) :
    ((n + 2 : ℕ) : ℕ∞) ≤ b := by
  cases b with
  | top => exact le_top
  | coe m =>
    have hm : n + 1 < m := by exact_mod_cast h
    exact_mod_cast Nat.succ_le_of_lt hm

/-- General criterion reducing the upper bound
`PaperLib.Metric.equilateralDim (PiLp (ENNReal.ofReal p) ...) ≤ n + 1` for `p ≥ 1` to conditional
nonnegativity of the one-dimensional `|u_i - u_j| ^ p` quadratic form on weights annihilating
constants and linear functions. -/
private lemma equilateralDim_piLp_le_add_one_of_nonneg_double_sum {p : ℝ} (hp : 1 ≤ p)
    (hquad : ∀ (m : ℕ) (w u : Fin (m + 1) → ℝ),
      (∑ i, w i) = 0 → (∑ i, w i * u i) = 0 →
      0 ≤ ∑ i, ∑ j, w i * w j * |u i - u j| ^ p)
    (n : ℕ) :
    PaperLib.Metric.equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) ≤
      (n : ℕ∞) + 1 := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have : Fact (1 ≤ q) := ⟨by simpa [q] using hp⟩
  rw [PaperLib.Metric.equilateralDim_le_iff]
  intro S hS
  by_contra! hlt
  have hcard : ((n + 2 : ℕ) : ℕ∞) ≤ S.encard := natCast_succ_succ_le_of_add_one_lt hlt
  let m : ℕ := n + 1
  obtain ⟨x, hxS, hx_inj⟩ := (Set.le_encard_iff_exists_fin_injective S (m + 1)).mp hcard
  obtain ⟨r, hr_pos, hr⟩ := PaperLib.Metric.isEquilateral_iff_exists_pos.mp hS
  obtain ⟨w, hw_sq, hw_sum, hw_coord⟩ :=
    exists_zero_sum_annihilator (by omega : n < m) (fun i c ↦ x i c)
  let D : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ ∑ c : Fin n, |x i c - x j c| ^ p
  have hD_diag : ∀ i, D i i = 0 := fun i ↦ by
    simp [D, Real.zero_rpow hp_pos.ne']
  have hD_off : ∀ i j, i ≠ j → D i j = r ^ p := by
    intro i j hij
    have hd : dist (x i) (x j) = r :=
      PaperLib.Metric.isEquilateralWith_iff.mp hr (hxS i) (hxS j) (hx_inj.ne hij)
    rw [PiLp.dist_eq_sum (by rw [hq_toReal]; exact hp_pos), hq_toReal] at hd
    have hsum_eq : (∑ c : Fin n, dist (x i c) (x j c) ^ p) = D i j := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Real.dist_eq]
    rw [hsum_eq] at hd
    have hD_nonneg : 0 ≤ D i j :=
      Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    rw [← hd, one_div, Real.rpow_inv_rpow hD_nonneg hp_pos.ne']
  have hneg : (∑ i, ∑ j, w i * w j * D i j) < 0 := by
    rw [sum_mul_offDiag_eq_neg_mul_sum_sq hw_sum hD_diag hD_off]
    have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
    nlinarith
  have hnonneg : 0 ≤ ∑ i, ∑ j, w i * w j * D i j := by
    have hswap : (∑ i, ∑ j, w i * w j * D i j) =
        ∑ c : Fin n, ∑ i, ∑ j, w i * w j * |x i c - x j c| ^ p := by
      simp_rw [D, Finset.mul_sum]
      calc
        (∑ i, ∑ j, ∑ c, w i * w j * |x i c - x j c| ^ p)
          = ∑ i, ∑ c, ∑ j, w i * w j * |x i c - x j c| ^ p :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ c, ∑ i, ∑ j, w i * w j * |x i c - x j c| ^ p := Finset.sum_comm
    rw [hswap]
    exact Finset.sum_nonneg fun c _ ↦ hquad m w (fun i ↦ x i c) hw_sum (hw_coord c)
  linarith

end KernelHelpers

end PaperLib

/-! ### 2. Exact Equilateral Dimension of Finite-Dimensional Real Inner Product Spaces -/

namespace PaperLib.Metric

section InnerProductSpace

/-- Every equilateral subset `S` of a finite-dimensional real inner product space `E` has extended
cardinality at most `Module.finrank ℝ E + 1`: normalizing `k` vertices against a reference vertex
yields a family with Gram matrix `(I_k + J_k) / 2`, which is linearly independent in `E`. -/
theorem encard_le_finrank_add_one_of_isEquilateral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsEquilateral S) :
    S.encard ≤ Module.finrank ℝ E + 1 := by
  set d := Module.finrank ℝ E
  by_contra! hlt
  have hcard : ((d + 2 : ℕ) : ℕ∞) ≤ S.encard := natCast_succ_succ_le_of_add_one_lt hlt
  obtain ⟨x, hxS, hx_inj⟩ := (Set.le_encard_iff_exists_fin_injective S (d + 2)).mp hcard
  obtain ⟨r, hr_pos, hr⟩ := isEquilateral_iff_exists_pos.mp hS
  let u : Fin (d + 1) → E := fun i ↦ r⁻¹ • (x i.succ - x 0)
  have hu_norm : ∀ i : Fin (d + 1), ‖u i‖ = 1 := by
    intro i
    have hne : x i.succ ≠ x 0 := hx_inj.ne (Fin.succ_ne_zero i)
    have hd : ‖x i.succ - x 0‖ = r := by
      simpa [dist_eq_norm] using isEquilateralWith_iff.mp hr (hxS i.succ) (hxS 0) hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hd,
      inv_mul_cancel₀ hr_pos.ne']
  have hu_sub_norm : ∀ {i j : Fin (d + 1)}, i ≠ j → ‖u i - u j‖ = 1 := by
    intro i j hij
    have hsub : u i - u j = r⁻¹ • (x i.succ - x j.succ) := by
      simp only [u, ← smul_sub, sub_sub_sub_cancel_right]
    have hne : x i.succ ≠ x j.succ := hx_inj.ne ((Fin.succ_injective _).ne hij)
    have hd : ‖x i.succ - x j.succ‖ = r := by
      simpa [dist_eq_norm] using isEquilateralWith_iff.mp hr (hxS i.succ) (hxS j.succ) hne
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hd,
      inv_mul_cancel₀ hr_pos.ne']
  have hgram : ∀ i j : Fin (d + 1), 2 * ⟪u i, u j⟫ = 1 + if j = i then 1 else 0 := by
    intro i j
    rcases eq_or_ne j i with rfl | hne
    · rw [real_inner_self_eq_norm_sq, hu_norm j]
      norm_num
    · have hnsq := norm_sub_sq_real (u i) (u j)
      rw [hu_sub_norm hne.symm, hu_norm i, hu_norm j] at hnsq
      simp only [hne, ↓reduceIte, add_zero]
      linarith
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have h0 : 2 * ⟪∑ i, c i • u i, ∑ j, c j • u j⟫ = 0 := by simp [hc]
    have hexp : 2 * ⟪∑ i, c i • u i, ∑ j, c j • u j⟫ = (∑ i, c i) ^ 2 + ∑ i, c i ^ 2 := by
      rw [sum_inner, Finset.mul_sum]
      calc
        (∑ i, 2 * ⟪c i • u i, ∑ j, c j • u j⟫)
          = ∑ i, ∑ j, c i * c j * (2 * ⟪u i, u j⟫) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
        _ = ∑ i, ∑ j, (c i * c j + if j = i then c i ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hgram i j]
            split_ifs with hji
            · subst hji; ring
            · ring
        _ = (∑ i, c i) ^ 2 + ∑ i, c i ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum,
              Finset.sum_ite_eq' Finset.univ]
            simp [sq]
    rw [hexp] at h0
    have hci_le : c i₀ ^ 2 ≤ ∑ i, c i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
    have hci_sq_zero : c i₀ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (∑ i, c i)]) (sq_nonneg (c i₀))
    exact sq_eq_zero_iff.mp hci_sq_zero
  have hcard_le := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  omega

/-- Every finite-dimensional real inner product space `E` has exact equilateral dimension
`Module.finrank ℝ E + 1`. -/
theorem equilateralDim_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    equilateralDim E = Module.finrank ℝ E + 1 := by
  refine le_antisymm (equilateralDim_le_iff.mpr fun _ hS ↦
    encard_le_finrank_add_one_of_isEquilateral hS) ?_
  set d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ᵢ E := (stdOrthonormalBasis ℝ E).repr.symm.toIsometryEquiv
  have hlow := add_one_le_equilateralDim_piLp (by norm_num : (1 : ℝ) ≤ 2) d
  rw [ENNReal.ofReal_ofNat] at hlow
  exact hlow.trans_eq (PaperLib.IsometryEquiv.equilateralDim_eq e)

/-- Euclidean `n`-space `EuclideanSpace ℝ (Fin n)` has exact equilateral dimension `n + 1`. -/
@[simp]
theorem equilateralDim_euclideanSpace (n : ℕ) :
    equilateralDim (EuclideanSpace ℝ (Fin n)) = (n : ℕ∞) + 1 := by
  rw [equilateralDim_innerProductSpace, finrank_euclideanSpace_fin]

/-- Finite-dimensional $\ell_2^n$ (`PiLp (ENNReal.ofReal 2) (fun _ : Fin n ↦ ℝ)`) has exact
equilateral dimension `n + 1`. -/
theorem equilateralDim_piLp_two (n : ℕ) :
    equilateralDim (PiLp (ENNReal.ofReal 2) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1 := by
  rw [ENNReal.ofReal_ofNat]
  exact equilateralDim_euclideanSpace n

end InnerProductSpace

/-! ### 3. Swanepoel's Quartic Theorem ($p = 4$) -/

section Quartic

private lemma sum_mul_sub_pow_four_eq {k : ℕ} {w u : Fin k → ℝ} (hw0 : (∑ i, w i) = 0)
    (hw1 : (∑ i, w i * u i) = 0) :
    (∑ i, ∑ j, w i * w j * (u i - u j) ^ 4) = 6 * (∑ i, w i * u i ^ 2) ^ 2 := by
  calc
    (∑ i, ∑ j, w i * w j * (u i - u j) ^ 4)
      = ∑ i, ∑ j, ((w i * u i ^ 4) * w j + (-4 * (w i * u i ^ 3)) * (w j * u j) +
          (6 * (w i * u i ^ 2)) * (w j * u j ^ 2) + (-4 * (w i * u i)) * (w j * u j ^ 3) +
          w i * (w j * u j ^ 4)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i, w i * u i ^ 4) * (∑ j, w j) +
          (∑ i, -4 * (w i * u i ^ 3)) * (∑ j, w j * u j) +
          (∑ i, 6 * (w i * u i ^ 2)) * (∑ j, w j * u j ^ 2) +
          (∑ i, -4 * (w i * u i)) * (∑ j, w j * u j ^ 3) +
          (∑ i, w i) * (∑ j, w j * u j ^ 4) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    _ = 6 * (∑ i, w i * u i ^ 2) ^ 2 := by
        simp only [← Finset.mul_sum, hw0, hw1, mul_zero, zero_mul, add_zero, zero_add]
        ring

/-- **Swanepoel's quartic theorem**: for every `n : ℕ`, the equilateral dimension of $\ell_4^n$
(`PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ)`) equals `n + 1`. -/
theorem equilateralDim_piLp_four (n : ℕ) :
    equilateralDim (PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1 := by
  refine le_antisymm ?_ (add_one_le_equilateralDim_piLp (by norm_num : (1 : ℝ) ≤ 4) n)
  refine equilateralDim_piLp_le_add_one_of_nonneg_double_sum (by norm_num : (1 : ℝ) ≤ 4) ?_ n
  intro m w u hw0 hw1
  have habs : ∀ i j : Fin (m + 1), |u i - u j| ^ (4 : ℝ) = (u i - u j) ^ 4 := by
    intro i j
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) (u i - u j)
  simp_rw [habs]
  rw [sum_mul_sub_pow_four_eq hw0 hw1]
  positivity

end Quartic

end PaperLib.Metric

/-! ### 4. Second-Order Cosine Remainder Bounds and Lévy–Schoenberg Integral -/

namespace PaperLib.Real

section LevySchoenberg

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun y ↦ (hf y).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun y hy ↦ ?_
    rw [(hf y).deriv]
    exact hf' y (interior_subset hy)
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have hx_mem : x ∈ Set.Ici 0 := hx
  simpa [hf0] using hmono h0_mem hx_mem hx

private lemma cos_sub_one_add_half_sq_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - 1 + x ^ 2 / 2 := by
  refine nonneg_of_hasDerivAt_nonneg (fun y ↦ Real.cos y - 1 + y ^ 2 / 2)
    (fun y ↦ y - Real.sin y) (by norm_num) ?_ ?_ hx
  · intro y
    convert ((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2) using 1
    norm_num
    ring
  · intro y hy
    linarith [Real.sin_le hy]

private lemma sin_sub_add_cube_div_six_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - x + x ^ 3 / 6 := by
  refine nonneg_of_hasDerivAt_nonneg (fun y ↦ Real.sin y - y + y ^ 3 / 6)
    (fun y ↦ Real.cos y - 1 + y ^ 2 / 2) (by norm_num) ?_ ?_ hx
  · intro y
    convert ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
      ((hasDerivAt_pow 3 y).div_const 6) using 1
    · ext z; simp
    · norm_num; ring
  · exact fun _ hy ↦ cos_sub_one_add_half_sq_nonneg_of_nonneg hy

/-- Nonnegativity of the second-order Taylor remainder of `Real.cos`: for every `θ : ℝ`,
`0 ≤ Real.cos θ - 1 + θ ^ 2 / 2`. -/
theorem cos_sub_one_add_half_sq_nonneg (θ : ℝ) : 0 ≤ Real.cos θ - 1 + θ ^ 2 / 2 := by
  have h := cos_sub_one_add_half_sq_nonneg_of_nonneg (abs_nonneg θ)
  rwa [Real.cos_abs, sq_abs] at h

/-- Quadratic upper bound on the second-order Taylor remainder of `Real.cos`: for every `θ : ℝ`,
`Real.cos θ - 1 + θ ^ 2 / 2 ≤ θ ^ 2 / 2`. -/
theorem cos_sub_one_add_half_sq_le_half_sq (θ : ℝ) :
    Real.cos θ - 1 + θ ^ 2 / 2 ≤ θ ^ 2 / 2 := by
  linarith [Real.cos_le_one θ]

/-- Quartic upper bound on the second-order Taylor remainder of `Real.cos`: for every `θ : ℝ`,
`Real.cos θ - 1 + θ ^ 2 / 2 ≤ θ ^ 4 / 24`. -/
theorem cos_sub_one_add_half_sq_le_pow_four_div (θ : ℝ) :
    Real.cos θ - 1 + θ ^ 2 / 2 ≤ θ ^ 4 / 24 := by
  have hnonneg : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ x ^ 4 / 24 - (Real.cos x - 1 + x ^ 2 / 2) := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg (fun y ↦ y ^ 4 / 24 - (Real.cos y - 1 + y ^ 2 / 2))
      (fun y ↦ Real.sin y - y + y ^ 3 / 6) (by norm_num) ?_ ?_ hx
    · intro y
      have hd1 := (hasDerivAt_pow 4 y).div_const 24
      have hd2 := ((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2)
      convert hd1.sub hd2 using 1
      norm_num
      ring
    · exact fun _ hy ↦ sin_sub_add_cube_div_six_nonneg_of_nonneg hy
  have h := hnonneg (abs_nonneg θ)
  have habs4 : |θ| ^ 4 = θ ^ 4 := Even.pow_abs (by decide) θ
  rw [habs4, Real.cos_abs, sq_abs] at h
  linarith

/-- Combined quadratic-and-quartic envelope bound on `Real.cos θ - 1 + θ ^ 2 / 2`. -/
theorem cos_sub_one_add_half_sq_le_min (θ : ℝ) :
    Real.cos θ - 1 + θ ^ 2 / 2 ≤ min (θ ^ 2 / 2) (θ ^ 4 / 24) :=
  le_min (cos_sub_one_add_half_sq_le_half_sq θ) (cos_sub_one_add_half_sq_le_pow_four_div θ)

private lemma integrableOn_cos_sub_one_add_half_sq_div_rpow_one {p : ℝ} (hp₂ : 2 < p)
    (hp₄ : p < 4) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (Real.cos t - 1 + t ^ 2 / 2) / t ^ (p + 1))
      (Set.Ioi 0) MeasureTheory.volume := by
  let g : ℝ → ℝ := fun t ↦ (Real.cos t - 1 + t ^ 2 / 2) / t ^ (p + 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦ (Real.rpow_pos_of_pos ht (p + 1)).ne'
    · exact ((Real.continuous_cos.sub continuous_const).add
        ((continuous_pow 2).div_const 2)).continuousOn
    · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)
  have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦
    div_nonneg (cos_sub_one_add_half_sq_nonneg t) (Real.rpow_pos_of_pos ht (p + 1)).le
  have h_union : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← h_union]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hbound_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 / 24 : ℝ) * t ^ (3 - p))
        (Set.Ioc 0 1) MeasureTheory.volume := by
      have hint := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < 3 - p)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
      exact hint.const_mul (1 / 24)
    refine hbound_int.mono'
      ((hg_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hg_nonneg t ht.1)]
    calc
      g t ≤ (t ^ 4 / 24) / t ^ (p + 1) := by
        exact div_le_div_of_nonneg_right (cos_sub_one_add_half_sq_le_pow_four_div t)
          (Real.rpow_pos_of_pos ht.1 (p + 1)).le
      _ = (1 / 24 : ℝ) * (t ^ (4 : ℝ) / t ^ (p + 1)) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      _ = (1 / 24 : ℝ) * t ^ (3 - p) := by
        rw [← Real.rpow_sub ht.1, show (4 : ℝ) - (p + 1) = 3 - p by ring]
  · have hbound_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (1 - p))
        (Set.Ioi 1) MeasureTheory.volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - p < -1) zero_lt_one).const_mul (1 / 2)
    have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
    refine hbound_int.mono' ((hg_cont.mono hsub).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (hg_nonneg t ht0)]
    calc
      g t ≤ (t ^ 2 / 2) / t ^ (p + 1) := by
        exact div_le_div_of_nonneg_right (cos_sub_one_add_half_sq_le_half_sq t)
          (Real.rpow_pos_of_pos ht0 (p + 1)).le
      _ = (1 / 2 : ℝ) * (t ^ (2 : ℝ) / t ^ (p + 1)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      _ = (1 / 2 : ℝ) * t ^ (1 - p) := by
        rw [← Real.rpow_sub ht0, show (2 : ℝ) - (p + 1) = 1 - p by ring]

/-- The **Lévy–Schoenberg constant** $C_p = \int_0^\infty (\cos t - 1 + t^2 / 2)\, t^{-p-1}\, dt$,
positive and finite for $2 < p < 4$. -/
noncomputable def levySchoenbergConst (p : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.cos t - 1 + t ^ 2 / 2) / t ^ (p + 1)

theorem levySchoenbergConst_def (p : ℝ) :
    levySchoenbergConst p =
      ∫ t in Set.Ioi (0 : ℝ), (Real.cos t - 1 + t ^ 2 / 2) / t ^ (p + 1) := by
  rfl

/-- For every `2 < p < 4`, the Lévy–Schoenberg constant `PaperLib.Real.levySchoenbergConst p` is
strictly positive. -/
theorem levySchoenbergConst_pos {p : ℝ} (hp₂ : 2 < p) (hp₄ : p < 4) :
    0 < levySchoenbergConst p := by
  rw [levySchoenbergConst_def]
  let g : ℝ → ℝ := fun t ↦ (Real.cos t - 1 + t ^ 2 / 2) / t ^ (p + 1)
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_cos_sub_one_add_half_sq_div_rpow_one hp₂ hp₄
  have hsub : Set.Icc (3 : ℝ) 4 ⊆ Set.Ioi 0 := fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
  have hle_total : (∫ t in Set.Icc (3 : ℝ) 4, g t) ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine MeasureTheory.setIntegral_mono_set hg_int ?_ hsub.eventuallySubset
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (cos_sub_one_add_half_sq_nonneg t) (Real.rpow_pos_of_pos ht (p + 1)).le
  let c : ℝ := (5 / 2 : ℝ) / (4 : ℝ) ^ (p + 1)
  have hc_pos : 0 < c := div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) (p + 1))
  have hc_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc 3 4) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle_icc : (∫ _ in Set.Icc (3 : ℝ) 4, c) ≤ ∫ t in Set.Icc (3 : ℝ) 4, g t := by
    refine MeasureTheory.setIntegral_mono_on hc_int (hg_int.mono_set hsub) measurableSet_Icc ?_
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hnum : (5 / 2 : ℝ) ≤ Real.cos t - 1 + t ^ 2 / 2 := by
      have hsq : (9 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
      linarith [Real.neg_one_le_cos t]
    have hden : t ^ (p + 1) ≤ (4 : ℝ) ^ (p + 1) :=
      Real.rpow_le_rpow ht_pos.le ht.2 (by linarith)
    calc
      c = (5 / 2 : ℝ) / (4 : ℝ) ^ (p + 1) := rfl
      _ ≤ (5 / 2 : ℝ) / t ^ (p + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos ht_pos (p + 1)) hden
      _ ≤ g t :=
        div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos ht_pos (p + 1)).le
  have hconst_eval : (∫ _ in Set.Icc (3 : ℝ) 4, c) = c := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc]
    norm_num
  linarith

private lemma integrableOn_and_integral_cos_sub_one_add_half_sq_div_rpow {p : ℝ} (hp₂ : 2 < p)
    (hp₄ : p < 4) (u : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1))
      (Set.Ioi 0) MeasureTheory.volume ∧
      (∫ t in Set.Ioi (0 : ℝ), (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1)) =
        levySchoenbergConst p * |u| ^ p := by
  have hg₁ := integrableOn_cos_sub_one_add_half_sq_div_rpow_one hp₂ hp₄
  rcases eq_or_ne u 0 with rfl | hu
  · refine ⟨?_, ?_⟩
    · simp
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · let a : ℝ := |u|
    have ha : 0 < a := abs_pos.mpr hu
    let g₁ : ℝ → ℝ := fun s ↦ (Real.cos s - 1 + s ^ 2 / 2) / s ^ (p + 1)
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1) =
          a ^ (p + 1) * g₁ (a * t) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hcos : Real.cos (t * u) = Real.cos (a * t) := by
        rw [← Real.cos_abs (t * u), abs_mul, abs_of_pos ht_pos, mul_comm]
      have hsq : t ^ 2 * u ^ 2 = (a * t) ^ 2 := by
        rw [mul_pow, sq_abs, mul_comm]
      have hrpow : (a * t) ^ (p + 1) = a ^ (p + 1) * t ^ (p + 1) :=
        Real.mul_rpow ha.le ht_pos.le
      have hap_ne : a ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ha (p + 1)).ne'
      dsimp only [g₁]
      rw [hcos, hsq, hrpow]
      field_simp [hap_ne]
    refine ⟨?_, ?_⟩
    · have hcomp : MeasureTheory.IntegrableOn (fun t : ℝ ↦ g₁ (a * t)) (Set.Ioi 0)
          MeasureTheory.volume := by
        rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g₁ 0 ha, mul_zero]
        exact hg₁
      exact MeasureTheory.IntegrableOn.congr_fun (hcomp.const_mul (a ^ (p + 1)))
        (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi
    · rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi g₁ 0 ha, mul_zero, smul_eq_mul,
        ← levySchoenbergConst_def, ← mul_assoc, Real.rpow_add_one ha.ne' p,
        mul_assoc (a ^ p), mul_inv_cancel₀ ha.ne', mul_one, mul_comm]

/-- For every `2 < p < 4` and `u : ℝ`, the scaled Lévy–Schoenberg integrand
`t ↦ (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1)` is Lebesgue integrable on
`(0, ∞)`. -/
theorem integrableOn_cos_sub_one_add_half_sq_div_rpow {p : ℝ} (hp₂ : 2 < p) (hp₄ : p < 4)
    (u : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1))
      (Set.Ioi 0) MeasureTheory.volume :=
  (integrableOn_and_integral_cos_sub_one_add_half_sq_div_rpow hp₂ hp₄ u).1

/-- **Lévy–Schoenberg integral representation**: for `2 < p < 4` and `u : ℝ`, integrating
`(Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1)` over `(0, ∞)` produces
`PaperLib.Real.levySchoenbergConst p * |u| ^ p`. -/
theorem integral_cos_sub_one_add_half_sq_div_rpow {p : ℝ} (hp₂ : 2 < p) (hp₄ : p < 4)
    (u : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (Real.cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ (p + 1)) =
      levySchoenbergConst p * |u| ^ p :=
  (integrableOn_and_integral_cos_sub_one_add_half_sq_div_rpow hp₂ hp₄ u).2

end LevySchoenberg

end PaperLib.Real

/-! ### 5. Ge–Xu–Zhou Theorem ($2 < p < 4$) and Unified $[2, 4]$ Kusner Property -/

namespace PaperLib.Metric

section TwoToFour

private lemma sum_mul_cos_sub_one_add_half_sq_eq {k : ℕ} {w u : Fin k → ℝ}
    (hw0 : (∑ i, w i) = 0) (hw1 : (∑ i, w i * u i) = 0) (t : ℝ) :
    (∑ i, ∑ j, w i * w j * (Real.cos (t * (u i - u j)) - 1 + t ^ 2 * (u i - u j) ^ 2 / 2)) =
      (∑ i, w i * Real.cos (t * u i)) ^ 2 + (∑ i, w i * Real.sin (t * u i)) ^ 2 := by
  calc
    (∑ i, ∑ j, w i * w j * (Real.cos (t * (u i - u j)) - 1 + t ^ 2 * (u i - u j) ^ 2 / 2))
      = ∑ i, ∑ j, ((w i * Real.cos (t * u i)) * (w j * Real.cos (t * u j)) +
          (w i * Real.sin (t * u i)) * (w j * Real.sin (t * u j)) +
          (-w i) * w j +
          (t ^ 2 / 2 * (w i * u i ^ 2)) * w j +
          (-t ^ 2 * (w i * u i)) * (w j * u j) +
          w i * (t ^ 2 / 2 * (w j * u j ^ 2))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_sub t (u i) (u j), Real.cos_sub]
        ring
    _ = (∑ i, w i * Real.cos (t * u i)) * (∑ j, w j * Real.cos (t * u j)) +
          (∑ i, w i * Real.sin (t * u i)) * (∑ j, w j * Real.sin (t * u j)) +
          (∑ i, -w i) * (∑ j, w j) +
          (∑ i, t ^ 2 / 2 * (w i * u i ^ 2)) * (∑ j, w j) +
          (∑ i, -t ^ 2 * (w i * u i)) * (∑ j, w j * u j) +
          (∑ i, w i) * (∑ j, t ^ 2 / 2 * (w j * u j ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    _ = (∑ i, w i * Real.cos (t * u i)) ^ 2 + (∑ i, w i * Real.sin (t * u i)) ^ 2 := by
        simp only [hw0, hw1, mul_zero, zero_mul, add_zero]
        ring

/-- **Ge–Xu–Zhou theorem ($2 < p < 4$)**: for every `2 < p < 4` and `n : ℕ`, the equilateral
dimension of $\ell_p^n$ (`PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)`) equals `n + 1`. -/
theorem equilateralDim_piLp_eq_add_one_of_mem_Ioo {p : ℝ} (hp₂ : 2 < p) (hp₄ : p < 4) (n : ℕ) :
    equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1 := by
  have hp1 : 1 ≤ p := by linarith
  refine le_antisymm ?_ (add_one_le_equilateralDim_piLp hp1 n)
  refine equilateralDim_piLp_le_add_one_of_nonneg_double_sum hp1 ?_ n
  intro m w u hw0 hw1
  let ψ : Fin (m + 1) → Fin (m + 1) → ℝ → ℝ := fun i j t ↦
    w i * w j * ((Real.cos (t * (u i - u j)) - 1 + t ^ 2 * (u i - u j) ^ 2 / 2) / t ^ (p + 1))
  have hψ_int : ∀ i j : Fin (m + 1),
      MeasureTheory.IntegrableOn (ψ i j) (Set.Ioi 0) MeasureTheory.volume := fun i j ↦
    (PaperLib.Real.integrableOn_cos_sub_one_add_half_sq_div_rpow hp₂ hp₄
      (u i - u j)).const_mul (w i * w j)
  have hsum_int : ∀ i : Fin (m + 1),
      MeasureTheory.IntegrableOn (fun t ↦ ∑ j, ψ i j t) (Set.Ioi 0) MeasureTheory.volume :=
    fun i ↦ MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hψ_int i j
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, ψ i j t) =
      PaperLib.Real.levySchoenbergConst p * ∑ i, ∑ j, w i * w j * |u i - u j| ^ p := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
    calc
      (∑ i, ∫ t in Set.Ioi (0 : ℝ), ∑ j, ψ i j t)
        = ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), ψ i j t := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hψ_int i j
      _ = ∑ i, ∑ j, PaperLib.Real.levySchoenbergConst p * (w i * w j * |u i - u j| ^ p) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [ψ]
          rw [MeasureTheory.integral_const_mul,
            PaperLib.Real.integral_cos_sub_one_add_half_sq_div_rpow hp₂ hp₄ (u i - u j)]
          ring
      _ = PaperLib.Real.levySchoenbergConst p * ∑ i, ∑ j, w i * w j * |u i - u j| ^ p := by
          simp_rw [← Finset.mul_sum]
  have hint_nonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, ψ i j t := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have hpt : (∑ i, ∑ j, ψ i j t) =
        ((∑ i, w i * Real.cos (t * u i)) ^ 2 + (∑ i, w i * Real.sin (t * u i)) ^ 2) /
          t ^ (p + 1) := by
      calc
        (∑ i, ∑ j, ψ i j t)
          = (∑ i, ∑ j, w i * w j *
              (Real.cos (t * (u i - u j)) - 1 + t ^ 2 * (u i - u j) ^ 2 / 2)) /
                t ^ (p + 1) := by
            simp_rw [ψ, ← mul_div_assoc, ← Finset.sum_div]
        _ = ((∑ i, w i * Real.cos (t * u i)) ^ 2 + (∑ i, w i * Real.sin (t * u i)) ^ 2) /
              t ^ (p + 1) := by
            rw [sum_mul_cos_sub_one_add_half_sq_eq hw0 hw1 t]
    rw [hpt]
    exact div_nonneg (by positivity) (Real.rpow_pos_of_pos ht (p + 1)).le
  rw [hint_eq] at hint_nonneg
  have hC_pos := PaperLib.Real.levySchoenbergConst_pos hp₂ hp₄
  nlinarith

/-- **Exact equilateral dimension of $\ell_p^n$ for $2 \le p \le 4$**: for every `p ∈ [2, 4]` and
every `n : ℕ`, `equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = n + 1`. -/
theorem equilateralDim_piLp_eq_add_one_of_mem_Icc {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) (n : ℕ) :
    equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1 := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂'
  · exact equilateralDim_piLp_two n
  · rcases eq_or_lt_of_le hp₄ with rfl | hp₄'
    · exact equilateralDim_piLp_four n
    · exact equilateralDim_piLp_eq_add_one_of_mem_Ioo hp₂' hp₄' n

/-- Every equilateral subset of $\ell_p^n$ with `2 ≤ p ≤ 4` has extended cardinality at most
`n + 1`. -/
theorem encard_le_add_one_of_isEquilateral_piLp {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) {n : ℕ}
    {S : Set (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))} (hS : IsEquilateral S) :
    S.encard ≤ (n : ℕ∞) + 1 :=
  (le_equilateralDim_of_isEquilateral hS).trans_eq
    (equilateralDim_piLp_eq_add_one_of_mem_Icc hp₂ hp₄ n)

/-- Every exponent `p` in the closed interval `[2, 4]` satisfies the exponent-wise Kusner property
(`equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = n + 1` for all `n ≥ 1`). -/
theorem kusnerProperty_of_mem_Icc {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) :
    KusnerProperty p :=
  kusnerProperty_iff.mpr fun n _ ↦ equilateralDim_piLp_eq_add_one_of_mem_Icc hp₂ hp₄ n

end TwoToFour

end PaperLib.Metric
