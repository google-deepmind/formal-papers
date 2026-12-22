module

public import PaperLib.NumericalAnalysis.Approximation.Leja.RootsOfUnity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Disk Leja Sequences and Symmetrized Joukowsky Transfer

Reusable infrastructure for symmetrized Joukowsky transfer of unit-disk Lebesgue bounds to
$[-1, 1]$ and the structure theory of Leja sequences on the complex closed unit disk, including the
binary-carry factorization theorem for disk Leja nodal polynomials and dyadic half-block structure.

## Main declarations

* `Leja.card_unit_circle_preimage`, `Leja.abs_eval_interpolate_le_diskLebesgueConstant`,
  `Leja.realLebesgueFunction_le_diskLebesgueConstant`: unit-circle preimage cardinality and
  symmetrized Joukowsky transfer bounding the real Lebesgue function on $[-1, 1]$ by the complex
  disk Lebesgue constant of the unit-circle preimage.
* `Leja.IsDiskLejaSeq`, `Leja.nodalPoly`: disk Leja sequences on the closed unit disk, existence
  and non-constancy (`Leja.exists_isDiskLejaSeq`, `Leja.not_isDiskLejaSeq_const_one`), the
  binary-carry factorization theorem (`Leja.isDiskLejaSeq_binary_carry_factorization`), and
  structural corollaries (`Leja.isDiskLejaSeq_zero`, `Leja.isDiskLejaSeq_one`,
  `Leja.isDiskLejaSeq_norm_eq_one`, `Leja.isDiskLejaSeq_injective`,
  `Leja.isDiskLejaSeq_mem_image_two_pow_iff`, `Leja.isDiskLejaSeq_block_half`,
  `Leja.isDiskLejaSeq_block_first_half_re_injOn`, `Leja.isDiskLejaSeq_block_second_half_re_mem`).
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Symmetrized Joukowsky transfer -/

private lemma eval_chebyshevT_unit_circle (k : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    (((Polynomial.Chebyshev.T ℝ k).eval z.re : ℝ) : ℂ) = (z ^ k + z ^ (-k)) / 2 := by
  have hz_exp : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z; rw [hz, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  rw [hz_exp, Complex.exp_ofReal_mul_I_re, Polynomial.Chebyshev.T_real_cos, Complex.ofReal_cos,
    Complex.cos, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul]
  congr 1; push_cast; congr 1 <;> ring_nf

private lemma unit_circle_lift {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = x := by
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, ?_, rfl⟩
  rw [Complex.norm_def, Complex.normSq_apply]
  dsimp only
  rw [← sq, ← sq, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
  norm_num

/-- Cardinality of the unit-circle preimage `Z = {z : ‖z‖ = 1 ∧ z.re ∈ P}` of any real nodal
set `P ⊆ [-1, 1]` containing `±1`: `Z.card = 2 * P.card - 2`. -/
theorem card_unit_circle_preimage {P : Finset ℝ} (hP_one : (1 : ℝ) ∈ P)
    (hP_neg_one : (-1 : ℝ) ∈ P) (hP_Icc : ∀ x ∈ P, x ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ z : ℂ, z ∈ Z ↔ ‖z‖ = 1 ∧ z.re ∈ P) :
    Z.card = 2 * P.card - 2 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Complex.re) (t := P) fun z hz ↦ ((hZ z).mp hz).2]
  have hfib : ∀ y ∈ P, (Z.filter fun z ↦ z.re = y).card = if y = 1 ∨ y = -1 then 1 else 2 := by
    intro y hy; have hyI := hP_Icc y hy
    split_ifs with h1
    · have hset : Z.filter (fun z ↦ z.re = y) = {(y : ℂ)} := by
        ext z; simp only [Finset.mem_filter, hZ, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hzn, _⟩, hzre⟩ ↦ ?_, fun h ↦ ?_⟩
        · have him0 : z.im = 0 := by
            have := Complex.normSq_eq_norm_sq z
            rw [Complex.normSq_apply, hzn, hzre] at this
            rcases h1 with rfl | rfl <;> nlinarith
          exact Complex.ext (by simpa using hzre) (by simpa using him0)
        · subst h; rcases h1 with rfl | rfl <;> simp [hP_one, hP_neg_one]
      rw [hset, Finset.card_singleton]
    · set s : ℝ := Real.sqrt (1 - y ^ 2)
      have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hyI.1, hyI.2])
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
        rcases lt_or_eq_of_le (abs_le.mpr hyI) with h | h
        · nlinarith [sq_abs y, abs_nonneg y]
        · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with rfl | rfl <;> simp at h1)
      have hset : Z.filter (fun z ↦ z.re = y) = {⟨y, s⟩, ⟨y, -s⟩} := by
        ext z; simp only [Finset.mem_filter, hZ, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hzn, _⟩, hzre⟩ ↦ ?_, fun h ↦ ?_⟩
        · have himsq : z.im ^ 2 = s ^ 2 := by
            have := Complex.normSq_eq_norm_sq z
            rw [Complex.normSq_apply, hzn, hzre] at this; nlinarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp himsq with him | him
          · exact Or.inl (Complex.ext hzre him)
          · exact Or.inr (Complex.ext hzre him)
        · rcases h with rfl | rfl
          · refine ⟨⟨?_, hy⟩, rfl⟩
            rw [Complex.norm_def, Complex.normSq_apply]; dsimp only
            rw [← sq, ← sq, hs_sq]; norm_num
          · refine ⟨⟨?_, hy⟩, rfl⟩
            rw [Complex.norm_def, Complex.normSq_apply]; dsimp only
            rw [← sq, ← sq, neg_sq, hs_sq]; norm_num
      rw [hset, Finset.card_pair fun heq ↦ by
        have := congrArg Complex.im heq; dsimp at this; linarith]
  rw [Finset.sum_congr rfl hfib]
  have hsub : ({1, -1} : Finset ℝ) ⊆ P := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ y ∈ ({1, -1} : Finset ℝ), (if y = 1 ∨ y = -1 then 1 else 2) = 2 := by
    rw [Finset.sum_pair (by norm_num)]; norm_num
  have h2 : ∑ y ∈ P \ {1, -1}, (if y = 1 ∨ y = -1 then 1 else 2) = 2 * (P.card - 2) := by
    rw [Finset.sum_congr rfl fun y hy ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      rw [ite_eq_right hy.2], Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, Finset.card_pair (by norm_num), mul_comm]
  have hP2 : 2 ≤ P.card := by
    simpa [Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)] using Finset.card_le_card hsub
  rw [h1, h2]; omega

/-- **Symmetrized Joukowsky transfer**: for any real nodal set `P ⊆ [-1, 1]` containing `±1` and
its unit-circle preimage `Z = {z : ‖z‖ = 1 ∧ z.re ∈ P}`, Lagrange interpolation on `P` is bounded
uniformly on `[-1, 1]` by `diskLebesgueConstant Z` times the nodal sup-norm of `f`. -/
theorem abs_eval_interpolate_le_diskLebesgueConstant {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ x ∈ P, x ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ z : ℂ, z ∈ Z ↔ ‖z‖ = 1 ∧ z.re ∈ P)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.interpolate P id f).eval x| ≤
      diskLebesgueConstant Z * P.sup' ⟨1, hP_one⟩ (fun y ↦ |f y|) := by
  set n : ℕ := P.card
  have hn2 : 2 ≤ n := by
    have hsub : ({1, -1} : Finset ℝ) ⊆ P := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    simpa [Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)] using Finset.card_le_card hsub
  have hZ_card : Z.card = 2 * n - 2 := card_unit_circle_preimage hP_one hP_neg_one hP_Icc hZ
  let g : ℂ → ℂ := fun w ↦ w ^ (n - 1) * (f w.re : ℂ)
  let Q : ℂ[X] := Lagrange.interpolate Z id g
  have hQ_deg : Q.degree < (2 * n - 2 : ℕ) := by
    rw [← hZ_card]; exact Lagrange.degree_interpolate_lt g Function.injective_id.injOn
  have hQ_eval : ∀ u : ℂ, Q.eval u = ∑ k ∈ Finset.range (2 * n - 2), Q.coeff k * u ^ k := fun u ↦ by
    rcases eq_or_ne Q 0 with h0 | h0
    · simp [h0]
    · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hQ_deg) u
  let p_star : ℝ[X] :=
    ∑ k ∈ Finset.range (2 * n - 2),
      (Q.coeff k).re • Polynomial.Chebyshev.T ℝ ((k : ℤ) - (n - 1 : ℤ))
  have hp_eval : ∀ z : ℂ, ‖z‖ = 1 →
      p_star.eval z.re =
        ((z ^ (-(n - 1 : ℤ)) * Q.eval z + z ^ ((n - 1 : ℤ)) * Q.eval z⁻¹) / 2).re := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    have hcomb : (z ^ (-(n - 1 : ℤ)) * Q.eval z + z ^ ((n - 1 : ℤ)) * Q.eval z⁻¹) / 2 =
        ∑ k ∈ Finset.range (2 * n - 2),
          Q.coeff k * (((Polynomial.Chebyshev.T ℝ ((k : ℤ) - (n - 1 : ℤ))).eval z.re : ℝ) : ℂ) := by
      rw [hQ_eval z, hQ_eval z⁻¹, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← div_eq_mul_inv, eval_chebyshevT_unit_circle _ hz, ← zpow_natCast z k,
        ← zpow_natCast z⁻¹ k, inv_zpow', mul_left_comm (z ^ (-(n - 1 : ℤ))),
        mul_left_comm (z ^ ((n - 1 : ℤ))), ← zpow_add₀ hz0, ← zpow_add₀ hz0,
        show -(n - 1 : ℤ) + (k : ℤ) = (k : ℤ) - (n - 1 : ℤ) by ring,
        show (n - 1 : ℤ) + -(k : ℤ) = -((k : ℤ) - (n - 1 : ℤ)) by ring]; ring
    rw [hcomb, Complex.re_sum]
    simp only [p_star, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hp_deg : p_star.degree < P.card := by
    refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun k hk ↦ ?_).trans_lt
        (by omega : n - 1 < n)))
    rw [Finset.mem_range] at hk
    refine (Polynomial.natDegree_smul_le _ _).trans ?_; rw [Polynomial.Chebyshev.natDegree_T]; omega
  have hp_eq : p_star = Lagrange.interpolate P id f := by
    refine Lagrange.eq_interpolate_of_eval_eq f Function.injective_id.injOn hp_deg fun y hy ↦ ?_
    obtain ⟨w, hwn, hwre⟩ := unit_circle_lift (hP_Icc y hy)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hwn.symm ▸ one_ne_zero)
    have hwZ : w ∈ Z := (hZ w).mpr ⟨hwn, hwre.symm ▸ hy⟩
    have hwinv_re : w⁻¹.re = y := by
      have hc : w⁻¹ = starRingEnd ℂ w :=
        (eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hwn]; norm_num)).symm
      rw [hc, Complex.conj_re, hwre]
    have hwinvZ : w⁻¹ ∈ Z := (hZ w⁻¹).mpr ⟨by rw [norm_inv, hwn, inv_one], hwinv_re.symm ▸ hy⟩
    have h1 : w ^ (-(n - 1 : ℤ)) * Q.eval w = (f y : ℂ) := by
      have hQw : Q.eval w = g w := by
        simpa [Q] using
          Lagrange.eval_interpolate_at_node (v := id) g Function.injective_id.injOn hwZ
      rw [hQw]; dsimp only [g]; rw [hwre, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hw0,
        show -(n - 1 : ℤ) + ((n - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, one_mul]
    have h2 : w ^ ((n - 1 : ℤ)) * Q.eval w⁻¹ = (f y : ℂ) := by
      have hQwi : Q.eval w⁻¹ = g w⁻¹ := by
        simpa [Q] using
          Lagrange.eval_interpolate_at_node (v := id) g Function.injective_id.injOn hwinvZ
      rw [hQwi]; dsimp only [g]; rw [hwinv_re, ← zpow_natCast, inv_zpow', ← mul_assoc,
        ← zpow_add₀ hw0, show (n - 1 : ℤ) + -((n - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, one_mul]
    change p_star.eval y = f y
    rw [show p_star.eval y = p_star.eval w.re by rw [hwre], hp_eval w hwn, h1, h2,
      show ((f y : ℂ) + (f y : ℂ)) / 2 = (f y : ℂ) by ring, Complex.ofReal_re]
  obtain ⟨z, hzn, hzre⟩ := unit_circle_lift hx
  set M := P.sup' ⟨1, hP_one⟩ (fun y ↦ |f y|)
  have hQ_bd : ∀ u : ℂ, ‖u‖ = 1 → ‖Q.eval u‖ ≤ diskLebesgueConstant Z * M := fun u hu ↦ by
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (Finset.le_sup' (fun y ↦ |f y|) hP_one)
    calc ‖Q.eval u‖
        = ‖∑ w ∈ Z, g w * (Lagrange.basis Z id w).eval u‖ := by
          simp [Q, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      _ ≤ ∑ w ∈ Z, ‖g w * (Lagrange.basis Z id w).eval u‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ Z, M * ‖(Lagrange.basis Z id w).eval u‖ := Finset.sum_le_sum fun w hw ↦ by
          rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp only [g]; rw [norm_mul, norm_pow, ((hZ w).mp hw).1, one_pow, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          exact Finset.le_sup' (fun y ↦ |f y|) ((hZ w).mp hw).2
      _ = M * diskLebesgueFunction Z u := by rw [← Finset.mul_sum, diskLebesgueFunction_def]
      _ ≤ diskLebesgueConstant Z * M := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            (diskLebesgueFunction_le_diskLebesgueConstant Z hu.le) hM_nn
  rw [← hp_eq, ← hzre, hp_eval z hzn]
  calc |((z ^ (-(n - 1 : ℤ)) * Q.eval z + z ^ ((n - 1 : ℤ)) * Q.eval z⁻¹) / 2).re|
      ≤ ‖(z ^ (-(n - 1 : ℤ)) * Q.eval z + z ^ ((n - 1 : ℤ)) * Q.eval z⁻¹) / 2‖ :=
        Complex.abs_re_le_norm _
    _ ≤ (‖z ^ (-(n - 1 : ℤ)) * Q.eval z‖ + ‖z ^ ((n - 1 : ℤ)) * Q.eval z⁻¹‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    _ = (‖Q.eval z‖ + ‖Q.eval z⁻¹‖) / 2 := by
        rw [norm_mul, norm_mul, norm_zpow, norm_zpow, hzn, one_zpow, one_zpow, one_mul, one_mul]
    _ ≤ diskLebesgueConstant Z * M := by
        linarith [hQ_bd z hzn, hQ_bd z⁻¹ (by rw [norm_inv, hzn, inv_one])]

/-- Real Lebesgue function bound on `[-1, 1]` via symmetrized Joukowsky transfer. -/
theorem realLebesgueFunction_le_diskLebesgueConstant {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ x ∈ P, x ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ z : ℂ, z ∈ Z ↔ ‖z‖ = 1 ∧ z.re ∈ P)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ y ∈ P, |(Lagrange.basis P id y).eval x| ≤ diskLebesgueConstant Z := by
  let f : ℝ → ℝ := fun y ↦ if 0 ≤ (Lagrange.basis P id y).eval x then 1 else -1
  have hf_abs : ∀ y, |f y| = 1 := fun y ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hsup : P.sup' ⟨1, hP_one⟩ (fun y ↦ |f y|) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun y _ ↦ (hf_abs y).le)
      (by simpa [hf_abs 1] using Finset.le_sup' (fun y ↦ |f y|) hP_one)
  have heval : (Lagrange.interpolate P id f).eval x =
      ∑ y ∈ P, |(Lagrange.basis P id y).eval x| := by
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]; dsimp only [f]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hle := abs_eval_interpolate_le_diskLebesgueConstant hP_one hP_neg_one hP_Icc hZ f hx
  rwa [heval, hsup, mul_one, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle

/-! ### 2. Disk Leja sequences and binary-carry factorization -/

/-- A sequence `z : ℕ → ℂ` is a **disk Leja sequence** (with standard rotational normalization
`z 0 = 1`) if `z 0 = 1` and each `z n` maximizes $\prod_{k < n} |w - z_k|$ over the closed unit
disk `‖w‖ ≤ 1`. -/
def IsDiskLejaSeq (z : ℕ → ℂ) : Prop :=
  z 0 = 1 ∧ ∀ n : ℕ, ‖z n‖ ≤ 1 ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖∏ k ∈ Finset.range n, (w - z k)‖ ≤ ‖∏ k ∈ Finset.range n, (z n - z k)‖

/-- Definitional unfolding of `Leja.IsDiskLejaSeq`. -/
theorem isDiskLejaSeq_def (z : ℕ → ℂ) :
    IsDiskLejaSeq z ↔ z 0 = 1 ∧ ∀ n : ℕ, ‖z n‖ ≤ 1 ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖∏ k ∈ Finset.range n, (w - z k)‖ ≤ ‖∏ k ∈ Finset.range n, (z n - z k)‖ := by rfl

/-- The monic nodal polynomial $\omega_n(X) = \prod_{k = 0}^{n - 1} (X - z_k)$ of a sequence `z`. -/
noncomputable def nodalPoly (z : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (z k))

/-- Definitional formula for `Leja.nodalPoly`. -/
theorem nodalPoly_def (z : ℕ → ℂ) (n : ℕ) :
    nodalPoly z n = ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (z k)) := by rfl

@[simp, grind =]
theorem nodalPoly_zero (z : ℕ → ℂ) : nodalPoly z 0 = 1 := by simp [nodalPoly_def]

@[simp, grind =]
theorem nodalPoly_succ (z : ℕ → ℂ) (n : ℕ) :
    nodalPoly z (n + 1) = nodalPoly z n * (Polynomial.X - Polynomial.C (z n)) := by
  rw [nodalPoly_def, nodalPoly_def, Finset.prod_range_succ]

@[simp, grind =]
theorem nodalPoly_eval (z : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    (nodalPoly z n).eval w = ∏ k ∈ Finset.range n, (w - z k) := by
  simp [nodalPoly_def, Polynomial.eval_prod]

private noncomputable def buildDiskLeja (n : ℕ) : ℂ :=
  if n = 0 then 1
  else
    let P : ℂ[X] := ∏ k : Fin n, (Polynomial.X - Polynomial.C (buildDiskLeja k.val))
    Classical.choose <| (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ P.continuous.norm.continuousOn

/-- Existence of a disk Leja sequence on the closed unit disk. -/
theorem exists_isDiskLejaSeq : ∃ z : ℕ → ℂ, IsDiskLejaSeq z := by
  refine ⟨buildDiskLeja, by unfold buildDiskLeja; simp, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨by unfold buildDiskLeja; simp, fun _ _ ↦ by simp⟩
  · let P : ℂ[X] := ∏ k : Fin n, (Polynomial.X - Polynomial.C (buildDiskLeja k.val))
    have hdef : buildDiskLeja n = Classical.choose
        ((isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩ P.continuous.norm.continuousOn) := by
      conv_lhs => unfold buildDiskLeja
      simp [hn, P]
    have hspec := Classical.choose_spec ((isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ P.continuous.norm.continuousOn)
    rw [← hdef] at hspec
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hspec.1, fun w hw ↦ ?_⟩
    have hmax : ‖P.eval w‖ ≤ ‖P.eval (buildDiskLeja n)‖ :=
      hspec.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    simpa only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Fin.prod_univ_eq_prod_range (fun k ↦ w - buildDiskLeja k),
      Fin.prod_univ_eq_prod_range (fun k ↦ buildDiskLeja n - buildDiskLeja k)] using hmax

/-- The constant sequence `1` is not a disk Leja sequence. -/
theorem not_isDiskLejaSeq_const_one : ¬ IsDiskLejaSeq (fun _ ↦ 1) := by
  intro h
  have h1 := (h.2 1).2 (-1) (by simp)
  simp only [Finset.prod_range_one, sub_self, norm_zero] at h1
  linarith [show ‖(-1 : ℂ) - 1‖ = 2 by
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]]

private lemma eq_neg_of_two_le_norm_sub {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1)
    (h2 : 2 ≤ ‖a - b‖) : a = -b := by
  have hpar : Complex.normSq (a + b) + Complex.normSq (a - b) =
      2 * (Complex.normSq a + Complex.normSq b) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]; ring
  have hna : Complex.normSq a ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg a]
  have hnb : Complex.normSq b = 1 := by rw [← Complex.sq_norm, hb, one_pow]
  have hsub : 4 ≤ Complex.normSq (a - b) := by rw [← Complex.sq_norm]; nlinarith
  exact eq_neg_of_add_eq_zero_left
    (Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _)))

private lemma diskLeja_step_eq_neg {S : Finset ℕ} (hS : S.Nonempty) {c : ℕ → ℂ}
    (hc_norm : ∀ k ∈ S, ‖c k‖ = 1)
    (hc_rel : ∀ j ∈ S, ∀ k ∈ S, j < k → c j ^ 2 ^ (k - j) = -c k)
    {z : ℂ} (hz_le : ‖z‖ ≤ 1)
    (hz_max : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖∏ k ∈ S, (w ^ 2 ^ k - c k)‖ ≤ ‖∏ k ∈ S, (z ^ 2 ^ k - c k)‖) :
    ‖z‖ = 1 ∧ ∀ k ∈ S, z ^ 2 ^ k = -c k := by
  set j₀ := S.min' hS
  have hj₀ : j₀ ∈ S := S.min'_mem hS
  set ζ : ℂ := Complex.exp ((((-c j₀).arg / ((2 ^ j₀ : ℕ) : ℝ)) : ℝ) * Complex.I)
  have hζ_j₀ : ζ ^ 2 ^ j₀ = -c j₀ := by
    have hM0 : ((2 ^ j₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos j₀).ne'
    rw [← Complex.exp_natCast_mul,
      show ((2 ^ j₀ : ℕ) : ℂ) * ((((-c j₀).arg / ((2 ^ j₀ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((-c j₀).arg : ℂ) * Complex.I by push_cast; field_simp [hM0],
      ← one_mul (Complex.exp _), ← Complex.ofReal_one,
      ← show ‖-c j₀‖ = 1 by rw [norm_neg, hc_norm j₀ hj₀],
      Complex.norm_mul_exp_arg_mul_I (-c j₀)]
  have hζ_all : ∀ k ∈ S, ζ ^ 2 ^ k = -c k := fun k hk ↦ by
    rcases eq_or_lt_of_le (S.min'_le k hk) with h_eq | hlt
    · exact h_eq ▸ hζ_j₀
    · have hpow : 2 ^ k = 2 ^ j₀ * 2 ^ (k - j₀) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have heven : Even (2 ^ (k - j₀)) := ⟨2 ^ (k - j₀ - 1), by
        conv_lhs => rw [show k - j₀ = (k - j₀ - 1) + 1 by omega, pow_succ']
        ring⟩
      rw [hpow, pow_mul, hζ_j₀, heven.neg_pow, hc_rel j₀ hj₀ k hk hlt]
  have hζ_prod : ‖∏ k ∈ S, (ζ ^ 2 ^ k - c k)‖ = 2 ^ S.card := by
    rw [norm_prod, Finset.prod_congr rfl fun k hk ↦ by
      rw [hζ_all k hk, show -c k - c k = -(2 : ℂ) * c k by ring, norm_mul, norm_neg,
        Complex.norm_ofNat, hc_norm k hk, mul_one], Finset.prod_const]
  have hfac_le : ∀ k ∈ S, ‖z ^ 2 ^ k - c k‖ ≤ 2 := fun k hk ↦
    (norm_sub_le _ _).trans (by
      rw [norm_pow, hc_norm k hk]; linarith [pow_le_one₀ (norm_nonneg z) hz_le (n := 2 ^ k)])
  have hprod_ge : (2 : ℝ) ^ S.card ≤ ∏ k ∈ S, ‖z ^ 2 ^ k - c k‖ := by
    rw [← norm_prod, ← hζ_prod]; exact hz_max ζ (Complex.norm_exp_ofReal_mul_I _).le
  have hall : ∀ k ∈ S, z ^ 2 ^ k = -c k := fun k hk ↦ by
    refine eq_neg_of_two_le_norm_sub (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_le)
      (hc_norm k hk) ?_
    by_contra hlt; push Not at hlt
    have hrest : ∏ j ∈ S.erase k, ‖z ^ 2 ^ j - c j‖ ≤ (2 : ℝ) ^ (S.erase k).card := by
      rw [← Finset.prod_const]
      gcongr with j hj
      exact hfac_le j (Finset.mem_of_mem_erase hj)
    have hrest_nn : 0 ≤ ∏ j ∈ S.erase k, ‖z ^ 2 ^ j - c j‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (S.erase k).card := by positivity
    rw [← Finset.mul_prod_erase S _ hk, ← Finset.card_erase_add_one hk, pow_succ'] at hprod_ge
    nlinarith [norm_nonneg (z ^ 2 ^ k - c k)]
  refine ⟨?_, hall⟩
  have h1 : ‖z‖ ^ 2 ^ j₀ = 1 := by rw [← norm_pow, hall j₀ hj₀, norm_neg, hc_norm j₀ hj₀]
  by_contra hne
  have hlt : ‖z‖ ^ 2 ^ j₀ < 1 :=
    (pow_le_pow_of_le_one (norm_nonneg z) hz_le Nat.one_le_two_pow).trans_lt
      (by simpa using lt_of_le_of_ne hz_le hne)
  linarith

private lemma diskLeja_step_from_factor {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) {m : ℕ} (hm : 1 ≤ m)
    {c : ℕ → ℂ} (hc_norm : ∀ k ∈ Finset.equivBitIndices m, ‖c k‖ = 1)
    (hc_rel : ∀ j ∈ Finset.equivBitIndices m, ∀ k ∈ Finset.equivBitIndices m,
      j < k → c j ^ 2 ^ (k - j) = -c k)
    (hpoly : nodalPoly z m =
      ∏ k ∈ Finset.equivBitIndices m, (Polynomial.X ^ (2 ^ k) - Polynomial.C (c k))) :
    ‖z m‖ = 1 ∧ ∀ k ∈ Finset.equivBitIndices m, z m ^ 2 ^ k = -c k := by
  have hS_ne : (Finset.equivBitIndices m).Nonempty := by
    rw [← Finset.card_pos, ← Nat.popcount_def]; exact Nat.popcount_pos_iff.mpr hm
  refine diskLeja_step_eq_neg hS_ne hc_norm hc_rel (hz.2 m).1 fun w hw ↦ ?_
  have hev : ∀ u : ℂ, ∏ k ∈ Finset.range m, (u - z k) =
      ∏ k ∈ Finset.equivBitIndices m, (u ^ 2 ^ k - c k) := fun u ↦ by
    rw [← nodalPoly_eval, hpoly, Polynomial.eval_prod]; simp
  rw [← hev w, ← hev (z m)]; exact (hz.2 m).2 w hw

/-- For every disk Leja sequence `z` and every `n ≥ 1`, the nodal polynomial `nodalPoly z n`
factors over `Finset.equivBitIndices n` as $\prod_{k} (X^{2^k} - c_k)$ with unit-modulus constants
$c_k$ satisfying the carry relations $c_j^{2^{k - j}} = -c_k$ for $j < k$, and $c_r = 1$ when
$n = 2^r$. -/
theorem isDiskLejaSeq_binary_carry_factorization {z : ℕ → ℂ} (hz : IsDiskLejaSeq z)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℕ → ℂ,
      (∀ k ∈ Finset.equivBitIndices n, ‖c k‖ = 1) ∧
      (∀ j ∈ Finset.equivBitIndices n, ∀ k ∈ Finset.equivBitIndices n,
        j < k → c j ^ 2 ^ (k - j) = -c k) ∧
      nodalPoly z n =
        ∏ k ∈ Finset.equivBitIndices n, (Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) ∧
      (∀ r : ℕ, n = 2 ^ r → c r = 1) := by
  have htwo_pow : ∀ r : ℕ, Finset.equivBitIndices (2 ^ r) = {r} := fun r ↦ by
    simp [Finset.equivBitIndices_apply]
  have hmain : ∀ m : ℕ, 1 ≤ m →
      ∃ c : ℕ → ℂ,
        (∀ k ∈ Finset.equivBitIndices m, ‖c k‖ = 1) ∧
        (∀ j ∈ Finset.equivBitIndices m, ∀ k ∈ Finset.equivBitIndices m,
          j < k → c j ^ 2 ^ (k - j) = -c k) ∧
        nodalPoly z m =
          ∏ k ∈ Finset.equivBitIndices m, (Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have h1 : Finset.equivBitIndices (0 + 1) = {0} := htwo_pow 0
        refine ⟨fun _ ↦ 1, fun _ _ ↦ norm_one, fun j hj k hk _ ↦ ?_, ?_⟩
        · rw [h1, Finset.mem_singleton] at hj hk; omega
        · rw [h1, Finset.prod_singleton, pow_zero, pow_one, nodalPoly_def, Finset.prod_range_one,
            hz.1]
      · obtain ⟨c, hc_norm, hc_rel, hpoly⟩ := ih (Nat.pos_of_ne_zero hm0)
        obtain ⟨hzm_norm, hzm_eq⟩ :=
          diskLeja_step_from_factor hz (Nat.pos_of_ne_zero hm0) hc_norm hc_rel hpoly
        obtain ⟨hlow, hnot, hins⟩ := equivBitIndices_succ m
        set s := binaryTrailingZeros (m + 1)
        have hsplit : Finset.equivBitIndices m =
            Finset.range s ∪ (Finset.equivBitIndices m).filter (s < ·) := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
          refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim (hlow k) And.left⟩
          rcases lt_or_gt_of_ne (fun (h : k = s) ↦ hnot (h ▸ hk)) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hk, h⟩
        have hdisj : Disjoint (Finset.range s) ((Finset.equivBitIndices m).filter (s < ·)) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by
            rw [Finset.mem_range] at h1; rw [Finset.mem_filter] at h2; omega
        rcases eq_or_ne s 0 with hs0 | hs_ne
        · refine ⟨fun k ↦ if k = 0 then z m else c k, ?_, ?_, ?_⟩
          · intro k hk; rw [hins, hs0, Finset.mem_insert] at hk
            rcases hk with rfl | hk
            · simpa using hzm_norm
            · rw [Finset.mem_filter] at hk; simp [show k ≠ 0 by omega, hc_norm k hk.1]
          · intro j hj k hk hlt
            rw [hins, hs0, Finset.mem_insert] at hj hk
            rcases hk with rfl | hk
            · omega
            · rw [Finset.mem_filter] at hk
              rcases hj with rfl | hj
              · simp [show k ≠ 0 by omega, hzm_eq k hk.1]
              · rw [Finset.mem_filter] at hj
                simp [show j ≠ 0 by omega, show k ≠ 0 by omega, hc_rel j hj.1 k hk.1 hlt]
          · rw [nodalPoly_succ, hpoly, hins, hs0, Finset.prod_insert (by simp)]
            conv_lhs => rw [hsplit, hs0, Finset.range_zero, Finset.empty_union]
            rw [mul_comm, pow_zero, pow_one]; simp only [↓reduceIte]
            congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk; simp [show k ≠ 0 by omega]
        · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
          have hz_eq_neg : z m = -c 0 := by simpa using hzm_eq 0 (hlow 0 hs_pos)
          have htele : ∀ t : ℕ, 1 ≤ t → t ≤ s →
              (Polynomial.X + Polynomial.C (c 0)) *
                ∏ j ∈ Finset.range t, (Polynomial.X ^ 2 ^ j - Polynomial.C (c j)) =
                Polynomial.X ^ 2 ^ t - Polynomial.C (c (t - 1) ^ 2) := by
            intro t ht1 hts
            induction t with
            | zero => omega
            | succ t iht =>
              rcases eq_or_ne t 0 with rfl | ht0
              · rw [Finset.prod_range_one, pow_zero, pow_one, show (1 : ℕ) - 1 = 0 by rfl,
                  map_pow]; ring
              · rw [Finset.prod_range_succ, ← mul_assoc, iht (Nat.pos_of_ne_zero ht0) (by omega)]
                have hrel : c (t - 1) ^ 2 = -c t := by
                  simpa [show t - (t - 1) = 1 by omega] using
                    hc_rel (t - 1) (hlow _ (by omega)) t (hlow _ (by omega)) (by omega)
                rw [hrel, map_neg, sub_neg_eq_add, show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by
                  rw [pow_succ]; omega, pow_add, show t + 1 - 1 = t by omega, map_pow]; ring
          refine ⟨fun k ↦ if k = s then c (s - 1) ^ 2 else c k, ?_, ?_, ?_⟩
          · intro k hk; rw [hins, Finset.mem_insert] at hk
            rcases hk with rfl | hk
            · simp [hc_norm (s - 1) (hlow _ (by omega))]
            · rw [Finset.mem_filter] at hk; simp [show k ≠ s by omega, hc_norm k hk.1]
          · intro j hj k hk hlt
            rw [hins, Finset.mem_insert] at hj hk
            rcases hk with rfl | hk
            · rcases hj with rfl | hj
              · omega
              · rw [Finset.mem_filter] at hj; omega
            · rw [Finset.mem_filter] at hk
              rcases hj with rfl | hj
              · simp only [↓reduceIte, show k ≠ s by omega]
                rw [← pow_mul, show 2 * 2 ^ (k - s) = 2 ^ (k - (s - 1)) by
                  rw [← pow_succ', show k - s + 1 = k - (s - 1) by omega]]
                exact hc_rel (s - 1) (hlow _ (by omega)) k hk.1 (by omega)
              · rw [Finset.mem_filter] at hj
                simp [show j ≠ s by omega, show k ≠ s by omega, hc_rel j hj.1 k hk.1 hlt]
          · rw [nodalPoly_succ, hpoly, hsplit, Finset.prod_union hdisj, hz_eq_neg, map_neg,
              sub_neg_eq_add, mul_right_comm, mul_comm _ (Polynomial.X + Polynomial.C (c 0)),
              htele s hs_pos le_rfl, hins, Finset.prod_insert (by simp)]
            simp only [↓reduceIte]
            congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk; simp [show k ≠ s by omega]
  obtain ⟨c, hc_norm, hc_rel, hpoly⟩ := hmain n hn
  refine ⟨c, hc_norm, hc_rel, hpoly, fun r hr ↦ ?_⟩
  subst hr; rw [htwo_pow r, Finset.prod_singleton] at hpoly
  have hev := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  rw [nodalPoly_eval, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, one_pow] at hev
  have h0 : ∏ k ∈ Finset.range (2 ^ r), ((1 : ℂ) - z k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.two_pow_pos r)) (by rw [hz.1, sub_self])
  exact (sub_eq_zero.mp (h0.symm.trans hev).symm).symm

/-- Every disk Leja sequence starts at `1`: `z 0 = 1`. -/
theorem isDiskLejaSeq_zero {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : z 0 = 1 := hz.1

/-- Every point of a disk Leja sequence lies on the unit circle `‖z n‖ = 1`. -/
theorem isDiskLejaSeq_norm_eq_one {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) (n : ℕ) : ‖z n‖ = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hz.1]
  · obtain ⟨_, hc_norm, hc_rel, hpoly, _⟩ :=
      isDiskLejaSeq_binary_carry_factorization hz (Nat.pos_of_ne_zero hn0)
    exact (diskLeja_step_from_factor hz (Nat.pos_of_ne_zero hn0) hc_norm hc_rel hpoly).1

/-- The second point of every disk Leja sequence is `z 1 = -1`. -/
theorem isDiskLejaSeq_one {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : z 1 = -1 := by
  have hmax := (hz.2 1).2 (-1) (by simp)
  simp only [Finset.prod_range_one, hz.1] at hmax
  exact eq_neg_of_two_le_norm_sub (hz.2 1).1 norm_one (by
    linarith [show ‖(-1 : ℂ) - 1‖ = 2 by
      rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]])

/-- Every disk Leja sequence is injective. -/
theorem isDiskLejaSeq_injective {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) : Function.Injective z := by
  intro i j hij; by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨c, hc_norm, hc_rel, hpoly, _⟩ :=
    isDiskLejaSeq_binary_carry_factorization hz (n := j) (by omega)
  have hprod0 : ∏ k ∈ Finset.equivBitIndices j, (z j ^ 2 ^ k - c k) = 0 := by
    have hev := congrArg (Polynomial.eval (z j)) hpoly
    rw [nodalPoly_eval, Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by rw [hij, sub_self]),
      Polynomial.eval_prod] at hev
    simpa using hev.symm
  obtain ⟨_, hzm_eq⟩ := diskLeja_step_from_factor hz (by omega) hc_norm hc_rel hpoly
  exact (Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
    rw [hzm_eq k hk, show -c k - c k = -(2 : ℂ) * c k by ring]
    exact mul_ne_zero (by norm_num)
      (norm_ne_zero_iff.mp (by rw [hc_norm k hk]; exact one_ne_zero))) hprod0

/-- The first $2^r$ points of any disk Leja sequence are precisely the $2^r$-th roots of unity. -/
theorem isDiskLejaSeq_mem_image_two_pow_iff {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) (r : ℕ) (w : ℂ) :
    w ∈ (Finset.range (2 ^ r)).image z ↔ w ^ (2 ^ r) = 1 := by
  obtain ⟨c, _, _, hpoly, hcr⟩ := isDiskLejaSeq_binary_carry_factorization hz Nat.one_le_two_pow
  have htwo : Finset.equivBitIndices (2 ^ r) = {r} := by simp [Finset.equivBitIndices_apply]
  rw [htwo, Finset.prod_singleton, hcr r rfl, map_one] at hpoly
  have hev := congrArg (Polynomial.eval w) hpoly
  rw [nodalPoly_eval, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hev
  rw [Finset.mem_image, ← sub_eq_zero, ← hev, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨k, hk, hkz⟩ ↦ ⟨k, hk, sub_eq_zero.mpr hkz.symm⟩,
    fun ⟨k, hk, hkz⟩ ↦ ⟨k, hk, (sub_eq_zero.mp hkz).symm⟩⟩

private lemma equivBitIndices_three_mul_two_pow (r : ℕ) :
    Finset.equivBitIndices (2 ^ (r + 1) + 2 ^ r) = {r, r + 1} := by
  have h2r : Finset.equivBitIndices (2 ^ r) = {r} := by simp [Finset.equivBitIndices_apply]
  have h2r1 : Finset.equivBitIndices (2 ^ (r + 1)) = {r + 1} := by
    simp [Finset.equivBitIndices_apply]
  have hdisj : Disjoint (Finset.equivBitIndices (2 ^ (r + 1)))
      (Finset.equivBitIndices (2 ^ r)) := by
    rw [h2r1, h2r]; simp
  have hadd : 2 ^ (r + 1) + 2 ^ r = 2 ^ (r + 1) ||| 2 ^ r :=
    Nat.add_eq_lor_iff.mpr (Nat.disjoint_equivBitIndices_iff.mp hdisj)
  rw [hadd, Finset.equivBitIndices_lor, h2r1, h2r]
  ext k; simp [or_comm]

private lemma eq_neg_of_pm_I_false {η : ℂ} (hη : η = Complex.I ∨ η = -Complex.I) (h : η = -η) :
    False :=
  mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero (by
    rcases hη with rfl | rfl
    · linear_combination h
    · linear_combination -h)

/-- Dyadic half-block structure: for `r ≥ 1`, there exists `η ∈ {i, -i}` such that the first half
`z (2^(r+1) + k)` (`k < 2^r`) satisfies `w^(2^r) = η` and the second half `z (2^(r+1) + 2^r + k)`
satisfies `w^(2^r) = -η`. -/
theorem isDiskLejaSeq_block_half {z : ℕ → ℂ} (hz : IsDiskLejaSeq z) {r : ℕ} (hr : 1 ≤ r) :
    ∃ η : ℂ, (η = Complex.I ∨ η = -Complex.I) ∧
      (∀ k < 2 ^ r, (z (2 ^ (r + 1) + k)) ^ (2 ^ r) = η) ∧
      (∀ k < 2 ^ r, (z (2 ^ (r + 1) + 2 ^ r + k)) ^ (2 ^ r) = -η) := by
  set n := 2 ^ (r + 1) + 2 ^ r
  have hbits : Finset.equivBitIndices n = {r, r + 1} := equivBitIndices_three_mul_two_pow r
  obtain ⟨c, _, hc_rel, hpoly, _⟩ :=
    isDiskLejaSeq_binary_carry_factorization hz (n := n) (by have := Nat.two_pow_pos r; omega)
  rw [hbits, Finset.prod_pair (by omega : r ≠ r + 1)] at hpoly
  have hc_r1 : c (r + 1) = 1 := by
    have hroot : ∀ w : ℂ, w ^ 2 ^ (r + 1) = 1 →
        (w ^ 2 ^ r - c r) * (w ^ 2 ^ (r + 1) - c (r + 1)) = 0 := fun w hw ↦ by
      obtain ⟨k, hk, rfl⟩ :=
        Finset.mem_image.mp ((isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) w).mpr hw)
      rw [Finset.mem_range] at hk
      have hev := congrArg (Polynomial.eval (z k)) hpoly
      rw [nodalPoly_eval, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)] at hev
      simpa using hev.symm
    have h1 := hroot 1 (one_pow _); simp only [one_pow] at h1
    set ζ := rootOfUnity (2 ^ (r + 1)) ⟨1, by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ r + 1); omega⟩
    have hζ_half : ζ ^ 2 ^ r = -1 := by
      dsimp only [ζ]
      rw [rootOfUnity_def, ← Complex.exp_natCast_mul,
        show ((2 ^ r : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) /
          ((2 ^ (r + 1) : ℕ) : ℂ)) = (Real.pi : ℂ) * Complex.I by
          rw [show 2 ^ (r + 1) = 2 * 2 ^ r by rw [pow_succ']]
          push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'],
        Complex.exp_pi_mul_I]
    have h2 := hroot ζ (rootOfUnity_pow _ _); rw [hζ_half, rootOfUnity_pow] at h2
    rcases mul_eq_zero.mp h1 with h1a | h1b
    · rcases mul_eq_zero.mp h2 with h2a | h2b
      · exfalso; have : (1 : ℂ) = -1 := by linear_combination h1a - h2a
        norm_num at this
      · exact (sub_eq_zero.mp h2b).symm
    · exact (sub_eq_zero.mp h1b).symm
  have hcr_sq : c r ^ 2 = -1 := by
    simpa [hc_r1] using
      hc_rel r (by rw [hbits]; simp) (r + 1) (by rw [hbits]; simp) (Nat.lt_succ_self r)
  have hη_I : c r = Complex.I ∨ c r = -Complex.I := by
    rcases mul_eq_zero.mp (show (c r - Complex.I) * (c r + Complex.I) = 0 by
      linear_combination hcr_sq - Complex.I_sq) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  refine ⟨c r, hη_I, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hev := congrArg (Polynomial.eval (z (2 ^ (r + 1) + k))) hpoly
    rw [nodalPoly_eval, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hc_r1] at hev
    have hne1 : z (2 ^ (r + 1) + k) ^ 2 ^ (r + 1) - 1 ≠ 0 := fun h0 ↦ by
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp
        ((isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) _).mpr (sub_eq_zero.mp h0))
      rw [Finset.mem_range] at hj; have := isDiskLejaSeq_injective hz hjeq; omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right hne1)
  · set u : ℂ := z (2 ^ (r + 1) + 2 ^ r + k) ^ 2 ^ r
    have hpow2 : (u ^ 2) ^ 2 = 1 := by
      have h4 : z (2 ^ (r + 1) + 2 ^ r + k) ^ 2 ^ (r + 2) = 1 :=
        (isDiskLejaSeq_mem_image_two_pow_iff hz (r + 2) _).mp
          (Finset.mem_image_of_mem z (Finset.mem_range.mpr (by
            have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by rw [pow_succ, pow_succ]; ring
            omega)))
      rwa [show 2 ^ (r + 2) = 2 ^ r * 2 * 2 by rw [pow_succ, pow_succ], pow_mul, pow_mul] at h4
    have hfac : (u - c r) * (u ^ 2 - 1) * (u + c r) = 0 := by
      linear_combination hpow2 - (u ^ 2 - 1) * hcr_sq
    have hne_prev : (u - c r) * (u ^ 2 - 1) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval (z (2 ^ (r + 1) + 2 ^ r + k))) hpoly
      simp only [nodalPoly_eval, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hc_r1] at hev
      have hu2 : z (2 ^ (r + 1) + 2 ^ r + k) ^ 2 ^ (r + 1) = u ^ 2 := by
        dsimp only [u]; rw [← pow_mul, ← pow_succ]
      rw [hu2, show z (2 ^ (r + 1) + 2 ^ r + k) ^ 2 ^ r = u from rfl, h0] at hev
      obtain ⟨j, hj, hjeq⟩ := Finset.prod_eq_zero_iff.mp hev
      rw [Finset.mem_range] at hj; have := isDiskLejaSeq_injective hz (sub_eq_zero.mp hjeq); omega
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hne_prev)

/-- The real parts of the first half of the dyadic block `2^(r+1) + k` (`k < 2^r`) are pairwise
distinct for every `r ≥ 1`. -/
theorem isDiskLejaSeq_block_first_half_re_injOn {z : ℕ → ℂ} (hz : IsDiskLejaSeq z)
    {r : ℕ} (hr : 1 ≤ r) :
    Set.InjOn (fun k ↦ (z (2 ^ (r + 1) + k)).re) (Finset.range (2 ^ r) : Set ℕ) := by
  obtain ⟨η, hη, hfirst, _⟩ := isDiskLejaSeq_block_half hz hr
  intro j hj k hk hre
  rw [Finset.mem_coe, Finset.mem_range] at hj hk
  set u := z (2 ^ (r + 1) + j)
  set v := z (2 ^ (r + 1) + k)
  have hu_im : u.im ^ 2 = v.im ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq u
    have h2 := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply, isDiskLejaSeq_norm_eq_one hz (2 ^ (r + 1) + j)] at h1
    rw [Complex.normSq_apply, isDiskLejaSeq_norm_eq_one hz (2 ^ (r + 1) + k)] at h2
    have hre' : u.re = v.re := hre
    rw [hre'] at h1; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_im with him | him
  · have := isDiskLejaSeq_injective hz (Complex.ext hre him); omega
  · exfalso
    have hconj : v = starRingEnd ℂ u := Complex.ext hre.symm (by simp [him])
    have hpow_v : v ^ 2 ^ r = -η := by
      rw [hconj, ← map_pow, hfirst j hj]; rcases hη with rfl | rfl <;> simp
    exact eq_neg_of_pm_I_false hη ((hfirst k hk).symm.trans hpow_v)

/-- Every real part from the second half `2^(r+1) + 2^r + k` (`k < 2^r`) already appears in the
first half `2^(r+1) + j` (`j < 2^r`) for every `r ≥ 1`. -/
theorem isDiskLejaSeq_block_second_half_re_mem {z : ℕ → ℂ} (hz : IsDiskLejaSeq z)
    {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < 2 ^ r) :
    (z (2 ^ (r + 1) + 2 ^ r + k)).re ∈
      (Finset.range (2 ^ r)).image (fun j ↦ (z (2 ^ (r + 1) + j)).re) := by
  obtain ⟨η, hη, _, hsecond⟩ := isDiskLejaSeq_block_half hz hr
  set w := z (2 ^ (r + 1) + 2 ^ r + k)
  set u := starRingEnd ℂ w
  have hu_pow : u ^ 2 ^ r = η := by
    rw [← map_pow, hsecond k hk]; rcases hη with rfl | rfl <;> simp
  have hu_pow2 : u ^ 2 ^ (r + 1) = -1 := by
    rw [pow_succ, pow_mul, hu_pow]; rcases hη with rfl | rfl <;> simp [Complex.I_sq]
  obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp
    ((isDiskLejaSeq_mem_image_two_pow_iff hz (r + 2) u).mpr
      (by rw [pow_succ, pow_mul, hu_pow2]; norm_num))
  rw [Finset.mem_range] at hi
  have hi_ge : 2 ^ (r + 1) ≤ i := by
    by_contra hlt; push Not at hlt
    have h1 := (isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) u).mp
      (hiu ▸ Finset.mem_image_of_mem z (Finset.mem_range.mpr hlt))
    rw [hu_pow2] at h1; norm_num at h1
  have hi_lt : i < 2 ^ (r + 1) + 2 ^ r := by
    by_contra hge; push Not at hge
    have hm_lt : i - (2 ^ (r + 1) + 2 ^ r) < 2 ^ r := by
      have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by rw [pow_succ, pow_succ]; ring
      omega
    have heq := hsecond (i - (2 ^ (r + 1) + 2 ^ r)) hm_lt
    rw [show 2 ^ (r + 1) + 2 ^ r + (i - (2 ^ (r + 1) + 2 ^ r)) = i by omega, hiu, hu_pow] at heq
    exact eq_neg_of_pm_I_false hη heq
  refine Finset.mem_image.mpr ⟨i - 2 ^ (r + 1), Finset.mem_range.mpr (by omega), ?_⟩
  rw [show 2 ^ (r + 1) + (i - 2 ^ (r + 1)) = i by omega, hiu, Complex.conj_re]

end Leja

end
