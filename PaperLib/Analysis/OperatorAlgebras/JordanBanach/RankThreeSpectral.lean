/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.OrderStateCone
public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualJBW
public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualOrder
public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.FactorPeirce

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce

/-!
# Type $I_3$ Factor Trace, Minimal Peeling, and Spectral Theorem

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), §2.9 and §4.2,
this module establishes the canonical trace `tr3`, minimal-projection peeling, and the 3-term
spectral decomposition for any rank-3 Type I JBW-factor `M = FactorCompress J z hz` (admitting
three pairwise orthogonal strongly connected minimal projections `e₀, e₁, e₂` summing to `1`).

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §2.9 and §4.2.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone PaperLib.JBAlgebra.BidualJBW
open PaperLib.JBAlgebra.BidualExposedFactor PaperLib.JBAlgebra.TypeIFactorPeirce
open scoped JordanAlgHom

namespace PaperLib.JBAlgebra.TypeIFactorRank3Spectral

/-! ### 1. Rank-3 Trace, Peirce 6-Block Decomposition, and Minimal Peeling -/

section RankThreeTrace

variable {M : Type*} [JBAlgebra M]

/-- Symmetry of minimal-projection coefficients: for any two minimal projections `e, q` in a
JB-algebra `M`, `minCoeff he q = minCoeff hq e`. -/
theorem minCoeff_symm {e q : M} (he : IsMinimalProj e) (hq : IsMinimalProj q) :
    minCoeff he q = minCoeff hq e := by
  have h1 : minCoeff he q * (minCoeff hq e - minCoeff he q) = 0 := by
    have hfun := CommJordan.quadOp_quadOp_apply ℝ e q e
    have hUe : CommJordan.quadOp ℝ e e = e := by
      rw [CommJordan.quadOp_apply, he.1, he.1, two_smul]; abel
    have hLHS : CommJordan.quadOp ℝ (CommJordan.quadOp ℝ e q) e =
        (minCoeff he q * minCoeff he q) • e := by
      rw [quadOp_eq_minCoeff he q, CommJordan.quadOp_smul, LinearMap.smul_apply, hUe, sq]
    have hRHS : CommJordan.quadOp ℝ e (CommJordan.quadOp ℝ q (CommJordan.quadOp ℝ e e)) =
        (minCoeff hq e * minCoeff he q) • e := by
      rw [hUe, quadOp_eq_minCoeff hq e, map_smul, quadOp_eq_minCoeff he q, smul_smul]
    have heq : (minCoeff he q * (minCoeff hq e - minCoeff he q)) • e = 0 := by
      have hdiff : CommJordan.quadOp ℝ e (CommJordan.quadOp ℝ q (CommJordan.quadOp ℝ e e)) -
          CommJordan.quadOp ℝ (CommJordan.quadOp ℝ e q) e = 0 := by rw [← hfun, sub_self]
      rw [hRHS, hLHS, ← sub_smul] at hdiff
      convert hdiff using 2; ring
    exact (smul_eq_zero.mp heq).resolve_right he.2.1
  have h2 : minCoeff hq e * (minCoeff he q - minCoeff hq e) = 0 := by
    have hfun := CommJordan.quadOp_quadOp_apply ℝ q e q
    have hUq : CommJordan.quadOp ℝ q q = q := by
      rw [CommJordan.quadOp_apply, hq.1, hq.1, two_smul]; abel
    have hLHS : CommJordan.quadOp ℝ (CommJordan.quadOp ℝ q e) q =
        (minCoeff hq e * minCoeff hq e) • q := by
      rw [quadOp_eq_minCoeff hq e, CommJordan.quadOp_smul, LinearMap.smul_apply, hUq, sq]
    have hRHS : CommJordan.quadOp ℝ q (CommJordan.quadOp ℝ e (CommJordan.quadOp ℝ q q)) =
        (minCoeff he q * minCoeff hq e) • q := by
      rw [hUq, quadOp_eq_minCoeff he q, map_smul, quadOp_eq_minCoeff hq e, smul_smul]
    have heq : (minCoeff hq e * (minCoeff he q - minCoeff hq e)) • q = 0 := by
      have hdiff : CommJordan.quadOp ℝ q (CommJordan.quadOp ℝ e (CommJordan.quadOp ℝ q q)) -
          CommJordan.quadOp ℝ (CommJordan.quadOp ℝ q e) q = 0 := by rw [← hfun, sub_self]
      rw [hRHS, hLHS, ← sub_smul] at hdiff
      convert hdiff using 2; ring
    exact (smul_eq_zero.mp heq).resolve_right hq.2.1
  nlinarith

/-- For orthogonal projections `e_i, e_j`, the off-diagonal Peirce projection
`4 • (e_i * (e_j * y))` lies in `M_{1/2}(e_i) ∩ M_{1/2}(e_j)`. -/
theorem peirceOffDiag_mem {f g : M} (hf : f * f = f) (hg : g * g = g)
    (hfg : f * g = 0) (y : M) :
    let w := (4 : ℝ) • (f * (g * y))
    f * w = (1 / 2 : ℝ) • w ∧ g * w = (1 / 2 : ℝ) • w := by
  intro w
  have h1f : (1 - f) * (1 - f) = 1 - f := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hf]; abel
  have hfg' : (1 - f) * g = g := by rw [sub_mul, one_mul, hfg, sub_zero]
  have hsplit_f := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f y
  set y1 := CommJordan.peirceProjOne ℝ f y
  set yh := CommJordan.peirceProjHalf ℝ f y
  set y0 := CommJordan.peirceProjZero ℝ f y
  have hgy1 : g * y1 = 0 :=
    mul_eq_zero_of_orthog_proj_mem hf (by rw [mul_comm, hfg])
      ((CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.peirceProjOne_mem_peirceOne ℝ hf y))
  have hfgy0 : f * (g * y0) = 0 := by
    rw [mul_mul_comm_of_orthog_proj hf hfg y0,
      (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.peirceProjZero_mem_peirceZero ℝ hf y),
      mul_zero]
  have hfyh : f * yh = (1 / 2 : ℝ) • yh := mul_peirceProjHalf hf y
  have hfgy : f * (g * y) = (1 / 2 : ℝ) • (g * yh) := by
    conv_lhs => rw [hsplit_f, mul_add g, mul_add g, hgy1, zero_add, mul_add, hfgy0, add_zero,
      mul_mul_comm_of_orthog_proj hf hfg yh, hfyh, mul_smul_comm]
  have hUg_yh : CommJordan.quadOp ℝ g yh = 0 := by
    have hU1fg : CommJordan.quadOp ℝ (1 - f) g = g := by
      rw [CommJordan.quadOp_apply, h1f, hfg', hfg', two_smul]; abel
    have hU1f_yh : CommJordan.quadOp ℝ (1 - f) yh = 0 := by
      have h1fyh : (1 - f) * yh = (1 / 2 : ℝ) • yh := by rw [sub_mul, one_mul, hfyh]; module
      rw [CommJordan.quadOp_apply, h1f, h1fyh, mul_smul_comm, h1fyh, smul_smul]; module
    have h := CommJordan.quadOp_quadOp_apply ℝ (1 - f) g yh
    rw [hU1fg, hU1f_yh, map_zero, map_zero] at h
    exact h
  have hgyh_half : g * (g * yh) = (1 / 2 : ℝ) • (g * yh) := by
    have hsp := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ g yh
    have hp1 : CommJordan.peirceProjOne ℝ g yh = 0 := by
      rw [← quadOp_proj_eq_peirceProjOne hg, hUg_yh]
    have h1 : g * yh = (1 / 2 : ℝ) • CommJordan.peirceProjHalf ℝ g yh := by
      conv_lhs => rw [hsp, hp1, zero_add, mul_add, mul_peirceProjHalf hg,
        mul_peirceProjZero hg, add_zero]
    rw [h1, mul_smul_comm, mul_peirceProjHalf hg]
  have hgw : g * w = (1 / 2 : ℝ) • w := by
    dsimp only [w]
    rw [hfgy, smul_smul, mul_smul_comm, hgyh_half, smul_comm]
  have hfw : f * w = (1 / 2 : ℝ) • w := by
    dsimp only [w]
    rw [mul_mul_comm_of_orthog_proj hf hfg y]
    have h1g : (1 - g) * (1 - g) = 1 - g := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hg]; abel
    have hgf : g * f = 0 := by rw [mul_comm, hfg]
    have hgf' : (1 - g) * f = f := by rw [sub_mul, one_mul, hgf, sub_zero]
    have hsplit_g := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ g y
    set z1 := CommJordan.peirceProjOne ℝ g y
    set zh := CommJordan.peirceProjHalf ℝ g y
    set z0 := CommJordan.peirceProjZero ℝ g y
    have hfz1 : f * z1 = 0 :=
      mul_eq_zero_of_orthog_proj_mem hg (by rw [mul_comm, hgf])
        ((CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.peirceProjOne_mem_peirceOne ℝ hg y))
    have hgfz0 : g * (f * z0) = 0 := by
      rw [mul_mul_comm_of_orthog_proj hg hgf z0,
        (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.peirceProjZero_mem_peirceZero ℝ hg y),
        mul_zero]
    have hgzh : g * zh = (1 / 2 : ℝ) • zh := mul_peirceProjHalf hg y
    have hgfy : g * (f * y) = (1 / 2 : ℝ) • (f * zh) := by
      conv_lhs => rw [hsplit_g, mul_add f, mul_add f, hfz1, zero_add, mul_add, hgfz0, add_zero,
        mul_mul_comm_of_orthog_proj hg hgf zh, hgzh, mul_smul_comm]
    have hUf_zh : CommJordan.quadOp ℝ f zh = 0 := by
      have hU1gf : CommJordan.quadOp ℝ (1 - g) f = f := by
        rw [CommJordan.quadOp_apply, h1g, hgf', hgf', two_smul]; abel
      have hU1g_zh : CommJordan.quadOp ℝ (1 - g) zh = 0 := by
        have h1gzh : (1 - g) * zh = (1 / 2 : ℝ) • zh := by rw [sub_mul, one_mul, hgzh]; module
        rw [CommJordan.quadOp_apply, h1g, h1gzh, mul_smul_comm, h1gzh, smul_smul]; module
      have h := CommJordan.quadOp_quadOp_apply ℝ (1 - g) f zh
      rw [hU1gf, hU1g_zh, map_zero, map_zero] at h
      exact h
    have hfzh_half : f * (f * zh) = (1 / 2 : ℝ) • (f * zh) := by
      have hsp := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f zh
      have hp1 : CommJordan.peirceProjOne ℝ f zh = 0 := by
        rw [← quadOp_proj_eq_peirceProjOne hf, hUf_zh]
      have h1 : f * zh = (1 / 2 : ℝ) • CommJordan.peirceProjHalf ℝ f zh := by
        conv_lhs => rw [hsp, hp1, zero_add, mul_add, mul_peirceProjHalf hf,
          mul_peirceProjZero hf, add_zero]
      rw [h1, mul_smul_comm, mul_peirceProjHalf hf]
    rw [hgfy, smul_smul, mul_smul_comm, hfzh_half, smul_comm]
  exact ⟨hfw, hgw⟩

/-- For three pairwise orthogonal minimal projections `e₀, e₁, e₂` summing to `1`, every element
`y : M` admits the 6-block Peirce decomposition
`y = φ₀(y)•e₀ + φ₁(y)•e₁ + φ₂(y)•e₂ + y₀₁ + y₀₂ + y₁₂` with `y_{ij} = 4•(e_i*(e_j*y))`. -/
theorem peirce_decomp_three {e₀ e₁ e₂ : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) (y : M) :
    y = minCoeff he₀ y • e₀ + minCoeff he₁ y • e₁ + minCoeff he₂ y • e₂ +
      (4 : ℝ) • (e₀ * (e₁ * y)) + (4 : ℝ) • (e₀ * (e₂ * y)) +
      (4 : ℝ) • (e₁ * (e₂ * y)) := by
  set y01 := (4 : ℝ) • (e₀ * (e₁ * y))
  set y02 := (4 : ℝ) • (e₀ * (e₂ * y))
  set y12 := (4 : ℝ) • (e₁ * (e₂ * y))
  have hy01 := peirceOffDiag_mem he₀.1 he₁.1 h01 y
  have hy02 := peirceOffDiag_mem he₀.1 he₂.1 h02 y
  have hy12 := peirceOffDiag_mem he₁.1 he₂.1 h12 y
  have h10 : e₁ * e₀ = 0 := by rw [mul_comm, h01]
  have h20 : e₂ * e₀ = 0 := by rw [mul_comm, h02]
  have h21 : e₂ * e₁ = 0 := by rw [mul_comm, h12]
  have he2_y01 : e₂ * y01 = 0 := by
    have h01_idem : (e₀ + e₁) * (e₀ + e₁) = e₀ + e₁ := by
      rw [add_mul, mul_add, mul_add, he₀.1, he₁.1, h01, h10, add_zero, zero_add]
    exact mul_eq_zero_of_orthog_proj_mem h01_idem (by rw [mul_add, h20, h21, add_zero])
      (by rw [add_mul, hy01.1, hy01.2]; module)
  have he1_y02 : e₁ * y02 = 0 := by
    have h02_idem : (e₀ + e₂) * (e₀ + e₂) = e₀ + e₂ := by
      rw [add_mul, mul_add, mul_add, he₀.1, he₂.1, h02, h20, add_zero, zero_add]
    exact mul_eq_zero_of_orthog_proj_mem h02_idem (by rw [mul_add, h10, h12, add_zero])
      (by rw [add_mul, hy02.1, hy02.2]; module)
  have he0_y12 : e₀ * y12 = 0 := by
    have h12_idem : (e₁ + e₂) * (e₁ + e₂) = e₁ + e₂ := by
      rw [add_mul, mul_add, mul_add, he₁.1, he₂.1, h12, h21, add_zero, zero_add]
    exact mul_eq_zero_of_orthog_proj_mem h12_idem (by rw [mul_add, h01, h02, add_zero])
      (by rw [add_mul, hy12.1, hy12.2]; module)
  -- Check `e_i * y = e_i * RHS` for `i = 0, 1, 2` and sum using `e₀ + e₁ + e₂ = 1`:
  have hmul_id : ∀ {f g h : M} (hf : IsMinimalProj f) (_hg : g * g = g) (_hh : h * h = h),
      f * g = 0 → f * h = 0 → f + g + h = 1 →
      f * y = minCoeff hf y • f + (2 : ℝ) • (f * (g * y)) + (2 : ℝ) • (f * (h * y)) := by
    intro f g h hf _ _ hfg hfh hfgh
    have hgh : g + h = 1 - f := by rw [← hfgh]; abel
    have hsp := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f y
    have hp1 : CommJordan.peirceProjOne ℝ f y = minCoeff hf y • f := by
      rw [← quadOp_proj_eq_peirceProjOne hf.1, quadOp_eq_minCoeff hf y]
    have hfy : f * y = minCoeff hf y • f + (1 / 2 : ℝ) • CommJordan.peirceProjHalf ℝ f y := by
      conv_lhs => rw [hsp, hp1, mul_add, mul_add, mul_smul_comm, hf.1,
        mul_peirceProjHalf hf.1, mul_peirceProjZero hf.1, add_zero]
    have h2 : f * (g * y) + f * (h * y) = (1 / 4 : ℝ) • CommJordan.peirceProjHalf ℝ f y := by
      rw [← mul_add, ← add_mul, hgh, sub_mul, one_mul, mul_sub, hfy, mul_add, mul_smul_comm,
        hf.1, mul_smul_comm, mul_peirceProjHalf hf.1, smul_smul]
      module
    rw [hfy, add_assoc, ← smul_add, h2, smul_smul]; norm_num
  have h0 : e₀ * y = minCoeff he₀ y • e₀ + (2 : ℝ) • (e₀ * (e₁ * y)) +
      (2 : ℝ) • (e₀ * (e₂ * y)) := hmul_id he₀ he₁.1 he₂.1 h01 h02 hsum
  have h1 : e₁ * y = minCoeff he₁ y • e₁ + (2 : ℝ) • (e₁ * (e₀ * y)) +
      (2 : ℝ) • (e₁ * (e₂ * y)) :=
    hmul_id he₁ he₀.1 he₂.1 h10 h12 (by rw [← hsum]; abel)
  have h2 : e₂ * y = minCoeff he₂ y • e₂ + (2 : ℝ) • (e₂ * (e₀ * y)) +
      (2 : ℝ) • (e₂ * (e₁ * y)) :=
    hmul_id he₂ he₀.1 he₁.1 h20 h21 (by rw [← hsum]; abel)
  have h10_comm : e₁ * (e₀ * y) = e₀ * (e₁ * y) := mul_mul_comm_of_orthog_proj he₁.1 h10 y
  have h20_comm : e₂ * (e₀ * y) = e₀ * (e₂ * y) := mul_mul_comm_of_orthog_proj he₂.1 h20 y
  have h21_comm : e₂ * (e₁ * y) = e₁ * (e₂ * y) := mul_mul_comm_of_orthog_proj he₂.1 h21 y
  rw [h10_comm] at h1
  rw [h20_comm, h21_comm] at h2
  have htot : y = e₀ * y + e₁ * y + e₂ * y := by rw [← add_mul, ← add_mul, hsum, one_mul]
  have hsum_eq := congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2
  rw [← htot] at hsum_eq
  conv_lhs => rw [hsum_eq]
  module

/-- Canonical trace `tr(y) = φ₀(y) + φ₁(y) + φ₂(y)` on a rank-3 JB-algebra. -/
def tr3 {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) (y : M) : ℝ :=
  minCoeff he₀ y + minCoeff he₁ y + minCoeff he₂ y

theorem tr3_add {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) (x y : M) :
    tr3 he₀ he₁ he₂ (x + y) = tr3 he₀ he₁ he₂ x + tr3 he₀ he₁ he₂ y := by
  dsimp only [tr3]; rw [minCoeff_add, minCoeff_add, minCoeff_add]; ring

theorem tr3_smul {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) (c : ℝ) (x : M) :
    tr3 he₀ he₁ he₂ (c • x) = c * tr3 he₀ he₁ he₂ x := by
  dsimp only [tr3]; rw [minCoeff_smul, minCoeff_smul, minCoeff_smul]; ring

theorem tr3_zero {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) : tr3 he₀ he₁ he₂ 0 = 0 := by
  dsimp only [tr3]; rw [minCoeff_zero, minCoeff_zero, minCoeff_zero]; norm_num

theorem tr3_one {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) : tr3 he₀ he₁ he₂ 1 = 3 := by
  dsimp only [tr3]; rw [minCoeff_one, minCoeff_one, minCoeff_one]; norm_num

theorem tr3_nonneg {e₀ e₁ e₂ : M} (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁)
    (he₂ : IsMinimalProj e₂) {y : M} (hy : IsPos y) : 0 ≤ tr3 he₀ he₁ he₂ y := by
  dsimp only [tr3]
  linarith [minCoeff_nonneg he₀ hy, minCoeff_nonneg he₁ hy, minCoeff_nonneg he₂ hy]

/-- Every minimal projection `q` in a rank-3 JB-algebra has `tr3 q = 1`. -/
theorem tr3_minimalProj {e₀ e₁ e₂ q : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (hsum : e₀ + e₁ + e₂ = 1) (hq : IsMinimalProj q) :
    tr3 he₀ he₁ he₂ q = 1 := by
  dsimp only [tr3]
  rw [minCoeff_symm he₀ hq, minCoeff_symm he₁ hq, minCoeff_symm he₂ hq,
    ← minCoeff_add hq, ← minCoeff_add hq, hsum, minCoeff_one]

/-- Off-diagonal Peirce product: if `u ∈ M_{1/2}(e₀) ∩ M_{1/2}(e₁)` and
`v ∈ M_{1/2}(e₁) ∩ M_{1/2}(e₂)`, then `u * v ∈ M_{1/2}(e₀) ∩ M_{1/2}(e₂)` and `e₁ * (u * v) = 0`. -/
theorem peirceOffDiag_mul_mem {f g h u v : M}
    (hf : f * f = f) (_hg : g * g = g) (hh : h * h = h)
    (_hfg : f * g = 0) (_hfh : f * h = 0) (_hgh : g * h = 0) (hfgh : f + g + h = 1)
    (hfu : f * u = (1 / 2 : ℝ) • u) (hgu : g * u = (1 / 2 : ℝ) • u)
    (hgv : g * v = (1 / 2 : ℝ) • v) (hhv : h * v = (1 / 2 : ℝ) • v) :
    f * (u * v) = (1 / 2 : ℝ) • (u * v) ∧ h * (u * v) = (1 / 2 : ℝ) • (u * v) ∧
      g * (u * v) = 0 := by
  have hhu : h * u = 0 := by
    have h1 : (f + g + h) * u = u := by rw [hfgh, one_mul]
    rw [add_mul, add_mul, hfu, hgu] at h1
    linear_combination (norm := module) h1
  have hfv : f * v = 0 := by
    have h1 : (f + g + h) * v = v := by rw [hfgh, one_mul]
    rw [add_mul, add_mul, hgv, hhv] at h1
    linear_combination (norm := module) h1
  have h1 : f * (u * v) = (1 / 2 : ℝ) • (u * v) := by
    have hmem := CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hf
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hfu))
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hfv)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp hmem
  have h2 : h * (u * v) = (1 / 2 : ℝ) • (u * v) := by
    rw [mul_comm u v]
    have hmem := CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hh
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hhv))
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hhu)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp hmem
  have h3 : g * (u * v) = 0 := by
    have htot : (f + g + h) * (u * v) = u * v := by rw [hfgh, one_mul]
    rw [add_mul, add_mul, h1, h2] at htot
    linear_combination (norm := module) htot
  exact ⟨h1, h2, h3⟩

/-- Faithfulness of `tr3` on squares: `tr3 (y * y) = 0 → y = 0`. -/
theorem eq_zero_of_tr3_mul_self_eq_zero {e₀ e₁ e₂ y : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (_h01 : e₀ * e₁ = 0) (_h02 : e₀ * e₂ = 0) (_h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) (htr : tr3 he₀ he₁ he₂ (y * y) = 0) : y = 0 := by
  have h0_zero : minCoeff he₀ (y * y) = 0 := by
    dsimp only [tr3] at htr
    linarith [minCoeff_nonneg he₀ ⟨y, rfl⟩, minCoeff_nonneg he₁ ⟨y, rfl⟩,
      minCoeff_nonneg he₂ ⟨y, rfl⟩]
  have h1_zero : minCoeff he₁ (y * y) = 0 := by
    dsimp only [tr3] at htr
    linarith [minCoeff_nonneg he₀ ⟨y, rfl⟩, minCoeff_nonneg he₁ ⟨y, rfl⟩,
      minCoeff_nonneg he₂ ⟨y, rfl⟩]
  have h2_zero : minCoeff he₂ (y * y) = 0 := by
    dsimp only [tr3] at htr
    linarith [minCoeff_nonneg he₀ ⟨y, rfl⟩, minCoeff_nonneg he₁ ⟨y, rfl⟩,
      minCoeff_nonneg he₂ ⟨y, rfl⟩]
  -- If `U_f (y * y) = 0` for a projection `f`, then `f * y = 0`!
  have hmul_zero : ∀ {f : M} (hf : IsMinimalProj f), minCoeff hf (y * y) = 0 → f * y = 0 := by
    intro f hf hmf
    have hU0 : CommJordan.quadOp ℝ f (y * y) = 0 := by
      rw [quadOp_eq_minCoeff hf, hmf, zero_smul]
    have hsp := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f y
    set y1 := CommJordan.peirceProjOne ℝ f y
    set yh := CommJordan.peirceProjHalf ℝ f y
    set y0 := CommJordan.peirceProjZero ℝ f y
    have hy1_mem := CommJordan.peirceProjOne_mem_peirceOne ℝ hf.1 y
    have hyh_mem := CommJordan.peirceProjHalf_mem_peirceHalf ℝ hf.1 y
    have hy0_mem := CommJordan.peirceProjZero_mem_peirceZero ℝ hf.1 y
    have hy1y0 : y1 * y0 = 0 :=
      CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hf.1 hy1_mem hy0_mem
    have hyy : y * y = (y1 * y1 + yh * yh + y0 * y0) +
        (2 : ℝ) • (y1 * yh + y0 * yh) := by
      conv_lhs => rw [hsp]
      rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        hy1y0, mul_comm y0 y1, hy1y0, mul_comm yh y1, mul_comm yh y0, smul_add, two_smul, two_smul]
      abel
    have hU_y1yh : CommJordan.quadOp ℝ f (y1 * yh) = 0 := by
      rw [quadOp_proj_eq_peirceProjOne hf.1, mul_comm y1 yh]
      exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceHalf ℝ
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ hf.1 hyh_mem hy1_mem)
    have hU_y0yh : CommJordan.quadOp ℝ f (y0 * yh) = 0 := by
      rw [quadOp_proj_eq_peirceProjOne hf.1, mul_comm y0 yh]
      exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceHalf ℝ
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hf.1 hyh_mem hy0_mem)
    have hU_y0y0 : CommJordan.quadOp ℝ f (y0 * y0) = 0 := by
      rw [quadOp_proj_eq_peirceProjOne hf.1]
      exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceZero ℝ
        (CommJordan.mul_mem_peirceZero ℝ hf.1 hy0_mem hy0_mem)
    have hsum0 : CommJordan.quadOp ℝ f (y1 * y1) + CommJordan.quadOp ℝ f (yh * yh) = 0 := by
      rw [hyy, map_add, map_add, map_add, map_smul, map_add, hU_y1yh, hU_y0yh, add_zero, smul_zero,
        add_zero, hU_y0y0, add_zero] at hU0
      exact hU0
    have hpos1 : IsPos (CommJordan.quadOp ℝ f (y1 * y1)) := isPos_quadOp f ⟨y1, rfl⟩
    have hpos2 : IsPos (CommJordan.quadOp ℝ f (yh * yh)) := isPos_quadOp f ⟨yh, rfl⟩
    have hU1_zero : CommJordan.quadOp ℝ f (y1 * y1) = 0 := by
      have hneg : IsPos (-(CommJordan.quadOp ℝ f (y1 * y1))) := by
        have : -(CommJordan.quadOp ℝ f (y1 * y1)) = CommJordan.quadOp ℝ f (yh * yh) :=
          (eq_neg_of_add_eq_zero_right hsum0).symm
        rwa [this]
      exact isPos_antisymm hpos1 hneg
    have hU2_zero : CommJordan.quadOp ℝ f (yh * yh) = 0 := by
      rw [hU1_zero, zero_add] at hsum0; exact hsum0
    have hy1_zero : y1 = 0 := by
      have hsq : y1 * y1 = 0 := by
        rw [quadOp_proj_eq_peirceProjOne hf.1,
          CommJordan.peirceProjOne_eq_self_of_mem_peirceOne ℝ
            (CommJordan.mul_mem_peirceOne ℝ hf.1 hy1_mem hy1_mem)] at hU1_zero
        exact hU1_zero
      have hnorm : ‖y1‖ ^ 2 = 0 := by rw [← JBAlgebra.norm_mul_self y1, hsq, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hyh_zero : yh = 0 := by
      have hmem := CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hf.1
        hyh_mem hyh_mem
      obtain ⟨u1, hu1, u0, hu0, hsu⟩ := Submodule.mem_sup.mp hmem
      have hu10 : u1 = 0 := by
        rw [← hsu, map_add, quadOp_proj_eq_peirceProjOne hf.1, quadOp_proj_eq_peirceProjOne hf.1,
          CommJordan.peirceProjOne_eq_self_of_mem_peirceOne ℝ hu1,
          CommJordan.peirceProjOne_eq_zero_of_mem_peirceZero ℝ hu0, add_zero] at hU2_zero
        exact hU2_zero
      have hfyhh : f * (yh * yh) = 0 := by
        rw [← hsu, hu10, zero_add]; exact (CommJordan.mem_peirceZero_iff ℝ).mp hu0
      have hj : (yh * yh) * (f * yh) = (f * (yh * yh)) * yh := by
        have := IsCommJordan.lmul_comm_rmul_rmul yh f
        simpa only [mul_comm] using this
      rw [mul_peirceProjHalf hf.1, mul_smul_comm, hfyhh, zero_mul] at hj
      have hyh3 : (yh * yh) * yh = 0 := (smul_eq_zero.mp hj).resolve_left (by norm_num)
      have hyh4 : (yh * yh) * (yh * yh) = 0 := by
        have := IsCommJordan.lmul_comm_rmul_rmul yh yh
        rw [mul_comm yh (yh * yh), hyh3, mul_zero] at this; exact this
      have hn4 : ‖yh * yh‖ ^ 2 = 0 := by rw [← JBAlgebra.norm_mul_self (yh * yh), hyh4, norm_zero]
      have hn2 : ‖yh‖ ^ 2 = 0 := by rw [← JBAlgebra.norm_mul_self yh, sq_eq_zero_iff.mp hn4]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn2)
    conv_lhs => rw [hsp, hy1_zero, hyh_zero, zero_add, zero_add]
    exact mul_peirceProjZero hf.1 y
  have hfy0 : e₀ * y = 0 := hmul_zero he₀ h0_zero
  have hfy1 : e₁ * y = 0 := hmul_zero he₁ h1_zero
  have hfy2 : e₂ * y = 0 := hmul_zero he₂ h2_zero
  calc
    y = (e₀ + e₁ + e₂) * y := by rw [hsum, one_mul]
    _ = e₀ * y + e₁ * y + e₂ * y := by rw [add_mul, add_mul]
    _ = 0 := by rw [hfy0, hfy1, hfy2, add_zero, add_zero]

/-- **Minimal-projection peeling lemma**: every nonzero projection `p` in a rank-3 JB-algebra
dominates a minimal projection `q ≤ p` (`p * q = q`), obtained explicitly as `α⁻¹ • U_p e_i`. -/
theorem exists_minimalProj_le_of_proj {e₀ e₁ e₂ p : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) (hp : p * p = p) (hp0 : p ≠ 0) :
    ∃ q : M, IsMinimalProj q ∧ p * q = q := by
  have hpeel : ∀ {e : M} (he : IsMinimalProj e), 0 < minCoeff he p →
      ∃ q : M, IsMinimalProj q ∧ p * q = q := by
    intro e he hα
    set α := minCoeff he p
    set q := α⁻¹ • CommJordan.quadOp ℝ p e
    have hUp1 : CommJordan.quadOp ℝ p 1 = p := by rw [quadOp_one_apply, hp]
    have hqq : q * q = q := by
      have hsq : CommJordan.quadOp ℝ p e * CommJordan.quadOp ℝ p e =
          α • CommJordan.quadOp ℝ p e := by
        have h := CommJordan.quadOp_quadOp_apply ℝ p e 1
        rw [quadOp_one_apply, hUp1, quadOp_eq_minCoeff he p, map_smul] at h
        exact h
      dsimp only [q]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul,
        show α⁻¹ * α⁻¹ * α = α⁻¹ by field_simp [hα.ne']]
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have hUpe0 : CommJordan.quadOp ℝ p e = 0 :=
        (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hα.ne')
      have h := CommJordan.quadOp_quadOp_apply ℝ e p 1
      rw [quadOp_one_apply, quadOp_one_apply, he.1, hUpe0, map_zero,
        quadOp_eq_minCoeff he p, smul_mul_assoc, mul_smul_comm, smul_smul, he.1] at h
      have hα2 : α * α = 0 := (smul_eq_zero.mp h).resolve_right he.2.1
      exact hα.ne' (mul_self_eq_zero.mp hα2)
    have hq_min : ∀ y : M, ∃ r : ℝ, CommJordan.quadOp ℝ q y = r • q := fun y ↦ by
      refine ⟨α⁻¹ * minCoeff he (CommJordan.quadOp ℝ p y), ?_⟩
      dsimp only [q]
      rw [CommJordan.quadOp_smul, LinearMap.smul_apply, CommJordan.quadOp_quadOp_apply,
        quadOp_eq_minCoeff he, map_smul, smul_smul, smul_smul]
      congr 1; ring
    have hpq : p * q = q := by
      dsimp only [q]
      rw [mul_smul_comm, quadOp_proj_eq_peirceProjOne hp,
        (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.peirceProjOne_mem_peirceOne ℝ hp e)]
    exact ⟨q, ⟨hqq, hq_ne, hq_min⟩, hpq⟩
  have htr_pos : 0 < tr3 he₀ he₁ he₂ p := by
    have hnn : 0 ≤ tr3 he₀ he₁ he₂ p := tr3_nonneg he₀ he₁ he₂ ⟨p, hp.symm⟩
    refine lt_of_le_of_ne hnn fun h0 ↦ hp0 ?_
    exact eq_zero_of_tr3_mul_self_eq_zero he₀ he₁ he₂ h01 h02 h12 hsum (by rw [hp, ← h0])
  dsimp only [tr3] at htr_pos
  by_cases h0 : 0 < minCoeff he₀ p
  · exact hpeel he₀ h0
  · by_cases h1 : 0 < minCoeff he₁ p
    · exact hpeel he₁ h1
    · exact hpeel he₂ (by linarith)

/-- Every nonzero projection in a rank-3 JB-algebra has `1 ≤ tr3 p`. -/
theorem one_le_tr3_of_proj_ne_zero {e₀ e₁ e₂ p : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) (hp : p * p = p) (hp0 : p ≠ 0) :
    1 ≤ tr3 he₀ he₁ he₂ p := by
  obtain ⟨q, hq_min, hpq⟩ := exists_minimalProj_le_of_proj he₀ he₁ he₂ h01 h02 h12 hsum hp hp0
  have hdiff_pos : IsPos (p - q) :=
    ⟨p - q, by rw [sub_mul, mul_sub, mul_sub, hp, hq_min.1, hpq, mul_comm q p, hpq]; abel⟩
  have htr_diff : 0 ≤ tr3 he₀ he₁ he₂ (p - q) := tr3_nonneg he₀ he₁ he₂ hdiff_pos
  have htr_sub : tr3 he₀ he₁ he₂ (p - q) = tr3 he₀ he₁ he₂ p - tr3 he₀ he₁ he₂ q := by
    rw [sub_eq_add_neg, tr3_add, ← neg_one_smul ℝ q, tr3_smul]; ring
  rw [htr_sub, tr3_minimalProj he₀ he₁ he₂ hsum hq_min] at htr_diff
  linarith

/-- Any projection `p` in a rank-3 JB-algebra decomposes as a finite sum of `≤ 3` pairwise
orthogonal minimal projections `L` (represented as a `List M`), with `tr3 p = L.length`. -/
theorem exists_minimal_proj_decomp_of_proj {e₀ e₁ e₂ : M}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) :
    ∀ (k : ℕ) (p : M), p * p = p → tr3 he₀ he₁ he₂ p < (k : ℝ) + 1 →
      ∃ L : List M,
        (∀ q ∈ L, IsMinimalProj q) ∧
        L.Pairwise (fun q₁ q₂ ↦ q₁ * q₂ = 0) ∧
        L.sum = p ∧
        (∀ q ∈ L, p * q = q) := by
  intro k
  induction k with
  | zero =>
    intro p hp hlt
    by_cases hp0 : p = 0
    · exact ⟨[], by simp, List.Pairwise.nil, by simp [hp0], by simp⟩
    · exfalso
      have := one_le_tr3_of_proj_ne_zero he₀ he₁ he₂ h01 h02 h12 hsum hp hp0
      simp only [Nat.cast_zero, zero_add] at hlt
      linarith
  | succ k ih =>
    intro p hp hlt
    by_cases hp0 : p = 0
    · exact ⟨[], by simp, List.Pairwise.nil, by simp [hp0], by simp⟩
    · obtain ⟨q, hq_min, hpq⟩ := exists_minimalProj_le_of_proj he₀ he₁ he₂ h01 h02 h12 hsum hp hp0
      have hrem_idem : (p - q) * (p - q) = p - q := by
        rw [sub_mul, mul_sub, mul_sub, hp, hpq, mul_comm q p, hpq, hq_min.1]; abel
      have htr_rem : tr3 he₀ he₁ he₂ (p - q) < (k : ℝ) + 1 := by
        have hsub : tr3 he₀ he₁ he₂ (p - q) = tr3 he₀ he₁ he₂ p - tr3 he₀ he₁ he₂ q := by
          rw [sub_eq_add_neg, tr3_add, ← neg_one_smul ℝ q, tr3_smul]; ring
        rw [hsub, tr3_minimalProj he₀ he₁ he₂ hsum hq_min]
        push_cast at hlt
        linarith
      obtain ⟨L, hL_min, hL_pw, hL_sum, hL_le⟩ := ih (p - q) hrem_idem htr_rem
      have hq_orth : ∀ r ∈ L, q * r = 0 := fun r hr ↦ by
        have h1 : (p - q) * r = r := hL_le r hr
        have hqpq : q * (p - q) = 0 := by rw [mul_sub, mul_comm q p, hpq, hq_min.1, sub_self]
        exact mul_eq_zero_of_orthog_proj_mem hrem_idem hqpq h1
      refine ⟨q :: L, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hq_min
        · exact hL_min r hr
      · exact List.pairwise_cons.mpr ⟨hq_orth, hL_pw⟩
      · simp [hL_sum]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hpq
        · have h1 := hL_le r hr
          rw [sub_mul, hq_orth r hr, sub_zero] at h1
          exact h1

end RankThreeTrace

/-! ### 2. Spectral Decomposition of Any Element in a Rank-3 `FactorCompress` -/

section RankThreeSpectral

variable {A : Type*} [JBAlgebra A] {z : Bidual A} {hz : IsCentralProj z}

/-- Range projection inside `FactorCompress A z hz` for an increasing sequence `u : ℕ → M`
satisfying `0 ≤ u k ≤ 1` and `u (k + 1) * u (k + 1) = u k`. -/
theorem exists_monotone_rangeProj_factor (u : ℕ → FactorCompress A z hz)
    (h0 : ∀ k, IsPos (u k)) (h1 : ∀ k, IsPos (1 - u k))
    (hsq : ∀ k, u (k + 1) * u (k + 1) = u k)
    (hmono : ∀ k, IsPos (u (k + 1) - u k)) :
    ∃ r : FactorCompress A z hz,
      r * r = r ∧ IsPos (r - u 0) ∧
      ∀ v : FactorCompress A z hz, (∀ k, u k * v = 0) → r * v = 0 := by
  have hle : ∀ m n : ℕ, m ≤ n → IsPos (u n - u m) := by
    intro m n hmn
    induction hmn with
    | refl => simpa using isPos_zero (FactorCompress A z hz)
    | @step k _ ih =>
      have hadd := isPos_add ih (hmono k)
      have heq : u k - u m + (u (k + 1) - u k) = u (k + 1) - u m := by abel
      rwa [heq] at hadd
  let S : Set (Bidual A) := Set.range fun k : ℕ ↦ (u k).val
  have hne : S.Nonempty := ⟨(u 0).val, 0, rfl⟩
  have hdir : DirectedOn (fun x y : Bidual A ↦ IsPos (y - x)) S := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨(u (max m n)).val, ⟨max m n, rfl⟩,
      (FactorCompress.isPos_iff _).mp (hle m (max m n) (le_max_left m n)),
      (FactorCompress.isPos_iff _).mp (hle n (max m n) (le_max_right m n))⟩
  have hbdd : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    rintro _ ⟨k, rfl⟩
    exact norm_le_of_isPos_of_isPos_smul_one_sub zero_le_one
      ((FactorCompress.isPos_iff _).mp (h0 k))
      (by
        have hpos_z := (FactorCompress.isPos_iff _).mp (h1 k)
        have h1mz : IsPos (1 - z) := ⟨1 - z, by
          rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hz.1]; abel⟩
        have hsum := isPos_add hpos_z h1mz
        have heq : (1 - u k).val + (1 - z) = (1 : ℝ) • (1 : Bidual A) - (u k).val := by
          rw [FactorCompress.val_sub, FactorCompress.val_one, one_smul]; abel
        rwa [heq] at hsum)
  obtain ⟨r₀, hub, hlub, hr_norm, hr_sup, hstr⟩ := exists_monotone_sup hne hdir hbdd
  have hzr : z * r₀ = r₀ := by
    have h0' : r₀ * (z - 1) = 0 := by
      refine mul_eq_zero_of_strong_approx hstr ?_
      rintro _ ⟨k, rfl⟩
      rw [mul_sub, mul_one, mul_comm (u k).val z, (u k).mul_val, sub_self]
    rw [mul_sub, mul_one, mul_comm r₀ z, sub_eq_zero] at h0'
    exact h0'
  have hr1 : IsPos (1 - r₀) := by
    refine hlub 1 ?_
    rintro _ ⟨k, rfl⟩
    have hpos_z := (FactorCompress.isPos_iff _).mp (h1 k)
    have h1mz : IsPos (1 - z) := ⟨1 - z, by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hz.1]; abel⟩
    have hsum := isPos_add hpos_z h1mz
    have heq : (1 - u k).val + (1 - z) = 1 - (u k).val := by
      rw [FactorCompress.val_sub, FactorCompress.val_one]; abel
    rwa [heq] at hsum
  have hr_idem : r₀ * r₀ = r₀ := by
    apply Bidual.ext_of_state
    intro ρ hρ
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    let η : ℝ := min (ε / 2) ((ε / (2 * (‖r₀‖ + 2))) ^ 2 / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hlt : r₀.toDual ρ - η < sSup ((fun x : Bidual A ↦ x.toDual ρ) '' S) := by
      rw [← hr_sup ρ hρ]; linarith
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk_gt⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
    dsimp only at hk_gt
    have hk_le : r₀.toDual ρ - (u k).val.toDual ρ ≤ η := by linarith
    have hk_nonneg : 0 ≤ r₀.toDual ρ - (u k).val.toDual ρ := by
      have := (isPos_bidual_iff _).mp (hub _ ⟨k, rfl⟩) ρ hρ
      rw [Bidual.toDual_sub, sub_apply] at this; linarith
    have hk1_le : (r₀ - (u (k + 1)).val).toDual ρ ≤ η := by
      have hstep_pos := (isPos_bidual_iff _).mp ((FactorCompress.isPos_iff _).mp (hmono k)) ρ hρ
      rw [FactorCompress.val_sub, Bidual.toDual_sub, sub_apply] at hstep_pos
      rw [Bidual.toDual_sub, sub_apply]; linarith
    have hnorm_diff : ‖bidualEta hρ (r₀ - (u (k + 1)).val)‖ ≤ Real.sqrt (2 * η) := by
      have hpos_d : IsPos (r₀ - (u (k + 1)).val) := hub _ ⟨k + 1, rfl⟩
      have hle2 : IsPos ((2 : ℝ) • (1 : Bidual A) - (r₀ - (u (k + 1)).val)) := by
        rw [isPos_bidual_iff]
        intro σ hσ
        rw [Bidual.toDual_sub, Bidual.toDual_smul, Bidual.toDual_sub, sub_apply, smul_apply,
          smul_eq_mul, bidual_one_apply_state hσ, mul_one, sub_apply]
        have hr_le : r₀.toDual σ ≤ 1 := by
          have := (isPos_bidual_iff (1 - r₀)).mp hr1 σ hσ
          rw [Bidual.toDual_sub, sub_apply, bidual_one_apply_state hσ] at this; linarith
        have hu_nn : 0 ≤ (u (k + 1)).val.toDual σ :=
          (isPos_bidual_iff _).mp ((FactorCompress.isPos_iff _).mp (h0 (k + 1))) σ hσ
        linarith
      have hq := isPos_smul_sub_mul_self_of_le (by norm_num : (0 : ℝ) < 2) hpos_d hle2
      have hqρ := (isPos_bidual_iff _).mp hq ρ hρ
      rw [Bidual.toDual_sub, Bidual.toDual_smul, sub_apply, smul_apply, smul_eq_mul,
        bidual_mul_self_eq_sq, bidualSq_apply_state _ hρ] at hqρ
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hsqrt_le : Real.sqrt (2 * η) ≤ ε / (2 * (‖r₀‖ + 2)) := by
      have h2η : 2 * η ≤ (ε / (2 * (‖r₀‖ + 2))) ^ 2 := by
        have := min_le_right (ε / 2) ((ε / (2 * (‖r₀‖ + 2))) ^ 2 / 2)
        dsimp only [η]; linarith
      calc
        Real.sqrt (2 * η) ≤ Real.sqrt ((ε / (2 * (‖r₀‖ + 2))) ^ 2) := Real.sqrt_le_sqrt h2η
        _ = ε / (2 * (‖r₀‖ + 2)) := Real.sqrt_sq (by positivity)
    have hsq_k : (u k).val.toDual ρ = ‖bidualEta hρ (u (k + 1)).val‖ ^ 2 := by
      have hsq' : (u (k + 1)).val * (u (k + 1)).val = (u k).val :=
          congrArg FactorCompress.val (hsq k)
      rw [← hsq', bidual_mul_self_eq_sq, bidualSq_apply_state _ hρ]
    have hpart1 : |(r₀ * r₀).toDual ρ - (u k).val.toDual ρ| ≤ ε / 2 := by
      rw [bidual_mul_self_eq_sq, bidualSq_apply_state r₀ hρ, hsq_k]
      have hfac : ‖bidualEta hρ r₀‖ ^ 2 - ‖bidualEta hρ (u (k + 1)).val‖ ^ 2 =
          (‖bidualEta hρ r₀‖ - ‖bidualEta hρ (u (k + 1)).val‖) *
            (‖bidualEta hρ r₀‖ + ‖bidualEta hρ (u (k + 1)).val‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      have hdiff_abs : |‖bidualEta hρ r₀‖ - ‖bidualEta hρ (u (k + 1)).val‖| ≤
          ‖bidualEta hρ (r₀ - (u (k + 1)).val)‖ := by
        rw [map_sub]; exact abs_norm_sub_norm_le _ _
      have hsum_le : ‖bidualEta hρ r₀‖ + ‖bidualEta hρ (u (k + 1)).val‖ ≤ ‖r₀‖ + 2 := by
        have h1' : ‖bidualEta hρ r₀‖ ≤ ‖r₀‖ := norm_bidualEta_le hρ r₀
        have h2' : ‖bidualEta hρ (u (k + 1)).val‖ ≤ ‖(u (k + 1)).val‖ := norm_bidualEta_le hρ _
        have h3' : ‖(u (k + 1)).val‖ ≤ 1 := hbdd _ ⟨k + 1, rfl⟩
        linarith
      calc
        (‖bidualEta hρ r₀‖ + ‖bidualEta hρ (u (k + 1)).val‖) *
            |‖bidualEta hρ r₀‖ - ‖bidualEta hρ (u (k + 1)).val‖|
          ≤ (‖r₀‖ + 2) * Real.sqrt (2 * η) :=
              mul_le_mul hsum_le (hdiff_abs.trans hnorm_diff) (abs_nonneg _) (by positivity)
        _ ≤ (‖r₀‖ + 2) * (ε / (2 * (‖r₀‖ + 2))) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = ε / 2 := by field_simp [show (‖r₀‖ + 2 : ℝ) ≠ 0 by positivity]
    have hpart2 : |r₀.toDual ρ - (u k).val.toDual ρ| ≤ ε / 2 := by
      rw [abs_of_nonneg hk_nonneg]
      exact hk_le.trans (min_le_left _ _)
    have htri : |(r₀ * r₀).toDual ρ - r₀.toDual ρ| ≤
        |(r₀ * r₀).toDual ρ - (u k).val.toDual ρ| + |r₀.toDual ρ - (u k).val.toDual ρ| := by
      have heq : (r₀ * r₀).toDual ρ - r₀.toDual ρ =
          ((r₀ * r₀).toDual ρ - (u k).val.toDual ρ) + (-(r₀.toDual ρ - (u k).val.toDual ρ)) := by
              ring
      rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith
  let r : FactorCompress A z hz := ⟨r₀, hzr⟩
  refine ⟨r, FactorCompress.ext hr_idem, (FactorCompress.isPos_iff _).mpr (hub _ ⟨0, rfl⟩),
    fun v hv ↦ FactorCompress.ext (mul_eq_zero_of_strong_approx hstr ?_)⟩
  rintro _ ⟨k, rfl⟩
  exact congrArg FactorCompress.val (hv k)

/-- **Spectral decomposition in a rank-3 Type I JBW-factor**: any element
`x : FactorCompress A z hz` admits three pairwise orthogonal minimal projections `f₀, f₁, f₂`
summing to `1` and real eigenvalues `λ₀, λ₁, λ₂` such that `x = λ₀ • f₀ + λ₁ • f₁ + λ₂ • f₂`. -/
theorem exists_spectral_decomp_rank_three {e₀ e₁ e₂ : FactorCompress A z hz}
    (he₀ : IsMinimalProj e₀) (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (h12 : e₁ * e₂ = 0)
    (hsum : e₀ + e₁ + e₂ = 1) (x : FactorCompress A z hz) :
    ∃ (f₀ f₁ f₂ : FactorCompress A z hz) (r₀ r₁ r₂ : ℝ),
      IsMinimalProj f₀ ∧ IsMinimalProj f₁ ∧ IsMinimalProj f₂ ∧
      f₀ * f₁ = 0 ∧ f₀ * f₂ = 0 ∧ f₁ * f₂ = 0 ∧
      f₀ + f₁ + f₂ = 1 ∧
      x = r₀ • f₀ + r₁ • f₁ + r₂ • f₂ := by
  have hnt : Nontrivial (FactorCompress A z hz) := ⟨⟨e₀, 0, he₀.2.1⟩⟩
  -- Step 1: `CommJordan.jbSpectrum x` has at most 3 elements.
  have hspec_le3 : ∃ S : Finset ℝ, S.card ≤ 3 ∧ CommJordan.jbSpectrum x ⊆ (S : Set ℝ) := by
    by_contra! hall
    -- Pick 4 distinct elements `t : Fin 4 → ℝ` in `CommJordan.jbSpectrum x`.
    have hex_next : ∀ S : Finset ℝ, S.card ≤ 3 → ∃ t ∈ CommJordan.jbSpectrum x, t ∉ S :=
      fun S hS ↦ by
        by_contra! hsub
        exact hall S hS (fun t ht ↦ Finset.mem_coe.mpr (hsub t ht))
    obtain ⟨t₀, ht₀, _⟩ := hex_next ∅ (by simp)
    obtain ⟨t₁, ht₁, ht₁0⟩ := hex_next {t₀} (by simp)
    obtain ⟨t₂, ht₂, ht₂01⟩ := hex_next {t₀, t₁} (by
      exact (Finset.card_insert_le _ _).trans (by simp))
    obtain ⟨t₃, ht₃, ht₃012⟩ := hex_next {t₀, t₁, t₂} (by
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le t₁ ({t₂} : Finset ℝ); simp at this; omega))
    let t : Fin 4 → ℝ := ![t₀, t₁, t₂, t₃]
    have ht_mem : ∀ k : Fin 4, t k ∈ CommJordan.jbSpectrum x := fun k ↦ by
      fin_cases k <;> assumption
    have ht_inj : Function.Injective t := by
      intro i j hij
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁0 ht₂01 ht₃012
      fin_cases i <;> fin_cases j <;>
        simp only [t, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
      all_goals
        first
        | rfl
        | exact absurd hij.symm ht₁0
        | exact absurd hij ht₁0
        | exact absurd hij.symm ht₂01.1
        | exact absurd hij ht₂01.1
        | exact absurd hij.symm ht₂01.2
        | exact absurd hij ht₂01.2
        | exact absurd hij.symm ht₃012.1
        | exact absurd hij ht₃012.1
        | exact absurd hij.symm ht₃012.2.1
        | exact absurd hij ht₃012.2.1
        | exact absurd hij.symm ht₃012.2.2
        | exact absurd hij ht₃012.2.2
    -- Separation radius `δ > 0`:
    let dists : Finset ℝ :=
      (Finset.univ.product Finset.univ).filter (fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2) |>.image
        (fun p ↦ |t p.1 - t p.2| / 2)
    have hdists_ne : dists.Nonempty := by
      refine ⟨|t 0 - t 1| / 2, Finset.mem_image.mpr ⟨(0, 1), ?_, rfl⟩⟩
      simp
    let δ : ℝ := dists.min' hdists_ne
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      rintro r hr
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hr
      have hij' : i ≠ j := (Finset.mem_filter.mp hij).2
      have hne : t i ≠ t j := fun h ↦ hij' (ht_inj h)
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hδ_le : ∀ i j : Fin 4, i ≠ j → 2 * δ ≤ |t i - t j| := fun i j hij ↦ by
      have hmem : |t i - t j| / 2 ∈ dists :=
        Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩
      have hle' : δ ≤ |t i - t j| / 2 := Finset.min'_le _ _ hmem
      linarith
    -- Continuous tent functions `g k` and iterated square roots `f k n`:
    let g (k : Fin 4) (s : ℝ) : ℝ := max 0 (1 - |s - t k| / δ)
    let f (k : Fin 4) (n : ℕ) (s : ℝ) : ℝ := (Real.sqrt^[n]) (g k s)
    have hg_cont : ∀ k, Continuous (g k) := fun k ↦
      continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
    have hg_nonneg : ∀ k s, 0 ≤ g k s := fun k s ↦ le_max_left _ _
    have hg_le_one : ∀ k s, g k s ≤ 1 := fun k s ↦
      max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hδ_pos.le))
    have hg_self : ∀ k, g k (t k) = 1 := fun k ↦ by
      simp [g]
    have hg_disj : ∀ {i j : Fin 4}, i ≠ j → ∀ s : ℝ, g i s = 0 ∨ g j s = 0 := by
      intro i j hij s
      by_cases h1 : |s - t i| < δ
      · right
        have htri : |t i - t j| ≤ |s - t i| + |s - t j| := by
          have : t i - t j = -(s - t i) + (s - t j) := by ring
          rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        have h2 : δ ≤ |s - t j| := by linarith [hδ_le i j hij]
        have hdiv : 1 ≤ |s - t j| / δ := (one_le_div hδ_pos).mpr h2
        exact max_eq_left (by linarith)
      · left
        push Not at h1
        have hdiv : 1 ≤ |s - t i| / δ := (one_le_div hδ_pos).mpr h1
        exact max_eq_left (by linarith)
    have hf_cont : ∀ k n, Continuous (f k n) := fun k n ↦ by
      induction n with
      | zero => simpa [f] using hg_cont k
      | succ n ih =>
        have : f k (n + 1) = fun s ↦ Real.sqrt (f k n s) := by
          ext s; simp [f, Function.iterate_succ_apply']
        rw [this]; exact Real.continuous_sqrt.comp ih
    have hf_bounds : ∀ k n s, 0 ≤ f k n s ∧ f k n s ≤ 1 := fun k n s ↦ by
      induction n with
      | zero => exact ⟨hg_nonneg k s, hg_le_one k s⟩
      | succ n ih =>
        have heq : f k (n + 1) s = Real.sqrt (f k n s) := by simp [f, Function.iterate_succ_apply']
        rw [heq]
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt ih.2).trans_eq Real.sqrt_one⟩
    have hf_sq : ∀ k n s, f k (n + 1) s * f k (n + 1) s = f k n s := fun k n s ↦ by
      have heq : f k (n + 1) s = Real.sqrt (f k n s) := by simp [f, Function.iterate_succ_apply']
      rw [heq, Real.mul_self_sqrt (hf_bounds k n s).1]
    have hf_mono : ∀ k n s, f k n s ≤ f k (n + 1) s := fun k n s ↦ by
      have heq : f k (n + 1) s = Real.sqrt (f k n s) := by simp [f, Function.iterate_succ_apply']
      rw [heq]
      exact Real.le_sqrt_of_sq_le (by nlinarith [(hf_bounds k n s).1, (hf_bounds k n s).2])
    have hf_zero : ∀ k n s, g k s = 0 → f k n s = 0 := fun k n s hgs ↦ by
      induction n with
      | zero => simpa [f] using hgs
      | succ n ih => simp [f, Function.iterate_succ_apply', ih]
    -- Construct 4 pairwise orthogonal nonzero projections via `exists_monotone_rangeProj_factor`:
    let u (k : Fin 4) (n : ℕ) : FactorCompress A z hz := CommJordan.jbCfc x (f k n)
    have hu_pos : ∀ k n, IsPos (u k n) := fun k n ↦ by
      refine ⟨u k (n + 1), ?_⟩
      dsimp only [u]
      rw [← CommJordan.jbCfc_mul x (hf_cont k (n + 1)).continuousOn
        (hf_cont k (n + 1)).continuousOn]
      exact congrArg (CommJordan.jbCfc x) (funext (hf_sq k n)).symm
    have hu_le1 : ∀ k n, IsPos (1 - u k n) := fun k n ↦ by
      let hfn : ℝ → ℝ := fun s ↦ Real.sqrt (1 - f k n s)
      have hh_cont : Continuous hfn :=
        Real.continuous_sqrt.comp (continuous_const.sub (hf_cont k n))
      refine ⟨CommJordan.jbCfc x hfn, ?_⟩
      rw [← CommJordan.jbCfc_mul x hh_cont.continuousOn hh_cont.continuousOn]
      have h1 : (fun s ↦ hfn s * hfn s) = fun s ↦ 1 + (-1 : ℝ) * f k n s := by
        ext s; dsimp only [hfn]
        rw [Real.mul_self_sqrt (sub_nonneg.mpr (hf_bounds k n s).2)]; ring
      have hneg_cont : Continuous (fun s ↦ (-1 : ℝ) * f k n s) :=
        continuous_const.mul (hf_cont k n)
      rw [h1, CommJordan.jbCfc_add x continuousOn_const hneg_cont.continuousOn,
        CommJordan.jbCfc_smul x (-1 : ℝ) (hf_cont k n).continuousOn,
        CommJordan.jbCfc_one x, neg_one_smul, sub_eq_add_neg]
    have hu_sq : ∀ k n, u k (n + 1) * u k (n + 1) = u k n := fun k n ↦ by
      dsimp only [u]
      rw [← CommJordan.jbCfc_mul x (hf_cont k (n + 1)).continuousOn
        (hf_cont k (n + 1)).continuousOn]
      exact congrArg (CommJordan.jbCfc x) (funext (hf_sq k n))
    have hu_mono : ∀ k n, IsPos (u k (n + 1) - u k n) := fun k n ↦ by
      let hfn : ℝ → ℝ := fun s ↦ Real.sqrt (f k (n + 1) s - f k n s)
      have hh_cont : Continuous hfn :=
        Real.continuous_sqrt.comp ((hf_cont k (n + 1)).sub (hf_cont k n))
      refine ⟨CommJordan.jbCfc x hfn, ?_⟩
      rw [← CommJordan.jbCfc_mul x hh_cont.continuousOn hh_cont.continuousOn]
      have h1 : (fun s ↦ hfn s * hfn s) = fun s ↦ f k (n + 1) s + (-1 : ℝ) * f k n s := by
        ext s; dsimp only [hfn]
        rw [Real.mul_self_sqrt (sub_nonneg.mpr (hf_mono k n s))]; ring
      have hneg_cont : Continuous (fun s ↦ (-1 : ℝ) * f k n s) :=
        continuous_const.mul (hf_cont k n)
      rw [h1, CommJordan.jbCfc_add x (hf_cont k (n + 1)).continuousOn hneg_cont.continuousOn,
        CommJordan.jbCfc_smul x (-1 : ℝ) (hf_cont k n).continuousOn,
        neg_one_smul, sub_eq_add_neg]
    have hu_disj : ∀ {i j : Fin 4}, i ≠ j → ∀ m n, u i m * u j n = 0 := by
      intro i j hij m n
      dsimp only [u]
      rw [← CommJordan.jbCfc_mul x (hf_cont i m).continuousOn (hf_cont j n).continuousOn]
      have hzero : (fun s ↦ f i m s * f j n s) = fun _ ↦ (0 : ℝ) := by
        ext s
        rcases hg_disj hij s with hi | hj
        · rw [hf_zero i m s hi, zero_mul]
        · rw [hf_zero j n s hj, mul_zero]
      rw [hzero]
      have hm := CommJordan.jbCfc_smul x (0 : ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
      simpa using hm
    have hu0_ne : ∀ k : Fin 4, u k 0 ≠ 0 := fun k h0 ↦ by
      let fc : C(CommJordan.jbSpectrum x, ℝ) :=
        ⟨fun s ↦ g k s.val, (hg_cont k).comp continuous_subtypeVal⟩
      have hnorm : ‖fc‖ = ‖u k 0‖ := by
        calc
          ‖fc‖ = ‖CommJordan.jbCfcHom x fc‖ := (LinearIsometry.norm_map _ fc).symm
          _ = ‖CommJordan.jbCfc x (g k)‖ := by
              rw [CommJordan.jbCfc_apply_of_continuousOn x (hg_cont k).continuousOn]; rfl
          _ = ‖u k 0‖ := rfl
      rw [h0, norm_zero] at hnorm
      have h1 : ‖fc ⟨t k, ht_mem k⟩‖ ≤ ‖fc‖ := ContinuousMap.norm_coe_le_norm fc _
      have hval : fc ⟨t k, ht_mem k⟩ = 1 := hg_self k
      rw [hnorm, hval, Real.norm_eq_abs, abs_one] at h1
      linarith
    have hex_p : ∀ k : Fin 4, ∃ p : FactorCompress A z hz,
        p * p = p ∧ IsPos (p - u k 0) ∧
        ∀ v : FactorCompress A z hz, (∀ n, u k n * v = 0) → p * v = 0 :=
      fun k ↦ exists_monotone_rangeProj_factor (u k) (hu_pos k) (hu_le1 k) (hu_sq k) (hu_mono k)
    choose p hp_idem hp_ge hp_ann using hex_p
    have hp_ne : ∀ k : Fin 4, p k ≠ 0 := fun k h0 ↦ hu0_ne k (by
      have hpos1 : IsPos (u k 0) := hu_pos k 0
      have hpos2 : IsPos (-(u k 0)) := by
        have := hp_ge k; rw [h0, zero_sub] at this; exact this
      exact isPos_antisymm hpos1 hpos2)
    have hp_orth : ∀ {i j : Fin 4}, i ≠ j → p i * p j = 0 := fun {i j} hij ↦
      hp_ann i (p j) fun m ↦ by
        rw [mul_comm]
        exact hp_ann j (u i m) fun n ↦ by rw [mul_comm]; exact hu_disj hij m n
    have hsum4_idem : (p 0 + p 1 + p 2 + p 3) * (p 0 + p 1 + p 2 + p 3) =
        p 0 + p 1 + p 2 + p 3 := by
      have h4 := sum_orthog_proj_idem Finset.univ p (fun i _ ↦ hp_idem i)
        (fun i _ j _ hij ↦ hp_orth hij)
      simpa [Fin.sum_univ_four] using h4
    have h1_ge : IsPos (1 - (p 0 + p 1 + p 2 + p 3)) :=
      ⟨1 - (p 0 + p 1 + p 2 + p 3), by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsum4_idem]; abel⟩
    have htr_le : tr3 he₀ he₁ he₂ (p 0 + p 1 + p 2 + p 3) ≤ 3 := by
      have hnn := tr3_nonneg he₀ he₁ he₂ h1_ge
      have hsub : tr3 he₀ he₁ he₂ (1 - (p 0 + p 1 + p 2 + p 3)) =
          tr3 he₀ he₁ he₂ 1 - tr3 he₀ he₁ he₂ (p 0 + p 1 + p 2 + p 3) := by
        rw [sub_eq_add_neg, tr3_add, ← neg_one_smul ℝ, tr3_smul]; ring
      rw [hsub, tr3_one] at hnn; linarith
    have hge1 : ∀ k : Fin 4, 1 ≤ tr3 he₀ he₁ he₂ (p k) := fun k ↦
      one_le_tr3_of_proj_ne_zero he₀ he₁ he₂ h01 h02 h12 hsum (hp_idem k) (hp_ne k)
    rw [tr3_add, tr3_add, tr3_add] at htr_le
    linarith [hge1 0, hge1 1, hge1 2, hge1 3]
  -- Step 2: Lagrange interpolation on `S` gives orthogonal spectral projections.
  obtain ⟨S, _, hspec_sub⟩ := hspec_le3
  have hcont_prod : ∀ (T : Finset ℝ) (F : ℝ → ℝ → ℝ), (∀ μ ∈ T, Continuous (F μ)) →
      Continuous (fun t ↦ ∏ μ ∈ T, F μ t) := by
    intro T F hF
    classical
    induction T using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a T ha ih =>
      have hfn : (fun t ↦ ∏ μ ∈ insert a T, F μ t) = fun t ↦ F a t * ∏ μ ∈ T, F μ t := by
        ext t; exact Finset.prod_insert ha
      rw [hfn]
      exact (hF a (Finset.mem_insert_self a T)).mul
        (ih fun μ hμ ↦ hF μ (Finset.mem_insert_of_mem hμ))
  have hcont_sum : ∀ (T : Finset ℝ) (F : ℝ → ℝ → ℝ), (∀ μ ∈ T, Continuous (F μ)) →
      Continuous (fun t ↦ ∑ μ ∈ T, F μ t) := by
    intro T F hF
    classical
    induction T using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a T ha ih =>
      have hfn : (fun t ↦ ∑ μ ∈ insert a T, F μ t) = fun t ↦ F a t + ∑ μ ∈ T, F μ t := by
        ext t; exact Finset.sum_insert ha
      rw [hfn]
      exact (hF a (Finset.mem_insert_self a T)).add
        (ih fun μ hμ ↦ hF μ (Finset.mem_insert_of_mem hμ))
  let L (lam : ℝ) (t : ℝ) : ℝ := ∏ μ ∈ S.erase lam, (t - μ) / (lam - μ)
  have hL_cont : ∀ lam, Continuous (L lam) := fun lam ↦
    hcont_prod _ _ fun μ _ ↦ (continuous_id.sub continuous_const).div_const _
  have hL_self : ∀ lam ∈ S, L lam lam = 1 := fun lam _ ↦
    Finset.prod_eq_one fun μ hμ ↦ div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)
  have hL_other : ∀ lam ∈ S, ∀ μ ∈ S, μ ≠ lam → L lam μ = 0 := fun lam _ μ hμ hne ↦
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hμ⟩) (by simp)
  have hjbCfc_eq_of_eqOn : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      (∀ t ∈ CommJordan.jbSpectrum x, f t = g t) →
      CommJordan.jbCfc x f = CommJordan.jbCfc x g := by
    intro f g hf hg heq
    rw [CommJordan.jbCfc_apply_of_continuousOn x hf.continuousOn,
      CommJordan.jbCfc_apply_of_continuousOn x hg.continuousOn]
    congr 1
    ext ⟨t, ht⟩
    exact heq t ht
  let q : ℝ → FactorCompress A z hz := fun lam ↦ CommJordan.jbCfc x (L lam)
  have hq_idem : ∀ lam ∈ S, q lam * q lam = q lam := fun lam hlam ↦ by
    dsimp only [q]
    rw [← CommJordan.jbCfc_mul x (hL_cont lam).continuousOn (hL_cont lam).continuousOn]
    refine hjbCfc_eq_of_eqOn ((hL_cont lam).mul (hL_cont lam)) (hL_cont lam) fun t ht ↦ ?_
    have htS : t ∈ S := Finset.mem_coe.mp (hspec_sub ht)
    by_cases htl : t = lam
    · subst htl; simp [hL_self t htS]
    · simp [hL_other lam hlam t htS htl]
  have hq_orth : ∀ lam ∈ S, ∀ μ ∈ S, lam ≠ μ → q lam * q μ = 0 := fun lam hlam μ hμ hne ↦ by
    dsimp only [q]
    rw [← CommJordan.jbCfc_mul x (hL_cont lam).continuousOn (hL_cont μ).continuousOn]
    have h0 : CommJordan.jbCfc x (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
      simpa using CommJordan.jbCfc_smul x (0 : ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
    rw [← h0]
    refine hjbCfc_eq_of_eqOn ((hL_cont lam).mul (hL_cont μ)) continuous_const fun t ht ↦ ?_
    have htS : t ∈ S := Finset.mem_coe.mp (hspec_sub ht)
    by_cases htl : t = lam
    · subst htl; simp [hL_other μ hμ t htS hne]
    · simp [hL_other lam hlam t htS htl]
  have hjbCfc_sum : ∀ (T : Finset ℝ) (F : ℝ → ℝ → ℝ), (∀ lam ∈ T, Continuous (F lam)) →
      CommJordan.jbCfc x (fun t ↦ ∑ lam ∈ T, F lam t) = ∑ lam ∈ T, CommJordan.jbCfc x (F lam) := by
    intro T F hF
    classical
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using CommJordan.jbCfc_smul x (0 : ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
    | insert a T ha ih =>
      have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a T)
      have hFT : ∀ lam ∈ T, Continuous (F lam) := fun lam hl ↦ hF lam (Finset.mem_insert_of_mem hl)
      have hsum_cont : Continuous (fun t ↦ ∑ lam ∈ T, F lam t) := hcont_sum T F hFT
      have hfn : (fun t ↦ ∑ lam ∈ insert a T, F lam t) =
          fun t ↦ F a t + ∑ lam ∈ T, F lam t := by
        ext t; exact Finset.sum_insert ha
      rw [hfn, CommJordan.jbCfc_add x hFa.continuousOn hsum_cont.continuousOn, ih hFT,
        Finset.sum_insert ha]
  have hq_sum_one : ∑ lam ∈ S, q lam = 1 := by
    rw [← hjbCfc_sum S L (fun lam _ ↦ hL_cont lam), ← CommJordan.jbCfc_one x]
    refine hjbCfc_eq_of_eqOn (hcont_sum S L fun lam _ ↦ hL_cont lam) continuous_const
      fun t ht ↦ ?_
    have htS : t ∈ S := Finset.mem_coe.mp (hspec_sub ht)
    rw [Finset.sum_eq_single t]
    · exact hL_self t htS
    · intro lam hlam hlt; exact hL_other lam hlam t htS hlt.symm
    · intro hnt'; exact absurd htS hnt'
  have hq_sum_x : ∑ lam ∈ S, lam • q lam = x := by
    have h1 : ∑ lam ∈ S, lam • q lam = CommJordan.jbCfc x (fun t ↦ ∑ lam ∈ S, lam * L lam t) := by
      rw [hjbCfc_sum S (fun lam t ↦ lam * L lam t) (fun lam _ ↦ continuous_const.mul (hL_cont lam))]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      exact (CommJordan.jbCfc_smul x lam (hL_cont lam).continuousOn).symm
    rw [h1]
    conv_rhs => rw [← CommJordan.jbCfc_id x]
    refine hjbCfc_eq_of_eqOn
      (hcont_sum S (fun lam t ↦ lam * L lam t) fun lam _ ↦ continuous_const.mul (hL_cont lam))
      continuous_id fun t ht ↦ ?_
    have htS : t ∈ S := Finset.mem_coe.mp (hspec_sub ht)
    rw [Finset.sum_eq_single t]
    · simp [hL_self t htS]
    · intro lam hlam hlt; simp [hL_other lam hlam t htS hlt.symm]
    · intro hnt'; exact absurd htS hnt'
  -- Step 3: Split each `q lam` into minimal projections and assemble the 3-element list.
  have htr_le3 : ∀ lam ∈ S, tr3 he₀ he₁ he₂ (q lam) < (3 : ℕ) + 1 := fun lam hlam ↦ by
    have h1mq : IsPos (1 - q lam) := ⟨1 - q lam, by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hq_idem lam hlam]; abel⟩
    have hnn := tr3_nonneg he₀ he₁ he₂ h1mq
    have hsub : tr3 he₀ he₁ he₂ (1 - q lam) = tr3 he₀ he₁ he₂ 1 - tr3 he₀ he₁ he₂ (q lam) := by
      rw [sub_eq_add_neg, tr3_add, ← neg_one_smul ℝ, tr3_smul]; ring
    rw [hsub, tr3_one] at hnn; push_cast; linarith
  have hex_L : ∀ lam : S, ∃ L : List (FactorCompress A z hz),
      (∀ f ∈ L, IsMinimalProj f) ∧
      L.Pairwise (fun f₁ f₂ ↦ f₁ * f₂ = 0) ∧
      L.sum = q lam.val ∧
      (∀ f ∈ L, q lam.val * f = f) :=
    fun lam ↦ exists_minimal_proj_decomp_of_proj he₀ he₁ he₂ h01 h02 h12 hsum 3 (q lam.val)
      (hq_idem lam.val lam.property) (htr_le3 lam.val lam.property)
  choose Lf hLf_min hLf_pw hLf_sum hLf_le using hex_L
  -- Flatten all pairs `(lam, f)` across `S.attach.toList` into one list `P : List (ℝ × M)`.
  let P : List (ℝ × FactorCompress A z hz) :=
    S.attach.toList.flatMap fun lam ↦ (Lf lam).map fun f ↦ (lam.val, f)
  have hP_min : ∀ p ∈ P, IsMinimalProj p.2 := by
    intro p hp
    simp only [P, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨lam, _, f, hf, rfl⟩ := hp
    exact hLf_min lam f hf
  have hP_pw : P.Pairwise (fun p₁ p₂ ↦ p₁.2 * p₂.2 = 0) := by
    dsimp only [P]
    rw [List.pairwise_flatMap]
    refine ⟨fun lam _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hLf_pw lam
    · have hnd : S.attach.toList.Pairwise (· ≠ ·) := S.attach.nodup_toList
      refine hnd.imp_of_mem fun {lam₁ lam₂} _ _ hne p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [List.mem_map] at hp₁ hp₂
      obtain ⟨f₁, hf₁, rfl⟩ := hp₁
      obtain ⟨f₂, hf₂, rfl⟩ := hp₂
      have hne_val : lam₁.val ≠ lam₂.val := fun h ↦ hne (Subtype.ext h)
      have hq12 : q lam₁.val * q lam₂.val = 0 :=
          hq_orth lam₁.val lam₁.property lam₂.val lam₂.property hne_val
      have hq1f2 : q lam₁.val * f₂ = 0 :=
        mul_eq_zero_of_orthog_proj_mem (hq_idem lam₂.val lam₂.property) hq12 (hLf_le lam₂ f₂ hf₂)
      change f₁ * f₂ = 0
      rw [mul_comm f₁ f₂]
      exact mul_eq_zero_of_orthog_proj_mem (hq_idem lam₁.val lam₁.property)
          (by rw [mul_comm, hq1f2])
        (hLf_le lam₁ f₁ hf₁)
  have hsum_flatMap : ∀ (L : List ↥S) (F : ↥S → List (FactorCompress A z hz)),
      (L.flatMap F).sum = (L.map fun a ↦ (F a).sum).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hP_sum_proj : (P.map Prod.snd).sum = 1 := by
    have h1 : (P.map Prod.snd).sum = ∑ lam ∈ S.attach, (Lf lam).sum := by
      dsimp only [P]
      rw [List.map_flatMap, hsum_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]
      change (S.attach.val.map _).sum = (S.attach.val.map _).sum
      congr 2; ext lam; simp [Function.comp_def]
    rw [h1]
    have h2 : ∑ lam ∈ S.attach, (Lf lam).sum = ∑ lam ∈ S, q lam := by
      conv_lhs => arg 2; ext lam; rw [hLf_sum lam]
      exact Finset.sum_attach S q
    rw [h2, hq_sum_one]
  have hP_sum_x : (P.map fun p ↦ p.1 • p.2).sum = x := by
    have h1 : (P.map fun p ↦ p.1 • p.2).sum = ∑ lam ∈ S.attach, lam.val • (Lf lam).sum := by
      dsimp only [P]
      rw [List.map_flatMap, hsum_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]
      change (S.attach.val.map _).sum = (S.attach.val.map _).sum
      congr 2; ext lam
      rw [List.map_map]
      clear * -
      induction Lf lam with
      | nil => simp
      | cons a l ih => simp [smul_add, ih]
    rw [h1]
    have h2 : ∑ lam ∈ S.attach, lam.val • (Lf lam).sum = ∑ lam ∈ S, lam • q lam := by
      conv_lhs => arg 2; ext lam; rw [hLf_sum lam]
      exact Finset.sum_attach S (fun lam ↦ lam • q lam)
    rw [h2, hq_sum_x]
  have htr_list : ∀ L : List (FactorCompress A z hz),
      tr3 he₀ he₁ he₂ L.sum = (L.map (tr3 he₀ he₁ he₂)).sum := by
    intro L
    induction L with
    | nil => simp [tr3_zero]
    | cons a l ih => simp [tr3_add, ih]
  have hP_len : P.length = 3 := by
    have h3 : (P.length : ℝ) = 3 := by
      have h1 := congrArg (tr3 he₀ he₁ he₂) hP_sum_proj
      rw [tr3_one, htr_list, List.map_map] at h1
      have hones : (P.map (tr3 he₀ he₁ he₂ ∘ Prod.snd)).sum = (P.length : ℝ) := by
        have : ∀ Q : List (ℝ × FactorCompress A z hz),
            (∀ p ∈ Q, IsMinimalProj p.2) →
            (Q.map (tr3 he₀ he₁ he₂ ∘ Prod.snd)).sum = (Q.length : ℝ) := by
          intro Q hQ
          induction Q with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons,
              Nat.cast_add, Nat.cast_one]
            rw [tr3_minimalProj he₀ he₁ he₂ hsum (hQ a List.mem_cons_self),
              ih (fun p hp ↦ hQ p (List.mem_cons_of_mem a hp)), add_comm]
        exact this P hP_min
      rw [hones] at h1; exact h1
    exact Nat.cast_injective (R := ℝ) (by simpa using h3)
  rcases P with _ | ⟨⟨r₀, f₀⟩, _ | ⟨⟨r₁, f₁⟩, _ | ⟨⟨r₂, f₂⟩, _ | ⟨_, _⟩⟩⟩⟩
  · simp at hP_len
  · simp at hP_len
  · simp at hP_len
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hP_pw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP_sum_proj
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP_sum_x
    refine ⟨f₀, f₁, f₂, r₀, r₁, r₂,
      hP_min (r₀, f₀) (by simp), hP_min (r₁, f₁) (by simp), hP_min (r₂, f₂) (by simp),
      hP_pw.1.1, hP_pw.1.2, hP_pw.2.1, by rw [← hP_sum_proj]; abel, by rw [← hP_sum_x]; abel⟩
  · simp at hP_len

end RankThreeSpectral

end PaperLib.JBAlgebra.TypeIFactorRank3Spectral

end
